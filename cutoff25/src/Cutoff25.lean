import Two

/- Erdős–Gyárfás 617, optimization problem 101a.
   The argument uses the pivot and pair-cost method of Davis and Astra,
   with the finite reciprocal bound and deterministic partition lemma. -/
namespace Davis617
open scoped Classical

/-- The vertex type need not be a particular enumeration. -/
theorem general {V : Type*} [Fintype V] (r : ℕ) (hr : 25_000_000 ≤ r)
    (hn : Fintype.card V = r^2+1) (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) :
    Erdos617.ColoredLists.Witness color := by
  by_contra no
  obtain ⟨M,⟨s⟩⟩ := Model.get_state color hr hn no
  exact s.impossible

/-- Every coloring of the unordered, loop-free edges admits exactly r+1
vertices on which some color is absent. -/
theorem missing (r : ℕ) (hr : 25_000_000 ≤ r)
    (color : {e : Sym2 (Fin (r^2 + 1)) // ¬e.IsDiag} → Fin r) :
    ∃ (S : Finset (Fin (r^2+1))) (j : Fin r), S.card = r+1 ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ h : x ≠ y,
        color ⟨s(x,y), fun d => h (Sym2.mk_isDiag_iff.mp d)⟩ ≠ j :=
  general r hr (Fintype.card_fin _) color

/-- A statement in terms of the number of colors induced by the set. -/
theorem colors (r : ℕ) (hr : 25_000_000 ≤ r)
    (color : {e : Sym2 (Fin (r^2 + 1)) // ¬e.IsDiag} → Fin r) :
    ∃ S : Finset (Fin (r^2 + 1)), S.card = r+1 ∧
      ((Finset.univ.filter (fun e : {e : Sym2 (Fin (r^2 + 1)) // ¬e.IsDiag} =>
        ∀ v ∈ e.val, v ∈ S)).image color).card ≤ r-1 := by
  obtain ⟨S,j,n,absent⟩ := missing r hr color
  refine ⟨S,n,?_⟩
  have h : (Finset.univ.filter (fun e : {e : Sym2 (Fin (r^2 + 1)) // ¬e.IsDiag} =>
        ∀ v ∈ e.val, v ∈ S)).image color ⊆ Finset.univ.erase j := by
    intro k hk
    obtain ⟨⟨e,he⟩,hm,rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      have m := (Finset.mem_filter.mp hm).2
      have xy : x ≠ y := mt Sym2.mk_isDiag_iff.mpr he
      exact absent x (m x (by simp)) y (m y (by simp)) xy
  simpa [Finset.card_erase_of_mem] using Finset.card_le_card h

def admissible (m : ℕ) : Prop :=
  3 ≤ m ∧ ∀ r : ℕ, m ≤ r →
    ∀ color : {e : Sym2 (Fin (r^2 + 1)) // ¬e.IsDiag} → Fin r,
      ∃ S : Finset (Fin (r^2 + 1)), S.card = r+1 ∧
        ((Finset.univ.filter (fun e : {e : Sym2 (Fin (r^2 + 1)) // ¬e.IsDiag} =>
          ∀ v ∈ e.val, v ∈ S)).image color).card ≤ r-1

theorem cutoff25 : ∃ R : ℕ, IsLeast {m : ℕ | admissible m} R ∧ R ≤ 25_000_000 := by
  have a : admissible 25_000_000 := ⟨by decide, colors⟩
  have h : ∃ m, admissible m := ⟨_,a⟩
  exact ⟨Nat.find h,⟨Nat.find_spec h,fun _ hm => Nat.find_min' h hm⟩,Nat.find_min' h a⟩

#check missing
#check colors
#print admissible
#check cutoff25
#print axioms general
#print axioms missing
#print axioms colors
#print axioms cutoff25
end Davis617
