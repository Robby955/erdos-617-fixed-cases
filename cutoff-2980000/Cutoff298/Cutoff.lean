module

public import Cutoff298.Selector
public import Cutoff298.CaseATwo
public import Cutoff298.CaseBTwo
public import Cutoff298.CaseCTwo
public import Cutoff298.CaseDTwo
public import Cutoff298.CaseETwo
public import Cutoff298.CaseFTwo
public import Cutoff298.CaseGTwo
public import Cutoff298.CaseHTwo
public import Cutoff298.CaseITwo
public import Cutoff298.CaseJTwo
public import Cutoff298.CaseKTwo
public import Cutoff298.CaseLTwo

@[expose] public section

/- Erdős–Gyárfás 617, optimization problem 101a.
   The argument uses the pivot and pair-cost method of Davis and Astra,
   with the finite reciprocal bound and deterministic partition lemma. -/
namespace Davis617
open scoped Classical

/-- The vertex type need not be a particular enumeration. -/
theorem general {V : Type*} [Fintype V] (r : ℕ) (hr : 2_980_000 ≤ r)
    (hn : Fintype.card V = r^2+1) (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) :
    Erdos617.ColoredLists.Witness color := by
  by_contra no
  obtain ⟨j,P,p⟩ := getPivots color (by omega) hn no
  have lower : (2980000:ℝ) ≤ r := by exact_mod_cast hr
  have pos : (0:ℝ) < r := by linarith
  let M : CaseA.Model V := ⟨Erdos617.ColoredLists.targetGraph color j, 1/r, by positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith),
    fun _ _ => 0, fun _ _ => rfl, fun _ _ => le_rfl, fun _ => rfl⟩
  have rate : M.ρ*r=1 := one_div_mul_cancel pos.ne'
  obtain ⟨nn,total,_⟩ := M.deficits p hn rate
  rcases select_cut P (fun i => 1-M.mass (singles M.G P i)) nn
      (by linarith only [total,M.pos]) with h|h|h|h|h|h|h|h|h|h|h|h
  · obtain ⟨N,⟨s⟩⟩ := CaseA.Model.get_state color hr hn no j P p h
    exact s.impossible
  · obtain ⟨N,⟨s⟩⟩ := CaseB.Model.get_state color hr hn no j P p h
    exact s.impossible
  · obtain ⟨N,⟨s⟩⟩ := CaseC.Model.get_state color hr hn no j P p h
    exact s.impossible
  · obtain ⟨N,⟨s⟩⟩ := CaseD.Model.get_state color hr hn no j P p h
    exact s.impossible
  · obtain ⟨N,⟨s⟩⟩ := CaseE.Model.get_state color hr hn no j P p h
    exact s.impossible
  · obtain ⟨N,⟨s⟩⟩ := CaseF.Model.get_state color hr hn no j P p h
    exact s.impossible
  · obtain ⟨N,⟨s⟩⟩ := CaseG.Model.get_state color hr hn no j P p h
    exact s.impossible
  · obtain ⟨N,⟨s⟩⟩ := CaseH.Model.get_state color hr hn no j P p h
    exact s.impossible
  · obtain ⟨N,⟨s⟩⟩ := CaseI.Model.get_state color hr hn no j P p h
    exact s.impossible
  · obtain ⟨N,⟨s⟩⟩ := CaseJ.Model.get_state color hr hn no j P p h
    exact s.impossible
  · obtain ⟨N,⟨s⟩⟩ := CaseK.Model.get_state color hr hn no j P p h
    exact s.impossible
  · obtain ⟨N,⟨s⟩⟩ := CaseL.Model.get_state color hr hn no j P p h
    exact s.impossible

/-- Every coloring of the unordered, loop-free edges admits exactly r+1
vertices on which some color is absent. -/
theorem missing (r : ℕ) (hr : 2_980_000 ≤ r)
    (color : {e : Sym2 (Fin (r^2 + 1)) // ¬e.IsDiag} → Fin r) :
    ∃ (S : Finset (Fin (r^2+1))) (j : Fin r), S.card = r+1 ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ h : x ≠ y,
        color ⟨s(x,y), fun d => h (Sym2.mk_isDiag_iff.mp d)⟩ ≠ j :=
  general r hr (Fintype.card_fin _) color

/-- A statement in terms of the number of colors induced by the set. -/
theorem colors (r : ℕ) (hr : 2_980_000 ≤ r)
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

theorem cutoff : ∃ R : ℕ, IsLeast {m : ℕ | admissible m} R ∧ R ≤ 2_980_000 := by
  have a : admissible 2_980_000 := ⟨by decide, colors⟩
  have h : ∃ m, admissible m := ⟨_,a⟩
  exact ⟨Nat.find h,⟨Nat.find_spec h,fun _ hm => Nat.find_min' h hm⟩,Nat.find_min' h a⟩

#check missing
#check colors
#print admissible
#check cutoff
#print axioms general
#print axioms missing
#print axioms colors
#print axioms cutoff
end Davis617
