module
public import Solution

/- Compare the off-diagonal image formulation with the arbitrary-vertex
formulation of FormalConjectures/ErdosProblems/617.lean. Diagonal entries
may be colored arbitrarily and have no effect. -/
@[expose] public section
namespace Independent617
open Finset
open scoped Classical

def Global (r : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = r^2+1 →
    ∀ coloring : Sym2 V → Fin r,
      ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k

abbrev Vertex (r : ℕ) := Fin (r^2+1)
abbrev Edge (r : ℕ) := {e : Sym2 (Vertex r) // ¬e.IsDiag}

def Local (r : ℕ) : Prop :=
  ∀ c : Edge r → Fin r, ∃ S : Finset (Vertex r), S.card = r+1 ∧
    ((univ.filter (fun e : Edge r => ∀ v ∈ e.val, v ∈ S)).image c).card ≤ r-1

theorem transport {r : ℕ} (hr : 0 < r) : Local r ↔ Global r := by
  constructor
  · intro loc V _ _ size coloring
    let f := (Fintype.equivFinOfCardEq size).symm
    let paint : Edge r → Fin r := fun e => coloring (Sym2.map f e.val)
    obtain ⟨T,card,few⟩ := loc paint
    let used := (univ.filter (fun e : Edge r => ∀ v ∈ e.val, v ∈ T)).image paint
    have proper : used.card < (univ : Finset (Fin r)).card :=
      lt_of_le_of_lt few (by rw [card_univ,Fintype.card_fin]; omega)
    obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card proper
    refine ⟨T.map f.toEmbedding,k,by rw [card_map,card],?_⟩
    intro u hu v hv ne eq
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    have xy : x ≠ y := fun h => ne (congrArg f.toEmbedding h)
    apply hk
    refine mem_image.mpr ⟨⟨s(x,y),mt Sym2.mk_isDiag_iff.mp xy⟩,?_,eq⟩
    exact mem_filter.mpr ⟨mem_univ _,Sym2.forall_mem_pair.mpr ⟨hx,hy⟩⟩
  · intro all c
    let paint : Sym2 (Vertex r) → Fin r :=
      fun e => if h : e.IsDiag then ⟨0,hr⟩ else c ⟨e,h⟩
    obtain ⟨S,k,card,missing⟩ := all (V:=Vertex r) (Fintype.card_fin _) paint
    refine ⟨S,card,?_⟩
    have sub : (univ.filter (fun e : Edge r => ∀ v ∈ e.val, v ∈ S)).image c ⊆ univ.erase k := by
      intro z hz
      obtain ⟨⟨e,he⟩,heS,rfl⟩ := mem_image.mp hz
      induction e using Sym2.inductionOn with
      | _ x y =>
        have inside := (mem_filter.mp heS).2
        have h := missing x (inside x (by simp)) y (inside y (by simp)) (mt Sym2.mk_isDiag_iff.mpr he)
        refine mem_erase.mpr ⟨?_,mem_univ _⟩
        simpa only [paint,dite_eq_right he] using h
    simpa [card_erase_of_mem] using card_le_card sub

theorem thresholds :
    {m : ℕ | 3 ≤ m ∧ ∀ r ≥ m, Global r} = {m : ℕ | Davis617.admissible m} := by
  ext m
  change (3 ≤ m ∧ ∀ r ≥ m, Global r) ↔ 3 ≤ m ∧ ∀ r ≥ m, Local r
  constructor
  · rintro ⟨hm,h⟩
    exact ⟨hm,fun r hr => (transport (by omega : 0 < r)).mpr (h r hr)⟩
  · rintro ⟨hm,h⟩
    exact ⟨hm,fun r hr => (transport (by omega : 0 < r)).mp (h r hr)⟩

theorem uniform (r : ℕ) (hr : r ≥ 2_980_000) {V : Type} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k :=
  (transport (by omega : 0 < r)).mp (Check617.uniform r hr) hV coloring

theorem least : ∃ R : ℕ, IsLeast {m : ℕ | 3 ≤ m ∧ ∀ r ≥ m, Global r} R ∧ R ≤ 2_980_000 := by
  rw [thresholds,← Tao101a.exactThresholds]
  exact Check617.cutoff

/-- The remaining cases in this package. No result about a smaller order
is assumed in the proof of the uniform upper bound. -/
theorem remaining_range :
    (∀ r : ℕ, 3 ≤ r → Global r) ↔
      ∀ r : ℕ, 3 ≤ r → r < 2_980_000 → Local r := by
  constructor
  · intro all r hr _
    exact (transport (r := r) (by omega)).mpr (all r hr)
  · intro finite r hr
    apply (transport (r := r) (by omega)).mp
    rcases lt_or_ge r 2_980_000 with small | large
    · exact finite r hr small
    · exact Check617.uniform r large

#print axioms remaining_range
#print axioms transport
#print axioms uniform
#print axioms least
end Independent617
