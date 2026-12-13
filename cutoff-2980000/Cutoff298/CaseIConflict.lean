module

public import Cutoff298.Supports
public import Cutoff298.CaseIChoice
public import Cutoff298.CaseIContact

@[expose] public section

open Davis617
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseI.Model
variable {V ι : Type*} (M : Model V) {r : ℕ}

def edges : Model V where
  G := M.G
  ρ := M.ρ
  pos := M.pos
  small := M.small
  cost := fun x y => if M.G.Adj x y then 1 else 0
  sym := fun x y => by simp [M.G.adj_comm (v:=x)]
  nn := fun _ _ => by split <;> norm_num
  diag := fun _ => by simp

lemma deletion (cap : ∀ I : Finset V, M.G.IsIndepSet (I:Set V) → I.card ≤ r) (U : Finset V) :
    (U.card:ℝ) ≤ r + rect M.edges.cost U U / 2 := by
  have h := edge_lower_of_independence (M.G.induce (U:Set V)) r (by
    intro S hS
    let f : U ↪ V := Function.Embedding.subtype _
    have ind : M.G.IsIndepSet ((S.map f:Finset V):Set V) := by
      intro x hx y hy ne edge
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      exact hS hu hv (fun e => ne (congrArg f e)) edge
    simpa using cap _ ind)
  have hn : U.card ≤ r+(M.G.induce (U:Set V)).edgeFinset.card := by
    convert h using 2
    · simp
    · congr 4
  have eq : rect M.edges.cost U U = 2*((M.G.induce (U:Set V)).edgeFinset.card:ℝ) := by
    exact internal_end_sum M.G U
  rw [eq,mul_div_cancel_left₀ _ (by norm_num)]
  exact_mod_cast hn

/-- A family of disjoint candidate lists over a fixed set. Any deficits
against the independence cap are paid for by genuine edge conflicts. -/
theorem list_conflicts (cap : ∀ I : Finset V, M.G.IsIndepSet (I:Set V) → I.card ≤ r)
    (T : Finset V) (J : Finset ι) (A : ι → Finset V)
    (sep : (J:Set ι).PairwiseDisjoint A) (out : ∀ i ∈ J, Disjoint (A i) T)
    (non : ∀ i ∈ J, (A i).Nonempty) :
    (T.card:ℝ)+J.card ≤ r + rect M.edges.cost T T/2 +
      (∑ i ∈ J, ave (A i) (fun x => ∑ y ∈ T, M.edges.cost x y)) +
      rect (M.edges.joint A) J J/2 := by
  obtain ⟨Z,sub,sz,_,bill⟩ := M.edges.choose A J (fun x => ∑ y ∈ T, M.edges.cost x y) non sep
  have d : Disjoint Z T := ((disjoint_biUnion_left _ _ _).mpr out).mono_left sub
  have e := decomp M.edges.cost M.edges.sym (show Z ⊆ T ∪ Z from subset_union_right)
  rw [union_sdiff_cancel_right d.symm] at e
  have l := M.deletion cap (T ∪ Z)
  rw [card_union_of_disjoint d.symm,sz,Nat.cast_add,e.1] at l
  unfold Model.bill at bill
  change rect M.edges.cost Z T + _ ≤ _ at bill
  linarith only [bill,l,e.2]

lemma edge_zero {T : Finset V} (ind : M.G.IsIndepSet (T:Set V)) :
    rect M.edges.cost T T = 0 := by
  apply sum_eq_zero
  intro x hx
  apply sum_eq_zero
  intro y hy
  have ne : ¬ M.G.Adj x y := fun e => ind hx hy e.ne e
  simp [edges,ne]

lemma edge_avg (A : Finset V) (z : V) :
    ave A (fun x => M.edges.cost x z) ≤ M.deg A z / M.mass A := by
  have upper : (∑ x ∈ A, M.edges.cost x z) ≤ ∑ x ∈ A, M.cl z x := by
    apply sum_le_sum
    intro x _
    by_cases h : M.G.Adj x z
    · simp [edges,h,cl,show touch M.G z x from Or.inr h.symm]
    simp only [edges,h,↓reduceIte,cl];split <;> norm_num
  unfold ave mass deg
  rw [mul_div_mul_left _ _ M.pos.ne']
  exact div_le_div_of_nonneg_right upper (by positivity)

lemma joint_bound (A : ι → Finset V) (i j : ι) (ne : i ≠ j) :
    M.edges.joint A i j ≤ M.cross (A i) (A j) / (M.mass (A i)*M.mass (A j)) := by
  have h : rect M.edges.cost (A i) (A j) ≤ rect M.cl (A i) (A j) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases h : M.G.Adj x y
    · simp [edges,h,cl,show touch M.G x y from Or.inr h]
    simp only [edges,h,↓reduceIte,cl];split <;> norm_num
  simp only [joint,ne,↓reduceIte,ave,← sum_div,cross,mass]
  rw [show M.ρ * (A i).card * (M.ρ * (A j).card) =
      M.ρ^2*((A j).card*(A i).card:ℝ) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 M.pos.ne'),div_div]
  exact div_le_div_of_nonneg_right h (by positivity)

#print axioms list_conflicts
end CaseI.Model
end
