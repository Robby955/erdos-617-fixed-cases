module

public import Cutoff298.CaseIConflict
public import Cutoff298.Supports

@[expose] public section

open Davis617
open Finset
open scoped Classical
noncomputable section
namespace CaseI.Model
variable {V : Type*} (M : Model V) {r k : ℕ}

/-- The pair penalty for an independent set and its changed rows.
J is indexed by the distinct witnesses, F contains the untouched pivots. -/
theorem base_lists (cap : ∀ I : Finset V, M.G.IsIndepSet (I:Set V) → I.card ≤ r)
    (I F J : Finset V) (A : V → Finset V) (sub : J ⊆ I)
    (size : F.card+J.card+k = r) (apart : Disjoint I F)
    (ind : M.G.IsIndepSet (↑(I ∪ F) : Set V))
    (sep : (J:Set V).PairwiseDisjoint A) (out : ∀ i ∈ J, Disjoint (A i) (I ∪ F))
    (non : ∀ i ∈ J, (A i).Nonempty)
    (fixed : ∀ i ∈ J, ∀ x ∈ A i, ∀ y ∈ F, ¬ M.G.Adj x y)
    (own : ∀ i ∈ J, ∀ x ∈ A i, ¬ M.G.Adj x i)
    (pay : ∀ y ∈ I, ∀ z ∈ I, y ≠ z →
      (if y ∈ J then M.deg (A y) z / M.mass (A y) else 0) +
      (if z ∈ J then M.deg (A z) y / M.mass (A z) else 0) +
      (if y ∈ J ∧ z ∈ J then M.cross (A y) (A z) / (M.mass (A y)*M.mass (A z)) else 0)
       ≤ M.cost y z) :
    (I.card:ℝ) - rect M.cost I I/2 ≤ k := by
  let D (y z : V) := if y ∈ J then ave (A y) (fun x => M.edges.cost x z) else 0
  let B (y z : V) := if y ∈ J ∧ z ∈ J then M.edges.joint A y z else 0
  have cmp (y) (hy : y ∈ I) (z) (hz : z ∈ I) :
      D y z+D z y+B y z ≤ M.cost y z := by
    by_cases ne : y = z
    · subst z
      have t : D y y = 0 := by
        by_cases h : y ∈ J
        · have e : ∑ x ∈ A y, M.edges.cost x y = 0 :=
            sum_eq_zero fun x hx => by simp [edges,own y h x hx]
          simp [D,h,ave,e]
        simp [D,h]
      simp [t,B,joint,M.diag]
    refine le_trans ?_ (pay y hy z hz ne)
    apply add_le_add
    · apply add_le_add <;> unfold D <;> split
      · exact M.edge_avg _ _
      · exact le_rfl
      · exact M.edge_avg _ _
      · exact le_rfl
    unfold B;split
    · exact M.joint_bound _ _ _ ne
    exact le_rfl
  have c := sum_le_sum (s:=I) fun y hy => sum_le_sum (cmp y hy)
  simp only [sum_add_distrib] at c
  rw [sum_comm (s:=I) (t:=I) (f:=fun y z => D z y)] at c
  have filt : I.filter (· ∈ J) = J := by ext; simp; exact fun t => sub t
  have d : (∑ y ∈ I, ∑ z ∈ I, D y z) =
      ∑ y ∈ J, ave (A y) (fun x => ∑ z ∈ I ∪ F, M.edges.cost x z) := by
    simp only [D,← ite_sum_zero,← sum_filter,filt]
    refine sum_congr rfl fun y hy => ?_
    rw [← ave_sum (A y) I (fun z x => M.edges.cost x z)]
    unfold ave
    congr 1
    refine sum_congr rfl fun x hx => ?_
    dsimp only
    rw [sum_union apart,sum_eq_zero (s:=F) (f:=M.edges.cost x)
      (fun z hz => by simp [edges,fixed y hy x hx z hz]),add_zero]
  have b : (∑ y ∈ I, ∑ z ∈ I, B y z) = rect (M.edges.joint A) J J := by
    simp only [B,ite_and,← ite_sum_zero,← sum_filter,filt,rect]
  rw [d,b] at c
  have lc := M.list_conflicts cap _ J A sep out non
  rw [M.edge_zero ind,card_union_of_disjoint apart,Nat.cast_add] at lc
  have n : (F.card:ℝ)+J.card+k = r := by exact_mod_cast size
  unfold rect at *
  linarith only [lc,n,c]

#print axioms base_lists
end CaseI.Model
end
