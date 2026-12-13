module

public import Cutoff298.Supports
public import Cutoff298.CaseDArrive

@[expose] public section

open Davis617
open Finset
open scoped Classical
noncomputable section
namespace CaseD.Model
variable {V ι : Type*} (M : Model V) {x : V} {Y S : Finset V} {J : Finset ι} {H : ι → Finset V}

structure Rows (Y : Finset V) (J : Finset ι) (H : ι → Finset V) : Prop where
  cover : J.biUnion H = Y
  sep : (J:Set ι).PairwiseDisjoint H

lemma singleton_cost (out : x ∉ S) :
    M.W (insert x S) = M.W S + 2*M.ρ*M.miss S x := by
  have w : M.W {x} = 0 := M.clique_W (by simp)
  have h := M.add_rows S {x} (by simpa)
  simpa [w] using h

lemma delete_cost (hx : x ∈ S) :
    M.W S = M.W (S.erase x) + 2*M.ρ*M.miss S x := by
  have z : M.miss S x = M.miss (S.erase x) x := by
    rw [miss_sum,miss_sum,← add_sum_erase S (fun y => 1-M.cl x y) hx]
    simp [cl,touch]
  have h := M.singleton_cost (notMem_erase x S)
  rw [insert_erase hx,← z] at h
  exact h

/-- Move one point, permitting empty parts. -/
lemma move (p : Rows Y J H) (least : ∀ B, Rows Y J B →
      (∑ i ∈ J, M.W (H i)) ≤ ∑ i ∈ J, M.W (B i))
    {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) (hx : x ∈ H i) :
    M.miss (H i) x ≤ M.miss (H j) x := by
  let B (t : ι) := if t = j then insert x (H t) else (H t).erase x
  have mem (t : ι) (y : V) : y ∈ B t ↔ if y = x then t = j else y ∈ H t := by
    by_cases h : y = x <;> by_cases u : t = j <;> simp [B,h,u]
  have ok : Rows Y J B := by
    constructor
    · rw [← p.cover]
      ext y
      by_cases e : y = x
      · subst y
        exact iff_of_true (mem_biUnion.mpr ⟨j,hj,(mem j x).mpr (by simp)⟩)
          (mem_biUnion.mpr ⟨i,hi,hx⟩)
      simp only [mem_biUnion,mem,e,↓reduceIte]
    intro a ha b hb diff
    apply disjoint_left.mpr
    intro y ya yb
    by_cases h : y = x
    · simp only [mem,h,↓reduceIte] at ya yb
      exact diff (ya.trans yb.symm)
    simp only [mem,h,↓reduceIte] at ya yb
    exact disjoint_left.mp (p.sep ha hb diff) ya yb
  have eq (t) (ht : t ∈ (J.erase i).erase j) : M.W (B t) = M.W (H t) := by
    obtain ⟨tj,e⟩ := mem_erase.mp ht
    obtain ⟨ti,m⟩ := mem_erase.mp e
    have y : x ∉ H t := disjoint_left.mp (p.sep hi m (Ne.symm ti)) hx
    simp [B,tj,erase_eq_of_notMem y]
  have ij : j ∈ J.erase i := mem_erase.mpr ⟨ne.symm,hj⟩
  have cmp := least B ok
  rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ hi,← add_sum_erase _ _ ij,
    ← add_sum_erase _ _ ij] at cmp
  have ej : B j = insert x (H j) := by simp [B]
  have ei : B i = (H i).erase x := by simp [B,ne]
  have xj := disjoint_left.mp (p.sep hi hj ne) hx
  rw [sum_congr rfl eq,ei,ej,M.singleton_cost xj] at cmp
  apply le_of_mul_le_mul_left _ M.pos
  linarith only [cmp,M.delete_cost hx]

/-- Bounds for every heavy part, including the slack used in the arrival estimate. -/
lemma row_bounds (floor : M.Hereditary) (small : M.ρ ≤ 1/2980000) (p : Rows Y J H)
    (d : -rad ≤ M.mass Y-J.card) (cheap : (∑ i ∈ J, M.W (H i)) ≤ 2*0.018589)
    (i) (hi : i ∈ J) :
    M.W (H i)/2 ≤ 0.018589 ∧
    M.W (H i)/2-(1-M.ρ)*(M.mass (H i)-1) ≤ 0.018589+rad ∧
    1-0.040113 ≤ M.mass (H i) ∧ M.mass (H i) ≤ 1+0.0185891 := by
  have total : ∑ j ∈ J, M.mass (H j) = M.mass Y := by
    simp only [mass,← mul_sum,← Nat.cast_sum,← card_biUnion p.sep,p.cover]
  have fee := single_le_sum (f:=fun j => M.W (H j)) (fun j _ => M.nonW _) hi
  have rem := sum_le_sum (s:=J.erase i) fun j _ => floor (H j)
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem hi,
    Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one,← sum_div] at rem
  rw [← add_sum_erase _ _ hi] at total cheap
  have f : M.W (H i) ≤ 2*0.018589 := by
    rw [← add_sum_erase _ _ hi] at fee;exact fee.trans cheap
  have slack : M.W (H i)/2-(1-M.ρ)*(M.mass (H i)-1) ≤ 0.018589+rad := by
    have t := mul_le_mul_of_nonneg_left d (show 0 ≤ 1-M.ρ by linarith)
    have tt := congrArg (fun z => (1-M.ρ)*z) total
    unfold rad at *
    linarith only [cheap,rem,t,tt,M.pos]
  refine ⟨by linarith,slack,?_,?_⟩
  · by_contra! q
    have m := mul_pos (show 0 < 1-M.ρ by linarith) (sub_pos.mpr q)
    unfold rad at slack
    linarith only [m,slack,M.nonW (H i),small]
  by_contra! q
  linarith only [floor (H i),f,mul_pos (show 0 < 1-M.ρ by linarith) (sub_pos.mpr q),small]

lemma row_cross (p : Rows Y J H)
    (cheap : (∑ i ∈ J, M.W (H i)) ≤ 2*0.018589) :
    (∑ i ∈ J, M.cross (H i) (Y \ H i))/2 ≤ 0.007991 + (0.021197-(M.phi Y-J.card))/2 := by
  have each (i) (hi : i ∈ J) :
      M.cross (H i) (Y \ H i) ≤ 1+M.W (H i) - 2*M.mass (H i) + M.cross (H i) Y := by
    have inc : H i ⊆ Y := by rw [← p.cover];exact subset_biUnion_of_mem H hi
    unfold cross W
    rw [← (decomp M.cl M.clsym inc).2]
    linarith only [sq_nonneg (1-M.mass (H i))]
  have total : ∑ j ∈ J, M.mass (H j) = M.mass Y := by
    simp only [mass,← mul_sum,← Nat.cast_sum,← card_biUnion p.sep,p.cover]
  have tm : ∑ j ∈ J, M.cross (H j) Y = M.cross Y Y := by
    simp only [cross,rect,← mul_sum,← sum_biUnion p.sep,p.cover]
  have b := sum_le_sum each
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,total,tm] at b
  unfold phi
  unfold cross at *
  linarith only [b,cheap]

theorem minimize [Fintype V] {k : ℕ} {P : Finset (Finset V)} (p : Packing Y k P ∅)
    (cost : (∑ S ∈ P, M.W S) ≤ 2*0.018589) :
    ∃ B, Rows Y P B ∧ (∑ i ∈ P, M.W (B i)) ≤ 2*0.018589 ∧
      ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∀ x ∈ B i, M.miss (B i) x ≤ M.miss (B j) x := by
  let candidates := univ.filter (Rows Y P)
  have m : id ∈ candidates := mem_filter.mpr ⟨mem_univ _,⟨by simpa using p.cover,p.sep⟩⟩
  obtain ⟨B,hb,c⟩ := candidates.exists_min_image (fun H => ∑ i ∈ P, M.W (H i)) ⟨id,m⟩
  have b := (mem_filter.mp hb).2
  refine ⟨B,b,(c _ m).trans cost,?_⟩
  intro i hi j hj ne x hx
  exact M.move b (fun T t => c T (mem_filter.mpr ⟨mem_univ _,t⟩)) hi hj ne hx

#print axioms minimize
#print axioms row_bounds
#print axioms row_cross
end CaseD.Model
end
