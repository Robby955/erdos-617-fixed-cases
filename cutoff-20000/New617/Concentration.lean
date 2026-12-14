module
public import New617.Aggregate

@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Refinement
set_option maxHeartbeats 900000

variable {V ι : Type*} (M : Model V)
variable {Y : Finset V} {H : ι → Finset V} {J : Finset ι}

def highSet (S : Finset V) (h : ℝ) := S.filter fun x => h < M.miss S x
def rowTail (S : Finset V) (h : ℝ) :=
  total M S (fun x => max 0 (M.miss S x - h))

lemma highSet_subset (S : Finset V) (h : ℝ) : highSet M S h ⊆ S :=
  filter_subset _ _

lemma rowTail_nonneg (S : Finset V) (h : ℝ) : 0 ≤ rowTail M S h :=
  mul_nonneg M.pos.le (sum_nonneg fun _ _ => le_max_left ..)

/-- The sum over high vertices counts a missing pair twice only if both
ends are high. Even these double counts have mass at most s²/2. -/
theorem row_tail (S : Finset V) (h : ℝ) :
    let b := rowTail M S h
    let s := M.mass (highSet M S h)
    b ≤ M.W S / 2 + s^2/2 - h*s ∧ b ≤ 2*(M.W S/2)-h*s := by
  dsimp only
  let a : V → ℝ := fun x => if h < M.miss S x then 1 else 0
  let f := fun x y => 1 - M.cl x y
  have sym : ∀ x y, f x y = f y x := by
    intro x y
    simp only [f,M.clsym x y]
  have points : total M S a = M.mass (highSet M S h) := by
    unfold total a mass highSet
    rw [← sum_filter]
    simp
  have miss : pairs M S f = M.W S / 2 := by
    simp only [pairs,rect,f,sum_sub_distrib,sum_const,nsmul_eq_mul,W,mass]
    ring
  have edge : pairs M S (fun x y => f x y * (a x + a y)) =
      rowTail M S h + h*M.mass (highSet M S h) := by
    rw [pairs_incidence M S f a sym,← points,← total_scale,rowTail,← total_add]
    refine congrArg (fun t => M.ρ*t) (sum_congr rfl fun x _ => ?_)
    have loc : localMass M S f x = M.miss S x := (M.miss_sum S x).symm
    dsimp only
    rw [loc]
    by_cases e : h < M.miss S x
    · simp [a,e,max_eq_right (sub_nonneg.mpr e.le)]
    simp [a,e,max_eq_left (sub_nonpos.mpr (not_lt.mp e))]
  have first : pairs M S (fun x y => f x y * (a x + a y)) ≤
      pairs M S f + pairs M S (fun x y => a x * a y) := by
    rw [← pairs_add]
    refine pairs_mono M fun x _ y _ => ?_
    unfold f a cl
    split_ifs <;> norm_num
  have second : pairs M S (fun x y => f x y * (a x + a y)) ≤ 2*pairs M S f := by
    rw [← pairs_scale]
    refine pairs_mono M fun x _ y _ => ?_
    unfold f a cl
    split_ifs <;> norm_num
  rw [edge,miss,pairs_prod,points] at first
  rw [edge,miss] at second
  exact ⟨le_sub_iff_add_le.mpr first,le_sub_iff_add_le.mpr second⟩

/-- Subtracting the contribution from each row gives the exact cross-row product. -/
theorem external_prod (rows : Rows Y J H) (w : V → ℝ) :
    pairs M Y (external J H (fun x y => w x*w y)) =
      ((total M Y w)^2 - ∑ i ∈ J, (total M (H i) w)^2)/2 := by
  let f := fun x y => w x*w y
  have add : pairs M Y (external J H f) + pairs M Y (internal J H f) = pairs M Y f := by
    rw [← pairs_add]
    exact congrArg (pairs M Y) (by funext x y; unfold external internal; split <;> simp)
  have sub : pairs M Y (internal J H f) = (∑ i ∈ J, (total M (H i) w)^2)/2 := by
    rw [internal_sum M rows,mul_sum]
    refine congrArg (fun t : ℝ => t/2) (sum_congr rfl fun i _ => ?_)
    simp only [f,rect,total,← mul_sum,← sum_mul]
    ring
  rw [sub,pairs_prod] at add
  linarith only [add]

end CaseA.Model.Refinement
