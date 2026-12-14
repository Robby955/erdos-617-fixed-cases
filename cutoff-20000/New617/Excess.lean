module
public import New617.Concentration
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Refinement
set_option maxHeartbeats 1600000

/-- The large missing degrees in a row admit a quadratic discount. -/
private lemma discount {b d s h E : ℝ} (dn : 0 ≤ d) (sn : 0 ≤ s)
    (hp : 0 < h) (ep : 0 < E) (eh : 0.6^3*2*E ≤ 27*1.4^2*h^2)
    (one : b ≤ d+s^2/2-h*s) (two : b ≤ 2*d-h*s) :
    E*(b-1.4*d) ≤ b^2 := by
  rcases le_or_gt b (1.4*d) with l|l
  · exact (mul_nonpos_of_nonneg_of_nonpos ep.le (sub_nonpos.mpr l)).trans (sq_nonneg _)
  let y := Real.sqrt (2*d)
  have yn : 0 ≤ y := Real.sqrt_nonneg _
  have ys : y^2 = 2*d := Real.sq_sqrt (by positivity)
  have bound : b ≤ 2*d-h*y := by
    rcases le_total y s with le|le
    · linarith only [two,mul_le_mul_of_nonneg_left le hp.le]
    have big : h ≤ y/2 := by
      by_contra! opp
      have m := mul_le_mul_of_nonneg_left (show s/2 ≤ h by linarith only [le,opp]) sn
      linarith only [m,one,l,dn]
    linarith only [one,ys,mul_le_mul_of_nonneg_left le sn,
      mul_le_mul_of_nonneg_right le (sub_nonneg.mpr big)]
  have cubic : E*(0.3*y-h) ≤ 0.49*y^3 := by
    rcases le_total (0.3*y) h with le|le
    · exact (mul_nonpos_of_nonneg_of_nonpos ep.le (sub_nonpos.mpr le)).trans (by positivity)
    have z : E ≤ 122.5*h^2 := by linarith only [eh]
    linarith only [mul_le_mul_of_nonneg_right z (sub_nonneg.mpr le),
      mul_nonneg (sq_nonneg (y-5*h)) (show 0 ≤ y+10*h by positivity)]
  have r := mul_le_mul_of_nonneg_right cubic yn
  have z := pow_le_pow_left₀ (show 0 ≤ 1.4*d by positivity) l.le 2
  have k := mul_le_mul_of_nonneg_left bound ep.le
  linarith only [r,z,k,congrArg (fun t => t^2) ys,congrArg (fun t => E*t) ys]

variable {V ι : Type*} (M : Model V)
variable {Y : Finset V} {H : ι → Finset V} {J : Finset ι}

/-- Subtracting the contributions of pairs in a common row lets us replace
the full first moment by 1.4 times the missing-pair mass. -/
lemma tail_prod (rows : Rows Y J H) {h E : ℝ}
    (hp : 0 < h) (ep : 0 < E) (em : 3.4*M.missMass J H ≤ E)
    (eh : 0.6^3*2*E ≤ 27*1.4^2*h^2) :
    let w := fun x => max 0 (A M Y J H x - h)
    pairs M Y (external J H (fun x y => w x*w y)) ≤ 1.4^2*M.missMass J H^2/2 := by
  let w := fun x => max 0 (A M Y J H x - h)
  let μ := M.missMass J H
  let S := total M Y w
  have wn : 0 ≤ S := mul_nonneg M.pos.le (sum_nonneg fun _ _ => le_max_left ..)
  have wu : S ≤ 2*μ := by
    rw [show 2*μ = total M Y (A M Y J H) from (total_miss M rows).symm]
    exact tot_mono M fun _ _ => max_le (A_nn M _) (sub_le_self _ hp.le)
  have sum : ∑ i ∈ J, total M (H i) w = S := by
    unfold S total
    conv => rhs; rw [← rows.cover,sum_biUnion rows.sep]
    rw [← mul_sum]
  have each (i) (hi : i ∈ J) :
      E*(total M (H i) w-1.4*(M.W (H i)/2)) ≤ (total M (H i) w)^2 := by
    have eq : total M (H i) w = rowTail M (H i) h := by
      unfold total rowTail
      exact congrArg (fun t => M.ρ*t) (sum_congr rfl fun x hx => by
        simp only [w,A,own_eq rows hi hx])
    rw [eq]
    have r := row_tail M (H i) h
    exact discount (div_nonneg (M.nonW _) (by norm_num)) (M.mass_nn _) hp ep eh r.1 r.2
  have bound := sum_le_sum each
  rw [← mul_sum,sum_sub_distrib,sum,← mul_sum,← sum_div] at bound
  dsimp only
  rw [external_prod M rows w]
  change (S^2-∑ i ∈ J, (total M (H i) w)^2)/2 ≤ 1.4^2*μ^2/2
  change E*(S-1.4*μ) ≤ _ at bound
  change 3.4*μ ≤ E at em
  rcases le_total S (1.4*μ) with le|le
  · linarith only [pow_le_pow_left₀ wn le 2,sum_nonneg (s:=J)
      (f:=fun i => (total M (H i) w)^2) fun _ _ => sq_nonneg _]
  linarith only [bound,mul_nonneg (sub_nonneg.mpr le)
    (show 0 ≤ E-S-1.4*μ by linarith only [em,wu])]

/-- Charging both endpoints of each cross-row pair gives the option
of paying once plus a product correction. -/
theorem tail_overlap (rows : Rows Y J H) {z q : ℝ} (qp : 0 < q)
    {h E : ℝ} (hp : 0 < h) (hz : h < z) (ep : 0 < E) (em : 3.4*M.missMass J H ≤ E)
    (eh : 0.6^3*2*E ≤ 27*1.4^2*h^2)
    (a : V → ℝ) (nn : ∀ x ∈ Y, 0 ≤ a x) (small : ∀ x ∈ Y, a x ≤ z)
    (bound : ∀ x ∈ Y, a x ≤ A M Y J H x) :
    total M Y (fun x => a x * v M Y J H q x) ≤
      min (2*z*M.crossPrice Y J H)
        ((z+h)*M.crossPrice Y J H + 1.4^2*M.missMass J H^2 / (2*(z-h))) / q := by
  let b := external J H M.clipped.cost
  have eb : pairs M Y b = M.crossPrice Y J H := external_sum M rows _
  have bn (x y) : 0 ≤ b x y := by
    unfold b external
    split
    · exact le_rfl
    exact M.clipped.nn ..
  have bh (x y) : b x y ≤ 1 := by
    unfold b external
    split
    · exact zero_le_one
    exact M.clipped_le ..
  rw [le_div_iff₀ qp,← eb,total,mul_assoc,sum_mul]
  change total M Y (fun x => a x * v M Y J H q x * q) ≤ _
  refine le_trans (b:=total M Y (fun x => a x * localMass M Y b x))
    (tot_mono M (fun x hx => ?_)) ?_
  · rw [mul_assoc,ext_local]
    exact mul_le_mul_of_nonneg_left
      ((le_div_iff₀ qp).mp (min_le_right ..)) (nn x hx)
  rw [← pairs_incidence M Y b a (external_sym _ M.clipped.sym)]
  refine le_min ?_ ?_
  · rw [← pairs_scale]
    refine pairs_mono M fun x hx y hy => ?_
    linarith only [mul_le_mul_of_nonneg_left (add_le_add (small x hx) (small y hy)) (bn x y)]
  let w := fun x => max 0 (A M Y J H x - h)
  have wn (x) : 0 ≤ w x := le_max_left ..
  have den : 0 < z-h := sub_pos.mpr hz
  have prod : pairs M Y (fun x y => (1/(z-h))*(external J H (fun x y => w x*w y) x y)) ≤
      1.4^2*M.missMass J H^2 / (2*(z-h)) := by
    rw [pairs_scale]
    have e := mul_le_mul_of_nonneg_left (tail_prod M rows hp ep em eh)
      (show 0 ≤ 1/(z-h) by positivity)
    exact e.trans_eq (by rw [div_mul_eq_div_div]; ring)
  refine le_trans ?_ (add_le_add_right prod _)
  rw [← pairs_scale,← pairs_add]
  refine pairs_mono M fun x hx y hy => ?_
  by_cases eq : together J H x y
  · simp [b,external,eq]
  have px : a x-h ≤ w x := le_max_of_le_right (sub_le_sub_right (bound x hx) h)
  have py : a y-h ≤ w y := le_max_of_le_right (sub_le_sub_right (bound y hy) h)
  have f : a x+a y ≤ z+h+(1/(z-h))*(w x*w y) := by
    apply le_of_mul_le_mul_left _ den
    rw [mul_add (z-h) (z+h),← mul_assoc (z-h) (1/(z-h)),mul_one_div_cancel den.ne']
    rcases le_total (a x) h with l|l
    · linarith only [mul_nonneg den.le (show 0 ≤ z+h-(a x+a y) by linarith only [l,small y hy]),
        mul_nonneg (wn x) (wn y)]
    rcases le_total (a y) h with k|k
    · linarith only [mul_nonneg den.le (show 0 ≤ z+h-(a x+a y) by linarith only [k,small x hx]),
        mul_nonneg (wn x) (wn y)]
    linarith only [mul_nonneg (sub_nonneg.mpr (small x hx)) (sub_nonneg.mpr (small y hy)),
      mul_le_mul px py (sub_nonneg.mpr k) (wn x)]
  have n := mul_nonneg (one_div_nonneg.mpr den.le) (mul_nonneg (wn x) (wn y))
  rw [external,ite_eq_right eq]
  linarith only [mul_le_mul_of_nonneg_left f (bn x y),mul_le_of_le_one_left n (bh x y)]

end CaseA.Model.Refinement
