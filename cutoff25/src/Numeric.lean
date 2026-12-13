import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
namespace Davis617
noncomputable section

def E (h : ℝ) := (624+h)^2/25000000
def g : ℝ := 0.000003463
def a : ℝ := 0.00185
def rad : ℝ := 0.02444
def pad : ℝ := 0.001851
def ratio : ℝ := 2*8.006/59
def loss (v T L : ℝ) :=
  (L + (v+pad)*(1/(T-v)-1/(0.191-v)))/(1-0.191-pad)

set_option maxHeartbeats 1200000 in
theorem log_checks :
    Real.log (0.191/0.022) ≤ 2.1613 ∧
    Real.log ((0.191-0.059)/(0.073-0.059)) ≤ 2.2438 ∧
    Real.log ((0.191-0.118)/(0.133-0.118)) ≤ 1.5825 := by
  refine ⟨?_,?_,?_⟩ <;>
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr <;>
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 16) <;>
    norm_num [Finset.sum_range_succ,Nat.factorial]

theorem row_checks :
    540*a ≤ 1 ∧ 1 < 541*a ∧ 83*0.012 ≤ (1:ℝ) ∧ (1:ℝ) < 84*0.012 ∧
    a*a+1/25000000 ≤ g ∧ g < 0.022^2 ∧
    2*a*(1-0.191-a-1/25000000) > a ∧ a+1/25000000 ≤ pad ∧
    1/(1-0.022-pad)-1 < rad ∧ 0.191+a/(1-0.022-pad)<0.194 ∧
    (0.073+pad)/(1-0.073-pad)<0.081 ∧ (0.133+pad)/(1-0.133-pad)<0.1559 ∧
    1/0.191 + loss 0 0.022 2.1613 ≤ 8.006 ∧
    0.012/0.191+a*loss 0 0.022 2.1613 ≤ 0.068 ∧
    1/(0.191-0.059)+loss 0.059 0.073 2.2438 ≤ 15.17 ∧
    0.012/(0.191-0.059)+a*loss 0.059 0.073 2.2438 ≤ 0.105 ∧
    1/(0.191-0.118)+loss 0.118 0.133 1.5825 ≤ 23.525 ∧
    0.012/(0.191-0.118)+a*loss 0.118 0.133 1.5825 ≤ 0.1826 ∧
    (0.068:ℝ)*59 ≤ 8.006 ∧ (0.105:ℝ)*59 ≤ 15.17 ∧ (0.1826:ℝ)*59 ≤ 23.525 := by
  norm_num [a,g,pad,rad,loss]

/-- Given the mass, Turán and pair-contact bounds, deduce the hypotheses
of the partition lemma and all three bounds on the contacts. -/
theorem contacts {d β Ω : ℝ}
    (dlo : -rad ≤ d) (dhi : d ≤ 1)
    (low : 2*max d 0-d^2-E 0 ≤ β) (high : β ≤ 4*Ω)
    (pay : 4*Ω ≤ ratio*(β+max (d^2) ((d-59*a)^2)+E 59) + 2*g*8.006^2) :
    d ≤ rad ∧ -0.01618 ≤ β ∧ β ≤ 0.01425 ∧ 12*Ω-β ≤ 0.0341 ∧
    β+(rad+a)^2+E 1 ≤ 2*0.01529 ∧
    β+(rad+2*a)^2+E 2 ≤ 2*0.01536 ∧
    β+(rad+59*a)^2+E 59 ≤ 2*0.02538 := by
  unfold rad at *
  unfold E ratio a g at *
  have dtop : d ≤ 0.02444 := by
    by_contra! h
    rw [max_eq_left (by linarith : 0 ≤ d)] at low
    have prod := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr dhi)
    rcases max_choice (d^2) ((d-59*0.00185)^2) with eq|eq <;>
      rw [eq] at pay <;> linarith only [dhi,h,prod,low,high,pay]
  have bot : -0.01618 ≤ β := by
    linarith only [low,le_max_right d 0,mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)]
  have mx : max (d^2) ((d-59*0.00185)^2) ≤ (0.02444+59*0.00185)^2 := by
    have m := mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)
    exact max_le (by linarith only [m]) (by linarith only [m,dlo])
  have top : β ≤ 0.01425 := by linarith only [high,pay,mx]
  refine ⟨dtop,bot,top,?_,?_,?_,?_⟩ <;> linarith only [pay,mx,bot,top]

theorem arrival_checks :
    (0.01705:ℝ)/(1-1/25000000) ≤ 0.017051 ∧ 0.017051+rad ≤ 0.0415 ∧
    (0.01705:ℝ)+0.01618/2 ≤ 0.02515 ∧
    0.06*(0.059+a-1/25000000-0.06/2)>a ∧
    0.06/2+a/(1-0.022-pad)+1/25000000/2 ≤ 0.032 ∧
    (2*(0.083+rad)-1/25000000)*(0.194-1/25000000/2)>0.01705+rad ∧
    15.17*0.02538/59+g*15.17^2/2 ≤ 0.007 ∧
    23.525*0.02538/59+g*23.525^2/2 ≤ 0.0111 := by
  norm_num [rad,pad,a,g]

/-- The conflict bound after separating heavy-row and witness-row costs. -/
def one (z : ℝ) :=
  (0.02515+0.007)/((z-0.081)*(max z (0.8755-z)-0.081)) +
    ((0.01529+g*15.17)/max 0.022 (0.96615-z)+0.105*z)/(z-0.081)

theorem one_point {z : ℝ} (lo : 0.194 ≤ z) : one z < 1 := by
  have d : 0 < z-0.081 := by linarith
  unfold one g
  rw [mul_comm (z-0.081), ← div_div, ← add_div]
  apply (div_lt_iff₀ d).mpr
  rcases le_or_gt z 0.43775 with hi|mid
  · rw [max_eq_right (by linarith : z ≤ 0.8755-z),
      max_eq_right (by linarith : 0.022 ≤ 0.96615-z)]
    have p := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
    have h1 : (0.02515+0.007)/(0.8755-z-0.081) ≤ 0.15008*z+0.02443 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    have h2 : (0.01529+0.000003463*15.17)/(0.96615-z) ≤ 0.03761*z+0.01258 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    linarith only [h1,h2,lo]
  rw [max_eq_left (by linarith : 0.8755-z ≤ z)]
  rcases le_or_gt z 0.94415 with hi|last
  · rw [max_eq_right (by linarith : 0.022 ≤ 0.96615-z)]
    have p := mul_nonneg (sub_nonneg.mpr mid.le) (sub_nonneg.mpr hi)
    have h1 : (0.02515+0.007)/(z-0.081) ≤ -0.1044*z+0.13583 := by
      apply (div_le_iff₀ d).mpr
      linarith only [p,mid,hi]
    have h2 : (0.01529+0.000003463*15.17)/(0.96615-z) ≤ 1.31982*z-0.54871 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    linarith only [h1,h2,hi]
  rw [max_eq_left (by linarith : 0.96615-z ≤ 0.022)]
  have h1 : (0.02515+0.007)/(z-0.081) ≤ 0.038 := by
    apply (div_le_iff₀ d).mpr
    linarith only [last]
  linarith only [last,h1]

theorem two_point :
    let D : ℝ := 1-0.0415-2*0.277-0.1559
    let f := 1-a-2*(0.194+0.032)
    0 < D ∧ 0 < f ∧ (0.02515+0.0111)/D^2+
      ((0.01536+2*g*23.525)/f+0.1826*(2*0.194))/D + g/f^2 < 1 := by
  norm_num [a,g]

#print axioms contacts
#print axioms one_point
#print axioms two_point
end
end Davis617
