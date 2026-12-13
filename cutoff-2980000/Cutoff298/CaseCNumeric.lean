module

public import Cutoff298.Sharp
public import Cutoff298.Supports
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Davis617
namespace CaseC
noncomputable section

def E (h : ℝ) := (136+h)^2/2980000
def g : ℝ := 0.000011213
def a : ℝ := 0.003298
def rad : ℝ := 0.021254
def pad : ℝ := 0.0032984
def ratio : ℝ := 2*7.0639/39
def loss (v T L : ℝ) :=
  (L/(1-v-pad) + (v+pad)*(1/(T-v)-1/(0.22315-v)))/(1-v-pad)

set_option maxHeartbeats 2500000 in
theorem log_checks :
    Real.log (Sharp617.odds 0 pad 0.22315/Sharp617.odds 0 pad 0.019453) ≤ 2.673601 ∧
    Real.log (Sharp617.odds 0.078116 pad 0.22315/Sharp617.odds 0.078116 pad 0.09932) ≤ 2.071271 ∧
    Real.log (Sharp617.odds 0.156232 pad 0.22315/Sharp617.odds 0.156232 pad 0.179517) ≤ 1.110541 := by
  unfold Sharp617.odds pad
  refine ⟨?_,?_,?_⟩ <;>
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr <;>
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20) <;>
    norm_num [Finset.sum_range_succ,Nat.factorial]

theorem row_checks :
    74*0.013485 ≤ (1:ℝ) ∧ (1:ℝ) < 75*0.013485 ∧
    a*a+1/2980000 ≤ g ∧ g < 0.019453^2 ∧
    2*a*(1-0.22315-a-1/2980000) > a ∧ a+1/2980000 ≤ pad ∧
    0.907248*(1/(1-0.019453-pad)-1) < rad ∧ 0.22315+a/(1-0.019453-pad)<0.226788 ∧
    0.907248*((0.09932+pad)/(1-0.09932-pad))<0.103747 ∧ 0.907248*((0.179517+pad)/(1-0.179517-pad))<0.202964 ∧
    1/0.22315 +0.907248*loss 0 0.019453 2.673601 ≤ 7.0639 ∧
    0.013485/0.22315+a*loss 0 0.019453 2.673601 ≤ 0.06982 ∧
    1/(0.22315-0.078116)+0.907248*loss 0.078116 0.09932 2.071271 ≤ 12.3598 ∧
    0.013485/(0.22315-0.078116)+a*loss 0.078116 0.09932 2.071271 ≤ 0.11285 ∧
    1/(0.22315-0.156232)+0.907248*loss 0.156232 0.179517 1.110541 ≤ 21.1922 ∧
    0.013485/(0.22315-0.156232)+a*loss 0.156232 0.179517 1.110541 ≤ 0.22423 ∧
    (0.06982:ℝ)*39 ≤ 7.0639 ∧ (0.11285:ℝ)*39 ≤ 12.3598 ∧ (0.22423:ℝ)*39 ≤ 21.1922 := by
  norm_num [a,g,pad,rad,loss]

/-- Given the mass, Turán and pair-contact bounds, deduce the hypotheses
of the partition lemma and all three bounds on the contacts. -/
theorem contacts {d β Ω : ℝ}
    (dlo : -rad ≤ d) (dhi : d ≤ 1)
    (low : 2*max d 0-d^2-E 0 ≤ β) (high : β ≤ 4*Ω)
    (pay : 4*Ω ≤ ratio*(β+max (d^2) ((d-39*a)^2)+E 39) + 2*g*7.0639^2) :
    d ≤ rad ∧ -0.006659 ≤ β ∧ β ≤ 0.020352 ∧ 11*Ω-β ≤ 0.035718 ∧
    0.020352+(rad+a)^2+E 1 ≤ 2*0.013627 ∧
    0.020352+(rad+2*a)^2+E 2 ≤ 2*0.01376 ∧
    0.020352+(rad+39*a)^2+E 39 ≤ 2*0.026546 := by
  unfold rad at *
  unfold E ratio a g at *
  have dtop : d ≤ 0.021254 := by
    by_contra! h
    rw [max_eq_left (by linarith : 0 ≤ d)] at low
    have prod := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr dhi)
    rcases max_choice (d^2) ((d-39*0.003298)^2) with eq|eq <;>
      rw [eq] at pay <;> linarith only [dhi,h,prod,low,high,pay]
  have bot : -0.006659 ≤ β := by
    linarith only [low,le_max_right d 0,mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)]
  have mx : max (d^2) ((d-39*0.003298)^2) ≤ (0.021254+39*0.003298)^2 := by
    have m := mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)
    exact max_le (by linarith only [m]) (by linarith only [m,dlo])
  have top : β ≤ 0.020352 := by linarith only [high,pay,mx]
  refine ⟨dtop,bot,top,?_,?_,?_,?_⟩ <;> linarith only [pay,mx,bot,top]

theorem arrival_checks :
    (0.017859:ℝ)/(1-1/2980000) ≤ 0.0178591 ∧ 0.0178591+rad ≤ 0.039114 ∧
    (0.017859:ℝ)-0.020352/2 ≤ 0.007683 ∧
    0.07678*(0.078116+a-1/2980000-0.07678/2)>a ∧
    0.07678/2+a/(1-0.019453-pad)-a+1/2980000/2 ≤ 0.038468 ∧
    (2*(0.065048+rad)-1/2980000)*(0.226788-1/2980000/2)>0.017859+rad ∧
    12.3598*0.026546/39+g*12.3598^2/2 ≤ 0.00927 ∧
    21.1922*0.026546/39+g*21.1922^2/2 ≤ 0.016943 := by
  norm_num [rad,pad,a,g]

/-- The conflict bound after separating heavy-row and witness-row costs. -/
def one (z : ℝ) :=
  (0.007683+0.00927)/((z-0.103747)*max z (0.895838-z)) +
    ((0.013627+g*12.3598)/max 0.019453 (0.958234-z)+0.11285*z)/(z-0.103747)

theorem one_point {z : ℝ} (lo : 0.226788 ≤ z) : one z < 1 := by
  have d : 0 < z-0.103747 := by linarith
  unfold one g
  rw [mul_comm (z-0.103747), ← div_div, ← add_div]
  apply (div_lt_iff₀ d).mpr
  rcases le_or_gt z 0.447919 with hi|mid
  · rw [max_eq_right (by linarith : z ≤ 0.895838-z),
      max_eq_right (by linarith : 0.019453 ≤ 0.958234-z)]
    have p := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
    have h1 : (0.007683+0.00927)/(0.895838-z) ≤ 0.05657031*z+0.01250945 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    have h2 : (0.013627+0.000011213*12.3598)/(0.958234-z) ≤ 0.03687859*z+0.01045608 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    linarith only [h1,h2,lo]
  rw [max_eq_left (by linarith : 0.895838-z ≤ z)]
  rcases le_or_gt z 0.938781 with hi|last
  · rw [max_eq_right (by linarith : 0.019453 ≤ 0.958234-z)]
    have p := mul_nonneg (sub_nonneg.mpr mid.le) (sub_nonneg.mpr hi)
    have h1 : (0.007683+0.00927)/z ≤ -0.04031649*z+0.05590689 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    have h2 : (0.013627+0.000011213*12.3598)/(0.958234-z) ≤ 1.3866598*z-0.59413657 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    linarith only [h1,h2,mid,hi]
  rw [max_eq_left (by linarith : 0.958234-z ≤ 0.019453)]
  have h1 : (0.007683+0.00927)/z ≤ 0.018059 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith only [last]
  linarith only [last,h1]

theorem two_point :
    let D : ℝ := 1-0.039114-2*0.291836-0.202964
    let f := 1-a-2*(0.226788+0.038468)
    0 < D ∧ 0 < f ∧ (0.007683+0.016943)/(D*(1-2*0.291836))+
      ((0.01376+2*g*21.1922)/f+0.22423*(2*(0.226788-0.039647)))/D + g/f^2 < 1 := by
  norm_num [a,g]

#print axioms contacts
#print axioms one_point
#print axioms two_point
end
end CaseC
