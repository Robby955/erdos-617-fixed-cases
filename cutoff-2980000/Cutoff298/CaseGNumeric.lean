module

public import Cutoff298.Sharp
public import Cutoff298.Supports
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Davis617
namespace CaseG
noncomputable section

def E (h : ℝ) := (282+h)^2/2980000
def g : ℝ := 0.000011029
def a : ℝ := 0.00327
def rad : ℝ := 0.022855
def pad : ℝ := 0.0032704
def ratio : ℝ := 2*4.8191/36
def loss (v T L : ℝ) :=
  (L/(1-v-pad) + (v+pad)*(1/(T-v)-1/(0.235068-v)))/(1-v-pad)

set_option maxHeartbeats 2500000 in
theorem log_checks :
    Real.log (Sharp617.odds 0 pad 0.235068/Sharp617.odds 0 pad 0.05883) ≤ 1.593371 ∧
    Real.log (Sharp617.odds 0.078042 pad 0.235068/Sharp617.odds 0.078042 pad 0.095655) ≤ 2.355861 ∧
    Real.log (Sharp617.odds 0.156084 pad 0.235068/Sharp617.odds 0.156084 pad 0.189238) ≤ 0.926521 := by
  unfold Sharp617.odds pad
  refine ⟨?_,?_,?_⟩ <;>
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr <;>
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20) <;>
    norm_num [Finset.sum_range_succ,Nat.factorial]

theorem row_checks :
    51*0.019294 ≤ (1:ℝ) ∧ (1:ℝ) < 52*0.019294 ∧
    a*a+1/2980000 ≤ g ∧ g < 0.05883^2 ∧
    2*a*(1-0.235068-a-1/2980000) > a ∧ a+1/2980000 ≤ pad ∧
    0.34329*(1/(1-0.05883-pad)-1) < rad ∧ 0.235068+a/(1-0.05883-pad)<0.238822 ∧
    0.34329*((0.095655+pad)/(1-0.095655-pad))<0.037689 ∧ 0.34329*((0.189238+pad)/(1-0.189238-pad))<0.081842 ∧
    1/0.235068 +0.34329*loss 0 0.05883 1.593371 ≤ 4.8191 ∧
    0.019294/0.235068+a*loss 0 0.05883 1.593371 ≤ 0.08746 ∧
    1/(0.235068-0.078042)+0.34329*loss 0.078042 0.095655 2.355861 ≤ 8.8583 ∧
    0.019294/(0.235068-0.078042)+a*loss 0.078042 0.095655 2.355861 ≤ 0.14659 ∧
    1/(0.235068-0.156084)+0.34329*loss 0.156084 0.189238 0.926521 ≤ 14.2498 ∧
    0.019294/(0.235068-0.156084)+a*loss 0.156084 0.189238 0.926521 ≤ 0.25942 ∧
    (0.08746:ℝ)*36 ≤ 4.8191 ∧ (0.14659:ℝ)*36 ≤ 8.8583 ∧ (0.25942:ℝ)*36 ≤ 14.2498 := by
  norm_num [a,g,pad,rad,loss]

/-- Given the mass, Turán and pair-contact bounds, deduce the hypotheses
of the partition lemma and all three bounds on the contacts. -/
theorem contacts {d β Ω : ℝ}
    (dlo : -rad ≤ d) (dhi : d ≤ 1)
    (low : 2*max d 0-d^2-E 0 ≤ β) (high : β ≤ 4*Ω)
    (pay : 4*Ω ≤ ratio*(β+max (d^2) ((d-36*a)^2)+E 36) + 2*g*4.8191^2) :
    d ≤ rad ∧ -0.027209 ≤ β ∧ β ≤ 0.020332 ∧ 11.4*Ω-β ≤ 0.04888 ∧
    0.020332+(rad+a)^2+E 1 ≤ 2*0.023946 ∧
    0.020332+(rad+2*a)^2+E 2 ≤ 2*0.024131 ∧
    0.020332+(rad+36*a)^2+E 36 ≤ 2*0.037014 := by
  unfold rad at *
  unfold E ratio a g at *
  have dtop : d ≤ 0.022855 := by
    by_contra! h
    rw [max_eq_left (by linarith : 0 ≤ d)] at low
    have prod := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr dhi)
    rcases max_choice (d^2) ((d-36*0.00327)^2) with eq|eq <;>
      rw [eq] at pay <;> linarith only [dhi,h,prod,low,high,pay]
  have bot : -0.027209 ≤ β := by
    linarith only [low,le_max_right d 0,mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)]
  have mx : max (d^2) ((d-36*0.00327)^2) ≤ (0.022855+36*0.00327)^2 := by
    have m := mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)
    exact max_le (by linarith only [m]) (by linarith only [m,dlo])
  have top : β ≤ 0.020332 := by linarith only [high,pay,mx]
  refine ⟨dtop,bot,top,?_,?_,?_,?_⟩ <;> linarith only [pay,mx,bot,top]

theorem arrival_checks :
    (0.02444:ℝ)/(1-1/2980000) ≤ 0.0244401 ∧ 0.0244401+rad ≤ 0.047296 ∧
    (0.02444:ℝ)-0.020332/2 ≤ 0.014274 ∧
    0.074055*(0.078042+a-1/2980000-0.074055/2)>a ∧
    0.074055/2+a/(1-0.05883-pad)-a+1/2980000/2 ≤ 0.037245 ∧
    (2*(0.076404+rad)-1/2980000)*(0.238822-1/2980000/2)>0.02444+rad ∧
    8.8583*0.037014/36+g*8.8583^2/2 ≤ 0.009541 ∧
    14.2498*0.037014/36+g*14.2498^2/2 ≤ 0.015771 := by
  norm_num [rad,pad,a,g]

/-- The conflict bound after separating heavy-row and witness-row costs. -/
def one (z : ℝ) :=
  (0.014274+0.009541)/((z-0.037689)*max z (0.8763-z)) +
    ((0.023946+g*8.8583)/max 0.05883 (0.959485-z)+0.14659*z)/(z-0.037689)

theorem one_point {z : ℝ} (lo : 0.238822 ≤ z) : one z < 1 := by
  have d : 0 < z-0.037689 := by linarith
  unfold one g
  rw [mul_comm (z-0.037689), ← div_div, ← add_div]
  apply (div_lt_iff₀ d).mpr
  rcases le_or_gt z 0.43815 with hi|mid
  · rw [max_eq_right (by linarith : z ≤ 0.8763-z),
      max_eq_right (by linarith : 0.05883 ≤ 0.959485-z)]
    have p := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
    have h1 : (0.014274+0.009541)/(0.8763-z) ≤ 0.08526339*z+0.01699538 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    have h2 : (0.023946+0.000011029*8.8583)/(0.959485-z) ≤ 0.06399591*z+0.01807968 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    linarith only [h1,h2,lo]
  rw [max_eq_left (by linarith : 0.8763-z ≤ z)]
  rcases le_or_gt z 0.900655 with hi|last
  · rw [max_eq_right (by linarith : 0.05883 ≤ 0.959485-z)]
    have p := mul_nonneg (sub_nonneg.mpr mid.le) (sub_nonneg.mpr hi)
    have h1 : (0.014274+0.009541)/z ≤ -0.06034889*z+0.0807954 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    have h2 : (0.023946+0.000011029*8.8583)/(0.959485-z) ≤ 0.7839449*z-0.29736597 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    linarith only [h1,h2,mid,hi]
  rw [max_eq_left (by linarith : 0.959485-z ≤ 0.05883)]
  have h1 : (0.014274+0.009541)/z ≤ 0.026442 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith only [last]
  linarith only [last,h1]

theorem two_point :
    let D : ℝ := 1-0.047296-2*0.315226-0.081842
    let f := 1-a-2*(0.238822+0.037245)
    0 < D ∧ 0 < f ∧ (0.014274+0.015771)/(D*(1-2*0.315226))+
      ((0.024131+2*g*14.2498)/f+0.25942*(2*(0.238822-0.040796)))/D + g/f^2 < 1 := by
  norm_num [a,g]

#print axioms contacts
#print axioms one_point
#print axioms two_point
end
end CaseG
