module

public import Cutoff298.Sharp
public import Cutoff298.Supports
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Davis617
namespace CaseK
noncomputable section

def E (h : ℝ) := (348+h)^2/2980000
def g : ℝ := 0.000004662
def a : ℝ := 0.00208
def rad : ℝ := 0.032109
def pad : ℝ := 0.0020804
def ratio : ℝ := 2*4.3739/29
def loss (v T L : ℝ) :=
  (L/(1-v-pad) + (v+pad)*(1/(T-v)-1/(0.232388-v)))/(1-v-pad)

set_option maxHeartbeats 2500000 in
theorem log_checks :
    Real.log (Sharp617.odds 0 pad 0.232388/Sharp617.odds 0 pad 0.068669) ≤ 1.412921 ∧
    Real.log (Sharp617.odds 0.062827 pad 0.232388/Sharp617.odds 0.062827 pad 0.068929) ≤ 3.518131 ∧
    Real.log (Sharp617.odds 0.125654 pad 0.232388/Sharp617.odds 0.125654 pad 0.183831) ≤ 0.668351 := by
  unfold Sharp617.odds pad
  refine ⟨?_,?_,?_⟩ <;>
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr <;>
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20) <;>
    norm_num [Finset.sum_range_succ,Nat.factorial]

theorem row_checks :
    35*0.028531 ≤ (1:ℝ) ∧ (1:ℝ) < 36*0.028531 ∧
    a*a+1/2980000 ≤ g ∧ g < 0.068669^2 ∧
    2*a*(1-0.232388-a-1/2980000) > a ∧ a+1/2980000 ≤ pad ∧
    0.049115*(1/(1-0.068669-pad)-1) < rad ∧ 0.232388+a/(1-0.068669-pad)<0.234911 ∧
    0.049115*((0.068929+pad)/(1-0.068929-pad))<0.003755 ∧ 0.049115*((0.183831+pad)/(1-0.183831-pad))<0.011217 ∧
    1/0.232388 +0.049115*loss 0 0.068669 1.412921 ≤ 4.3739 ∧
    0.028531/0.232388+a*loss 0 0.068669 1.412921 ≤ 0.12577 ∧
    1/(0.232388-0.062827)+0.049115*loss 0.062827 0.068929 3.518131 ≤ 6.6338 ∧
    0.028531/(0.232388-0.062827)+a*loss 0.062827 0.068929 3.518131 ≤ 0.19945 ∧
    1/(0.232388-0.125654)+0.049115*loss 0.125654 0.183831 0.668351 ≤ 9.4685 ∧
    0.028531/(0.232388-0.125654)+a*loss 0.125654 0.183831 0.668351 ≤ 0.27152 ∧
    (0.12577:ℝ)*29 ≤ 4.3739 ∧ (0.19945:ℝ)*29 ≤ 6.6338 ∧ (0.27152:ℝ)*29 ≤ 9.4685 := by
  norm_num [a,g,pad,rad,loss]

/-- Given the mass, Turán and pair-contact bounds, deduce the hypotheses
of the partition lemma and all three bounds on the contacts. -/
theorem contacts {d β Ω : ℝ}
    (dlo : -rad ≤ d) (dhi : d ≤ 1)
    (low : 2*max d 0-d^2-E 0 ≤ β) (high : β ≤ 4*Ω)
    (pay : 4*Ω ≤ ratio*(β+max (d^2) ((d-29*a)^2)+E 29) + 2*g*4.3739^2) :
    d ≤ rad ∧ -0.04167 ≤ β ∧ β ≤ 0.024547 ∧ 12*Ω-β ≤ 0.055388 ∧
    0.024547+(rad+a)^2+E 1 ≤ 2*0.033295 ∧
    0.024547+(rad+2*a)^2+E 2 ≤ 2*0.033485 ∧
    0.024547+(rad+29*a)^2+E 29 ≤ 2*0.040393 := by
  unfold rad at *
  unfold E ratio a g at *
  have dtop : d ≤ 0.032109 := by
    by_contra! h
    rw [max_eq_left (by linarith : 0 ≤ d)] at low
    have prod := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr dhi)
    rcases max_choice (d^2) ((d-29*0.00208)^2) with eq|eq <;>
      rw [eq] at pay <;> linarith only [dhi,h,prod,low,high,pay]
  have bot : -0.04167 ≤ β := by
    linarith only [low,le_max_right d 0,mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)]
  have mx : max (d^2) ((d-29*0.00208)^2) ≤ (0.032109+29*0.00208)^2 := by
    have m := mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)
    exact max_le (by linarith only [m]) (by linarith only [m,dlo])
  have top : β ≤ 0.024547 := by linarith only [high,pay,mx]
  refine ⟨dtop,bot,top,?_,?_,?_,?_⟩ <;> linarith only [pay,mx,bot,top]

theorem arrival_checks :
    (0.027694:ℝ)/(1-1/2980000) ≤ 0.0276941 ∧ 0.0276941+rad ≤ 0.059804 ∧
    (0.027694:ℝ)-0.024547/2 ≤ 0.015421 ∧
    0.062854*(0.062827+a-1/2980000-0.062854/2)>a ∧
    0.062854/2+a/(1-0.068669-pad)-a+1/2980000/2 ≤ 0.031586 ∧
    (2*(0.095325+rad)-1/2980000)*(0.234911-1/2980000/2)>0.027694+rad ∧
    6.6338*0.040393/29+g*6.6338^2/2 ≤ 0.009343 ∧
    9.4685*0.040393/29+g*9.4685^2/2 ≤ 0.013398 := by
  norm_num [rad,pad,a,g]

/-- The conflict bound after separating heavy-row and witness-row costs. -/
def one (z : ℝ) :=
  (0.015421+0.009343)/((z-0.003755)*max z (0.844871-z)) +
    ((0.033295+g*6.6338)/max 0.068669 (0.966334-z)+0.19945*z)/(z-0.003755)

theorem one_point {z : ℝ} (lo : 0.234911 ≤ z) : one z < 1 := by
  have d : 0 < z-0.003755 := by linarith
  unfold one g
  rw [mul_comm (z-0.003755), ← div_div, ← add_div]
  apply (div_lt_iff₀ d).mpr
  rcases le_or_gt z 0.4224355 with hi|mid
  · rw [max_eq_right (by linarith : z ≤ 0.844871-z),
      max_eq_right (by linarith : 0.068669 ≤ 0.966334-z)]
    have p := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
    have h1 : (0.015421+0.009343)/(0.844871-z) ≤ 0.09610789*z+0.01802259 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    have h2 : (0.033295+0.000004662*6.6338)/(0.966334-z) ≤ 0.0837714*z+0.02588432 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    linarith only [h1,h2,lo]
  rw [max_eq_left (by linarith : 0.844871-z ≤ z)]
  rcases le_or_gt z 0.897665 with hi|last
  · rw [max_eq_right (by linarith : 0.068669 ≤ 0.966334-z)]
    have p := mul_nonneg (sub_nonneg.mpr mid.le) (sub_nonneg.mpr hi)
    have h1 : (0.015421+0.009343)/z ≤ -0.06530494*z+0.0862091 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    have h2 : (0.033295+0.000004662*6.6338)/(0.966334-z) ≤ 0.89228513*z-0.31566058 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    linarith only [h1,h2,mid,hi]
  rw [max_eq_left (by linarith : 0.966334-z ≤ 0.068669)]
  have h1 : (0.015421+0.009343)/z ≤ 0.027588 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith only [last]
  linarith only [last,h1]

theorem two_point :
    let D : ℝ := 1-0.059804-2*0.330236-0.011217
    let f := 1-a-2*(0.234911+0.031586)
    0 < D ∧ 0 < f ∧ (0.015421+0.013398)/(D*(1-2*0.330236))+
      ((0.033485+2*g*9.4685)/f+0.27152*(2*(0.234911-0.03124)))/D + g/f^2 < 1 := by
  norm_num [a,g]

#print axioms contacts
#print axioms one_point
#print axioms two_point
end
end CaseK
