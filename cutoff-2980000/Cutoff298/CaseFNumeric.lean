module

public import Cutoff298.Sharp
public import Cutoff298.Supports
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Davis617
namespace CaseF
noncomputable section

def E (h : ℝ) := (243+h)^2/2980000
def g : ℝ := 0.000011213
def a : ℝ := 0.003298
def rad : ℝ := 0.020318
def pad : ℝ := 0.0032984
def ratio : ℝ := 2*5.2168/29
def loss (v T L : ℝ) :=
  (L/(1-v-pad) + (v+pad)*(1/(T-v)-1/(0.2408-v)))/(1-v-pad)

set_option maxHeartbeats 2500000 in
theorem log_checks :
    Real.log (Sharp617.odds 0 pad 0.2408/Sharp617.odds 0 pad 0.036784) ≤ 2.117841 ∧
    Real.log (Sharp617.odds 0.078369 pad 0.2408/Sharp617.odds 0.078369 pad 0.117971) ≤ 1.561951 ∧
    Real.log (Sharp617.odds 0.156738 pad 0.2408/Sharp617.odds 0.156738 pad 0.187301) ≤ 1.080151 := by
  unfold Sharp617.odds pad
  refine ⟨?_,?_,?_⟩ <;>
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr <;>
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20) <;>
    norm_num [Finset.sum_range_succ,Nat.factorial]

theorem row_checks :
    44*0.022423 ≤ (1:ℝ) ∧ (1:ℝ) < 45*0.022423 ∧
    a*a+1/2980000 ≤ g ∧ g < 0.036784^2 ∧
    2*a*(1-0.2408-a-1/2980000) > a ∧ a+1/2980000 ≤ pad ∧
    0.481806*(1/(1-0.036784-pad)-1) < rad ∧ 0.2408+a/(1-0.036784-pad)<0.244636 ∧
    0.481806*((0.117971+pad)/(1-0.117971-pad))<0.066492 ∧ 0.481806*((0.187301+pad)/(1-0.187301-pad))<0.113457 ∧
    1/0.2408 +0.481806*loss 0 0.036784 2.117841 ≤ 5.2168 ∧
    0.022423/0.2408+a*loss 0 0.036784 2.117841 ≤ 0.10041 ∧
    1/(0.2408-0.078369)+0.481806*loss 0.078369 0.117971 1.561951 ≤ 7.867 ∧
    0.022423/(0.2408-0.078369)+a*loss 0.078369 0.117971 1.561951 ≤ 0.14976 ∧
    1/(0.2408-0.156738)+0.481806*loss 0.156738 0.187301 1.080151 ≤ 14.5452 ∧
    0.022423/(0.2408-0.156738)+a*loss 0.156738 0.187301 1.080151 ≤ 0.28488 ∧
    (0.10041:ℝ)*29 ≤ 5.2168 ∧ (0.14976:ℝ)*29 ≤ 7.867 ∧ (0.28488:ℝ)*29 ≤ 14.5452 := by
  norm_num [a,g,pad,rad,loss]

/-- Given the mass, Turán and pair-contact bounds, deduce the hypotheses
of the partition lemma and all three bounds on the contacts. -/
theorem contacts {d β Ω : ℝ}
    (dlo : -rad ≤ d) (dhi : d ≤ 1)
    (low : 2*max d 0-d^2-E 0 ≤ β) (high : β ≤ 4*Ω)
    (pay : 4*Ω ≤ ratio*(β+max (d^2) ((d-29*a)^2)+E 29) + 2*g*5.2168^2) :
    d ≤ rad ∧ -0.020228 ≤ β ∧ β ≤ 0.022462 ∧ 11*Ω-β ≤ 0.039762 ∧
    0.022462+(rad+a)^2+E 1 ≤ 2*0.0215 ∧
    0.022462+(rad+2*a)^2+E 2 ≤ 2*0.021665 ∧
    0.022462+(rad+29*a)^2+E 29 ≤ 2*0.030368 := by
  unfold rad at *
  unfold E ratio a g at *
  have dtop : d ≤ 0.020318 := by
    by_contra! h
    rw [max_eq_left (by linarith : 0 ≤ d)] at low
    have prod := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr dhi)
    rcases max_choice (d^2) ((d-29*0.003298)^2) with eq|eq <;>
      rw [eq] at pay <;> linarith only [dhi,h,prod,low,high,pay]
  have bot : -0.020228 ≤ β := by
    linarith only [low,le_max_right d 0,mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)]
  have mx : max (d^2) ((d-29*0.003298)^2) ≤ (0.020318+29*0.003298)^2 := by
    have m := mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)
    exact max_le (by linarith only [m]) (by linarith only [m,dlo])
  have top : β ≤ 0.022462 := by linarith only [high,pay,mx]
  refine ⟨dtop,bot,top,?_,?_,?_,?_⟩ <;> linarith only [pay,mx,bot,top]

theorem arrival_checks :
    (0.019881:ℝ)/(1-1/2980000) ≤ 0.0198811 ∧ 0.0198811+rad ≤ 0.0402 ∧
    (0.019881:ℝ)-0.022462/2 ≤ 0.00865 ∧
    0.07472*(0.078369+a-1/2980000-0.07472/2)>a ∧
    0.07472/2+a/(1-0.036784-pad)-a+1/2980000/2 ≤ 0.037499 ∧
    (2*(0.061979+rad)-1/2980000)*(0.244636-1/2980000/2)>0.019881+rad ∧
    7.867*0.030368/29+g*7.867^2/2 ≤ 0.008586 ∧
    14.5452*0.030368/29+g*14.5452^2/2 ≤ 0.016418 := by
  norm_num [rad,pad,a,g]

/-- The conflict bound after separating heavy-row and witness-row costs. -/
def one (z : ℝ) :=
  (0.00865+0.008586)/((z-0.066492)*max z (0.897821-z)) +
    ((0.0215+g*7.867)/max 0.036784 (0.959203-z)+0.14976*z)/(z-0.066492)

theorem one_point {z : ℝ} (lo : 0.244636 ≤ z) : one z < 1 := by
  have d : 0 < z-0.066492 := by linarith
  unfold one g
  rw [mul_comm (z-0.066492), ← div_div, ← add_div]
  apply (div_lt_iff₀ d).mpr
  rcases le_or_gt z 0.4489105 with hi|mid
  · rw [max_eq_right (by linarith : z ≤ 0.897821-z),
      max_eq_right (by linarith : 0.036784 ≤ 0.959203-z)]
    have p := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
    have h1 : (0.00865+0.008586)/(0.897821-z) ≤ 0.05878149*z+0.01200756 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    have h2 : (0.0215+0.000011213*7.867)/(0.959203-z) ≤ 0.05920448*z+0.01572806 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    linarith only [h1,h2,lo]
  rw [max_eq_left (by linarith : 0.897821-z ≤ z)]
  rcases le_or_gt z 0.922419 with hi|last
  · rw [max_eq_right (by linarith : 0.036784 ≤ 0.959203-z)]
    have p := mul_nonneg (sub_nonneg.mpr mid.le) (sub_nonneg.mpr hi)
    have h1 : (0.00865+0.008586)/z ≤ -0.04162444*z+0.05708083 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    have h2 : (0.0215+0.000011213*7.867)/(0.959203-z) ≤ 1.1501078*z-0.4739899 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    linarith only [h1,h2,mid,hi]
  rw [max_eq_left (by linarith : 0.959203-z ≤ 0.036784)]
  have h1 : (0.00865+0.008586)/z ≤ 0.018686 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith only [last]
  linarith only [last,h1]

theorem two_point :
    let D : ℝ := 1-0.0402-2*0.306615-0.113457
    let f := 1-a-2*(0.244636+0.037499)
    0 < D ∧ 0 < f ∧ (0.00865+0.016418)/(D*(1-2*0.306615))+
      ((0.021665+2*g*14.5452)/f+0.28488*(2*(0.244636-0.040869)))/D + g/f^2 < 1 := by
  norm_num [a,g]

#print axioms contacts
#print axioms one_point
#print axioms two_point
end
end CaseF
