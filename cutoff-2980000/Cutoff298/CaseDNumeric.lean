module

public import Cutoff298.Sharp
public import Cutoff298.Supports
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Davis617
namespace CaseD
noncomputable section

def E (h : ℝ) := (175+h)^2/2980000
def g : ℝ := 0.000011213
def a : ℝ := 0.003298
def rad : ℝ := 0.021523
def pad : ℝ := 0.0032984
def ratio : ℝ := 2*6.5284/36
def loss (v T L : ℝ) :=
  (L/(1-v-pad) + (v+pad)*(1/(T-v)-1/(0.227307-v)))/(1-v-pad)

set_option maxHeartbeats 2500000 in
theorem log_checks :
    Real.log (Sharp617.odds 0 pad 0.227307/Sharp617.odds 0 pad 0.022897) ≤ 2.530911 ∧
    Real.log (Sharp617.odds 0.078203 pad 0.227307/Sharp617.odds 0.078203 pad 0.100545) ≤ 2.050691 ∧
    Real.log (Sharp617.odds 0.156406 pad 0.227307/Sharp617.odds 0.156406 pad 0.181223) ≤ 1.107931 := by
  unfold Sharp617.odds pad
  refine ⟨?_,?_,?_⟩ <;>
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr <;>
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20) <;>
    norm_num [Finset.sum_range_succ,Nat.factorial]

theorem row_checks :
    67*0.014858 ≤ (1:ℝ) ∧ (1:ℝ) < 68*0.014858 ∧
    a*a+1/2980000 ≤ g ∧ g < 0.022897^2 ∧
    2*a*(1-0.227307-a-1/2980000) > a ∧ a+1/2980000 ≤ pad ∧
    0.795116*(1/(1-0.022897-pad)-1) < rad ∧ 0.227307+a/(1-0.022897-pad)<0.230961 ∧
    0.795116*((0.100545+pad)/(1-0.100545-pad))<0.092136 ∧ 0.795116*((0.181223+pad)/(1-0.181223-pad))<0.179914 ∧
    1/0.227307 +0.795116*loss 0 0.022897 2.530911 ≤ 6.5284 ∧
    0.014858/0.227307+a*loss 0 0.022897 2.530911 ≤ 0.0742 ∧
    1/(0.227307-0.078203)+0.795116*loss 0.078203 0.100545 2.050691 ≤ 11.3242 ∧
    0.014858/(0.227307-0.078203)+a*loss 0.078203 0.100545 2.050691 ≤ 0.11881 ∧
    1/(0.227307-0.156406)+0.795116*loss 0.156406 0.181223 1.107931 ≤ 19.3097 ∧
    0.014858/(0.227307-0.156406)+a*loss 0.156406 0.181223 1.107931 ≤ 0.23116 ∧
    (0.0742:ℝ)*36 ≤ 6.5284 ∧ (0.11881:ℝ)*36 ≤ 11.3242 ∧ (0.23116:ℝ)*36 ≤ 19.3097 := by
  norm_num [a,g,pad,rad,loss]

/-- Given the mass, Turán and pair-contact bounds, deduce the hypotheses
of the partition lemma and all three bounds on the contacts. -/
theorem contacts {d β Ω : ℝ}
    (dlo : -rad ≤ d) (dhi : d ≤ 1)
    (low : 2*max d 0-d^2-E 0 ≤ β) (high : β ≤ 4*Ω)
    (pay : 4*Ω ≤ ratio*(β+max (d^2) ((d-36*a)^2)+E 36) + 2*g*6.5284^2) :
    d ≤ rad ∧ -0.010741 ≤ β ∧ β ≤ 0.021197 ∧ 11*Ω-β ≤ 0.037178 ∧
    0.021197+(rad+a)^2+E 1 ≤ 2*0.016104 ∧
    0.021197+(rad+2*a)^2+E 2 ≤ 2*0.016251 ∧
    0.021197+(rad+36*a)^2+E 36 ≤ 2*0.027904 := by
  unfold rad at *
  unfold E ratio a g at *
  have dtop : d ≤ 0.021523 := by
    by_contra! h
    rw [max_eq_left (by linarith : 0 ≤ d)] at low
    have prod := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr dhi)
    rcases max_choice (d^2) ((d-36*0.003298)^2) with eq|eq <;>
      rw [eq] at pay <;> linarith only [dhi,h,prod,low,high,pay]
  have bot : -0.010741 ≤ β := by
    linarith only [low,le_max_right d 0,mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)]
  have mx : max (d^2) ((d-36*0.003298)^2) ≤ (0.021523+36*0.003298)^2 := by
    have m := mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)
    exact max_le (by linarith only [m]) (by linarith only [m,dlo])
  have top : β ≤ 0.021197 := by linarith only [high,pay,mx]
  refine ⟨dtop,bot,top,?_,?_,?_,?_⟩ <;> linarith only [pay,mx,bot,top]

theorem arrival_checks :
    (0.018589:ℝ)/(1-1/2980000) ≤ 0.0185891 ∧ 0.0185891+rad ≤ 0.040113 ∧
    (0.018589:ℝ)-0.021197/2 ≤ 0.007991 ∧
    0.076286*(0.078203+a-1/2980000-0.076286/2)>a ∧
    0.076286/2+a/(1-0.022897-pad)-a+1/2980000/2 ≤ 0.038233 ∧
    (2*(0.06546+rad)-1/2980000)*(0.230961-1/2980000/2)>0.018589+rad ∧
    11.3242*0.027904/36+g*11.3242^2/2 ≤ 0.009497 ∧
    19.3097*0.027904/36+g*19.3097^2/2 ≤ 0.017058 := by
  norm_num [rad,pad,a,g]

/-- The conflict bound after separating heavy-row and witness-row costs. -/
def one (z : ℝ) :=
  (0.007991+0.009497)/((z-0.092136)*max z (0.894427-z)) +
    ((0.016104+g*11.3242)/max 0.022897 (0.958469-z)+0.11881*z)/(z-0.092136)

theorem one_point {z : ℝ} (lo : 0.230961 ≤ z) : one z < 1 := by
  have d : 0 < z-0.092136 := by linarith
  unfold one g
  rw [mul_comm (z-0.092136), ← div_div, ← add_div]
  apply (div_lt_iff₀ d).mpr
  rcases le_or_gt z 0.4472135 with hi|mid
  · rw [max_eq_right (by linarith : z ≤ 0.894427-z),
      max_eq_right (by linarith : 0.022897 ≤ 0.958469-z)]
    have p := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
    have h1 : (0.007991+0.009497)/(0.894427-z) ≤ 0.05893952*z+0.01274582 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    have h2 : (0.016104+0.000011213*11.3242)/(0.958469-z) ≤ 0.04363842*z+0.01223161 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    linarith only [h1,h2,lo]
  rw [max_eq_left (by linarith : 0.894427-z ≤ z)]
  rcases le_or_gt z 0.935572 with hi|last
  · rw [max_eq_right (by linarith : 0.022897 ≤ 0.958469-z)]
    have p := mul_nonneg (sub_nonneg.mpr mid.le) (sub_nonneg.mpr hi)
    have h1 : (0.007991+0.009497)/z ≤ -0.04179728*z+0.05779668 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    have h2 : (0.016104+0.000011213*11.3242)/(0.958469-z) ≤ 1.38652633*z-0.58832599 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    linarith only [h1,h2,mid,hi]
  rw [max_eq_left (by linarith : 0.958469-z ≤ 0.022897)]
  have h1 : (0.007991+0.009497)/z ≤ 0.018693 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith only [last]
  linarith only [last,h1]

theorem two_point :
    let D : ℝ := 1-0.040113-2*0.296421-0.179914
    let f := 1-a-2*(0.230961+0.038233)
    0 < D ∧ 0 < f ∧ (0.007991+0.017058)/(D*(1-2*0.296421))+
      ((0.016251+2*g*19.3097)/f+0.23116*(2*(0.230961-0.039969)))/D + g/f^2 < 1 := by
  norm_num [a,g]

#print axioms contacts
#print axioms one_point
#print axioms two_point
end
end CaseD
