module

public import Cutoff298.Sharp
public import Cutoff298.Supports
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Davis617
namespace CaseI
noncomputable section

def E (h : ℝ) := (323+h)^2/2980000
def g : ℝ := 0.000008544
def a : ℝ := 0.002865
def rad : ℝ := 0.026367
def pad : ℝ := 0.0028654
def ratio : ℝ := 2*4.4613/40
def loss (v T L : ℝ) :=
  (L/(1-v-pad) + (v+pad)*(1/(T-v)-1/(0.234652-v)))/(1-v-pad)

set_option maxHeartbeats 2500000 in
theorem log_checks :
    Real.log (Sharp617.odds 0 pad 0.234652/Sharp617.odds 0 pad 0.081987) ≤ 1.234051 ∧
    Real.log (Sharp617.odds 0.073453 pad 0.234652/Sharp617.odds 0.073453 pad 0.082387) ≤ 3.074851 ∧
    Real.log (Sharp617.odds 0.146906 pad 0.234652/Sharp617.odds 0.146906 pad 0.187535) ≤ 0.829931 := by
  unfold Sharp617.odds pad
  refine ⟨?_,?_,?_⟩ <;>
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr <;>
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20) <;>
    norm_num [Finset.sum_range_succ,Nat.factorial]

theorem row_checks :
    45*0.022182 ≤ (1:ℝ) ∧ (1:ℝ) < 46*0.022182 ∧
    a*a+1/2980000 ≤ g ∧ g < 0.081987^2 ∧
    2*a*(1-0.234652-a-1/2980000) > a ∧ a+1/2980000 ≤ pad ∧
    0.15792*(1/(1-0.081987-pad)-1) < rad ∧ 0.234652+a/(1-0.081987-pad)<0.238182 ∧
    0.15792*((0.082387+pad)/(1-0.082387-pad))<0.014718 ∧ 0.15792*((0.187535+pad)/(1-0.187535-pad))<0.03714 ∧
    1/0.234652 +0.15792*loss 0 0.081987 1.234051 ≤ 4.4613 ∧
    0.022182/0.234652+a*loss 0 0.081987 1.234051 ≤ 0.09816 ∧
    1/(0.234652-0.073453)+0.15792*loss 0.073453 0.082387 3.074851 ≤ 8.1522 ∧
    0.022182/(0.234652-0.073453)+a*loss 0.073453 0.082387 3.074851 ≤ 0.17296 ∧
    1/(0.234652-0.146906)+0.15792*loss 0.146906 0.187535 0.829931 ≤ 11.9455 ∧
    0.022182/(0.234652-0.146906)+a*loss 0.146906 0.187535 0.829931 ≤ 0.26276 ∧
    (0.09816:ℝ)*40 ≤ 4.4613 ∧ (0.17296:ℝ)*40 ≤ 8.1522 ∧ (0.26276:ℝ)*40 ≤ 11.9455 := by
  norm_num [a,g,pad,rad,loss]

/-- Given the mass, Turán and pair-contact bounds, deduce the hypotheses
of the partition lemma and all three bounds on the contacts. -/
theorem contacts {d β Ω : ℝ}
    (dlo : -rad ≤ d) (dhi : d ≤ 1)
    (low : 2*max d 0-d^2-E 0 ≤ β) (high : β ≤ 4*Ω)
    (pay : 4*Ω ≤ ratio*(β+max (d^2) ((d-40*a)^2)+E 40) + 2*g*4.4613^2) :
    d ≤ rad ∧ -0.035705 ≤ β ∧ β ≤ 0.018839 ∧ 12*Ω-β ≤ 0.055722 ∧
    0.018839+(rad+a)^2+E 1 ≤ 2*0.027461 ∧
    0.018839+(rad+2*a)^2+E 2 ≤ 2*0.027657 ∧
    0.018839+(rad+40*a)^2+E 40 ≤ 2*0.041465 := by
  unfold rad at *
  unfold E ratio a g at *
  have dtop : d ≤ 0.026367 := by
    by_contra! h
    rw [max_eq_left (by linarith : 0 ≤ d)] at low
    have prod := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr dhi)
    rcases max_choice (d^2) ((d-40*0.002865)^2) with eq|eq <;>
      rw [eq] at pay <;> linarith only [dhi,h,prod,low,high,pay]
  have bot : -0.035705 ≤ β := by
    linarith only [low,le_max_right d 0,mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)]
  have mx : max (d^2) ((d-40*0.002865)^2) ≤ (0.026367+40*0.002865)^2 := by
    have m := mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)
    exact max_le (by linarith only [m]) (by linarith only [m,dlo])
  have top : β ≤ 0.018839 := by linarith only [high,pay,mx]
  refine ⟨dtop,bot,top,?_,?_,?_,?_⟩ <;> linarith only [pay,mx,bot,top]

theorem arrival_checks :
    (0.027861:ℝ)/(1-1/2980000) ≤ 0.0278611 ∧ 0.0278611+rad ≤ 0.054229 ∧
    (0.027861:ℝ)-0.018839/2 ≤ 0.018442 ∧
    0.067573*(0.073453+a-1/2980000-0.067573/2)>a ∧
    0.067573/2+a/(1-0.081987-pad)-a+1/2980000/2 ≤ 0.034053 ∧
    (2*(0.087497+rad)-1/2980000)*(0.238182-1/2980000/2)>0.027861+rad ∧
    8.1522*0.041465/40+g*8.1522^2/2 ≤ 0.008735 ∧
    11.9455*0.041465/40+g*11.9455^2/2 ≤ 0.012993 := by
  norm_num [rad,pad,a,g]

/-- The conflict bound after separating heavy-row and witness-row costs. -/
def one (z : ℝ) :=
  (0.018442+0.008735)/((z-0.014718)*max z (0.858274-z)) +
    ((0.027461+g*8.1522)/max 0.081987 (0.963082-z)+0.17296*z)/(z-0.014718)

theorem one_point {z : ℝ} (lo : 0.238182 ≤ z) : one z < 1 := by
  have d : 0 < z-0.014718 := by linarith
  unfold one g
  rw [mul_comm (z-0.014718), ← div_div, ← add_div]
  apply (div_lt_iff₀ d).mpr
  rcases le_or_gt z 0.429137 with hi|mid
  · rw [max_eq_right (by linarith : z ≤ 0.858274-z),
      max_eq_right (by linarith : 0.081987 ≤ 0.963082-z)]
    have p := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
    have h1 : (0.018442+0.008735)/(0.858274-z) ≤ 0.10212909*z+0.01950206 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    have h2 : (0.027461+0.000008544*8.1522)/(0.963082-z) ≤ 0.07112821*z+0.0210371 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    linarith only [h1,h2,lo]
  rw [max_eq_left (by linarith : 0.858274-z ≤ z)]
  rcases le_or_gt z 0.881095 with hi|last
  · rw [max_eq_right (by linarith : 0.081987 ≤ 0.963082-z)]
    have p := mul_nonneg (sub_nonneg.mpr mid.le) (sub_nonneg.mpr hi)
    have h1 : (0.018442+0.008735)/z ≤ -0.07187582*z+0.09417401 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    have h2 : (0.027461+0.000008544*8.1522)/(0.963082-z) ≤ 0.62889043*z-0.21831931 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    linarith only [h1,h2,mid,hi]
  rw [max_eq_left (by linarith : 0.963082-z ≤ 0.081987)]
  have h1 : (0.018442+0.008735)/z ≤ 0.030845 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith only [last]
  linarith only [last,h1]

theorem two_point :
    let D : ℝ := 1-0.054229-2*0.325679-0.03714
    let f := 1-a-2*(0.238182+0.034053)
    0 < D ∧ 0 < f ∧ (0.018442+0.012993)/(D*(1-2*0.325679))+
      ((0.027657+2*g*11.9455)/f+0.26276*(2*(0.238182-0.039399)))/D + g/f^2 < 1 := by
  norm_num [a,g]

#print axioms contacts
#print axioms one_point
#print axioms two_point
end
end CaseI
