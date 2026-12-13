module

public import Cutoff298.Sharp
public import Cutoff298.Supports
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Davis617
namespace CaseA
noncomputable section

def E (h : ℝ) := (94+h)^2/2980000
def g : ℝ := 0.000011345
def a : ℝ := 0.003318
def rad : ℝ := 0.020717
def pad : ℝ := 0.0033184
def ratio : ℝ := 2*7.5511/42
def loss (v T L : ℝ) :=
  (L/(1-v-pad) + (v+pad)*(1/(T-v)-1/(0.219812-v)))/(1-v-pad)

set_option maxHeartbeats 2500000 in
theorem log_checks :
    Real.log (Sharp617.odds 0 pad 0.219812/Sharp617.odds 0 pad 0.016849) ≤ 2.800601 ∧
    Real.log (Sharp617.odds 0.078322 pad 0.219812/Sharp617.odds 0.078322 pad 0.098965) ≤ 2.069441 ∧
    Real.log (Sharp617.odds 0.156644 pad 0.219812/Sharp617.odds 0.156644 pad 0.179012) ≤ 1.089361 := by
  unfold Sharp617.odds pad
  refine ⟨?_,?_,?_⟩ <;>
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr <;>
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20) <;>
    norm_num [Finset.sum_range_succ,Nat.factorial]

theorem row_checks :
    85*0.011631 ≤ (1:ℝ) ∧ (1:ℝ) < 86*0.011631 ∧
    a*a+1/2980000 ≤ g ∧ g < 0.016849^2 ∧
    2*a*(1-0.219812-a-1/2980000) > a ∧ a+1/2980000 ≤ pad ∧
    1*(1/(1-0.016849-pad)-1) < rad ∧ 0.219812+a/(1-0.016849-pad)<0.223462 ∧
    1*((0.098965+pad)/(1-0.098965-pad))<0.113938 ∧ 1*((0.179012+pad)/(1-0.179012-pad))<0.222988 ∧
    1/0.219812 +1*loss 0 0.016849 2.800601 ≤ 7.5511 ∧
    0.011631/0.219812+a*loss 0 0.016849 2.800601 ≤ 0.06288 ∧
    1/(0.219812-0.078322)+1*loss 0.078322 0.098965 2.069441 ≤ 13.1996 ∧
    0.011631/(0.219812-0.078322)+a*loss 0.078322 0.098965 2.069441 ≤ 0.10255 ∧
    1/(0.219812-0.156644)+1*loss 0.156644 0.179012 1.089361 ≤ 22.8732 ∧
    0.011631/(0.219812-0.156644)+a*loss 0.156644 0.179012 1.089361 ≤ 0.2075 ∧
    (0.06288:ℝ)*42 ≤ 7.5511 ∧ (0.10255:ℝ)*42 ≤ 13.1996 ∧ (0.2075:ℝ)*42 ≤ 22.8732 := by
  norm_num [a,g,pad,rad,loss]

/-- Given the mass, Turán and pair-contact bounds, deduce the hypotheses
of the partition lemma and all three bounds on the contacts. -/
theorem contacts {d β Ω : ℝ}
    (dlo : -rad ≤ d) (dhi : d ≤ 1)
    (low : 2*max d 0-d^2-E 0 ≤ β) (high : β ≤ 4*Ω)
    (pay : 4*Ω ≤ ratio*(β+max (d^2) ((d-42*a)^2)+E 42) + 2*g*7.5511^2) :
    d ≤ rad ∧ -0.003395 ≤ β ∧ β ≤ 0.019892 ∧ 11*Ω-β ≤ 0.035072 ∧
    0.019892+(rad+a)^2+E 1 ≤ 2*0.01175 ∧
    0.019892+(rad+2*a)^2+E 2 ≤ 2*0.011867 ∧
    0.019892+(rad+42*a)^2+E 42 ≤ 2*0.025862 := by
  unfold rad at *
  unfold E ratio a g at *
  have dtop : d ≤ 0.020717 := by
    by_contra! h
    rw [max_eq_left (by linarith : 0 ≤ d)] at low
    have prod := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr dhi)
    rcases max_choice (d^2) ((d-42*0.003318)^2) with eq|eq <;>
      rw [eq] at pay <;> linarith only [dhi,h,prod,low,high,pay]
  have bot : -0.003395 ≤ β := by
    linarith only [low,le_max_right d 0,mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)]
  have mx : max (d^2) ((d-42*0.003318)^2) ≤ (0.020717+42*0.003318)^2 := by
    have m := mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)
    exact max_le (by linarith only [m]) (by linarith only [m,dlo])
  have top : β ≤ 0.019892 := by linarith only [high,pay,mx]
  refine ⟨dtop,bot,top,?_,?_,?_,?_⟩ <;> linarith only [pay,mx,bot,top]

theorem arrival_checks :
    (0.017536:ℝ)/(1-1/2980000) ≤ 0.0175361 ∧ 0.0175361+rad ≤ 0.038254 ∧
    (0.017536:ℝ)-0.019892/2 ≤ 0.00759 ∧
    0.077533*(0.078322+a-1/2980000-0.077533/2)>a ∧
    0.077533/2+a/(1-0.016849-pad)-a+1/2980000/2 ≤ 0.038836 ∧
    (2*(0.065044+rad)-1/2980000)*(0.223462-1/2980000/2)>0.017536+rad ∧
    13.1996*0.025862/42+g*13.1996^2/2 ≤ 0.009117 ∧
    22.8732*0.025862/42+g*22.8732^2/2 ≤ 0.017053 := by
  norm_num [rad,pad,a,g]

/-- The conflict bound after separating heavy-row and witness-row costs. -/
def one (z : ℝ) :=
  (0.00759+0.009117)/((z-0.113938)*max z (0.896702-z)) +
    ((0.01175+g*13.1996)/max 0.016849 (0.957846-z)+0.10255*z)/(z-0.113938)

theorem one_point {z : ℝ} (lo : 0.223462 ≤ z) : one z < 1 := by
  have d : 0 < z-0.113938 := by linarith
  unfold one g
  rw [mul_comm (z-0.113938), ← div_div, ← add_div]
  apply (div_lt_iff₀ d).mpr
  rcases le_or_gt z 0.448351 with hi|mid
  · rw [max_eq_right (by linarith : z ≤ 0.896702-z),
      max_eq_right (by linarith : 0.016849 ≤ 0.957846-z)]
    have p := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
    have h1 : (0.00759+0.009117)/(0.896702-z) ≤ 0.05534909*z+0.0124474 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    have h2 : (0.01175+0.000011345*13.1996)/(0.957846-z) ≤ 0.03180349*z+0.00909685 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    linarith only [h1,h2,lo]
  rw [max_eq_left (by linarith : 0.896702-z ≤ z)]
  rcases le_or_gt z 0.940997 with hi|last
  · rw [max_eq_right (by linarith : 0.016849 ≤ 0.957846-z)]
    have p := mul_nonneg (sub_nonneg.mpr mid.le) (sub_nonneg.mpr hi)
    have h1 : (0.00759+0.009117)/z ≤ -0.03959971*z+0.05501779 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    have h2 : (0.01175+0.000011345*13.1996)/(0.957846-z) ≤ 1.3861932*z-0.59814513 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    linarith only [h1,h2,mid,hi]
  rw [max_eq_left (by linarith : 0.957846-z ≤ 0.016849)]
  have h1 : (0.00759+0.009117)/z ≤ 0.017755 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith only [last]
  linarith only [last,h1]

theorem two_point :
    let D : ℝ := 1-0.038254-2*0.288506-0.222988
    let f := 1-a-2*(0.223462+0.038836)
    0 < D ∧ 0 < f ∧ (0.00759+0.017053)/(D*(1-2*0.288506))+
      ((0.011867+2*g*22.8732)/f+0.2075*(2*(0.223462-0.039485)))/D + g/f^2 < 1 := by
  norm_num [a,g]

#print axioms contacts
#print axioms one_point
#print axioms two_point
end
end CaseA
