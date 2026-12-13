module

public import Cutoff298.Sharp
public import Cutoff298.Supports
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Davis617
namespace CaseH
noncomputable section

def E (h : ℝ) := (301+h)^2/2980000
def g : ℝ := 0.000009977
def a : ℝ := 0.003105
def rad : ℝ := 0.024605
def pad : ℝ := 0.0031054
def ratio : ℝ := 2*4.4587/34
def loss (v T L : ℝ) :=
  (L/(1-v-pad) + (v+pad)*(1/(T-v)-1/(0.23957-v)))/(1-v-pad)

set_option maxHeartbeats 2500000 in
theorem log_checks :
    Real.log (Sharp617.odds 0 pad 0.23957/Sharp617.odds 0 pad 0.089669) ≤ 1.163321 ∧
    Real.log (Sharp617.odds 0.076186 pad 0.23957/Sharp617.odds 0.076186 pad 0.121833) ≤ 1.419671 ∧
    Real.log (Sharp617.odds 0.152372 pad 0.23957/Sharp617.odds 0.152372 pad 0.189564) ≤ 0.916031 := by
  unfold Sharp617.odds pad
  refine ⟨?_,?_,?_⟩ <;>
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr <;>
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20) <;>
    norm_num [Finset.sum_range_succ,Nat.factorial]

theorem row_checks :
    44*0.022395 ≤ (1:ℝ) ∧ (1:ℝ) < 45*0.022395 ∧
    a*a+1/2980000 ≤ g ∧ g < 0.089669^2 ∧
    2*a*(1-0.23957-a-1/2980000) > a ∧ a+1/2980000 ≤ pad ∧
    0.23865*(1/(1-0.089669-pad)-1) < rad ∧ 0.23957+a/(1-0.089669-pad)<0.243393 ∧
    0.23865*((0.121833+pad)/(1-0.121833-pad))<0.034074 ∧ 0.23865*((0.189564+pad)/(1-0.189564-pad))<0.056954 ∧
    1/0.23957 +0.23865*loss 0 0.089669 1.163321 ≤ 4.4587 ∧
    0.022395/0.23957+a*loss 0 0.089669 1.163321 ≤ 0.09719 ∧
    1/(0.23957-0.076186)+0.23865*loss 0.076186 0.121833 1.419671 ≤ 6.8447 ∧
    0.022395/(0.23957-0.076186)+a*loss 0.076186 0.121833 1.419671 ≤ 0.1465 ∧
    1/(0.23957-0.152372)+0.23865*loss 0.152372 0.189564 0.916031 ≤ 12.4522 ∧
    0.022395/(0.23957-0.152372)+a*loss 0.152372 0.189564 0.916031 ≤ 0.26964 ∧
    (0.09719:ℝ)*34 ≤ 4.4587 ∧ (0.1465:ℝ)*34 ≤ 6.8447 ∧ (0.26964:ℝ)*34 ≤ 12.4522 := by
  norm_num [a,g,pad,rad,loss]

/-- Given the mass, Turán and pair-contact bounds, deduce the hypotheses
of the partition lemma and all three bounds on the contacts. -/
theorem contacts {d β Ω : ℝ}
    (dlo : -rad ≤ d) (dhi : d ≤ 1)
    (low : 2*max d 0-d^2-E 0 ≤ β) (high : β ≤ 4*Ω)
    (pay : 4*Ω ≤ ratio*(β+max (d^2) ((d-34*a)^2)+E 34) + 2*g*4.4587^2) :
    d ≤ rad ∧ -0.031009 ≤ β ∧ β ≤ 0.019951 ∧ 11.4*Ω-β ≤ 0.049778 ∧
    0.019951+(rad+a)^2+E 1 ≤ 2*0.025663 ∧
    0.019951+(rad+2*a)^2+E 2 ≤ 2*0.025855 ∧
    0.019951+(rad+34*a)^2+E 34 ≤ 2*0.037278 := by
  unfold rad at *
  unfold E ratio a g at *
  have dtop : d ≤ 0.024605 := by
    by_contra! h
    rw [max_eq_left (by linarith : 0 ≤ d)] at low
    have prod := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr dhi)
    rcases max_choice (d^2) ((d-34*0.003105)^2) with eq|eq <;>
      rw [eq] at pay <;> linarith only [dhi,h,prod,low,high,pay]
  have bot : -0.031009 ≤ β := by
    linarith only [low,le_max_right d 0,mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)]
  have mx : max (d^2) ((d-34*0.003105)^2) ≤ (0.024605+34*0.003105)^2 := by
    have m := mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)
    exact max_le (by linarith only [m]) (by linarith only [m,dlo])
  have top : β ≤ 0.019951 := by linarith only [high,pay,mx]
  refine ⟨dtop,bot,top,?_,?_,?_,?_⟩ <;> linarith only [pay,mx,bot,top]

theorem arrival_checks :
    (0.024889:ℝ)/(1-1/2980000) ≤ 0.0248891 ∧ 0.0248891+rad ≤ 0.049495 ∧
    (0.024889:ℝ)-0.019951/2 ≤ 0.014914 ∧
    0.070981*(0.076186+a-1/2980000-0.070981/2)>a ∧
    0.070981/2+a/(1-0.089669-pad)-a+1/2980000/2 ≤ 0.035809 ∧
    (2*(0.077224+rad)-1/2980000)*(0.243393-1/2980000/2)>0.024889+rad ∧
    6.8447*0.037278/34+g*6.8447^2/2 ≤ 0.007739 ∧
    12.4522*0.037278/34+g*12.4522^2/2 ≤ 0.014427 := by
  norm_num [rad,pad,a,g]

/-- The conflict bound after separating heavy-row and witness-row costs. -/
def one (z : ℝ) :=
  (0.014914+0.007739)/((z-0.034074)*max z (0.873281-z)) +
    ((0.025663+g*6.8447)/max 0.089669 (0.961086-z)+0.1465*z)/(z-0.034074)

theorem one_point {z : ℝ} (lo : 0.243393 ≤ z) : one z < 1 := by
  have d : 0 < z-0.034074 := by linarith
  unfold one g
  rw [mul_comm (z-0.034074), ← div_div, ← add_div]
  apply (div_lt_iff₀ d).mpr
  rcases le_or_gt z 0.4366405 with hi|mid
  · rw [max_eq_right (by linarith : z ≤ 0.873281-z),
      max_eq_right (by linarith : 0.089669 ≤ 0.961086-z)]
    have p := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
    have h1 : (0.014914+0.007739)/(0.873281-z) ≤ 0.08236418*z+0.01591668 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    have h2 : (0.025663+0.000009977*6.8447)/(0.961086-z) ≤ 0.06836322*z+0.01921366 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    linarith only [h1,h2,lo]
  rw [max_eq_left (by linarith : 0.873281-z ≤ z)]
  rcases le_or_gt z 0.871417 with hi|last
  · rw [max_eq_right (by linarith : 0.089669 ≤ 0.961086-z)]
    have p := mul_nonneg (sub_nonneg.mpr mid.le) (sub_nonneg.mpr hi)
    have h1 : (0.014914+0.007739)/z ≤ -0.05953545*z+0.0778758 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    have h2 : (0.025663+0.000009977*6.8447)/(0.961086-z) ≤ 0.5471657*z-0.1898509 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    linarith only [h1,h2,mid,hi]
  rw [max_eq_left (by linarith : 0.961086-z ≤ 0.089669)]
  have h1 : (0.014914+0.007739)/z ≤ 0.025996 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith only [last]
  linarith only [last,h1]

theorem two_point :
    let D : ℝ := 1-0.049495-2*0.320617-0.056954
    let f := 1-a-2*(0.243393+0.035809)
    0 < D ∧ 0 < f ∧ (0.014914+0.014427)/(D*(1-2*0.320617))+
      ((0.025855+2*g*12.4522)/f+0.26964*(2*(0.243393-0.040376)))/D + g/f^2 < 1 := by
  norm_num [a,g]

#print axioms contacts
#print axioms one_point
#print axioms two_point
end
end CaseH
