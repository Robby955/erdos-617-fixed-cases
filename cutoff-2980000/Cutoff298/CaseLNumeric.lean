module

public import Cutoff298.Sharp
public import Cutoff298.Supports
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Davis617
namespace CaseL
noncomputable section

def E (h : ℝ) := (356+h)^2/2980000
def g : ℝ := 0.000001874
def a : ℝ := 0.00124
def rad : ℝ := 0.034588
def pad : ℝ := 0.0012404
def ratio : ℝ := 2*4.3226/26
def loss (v T L : ℝ) :=
  (L/(1-v-pad) + (v+pad)*(1/(T-v)-1/(0.232685-v)))/(1-v-pad)

set_option maxHeartbeats 2500000 in
theorem log_checks :
    Real.log (Sharp617.odds 0 pad 0.232685/Sharp617.odds 0 pad 0.060491) ≤ 1.549951 ∧
    Real.log (Sharp617.odds 0.054311 pad 0.232685/Sharp617.odds 0.054311 pad 0.060748) ≤ 3.524311 ∧
    Real.log (Sharp617.odds 0.108622 pad 0.232685/Sharp617.odds 0.108622 pad 0.190151) ≤ 0.473871 := by
  unfold Sharp617.odds pad
  refine ⟨?_,?_,?_⟩ <;>
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr <;>
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20) <;>
    norm_num [Finset.sum_range_succ,Nat.factorial]

theorem row_checks :
    30*0.032496 ≤ (1:ℝ) ∧ (1:ℝ) < 31*0.032496 ∧
    a*a+1/2980000 ≤ g ∧ g < 0.060491^2 ∧
    2*a*(1-0.232685-a-1/2980000) > a ∧ a+1/2980000 ≤ pad ∧
    0.015835*(1/(1-0.060491-pad)-1) < rad ∧ 0.232685+a/(1-0.060491-pad)<0.234257 ∧
    0.015835*((0.060748+pad)/(1-0.060748-pad))<0.001047 ∧ 0.015835*((0.190151+pad)/(1-0.190151-pad))<0.003749 ∧
    1/0.232685 +0.015835*loss 0 0.060491 1.549951 ≤ 4.3226 ∧
    0.032496/0.232685+a*loss 0 0.060491 1.549951 ≤ 0.14161 ∧
    1/(0.232685-0.054311)+0.015835*loss 0.054311 0.060748 3.524311 ≤ 5.8083 ∧
    0.032496/(0.232685-0.054311)+a*loss 0.054311 0.060748 3.524311 ≤ 0.19801 ∧
    1/(0.232685-0.108622)+0.015835*loss 0.108622 0.190151 0.473871 ≤ 8.0782 ∧
    0.032496/(0.232685-0.108622)+a*loss 0.108622 0.190151 0.473871 ≤ 0.26332 ∧
    (0.14161:ℝ)*26 ≤ 4.3226 ∧ (0.19801:ℝ)*26 ≤ 5.8083 ∧ (0.26332:ℝ)*26 ≤ 8.0782 := by
  norm_num [a,g,pad,rad,loss]

/-- Given the mass, Turán and pair-contact bounds, deduce the hypotheses
of the partition lemma and all three bounds on the contacts. -/
theorem contacts {d β Ω : ℝ}
    (dlo : -rad ≤ d) (dhi : d ≤ 1)
    (low : 2*max d 0-d^2-E 0 ≤ β) (high : β ≤ 4*Ω)
    (pay : 4*Ω ≤ ratio*(β+max (d^2) ((d-26*a)^2)+E 26) + 2*g*4.3226^2) :
    d ≤ rad ∧ -0.043726 ≤ β ∧ β ≤ 0.026723 ∧ 12*Ω-β ≤ 0.05362 ∧
    0.026723+(rad+a)^2+E 1 ≤ 2*0.035388 ∧
    0.026723+(rad+2*a)^2+E 2 ≤ 2*0.035553 ∧
    0.026723+(rad+26*a)^2+E 26 ≤ 2*0.040079 := by
  unfold rad at *
  unfold E ratio a g at *
  have dtop : d ≤ 0.034588 := by
    by_contra! h
    rw [max_eq_left (by linarith : 0 ≤ d)] at low
    have prod := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr dhi)
    rcases max_choice (d^2) ((d-26*0.00124)^2) with eq|eq <;>
      rw [eq] at pay <;> linarith only [dhi,h,prod,low,high,pay]
  have bot : -0.043726 ≤ β := by
    linarith only [low,le_max_right d 0,mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)]
  have mx : max (d^2) ((d-26*0.00124)^2) ≤ (0.034588+26*0.00124)^2 := by
    have m := mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)
    exact max_le (by linarith only [m]) (by linarith only [m,dlo])
  have top : β ≤ 0.026723 := by linarith only [high,pay,mx]
  refine ⟨dtop,bot,top,?_,?_,?_,?_⟩ <;> linarith only [pay,mx,bot,top]

theorem arrival_checks :
    (0.02681:ℝ)/(1-1/2980000) ≤ 0.0268101 ∧ 0.0268101+rad ≤ 0.061399 ∧
    (0.02681:ℝ)-0.026723/2 ≤ 0.013449 ∧
    0.079286*(0.054311+a-1/2980000-0.079286/2)>a ∧
    0.079286/2+a/(1-0.060491-pad)-a+1/2980000/2 ≤ 0.039725 ∧
    (2*(0.09676+rad)-1/2980000)*(0.234257-1/2980000/2)>0.02681+rad ∧
    5.8083*0.040079/26+g*5.8083^2/2 ≤ 0.008986 ∧
    8.0782*0.040079/26+g*8.0782^2/2 ≤ 0.012514 := by
  norm_num [rad,pad,a,g]

/-- The conflict bound after separating heavy-row and witness-row costs. -/
def one (z : ℝ) :=
  (0.013449+0.008986)/((z-0.001047)*max z (0.841841-z)) +
    ((0.035388+g*5.8083)/max 0.060491 (0.959035-z)+0.19801*z)/(z-0.001047)

theorem one_point {z : ℝ} (lo : 0.234257 ≤ z) : one z < 1 := by
  have d : 0 < z-0.001047 := by linarith
  unfold one g
  rw [mul_comm (z-0.001047), ← div_div, ← add_div]
  apply (div_lt_iff₀ d).mpr
  rcases le_or_gt z 0.4209205 with hi|mid
  · rw [max_eq_right (by linarith : z ≤ 0.841841-z),
      max_eq_right (by linarith : 0.060491 ≤ 0.959035-z)]
    have p := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
    have h1 : (0.013449+0.008986)/(0.841841-z) ≤ 0.08772426*z+0.01637492 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    have h2 : (0.035388+0.000001874*5.8083)/(0.959035-z) ≤ 0.09076322*z+0.02757909 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    linarith only [h1,h2,lo]
  rw [max_eq_left (by linarith : 0.841841-z ≤ z)]
  rcases le_or_gt z 0.898544 with hi|last
  · rw [max_eq_right (by linarith : 0.060491 ≤ 0.959035-z)]
    have p := mul_nonneg (sub_nonneg.mpr mid.le) (sub_nonneg.mpr hi)
    have h1 : (0.013449+0.008986)/z ≤ -0.05931802*z+0.07826803 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    have h2 : (0.035388+0.000001874*5.8083)/(0.959035-z) ≤ 1.08748712*z-0.39196243 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    linarith only [h1,h2,mid,hi]
  rw [max_eq_left (by linarith : 0.959035-z ≤ 0.060491)]
  have h1 : (0.013449+0.008986)/z ≤ 0.024969 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith only [last]
  linarith only [last,h1]

theorem two_point :
    let D : ℝ := 1-0.061399-2*0.331017-0.003749
    let f := 1-a-2*(0.234257+0.039725)
    0 < D ∧ 0 < f ∧ (0.013449+0.012514)/(D*(1-2*0.331017))+
      ((0.035553+2*g*8.0782)/f+0.26332*(2*(0.234257-0.014585)))/D + g/f^2 < 1 := by
  norm_num [a,g]

#print axioms contacts
#print axioms one_point
#print axioms two_point
end
end CaseL
