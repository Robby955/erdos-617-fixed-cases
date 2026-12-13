module

public import Cutoff298.Sharp
public import Cutoff298.Supports
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Davis617
namespace CaseJ
noncomputable section

def E (h : ℝ) := (338+h)^2/2980000
def g : ℝ := 0.00000689
def a : ℝ := 0.00256
def rad : ℝ := 0.029186
def pad : ℝ := 0.0025604
def ratio : ℝ := 2*4.4125/35
def loss (v T L : ℝ) :=
  (L/(1-v-pad) + (v+pad)*(1/(T-v)-1/(0.23364-v)))/(1-v-pad)

set_option maxHeartbeats 2500000 in
theorem log_checks :
    Real.log (Sharp617.odds 0 pad 0.23364/Sharp617.odds 0 pad 0.075101) ≤ 1.323561 ∧
    Real.log (Sharp617.odds 0.069384 pad 0.23364/Sharp617.odds 0.069384 pad 0.075501) ≤ 3.478531 ∧
    Real.log (Sharp617.odds 0.138768 pad 0.23364/Sharp617.odds 0.138768 pad 0.18583) ≤ 0.761781 := by
  unfold Sharp617.odds pad
  refine ⟨?_,?_,?_⟩ <;>
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr <;>
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20) <;>
    norm_num [Finset.sum_range_succ,Nat.factorial]

theorem row_checks :
    41*0.023884 ≤ (1:ℝ) ∧ (1:ℝ) < 42*0.023884 ∧
    a*a+1/2980000 ≤ g ∧ g < 0.075101^2 ∧
    2*a*(1-0.23364-a-1/2980000) > a ∧ a+1/2980000 ≤ pad ∧
    0.097755*(1/(1-0.075101-pad)-1) < rad ∧ 0.23364+a/(1-0.075101-pad)<0.236816 ∧
    0.097755*((0.075501+pad)/(1-0.075501-pad))<0.008278 ∧ 0.097755*((0.18583+pad)/(1-0.18583-pad))<0.022691 ∧
    1/0.23364 +0.097755*loss 0 0.075101 1.323561 ≤ 4.4125 ∧
    0.023884/0.23364+a*loss 0 0.075101 1.323561 ≤ 0.1057 ∧
    1/(0.23364-0.069384)+0.097755*loss 0.069384 0.075501 3.478531 ≤ 7.6756 ∧
    0.023884/(0.23364-0.069384)+a*loss 0.069384 0.075501 3.478531 ≤ 0.18699 ∧
    1/(0.23364-0.138768)+0.097755*loss 0.138768 0.18583 0.761781 ≤ 10.8139 ∧
    0.023884/(0.23364-0.138768)+a*loss 0.138768 0.18583 0.761781 ≤ 0.25891 ∧
    (0.1057:ℝ)*35 ≤ 4.4125 ∧ (0.18699:ℝ)*35 ≤ 7.6756 ∧ (0.25891:ℝ)*35 ≤ 10.8139 := by
  norm_num [a,g,pad,rad,loss]

/-- Given the mass, Turán and pair-contact bounds, deduce the hypotheses
of the partition lemma and all three bounds on the contacts. -/
theorem contacts {d β Ω : ℝ}
    (dlo : -rad ≤ d) (dhi : d ≤ 1)
    (low : 2*max d 0-d^2-E 0 ≤ β) (high : β ≤ 4*Ω)
    (pay : 4*Ω ≤ ratio*(β+max (d^2) ((d-35*a)^2)+E 35) + 2*g*4.4125^2) :
    d ≤ rad ∧ -0.039189 ≤ β ∧ β ≤ 0.020857 ∧ 12*Ω-β ≤ 0.05634 ∧
    0.020857+(rad+a)^2+E 1 ≤ 2*0.030215 ∧
    0.020857+(rad+2*a)^2+E 2 ≤ 2*0.030413 ∧
    0.020857+(rad+35*a)^2+E 35 ≤ 2*0.040828 := by
  unfold rad at *
  unfold E ratio a g at *
  have dtop : d ≤ 0.029186 := by
    by_contra! h
    rw [max_eq_left (by linarith : 0 ≤ d)] at low
    have prod := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr dhi)
    rcases max_choice (d^2) ((d-35*0.00256)^2) with eq|eq <;>
      rw [eq] at pay <;> linarith only [dhi,h,prod,low,high,pay]
  have bot : -0.039189 ≤ β := by
    linarith only [low,le_max_right d 0,mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)]
  have mx : max (d^2) ((d-35*0.00256)^2) ≤ (0.029186+35*0.00256)^2 := by
    have m := mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)
    exact max_le (by linarith only [m]) (by linarith only [m,dlo])
  have top : β ≤ 0.020857 := by linarith only [high,pay,mx]
  refine ⟨dtop,bot,top,?_,?_,?_,?_⟩ <;> linarith only [pay,mx,bot,top]

theorem arrival_checks :
    (0.02817:ℝ)/(1-1/2980000) ≤ 0.0281701 ∧ 0.0281701+rad ≤ 0.057357 ∧
    (0.02817:ℝ)-0.020857/2 ≤ 0.017742 ∧
    0.065026*(0.069384+a-1/2980000-0.065026/2)>a ∧
    0.065026/2+a/(1-0.075101-pad)-a+1/2980000/2 ≤ 0.032729 ∧
    (2*(0.092144+rad)-1/2980000)*(0.236816-1/2980000/2)>0.02817+rad ∧
    7.6756*0.040828/35+g*7.6756^2/2 ≤ 0.009157 ∧
    10.8139*0.040828/35+g*10.8139^2/2 ≤ 0.013018 := by
  norm_num [rad,pad,a,g]

/-- The conflict bound after separating heavy-row and witness-row costs. -/
def one (z : ℝ) :=
  (0.017742+0.009157)/((z-0.008278)*max z (0.850499-z)) +
    ((0.030215+g*7.6756)/max 0.075101 (0.964711-z)+0.18699*z)/(z-0.008278)

theorem one_point {z : ℝ} (lo : 0.236816 ≤ z) : one z < 1 := by
  have d : 0 < z-0.008278 := by linarith
  unfold one g
  rw [mul_comm (z-0.008278), ← div_div, ← add_div]
  apply (div_lt_iff₀ d).mpr
  rcases le_or_gt z 0.4252495 with hi|mid
  · rw [max_eq_right (by linarith : z ≤ 0.850499-z),
      max_eq_right (by linarith : 0.075101 ≤ 0.964711-z)]
    have p := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
    have h1 : (0.017742+0.009157)/(0.850499-z) ≤ 0.10307379*z+0.01942256 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    have h2 : (0.030215+0.00000689*7.6756)/(0.964711-z) ≤ 0.07708199*z+0.02332852 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    linarith only [h1,h2,lo]
  rw [max_eq_left (by linarith : 0.850499-z ≤ z)]
  rcases le_or_gt z 0.88961 with hi|last
  · rw [max_eq_right (by linarith : 0.075101 ≤ 0.964711-z)]
    have p := mul_nonneg (sub_nonneg.mpr mid.le) (sub_nonneg.mpr hi)
    have h1 : (0.017742+0.009157)/z ≤ -0.07110377*z+0.09349148 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    have h2 : (0.030215+0.00000689*7.6756)/(0.964711-z) ≤ 0.74709512*z-0.26159423 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    linarith only [h1,h2,mid,hi]
  rw [max_eq_left (by linarith : 0.964711-z ≤ 0.075101)]
  have h1 : (0.017742+0.009157)/z ≤ 0.030237 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith only [last]
  linarith only [last,h1]

theorem two_point :
    let D : ℝ := 1-0.057357-2*0.32896-0.022691
    let f := 1-a-2*(0.236816+0.032729)
    0 < D ∧ 0 < f ∧ (0.017742+0.013018)/(D*(1-2*0.32896))+
      ((0.030413+2*g*10.8139)/f+0.25891*(2*(0.236816-0.036654)))/D + g/f^2 < 1 := by
  norm_num [a,g]

#print axioms contacts
#print axioms one_point
#print axioms two_point
end
end CaseJ
