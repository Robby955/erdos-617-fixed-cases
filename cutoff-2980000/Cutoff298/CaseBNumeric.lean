module

public import Cutoff298.Sharp
public import Cutoff298.Supports
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Davis617
namespace CaseB
noncomputable section

def E (h : ℝ) := (109+h)^2/2980000
def g : ℝ := 0.000011292
def a : ℝ := 0.00331
def rad : ℝ := 0.020882
def pad : ℝ := 0.0033104
def ratio : ℝ := 2*7.3905/41
def loss (v T L : ℝ) :=
  (L/(1-v-pad) + (v+pad)*(1/(T-v)-1/(0.220967-v)))/(1-v-pad)

set_option maxHeartbeats 2500000 in
theorem log_checks :
    Real.log (Sharp617.odds 0 pad 0.220967/Sharp617.odds 0 pad 0.017628) ≤ 2.761331 ∧
    Real.log (Sharp617.odds 0.078248 pad 0.220967/Sharp617.odds 0.078248 pad 0.099046) ≤ 2.072001 ∧
    Real.log (Sharp617.odds 0.156496 pad 0.220967/Sharp617.odds 0.156496 pad 0.179129) ≤ 1.099341 := by
  unfold Sharp617.odds pad
  refine ⟨?_,?_,?_⟩ <;>
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr <;>
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20) <;>
    norm_num [Finset.sum_range_succ,Nat.factorial]

theorem row_checks :
    81*0.01231 ≤ (1:ℝ) ∧ (1:ℝ) < 82*0.01231 ∧
    a*a+1/2980000 ≤ g ∧ g < 0.017628^2 ∧
    2*a*(1-0.220967-a-1/2980000) > a ∧ a+1/2980000 ≤ pad ∧
    0.970138*(1/(1-0.017628-pad)-1) < rad ∧ 0.220967+a/(1-0.017628-pad)<0.224613 ∧
    0.970138*((0.099046+pad)/(1-0.099046-pad))<0.110623 ∧ 0.970138*((0.179129+pad)/(1-0.179129-pad))<0.216488 ∧
    1/0.220967 +0.970138*loss 0 0.017628 2.761331 ≤ 7.3905 ∧
    0.01231/0.220967+a*loss 0 0.017628 2.761331 ≤ 0.06549 ∧
    1/(0.220967-0.078248)+0.970138*loss 0.078248 0.099046 2.072001 ≤ 12.9284 ∧
    0.01231/(0.220967-0.078248)+a*loss 0.078248 0.099046 2.072001 ≤ 0.10646 ∧
    1/(0.220967-0.156496)+0.970138*loss 0.156496 0.179129 1.099341 ≤ 22.3124 ∧
    0.01231/(0.220967-0.156496)+a*loss 0.156496 0.179129 1.099341 ≤ 0.21415 ∧
    (0.06549:ℝ)*41 ≤ 7.3905 ∧ (0.10646:ℝ)*41 ≤ 12.9284 ∧ (0.21415:ℝ)*41 ≤ 22.3124 := by
  norm_num [a,g,pad,rad,loss]

/-- Given the mass, Turán and pair-contact bounds, deduce the hypotheses
of the partition lemma and all three bounds on the contacts. -/
theorem contacts {d β Ω : ℝ}
    (dlo : -rad ≤ d) (dhi : d ≤ 1)
    (low : 2*max d 0-d^2-E 0 ≤ β) (high : β ≤ 4*Ω)
    (pay : 4*Ω ≤ ratio*(β+max (d^2) ((d-41*a)^2)+E 41) + 2*g*7.3905^2) :
    d ≤ rad ∧ -0.004423 ≤ β ∧ β ≤ 0.02001 ∧ 11*Ω-β ≤ 0.035228 ∧
    0.02001+(rad+a)^2+E 1 ≤ 2*0.012328 ∧
    0.02001+(rad+2*a)^2+E 2 ≤ 2*0.012451 ∧
    0.02001+(rad+41*a)^2+E 41 ≤ 2*0.026041 := by
  unfold rad at *
  unfold E ratio a g at *
  have dtop : d ≤ 0.020882 := by
    by_contra! h
    rw [max_eq_left (by linarith : 0 ≤ d)] at low
    have prod := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr dhi)
    rcases max_choice (d^2) ((d-41*0.00331)^2) with eq|eq <;>
      rw [eq] at pay <;> linarith only [dhi,h,prod,low,high,pay]
  have bot : -0.004423 ≤ β := by
    linarith only [low,le_max_right d 0,mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)]
  have mx : max (d^2) ((d-41*0.00331)^2) ≤ (0.020882+41*0.00331)^2 := by
    have m := mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)
    exact max_le (by linarith only [m]) (by linarith only [m,dlo])
  have top : β ≤ 0.02001 := by linarith only [high,pay,mx]
  refine ⟨dtop,bot,top,?_,?_,?_,?_⟩ <;> linarith only [pay,mx,bot,top]

theorem arrival_checks :
    (0.017614:ℝ)/(1-1/2980000) ≤ 0.0176141 ∧ 0.0176141+rad ≤ 0.038497 ∧
    (0.017614:ℝ)-0.02001/2 ≤ 0.007609 ∧
    0.077278*(0.078248+a-1/2980000-0.077278/2)>a ∧
    0.077278/2+a/(1-0.017628-pad)-a+1/2980000/2 ≤ 0.038711 ∧
    (2*(0.064915+rad)-1/2980000)*(0.224613-1/2980000/2)>0.017614+rad ∧
    12.9284*0.026041/41+g*12.9284^2/2 ≤ 0.009156 ∧
    22.3124*0.026041/41+g*22.3124^2/2 ≤ 0.016983 := by
  norm_num [rad,pad,a,g]

/-- The conflict bound after separating heavy-row and witness-row costs. -/
def one (z : ℝ) :=
  (0.007609+0.009156)/((z-0.110623)*max z (0.896588-z)) +
    ((0.012328+g*12.9284)/max 0.017628 (0.957979-z)+0.10646*z)/(z-0.110623)

theorem one_point {z : ℝ} (lo : 0.224613 ≤ z) : one z < 1 := by
  have d : 0 < z-0.110623 := by linarith
  unfold one g
  rw [mul_comm (z-0.110623), ← div_div, ← add_div]
  apply (div_lt_iff₀ d).mpr
  rcases le_or_gt z 0.448294 with hi|mid
  · rw [max_eq_right (by linarith : z ≤ 0.896588-z),
      max_eq_right (by linarith : 0.017628 ≤ 0.957979-z)]
    have p := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
    have h1 : (0.007609+0.009156)/(0.896588-z) ≤ 0.05565287*z+0.01244849 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    have h2 : (0.012328+0.000011292*12.9284)/(0.957979-z) ≤ 0.03337204*z+0.00951344 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    linarith only [h1,h2,lo]
  rw [max_eq_left (by linarith : 0.896588-z ≤ z)]
  rcases le_or_gt z 0.940351 with hi|last
  · rw [max_eq_right (by linarith : 0.017628 ≤ 0.957979-z)]
    have p := mul_nonneg (sub_nonneg.mpr mid.le) (sub_nonneg.mpr hi)
    have h1 : (0.007609+0.009156)/z ≤ -0.03976954*z+0.05522578 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    have h2 : (0.012328+0.000011292*12.9284)/(0.957979-z) ≤ 1.38835463*z-0.59791713 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    linarith only [h1,h2,mid,hi]
  rw [max_eq_left (by linarith : 0.957979-z ≤ 0.017628)]
  have h1 : (0.007609+0.009156)/z ≤ 0.017829 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith only [last]
  linarith only [last,h1]

theorem two_point :
    let D : ℝ := 1-0.038497-2*0.289528-0.216488
    let f := 1-a-2*(0.224613+0.038711)
    0 < D ∧ 0 < f ∧ (0.007609+0.016983)/(D*(1-2*0.289528))+
      ((0.012451+2*g*22.3124)/f+0.21415*(2*(0.224613-0.039536)))/D + g/f^2 < 1 := by
  norm_num [a,g]

#print axioms contacts
#print axioms one_point
#print axioms two_point
end
end CaseB
