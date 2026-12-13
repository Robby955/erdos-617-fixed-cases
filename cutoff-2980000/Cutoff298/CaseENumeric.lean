module

public import Cutoff298.Sharp
public import Cutoff298.Supports
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Davis617
namespace CaseE
noncomputable section

def E (h : ℝ) := (216+h)^2/2980000
def g : ℝ := 0.000011213
def a : ℝ := 0.003298
def rad : ℝ := 0.020665
def pad : ℝ := 0.0032984
def ratio : ℝ := 2*5.9129/33
def loss (v T L : ℝ) :=
  (L/(1-v-pad) + (v+pad)*(1/(T-v)-1/(0.232241-v)))/(1-v-pad)

set_option maxHeartbeats 2500000 in
theorem log_checks :
    Real.log (Sharp617.odds 0 pad 0.232241/Sharp617.odds 0 pad 0.027383) ≤ 2.375281 ∧
    Real.log (Sharp617.odds 0.078802 pad 0.232241/Sharp617.odds 0.078802 pad 0.103543) ≤ 1.980441 ∧
    Real.log (Sharp617.odds 0.157604 pad 0.232241/Sharp617.odds 0.157604 pad 0.185002) ≤ 1.062131 := by
  unfold Sharp617.odds pad
  refine ⟨?_,?_,?_⟩ <;>
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr <;>
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20) <;>
    norm_num [Finset.sum_range_succ,Nat.factorial]

theorem row_checks :
    59*0.016909 ≤ (1:ℝ) ∧ (1:ℝ) < 60*0.016909 ∧
    a*a+1/2980000 ≤ g ∧ g < 0.027383^2 ∧
    2*a*(1-0.232241-a-1/2980000) > a ∧ a+1/2980000 ≤ pad ∧
    0.643408*(1/(1-0.027383-pad)-1) < rad ∧ 0.232241+a/(1-0.027383-pad)<0.236243 ∧
    0.643408*((0.103543+pad)/(1-0.103543-pad))<0.076966 ∧ 0.643408*((0.185002+pad)/(1-0.185002-pad))<0.14926 ∧
    1/0.232241 +0.643408*loss 0 0.027383 2.375281 ≤ 5.9129 ∧
    0.016909/0.232241+a*loss 0 0.027383 2.375281 ≤ 0.08105 ∧
    1/(0.232241-0.078802)+0.643408*loss 0.078802 0.103543 1.980441 ≤ 9.9807 ∧
    0.016909/(0.232241-0.078802)+a*loss 0.078802 0.103543 1.980441 ≤ 0.12796 ∧
    1/(0.232241-0.157604)+0.643408*loss 0.157604 0.185002 1.062131 ≤ 17.219 ∧
    0.016909/(0.232241-0.157604)+a*loss 0.157604 0.185002 1.062131 ≤ 0.24614 ∧
    (0.08105:ℝ)*33 ≤ 5.9129 ∧ (0.12796:ℝ)*33 ≤ 9.9807 ∧ (0.24614:ℝ)*33 ≤ 17.219 := by
  norm_num [a,g,pad,rad,loss]

/-- Given the mass, Turán and pair-contact bounds, deduce the hypotheses
of the partition lemma and all three bounds on the contacts. -/
theorem contacts {d β Ω : ℝ}
    (dlo : -rad ≤ d) (dhi : d ≤ 1)
    (low : 2*max d 0-d^2-E 0 ≤ β) (high : β ≤ 4*Ω)
    (pay : 4*Ω ≤ ratio*(β+max (d^2) ((d-33*a)^2)+E 33) + 2*g*5.9129^2) :
    d ≤ rad ∧ -0.016084 ≤ β ∧ β ≤ 0.022209 ∧ 11*Ω-β ≤ 0.03942 ∧
    0.022209+(rad+a)^2+E 1 ≤ 2*0.019293 ∧
    0.022209+(rad+2*a)^2+E 2 ≤ 2*0.01945 ∧
    0.022209+(rad+33*a)^2+E 33 ≤ 2*0.029893 := by
  unfold rad at *
  unfold E ratio a g at *
  have dtop : d ≤ 0.020665 := by
    by_contra! h
    rw [max_eq_left (by linarith : 0 ≤ d)] at low
    have prod := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr dhi)
    rcases max_choice (d^2) ((d-33*0.003298)^2) with eq|eq <;>
      rw [eq] at pay <;> linarith only [dhi,h,prod,low,high,pay]
  have bot : -0.016084 ≤ β := by
    linarith only [low,le_max_right d 0,mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)]
  have mx : max (d^2) ((d-33*0.003298)^2) ≤ (0.020665+33*0.003298)^2 := by
    have m := mul_nonneg (sub_nonneg.mpr dtop) (sub_nonneg.mpr dlo)
    exact max_le (by linarith only [m]) (by linarith only [m,dlo])
  have top : β ≤ 0.022209 := by linarith only [high,pay,mx]
  refine ⟨dtop,bot,top,?_,?_,?_,?_⟩ <;> linarith only [pay,mx,bot,top]

theorem arrival_checks :
    (0.01971:ℝ)/(1-1/2980000) ≤ 0.0197101 ∧ 0.0197101+rad ≤ 0.040376 ∧
    (0.01971:ℝ)-0.022209/2 ≤ 0.008606 ∧
    0.076045*(0.078802+a-1/2980000-0.076045/2)>a ∧
    0.076045/2+a/(1-0.027383-pad)-a+1/2980000/2 ≤ 0.038128 ∧
    (2*(0.0653+rad)-1/2980000)*(0.236243-1/2980000/2)>0.01971+rad ∧
    9.9807*0.029893/33+g*9.9807^2/2 ≤ 0.0096 ∧
    17.219*0.029893/33+g*17.219^2/2 ≤ 0.017261 := by
  norm_num [rad,pad,a,g]

/-- The conflict bound after separating heavy-row and witness-row costs. -/
def one (z : ℝ) :=
  (0.008606+0.0096)/((z-0.076966)*max z (0.894324-z)) +
    ((0.019293+g*9.9807)/max 0.027383 (0.958574-z)+0.12796*z)/(z-0.076966)

theorem one_point {z : ℝ} (lo : 0.236243 ≤ z) : one z < 1 := by
  have d : 0 < z-0.076966 := by linarith
  unfold one g
  rw [mul_comm (z-0.076966), ← div_div, ← add_div]
  apply (div_lt_iff₀ d).mpr
  rcases le_or_gt z 0.447162 with hi|mid
  · rw [max_eq_right (by linarith : z ≤ 0.894324-z),
      max_eq_right (by linarith : 0.027383 ≤ 0.958574-z)]
    have p := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
    have h1 : (0.008606+0.0096)/(0.894324-z) ≤ 0.06186861*z+0.01304927 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    have h2 : (0.019293+0.000011213*9.9807)/(0.958574-z) ≤ 0.05252966*z+0.01445454 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,lo,hi]
    linarith only [h1,h2,lo]
  rw [max_eq_left (by linarith : 0.894324-z ≤ z)]
  rcases le_or_gt z 0.931191 with hi|last
  · rw [max_eq_right (by linarith : 0.027383 ≤ 0.958574-z)]
    have p := mul_nonneg (sub_nonneg.mpr mid.le) (sub_nonneg.mpr hi)
    have h1 : (0.008606+0.0096)/z ≤ -0.04372309*z+0.06026586 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    have h2 : (0.019293+0.000011213*9.9807)/(0.958574-z) ≤ 1.38566987*z-0.58167511 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith only [p,mid,hi]
    linarith only [h1,h2,mid,hi]
  rw [max_eq_left (by linarith : 0.958574-z ≤ 0.027383)]
  have h1 : (0.008606+0.0096)/z ≤ 0.019552 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith only [last]
  linarith only [last,h1]

theorem two_point :
    let D : ℝ := 1-0.040376-2*0.301543-0.14926
    let f := 1-a-2*(0.236243+0.038128)
    0 < D ∧ 0 < f ∧ (0.008606+0.017261)/(D*(1-2*0.301543))+
      ((0.01945+2*g*17.219)/f+0.24614*(2*(0.236243-0.040673)))/D + g/f^2 < 1 := by
  norm_num [a,g]

#print axioms contacts
#print axioms one_point
#print axioms two_point
end
end CaseE
