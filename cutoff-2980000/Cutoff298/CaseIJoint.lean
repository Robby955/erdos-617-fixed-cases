module

public import Cutoff298.Supports
public import Cutoff298.CaseIUnary

@[expose] public section

open Davis617
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseI.Model
set_option maxHeartbeats 1600000
variable {V : Type*} (M : Model V) {P L Y : Finset V} {r k : ℕ}

def off (w : V → ℝ) (x y : V) := if x = y then 0 else g*w x*w y
lemma off_eq (A : Finset V) (w : V → ℝ) :
    rect (off w) A A = g*((∑ x ∈ A, w x)^2-∑ x ∈ A, (w x)^2) := by
  have e (i j : V) : off w i j = g*w i*w j - if i = j then g*(w i)^2 else 0 := by
    by_cases h : i = j
    · subst j; simp [off];ring
    simp [off,h]
  have d (x) (h : x ∈ A) :
      (∑ y ∈ A, if x = y then g*(w x)^2 else 0) = g*(w x)^2 := by simp [h]
  unfold rect
  simp only [e,sum_sub_distrib,← mul_sum,← sum_mul]
  rw [sum_congr rfl d,← mul_sum];ring

lemma rect_mono {f : V → V → ℝ} (nn : ∀ x y, 0 ≤ f x y)
    {A B : Finset V} (inc : A ⊆ B) : rect f A A ≤ rect f B B := by
  refine (sum_le_sum (s:=A) fun y _ => sum_le_sum_of_subset_of_nonneg inc
    (f:=f y) (fun _ _ _ => nn _ _)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg inc fun _ _ _ => sum_nonneg fun _ _ => nn _ _

variable [Fintype V]
namespace State
variable {M : Model V} (s : M.State r) (p : Profile) (S : Finset V) (f : ℝ) (Z : Finset V)
def factor (i : V) := force S f i + ∑ y ∈ Z, s.wt p i y
lemma factor_nn (hf : 0 < f) (i) : 0 ≤ s.factor p S f Z i :=
  add_nonneg (by unfold force;split <;> positivity) (sum_nonneg fun _ _ => s.wt_nn ..)

lemma diag (sub : S ⊆ s.L) (hf : 0 < f) :
    S.card*(1/f)^2 + (∑ y ∈ Z, (s.totalWt p y)^2) ≤
    ∑ i ∈ s.L, (s.factor p S f Z i)^2 := by
  have pure : (∑ i ∈ s.L, (force S f i)^2) = S.card*(1/f)^2 := by
    have h : s.L.filter (· ∈ S) = S := by ext; simp; exact fun t => sub t
    simp only [force,ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,h,sum_const,nsmul_eq_mul]
  have unique (y : V) : (s.totalWt p y)^2 = ∑ i ∈ s.L, (s.wt p i y)^2 := by
    by_cases h : s.idx y ∈ s.L <;> simp [totalWt,wt,ite_pow,h]
  simp_rw [unique]
  rw [← pure,sum_comm (s:=Z),← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have n : 0 ≤ force S f i := by unfold force;split <;> positivity
  have m : 0 ≤ ∑ y ∈ Z, s.wt p i y := sum_nonneg fun _ _ => s.wt_nn ..
  have b := sum_le_sum (s:=Z) fun y hy =>
    mul_le_mul_of_nonneg_left (single_le_sum (f:=s.wt p i) (fun _ _ => s.wt_nn ..) hy)
      (s.wt_nn p i y)
  rw [← sum_mul] at b
  simp only [factor,sq]
  linarith only [b,mul_nonneg n m]

def forcedCost (S : Finset V) (f : ℝ) :=
  g*((S.card:ℝ)^2-S.card)/(2*f^2)

lemma joint_total {L : Finset V} (sl : S ⊆ L) (ls : L ⊆ s.L) (hf : 0 < f)
    (A : V → Finset V)
    (each : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → M.edges.joint A i j ≤
      g*s.factor p S f Z i*s.factor p S f Z j) :
    rect (M.edges.joint A) L L/2 ≤
      forcedCost S f + S.card*g/f*(∑ y ∈ Z, s.totalWt p y) + rect (s.paired p) Z Z/2 := by
  have n : 0 ≤ g := by norm_num [g]
  have h : rect (M.edges.joint A) L L ≤ rect (off (s.factor p S f Z)) s.L s.L := by
    refine le_trans ?_ (rect_mono (f:=off (s.factor p S f Z)) (by
      intro i j; unfold off; split
      · exact le_rfl
      exact mul_nonneg (mul_nonneg n (s.factor_nn p S f Z hf i)) (s.factor_nn p S f Z hf j)) ls)
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    by_cases e : i = j
    · simp [e,joint,off]
    simp only [off,e,↓reduceIte]
    exact each i hi j hj e
  have st : (∑ i ∈ s.L, s.factor p S f Z i) =
      S.card/f + ∑ y ∈ Z, s.totalWt p y := by
    unfold factor totalWt
    rw [sum_add_distrib,force_total S f (sl.trans ls),sum_comm (s:=s.L) (t:=Z)]
  rw [off_eq,st] at h
  change _ ≤ _ + rect (off (s.totalWt p)) Z Z/2
  rw [off_eq,forcedCost]
  have d := mul_le_mul_of_nonneg_left (s.diag p S f Z (sl.trans ls) hf) n
  simp only [div_eq_mul_inv,mul_inv,← inv_pow] at h d ⊢
  linarith only [h,d]
end State

end CaseI.Model
end
