module

public import Cutoff298.Supports
public import Cutoff298.Residual
public import Cutoff298.CaseDPairBudget

@[expose] public section

open Davis617
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseD.Model
set_option maxHeartbeats 1600000
variable {V : Type*} (M : Model V) {P L Y : Finset V} {r k : ℕ}
variable [Fintype V]
namespace State
variable {M : Model V} (s : M.State r)

/-- One unit of mass 1/r covers the rounding of the blocking quota. -/
def remaining (i x : V) := max (s.credit (.inl i) x - 0.039969) 0
def budget (x : V) := max (s.F x - 0.039969) 0

lemma remaining_nn (i x : V) : 0 ≤ s.remaining i x := le_max_right ..

lemma remaining_sum (x : V) : (∑ i ∈ s.L, s.remaining i x) ≤ s.budget x :=
  Residual617.sum_after_blocking s.L (fun i => s.credit (.inl i) x)
    (fun _ _ => s.credit_nn _ _) (by norm_num : (0 : ℝ) ≤ 0.039969) (s.light_sum x)

variable (p : Profile) (R S : Finset V) (f : ℝ)
def priceSum (i : V) := ∑ x ∈ R, s.remaining i x
def debit (y : V) :=
    (∑ i ∈ S, M.deg (s.C i) y)/f + S.card*g/f * s.totalWt p y +
    ∑ i ∈ s.L, s.wt p i y * s.priceSum R i
def singleBound :=
    ((∑ i ∈ S, M.cross (s.C i) s.Y) + S.card*g*p.Q)/f + p.B*∑ x ∈ R, s.budget x
lemma price_nn (i) : 0 ≤ s.priceSum R i := sum_nonneg fun _ _ => s.remaining_nn _ _
lemma debit_nn (hf : 0 < f) (y : V) : 0 ≤ s.debit p R S f y := by
  have e : 0 ≤ g := by norm_num [g]
  exact add_nonneg (add_nonneg (div_nonneg (sum_nonneg fun _ _ => M.deg_nn _ _) hf.le)
    (mul_nonneg (by positivity) (s.total_nn _ _)))
    (sum_nonneg fun _ _ => mul_nonneg (s.wt_nn ..) (s.price_nn _ _))

lemma debit_bound (hf : 0 < f) {U : Finset V} (sub : U ⊆ s.kept p) :
    M.ρ * (∑ y ∈ U, s.debit p R S f y) ≤ s.singleBound p R S f := by
  have t1 : M.ρ*(∑ y ∈ U, ∑ i ∈ S, M.deg (s.C i) y) ≤ ∑ i ∈ S, M.cross (s.C i) s.Y := by
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro i _
    rw [M.cross_deg]
    exact M.cross_mono Subset.rfl (sub.trans sdiff_subset)
  have t2 : M.ρ*(∑ y ∈ U, s.totalWt p y) ≤ p.Q := by
    refine (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
      (fun y _ _ => s.total_nn p y)) M.pos.le).trans ?_
    unfold totalWt
    rw [sum_comm]
    exact s.weight_total p
  have t3 : M.ρ*(∑ y ∈ U, ∑ i ∈ s.L, s.wt p i y*s.priceSum R i) ≤
      p.B*∑ x ∈ R, s.budget x := by
    rw [sum_comm,mul_sum]
    have e : ∑ i ∈ s.L, s.priceSum R i ≤ ∑ x ∈ R, s.budget x := by
      unfold priceSum
      rw [sum_comm]
      exact sum_le_sum fun x _ => s.remaining_sum x
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e p.bnn)
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => s.wt_nn p i _)) M.pos.le).trans
      (s.weight_bound p i hi)) (s.price_nn _ _)
  have gp : 0 ≤ g := by norm_num [g]
  simp only [debit,singleBound,sum_add_distrib,← sum_div,← mul_sum (a:=(S.card:ℝ)*g/f)]
  have u := div_le_div_of_nonneg_right t1 hf.le
  have v := mul_le_mul_of_nonneg_left t2 (show 0 ≤ S.card*g/f by positivity)
  simp only [div_eq_mul_inv] at u v ⊢
  linarith only [u,v,t3]

def force (i : V) : ℝ := if i ∈ S then 1/f else 0

omit [Fintype V] in
lemma force_total {L : Finset V} (sub : S ⊆ L) :
    ∑ i ∈ L, force S f i = (S.card:ℝ)/f := by
  have h : L.filter (· ∈ S) = S := by ext; simp; exact fun t => sub t
  simp only [force,← sum_filter,h,sum_const,nsmul_eq_mul];ring

def forward (i y z : V) :=
  if y = z then 0 else s.wt p i y*M.deg (s.C i) z
lemma forward_nn (i y z) : 0 ≤ s.forward p i y z := by
  unfold forward;split;exact le_rfl;exact mul_nonneg (s.wt_nn ..) (M.deg_nn ..)
lemma forward_sum (y z) :
    (∑ i ∈ s.L, s.forward p i y z) = s.direct p y z := by
  by_cases t : y = z <;> simp [forward,direct,t]

def unary (Z : Finset V) (i : V) :=
  (∑ z ∈ Z, (force S f i*M.deg (s.C i) z + ∑ y ∈ Z, s.forward p i y z)) +
    (∑ y ∈ Z, s.wt p i y)*s.priceSum R i

lemma unary_total (Z : Finset V) :
    (∑ i ∈ s.L, s.unary p R S f Z i) =
      (∑ z ∈ Z, (∑ i ∈ s.L, force S f i*M.deg (s.C i) z)) +
      rect (s.direct p) Z Z + (∑ y ∈ Z, ∑ i ∈ s.L, s.wt p i y*s.priceSum R i) := by
  unfold unary
  simp only [sum_add_distrib, sum_mul]
  congr 1
  · rw [sum_comm (s:=s.L) (t:=Z),sum_comm (s:=s.L) (t:=Z)]
    congr 1
    unfold rect
    rw [sum_comm (s:=Z) (t:=Z) (f:=s.direct p)]
    apply sum_congr rfl;intro z _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => s.forward_sum p _ _
  exact sum_comm

lemma unary_bound {L : Finset V} (sl : S ⊆ L) (ls : L ⊆ s.L) (hf : 0 < f) (Z : Finset V) :
    (∑ i ∈ L, s.unary p R S f Z i) + S.card*g/f*(∑ y ∈ Z, s.totalWt p y) ≤
      (∑ y ∈ Z, s.debit p R S f y) + rect (s.direct p) Z Z := by
  have n (i) (_ : i ∈ s.L) (_ : i ∉ L) : 0 ≤ s.unary p R S f Z i := by
    have fn : 0 ≤ force S f i := by unfold force;split <;> positivity
    exact add_nonneg (sum_nonneg fun _ _ => add_nonneg (mul_nonneg fn (M.deg_nn _ _))
      (sum_nonneg fun _ _ => s.forward_nn ..))
      (mul_nonneg (sum_nonneg fun _ _ => s.wt_nn ..) (s.price_nn _ _))
  have a := sum_le_sum_of_subset_of_nonneg ls n
  rw [s.unary_total] at a
  have b (z) : (∑ i ∈ s.L, force S f i*M.deg (s.C i) z) =
      (∑ i ∈ S, M.deg (s.C i) z)/f := by
    have h : s.L.filter (· ∈ S) = S := by ext; simp;exact fun t => ls (sl t)
    simp only [force,ite_mul,zero_mul,← sum_filter,h,← mul_sum]
    ring
  simp_rw [b] at a
  simp only [debit,sum_add_distrib,← mul_sum (a:=(S.card:ℝ)*g/f)]
  linarith only [a]

end State

end CaseD.Model
end
