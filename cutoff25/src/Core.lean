import Witness
import Tail
import Mark
import Arrive
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace Davis617.Model
variable {V : Type*} [Fintype V] (M : Model V) {P L Y : Finset V} {idx : V → V}
    {k r : ℕ}

def indexSet (Y : Finset V) (idx : V → V) (i : V) := Y.filter fun y => idx y = i

/-- The output needed from the capped assignment, before any pair estimates. -/
structure Assigned (P L Y : Finset V) (idx : V → V) (r k : ℕ) : Prop where
  p : Pivots M.G P r
  light : L ⊆ P
  count : L.card + k = r
  low : 1 ≤ k
  high : k ≤ 623
  lo : -rad ≤ M.mass Y-k
  hi : M.mass Y-k ≤ 1
  out : ∀ i ∈ L, Disjoint (singles M.G P i) Y
  small : ∀ i ∈ L, 0 ≤ 1-M.mass (singles M.G P i) ∧ 1-M.mass (singles M.G P i) ≤ a
  deficit : ∑ i ∈ L, (1-M.mass (singles M.G P i)) ≤ 1
  unique : ∀ y ∈ Y, ∀ i ∈ L, touch M.G i y → idx y = i
  absent : ∀ y ∈ Y, idx y ∉ L → idx y ∉ P
  localMass : ∀ i ∈ L, M.mass (indexSet Y idx i) ≤ 0.012
  totalMass : ∑ i ∈ L, M.mass (indexSet Y idx i) ≤ 1
  keep : ∀ i ∈ L, ∀ y ∈ indexSet Y idx i, 0.022 ≤ M.mass (M.options P i y)
  sharp : ∀ i ∈ L, ∀ z ∈ Set.Icc (0.022:ℝ) 0.191,
      M.mass ((indexSet Y idx i).filter fun y => M.mass (M.options P i y) ≤ z) ≤
        (1-M.mass (singles M.G P i))/(1-z-pad)*(z+pad)

lemma Assigned.cdf {M : Model V} (h : M.Assigned P L Y idx r k)
    (i) (hi : i ∈ L) (z) (hz : z ∈ Set.Icc (0.022:ℝ) 0.191) :
    M.mass ((indexSet Y idx i).filter fun y => M.mass (M.options P i y) ≤ z) ≤
      (1-M.mass (singles M.G P i))/(1-0.191-pad)*(z+pad) := by
  exact (h.sharp i hi z hz).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (h.small i hi).1 (by norm_num [pad]) (by linarith [hz.2]))
    (by unfold pad;linarith [hz.1]))

lemma unit_nn (P : Finset V) (idx : V → V) (y : V) : 0 ≤ M.unit P idx y :=
  div_nonneg zero_le_one (mul_nonneg M.pos.le (Nat.cast_nonneg _))

lemma tariff_nn (P : Finset V) (idx : V → V) (y z : V) : 0 ≤ M.tariff P idx y z := by
  have nn (T : Finset V) (x) : 0 ≤ M.deg T x := mul_nonneg M.pos.le
    (sum_nonneg fun _ _ => by unfold cl;split <;> norm_num)
  exact add_nonneg (add_nonneg (mul_nonneg (M.unit_nn _ _ _) (nn _ _))
    (mul_nonneg (M.unit_nn _ _ _) (nn _ _)))
    (mul_nonneg (mul_nonneg (by unfold g;norm_num) (M.unit_nn _ _ _)) (M.unit_nn _ _ _))

def priced (P : Finset V) (idx : V → V) : Model V where
  G := M.G
  ρ := M.ρ
  pos := M.pos
  small := M.small
  cost := fun x y => if x = y then 0 else M.tariff P idx x y
  sym := fun x y => by
    by_cases h : x = y
    · rw [h]
    simp only [h,Ne.symm h,↓reduceIte,tariff]; ring
  nn := fun x y => by split; exact le_rfl;exact M.tariff_nn _ _ _ _
  diag := fun _ => by simp

def weights (P : Finset V) (idx : V → V) (i y : V) :=
  if idx y = i then M.unit P idx y else 0

lemma base_row (h : M.Assigned P L Y idx r k) (i : V) (hi : i ∈ L) :
    M.ρ * (∑ y ∈ Y, M.weights P idx i y) ≤ M.mass (indexSet Y idx i)/0.191 +
      (1-M.mass (singles M.G P i))*loss 0 0.022 2.1613 := by
  let S := indexSet Y idx i
  have np := (h.small i hi).1
  have pos := div_nonneg np (show 0 ≤ 1-0.191-pad by unfold pad;norm_num)
  have z := reciprocal S (fun y => M.mass (M.options P i y)) pos M.pos.le
    (show (0:ℝ) < 0.022 by norm_num) (show (0.022:ℝ) ≤ 0.191 by norm_num)
    (h.keep i hi) (h.cdf i hi)
  simp only [sub_zero,zero_add] at z
  have eq : (∑ y ∈ Y, M.weights P idx i y) = ∑ y ∈ S, 1/M.mass (M.options P i y) := by
    unfold weights
    rw [← sum_filter]
    exact sum_congr rfl fun y hy => by unfold unit; rw [(mem_filter.mp hy).2]
  rw [eq]
  apply z.trans
  simp only [mass,S,loss,sub_zero,zero_add]
  have v := mul_le_mul_of_nonneg_left log_checks.1 pos
  unfold pad at *
  unfold mass at v
  norm_num at v ⊢
  linarith only [v]

theorem base_cost (h : M.Assigned P L Y idx r k) :
    Lists (M.priced P idx) L (singles M.G P) Y (M.weights P idx) 8.006 := by
  have a0 : 0 ≤ loss 0 0.022 2.1613 := by norm_num [loss,pad]
  refine ⟨fun i _ y _ => by unfold weights;split;exact M.unit_nn _ _ _;exact le_rfl,?_,?_,?_⟩
  · have tot := sum_le_sum (s:=L) fun i hi => M.base_row h i hi
    rw [← mul_sum,sum_add_distrib,← sum_div,← sum_mul] at tot
    apply tot.trans
    apply (add_le_add (div_le_div_of_nonneg_right h.totalMass (by norm_num))
      (mul_le_mul_of_nonneg_right h.deficit a0)).trans
    norm_num [loss,pad]
  · intro i hi
    apply (M.base_row h i hi).trans
    apply (add_le_add (div_le_div_of_nonneg_right (h.localMass i hi) (by norm_num))
      (mul_le_mul_of_nonneg_right (h.small i hi).2 a0)).trans
    norm_num [a,loss,pad]
  intro y hy z hz
  have linear (u) (hu : u ∈ Y) (f : V → ℝ) :
      (∑ i ∈ L, M.weights P idx i u*f i) = M.unit P idx u*f (idx u) := by
    by_cases b : idx u ∈ L
    · simp [weights,ite_mul,b]
    have empty : M.options P (idx u) u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have t : support M.G P x = {idx u} := (mem_filter.mp (mem_filter.mp hx).1).2
      have s : idx u ∈ support M.G P x := by rw [t];simp
      exact h.absent u hu b (mem_filter.mp s).1
    simp [weights,unit,empty,mass]
  have scalar (u) (hu : u ∈ Y) : (∑ i ∈ L, M.weights P idx i u) = M.unit P idx u := by
    simpa using linear u hu (fun _ => 1)
  rw [linear y hy (fun i => (M.priced P idx).deg (singles M.G P i) z),
    linear z hz (fun i => (M.priced P idx).deg (singles M.G P i) y),scalar y hy,scalar z hz]
  change (if y = z then 0 else M.tariff P idx y z) ≤ M.tariff P idx y z
  split
  · exact M.tariff_nn _ _ _ _
  exact le_rfl

#print axioms base_cost
end Davis617.Model
end
