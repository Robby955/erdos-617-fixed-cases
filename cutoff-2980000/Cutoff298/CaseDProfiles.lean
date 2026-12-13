module

public import Cutoff298.Supports
public import Cutoff298.CaseDState

@[expose] public section

open Davis617
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseD.Model
set_option maxHeartbeats 1600000
variable {V : Type*} (M : Model V) {P L Y : Finset V} {r k : ℕ}

structure Profile where
  v : ℝ
  T : ℝ
  D : ℝ
  Q : ℝ
  B : ℝ
  O : ℝ
  log : ℝ
  valid : 0.022897 ≤ T ∧ T ≤ 0.227307 ∧ v < T
  discard : 0.795116*((T+pad)/(1-T-pad)) ≤ D
  loghi : Real.log (Sharp617.odds v pad 0.227307/Sharp617.odds v pad T) ≤ log
  lnn : 0 ≤ loss v T log
  total : 1/(0.227307-v)+0.795116*loss v T log ≤ Q
  row : 0.014858/(0.227307-v)+a*loss v T log ≤ B
  bnn : 0 ≤ B
  use : B ≤ Q/36
  omega : Q/36*0.027904+g*Q^2/2 ≤ O

def first : Profile := by
  refine ⟨0.078203,0.100545,0.092136,11.3242,0.11881,0.009497,2.050691,?_,?_,log_checks.2.1,?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [loss,g,pad,a]
def second : Profile := by
  refine ⟨0.156406,0.181223,0.179914,19.3097,0.23116,0.017058,1.107931,?_,?_,log_checks.2.2,?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [loss,g,pad,a]

variable [Fintype V]
namespace State
variable {M : Model V} (s : M.State r) (p : Profile)
def b (i y : V) := M.mass (M.options s.P i y)
def cut (i : V) := (indexSet s.Y s.idx i).filter fun y => s.b i y ≤ p.T
def drop := s.L.biUnion (s.cut p)
def kept := s.Y \ s.drop p

lemma discard : M.mass (s.drop p) ≤ p.D := by
  have bound (i) (hi : i ∈ s.L) : M.mass (s.cut p i) ≤
      (1-M.mass (s.C i))*((p.T+pad)/(1-p.T-pad)) := by
    refine (s.plan.assigned.sharp i hi p.T ⟨p.valid.1,p.valid.2.1⟩).trans_eq ?_
    ring
  have z := (M.mass_all s.L (s.cut p)).trans (sum_le_sum bound)
  rw [← sum_mul] at z
  have nn : 0 ≤ (p.T+pad)/(1-p.T-pad) := by
    unfold pad;exact div_nonneg (by linarith [p.valid.1]) (by linarith [p.valid.2.1])
  exact z.trans ((mul_le_mul_of_nonneg_right s.plan.assigned.deficit nn).trans p.discard)

lemma live {i y} (hi : i ∈ s.L) (hy : y ∈ s.kept p) (e : s.idx y = i) :
    p.T ≤ s.b i y := by
  apply le_of_not_gt
  intro h
  exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
    ⟨mem_filter.mpr ⟨(mem_sdiff.mp hy).1,e⟩,h.le⟩⟩)

def wt (i y : V) := if s.idx y = i then 1/(max p.T (s.b i y)-p.v) else 0
def totalWt (y : V) := ∑ i ∈ s.L, s.wt p i y
lemma wt_nn (i y) : 0 ≤ s.wt p i y := by
  unfold wt;split
  · exact div_nonneg zero_le_one (sub_nonneg.mpr (p.valid.2.2.le.trans (le_max_left ..)))
  exact le_rfl
lemma total_nn (y) : 0 ≤ s.totalWt p y := sum_nonneg fun _ _ => s.wt_nn _ _ _
lemma exclusive (i j y) (ne : i ≠ j) : s.wt p i y * s.wt p j y = 0 := by
  by_cases h : s.idx y = i
  · simp [wt,h,ne]
  simp [wt,h]

lemma weight_row (i) (hi : i ∈ s.L) :
    M.ρ*(∑ y ∈ s.kept p, s.wt p i y) ≤
    M.mass (indexSet s.Y s.idx i)/(0.227307-p.v)+(1-M.mass (s.C i))*loss p.v p.T p.log := by
  let R := indexSet (s.kept p) s.idx i
  have inc : R ⊆ indexSet s.Y s.idx i := by
    intro x hx
    obtain ⟨t,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp t).1,e⟩
  have eq : (∑ y ∈ s.kept p, s.wt p i y) = ∑ y ∈ R, 1/(s.b i y-p.v) := by
    unfold wt;rw [← sum_filter]
    apply sum_congr rfl
    intro y hy
    obtain ⟨t,e⟩ := mem_filter.mp hy
    rw [max_eq_right (s.live p hi t e)]
  rw [eq]
  have roof : 0 < 1-(0.227307:ℝ)-pad := by norm_num [pad]
  have gap : 0 ≤ 1-p.v-pad := by linarith only [roof,p.valid.2.1,p.valid.2.2]
  have row_nn := (s.plan.assigned.small i hi).1
  have q := Sharp617.reciprocal R (s.b i) row_nn M.pos.le roof p.valid.2.2 p.valid.2.1
    (fun y hy => s.live p hi (mem_filter.mp hy).1 (mem_filter.mp hy).2)
    (fun u hu => (M.mass_mono (filter_subset_filter _ inc)).trans
      (s.plan.assigned.sharp i hi u ⟨p.valid.1.trans hu.1,hu.2⟩))
  refine q.trans (add_le_add (div_le_div_of_nonneg_right (M.mass_mono inc)
    (by linarith [p.valid.2.1,p.valid.2.2])) ?_)
  unfold loss
  refine (mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div_of_nonneg_right p.loghi gap) _) (div_nonneg row_nn gap)).trans_eq ?_
  ring

lemma weight_bound (i) (hi : i ∈ s.L) :
    M.ρ*(∑ y ∈ s.kept p, s.wt p i y) ≤ p.B := by
  refine (s.weight_row p i hi).trans (le_trans ?_ p.row)
  exact add_le_add (div_le_div_of_nonneg_right (s.plan.assigned.localMass i hi)
    (by linarith [p.valid.2.1,p.valid.2.2]))
    (mul_le_mul_of_nonneg_right (s.plan.assigned.small i hi).2 p.lnn)

lemma weight_total : M.ρ*(∑ i ∈ s.L, ∑ y ∈ s.kept p, s.wt p i y) ≤ p.Q := by
  have z := sum_le_sum (s:=s.L) fun i hi => s.weight_row p i hi
  rw [← mul_sum,sum_add_distrib,← sum_div,← sum_mul] at z
  refine z.trans (le_trans ?_ p.total)
  exact add_le_add (div_le_div_of_nonneg_right s.plan.assigned.totalMass
    (by linarith [p.valid.2.1,p.valid.2.2])) (mul_le_mul_of_nonneg_right s.plan.assigned.deficit p.lnn)

end State

end CaseD.Model
end
