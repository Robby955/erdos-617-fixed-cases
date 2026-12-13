module

public import Cutoff298.Supports
public import Cutoff298.CaseJProfiles

@[expose] public section

open Davis617
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseJ.Model
set_option maxHeartbeats 1600000
variable {V : Type*} (M : Model V) {P L Y : Finset V} {r k : ℕ}
variable [Fintype V]
namespace State
variable {M : Model V} (s : M.State r)

variable (p : Profile)

def direct (y z : V) := if y = z then 0 else ∑ i ∈ s.L, s.wt p i y * M.deg (s.C i) z
def paired (y z : V) := if y = z then 0 else g*s.totalWt p y*s.totalWt p z

lemma dir_nn (y z : V) : 0 ≤ s.direct p y z := by
  unfold direct; split
  · exact le_rfl
  exact sum_nonneg fun _ _ => mul_nonneg (s.wt_nn _ _ _) (M.deg_nn _ _)

def charges : Model V where
  G := M.G
  ρ := M.ρ
  pos := M.pos
  small := M.small
  cost := fun y z => s.direct p y z + s.direct p z y + s.paired p y z
  sym := by
    intro y z;by_cases h : y = z
    · rw [h]
    simp only [paired,h,Ne.symm h,↓reduceIte];ring
  nn := by
    intro y z
    refine add_nonneg (add_nonneg (s.dir_nn ..) (s.dir_nn ..)) ?_
    unfold paired;split
    · exact le_rfl
    exact mul_nonneg (mul_nonneg (by norm_num [g]) (s.total_nn p _)) (s.total_nn p _)
  diag := by intro y;simp [direct,paired]

def costed : Model V where
  G := M.G
  ρ := M.ρ
  pos := M.pos
  small := M.small
  cost := fun y z => M.edges.cost y z + (s.charges p).cost y z
  sym := fun y z => congrArg₂ (· + ·) (M.edges.sym y z) ((s.charges p).sym y z)
  nn := fun y z => add_nonneg (M.edges.nn y z) ((s.charges p).nn y z)
  diag := fun y => by rw [M.edges.diag,(s.charges p).diag,add_zero]

lemma charge_total : (s.charges p).omega (s.kept p) ≤ p.O - p.Q/35*s.gap := by
  have lists : Lists (s.charges p) s.L s.C (s.kept p) (s.wt p) p.Q := by
    refine ⟨fun i _ y _ => s.wt_nn p i y,s.weight_total p,
      fun i hi => (s.weight_bound p i hi).trans p.use,?_⟩
    intro y _ z _
    by_cases ne : y = z
    · subst z
      rw [(s.charges p).diag]
      exact add_nonneg (add_nonneg
        (sum_nonneg fun _ _ => mul_nonneg (s.wt_nn ..) (M.deg_nn ..))
        (sum_nonneg fun _ _ => mul_nonneg (s.wt_nn ..) (M.deg_nn ..)))
        (mul_nonneg (mul_nonneg (by norm_num [g]) (s.total_nn p _)) (s.total_nn p _))
    simp only [charges,direct,paired,ne,Ne.symm ne,↓reduceIte,totalWt,deg,cl]
    exact le_rfl
  obtain ⟨S,sub,card,c⟩ := sum_pairs _ _ _ _ lists s.many
  have b : ∑ i ∈ S, M.cross (s.C i) (s.kept p) ≤ 0.040828 - s.gap :=
    (sum_le_sum (s:=S) fun i _ => M.cross_mono (Subset.refl (s.C i))
      (show s.kept p ⊆ s.Y from sdiff_subset)).trans ((s.bud _ sub).2.2 card)
  have w := mul_le_mul_of_nonneg_left b (p.bnn.trans p.use)
  refine c.trans ((add_le_add_left w _).trans ?_)
  linarith only [p.omega]

omit [Fintype V] in
lemma rect_rows (N : Model V) {J : Finset (Finset V)} {A : Finset V → Finset V}
    (sep : (J:Set (Finset V)).PairwiseDisjoint A) :
    rect (N.between A) J J ≤ N.ρ^2 * rect N.cost (J.biUnion A) (J.biUnion A) := by
  have eq : rect N.cost (J.biUnion A) (J.biUnion A) =
      ∑ i ∈ J, ∑ j ∈ J, rect N.cost (A i) (A j) := by
    unfold rect;rw [sum_biUnion sep]
    apply sum_congr rfl;intro i _
    rw [sum_comm (s:=J) (t:=A i)]
    exact sum_congr rfl fun _ _ => sum_biUnion sep
  rw [eq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  unfold between;split
  · exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => N.nn _ _)
  exact le_rfl

lemma restricted {J : Finset (Finset V)} {A : Finset V → Finset V}
    (sub : J ⊆ s.J) (inc : ∀ j ∈ J, A j ⊆ s.H j) :
    (J:Set (Finset V)).PairwiseDisjoint A :=
  fun i hi j hj ne => (s.rows.sep (sub hi) (sub hj) ne).mono (inc i hi) (inc j hj)

lemma between_edges {J : Finset (Finset V)} {A : Finset V → Finset V}
    (sub : J ⊆ s.J) (inc : ∀ j ∈ J, A j ⊆ s.H j) :
    rect (M.edges.between A) J J/2 ≤ 0.017742 + s.gap := by
  have each (i) (hi : i ∈ J) :
      ∑ j ∈ J, M.edges.between A i j ≤ M.cross (s.H i) (s.Y \ s.H i) := by
    have sep : (↑(J.erase i):Set (Finset V)).PairwiseDisjoint A := fun _ a _ b =>
      s.restricted sub inc (mem_of_mem_erase a) (mem_of_mem_erase b)
    have ss : (J.erase i).biUnion A ⊆ s.Y \ s.H i := by
      intro x hx
      obtain ⟨j,hj,t⟩ := mem_biUnion.mp hx
      obtain ⟨ne,m⟩ := mem_erase.mp hj
      have y := inc j m t
      exact mem_sdiff.mpr ⟨s.subY (sub m) y,disjoint_left.mp (s.rows.sep (sub m) (sub hi) ne) y⟩
    refine le_trans ?_ (M.cross_mono (inc i hi) ss)
    rw [← add_sum_erase _ _ hi,show M.edges.between A i i = 0 by simp [between],zero_add]
    have eq : M.cross (A i) ((J.erase i).biUnion A) =
        ∑ j ∈ J.erase i, M.cross (A i) (A j) := by
      simp only [cross,rect,← mul_sum]
      rw [sum_comm (s:=J.erase i) (t:=A i)]
      congr 1;exact sum_congr rfl fun _ _ => sum_biUnion sep
    rw [eq]
    apply sum_le_sum
    intro j hj
    simp only [between,Ne.symm (mem_erase.mp hj).1,↓reduceIte,cross]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg M.ρ)
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases h : M.G.Adj x y
    · simp [edges,h,cl,show touch M.G x y from Or.inr h]
    simp only [edges,h,↓reduceIte,cl];split <;> norm_num
  have a := (sum_le_sum each).trans (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => M.cross_nn _ _)
  exact (div_le_div_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 2)).trans
    (M.row_cross s.rows s.cheap)

lemma between_all {J : Finset (Finset V)} {A : Finset V → Finset V}
    (sub : J ⊆ s.J) (inc : ∀ j ∈ J, A j ⊆ s.H j)
    (live : J.biUnion A ⊆ s.kept p) :
    rect ((s.costed p).between A) J J/2 ≤ 0.017742+p.O+(1-p.Q/35)*s.gap := by
  have eq : rect ((s.costed p).between A) J J =
      rect (M.edges.between A) J J + rect ((s.charges p).between A) J J := by
    unfold rect;rw [← sum_add_distrib]
    apply sum_congr rfl;intro i _
    rw [← sum_add_distrib]
    apply sum_congr rfl;intro j _
    by_cases h : i = j
    · simp [h,between]
    simp only [between,h,↓reduceIte,rect,costed,sum_add_distrib,mul_add,edges,charges]
  rw [eq,add_div]
  rw [show 0.017742+p.O+(1-p.Q/35)*s.gap =
    (0.017742+s.gap)+(p.O-p.Q/35*s.gap) by ring]
  refine add_le_add (s.between_edges sub inc) (le_trans ?_ (s.charge_total p))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (rect_rows (s.charges p) (s.restricted sub inc)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  let N := s.charges p
  refine (sum_le_sum (s:=J.biUnion A) fun y _ => sum_le_sum_of_subset_of_nonneg live
    (f:=N.cost y) (fun _ _ _ => N.nn _ _)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg live fun _ _ _ => sum_nonneg fun _ _ => N.nn _ _

end State

end CaseJ.Model
end
