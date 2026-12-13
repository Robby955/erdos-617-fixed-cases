module

public import Cutoff298.Supports
public import Cutoff298.CaseBOne

@[expose] public section

open Davis617
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseB.Model
set_option maxHeartbeats 1600000
variable {V : Type*} (M : Model V) {P L Y : Finset V} {r k : ℕ}
variable [Fintype V]
namespace State
variable {M : Model V} (s : M.State r)

variable {S R L : Finset V} {x y : V}
def twoD : ℝ := 1-0.038497-2*0.289528-0.216488
def twoE : ℝ := 1-2*0.289528
def twoF : ℝ := 1-a-2*(0.224613+0.038711)

lemma two_budget (pay : (∑ y ∈ R, s.budget y) ≤ 2*(0.224613-0.039536))
    (sub : S ⊆ s.L) (size : S.card ≤ 2) :
    (0.007609+second.O+(1-second.Q/41)*s.gap)/(twoD*twoE)+s.singleBound second R S twoF/twoD+forcedCost S twoF < 1 := by
  have d : 0 < twoD := two_point.1
  have f : 0 < twoF := two_point.2.1
  have fc : forcedCost S twoF ≤ g/twoF^2 := by
    have eq : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases eq with h|h|h <;> norm_num [forcedCost,h,g,twoF,a]
  have n : (S.card:ℝ) ≤ 2 := by exact_mod_cast size
  have u : S.card*g*second.Q ≤ 2*g*22.3124 := by
    change S.card*g*22.3124 ≤ _
    unfold g;linarith
  have t : (0.007609+0.016983)/(twoD*twoE)+
      ((0.012451+2*g*22.3124)/twoF+0.21415*(2*(0.224613-0.039536)))/twoD+g/twoF^2 < 1 := by
    exact two_point.2.2
  refine lt_of_le_of_lt (add_le_add ?_ fc) t
  unfold singleBound
  have ratio : (1-second.Q/41)*twoF ≤ twoE := by norm_num [second,twoF,twoE,a]
  refine s.balance d (by norm_num [twoE]) f ratio ?_ (mul_le_mul_of_nonneg_left pay second.bnn)
  linarith only [s.sum_two sub size,u]

/-- Pay the loss of mass in two different rows from one total slack bound. -/
lemma pair_size {i j} (hi : i ∈ s.J) (hj : j ∈ s.J) (ne : i ≠ j) :
    2-0.038497 ≤ M.mass (s.H i) + M.mass (s.H j) := by
  let gap (l) := M.W (s.H l)/2 - (1-M.ρ)*(M.mass (s.H l)-1)
  have total : ∑ l ∈ s.J, M.mass (s.H l) = M.mass s.Y := by
    rw [← M.mass_sum s.rows.sep,s.rows.cover]
  have sub : ({i,j} : Finset (Finset V)) ⊆ s.J := insert_subset hi (singleton_subset_iff.mpr hj)
  have cmp := sum_le_sum_of_subset_of_nonneg (f:=gap) sub
    (fun l _ _ => sub_nonneg.mpr (s.floor (s.H l)))
  unfold gap at cmp
  rw [sum_pair ne, sum_sub_distrib, ← sum_div, ← mul_sum, sum_sub_distrib,
    total, sum_const, nsmul_eq_mul] at cmp
  have tiny := s.tiny
  have d := mul_le_mul_of_nonneg_left s.plan.assigned.lo (show 0 ≤ 1-M.ρ by linarith)
  unfold rad at d
  by_contra! h
  have b := mul_pos (show 0 < 1-M.ρ by linarith) (sub_pos.mpr h)
  linarith only [cmp,d,s.cheap,M.nonW (s.H i),M.nonW (s.H j),tiny,M.pos,b]

lemma two_rows {J : Finset (Finset V)} (sub : L ⊆ s.L) (js : J ⊆ s.J)
    (ind : M.G.IsIndepSet (R:Set V)) (card : R.card = 2) (sz : R.card+J.card+L.card=r+1)
    (out : ∀ i ∈ L, ∀ x ∈ R, x ∉ s.B i)
    (hout : ∀ j ∈ J, ∀ x ∈ R, x ∉ s.H j)
    (unique : ∀ x ∈ R, ∀ i ∈ L, ∀ j ∈ L, touch M.G i x → touch M.G j x → i = j)
    (small : ∀ x ∈ R, s.F x < 0.224613) : False := by
  have cnt : (R.card:ℝ) = 2 := by exact_mod_cast card
  have pay : (∑ x ∈ R, s.budget x) ≤ 2*(0.224613-0.039536) := by
    have v := sum_le_sum (s:=R) fun x hx =>
      (show s.budget x ≤ 0.224613-0.039536 from max_le (sub_le_sub (small x hx).le le_rfl) (by norm_num))
    rwa [sum_const,nsmul_eq_mul,cnt] at v
  have low (i) (hi : i ∈ s.active L R) : twoF ≤ M.mass (M.safe (s.C i) R) := by
    have m := (mem_filter.mp hi).1
    have t := sum_le_sum (s:=R) fun x hx =>
      s.light_limit (sub m) (out i m x hx) le_rfl (small x hx).le
    rw [sum_const,nsmul_eq_mul,cnt] at t
    unfold twoF
    exact (sub_le_sub (s.lower i (sub m)) t).trans (M.safe_size ..)
  have safe (j) (hj : j ∈ J) :
      M.mass (s.H j) - 2*0.289528 ≤ M.mass (M.safe (s.H j) R) := by
    have t := sum_le_sum (s:=R) fun x hx =>
      s.heavy_limit (js hj) (hout j hj x hx) le_rfl (small x hx).le
    rw [sum_const,nsmul_eq_mul,cnt] at t
    exact (sub_le_sub_left (by linarith : (∑ x ∈ R, M.deg (s.H j) x) ≤ 2*0.289528) _).trans
      (M.safe_size ..)
  have each (j) (hj : j ∈ J) : twoD ≤ M.mass (s.candidates second R j) := by
    refine le_trans ?_ (s.cand_mass second R j)
    change 1-0.038497-2*0.289528-0.216488 ≤ M.mass (M.safe (s.H j) R)-0.216488
    linarith only [s.hsize j (js hj), safe j hj]
  have both (i) (hi : i ∈ J) (j) (hj : j ∈ J) (ne : i ≠ j) :
      twoD + twoE ≤ M.mass (s.candidates second R i) + M.mass (s.candidates second R j) := by
    apply le_trans _ (s.candidate_pair second R (js hi) (js hj) ne)
    change twoD + twoE ≤ _ + _ - 0.216488
    unfold twoD twoE
    linarith only [s.pair_size (js hi) (js hj) ne, safe i hi, safe j hj]
  exact s.deny second sub js ind sz out (by rw [cnt];norm_num [second])
    (show 0 < twoF from two_point.2.1) low (show 0 < twoD from two_point.1)
    (by norm_num [twoD,twoE] : twoD ≤ twoE) each both
    (s.two_budget pay ((s.active_sub ..).trans sub) ((s.active_card unique).trans card.le))

/-- Two deficient vertices of a single primary row cannot form a nonedge. -/
lemma adjacent (i) (hi : i ∈ s.U) (x) (hx : x ∈ s.row i) (y) (hy : y ∈ s.row i)
    (ne : x ≠ y) (px : s.F x < M.miss (s.row i) x) (py : s.F y < M.miss (s.row i) y) :
    M.G.Adj x y := by
  by_contra no
  let R : Finset V := {x,y}
  have card : R.card = 2 := by simp [R,ne]
  have ind : M.G.IsIndepSet (R:Set V) := by
    intro u hu v hv n
    simp only [R,mem_coe,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact (n rfl).elim
    · exact no
    · exact fun h => no h.symm
    exact (n rfl).elim
  have whole : R ⊆ s.row i := insert_subset hx (singleton_subset_iff.mpr hy)
  have small (u) (hu : u ∈ R) : s.F u < 0.224613 := by
    rcases mem_insert.mp hu with h|h
    · rw [h];exact s.deficient hi hx px
    rw [mem_singleton.mp h];exact s.deficient hi hy py
  have ct := s.count
  cases i with
  | inl t =>
    have ht := inl_mem_disjSum.mp hi
    have cnt := card_erase_add_one ht
    refine s.two_rows (L:=s.L.erase t) (J:=s.J) (erase_subset ..) Subset.rfl ind card
      (by omega) ?_ ?_ ?_ small
    · intro i m u hu
      exact disjoint_right.mp (s.plan.fixed.sep (mem_of_mem_erase m) ht (mem_erase.mp m).1) (whole hu)
    · intro j m u hu h
      exact disjoint_left.mp (s.outY ht) (whole hu) (s.subY m h)
    intro u hu i m j n a b
    by_contra e
    have st := s.plan.fixed.supp t ht u (whole hu)
    have one : i ∈ support M.G s.P u :=
      mem_filter.mpr ⟨s.plan.assigned.light (mem_of_mem_erase m),a⟩
    have two : j ∈ support M.G s.P u :=
      mem_filter.mpr ⟨s.plan.assigned.light (mem_of_mem_erase n),b⟩
    rw [M.full_pair s.plan.assigned.p one two e,mem_insert,mem_singleton] at st
    exact st.elim (Ne.symm (mem_erase.mp m).1) (Ne.symm (mem_erase.mp n).1)
  | inr t =>
    have ht := inr_mem_disjSum.mp hi
    have cnt := card_erase_add_one ht
    refine s.two_rows (L:=s.L) (J:=s.J.erase t) Subset.rfl (erase_subset ..) ind card
      (by omega) ?_ ?_ ?_ small
    · intro i m u hu
      exact disjoint_right.mp (s.outY m) (s.subY ht (whole hu))
    · intro j m u hu
      exact disjoint_right.mp (s.rows.sep (mem_of_mem_erase m) ht (mem_erase.mp m).1) (whole hu)
    intro u hu i m j n a b
    have y' := s.subY ht (whole hu)
    exact (s.plan.assigned.unique u y' i m a).symm.trans (s.plan.assigned.unique u y' j n b)

include s in
theorem impossible : False := s.close (fun i hi x hx y hy => s.adjacent i hi x hx y hy)
#print axioms impossible

end State

end CaseB.Model
end
