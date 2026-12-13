module

public import Cutoff298.Supports
public import Cutoff298.CaseBConditional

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

variable {S R : Finset V} {x : V}

lemma sum_one (sub : S ⊆ s.L) (size : S.card ≤ 1) :
    (∑ i ∈ S, M.cross (s.C i) s.Y) ≤ 0.012328 - s.gap := by
  rcases lt_or_eq_of_le size with h|h
  · rw [card_eq_zero.mp (show S.card = 0 by omega),sum_empty];linarith only [s.gap_le]
  exact (s.bud S sub).1 h

lemma sum_two (sub : S ⊆ s.L) (size : S.card ≤ 2) :
    (∑ i ∈ S, M.cross (s.C i) s.Y) ≤ 0.012451 - s.gap := by
  rcases lt_or_eq_of_le size with h|h
  · exact (s.sum_one sub (by omega)).trans (by linarith)
  exact (s.bud S sub).2.1 h

lemma light_limit {i} (hi : i ∈ s.L) (out : x ∉ s.B i)
    {z : ℝ} (base : 0.224613 ≤ z) (small : s.F x ≤ z) :
    M.deg (s.C i) x ≤ z+0.038711 := by
  rcases le_or_gt 0.078248 (M.deg (s.C i) x) with h|h
  · have u := s.credit_le (inl_mem_disjSum.mpr hi) x
    rw [s.light_credit out h] at u
    linarith
  linarith

lemma heavy_limit {j} (hj : j ∈ s.J) (out : x ∉ s.H j)
    {z : ℝ} (base : 0.224613 ≤ z) (small : s.F x ≤ z) :
    M.deg (s.H j) x ≤ z+0.064915 := by
  rcases le_or_gt 0.289528 (M.deg (s.H j) x) with h|h
  · have u := s.credit_le (inr_mem_disjSum.mpr hj) x
    rw [s.heavy_credit out h] at u
    linarith
  linarith

/-- An increase in the crossing estimate is offset by a decrease in the
contact estimate whenever the two list denominators satisfy the stated ratio. -/
lemma balance {d e f c X u U v V : ℝ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (ratio : c*f ≤ e)
    (contact : u ≤ U - s.gap) (rest : v ≤ V) :
    (X+c*s.gap)/(d*e)+(u/f+v)/d ≤ X/(d*e)+(U/f+V)/d := by
  have comp : c*s.gap/e ≤ s.gap/f := by
    apply (div_le_div_iff₀ he hf).mpr
    linarith only [mul_le_mul_of_nonneg_right ratio s.gap_nn]
  have drop := div_le_div_of_nonneg_right contact hf.le
  rw [sub_div] at drop
  rw [mul_comm d e, ← div_div, ← div_div X, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [add_div]
  linarith only [comp,drop,rest]

lemma one_budget {z : ℝ} (lo : 0.224613 ≤ z) (pay : (∑ y ∈ R, s.budget y) ≤ z)
    (sub : S ⊆ s.L) (size : S.card ≤ 1) :
    let f := max 0.017628 (0.957979-z)
    let d := z-0.110623
    let e := max z (0.896588-z)
    (0.007609+first.O+(1-first.Q/41)*s.gap)/(d*e)+s.singleBound first R S f/d+forcedCost S f < 1 := by
  dsimp only
  have fc : forcedCost S (max 0.017628 (0.957979-z)) = 0 := by
    have eq : S.card = 0 ∨ S.card = 1 := by omega
    rcases eq with h|h <;> simp [forcedCost,h]
  rw [fc,add_zero]
  refine lt_of_le_of_lt ?_ (one_point lo)
  have n : (S.card:ℝ) ≤ 1 := by exact_mod_cast size
  have u : S.card*g*first.Q ≤ g*12.9284 := by
    change S.card*g*12.9284 ≤ _
    unfold g;linarith
  unfold one singleBound
  have he : 0 < max z (0.896588-z) :=
    lt_of_lt_of_le (by linarith : 0 < z) (le_max_left ..)
  have hf : 0 < max 0.017628 (0.957979-z) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<0.017628) (le_max_left ..)
  have ratio : (1-first.Q/41)*max 0.017628 (0.957979-z) ≤ max z (0.896588-z) := by
    change (1-12.9284/41)*max 0.017628 (0.957979-z) ≤ _
    rcases max_choice (0.017628:ℝ) (0.957979-z) with h|h <;> rw [h] <;>
      linarith only [le_max_left z (0.896588-z),le_max_right z (0.896588-z)]
  refine s.balance (by linarith) he hf ratio ?_ (mul_le_mul_of_nonneg_left pay first.bnn)
  linarith only [s.sum_one sub size,u]

theorem no_large {j : Finset V} (hj : j ∈ s.J) (hx : x ∈ s.H j)
    (pay : s.F x < M.miss (s.H j) x) : M.miss (s.H j) x < 0.224613 := by
  let z := M.miss (s.H j) x
  by_contra! lo
  change 0.224613 ≤ z at lo
  have y := s.subY hj hx
  let S := s.active s.L {x}
  have sub : S ⊆ s.L := s.active_sub _ _
  have size : S.card ≤ 1 := by
    refine (s.active_card (L:=s.L) (R:={x}) ?_).trans (by simp)
    intro u hu i hi t ht a b
    rw [mem_singleton.mp hu] at a b
    exact (s.plan.assigned.unique _ y _ hi a).symm.trans (s.plan.assigned.unique _ y _ ht b)
  have outside (i) (hi : i ∈ s.L) : x ∉ s.B i := disjoint_right.mp (s.outY hi) y
  let f := max 0.017628 (0.957979-z)
  have large (i) (hi : i ∈ S) : f ≤ M.mass (M.safe (s.C i) {x}) := by
    obtain ⟨m,u,t,h⟩ := mem_filter.mp hi
    rw [mem_singleton.mp t] at h
    have ix := s.plan.assigned.unique x y _ m h
    have c := s.plan.assigned.keep i m x (mem_filter.mpr ⟨y,ix⟩)
    rw [M.option_mass] at c
    rw [M.safe_one]
    refine max_le c ?_
    have l := s.lower i m
    have g := s.light_limit m (outside i m) lo pay.le
    unfold a at l
    change 0.957979-z ≤ M.mass (s.C i)-M.deg (s.C i) x
    linarith only [l,g]
  let D := z-0.110623
  let E := max z (0.896588-z)
  have bound (i) (hi : i ∈ s.J) : z ≤ M.miss (s.H i) x := by
    by_cases e : j = i
    · subst i; exact le_rfl
    exact s.move _ hj _ hi e x hx
  have each (i) (hi : i ∈ s.J) : D ≤ M.mass (s.candidates first {x} i) := by
    refine le_trans ?_ (s.cand_mass first {x} i)
    rw [M.safe_one]
    exact sub_le_sub (bound i hi) (le_refl _)
  have other (i) (hi : i ∈ s.J) (ne : j ≠ i) : E ≤ M.mass (M.safe (s.H i) {x}) := by
    rw [M.safe_one]
    have xout := disjoint_left.mp (s.rows.sep hj hi ne) hx
    have t := s.heavy_limit hi xout lo pay.le
    refine max_le (bound i hi) ?_
    unfold miss
    linarith only [s.hsize i hi,t]
  refine s.deny first (L:=s.L) (J:=s.J) (R:={x}) (f:=f) (D:=D) (E:=E)
    Subset.rfl Subset.rfl (by simp [SimpleGraph.isIndepSet_iff])
    (by have := s.count;rw [card_singleton];omega)
    (fun i hi u hu => by rw [mem_singleton.mp hu];exact outside i hi)
    (by simp [first]) (lt_of_lt_of_le (by norm_num : (0:ℝ)<0.017628) (le_max_left ..))
    large (by unfold D;linarith) (le_trans (by unfold D;linarith : D ≤ z) (le_max_left ..)) each ?_
    (s.one_budget lo (by
      rw [sum_singleton]
      unfold budget
      exact max_le (by linarith only [pay.le]) (by linarith only [lo])) sub size)
  intro u hu v hv ne
  apply le_trans _ (s.candidate_pair first {x} hu hv ne)
  have all (i) (hi : i ∈ s.J) : z ≤ M.mass (M.safe (s.H i) {x}) := by
    rw [M.safe_one]
    exact bound i hi
  change z - 0.110623 + E ≤ _ + _ - 0.110623
  by_cases e : j = u
  · subst u
    linarith only [all j hu, other v hv ne]
  linarith only [other u hu e, all v hv]

lemma deficient {i} (hi : i ∈ s.U) (hx : x ∈ s.row i) (pay : s.F x < M.miss (s.row i) x) :
    s.F x < 0.224613 := by
  cases i with
  | inl i => exact pay.trans (s.plan.fixed.miss i (inl_mem_disjSum.mp hi) x hx)
  | inr j => exact pay.trans (s.no_large (inr_mem_disjSum.mp hi) hx pay)
#print axioms no_large

end State

end CaseB.Model
end
