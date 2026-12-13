import Conditional
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace Davis617.Model
set_option maxHeartbeats 1600000
variable {V : Type*} (M : Model V) {P L Y : Finset V} {r k : ℕ}
variable [Fintype V]
namespace State
variable {M : Model V} (s : M.State r)

variable {S R : Finset V} {x : V}

lemma sum_one (sub : S ⊆ s.L) (size : S.card ≤ 1) :
    (∑ i ∈ S, M.cross (s.C i) s.Y) ≤ 0.01529 := by
  rcases lt_or_eq_of_le size with h|h
  · rw [card_eq_zero.mp (show S.card = 0 by omega),sum_empty];norm_num
  exact (s.bud S sub).1 h

lemma sum_two (sub : S ⊆ s.L) (size : S.card ≤ 2) :
    (∑ i ∈ S, M.cross (s.C i) s.Y) ≤ 0.01536 := by
  rcases lt_or_eq_of_le size with h|h
  · exact (s.sum_one sub (by omega)).trans (by norm_num)
  exact (s.bud S sub).2.1 h

lemma light_limit {i} (hi : i ∈ s.L) (out : x ∉ s.B i)
    {z : ℝ} (base : 0.194 ≤ z) (small : s.F x ≤ z) :
    M.deg (s.C i) x ≤ z+0.032 := by
  rcases le_or_gt 0.059 (M.deg (s.C i) x) with h|h
  · have u := s.credit_le (inl_mem_disjSum.mpr hi) x
    rw [s.light_credit out h] at u
    linarith
  linarith

lemma heavy_limit {j} (hj : j ∈ s.J) (out : x ∉ s.H j)
    {z : ℝ} (base : 0.194 ≤ z) (small : s.F x ≤ z) :
    M.deg (s.H j) x ≤ z+0.083 := by
  rcases le_or_gt 0.277 (M.deg (s.H j) x) with h|h
  · have u := s.credit_le (inr_mem_disjSum.mpr hj) x
    rw [s.heavy_credit out h] at u
    linarith
  linarith

lemma one_budget {z : ℝ} (lo : 0.194 ≤ z) (pay : (∑ y ∈ R, s.F y) ≤ z)
    (sub : S ⊆ s.L) (size : S.card ≤ 1) :
    let f := max 0.022 (0.96615-z)
    let d := z-0.081
    let e := max z (0.8755-z)-0.081
    (0.02515+first.O)/(d*e)+s.singleBound first R S f/d+forcedCost S f < 1 := by
  dsimp only
  have fc : forcedCost S (max 0.022 (0.96615-z)) = 0 := by
    have eq : S.card = 0 ∨ S.card = 1 := by omega
    rcases eq with h|h <;> simp [forcedCost,h]
  rw [fc,add_zero]
  refine lt_of_le_of_lt ?_ (one_point lo)
  have n : (S.card:ℝ) ≤ 1 := by exact_mod_cast size
  have u : S.card*g*first.Q ≤ g*15.17 := by
    change S.card*g*15.17 ≤ _
    unfold g;linarith
  unfold one
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by linarith))
  unfold singleBound
  exact add_le_add (div_le_div_of_nonneg_right (add_le_add (s.sum_one sub size) u)
    (le_max_of_le_left (by norm_num))) (mul_le_mul_of_nonneg_left pay first.bnn)

theorem no_large {j : Finset V} (hj : j ∈ s.J) (hx : x ∈ s.H j)
    (pay : s.F x < M.miss (s.H j) x) : M.miss (s.H j) x < 0.194 := by
  let z := M.miss (s.H j) x
  by_contra! lo
  change 0.194 ≤ z at lo
  have y := s.subY hj hx
  let S := s.active s.L {x}
  have sub : S ⊆ s.L := s.active_sub _ _
  have size : S.card ≤ 1 := by
    refine (s.active_card (L:=s.L) (R:={x}) ?_).trans (by simp)
    intro u hu i hi t ht a b
    rw [mem_singleton.mp hu] at a b
    exact (s.plan.assigned.unique _ y _ hi a).symm.trans (s.plan.assigned.unique _ y _ ht b)
  have outside (i) (hi : i ∈ s.L) : x ∉ s.B i := disjoint_right.mp (s.outY hi) y
  let f := max 0.022 (0.96615-z)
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
    change 0.96615-z ≤ M.mass (s.C i)-M.deg (s.C i) x
    linarith only [l,g]
  let D := z-0.081
  let E := max z (0.8755-z)-0.081
  have bound (i) (hi : i ∈ s.J) : z ≤ M.miss (s.H i) x := by
    by_cases e : j = i
    · subst i; exact le_rfl
    exact s.move _ hj _ hi e x hx
  have each (i) (hi : i ∈ s.J) : D ≤ M.mass (s.candidates first {x} i) := by
    refine le_trans ?_ (s.cand_mass first {x} i)
    rw [M.safe_one]
    exact sub_le_sub (bound i hi) (le_refl _)
  have other (i) (hi : i ∈ s.J) (ne : j ≠ i) : E ≤ M.mass (s.candidates first {x} i) := by
    refine le_trans ?_ (s.cand_mass first {x} i)
    rw [M.safe_one]
    have xout := disjoint_left.mp (s.rows.sep hj hi ne) hx
    have t := s.heavy_limit hi xout lo pay.le
    refine sub_le_sub ?_ (le_refl _)
    refine max_le (bound i hi) ?_
    unfold miss
    linarith only [s.hsize i hi,t]
  refine s.deny first (L:=s.L) (J:=s.J) (R:={x}) (f:=f) (D:=D) (E:=E)
    Subset.rfl Subset.rfl (by simp [SimpleGraph.isIndepSet_iff])
    (by have := s.count;rw [card_singleton];omega)
    (fun i hi u hu => by rw [mem_singleton.mp hu];exact outside i hi)
    (by simp [first]) (lt_of_lt_of_le (by norm_num : (0:ℝ)<0.022) (le_max_left ..))
    large (by unfold D;linarith) (sub_le_sub (le_max_left ..) le_rfl) each ?_
    (s.one_budget lo (by simpa using pay.le) sub size)
  intro u hu v hv ne
  by_cases e : j = u
  · exact Or.inr (other v hv (e.symm ▸ ne))
  exact Or.inl (other u hu e)

lemma deficient {i} (hi : i ∈ s.U) (hx : x ∈ s.row i) (pay : s.F x < M.miss (s.row i) x) :
    s.F x < 0.194 := by
  cases i with
  | inl i => exact pay.trans (s.plan.fixed.miss i (inl_mem_disjSum.mp hi) x hx)
  | inr j => exact pay.trans (s.no_large (inr_mem_disjSum.mp hi) hx pay)
#print axioms no_large

end State

end Davis617.Model
end
