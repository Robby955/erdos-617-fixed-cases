module
public import New617.Rank
@[expose] public section
open Finset
open scoped Classical
namespace CaseA
variable {V : Type*} {P : Finset V} {d : V → ℝ}

/-- A maximum-weight set of size N uses no more outside budget than any earlier
selection of at most N indices. If the seed test fails, even its lightest member
has deficit above the current threshold. -/
private lemma rank_exchange (nn : ∀ i ∈ P, 0 ≤ d i)
    (no : ∀ c T, Seed c P T d → False)
    (c : Setup) {n : ℕ} {b : ℝ} (old : Spent P d n b)
    (inc : n ≤ c.N) (budget : b ≤ c.A) (room : c.N ≤ P.card) :
    ∃ T ⊆ P, T.card = c.N ∧ (∀ j ∈ T, c.a < d j) ∧ ∃ i ∈ P \ T, c.a < d i := by
  obtain ⟨S, sp, sc, sd⟩ := old
  obtain ⟨U, su, up, uc⟩ := exists_subsuperset_card_eq sp (sc.le.trans inc) room
  obtain ⟨T, ht, best⟩ := (P.powersetCard c.N).exists_max_image (fun X => ∑ i ∈ X, d i)
    ⟨U, mem_powersetCard.mpr ⟨up, uc⟩⟩
  obtain ⟨tp, tc⟩ := mem_powersetCard.mp ht
  have bound : ∑ i ∈ P \ T, d i ≤ c.A := by
    have a := sum_le_sum_of_subset_of_nonneg su (f := d) fun i hi _ => nn i (up hi)
    have b := best U (mem_powersetCard.mpr ⟨up, uc⟩)
    linarith only [sum_sdiff sp (f := d), sum_sdiff tp (f := d), a, b, sd, budget]
  have ex : ∃ i ∈ P \ T, c.a < d i := by
    by_contra! light
    exact no c T ⟨tp, tc, light, bound⟩
  obtain ⟨i, hi, large⟩ := ex
  refine ⟨T, tp, tc, ?_, i, hi, large⟩
  intro j hj
  obtain ⟨ip, it⟩ := mem_sdiff.mp hi
  have fresh : i ∉ T.erase j := fun h => it (mem_of_mem_erase h)
  have eq : (insert i (T.erase j)).card = c.N := by
    rw [card_insert_of_notMem fresh, card_erase_add_one hj, tc]
  have swap := best (insert i (T.erase j))
    (mem_powersetCard.mpr ⟨insert_subset ip ((erase_subset ..).trans tp), eq⟩)
  rw [sum_insert fresh] at swap
  linarith only [swap, sum_erase_add _ d hj, large]

private lemma spent_of_rank {T : Finset V} {a : ℝ} {n : ℕ}
    (tp : T ⊆ P) (tc : T.card = n) (large : ∀ j ∈ T, a < d j)
    (low : ∑ i ∈ P, d i < 1) : Spent P d n (1-(n:ℝ)*a) := by
  refine ⟨T, tp, tc, ?_⟩
  have q := sum_le_sum fun j hj => (large j hj).le
  rw [sum_const, nsmul_eq_mul, tc] at q
  linarith only [sum_sdiff tp (f := d), q, low]

/-- Reprice all N+1 selected indices at the current threshold. -/
lemma next_rank_restart (sz : 139900 ≤ P.card)
    (nn : ∀ i ∈ P, 0 ≤ d i) (no : ∀ c T, Seed c P T d → False)
    (c : Setup) {n : ℕ} {b : ℝ} (old : Spent P d n b)
    (inc : n ≤ c.N) (budget : b ≤ c.A) (low : ∑ i ∈ P, d i < 1) :
    Spent P d (c.N+1) (1-((c.N:ℝ)+1)*c.a) := by
  obtain ⟨T, tp, tc, big, i, hi, h⟩ := rank_exchange nn no c old inc budget (c.ncap.trans sz)
  obtain ⟨ip, it⟩ := mem_sdiff.mp hi
  have count : (insert i T).card = c.N+1 := by rw [card_insert_of_notMem it, tc]
  have all : ∀ j ∈ insert i T, c.a < d j := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact h
    exact big j hj
  simpa only [Nat.cast_add, Nat.cast_one] using
    spent_of_rank (insert_subset ip tp) count all low

/-- Keep exactly N indices, so another test at this rank can use the smaller budget. -/
lemma next_rank_retry (sz : 139900 ≤ P.card)
    (nn : ∀ i ∈ P, 0 ≤ d i) (no : ∀ c T, Seed c P T d → False)
    (c : Setup) {n : ℕ} {b : ℝ} (old : Spent P d n b)
    (inc : n ≤ c.N) (budget : b ≤ c.A) (low : ∑ i ∈ P, d i < 1) :
    Spent P d c.N (1-(c.N:ℝ)*c.a) := by
  obtain ⟨T, tp, tc, big, _⟩ := rank_exchange nn no c old inc budget (c.ncap.trans sz)
  exact spent_of_rank tp tc big low

end CaseA
