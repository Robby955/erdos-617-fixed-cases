module
public import New617.RankRestart
@[expose] public section
open Finset
open scoped Classical
namespace CaseA
variable {V : Type*} {P : Finset V} {d : V → ℝ}

/-- Start with the guaranteed combined deficit in two distinct rows. -/
lemma spent_two (low : ∑ i ∈ P, d i < 1)
    (large : ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ (4:ℝ)/25 < d i + d j) :
    Spent P d 2 0.84 := by
  obtain ⟨i,hi,j,hj,ne,h⟩ := large
  have sub : {i,j} ⊆ P := insert_subset hi (singleton_subset_iff.mpr hj)
  refine ⟨{i,j},sub,by simp [ne],?_⟩
  have sum := sum_sdiff sub (f := d)
  rw [sum_insert (by simpa using ne),sum_singleton] at sum
  linarith only [sum,h,low]

/-- After a failed test there are N+1 indices above the current threshold.
Keep the q indices already paid for and add m−q of the others. -/
lemma next_rank_credit (sz : 20000 ≤ P.card)
    (nn : ∀ i ∈ P, 0 ≤ d i) (no : ∀ c T, Seed c P T d → False)
    (c : Plan) {n : ℕ} {b : ℝ} (old : Spent P d n b)
    (inc : n ≤ c.N) (budget : b ≤ c.A)
    {q : ℕ} {cost : ℝ} (base : Spent P d q cost)
    {m : ℕ} (l : q ≤ m) (u : m ≤ c.N+1) :
    Spent P d m (cost - ((m:ℝ)-q)*c.a) := by
  obtain ⟨T,tp,tc,big,i,hi,h⟩ := rank_exchange nn no c old inc budget (c.ncap.trans sz)
  obtain ⟨ip,it⟩ := mem_sdiff.mp hi
  obtain ⟨Q,qp,qc,left⟩ := base
  have room : m-q ≤ (insert i T \ Q).card := by
    have eq := card_sdiff_add_card_inter (insert i T) Q
    rw [card_insert_of_notMem it,tc] at eq
    have overlap : (insert i T ∩ Q).card ≤ Q.card := card_le_card inter_subset_right
    omega
  obtain ⟨U,sub,uc⟩ := exists_subset_card_eq room
  have fresh : U ⊆ P \ Q := sub.trans (sdiff_subset_sdiff (insert_subset ip tp) Subset.rfl)
  have dis : Disjoint Q U := disjoint_left.mpr fun _ hq hu => (mem_sdiff.mp (fresh hu)).2 hq
  refine ⟨Q ∪ U,union_subset qp (fresh.trans sdiff_subset),?_,?_⟩
  · rw [card_union_of_disjoint dis,qc,uc,Nat.add_sub_of_le l]
  have earn : ∀ j ∈ U, c.a ≤ d j := by
    intro j hj
    rcases mem_insert.mp (mem_sdiff.mp (sub hj)).1 with rfl|t
    · exact h.le
    exact (big j t).le
  have earned := sum_le_sum earn
  rw [sum_const,nsmul_eq_mul,uc,Nat.cast_sub l] at earned
  have total := sum_sdiff fresh (f := d)
  rw [sdiff_sdiff_left] at total
  linarith only [total,earned,left]

#print axioms spent_two
#print axioms next_rank_credit
end CaseA
