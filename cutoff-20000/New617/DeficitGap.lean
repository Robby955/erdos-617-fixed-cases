module
public import Cutoff298.CaseACost

@[expose] public section
noncomputable section
open scoped Classical
open Finset Davis617 CaseA
namespace Row617.Exchange

variable {V : Type*} {G : SimpleGraph V} {A B : Finset V}

/-- Ordered nonedges, with no loops. -/
def gap (G : SimpleGraph V) (x y : V) : ℝ := if Gᶜ.Adj x y then 1 else 0

def Floor (G : SimpleGraph V) (r : ℕ) :=
  ∀ U : Finset V, 2*((r:ℝ)-1)*(U.card-(r:ℝ)) ≤ rect (gap G) U U

def holes (G : SimpleGraph V) (A : Finset V) (x : V) :=
  A.filter (fun a => ¬touch G a x)

lemma gap_sym (x y : V) : gap G x y = gap G y x := by
  simp [gap,Gᶜ.adj_comm (v := x)]

lemma gap_sum (A : Finset V) (x : V) :
    ∑ a ∈ A, gap G a x = ((holes G A x).card:ℝ) := by
  unfold holes
  rw [← sum_boole]
  exact sum_congr rfl fun a _ => by simp [gap,SimpleGraph.compl_adj,touch,not_or]

lemma gap_clique {A : Finset V} (c : G.IsClique (A:Set V)) :
    rect (gap G) A A = 0 := by
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  have ne : ¬Gᶜ.Adj a b := fun h => h.2 (c ha hb h.1)
  simp [gap,ne]

lemma gap_union {A B : Finset V} (dis : Disjoint A B) :
    rect (gap G) (A ∪ B) (A ∪ B) =
      rect (gap G) A A + rect (gap G) B B + 2*rect (gap G) A B := by
  have ex : rect (gap G) B A = rect (gap G) A B := by
    unfold rect; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => gap_sym _ _
  unfold rect at *
  simp only [sum_union dis, sum_add_distrib]
  linarith only [ex]

lemma holes_union (G : SimpleGraph V) (dis : Disjoint A B) (x : V) :
    (holes G (A ∪ B) x).card = (holes G A x).card + (holes G B x).card := by
  unfold holes
  rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))]

lemma within (G : SimpleGraph V) (B : Finset V) :
    rect (gap G) B B ≤ (B.card:ℝ) * (B.card-1:ℝ) := by
  have h (b) (hb : b ∈ B) : (∑ y ∈ B, gap G b y) ≤ (B.card:ℝ)-1 := by
    calc
      _ ≤ ∑ y ∈ B, (1 - (if y = b then (1:ℝ) else 0)) := by
        apply sum_le_sum
        intro y _
        by_cases he : y = b
        · subst y; simp [gap]
        simp [gap,he]; split <;> norm_num
      _ = _ := by simp [sum_sub_distrib,hb]
  simpa only [rect,sum_const,nsmul_eq_mul] using sum_le_sum h

/-- A complete rectangle consumes its full area in the complement of the gap sum. -/
private lemma covered_rect {V : Type*} {G : SimpleGraph V} {S T A B : Finset V}
    (aa : A ⊆ S) (bb : B ⊆ T)
    (all : ∀ a ∈ A, ∀ b ∈ B, touch G a b) :
    rect (gap G) S T + (A.card : ℝ) * B.card ≤ (S.card : ℝ) * T.card := by
  have nn (a b : V) : 0 ≤ 1 - gap G a b := by
    unfold gap
    split <;> norm_num
  have area : (A.card : ℝ) * B.card ≤ rect (fun a b => 1 - gap G a b) S T := by
    calc
      _ = ∑ _a ∈ A, ∑ _b ∈ B, (1 : ℝ) := by simp
      _ = ∑ a ∈ A, ∑ b ∈ B, (1 - gap G a b) := by
        refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
        have no : ¬Gᶜ.Adj a b := fun h => (all a ha b hb).elim h.1 h.2
        simp [gap, no]
      _ ≤ ∑ a ∈ A, ∑ b ∈ T, (1 - gap G a b) :=
        sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg bb fun b _ _ => nn a b
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg aa fun a _ _ => sum_nonneg fun b _ => nn a b
  unfold rect at *
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at area
  linarith only [area]

/-- Two sufficiently wide singleton rows cannot contain a complete p by p rectangle. -/
theorem cross_product {V : Type*} [Fintype V] {r p : ℕ} {G : SimpleGraph V}
    {P F : Finset V} (q : Pivots G P r) (low : Floor G r) (fp : F ⊆ P)
    (test : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      r+(r-(singles G P i).card)*(r-(singles G P j).card) < p*p) :
    ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ A ⊆ singles G P i, ∀ B ⊆ singles G P j,
      p ≤ A.card → p ≤ B.card → ∃ a ∈ A, ∃ b ∈ B, ¬touch G a b := by
  classical
  intro i hi j hj ne A aa B bb pa pb
  by_contra! all
  let S := singles G P
  have dis : Disjoint (S i) (S j) := by
    refine disjoint_left.mpr fun x xi xj => ne (singleton_inj.mp ?_)
    exact (mem_filter.mp xi).2.symm.trans (mem_filter.mp xj).2
  have lower := low (S i ∪ S j)
  rw [gap_union dis, gap_clique (q.rowClique i (fp hi)), gap_clique (q.rowClique j (fp hj)),
    card_union_of_disjoint dis] at lower
  push_cast at lower
  have upper : rect (gap G) (S i) (S j) + (A.card : ℝ) * B.card ≤
      ((S i).card : ℝ) * (S j).card := covered_rect aa bb all
  have bounds (x) (hx : x ∈ F) : (S x).card ≤ r := q.cl _ (q.rowClique x (fp hx))
  have big := (Nat.cast_lt (α:=ℝ)).mpr ((test i hi j hj ne).trans_le (Nat.mul_le_mul pa pb))
  change ((r+(r-(S i).card)*(r-(S j).card):ℕ):ℝ) < _ at big
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (bounds i hi),Nat.cast_sub (bounds j hj),
    Nat.cast_mul] at big
  linarith only [lower, upper, big, (Nat.cast_le (α:=ℝ)).mpr (bounds i hi),
    (Nat.cast_le (α:=ℝ)).mpr (bounds j hj)]

end Row617.Exchange
end
