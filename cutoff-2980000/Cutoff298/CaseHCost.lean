module

public import Cutoff298.Supports
public import Cutoff298.Pivot

@[expose] public section

open Davis617
/- Deterministic substitute for the exponential races in the partition argument.
All sums of symmetric pair costs below count ordered pairs. -/
namespace CaseH
open Finset
open scoped Classical
noncomputable section

variable {V : Type*}

structure Model (V : Type*) where
  G : SimpleGraph V
  ρ : ℝ
  pos : 0 < ρ
  small : ρ ≤ 1/1000
  cost : V → V → ℝ
  sym : ∀ x y, cost x y = cost y x
  nn : ∀ x y, 0 ≤ cost x y
  diag : ∀ x, cost x x = 0

def rect (f : V → V → ℝ) (S T : Finset V) := ∑ x ∈ S, ∑ y ∈ T, f x y

lemma decomp (f : V → V → ℝ) (sym : ∀ x y, f x y = f y x)
    {S U : Finset V} (sub : S ⊆ U) :
    rect f U U = rect f (U \ S) (U \ S) + 2*rect f S U - rect f S S ∧
    rect f S U - rect f S S = rect f S (U \ S) := by
  have split (A : Finset V) : rect f A U = rect f A S + rect f A (U \ S) := by
    unfold rect
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => (sum_sdiff sub).symm.trans (add_comm ..)
  have sw : rect f (U \ S) S = rect f S (U \ S) := by
    unfold rect
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sym j i
  have h : rect f U U = rect f S U + rect f (U \ S) U :=
    (sum_sdiff sub).symm.trans (add_comm ..)
  constructor
  · linarith only [h,split S,split (U \ S),sw]
  · linarith only [split S]

namespace Model
variable (M : Model V)
def cl (x y : V) : ℝ := if touch M.G x y then 1 else 0
lemma clsym (x y : V) : M.cl x y = M.cl y x := by
  simp [cl,touch,eq_comm (a := x),M.G.adj_comm (v := x)]
def mass (U : Finset V) := M.ρ * U.card
def phi (U : Finset V) := 2*M.mass U - M.ρ^2*rect M.cl U U
def W (U : Finset V) := (M.mass U)^2 - M.ρ^2*rect M.cl U U
def block (U : Finset V) := (1-M.mass U)^2+M.W U
def pay (U : Finset V) (x : V) := M.ρ * ∑ y ∈ U, M.cost x y
def deg (U : Finset V) (x : V) := M.ρ * ∑ y ∈ U, M.cl x y
def pot (A B : ℝ) (U : Finset V) (h : V → ℝ) :=
  M.phi U - A*M.ρ^2*rect M.cost U U - B*M.ρ*(∑ x ∈ U, h x)
def score (A B : ℝ) (U : Finset V) (h : V → ℝ) (x : V) :=
  2*M.deg U x + A*M.pay U x + B*h x
def part (U : Finset V) (x : V) := U.filter fun y => touch M.G x y
def follow (h : V → ℝ) (x : V) (y : V) := h y + M.cost x y
def Cap (U : Finset V) (h : V → ℝ) (k : ℝ) : Prop :=
  ∀ I ⊆ U, M.G.IsIndepSet (I : Set V) →
    (I.card:ℝ) - rect M.cost I I / 2 - (∑ x ∈ I, h x) ≤ k

variable {M} {S U : Finset V} {x : V} {h : V → ℝ} {k : ℝ}
lemma Cap.sub (bound : M.Cap U h k) (sub : S ⊆ U) : M.Cap S h k :=
  fun I hi => bound I (hi.trans sub)

lemma Cap.take (bound : M.Cap U h k) (hx : x ∈ U) :
    M.Cap (U \ M.part U x) (M.follow h x) (k-1+h x) := by
  intro I hi ind
  have av (i) (mem : i ∈ I) : ¬touch M.G x i :=
    fun ht => (mem_sdiff.mp (hi mem)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hi mem)).1,ht⟩)
  have out : x ∉ I := fun he => av _ he (.inl rfl)
  have ip : M.G.IsIndepSet (insert x I : Finset V) := by
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · exact (ne rfl).elim
    · exact fun ht => av _ hb' (.inr ht)
    · exact fun ht => av _ ha' (.inr ht.symm)
    · exact ind ha' hb' ne
  have hyp := bound (insert x I) (insert_subset hx (hi.trans sdiff_subset)) ip
  have eq : rect M.cost (insert x I) (insert x I) =
      2*(∑ i ∈ I, M.cost x i)+rect M.cost I I := by
    unfold rect
    simp only [sum_insert out, M.diag,zero_add,sum_add_distrib]
    rw [show (∑ i ∈ I, M.cost i x) = ∑ i ∈ I, M.cost x i from sum_congr rfl fun i _ => M.sym i x]
    ring
  rw [eq,card_insert_of_notMem out,Nat.cast_add,Nat.cast_one,sum_insert out] at hyp
  simp only [follow,sum_add_distrib]
  linarith only [hyp]

variable (M)
lemma nonW (U : Finset V) : 0 ≤ M.W U := by
  have upper : rect M.cl U U ≤ (U.card:ℝ)^2 := by
    calc
      _ ≤ ∑ _ ∈ U, ∑ _ ∈ U, (1:ℝ) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => by unfold cl; split <;> norm_num
      _ = _ := by simp [sq]
  unfold W mass
  rw [mul_pow]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left upper (sq_nonneg _))

lemma piece (hx : x ∈ U) : x ∈ M.part U x ∧ M.deg U x = M.mass (M.part U x) := by
  simp [part,cl,deg,mass,sum_boole]
  exact ⟨hx,.inl rfl⟩

lemma term (hx : x ∈ U) :
    M.ρ ≤ M.deg U x ∧ 0 ≤ M.pay U x := by
  constructor
  · rw [(M.piece hx).2]
    exact le_mul_of_one_le_right M.pos.le (by exact_mod_cast
      (show 1 ≤ (M.part U x).card from card_pos.mpr ⟨x,(M.piece hx).1⟩))
  · exact mul_nonneg M.pos.le (sum_nonneg fun i _ => M.nn _ i)

lemma diff (A B : ℝ) (h : V → ℝ) (sub : S ⊆ U) :
    M.pot A B U h - M.pot A B (U \ S) h =
      2*M.mass S + M.ρ^2*rect M.cl S S -
      M.ρ * (∑ y ∈ S, M.score A B U h y) -
      A*M.ρ^2*rect M.cost S (U \ S) := by
  have hs : (U.card:ℝ) = (S.card:ℝ) + (U \ S).card := by
    exact_mod_cast (show U.card = S.card + (U \ S).card by
      rw [card_sdiff_of_subset sub]; have := card_le_card sub; omega)
  have hp := decomp M.cl M.clsym sub
  have hc := decomp M.cost M.sym sub
  have hb := sum_sdiff (f := h) sub
  unfold pot phi mass score deg pay
  simp only [sum_add_distrib,← mul_sum]
  unfold rect at *
  rw [hp.1,hc.1,hs,← hb,← hc.2]
  ring

lemma discard (A B : ℝ) (h : V → ℝ) (hx : x ∈ U) :
    M.pot A B (U \ {x}) h - M.pot A B U h =
      M.ρ*(2*M.deg U x-2-M.ρ+2*A*M.pay U x+B*h x) := by
  have hc := (decomp M.cost M.sym (singleton_subset_iff.mpr hx)).2
  have eq := M.diff A B h (singleton_subset_iff.mpr hx)
  rw [← hc] at eq
  simp only [rect,sum_singleton,M.diag,mass,card_singleton,Nat.cast_one,
    score, show M.cl x x = 1 by simp [cl,touch]] at eq
  unfold pay at *
  linarith only [eq]

lemma select (A B : ℝ) (ha : 0 ≤ A) (h : V → ℝ) (hx : x ∈ U)
    (low : ∀ y ∈ U, M.score A B U h x ≤ M.score A B U h y) :
    let S := M.part U x
    M.pot A B U h - M.pot A B (U \ S) (M.follow h x) ≤
      1 - M.block S + (B-A*M.ρ)*M.pay (U \ S) x -
      A*M.deg U x*M.pay U x - B*M.deg U x*h x := by
  let S := M.part U x
  have sub : S ⊆ U := filter_subset ..
  have p := M.piece hx
  have inc : (S.card:ℝ)*M.score A B U h x ≤ ∑ y ∈ S, M.score A B U h y := by
    simpa using sum_le_sum (s := S) (fun i hi => low i (sub hi))
  have rectlo : (∑ y ∈ U \ S, M.cost x y) ≤ rect M.cost S (U \ S) :=
    single_le_sum (f := fun i => ∑ y ∈ U \ S, M.cost i y)
      (fun i _ => sum_nonneg fun j _ => M.nn i j) p.1
  have dif := M.diff A B h sub
  have eq : M.pot A B (U \ S) (M.follow h x) =
      M.pot A B (U \ S) h - B*M.pay (U \ S) x := by
    unfold pot follow pay; rw [sum_add_distrib]; ring
  dsimp only
  rw [eq]
  have ll := mul_le_mul_of_nonneg_left inc M.pos.le
  unfold score at ll
  unfold block W mass at *
  rw [p.2] at ll ⊢
  unfold pay at *
  unfold score pay at dif
  dsimp [S] at dif ll rectlo ⊢
  linarith only [dif,ll,mul_le_mul_of_nonneg_left rectlo (mul_nonneg ha (sq_nonneg M.ρ))]
end Model
end
end CaseH
