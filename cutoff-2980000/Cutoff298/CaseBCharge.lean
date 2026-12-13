module

public import Cutoff298.Supports
public import Cutoff298.CaseBTuran

@[expose] public section

open Davis617
namespace CaseB.Model
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V ι : Type*} (M : Model V) (T A : Finset V)

def miss (x : V) := M.mass T - M.deg T x

lemma miss_sum (x : V) : M.miss T x = M.ρ * ∑ y ∈ T, (1-M.cl x y) := by
  simp [miss,mass,deg,sum_sub_distrib,mul_sub]

lemma clique_W {T : Finset V} (clq : M.G.IsClique (T : Set V)) : M.W T = 0 := by
  have eq : rect M.cl T T = (T.card:ℝ)^2 := by
    calc
      _ = ∑ _x ∈ T, ∑ _y ∈ T, (1:ℝ) := by
        refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
        have adj : touch M.G x y := or_iff_not_imp_left.mpr (clq hx hy)
        simp [cl,adj]
      _ = _ := by simp [sq]
  unfold W mass
  rw [eq,mul_pow];ring

lemma add_rows (dis : Disjoint T A) :
    M.W (T ∪ A) = M.W T + M.W A + 2*M.ρ*(∑ x ∈ A, M.miss T x) := by
  have eqs : M.mass (T ∪ A) = M.mass T + M.mass A := by
    simp [mass,card_union_of_disjoint dis,mul_add]
  have cross : rect M.cl A (T ∪ A) = rect M.cl A T + rect M.cl A A := by
    simp only [rect,sum_union dis,sum_add_distrib]
  have e := (decomp M.cl M.clsym (show A ⊆ T ∪ A from subset_union_right)).1
  rw [union_sdiff_cancel_right dis,cross] at e
  have f : ∑ x ∈ A, M.miss T x = (A.card:ℝ)*M.mass T - M.ρ*rect M.cl A T := by
    simp [miss,deg,rect,sum_sub_distrib,mul_sum]
  unfold W
  rw [eqs,e,f]
  unfold mass
  ring

lemma miss_cap : M.W A ≤ M.mass A*(M.mass A-M.ρ) := by
  have upper : (A.card:ℝ) ≤ rect M.cl A A := by
    calc
      _ = ∑ _x ∈ A, (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have eq : M.cl i i = 1 := by simp [cl,touch]
        rw [← eq]
        exact single_le_sum (fun j _ => by unfold cl; split <;> norm_num) hi
  unfold W mass
  linarith only [mul_le_mul_of_nonneg_left upper (sq_nonneg M.ρ)]

/-- A normalized inequality for a row enlarged by its outside arrivals. -/
lemma arrival_floor (credit : V → ℝ) (dis : Disjoint T A)
    (floor : (1-M.ρ)*(M.mass (T ∪ A)-1) ≤ M.W (T ∪ A)/2)
    (price : ∀ x ∈ A, credit x + M.miss T x + (M.mass A-M.ρ)/2 ≤ 1-M.ρ) :
    (1-M.ρ)*(M.mass T-1) + M.ρ*(∑ x ∈ A, credit x) ≤ M.W T/2 := by
  have tot := sum_le_sum price
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at tot
  rw [M.add_rows T A dis,show M.mass (T ∪ A) = M.mass T+M.mass A by
    simp [mass,card_union_of_disjoint dis,mul_add]] at floor
  have c := M.miss_cap A
  have t := mul_le_mul_of_nonneg_left tot M.pos.le
  unfold mass at floor c t
  unfold mass
  linarith only [floor,c,t]

lemma cover_cost (F : V → ℝ) (pos : ∀ x, 0 ≤ F x)
    (ok : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → M.miss T x > F x → M.miss T y > F y → M.G.Adj x y) :
    M.W T / 2 ≤ M.ρ * ∑ x ∈ T, F x := by
  let d (x y : V) := if M.miss T x ≤ F x then 1-M.cl x y else 0
  have each (x) (hx : x ∈ T) (y) (hy : y ∈ T) :
      1 - M.cl x y ≤ d x y + d y x := by
    dsimp [d]
    rw [M.clsym y x]
    have nn : 0 ≤ 1-M.cl x y := by unfold cl;split <;> norm_num
    split
    · split <;> linarith
    · rename_i h
      split
      · linarith
      · rename_i t
        have adj : touch M.G x y := or_iff_not_imp_left.mpr
          (fun ne => ok x hx y hy ne (lt_of_not_ge h) (lt_of_not_ge t))
        simp [cl,adj]
  have all := sum_le_sum (s:=T) fun x hx => sum_le_sum (each x hx)
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_add_distrib,mul_one] at all
  rw [sum_comm (s:=T) (t:=T) (f:=fun x y => d y x)] at all
  have point (x) (_ : x ∈ T) : M.ρ*(∑ y ∈ T, d x y) ≤ F x := by
    by_cases h : M.miss T x ≤ F x
    · simp only [d,h,↓reduceIte,← miss_sum]
    · simpa [d,h] using pos x
  have b := sum_le_sum point
  rw [← mul_sum] at b
  unfold W mass rect
  linarith only [mul_le_mul_of_nonneg_left all (sq_nonneg M.ρ),
    mul_le_mul_of_nonneg_left b M.pos.le]

variable [Fintype V]
/-- Davis (12) and the opposite bound by charging every primary nonedge.
State.adjacent supplies the last hypothesis. -/
theorem finish {r : ℕ} (U : Finset ι) (rows arrivals : ι → Finset V)
    (price : ι → V → ℝ) (hn : Fintype.card V = r^2+1) (rate : M.ρ * r = 1)
    (card : U.card = r) (cover : U.biUnion rows = univ)
    (disj : (U:Set ι).PairwiseDisjoint rows)
    (dis : ∀ i ∈ U, Disjoint (rows i) (arrivals i))
    (floor : ∀ S, (1-M.ρ)*(M.mass S-1) ≤ M.W S/2)
    (non : ∀ i ∈ U, ∀ x ∈ arrivals i, 0 ≤ price i x)
    (allowed : ∀ i ∈ U, ∀ x ∈ arrivals i,
      price i x + M.miss (rows i) x + (M.mass (arrivals i)-M.ρ)/2 ≤ 1-M.ρ)
    (closed : let F (x) := ∑ i ∈ U, if x ∈ arrivals i then price i x else 0
              ∀ i ∈ U, ∀ x ∈ rows i, ∀ y ∈ rows i, x ≠ y →
                M.miss (rows i) x > F x → M.miss (rows i) y > F y → M.G.Adj x y) : False := by
  let F (x) := ∑ i ∈ U, if x ∈ arrivals i then price i x else 0
  have pos (x) : 0 ≤ F x := by
    apply sum_nonneg
    intro i hi
    split
    · exact non _ hi x ‹_›
    · exact le_rfl
  have up := sum_le_sum (s:=U) fun i hi => M.cover_cost (rows i) F pos (closed i hi)
  have down := sum_le_sum (s:=U) fun i hi =>
    M.arrival_floor _ _ (price i) (dis i hi) (floor _) (allowed i hi)
  have total : (∑ i ∈ U, M.mass (rows i)) = (r:ℝ)+M.ρ := by
    simp only [mass,← mul_sum,← Nat.cast_sum,← card_biUnion disj,cover,card_univ,hn]
    push_cast
    linarith only [congrArg (fun v => v*(r:ℝ)) rate]
  have eq : (∑ i ∈ U, ∑ x ∈ rows i, F x) = ∑ i ∈ U, ∑ x ∈ arrivals i, price i x := by
    rw [← sum_biUnion disj, cover]
    unfold F
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter]; simp
  rw [← mul_sum,eq] at up
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,total,
    sum_const,nsmul_eq_mul,card] at down
  linarith only [up,down,mul_pos (show 0 < 1-M.ρ by linarith [M.small]) M.pos]
#print axioms finish
end
end CaseB.Model
