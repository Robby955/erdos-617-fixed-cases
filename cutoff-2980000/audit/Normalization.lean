module
public import Cutoff298.CaseAReinsert
public import Cutoff298.CaseATuran

/- Check the factors of two in the partition lemma without using the ordered
pair notation in the statement. Any fixed order can be used to count pairs. -/
@[expose] public section
namespace Normalization
open CaseA Finset
open scoped Classical
noncomputable section
variable {V : Type*} (M : Model V)

def missing (U : Finset V) : ℝ :=
  M.ρ^2 * ((M.Gᶜ.induce (U : Set V)).edgeFinset.card : ℝ)

def potential (U : Finset V) : ℝ :=
  2*M.mass U - (M.mass U)^2 + 2*missing M U

lemma ordered_missing (U : Finset V) : M.W U = 2 * missing M U := by
  rw [M.missing]
  unfold missing
  ring

lemma potential_eq (U : Finset V) : potential M U = M.phi U := by
  rw [potential,← ordered_missing]
  unfold Model.W Model.phi
  ring

lemma covers {U : Finset V} {k : ℕ} {P : Finset (Finset V)}
    (pack : Model.Packing U k P ∅) (x : V) : x ∈ U ↔ ∃ S ∈ P, x ∈ S := by
  have eq := pack.cover
  rw [union_empty] at eq
  rw [← eq,mem_biUnion]
  rfl

variable [LinearOrder V]

def pairs (U : Finset V) : ℝ :=
  ∑ x ∈ U, ∑ y ∈ U, if x < y then M.cost x y else 0

lemma ordered (U : Finset V) : rect M.cost U U = 2 * pairs M U := by
  let f (x y : V) : ℝ := if x < y then M.cost x y else 0
  have split (x y : V) : M.cost x y = f x y + f y x := by
    rcases lt_trichotomy x y with h|h|h
    · simp [f,h,not_lt.mpr h.le]
    · subst y
      simp [f,M.diag]
    · simp [f,h,not_lt.mpr h.le,M.sym y x]
  unfold rect
  calc
    _ = ∑ x ∈ U, ∑ y ∈ U, (f x y + f y x) :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => split x y
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (s:=U) (t:=U) (f:=fun x y => f y x),two_mul]
      rfl

variable (U : Finset V)

theorem upper {k : ℝ}
    (cap : ∀ I ⊆ U, M.G.IsIndepSet (I : Set V) → (I.card : ℝ) - pairs M I ≤ k) : potential M U - 4 * (M.ρ^2 * pairs M U) ≤ k := by
  have bound : M.Cap U (fun _ => 0) k := by
    intro I sub indep
    simpa [ordered] using (show (I.card : ℝ) - rect M.cost I I / 2 ≤ k by
      rw [ordered]
      linarith only [cap I sub indep])
  have est := bound.potential (fun _ => le_rfl)
  simp only [Model.pot,ordered,sum_const_zero,mul_zero,sub_zero] at est
  rw [potential_eq]
  linarith only [est]

theorem partition {k : ℕ}
    (cap : ∀ I ⊆ U, M.G.IsIndepSet (I : Set V) → (I.card : ℝ) - pairs M I ≤ k)
    (hk : 1 ≤ k) (sz : M.mass U ≤ k+0.04)
    {δ : ℝ} (hd : δ ≤ 0.04)
    (near : k-δ ≤ potential M U - 11 * (M.ρ^2 * pairs M U)) :
    ∃ P : Finset (Finset V), P.card = k ∧ (∀ S ∈ P, S.Nonempty) ∧
      (P : Set (Finset V)).PairwiseDisjoint id ∧ (∀ x, x ∈ U ↔ ∃ S ∈ P, x ∈ S) ∧
      (∑ S ∈ P, ((1-M.mass S)^2 + 2*missing M S)) ≤ δ := by
  have bound (I) (sub : I ⊆ U) (indep : M.G.IsIndepSet (I : Set V)) :
      (I.card : ℝ) - rect M.cost I I / 2 ≤ k := by
    rw [ordered]
    linarith only [cap I sub indep]
  rw [potential_eq] at near
  obtain ⟨P,hP,fee⟩ := M.penalized U hk bound sz hd (by rw [ordered]; linarith only [near])
  refine ⟨P,hP.count,hP.non,hP.sep,covers hP,?_⟩
  simpa only [ordered_missing] using fee

#print axioms upper
#print axioms partition
end
end Normalization
