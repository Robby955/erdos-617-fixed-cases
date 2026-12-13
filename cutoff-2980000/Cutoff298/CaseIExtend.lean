module

public import Cutoff298.Supports
public import Cutoff298.CaseIConflict
public import Cutoff298.CaseINumeric

@[expose] public section

open Davis617
open Finset
open scoped Classical
noncomputable section
namespace CaseI.Model

variable {V ι : Type*} (M : Model V)
def between (A : ι → Finset V) (i j : ι) :=
  if i = j then 0 else M.ρ^2*rect M.cost (A i) (A j)

lemma joint_cross {A : ι → Finset V} {i j : ι} (ne : i ≠ j) :
    M.joint A i j = M.between A i j / (M.mass (A i) * M.mass (A j)) := by
  simp only [joint,between,ne,↓reduceIte,ave,← sum_div,mass]
  rw [show M.ρ * (A i).card * (M.ρ * (A j).card) =
      M.ρ^2*((A j).card*(A i).card:ℝ) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 M.pos.ne'),div_div]
  rfl

/-- Deterministic heavy-list choice using a lower bound on each mass and on each pair sum.
B contains the single-vertex charges, X the pair charges between lists. -/
theorem heavy_choice (J : Finset ι) (A : ι → Finset V) (f : V → ℝ)
    (pos : ∀ x, 0 ≤ f x) (sep : (J:Set ι).PairwiseDisjoint A)
    {D E B X : ℝ} (lo : 0 < D) (hi : D ≤ E)
    (each : ∀ i ∈ J, D ≤ M.mass (A i))
    (other : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → D + E ≤ M.mass (A i) + M.mass (A j))
    (ones : M.ρ*(∑ x ∈ J.biUnion A, f x) ≤ B)
    (pairs : rect (M.between A) J J / 2 ≤ X) :
    ∃ Z ⊆ J.biUnion A, Z.card = J.card ∧ (∀ i ∈ J, ∃ x ∈ Z, x ∈ A i) ∧
      M.bill f Z ≤ X/(D*E)+B/D := by
  have non (i) (hi : i ∈ J) : (A i).Nonempty := by
    by_contra! n
    have u := each i hi
    rw [n,mass,card_empty,Nat.cast_zero,mul_zero] at u
    exact (not_le.mpr lo) u
  obtain ⟨Z,sub,card,met,c⟩ := M.choose A J f non sep
  refine ⟨Z,sub,card,met,c.trans ?_⟩
  have s : (∑ i ∈ J, ave (A i) f) ≤ B/D := by
    apply (le_div_iff₀' lo).mpr
    rw [sum_biUnion sep,mul_sum] at ones
    rw [mul_sum]
    refine le_trans (sum_le_sum fun i hi => ?_) ones
    have n : (0:ℝ) < (A i).card := by exact_mod_cast card_pos.mpr (non i hi)
    refine (mul_le_mul_of_nonneg_right (each i hi)
      (div_nonneg (sum_nonneg (fun x _ => pos x)) n.le)).trans ?_
    unfold mass
    rw [mul_assoc,mul_div_cancel₀ _ n.ne']
  have p := lo.trans_le hi
  have b (i) (a : i ∈ J) (j) (d : j ∈ J) :
      D*E*M.joint A i j ≤ M.between A i j := by
    by_cases h : i = j
    · simp [h,joint,between]
    have bound : D*E ≤ M.mass (A i)*M.mass (A j) := by
      have slack := mul_nonneg (sub_nonneg.mpr (each i a)) (sub_nonneg.mpr (each j d))
      linarith only [slack, mul_le_mul_of_nonneg_left (other i a j d h) lo.le]
    have nn : 0 ≤ M.between A i j := by
      simp only [between,h,↓reduceIte]
      exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => M.nn _ _)
    rw [M.joint_cross h]
    exact (le_div_iff₀' (mul_pos lo p)).mp (div_le_div_of_nonneg_left nn (mul_pos lo p) bound)
  have sum := sum_le_sum (s:=J) fun i hi => sum_le_sum (b i hi)
  simp only [← mul_sum] at sum
  have cp : rect (M.joint A) J J/2 ≤ X/(D*E) := by
    apply (le_div_iff₀' (mul_pos lo p)).mpr
    unfold rect at *
    linarith only [sum,pairs]
  linarith only [cp,s]

/-- Two successive choices. For each possible heavy transversal the light
lists and their conditional edge estimate may depend on that transversal. -/
theorem extend {r : ℕ} (J : Finset ι) (A : ι → Finset V) (f : V → ℝ)
    (cap : ∀ I : Finset V, M.G.IsIndepSet (I:Set V) → I.card ≤ r)
    (pos : ∀ x, 0 ≤ f x) (sep : (J:Set ι).PairwiseDisjoint A)
    {D E B X C : ℝ} (lo : 0 < D) (hi : D ≤ E)
    (each : ∀ i ∈ J, D ≤ M.mass (A i))
    (other : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → D + E ≤ M.mass (A i) + M.mass (A j))
    (ones : M.ρ*(∑ x ∈ J.biUnion A, f x) ≤ B)
    (pairs : rect (M.between A) J J / 2 ≤ X)
    (budget : X/(D*E)+B/D+C < 1)
    (light : ∀ Z ⊆ J.biUnion A, Z.card = J.card → (∀ i ∈ J, ∃ x ∈ Z, x ∈ A i) →
      ∃ (T L : Finset V) (S : V → Finset V),
        T.card + L.card = r+1 ∧ (L:Set V).PairwiseDisjoint S ∧
        (∀ i ∈ L, Disjoint (S i) T) ∧ (∀ i ∈ L, (S i).Nonempty) ∧
        rect M.edges.cost T T/2 +
          (∑ i ∈ L, ave (S i) (fun x => ∑ y ∈ T, M.edges.cost x y)) +
          rect (M.edges.joint S) L L/2 ≤ M.bill f Z + C) : False := by
  obtain ⟨Z,s,c,m,h⟩ := M.heavy_choice J A f pos sep lo hi each other ones pairs
  obtain ⟨T,L,S,n,d,o,u,cost⟩ := light Z s c m
  have low := M.list_conflicts cap T L S d o u
  have nn : (T.card:ℝ)+L.card = r+1 := by exact_mod_cast n
  linarith only [low,nn,h,cost,budget]

#print axioms heavy_choice
#print axioms extend
end CaseI.Model
end
