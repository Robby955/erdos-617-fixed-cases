module
public import New617.Weighted
public import New617.DeficitLinear

@[expose] public section
noncomputable section
open Finset Davis617 Row617.Exchange
open scoped Classical
namespace CaseA.Model
variable {V : Type*} (M : Model V) {r : ℕ}

/-- The base tangent counts both orientations of every missing edge.
Undo the normalization by ρ² to recover the unweighted row inequality. -/
lemma row_floor (rate : M.ρ*r = 1) (floor : M.Floors r) : Floor M.G r := by
  intro S
  have complement (x y : V) : gap M.G x y = 1 - M.cl x y := by
    have iff : M.Gᶜ.Adj x y ↔ ¬touch M.G x y := by
      simp only [SimpleGraph.compl_adj, touch, not_or, ne_eq]
    by_cases adj : touch M.G x y <;> simp [gap, cl, iff, adj]
  have cost : M.W S = M.ρ^2 * rect (gap M.G) S S := by
    simp only [W, mass, rect, complement, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    ring
  have h := floor.base S
  rw [cost, mass, ← rate] at h
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos M.pos)).mp
  linarith only [h]

variable [Fintype V] {P : Finset V}

/-- At least one singleton row has normalized deficit greater than 1/9. -/
theorem deficit_one (hr : 2000 ≤ r) (hn : Fintype.card V = r^2+1)
    (rate : M.ρ*r = 1) (floor : M.Floors r) (p : Pivots M.G P r) :
    ∃ i ∈ P, (1:ℝ)/9 < 1-M.mass (singles M.G P i) := by
  obtain ⟨i,hi,large⟩ := linear (by omega) hn p (M.row_floor rate floor) (ninth hr)
  refine ⟨i,hi,?_⟩
  have le := p.cl _ (p.rowClique i hi)
  have big : (r:ℝ) < 9*((r:ℝ)-(singles M.G P i).card) := by
    exact_mod_cast (show r < 9*(r-(singles M.G P i).card) by omega)
  unfold mass
  linarith only [mul_lt_mul_of_pos_left big M.pos, rate]

/-- Two distinct singleton rows have combined normalized deficit greater than 2/15. -/
theorem deficit_two (hr : 3000 ≤ r) (hn : Fintype.card V = r^2+1)
    (rate : M.ρ*r = 1) (floor : M.Floors r) (p : Pivots M.G P r) :
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ (2:ℝ)/15 <
      (1-M.mass (singles M.G P i)) + (1-M.mass (singles M.G P j)) := by
  obtain ⟨i,hi,j,hj,ne,large⟩ :=
    linear_pair (by omega) hn p (M.row_floor rate floor) (two_scale hr)
  refine ⟨i,hi,j,hj,ne,?_⟩
  have il := p.cl _ (p.rowClique i hi)
  have jl := p.cl _ (p.rowClique j hj)
  have big : 2*(r:ℝ) < 15*((r:ℝ)-(singles M.G P i).card + ((r:ℝ)-(singles M.G P j).card)) := by
    exact_mod_cast (show 2*r < 15*(r-(singles M.G P i).card + (r-(singles M.G P j).card))
      by omega)
  unfold mass
  linarith only [mul_lt_mul_of_pos_left big M.pos, rate]

#print axioms deficit_one
#print axioms deficit_two
end CaseA.Model
end
