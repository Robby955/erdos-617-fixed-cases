module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace Residual617

/-- If a positive balance remains at any index, at least one full allowance
has been deducted. Otherwise the sum on the left vanishes. -/
theorem sum_after_blocking {ι : Type*} (L : Finset ι) (c : ι → ℝ) {b F : ℝ}
    (nn : ∀ i ∈ L, 0 ≤ c i) (hb : 0 ≤ b) (total : ∑ i ∈ L, c i ≤ F) :
    ∑ i ∈ L, max (c i - b) 0 ≤ max (F - b) 0 := by
  classical
  by_cases pos : ∃ i ∈ L, b < c i
  · obtain ⟨i, hi, lt⟩ := pos
    have rest : ∑ j ∈ L.erase i, max (c j - b) 0 ≤ ∑ j ∈ L.erase i, c j :=
      sum_le_sum fun j hj => max_le (sub_le_self _ hb) (nn j (mem_of_mem_erase hj))
    rw [← add_sum_erase L _ hi] at total ⊢
    rw [max_eq_left (sub_nonneg.mpr lt.le)]
    exact le_trans (by linarith only [total, rest] : _ ≤ F - b) (le_max_left ..)
  · push Not at pos
    rw [sum_eq_zero (fun i hi => max_eq_right (sub_nonpos.mpr (pos i hi)))]
    exact le_max_right ..

end Residual617
