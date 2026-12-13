module

public import Cutoff298.Supports

@[expose] public section

namespace Davis617
open Finset
open scoped Classical

/-- Count the part of the truncated sum used by a failed test. The second
inequality bounds the sum still available to the next set of light rows. -/
private theorem advance {V : Type*} (P : Finset V) (b : V → ℝ)
    (nn : ∀ i ∈ P, 0 ≤ b i) {t a f : ℝ} {n : ℕ}
    (cap : (∑ i ∈ P, min t (b i)) ≤ f) (ha : 0 ≤ a) (hat : a ≤ t)
    (fail : n < (P.filter fun i => t < b i).card) :
    (∑ i ∈ P, min a (b i)) ≤ f - (↑(n+1) : ℝ)*(t-a) ∧
    (∑ i ∈ P.filter (fun i => b i ≤ a), b i) ≤ f - (↑(n+1) : ℝ)*t := by
  have cnt : (↑(n+1) : ℝ) ≤ (P.filter fun i => t < b i).card := by
    exact_mod_cast (show n+1 ≤ _ from fail)
  have step (i) (_ : i ∈ P) :
      min a (b i) + (if t < b i then t-a else 0) ≤ min t (b i) := by
    split
    · rename_i h
      rw [min_eq_left (hat.trans h.le), min_eq_left h.le]
      linarith
    · rw [add_zero]
      exact min_le_min_right _ hat
  have rest (i) (hi : i ∈ P) :
      (if b i ≤ a then b i else 0) + (if t < b i then t else 0) ≤ min t (b i) := by
    have := nn i hi
    split_ifs <;> apply le_min <;> linarith
  have u := (sum_le_sum step).trans cap
  have v := (sum_le_sum rest).trans cap
  simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at u v
  exact ⟨le_sub_iff_add_le.mpr ((add_le_add_right (mul_le_mul_of_nonneg_right cnt
      (sub_nonneg.mpr hat)) _).trans u),
    le_sub_iff_add_le.mpr ((add_le_add_right (mul_le_mul_of_nonneg_right cnt
      (ha.trans hat)) _).trans v)⟩

/-- If all twelve tests failed, their disjoint contributions would total
at least 1.000285. The theorem also retains the residual deficit in each case. -/
theorem select_cut {V : Type*} (P : Finset V) (b : V → ℝ) (nn : ∀ i ∈ P, 0 ≤ b i)
    (total : ∑ i ∈ P, b i ≤ 1) :
      ((P.filter fun i => 0.003318 < b i).card ≤ 8 ∧
        (∑ i ∈ P.filter (fun i => b i ≤ 0.003318), b i) ≤ 1) ∨
      ((P.filter fun i => 0.00331 < b i).card ≤ 27 ∧
        (∑ i ∈ P.filter (fun i => b i ≤ 0.00331), b i) ≤ 0.970138) ∨
      ((P.filter fun i => 0.003298 < b i).card ≤ 61 ∧
        (∑ i ∈ P.filter (fun i => b i ≤ 0.003298), b i) ≤ 0.907248) ∨
      ((P.filter fun i => 0.003298 < b i).card ≤ 107 ∧
        (∑ i ∈ P.filter (fun i => b i ≤ 0.003298), b i) ≤ 0.795116) ∨
      ((P.filter fun i => 0.003298 < b i).card ≤ 156 ∧
        (∑ i ∈ P.filter (fun i => b i ≤ 0.003298), b i) ≤ 0.643408) ∨
      ((P.filter fun i => 0.003298 < b i).card ≤ 198 ∧
        (∑ i ∈ P.filter (fun i => b i ≤ 0.003298), b i) ≤ 0.481806) ∨
      ((P.filter fun i => 0.00327 < b i).card ≤ 230 ∧
        (∑ i ∈ P.filter (fun i => b i ≤ 0.00327), b i) ≤ 0.34329) ∨
      ((P.filter fun i => 0.003105 < b i).card ≤ 256 ∧
        (∑ i ∈ P.filter (fun i => b i ≤ 0.003105), b i) ≤ 0.23865) ∨
      ((P.filter fun i => 0.002865 < b i).card ≤ 277 ∧
        (∑ i ∈ P.filter (fun i => b i ≤ 0.002865), b i) ≤ 0.15792) ∨
      ((P.filter fun i => 0.00256 < b i).card ≤ 296 ∧
        (∑ i ∈ P.filter (fun i => b i ≤ 0.00256), b i) ≤ 0.097755) ∨
      ((P.filter fun i => 0.00208 < b i).card ≤ 312 ∧
        (∑ i ∈ P.filter (fun i => b i ≤ 0.00208), b i) ≤ 0.049115) ∨
      ((P.filter fun i => 0.00124 < b i).card ≤ 325 ∧
        (∑ i ∈ P.filter (fun i => b i ≤ 0.00124), b i) ≤ 0.015835) := by
  have f0 : (∑ i ∈ P, min 0.003318 (b i)) ≤ 1 :=
    (sum_le_sum fun i _ => min_le_right _ (b i)).trans total
  have l0 : (∑ i ∈ P.filter (fun i => b i ≤ 0.003318), b i) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => nn i hi).trans total
  by_cases h0 : (P.filter fun i => 0.003318 < b i).card ≤ 8
  · exact Or.inl ⟨h0,l0⟩
  right
  obtain ⟨u1,v1⟩ := advance P b nn f0 (show (0:ℝ) ≤ 0.00331 by norm_num)
    (by norm_num) (Nat.lt_of_not_ge h0)
  have f1 : (∑ i ∈ P, min 0.00331 (b i)) ≤ 0.999928 := by linarith only [u1]
  have l1 : (∑ i ∈ P.filter (fun i => b i ≤ 0.00331), b i) ≤ 0.970138 := by linarith only [v1]
  by_cases h1 : (P.filter fun i => 0.00331 < b i).card ≤ 27
  · exact Or.inl ⟨h1,l1⟩
  right
  obtain ⟨u2,v2⟩ := advance P b nn f1 (show (0:ℝ) ≤ 0.003298 by norm_num)
    (by norm_num) (Nat.lt_of_not_ge h1)
  have f2 : (∑ i ∈ P, min 0.003298 (b i)) ≤ 0.999592 := by linarith only [u2]
  have l2 : (∑ i ∈ P.filter (fun i => b i ≤ 0.003298), b i) ≤ 0.907248 := by linarith only [v2]
  by_cases h2 : (P.filter fun i => 0.003298 < b i).card ≤ 61
  · exact Or.inl ⟨h2,l2⟩
  right
  obtain ⟨u3,v3⟩ := advance P b nn f2 (show (0:ℝ) ≤ 0.003298 by norm_num)
    (by norm_num) (Nat.lt_of_not_ge h2)
  have f3 : (∑ i ∈ P, min 0.003298 (b i)) ≤ 0.999592 := by linarith only [u3]
  have l3 : (∑ i ∈ P.filter (fun i => b i ≤ 0.003298), b i) ≤ 0.795116 := by linarith only [v3]
  by_cases h3 : (P.filter fun i => 0.003298 < b i).card ≤ 107
  · exact Or.inl ⟨h3,l3⟩
  right
  obtain ⟨u4,v4⟩ := advance P b nn f3 (show (0:ℝ) ≤ 0.003298 by norm_num)
    (by norm_num) (Nat.lt_of_not_ge h3)
  have f4 : (∑ i ∈ P, min 0.003298 (b i)) ≤ 0.999592 := by linarith only [u4]
  have l4 : (∑ i ∈ P.filter (fun i => b i ≤ 0.003298), b i) ≤ 0.643408 := by linarith only [v4]
  by_cases h4 : (P.filter fun i => 0.003298 < b i).card ≤ 156
  · exact Or.inl ⟨h4,l4⟩
  right
  obtain ⟨u5,v5⟩ := advance P b nn f4 (show (0:ℝ) ≤ 0.003298 by norm_num)
    (by norm_num) (Nat.lt_of_not_ge h4)
  have f5 : (∑ i ∈ P, min 0.003298 (b i)) ≤ 0.999592 := by linarith only [u5]
  have l5 : (∑ i ∈ P.filter (fun i => b i ≤ 0.003298), b i) ≤ 0.481806 := by linarith only [v5]
  by_cases h5 : (P.filter fun i => 0.003298 < b i).card ≤ 198
  · exact Or.inl ⟨h5,l5⟩
  right
  obtain ⟨u6,v6⟩ := advance P b nn f5 (show (0:ℝ) ≤ 0.00327 by norm_num)
    (by norm_num) (Nat.lt_of_not_ge h5)
  have f6 : (∑ i ∈ P, min 0.00327 (b i)) ≤ 0.99402 := by linarith only [u6]
  have l6 : (∑ i ∈ P.filter (fun i => b i ≤ 0.00327), b i) ≤ 0.34329 := by linarith only [v6]
  by_cases h6 : (P.filter fun i => 0.00327 < b i).card ≤ 230
  · exact Or.inl ⟨h6,l6⟩
  right
  obtain ⟨u7,v7⟩ := advance P b nn f6 (show (0:ℝ) ≤ 0.003105 by norm_num)
    (by norm_num) (Nat.lt_of_not_ge h6)
  have f7 : (∑ i ∈ P, min 0.003105 (b i)) ≤ 0.955905 := by linarith only [u7]
  have l7 : (∑ i ∈ P.filter (fun i => b i ≤ 0.003105), b i) ≤ 0.23865 := by linarith only [v7]
  by_cases h7 : (P.filter fun i => 0.003105 < b i).card ≤ 256
  · exact Or.inl ⟨h7,l7⟩
  right
  obtain ⟨u8,v8⟩ := advance P b nn f7 (show (0:ℝ) ≤ 0.002865 by norm_num)
    (by norm_num) (Nat.lt_of_not_ge h7)
  have f8 : (∑ i ∈ P, min 0.002865 (b i)) ≤ 0.894225 := by linarith only [u8]
  have l8 : (∑ i ∈ P.filter (fun i => b i ≤ 0.002865), b i) ≤ 0.15792 := by linarith only [v8]
  by_cases h8 : (P.filter fun i => 0.002865 < b i).card ≤ 277
  · exact Or.inl ⟨h8,l8⟩
  right
  obtain ⟨u9,v9⟩ := advance P b nn f8 (show (0:ℝ) ≤ 0.00256 by norm_num)
    (by norm_num) (Nat.lt_of_not_ge h8)
  have f9 : (∑ i ∈ P, min 0.00256 (b i)) ≤ 0.809435 := by linarith only [u9]
  have l9 : (∑ i ∈ P.filter (fun i => b i ≤ 0.00256), b i) ≤ 0.097755 := by linarith only [v9]
  by_cases h9 : (P.filter fun i => 0.00256 < b i).card ≤ 296
  · exact Or.inl ⟨h9,l9⟩
  right
  obtain ⟨u10,v10⟩ := advance P b nn f9 (show (0:ℝ) ≤ 0.00208 by norm_num)
    (by norm_num) (Nat.lt_of_not_ge h9)
  have f10 : (∑ i ∈ P, min 0.00208 (b i)) ≤ 0.666875 := by linarith only [u10]
  have l10 : (∑ i ∈ P.filter (fun i => b i ≤ 0.00208), b i) ≤ 0.049115 := by linarith only [v10]
  by_cases h10 : (P.filter fun i => 0.00208 < b i).card ≤ 312
  · exact Or.inl ⟨h10,l10⟩
  right
  obtain ⟨u11,v11⟩ := advance P b nn f10 (show (0:ℝ) ≤ 0.00124 by norm_num)
    (by norm_num) (Nat.lt_of_not_ge h10)
  have f11 : (∑ i ∈ P, min 0.00124 (b i)) ≤ 0.403955 := by linarith only [u11]
  have l11 : (∑ i ∈ P.filter (fun i => b i ≤ 0.00124), b i) ≤ 0.015835 := by linarith only [v11]
  by_cases h11 : (P.filter fun i => 0.00124 < b i).card ≤ 325
  · exact ⟨h11,l11⟩
  obtain ⟨u12,v12⟩ := advance P b nn f11 (show (0:ℝ) ≤ 0 by norm_num)
    (by norm_num) (Nat.lt_of_not_ge h11)
  have f12 : (∑ i ∈ P, min 0 (b i)) ≤ -0.000285 := by linarith only [u12]
  have nonneg : 0 ≤ ∑ i ∈ P, min 0 (b i) :=
    sum_nonneg fun i h => le_min le_rfl (nn i h)
  linarith only [nonneg,f12]
#print axioms select_cut
end Davis617
