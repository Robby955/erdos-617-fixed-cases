import Numeric
open Finset
open scoped Classical
noncomputable section
namespace Davis617

lemma recip_step {v l u p : ℝ} (lo : v < l) (hi : l ≤ u) :
    (l+p)*(1/(l-v)-1/(u-v)) ≤ Real.log ((u-v)/(l-v)) +
       (v+p)*(1/(l-v)-1/(u-v)) := by
  have a : 0 < l-v := sub_pos.mpr lo
  have b : 0 < u-v := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos a b)
  rw [Real.log_div a.ne' b.ne'] at h
  rw [Real.log_div b.ne' a.ne']
  have e : (l-v)*(1/(l-v)-1/(u-v)) = 1-(l-v)/(u-v) := by
    field_simp
  linarith only [h,e]

/-- A finite sum version of the integral estimate. Split at each successive
value of b. Each discrete step is bounded by a log difference. -/
theorem tail {V : Type*} (S : Finset V) (b : V → ℝ) {v u p A ρ : ℝ}
    (pos : 0 ≤ A) (T : ℝ) (lo : v < T) (hi : T ≤ u)
    (cdf : ∀ z ∈ Set.Icc T u, ρ*(S.filter fun y => b y ≤ z).card ≤ A*(z+p)) :
    (∑ y ∈ S, ρ/(max (b y) T-v)) ≤ (∑ y ∈ S, ρ/(max (b y) u-v)) +
        A*(Real.log ((u-v)/(T-v)) + (v+p)*(1/(T-v)-1/(u-v))) := by
  let inside (t : ℝ) := S.filter fun y => t < b y ∧ b y < u
  suffices ∀ n : ℕ, ∀ l : ℝ, T ≤ l → l ≤ u → (inside l).card ≤ n →
      (∑ y ∈ S, ρ/(max (b y) l-v)) ≤ (∑ y ∈ S, ρ/(max (b y) u-v)) +
        A*(Real.log ((u-v)/(l-v)) + (v+p)*(1/(l-v)-1/(u-v))) from
    this _ T le_rfl hi le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hl hu hn
    have vl := lo.trans_le hl
    have splitStep (t : ℝ) (lt : l ≤ t) (gap : ∀ y ∈ S, l < b y → t ≤ b y) :
        (∑ y ∈ S, ρ/(max (b y) l-v)) - (∑ y ∈ S, ρ/(max (b y) t-v)) ≤
        A*(Real.log ((t-v)/(l-v)) + (v+p)*(1/(l-v)-1/(t-v))) := by
      have eq : (∑ y ∈ S, ρ/(max (b y) l-v)) - (∑ y ∈ S, ρ/(max (b y) t-v)) =
          ρ*(S.filter fun y => b y ≤ l).card*(1/(l-v)-1/(t-v)) := by
        rw [← sum_sub_distrib]
        calc
          _ = ∑ y ∈ S, if b y ≤ l then ρ*(1/(l-v)-1/(t-v)) else 0 := by
            apply sum_congr rfl
            intro y hy
            split
            · rename_i h
              rw [max_eq_right h,max_eq_right (h.trans lt)]
              ring
            · rename_i h
              rw [max_eq_left (le_of_not_ge h),max_eq_left (gap y hy (lt_of_not_ge h)),sub_self]
          _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul];ring
      rw [eq]
      have d : 0 ≤ 1/(l-v)-1/(t-v) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
      refine (mul_le_mul_of_nonneg_right (cdf l ⟨hl,hu⟩) d).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (recip_step vl lt) pos
    rcases (inside l).eq_empty_or_nonempty with zero|non
    · have bot := splitStep u hu fun y hy hy' =>
        le_of_not_gt fun no => (notMem_empty y) (zero ▸ (show y ∈ inside l from
          mem_filter.mpr ⟨hy,hy',no⟩))
      linarith only [bot]
    obtain ⟨x,hx,low⟩ := (inside l).exists_min_image b non
    have e := (mem_filter.mp hx).2
    have lt : (inside (b x)).card < (inside l).card := by
      apply card_lt_card
      constructor
      · intro y hy
        obtain ⟨h1,h2,h3⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨h1,e.1.trans h2,h3⟩
      · intro q
        exact (lt_irrefl (b x)) (mem_filter.mp (q hx)).2.1
    have bot := splitStep (b x) e.1.le (by
      intro y hy h
      rcases le_or_gt u (b y) with t|t
      · exact e.2.le.trans t
      exact low y (mem_filter.mpr ⟨hy,h,t⟩))
    have top := ih _ (lt.trans_le hn) (b x) (hl.trans e.1.le) e.2.le le_rfl
    have vl' := (sub_pos.mpr vl).ne'
    have vx := (sub_pos.mpr (vl.trans e.1)).ne'
    have vu := (sub_pos.mpr (vl.trans_le hu)).ne'
    rw [Real.log_div vx vl'] at bot
    rw [Real.log_div vu vx] at top
    rw [Real.log_div vu vl']
    linarith only [bot,top]

theorem reciprocal {V : Type*} (S : Finset V) (b : V → ℝ) {v p A ρ T u : ℝ}
    (pos : 0 ≤ A) (rp : 0 ≤ ρ) (lo : v < T) (hi : T ≤ u)
    (keep : ∀ y ∈ S, T ≤ b y)
    (cdf : ∀ z ∈ Set.Icc T u, ρ*(S.filter fun y => b y ≤ z).card ≤ A*(z+p)) :
    ρ*(∑ y ∈ S, 1/(b y-v)) ≤ ρ*S.card/(u-v) +
        A*(Real.log ((u-v)/(T-v)) + (v+p)*(1/(T-v)-1/(u-v))) := by
  have orig : ρ*(∑ y ∈ S, 1/(b y-v)) = ∑ y ∈ S, ρ/(max (b y) T-v) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i h
    rw [max_eq_left (keep i h),mul_one_div]
  rw [orig]
  refine (tail S b pos T lo hi cdf).trans (add_le_add_left ?_ _)
  have z := sum_le_sum (s:=S) fun i _ =>
    div_le_div_of_nonneg_left rp (show 0 < u-v by linarith)
      (show u-v ≤ max (b i) u-v by linarith [le_max_right (b i) u])
  rw [sum_const,nsmul_eq_mul] at z
  exact z.trans_eq (by ring)

#print axioms reciprocal
end Davis617
end
