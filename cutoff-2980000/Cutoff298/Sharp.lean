module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Sharp617

def odds (v p x : ℝ) := (x-v)/(1-x-p)

lemma odds_pos {v p x : ℝ} (lo : v < x) (hi : 0 < 1-x-p) :
    0 < odds v p x := div_pos (sub_pos.mpr lo) hi

/-- Keep the varying denominator in the cumulative mass bound.
The logarithm is applied to the ratio of the two transformed endpoints. -/
lemma recip_step {v l u p A : ℝ} (pos : 0 ≤ A) (lo : v < l)
    (hi : l ≤ u) (roof : 0 < 1-u-p) :
    A/(1-l-p)*(l+p)*(1/(l-v)-1/(u-v)) ≤
      A/(1-v-p)*(Real.log (odds v p u/odds v p l)/(1-v-p) +
        (v+p)*(1/(l-v)-1/(u-v))) := by
  have a : 0 < l-v := by linarith
  have b : 0 < u-v := by linarith
  have c : 0 < 1-v-p := by linarith
  have d : 0 < 1-l-p := by linarith
  have hl := odds_pos lo d
  have hu := odds_pos (lo.trans_le hi) roof
  have h := Real.log_le_sub_one_of_pos (div_pos hl hu)
  rw [Real.log_div hl.ne' hu.ne'] at h
  have hlog : 1-odds v p l/odds v p u ≤ Real.log (odds v p u/odds v p l) := by
    rw [Real.log_div hu.ne' hl.ne']
    linarith only [h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add_left (div_le_div_of_nonneg_right hlog c.le) _) (div_nonneg pos c.le))
  apply le_of_eq
  unfold odds
  field_simp
  ring

/-- A finite sum version of the integral estimate. Split at each successive
value of b. Each discrete step is bounded by a log difference. -/
theorem tail {V : Type*} (S : Finset V) (b : V → ℝ) {v u p A ρ : ℝ}
    (pos : 0 ≤ A) (roof : 0 < 1-u-p) (T : ℝ) (lo : v < T) (hi : T ≤ u)
    (cdf : ∀ z ∈ Set.Icc T u, ρ*(S.filter fun y => b y ≤ z).card ≤ A/(1-z-p)*(z+p)) :
    (∑ y ∈ S, ρ/(max (b y) T-v)) ≤ (∑ y ∈ S, ρ/(max (b y) u-v)) +
        A/(1-v-p)*(Real.log (odds v p u/odds v p T)/(1-v-p) + (v+p)*(1/(T-v)-1/(u-v))) := by
  let inside (t : ℝ) := S.filter fun y => t < b y ∧ b y < u
  suffices ∀ n : ℕ, ∀ l : ℝ, T ≤ l → l ≤ u → (inside l).card ≤ n →
      (∑ y ∈ S, ρ/(max (b y) l-v)) ≤ (∑ y ∈ S, ρ/(max (b y) u-v)) +
        A/(1-v-p)*(Real.log (odds v p u/odds v p l)/(1-v-p) + (v+p)*(1/(l-v)-1/(u-v))) from
    this _ T le_rfl hi le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hl hu hn
    have vl := lo.trans_le hl
    have splitStep (t : ℝ) (lt : l ≤ t) (tu : t ≤ u) (gap : ∀ y ∈ S, l < b y → t ≤ b y) :
        (∑ y ∈ S, ρ/(max (b y) l-v)) - (∑ y ∈ S, ρ/(max (b y) t-v)) ≤
        A/(1-v-p)*(Real.log (odds v p t/odds v p l)/(1-v-p) + (v+p)*(1/(l-v)-1/(t-v))) := by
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
      exact recip_step pos vl lt (by linarith only [roof,tu])
    rcases (inside l).eq_empty_or_nonempty with zero|non
    · have bot := splitStep u hu le_rfl fun y hy hy' =>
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
    have bot := splitStep (b x) e.1.le e.2.le (by
      intro y hy h
      rcases le_or_gt u (b y) with t|t
      · exact e.2.le.trans t
      exact low y (mem_filter.mpr ⟨hy,h,t⟩))
    have top := ih _ (lt.trans_le hn) (b x) (hl.trans e.1.le) e.2.le le_rfl
    have vl' := (odds_pos (p:=p) vl (by linarith only [roof,hu])).ne'
    have vx := (odds_pos (p:=p) (vl.trans e.1) (by linarith only [roof,e.2])).ne'
    have vu := (odds_pos (vl.trans_le hu) roof).ne'
    rw [Real.log_div vx vl'] at bot
    rw [Real.log_div vu vx] at top
    rw [Real.log_div vu vl']
    rw [← sub_nonpos] at bot top ⊢
    convert add_nonpos bot top using 1
    ring

theorem reciprocal {V : Type*} (S : Finset V) (b : V → ℝ) {v p A ρ T u : ℝ}
    (pos : 0 ≤ A) (rp : 0 ≤ ρ) (roof : 0 < 1-u-p) (lo : v < T) (hi : T ≤ u)
    (keep : ∀ y ∈ S, T ≤ b y)
    (cdf : ∀ z ∈ Set.Icc T u, ρ*(S.filter fun y => b y ≤ z).card ≤ A/(1-z-p)*(z+p)) :
    ρ*(∑ y ∈ S, 1/(b y-v)) ≤ ρ*S.card/(u-v) +
        A/(1-v-p)*(Real.log (odds v p u/odds v p T)/(1-v-p) + (v+p)*(1/(T-v)-1/(u-v))) := by
  have orig : ρ*(∑ y ∈ S, 1/(b y-v)) = ∑ y ∈ S, ρ/(max (b y) T-v) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i h
    rw [max_eq_left (keep i h),mul_one_div]
  rw [orig]
  refine (tail S b pos roof T lo hi cdf).trans (add_le_add_left ?_ _)
  have z := sum_le_sum (s:=S) fun i _ =>
    div_le_div_of_nonneg_left rp (show 0 < u-v by linarith)
      (show u-v ≤ max (b i) u-v by linarith [le_max_right (b i) u])
  rw [sum_const,nsmul_eq_mul] at z
  exact z.trans_eq (by ring)

#print axioms reciprocal
end Sharp617
end
