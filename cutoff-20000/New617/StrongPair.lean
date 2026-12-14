module
public import New617.Deficit

@[expose] public section
noncomputable section
open scoped Classical
open Finset Davis617
namespace Row617.Exchange

variable {r : ℕ}

/-- Common rounding estimate for either payment inequality. The three
coefficients bound the fee, size and excess above d in ten-thousandths. -/
private lemma payment (hr : 19000 ≤ r) {d p A f s t : ℕ}
    (fee : 10000*(2*p+A) ≤ f*r)
    (size : 10000*(A+1) ≤ s*r)
    (paid : 10000*d+t*r ≤ 10000*(A+1))
    (test : f*s < 2*9999*t) :
    2*(r-1)*(A+1) > 2*(r-1)*d + 2*p*(A+1)+(A+1)*A := by
  have lower : 9999*r ≤ 10000*(r-1) := by omega
  have pos : 0 < r*r := Nat.mul_pos (by omega) (by omega)
  linarith only [Nat.mul_le_mul fee size, Nat.mul_le_mul_left (r-1) paid,
    Nat.mul_le_mul_left (t*r) lower, Nat.mul_lt_mul_of_pos_right test pos]

private def Tests (l u w a k : ℕ) : Prop :=
  l ≤ 1600 ∧ u ≤ a ∧ u+w+2 ≤ 10000 ∧
  u*(1600-l)+5264 ≤ w*w ∧
  (2*(w+1)+a)*(a+1) < 2*9999*(a-u) ∧
  (10000+w+k)*(u+k+1) < 2*9999*k ∧
  3*w+3*a+k+4 ≤ 10000

/-- On a band l ≤ m/r ≤ u for the largest deficit m, the second
deficit n has mass at most 0.16−l. Round p up and both caps down. -/
private lemma band {m n l u w a k : ℕ} (hr : 19000 ≤ r)
    (lo : l*r ≤ 10000*m) (hi : 10000*m ≤ u*r)
    (pair : 10000*(m+n) ≤ 1600*r) (bounds : Tests l u w a k) :
    ∃ p A, r+m*n < p*p ∧ Payments r m p A := by
  obtain ⟨ll,ua,space,sq,first,second,total⟩ := bounds
  let p := (w*r+9999)/10000
  let A := a*r/10000
  let C := k*r/10000
  have room := Nat.mul_le_mul_right r space
  have cost := Nat.mul_le_mul_right r total
  simp only [Nat.add_mul,Nat.mul_assoc] at room cost
  have pp : w*r ≤ 10000*p := by omega
  refine ⟨p,A,?_,?_⟩
  · have short : 10000*n ≤ (1600-l)*r := by
      rw [Nat.sub_mul]
      omega
    have slack : 10000*10000 < 5264*r := by omega
    linarith only [Nat.mul_lt_mul_of_pos_right slack (show 0 < r by omega),
      Nat.mul_le_mul hi short, Nat.mul_le_mul_right (r*r) sq, Nat.mul_le_mul pp pp]
  intro d le
  let H := (r-d+p-1)/2
  refine ⟨H,d+C,by omega,by omega,?_,?_,by omega⟩
  · refine payment hr ?_ ?_ ?_ first
    · simp only [Nat.add_mul,Nat.mul_assoc]; omega
    · rw [Nat.add_mul]; omega
    · rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right r ua
      omega
  · refine payment hr ?_ ?_ ?_ second
    · simp only [Nat.add_mul]; omega
    · simp only [Nat.add_mul]; omega
    · omega

private lemma parameters {m n : ℕ} (hr : 19000 ≤ r)
    (lo : r/9 < m) (pair : 10000*(m+n) ≤ 1600*r) :
    ∃ p A, r+m*n < p*p ∧ Payments r m p A := by
  by_cases h : 10000*m ≤ 1321*r
  · exact band (l := 1111) (w := 807) (a := 1572) (k := 2843)
      hr (by omega) h pair (by unfold Tests; decide)
  by_cases h : 10000*m ≤ 1415*r
  · exact band (l := 1321) (w := 633) (a := 1658) (k := 3115)
      hr (by omega) h pair (by unfold Tests; decide)
  by_cases h : 10000*m ≤ 1471*r
  · exact band (l := 1415) (w := 527) (a := 1707) (k := 3293)
      hr (by omega) h pair (by unfold Tests; decide)
  by_cases h : 10000*m ≤ 1511*r
  · exact band (l := 1471) (w := 448) (a := 1741) (k := 3424)
      hr (by omega) h pair (by unfold Tests; decide)
  by_cases h : 10000*m ≤ 1546*r
  · exact band (l := 1511) (w := 378) (a := 1770) (k := 3549)
      hr (by omega) h pair (by unfold Tests; decide)
  by_cases h : 10000*m ≤ 1582*r
  · exact band (l := 1546) (w := 302) (a := 1799) (k := 3673)
      hr (by omega) h pair (by unfold Tests; decide)
  exact band (l := 1582) (u := 1600) (w := 185) (a := 1795) (k := 3363)
    hr (by omega) (by omega) pair (by unfold Tests; decide)

/-- The largest deficit is already greater than r/9. If it and the
runner-up sum to at most 0.16 r, their product bounds every rectangle. -/
private lemma combined {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Finset V}
    (hr : 19000 ≤ r) (hn : Fintype.card V = r^2+1) (q : Pivots G P r)
    (low : Floor G r) :
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧
      1600*r < 10000*(r-(singles G P i).card + (r-(singles G P j).card)) := by
  let d := fun i => r-(singles G P i).card
  obtain ⟨t,tp,dt⟩ := linear (by omega) hn q low (ninth (by omega))
  obtain ⟨i,ip,first⟩ := P.exists_max_image d ⟨t,tp⟩
  have count := card_erase_add_one ip
  rw [q.size] at count
  obtain ⟨j,hj,second⟩ := (P.erase i).exists_max_image d
    (card_pos.mp (show 0 < (P.erase i).card by omega))
  obtain ⟨ji,jp⟩ := mem_erase.mp hj
  refine ⟨i,ip,j,jp,ji.symm,?_⟩
  by_contra! small
  obtain ⟨p,A,cut,guards⟩ := parameters hr (dt.trans_le (first t tp)) (n := d j) small
  have pos : 0 < p := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt cut)
  apply impossible (by omega) hn q low guards pos
  · intro x hx
    have le := first x hx
    unfold d at *
    omega
  intro x hx y hy ne
  have prod : d x*d y ≤ d i*d j := by
    by_cases yi : y = i
    · subst y
      rw [Nat.mul_comm (d x)]
      exact Nat.mul_le_mul_left _ (second x (mem_erase.mpr ⟨ne,hx⟩))
    exact Nat.mul_le_mul (first x hx) (second y (mem_erase.mpr ⟨yi,hy⟩))
  exact lt_of_le_of_lt (Nat.add_le_add_left prod r) cut

end Row617.Exchange

namespace CaseA.Model
open Row617.Exchange
variable {V : Type*} [Fintype V] (M : Model V) {r : ℕ} {P : Finset V}

/-- Two distinct singleton rows have combined normalized deficit greater than 0.16. -/
theorem deficit_strong (hr : 19000 ≤ r) (hn : Fintype.card V = r^2+1)
    (rate : M.ρ*r = 1) (floor : M.Floors r) (p : Pivots M.G P r) :
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ (4:ℝ)/25 <
      (1-M.mass (singles M.G P i)) + (1-M.mass (singles M.G P j)) := by
  obtain ⟨i,hi,j,hj,ne,large⟩ := combined hr hn p (M.row_floor rate floor)
  refine ⟨i,hi,j,hj,ne,?_⟩
  have il := p.cl _ (p.rowClique i hi)
  have jl := p.cl _ (p.rowClique j hj)
  have big : 1600*(r:ℝ) <
      10000*((r:ℝ)-(singles M.G P i).card + ((r:ℝ)-(singles M.G P j).card)) := by
    exact_mod_cast large
  unfold mass
  linarith only [mul_lt_mul_of_pos_left big M.pos, rate]

#print axioms deficit_strong
end CaseA.Model
end
