module
public import New617.DeficitBalance
public import New617.DeficitAssign

@[expose] public section
noncomputable section
open scoped Classical
open Finset Davis617 CaseA
namespace Row617.Exchange

/-- The assignment cap A is common. Each marking threshold H and
combined cap K can be chosen separately for the actual deficit d. -/
def Payments (r D p A : ℕ) : Prop :=
  ∀ d : ℕ, d ≤ D → ∃ H K : ℕ,
    r-d+p ≤ 2*(H+1) ∧ p ≤ H ∧
    2*(r-1)*(A+1) > 2*(r-1)*d + 2*p*(A+1)+(A+1)*A ∧
    2*(r-1)*(K+1) > 2*(r-1)*d + 2*H*(K+1)+(K+1)*K ∧
    2*p+3*A+K+2*H+2 ≤ 2*r

def Limits (r D : ℕ) : Prop :=
  ∃ p A : ℕ, r+D*D < p*p ∧ Payments r D p A

/-- If every row is too wide, the payments for all missing pairs,
summed across the partition, contradict the extra vertex. -/
theorem impossible {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {r D p A : ℕ} (hr : 2 ≤ r) (hn : Fintype.card V = r^2+1) (q : Pivots G P r)
    (low : Floor G r) (guards : Payments r D p A) (pos : 0 < p)
    (wide : ∀ i ∈ P, r ≤ (singles G P i).card+D)
    (test : ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
      r+(r-(singles G P i).card)*(r-(singles G P j).card) < p*p) : False := by
  let d (i : V) := r - (singles G P i).card
  have exactSize (i) (hi : i ∈ P) : r - d i = (singles G P i).card := by
    have := q.cl _ (q.rowClique i hi)
    unfold d
    omega
  have room (i) (hi : i ∈ P) := guards (d i) (by have := wide i hi; unfold d; omega)
  choose! H K good using room
  obtain ⟨B,M,cover,dis,sub,assignments,apart,marks,hit⟩ :=
    assign (J:=H) q low test pos (fun i hi => by
      rw [← exactSize i hi]
      exact (good i hi).1)
  apply balance (m:=p+A) (M:=M) hr hn q.size cover dis
  intro i hi
  obtain ⟨_,small,own,cap,pay⟩ := good i hi
  obtain ⟨bd,fee⟩ := credit low (q.rowClique i hi)
    (show r ≤ (singles G P i).card+d i by unfold d; omega)
    (sub i hi) (apart i hi) (assignments i hi) (marks i hi) small own cap pay
  apply le_trans _ (marked_pairs bd (hit i hi))
  rw [Nat.cast_add]
  exact fee

theorem linear {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {r D : ℕ} (hr : 2 ≤ r) (hn : Fintype.card V = r^2+1) (q : Pivots G P r)
    (low : Floor G r) (lim : Limits r D) : ∃ i ∈ P, D < r - (singles G P i).card := by
  obtain ⟨p,A,test,guards⟩ := lim
  by_contra! thin
  have wide (i) (hi : i ∈ P) : r ≤ (singles G P i).card+D := by
    have := thin i hi
    omega
  have pos : 0 < p := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt test)
  apply impossible hr hn q low guards pos wide
  intro i hi j hj _
  have a := wide i hi
  have b := wide j hj
  have prod := Nat.mul_le_mul (show r-(singles G P i).card ≤ D by omega)
    (show r-(singles G P j).card ≤ D by omega)
  omega

theorem linear_pair {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {r D : ℕ} (hr : 2 ≤ r) (hn : Fintype.card V = r^2+1) (q : Pivots G P r)
    (low : Floor G r) (lim : ∃ p A, 4*r+D*D < 4*p*p ∧ Payments r D p A) :
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ D < r-(singles G P i).card + (r-(singles G P j).card) := by
  obtain ⟨p,A,test,guards⟩ := lim
  by_contra! thin
  have pos : 0 < p := by
    by_contra! zero
    simp [Nat.eq_zero_of_le_zero zero] at test
  have wide (i) (hi : i ∈ P) : r ≤ (singles G P i).card+D := by
    have size := card_erase_add_one hi
    rw [q.size] at size
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (P.erase i).card by omega)
    have := thin i hi j (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm
    omega
  apply impossible hr hn q low guards pos wide
  intro i hi j hj ne
  have le := thin i hi j hj ne
  nlinarith only [Nat.mul_le_mul le le, test, sq_nonneg
    (((r-(singles G P i).card:ℕ):ℤ) - (r-(singles G P j).card:ℕ))]

/-- The assignment and arrival tests both hold for deficits at most
one ninth of the order. The mark threshold depends on the row size. -/
theorem ninth {r : ℕ} (hr : 2000 ≤ r) :
    ∃ p A : ℕ, r+(r/9)*(r/9) < p*p ∧
      ∀ d : ℕ, d ≤ r/9 → ∃ H K : ℕ,
        r-d+p ≤ 2*(H+1) ∧ p ≤ H ∧
        2*(r-1)*(A+1) > 2*(r-1)*d + 2*p*(A+1)+(A+1)*A ∧
        2*(r-1)*(K+1) > 2*(r-1)*d + 2*H*(K+1)+(K+1)*K ∧
        2*p+3*A+K+2*H+2 ≤ 2*r := by
  let p := r/9 + 5
  let A := 138*r/1000
  refine ⟨p,A,?_,?_⟩
  · have room : r < 10*(r/9)+25 := by omega
    unfold p
    linarith only [room]
  intro d hd
  let H := (r-d+p-1)/2
  let K := d+24*r/100
  have lower : 999*r ≤ 1000*(r-1) := by omega
  have pos : 0 < r*r := Nat.mul_pos (by omega) (by omega)
  refine ⟨H,K,by omega,by omega,?_,?_,by omega⟩
  · have fee : 1000*(2*p+A) ≤ 366*r := by omega
    have size : 1000*(A+1) ≤ 139*r := by omega
    have paid : 1000*d+26*r ≤ 1000*(A+1) := by omega
    linarith only [Nat.mul_le_mul fee size, Nat.mul_le_mul_left (r-1) paid,
      Nat.mul_le_mul_right r lower, pos]
  · have fee : 1000*(2*H+K) ≤ 1354*r := by omega
    have size : 1000*(K+1) ≤ 352*r := by omega
    have paid : 1000*d+240*r ≤ 1000*(K+1) := by omega
    linarith only [Nat.mul_le_mul fee size, Nat.mul_le_mul_left (r-1) paid,
      Nat.mul_le_mul_right r lower, pos]

/-- With a two-row deficit budget of 2r/15, the rectangle test uses
one quarter of the squared budget. Each individual row still needs
the assignment and arrival estimates for the full budget. -/
theorem two_scale {r : ℕ} (hr : 3000 ≤ r) :
    ∃ p A : ℕ, 4*r+(2*r/15)*(2*r/15) < 4*p*p ∧
      ∀ d : ℕ, d ≤ 2*r/15 → ∃ H K : ℕ,
        r-d+p ≤ 2*(H+1) ∧ p ≤ H ∧
        2*(r-1)*(A+1) > 2*(r-1)*d + 2*p*(A+1)+(A+1)*A ∧
        2*(r-1)*(K+1) > 2*(r-1)*d + 2*H*(K+1)+(K+1)*K ∧
        2*p+3*A+K+2*H+2 ≤ 2*r := by
  let p := (7*r+99)/100
  let A := 16*r/100
  refine ⟨p,A,?_,?_⟩
  · have top : 15*(2*r/15) ≤ 2*r := by omega
    have bot : 7*r ≤ 100*p := by omega
    have pos : 0 < r := by omega
    linarith only [Nat.mul_le_mul top top, Nat.mul_le_mul bot bot,
      Nat.mul_le_mul_left r hr, pos]
  intro d hd
  let H := (r-d+p-1)/2
  let K := d+29*r/100
  have lower : 999*r ≤ 1000*(r-1) := by omega
  have pos : 0 < r*r := Nat.mul_pos (by omega) (by omega)
  refine ⟨H,K,by omega,by omega,?_,?_,by omega⟩
  · have fee : 1000*(2*p+A) ≤ 301*r := by omega
    have size : 1000*(A+1) ≤ 161*r := by omega
    have paid : 1000*d+26*r ≤ 1000*(A+1) := by omega
    linarith only [Nat.mul_le_mul fee size, Nat.mul_le_mul_left (r-1) paid,
      Nat.mul_le_mul_right r lower, pos]
  · have fee : 1000*(2*H+K) ≤ 1360*r := by omega
    have size : 1000*(K+1) ≤ 424*r := by omega
    have paid : 1000*d+290*r ≤ 1000*(K+1) := by omega
    linarith only [Nat.mul_le_mul fee size, Nat.mul_le_mul_left (r-1) paid,
      Nat.mul_le_mul_right r lower, pos]

end Row617.Exchange
end
