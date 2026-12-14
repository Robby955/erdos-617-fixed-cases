module
public import New617.Charge

@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Refinement

set_option maxHeartbeats 3200000

/-- Write μ = m U and Z = x U. Replace U and q by the worst endpoints
after division by U. The overlap term admits either of its two bounds. -/
lemma overlap_normalized {U q m x z h t κ l : ℝ} (Up : 0 < U) (Umax : U ≤ 0.033)
    (qmin : 0.94 ≤ q) (mn : 0 ≤ m) (xn : 0 ≤ x) (hp : 0 < h) (hz : h < z) (ln : 0 ≤ l)
    (ag : (1-(x*U)/q^2)*(m*U) ≤ min (2*z*(x*U)) ((z+h)*(x*U)+1.4^2*(m*U)^2/(2*(z-h)))/q +
      t*(m*U+U-x*U) + κ*(m*U) + 2*l*(x*U)^2/q^2)
    {y : ℝ} (chosen : min (2*z*x) ((z+h)*x+1.4^2*0.033*m^2/(2*(z-h))) ≤ y) :
    (1-x*0.033/0.94^2)*m ≤ y/0.94 + t*(m+1-x) + κ*m + 2*l*x^2*0.033/0.94^2 := by
  have zp := hp.trans hz
  have dz := sub_pos.mpr hz
  have qp : 0 < q := lt_of_lt_of_le (by norm_num) qmin
  have raw : (1-x*U/q^2)*m ≤ min (2*z*x) ((z+h)*x+1.4^2*U*m^2/(2*(z-h)))/q +
      t*(m+1-x) + κ*m + 2*l*x^2*U/q^2 := by
    apply le_of_mul_le_mul_right _ Up
    simp only [add_mul,div_mul_eq_mul_div,min_mul_of_nonneg _ _ Up.le]
    convert ag using 1 <;> ring_nf
  have small : x*U/q^2 ≤ x*0.033/0.94^2 := by gcongr
  refine (mul_le_mul_of_nonneg_right (sub_le_sub_left small 1) mn).trans (raw.trans ?_)
  have price : min (2*z*x) ((z+h)*x+1.4^2*U*m^2/(2*(z-h))) ≤ y := by
    refine le_trans ?_ chosen
    gcongr
  have yn : 0 ≤ y := le_trans (by positivity) price
  gcongr

/-- Stage first. Bound the squares by their chords on each rectangle and use
(m−0.58)(b−x) ≥ 0 on the interval with right endpoint b. -/
theorem overlap_shrink_first {μ Z U q C : ℝ} (Umax : U ≤ 0.033)
    (qmin : 0.94 ≤ q) (Cmax : C ≤ 1.035) (initial : μ ≤ U) (Up : 0 < U)
    (Zn : 0 ≤ Z) (budget : Z ≤ μ + U)
    (estimate : ∀ {τ t κ l z h E : ℝ}, Toll τ t κ l → 0 < z → Z ≤ z^2 → C ≤ τ*(C+z) →
      0 < h → h < z → 0 < E → 3.4*μ ≤ E → 0.6^3*2*E ≤ 27*1.4^2*h^2 →
      (1-Z/q^2)*μ ≤ min (2*z*Z) ((z+h)*Z+1.4^2*μ^2/(2*(z-h)))/q +
        t*(μ+U-Z) + κ*μ + 2*l*Z^2/q^2) :
    μ ≤ 0.58*U := by
  by_contra! too
  let m := μ/U
  let x := Z/U
  have ml : 0.58 ≤ m := (le_div_iff₀ Up).mpr too.le
  have mh : m ≤ 1 := (div_le_iff₀ Up).mpr (by linarith only [initial])
  have xl : 0 ≤ x := div_nonneg Zn Up.le
  have xh : x ≤ 2 := (div_le_iff₀ Up).mpr (by linarith only [budget,initial])
  have mn : 0 ≤ m := le_trans (by norm_num) ml
  have me : m*U = μ := div_mul_cancel₀ μ Up.ne'
  have xe : x*U = Z := div_mul_cancel₀ Z Up.ne'
  have sq := mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr mh)
  have hp : (0:ℝ) < 0.0303 := by norm_num
  have em : 3.4*μ ≤ 0.1122 := by linarith only [Umax,initial]
  have eh : (0.6:ℝ)^3*2*0.1122 ≤ 27*1.4^2*0.0303^2 := by norm_num
  have use {τ t κ l z y : ℝ} (r : Toll τ t κ l) (hz : 0.0303 < z)
      (square : x*U ≤ z^2) (size : C ≤ τ*(C+z))
      (choice : min (2*z*x) ((z+0.0303)*x+1.4^2*0.033*m^2/(2*(z-0.0303))) ≤ y) :
      (1-x*0.033/0.94^2)*m ≤ y/0.94 + t*(m+1-x) + κ*m + 2*l*x^2*0.033/0.94^2 := by
    apply overlap_normalized Up Umax qmin mn xl hp hz r.ln _ choice
    rw [me,xe]
    exact estimate r (hp.trans hz) (xe ▸ square) size hp hz (by norm_num) em eh
  rcases le_total x 0.72 with b1|b1
  · have r : Toll 0.8704 0.307 0.066092 0.65709 := by constructor <;> norm_num
    have a := use r (z:=0.1542) (by norm_num)
      (by linarith only [mul_le_mul_of_nonneg_right b1 Up.le,Umax])
      (by linarith only [Cmax]) (min_le_left ..)
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,mh,xl,b1,sq,mul_nonneg xl (sub_nonneg.mpr b1),
      mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr b1)]
  rcases le_total x 1.01 with b2|b2
  · have r : Toll 0.8501 0.321 0.04611 0.56707 := by constructor <;> norm_num
    have a := use r (z:=0.1826) (by norm_num)
      (by linarith only [mul_le_mul_of_nonneg_right b2 Up.le,Umax])
      (by linarith only [Cmax]) (min_le_right ..)
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,mh,b1,b2,sq,mul_nonneg (sub_nonneg.mpr b1) (sub_nonneg.mpr b2),
      mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr b2)]
  rcases le_total x 1.18 with b3|b3
  · have r : Toll 0.8399 0.362 0.011911 0.40194 := by constructor <;> norm_num
    have a := use r (z:=0.1974) (by norm_num)
      (by linarith only [mul_le_mul_of_nonneg_right b3 Up.le,Umax])
      (by linarith only [Cmax]) (min_le_right ..)
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,mh,b2,b3,sq,mul_nonneg (sub_nonneg.mpr b2) (sub_nonneg.mpr b3),
      mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr b3)]
  rcases le_total x 1.37 with b4|b4
  · have r : Toll 0.8296 0.4 0.000094 0.2472 := by constructor <;> norm_num
    have a := use r (z:=0.2127) (by norm_num)
      (by linarith only [mul_le_mul_of_nonneg_right b4 Up.le,Umax])
      (by linarith only [Cmax]) (min_le_right ..)
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,mh,b3,b4,sq,mul_nonneg (sub_nonneg.mpr b3) (sub_nonneg.mpr b4),
      mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr b4)]
  rcases le_total x 1.8 with b5|b5
  · have r : Toll 0.8094 0.458 0 0.00206 := by constructor <;> norm_num
    have a := use r (z:=0.2438) (by norm_num)
      (by linarith only [mul_le_mul_of_nonneg_right b5 Up.le,Umax])
      (by linarith only [Cmax]) (min_le_right ..)
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,mh,b4,b5,sq,mul_nonneg (sub_nonneg.mpr b4) (sub_nonneg.mpr b5),
      mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr b5)]
  have r : Toll 0.8011 0.451 0 0.01017 := by constructor <;> norm_num
  have a := use r (z:=0.257) (by norm_num)
    (by linarith only [mul_le_mul_of_nonneg_right xh Up.le,Umax])
    (by linarith only [Cmax]) (min_le_right ..)
  norm_num [div_eq_mul_inv] at a
  linarith only [a,ml,mh,b5,xh,sq,mul_nonneg (sub_nonneg.mpr b5) (sub_nonneg.mpr xh),
    mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr xh)]

/-- Stage second. Bound the squares by their chords on each rectangle and use
(m−0.55)(b−x) ≥ 0 on the interval with right endpoint b. -/
theorem overlap_shrink_second {μ Z U q C : ℝ} (Umax : U ≤ 0.033)
    (qmin : 0.94 ≤ q) (Cmax : C ≤ 1.035) (initial : μ ≤ 0.58*U) (Up : 0 < U)
    (Zn : 0 ≤ Z) (budget : Z ≤ μ + U)
    (estimate : ∀ {τ t κ l z h E : ℝ}, Toll τ t κ l → 0 < z → Z ≤ z^2 → C ≤ τ*(C+z) →
      0 < h → h < z → 0 < E → 3.4*μ ≤ E → 0.6^3*2*E ≤ 27*1.4^2*h^2 →
      (1-Z/q^2)*μ ≤ min (2*z*Z) ((z+h)*Z+1.4^2*μ^2/(2*(z-h)))/q +
        t*(μ+U-Z) + κ*μ + 2*l*Z^2/q^2) :
    μ ≤ 0.55*U := by
  by_contra! too
  let m := μ/U
  let x := Z/U
  have ml : 0.55 ≤ m := (le_div_iff₀ Up).mpr too.le
  have mh : m ≤ 0.58 := (div_le_iff₀ Up).mpr (by linarith only [initial])
  have xl : 0 ≤ x := div_nonneg Zn Up.le
  have xh : x ≤ 1.58 := (div_le_iff₀ Up).mpr (by linarith only [budget,initial])
  have mn : 0 ≤ m := le_trans (by norm_num) ml
  have me : m*U = μ := div_mul_cancel₀ μ Up.ne'
  have xe : x*U = Z := div_mul_cancel₀ Z Up.ne'
  have sq := mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr mh)
  have hp : (0:ℝ) < 0.0231 := by norm_num
  have em : 3.4*μ ≤ 0.065076 := by linarith only [Umax,initial]
  have eh : (0.6:ℝ)^3*2*0.065076 ≤ 27*1.4^2*0.0231^2 := by norm_num
  have use {τ t κ l z y : ℝ} (r : Toll τ t κ l) (hz : 0.0231 < z)
      (square : x*U ≤ z^2) (size : C ≤ τ*(C+z))
      (choice : min (2*z*x) ((z+0.0231)*x+1.4^2*0.033*m^2/(2*(z-0.0231))) ≤ y) :
      (1-x*0.033/0.94^2)*m ≤ y/0.94 + t*(m+1-x) + κ*m + 2*l*x^2*0.033/0.94^2 := by
    apply overlap_normalized Up Umax qmin mn xl hp hz r.ln _ choice
    rw [me,xe]
    exact estimate r (hp.trans hz) (xe ▸ square) size hp hz (by norm_num) em eh
  rcases le_total x 0.65 with b1|b1
  · have r : Toll 0.8761 0.293 0.085947 0.71791 := by constructor <;> norm_num
    have a := use r (z:=0.1465) (by norm_num)
      (by linarith only [mul_le_mul_of_nonneg_right b1 Up.le,Umax])
      (by linarith only [Cmax]) (min_le_left ..)
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,mh,xl,b1,sq,mul_nonneg xl (sub_nonneg.mpr b1),
      mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr b1)]
  rcases le_total x 0.94 with b2|b2
  · have r : Toll 0.8546 0.307 0.062952 0.62549 := by constructor <;> norm_num
    have a := use r (z:=0.1762) (by norm_num)
      (by linarith only [mul_le_mul_of_nonneg_right b2 Up.le,Umax])
      (by linarith only [Cmax]) (min_le_right ..)
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,mh,b1,b2,sq,mul_nonneg (sub_nonneg.mpr b1) (sub_nonneg.mpr b2),
      mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr b2)]
  rcases le_total x 1.1 with b3|b3
  · have r : Toll 0.8445 0.352 0.018494 0.44644 := by constructor <;> norm_num
    have a := use r (z:=0.1906) (by norm_num)
      (by linarith only [mul_le_mul_of_nonneg_right b3 Up.le,Umax])
      (by linarith only [Cmax]) (min_le_right ..)
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,mh,b2,b3,sq,mul_nonneg (sub_nonneg.mpr b2) (sub_nonneg.mpr b3),
      mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr b3)]
  rcases le_total x 1.28 with b4|b4
  · have r : Toll 0.8343 0.385 0.002441 0.30955 := by constructor <;> norm_num
    have a := use r (z:=0.2056) (by norm_num)
      (by linarith only [mul_le_mul_of_nonneg_right b4 Up.le,Umax])
      (by linarith only [Cmax]) (min_le_right ..)
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,mh,b3,b4,sq,mul_nonneg (sub_nonneg.mpr b3) (sub_nonneg.mpr b4),
      mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr b4)]
  have r : Toll 0.8193 0.465 0 0 := by constructor <;> norm_num
  have a := use r (z:=0.2284) (by norm_num)
    (by linarith only [mul_le_mul_of_nonneg_right xh Up.le,Umax])
    (by linarith only [Cmax]) (min_le_right ..)
  norm_num [div_eq_mul_inv] at a
  linarith only [a,ml,mh,b4,xh,sq,mul_nonneg (sub_nonneg.mpr b4) (sub_nonneg.mpr xh),
    mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr xh)]

/-- Applying the tail estimate a second time permits a lower clipping threshold. -/
theorem overlap_shrink {μ Z U q C : ℝ} (Umax : U ≤ 0.033)
    (qmin : 0.94 ≤ q) (Cmax : C ≤ 1.035) (initial : μ ≤ U) (Up : 0 < U)
    (Zn : 0 ≤ Z) (budget : Z ≤ μ + U)
    (estimate : ∀ {τ t κ l z h E : ℝ}, Toll τ t κ l → 0 < z → Z ≤ z^2 → C ≤ τ*(C+z) →
      0 < h → h < z → 0 < E → 3.4*μ ≤ E → 0.6^3*2*E ≤ 27*1.4^2*h^2 →
      (1-Z/q^2)*μ ≤ min (2*z*Z) ((z+h)*Z+1.4^2*μ^2/(2*(z-h)))/q +
        t*(μ+U-Z) + κ*μ + 2*l*Z^2/q^2) :
    μ ≤ 0.55*U := by
  have first := overlap_shrink_first Umax qmin Cmax initial Up Zn budget @estimate
  exact overlap_shrink_second Umax qmin Cmax first Up Zn budget @estimate

variable {V ι : Type*} (M : Model V)
variable {Y : Finset V} {H : ι → Finset V} {J : Finset ι} {q C U : ℝ}

/-- Shrink the initial missing-pair estimate using the original part-size bounds. -/
theorem shrink (rows : Rows Y J H)
    (cap : ∀ I ⊆ Y, M.G.IsIndepSet (I : Set V) → (I.card:ℝ) - rect M.cost I I / 2 ≤ J.card)
    (pre : 4.53*M.price Y ≤ U+(M.phi Y-J.card)/2)
    (qp : 0 < q) (mass : ∀ j ∈ J, q ≤ M.mass (H j)) (high : ∀ j ∈ J, M.mass (H j) ≤ C)
    (move : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x ∈ H i, M.miss (H i) x ≤ M.miss (H j) x)
    (Umax : U ≤ 0.033) (qmin : 0.94 ≤ q) (Cmax : C ≤ 1.035)
    (initial : M.missMass J H ≤ U) (Up : 0 < U) :
    M.missMass J H ≤ 0.55*U := by
  have inn : 0 ≤ M.innerPrice J H := div_nonneg (mul_nonneg (sq_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => M.mild_nn ..)) (by norm_num)
  have out : 0 ≤ M.outerPrice Y J H := div_nonneg (mul_nonneg (sq_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => M.mild_nn ..)) (by norm_num)
  have budget : M.crossPrice Y J H ≤ M.missMass J H + U := by
    linarith only [inn,out,M.price_budget rows pre]
  apply overlap_shrink Umax qmin Cmax initial Up M.crossPrice_nn budget
  intro τ t κ l z h E r zp square size hp hz ep em eh
  exact aggregate M rows cap pre qp mass high move r zp square size hp hz ep em eh

end CaseA.Model.Refinement
