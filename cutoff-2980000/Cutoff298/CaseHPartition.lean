module

public import Cutoff298.Supports
public import Cutoff298.CaseHCost

@[expose] public section

open Davis617
namespace CaseH.Model
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {M : Model V} {U S : Finset V} {x : V} {h : V → ℝ} {k : ℝ}

lemma smaller (hx : x ∈ U) (hs : x ∈ S) : (U \ S).card < U.card :=
  card_lt_card ⟨sdiff_subset,fun a => (mem_sdiff.mp (a hx)).2 hs⟩

lemma pay_le (M : Model V) (x : V) (sub : S ⊆ U) : M.pay S x ≤ M.pay U x :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
    (fun y _ _ => M.nn x y)) M.pos.le

lemma safe_step {s w H p : ℝ} (hp : 0 < p) (hs : p ≤ s)
    (hw : 0 ≤ w) (hh : 0 ≤ H) (cheap : 2*w+H ≤ 1-s+p/2) :
    (2-2*p)*w-2*s*w-2*s*H+H ≤ (1-s)^2 := by
  have a : (2-2*p)*w-2*s*w-2*s*H+H ≤ (1-s-p)*(2*w+H) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) hh]
  apply a.trans
  rcases le_total (1-s-p) 0 with hn|hn
  · exact (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)).trans (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left cheap hn).trans
  nlinarith only [mul_nonneg hn hp.le,sq_nonneg p]

/-- Deterministic pair penalty inequality. No distribution of independent sets
is required. Keeping the cost from the center to the remaining set pays for
the diagonal error in the alternative deletion step. -/
theorem Cap.potential (bound : M.Cap U h k) (pos : ∀ i, 0 ≤ h i) :
    M.pot 2 2 U h ≤ k := by
  induction U using Finset.strongInductionOn generalizing h k with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|nu
    · have h0 := bound ∅ (by simp) (fun _ hx => (notMem_empty _ hx).elim)
      simpa [pot,phi,mass,rect] using h0
    obtain ⟨x,hx,low⟩ := U.exists_min_image (M.score 2 2 U h) nu
    by_cases hd : 0 ≤ 2*M.deg U x-2-M.ρ+2*2*M.pay U x+2*h x
    · have sub : U \ {x} ⊂ U := ⟨sdiff_subset,fun a => (mem_sdiff.mp (a hx)).2 (by simp)⟩
      apply le_trans _ (ih _ sub (bound.sub sdiff_subset) pos)
      exact sub_nonneg.mp ((M.discard 2 2 h hx).symm ▸ (mul_nonneg M.pos.le hd))
    have sub : U \ M.part U x ⊂ U :=
      ⟨sdiff_subset,fun a => (mem_sdiff.mp (a hx)).2 (M.piece hx).1⟩
    have rest := ih _ sub (bound.take hx) (fun y => add_nonneg (pos _) (M.nn _ _))
    have step := M.select 2 2 (by norm_num) h hx low
    have ok := safe_step M.pos (M.term hx).1 (M.term hx).2 (pos x) (by linarith only [hd])
    have off := mul_le_mul_of_nonneg_left (M.pay_le x (sdiff_subset (s := U) (t := M.part U x)))
      (by linarith [M.small] : 0 ≤ 2-2*M.ρ)
    dsimp only at step
    unfold block at step
    rw [← (M.piece hx).2] at step
    linarith only [step,rest,ok,off,M.nonW (M.part U x)]

lemma pot_le (M : Model V) (U : Finset V) (pos : ∀ i, 0 ≤ h i) :
    M.pot 5.7 4.4 U h ≤ M.pot 2 2 U h := by
  have a : 0 ≤ M.ρ^2 * rect M.cost U U := mul_nonneg (sq_nonneg _)
    (sum_nonneg fun i _ => sum_nonneg fun j _ => M.nn i j)
  have b := mul_nonneg M.pos.le (sum_nonneg (s := U) fun i _ => pos i)
  unfold pot
  linarith

lemma big_step {s w H : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) (hh : 0 ≤ H)
    (light : 2*w+H ≤ 0.949)
    (expensive : (1-s)^2 ≤ 0.05+(2-5.7*s)*w+(1-4.4*s)*H) :
    0.776 ≤ s := by
  by_cases low : s ≤ 2/5.7
  · nlinarith only [expensive, mul_le_mul_of_nonneg_left light
      (by linarith only [low] : 0 ≤ 1-2.85*s),mul_nonneg hs hh,sq_nonneg s,hs]
  by_contra! b
  nlinarith only [expensive,b,mul_nonpos_of_nonpos_of_nonneg
    (show 2-5.7*s ≤ 0 by linarith) hw, mul_nonpos_of_nonpos_of_nonneg
    (show 1-4.4*s ≤ 0 by linarith) hh,sq_nonneg (s-0.776)]

/-- When almost tight, the next closed neighborhood must have mass bounded below. -/
theorem progress (bound : M.Cap U h k) (pos : ∀ i, 0 ≤ h i)
    (near : k-0.05 ≤ M.pot 5.7 4.4 U h)
    (hx : x ∈ U) (low : ∀ y ∈ U, M.score 5.7 4.4 U h x ≤ M.score 5.7 4.4 U h y)
    (light : 2*M.pay U x+h x ≤ 0.949) :
    let S := M.part U x
    M.pot 5.7 4.4 U h - M.pot 5.7 4.4 (U \ S) (M.follow h x) ≤
      1-M.block S-2*h x := by
  let R := U \ M.part U x
  have hp := M.pos
  have nn : 0 ≤ M.pay R x := mul_nonneg hp.le (sum_nonneg fun y _ => M.nn x y)
  have wn := M.pay_le x (show R ⊆ U from sdiff_subset)
  have step := M.select 5.7 4.4 (by norm_num) h hx low
  have weak := (bound.take hx).potential (fun y => add_nonneg (pos _) (M.nn _ _))
  have ab : M.pot 5.7 4.4 R (M.follow h x) + 2.4*M.pay R x ≤
      M.pot 2 2 R (M.follow h x) := by
    have a : 0 ≤ M.ρ^2 * rect M.cost R R := mul_nonneg (sq_nonneg _)
      (sum_nonneg fun i _ => sum_nonneg fun j _ => M.nn i j)
    have b := mul_nonneg hp.le (sum_nonneg (s := R) fun i _ => pos i)
    simp only [pot,follow,pay,sum_add_distrib]
    linarith only [a,b]
  have ht := M.term hx
  have size : 0.776 ≤ M.deg U x := by
    refine big_step (hp.le.trans ht.1) ht.2 (pos x) light ?_
    have no := M.nonW (M.part U x)
    dsimp only at step
    unfold block at step
    rw [← (M.piece hx).2] at step
    linarith only [near,weak,step,ab,wn,no,mul_nonneg hp.le nn]
  dsimp only
  linarith only [step,wn,mul_nonneg hp.le nn, mul_le_mul_of_nonneg_right size ht.2,
    mul_le_mul_of_nonneg_right size (pos x),ht.2,pos x]

#print axioms Cap.potential
#print axioms progress
end
end CaseH.Model
