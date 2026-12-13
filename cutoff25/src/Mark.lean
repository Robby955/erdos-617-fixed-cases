import Supports
import Numeric
import Cost
open Finset
open scoped Classical
noncomputable section
namespace Davis617.Model
variable {V : Type*} (M : Model V) {r : ℕ}

def inside (D : Finset V) (s : V → Finset V) (H : Finset V) :=
  D.filter fun x => s x ⊆ H

def incoming (D : Finset V) (s : V → Finset V) (H : Finset V) (i : V) :=
  D.filter fun x => i ∈ s x ∧ s x ⊆ insert i H

lemma mass_mono {A B : Finset V} (sub : A ⊆ B) : M.mass A ≤ M.mass B :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) M.pos.le

/-- Pick a maximum of internal double mass minus .012 per marked index.
This encodes all subsequent marking steps in a single optimization. -/
theorem mark (P D : Finset V) (s : V → Finset V) (b : V → ℝ)
    (ne : P.Nonempty) (nn : ∀ i ∈ P, 0 ≤ b i)
    (tot : ∑ i ∈ P, b i ≤ 1) (cap : M.mass D ≤ 1) :
    ∃ H ⊆ P, 1 ≤ H.card ∧ H.card ≤ 623 ∧
      ∀ i ∈ P \ H, b i ≤ a ∧ M.mass (incoming D s H i) ≤ 0.012 := by
  let S := P.filter fun i => a < b i
  have sub : S ⊆ P := filter_subset ..
  have small : S.card ≤ 540 := by
    have b1 := (sum_le_sum_of_subset_of_nonneg sub fun i hi _ => nn i hi).trans tot
    have b2 := sum_le_sum (s:=S) fun i hi => le_of_lt (mem_filter.mp hi).2
    rw [sum_const,nsmul_eq_mul] at b2
    by_contra! big
    have n : (541:ℝ) ≤ S.card := by exact_mod_cast big
    unfold a at b2;linarith
  obtain ⟨T,st,tp,nt,tiny⟩ : ∃ T, S ⊆ T ∧ T ⊆ P ∧ T.Nonempty ∧ T.card ≤ 540 := by
    rcases S.eq_empty_or_nonempty with emp|ns
    · obtain ⟨x,hx⟩ := ne
      exact ⟨{x},by rw [emp];simp,singleton_subset_iff.mpr hx,singleton_nonempty _,by simp⟩
    exact ⟨S,Subset.rfl,sub,ns,small⟩
  let candidates := P.powerset.filter fun H => T ⊆ H
  let score (H : Finset V) := M.mass (inside D s H)-0.012*H.card
  have mem : T ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr tp,Subset.rfl⟩
  obtain ⟨H,hH,best⟩ := candidates.exists_max_image score ⟨T,mem⟩
  obtain ⟨hp,th⟩ := mem_filter.mp hH
  have hp' := mem_powerset.mp hp
  refine ⟨H,hp',card_pos.mpr (nt.mono th),?_,?_⟩
  · have up := (M.mass_mono (show inside D s H ⊆ D from filter_subset ..)).trans cap
    have low := best T mem
    have u : 0 ≤ M.mass (inside D s T) := mul_nonneg M.pos.le (Nat.cast_nonneg _)
    dsimp only [score] at low
    by_contra! high
    linarith only [low,u,up,show (624:ℝ) ≤ H.card by exact_mod_cast high,
      show (T.card:ℝ) ≤ 540 by exact_mod_cast tiny]
  intro i hi
  obtain ⟨ip,ih⟩ := mem_sdiff.mp hi
  refine ⟨le_of_not_gt (fun h => ih (th (st (mem_filter.mpr ⟨ip,h⟩)))),?_⟩
  have plus := best (insert i H) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ip hp'),
    th.trans (subset_insert ..)⟩)
  simp only [score,card_insert_of_notMem ih,Nat.cast_add,Nat.cast_one] at plus
  have dis : Disjoint (inside D s H) (incoming D s H i) := by
    apply disjoint_left.mpr
    intro x hx hh
    exact ih ((mem_filter.mp hx).2 (mem_filter.mp hh).2.1)
  have inc : inside D s H ∪ incoming D s H i ⊆ inside D s (insert i H) := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨d,t⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨d,t.trans (subset_insert ..)⟩
    obtain ⟨d,_,t⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨d,t⟩
  have u := M.mass_mono inc
  unfold mass at *
  rw [card_union_of_disjoint dis,Nat.cast_add] at u
  linarith only [u,plus]
#print axioms mark
end Davis617.Model
end
