module

public import Cutoff298.Supports
public import Cutoff298.CaseHPartition

@[expose] public section

open Davis617
namespace CaseH.Model
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {M : Model V} {U S : Finset V} {x : V} {h : V → ℝ} {k : ℕ}

/-- Disjoint nonempty blocks and the vertices still to insert. -/
structure Packing (U : Finset V) (k : ℕ) (P : Finset (Finset V)) (D : Finset V) : Prop where
  count : P.card = k
  non : ∀ T ∈ P, T.Nonempty
  sep : (P : Set (Finset V)).PairwiseDisjoint id
  miss : ∀ T ∈ P, Disjoint T D
  cover : P.biUnion id ∪ D = U

variable {P : Finset (Finset V)} {D : Finset V}

lemma Packing.attach (p : Packing (U \ S) k P D) (sub : S ⊆ U) (ne : S.Nonempty) :
    S ∉ P ∧ Packing U (k+1) (insert S P) D := by
  have out (T : Finset V) (ht : T ∈ P) : Disjoint S T := by
    apply disjoint_left.mpr
    intro y hy h
    have hh : y ∈ P.biUnion id ∪ D :=
      mem_union_left _ (mem_biUnion.mpr ⟨T,ht,h⟩)
    rw [p.cover] at hh
    exact (mem_sdiff.mp hh).2 hy
  have nm : S ∉ P := fun ht => ne.ne_empty (disjoint_self.mp (out S ht))
  refine ⟨nm,⟨by rw [card_insert_of_notMem nm,p.count],?_,?_,?_,?_⟩⟩
  · intro T ht
    rcases mem_insert.mp ht with rfl|a; exact ne; exact p.non _ a
  · intro T ht B hb n
    rcases mem_insert.mp ht with rfl|t <;> rcases mem_insert.mp hb with rfl|b
    · exact (n rfl).elim
    · exact out _ b
    · exact (out _ t).symm
    · exact p.sep t b n
  · intro T ht
    rcases mem_insert.mp ht with rfl|t
    · apply disjoint_left.mpr
      intro y hy yd
      have hh := mem_union_right (P.biUnion id) yd
      rw [p.cover] at hh
      exact (mem_sdiff.mp hh).2 hy
    · exact p.miss T t
  · rw [biUnion_insert,union_assoc,p.cover,id_eq,union_sdiff_of_subset sub]

lemma Packing.skip (p : Packing (U \ {x}) k P D) (hx : x ∈ U) :
    x ∉ D ∧ Packing U k P (insert x D) := by
  have out : x ∉ P.biUnion id ∪ D := by rw [p.cover];simp
  refine ⟨fun h => out (mem_union_right _ h),p.count,p.non,p.sep,?_,?_⟩
  · intro T ht
    apply disjoint_left.mpr
    intro y hy yd
    rcases mem_insert.mp yd with rfl|a
    · exact out (mem_union_left _ (mem_biUnion.mpr ⟨T,ht,hy⟩))
    · exact disjoint_left.mp (p.miss T ht) hy a
  · ext y
    by_cases eq : y = x
    · simp [eq,hx]
    · rw [mem_union,mem_insert,or_iff_right eq,← mem_union,p.cover]
      simp [eq]

lemma charge_skip (hx : x ∈ U)
    (large : 0.949 ≤ 2*M.pay U x + h x) :
    2.17*M.ρ ≤ M.pot 5.7 4.4 (U \ {x}) h - M.pot 5.7 4.4 U h := by
  rw [M.discard _ _ _ hx,mul_comm (2.17:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [large,M.small,M.pos,(M.term hx).1,
    (M.term hx).2]) M.pos.le

lemma partial_partition {b : ℝ}
    (bound : M.Cap U h (k+b)) (pos : ∀ i, 0 ≤ h i) (hb : 0 ≤ b)
    (near : k+2*b-0.05 ≤ M.pot 5.7 4.4 U h) :
    ∃ P D, Packing U k P D ∧
      (∑ S ∈ P, M.block S) + 2.17*M.mass D ≤ k+b-M.pot 5.7 4.4 U h := by
  induction U using Finset.strongInductionOn generalizing h k b with
  | _ U ih =>
    have cap := (M.pot_le U pos).trans (bound.potential pos)
    rcases U.eq_empty_or_nonempty with rfl|nu
    · have z : M.pot 5.7 4.4 ∅ h = 0 := by simp [pot,phi,mass,rect]
      have kk : (k:ℝ) < 1 := by linarith
      have k0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast kk))
      subst k
      refine ⟨∅,∅,⟨rfl,by simp,by simp,by simp,by simp⟩,?_⟩
      simp [z,mass,hb]
    obtain ⟨x,hx,low⟩ := U.exists_min_image (M.score 5.7 4.4 U h) nu
    rcases le_or_gt 0.949 (2*M.pay U x+h x) with large|light
    · have d := charge_skip hx large
      have sub : U \ {x} ⊂ U := ⟨sdiff_subset,fun a => (mem_sdiff.mp (a hx)).2 (by simp)⟩
      obtain ⟨P,D,p,fee⟩ := ih _ sub (bound.sub sdiff_subset) pos hb (by linarith [M.pos])
      obtain ⟨fresh,ext⟩ := p.skip hx
      refine ⟨P,insert x D,ext,?_⟩
      unfold mass at *
      rw [card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one]
      linarith only [fee,d]
    cases k with
    | zero =>
      have t := bound {x} (singleton_subset_iff.mpr hx) (by simp [SimpleGraph.isIndepSet_iff])
      simp [rect,M.diag] at t
      simp only [Nat.cast_zero] at cap near
      linarith only [cap,near,light,t,(M.term hx).2]
    | succ k =>
      have prog := progress bound pos (by linarith) hx low light.le
      dsimp only at prog
      have sub : U \ M.part U x ⊂ U :=
        ⟨sdiff_subset,fun a => (mem_sdiff.mp (a hx)).2 (M.piece hx).1⟩
      have next := bound.take hx
      rw [show ((↑(k+1:ℕ):ℝ)+b-1+h x) = k+(b+h x) by push_cast; ring] at next
      rw [Nat.cast_succ] at near
      have nn : 0 ≤ M.block (M.part U x) := add_nonneg (sq_nonneg _) (M.nonW _)
      obtain ⟨P,D,p,fee⟩ := ih _ sub next (fun y => add_nonneg (pos y) (M.nn _ _))
        (add_nonneg hb (pos x)) (by linarith only [prog,near,nn])
      obtain ⟨fresh,ext⟩ := p.attach (filter_subset ..) ⟨x,(M.piece hx).1⟩
      refine ⟨_,_,ext,?_⟩
      rw [sum_insert fresh,Nat.cast_succ]
      linarith only [fee,prog,pos x]

#print axioms partial_partition
end
end CaseH.Model
