module

public import Cutoff298.Supports
public import Cutoff298.CaseKAllocation

@[expose] public section

open Davis617
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseK.Model
set_option maxHeartbeats 1600000
variable {V : Type*} (M : Model V) {P L Y : Finset V} {r k : ℕ}

variable [Fintype V] {B : V → Finset V} {idx : V → V}

structure Plan (P L Y : Finset V) (B : V → Finset V) (idx : V → V) (r k : ℕ) : Prop where
  assigned : M.Assigned P L Y idx r k
  fixed : M.Fixed P L B
  partition : Y = univ \ L.biUnion B
  pair : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → M.cross (singles M.G P i) (singles M.G P j) ≤ g

lemma remaining_size (f : M.Fixed P L B) (part : Y = univ \ L.biUnion B)
    (hn : Fintype.card V = r^2+1) (rate : M.ρ*r=1) (count : L.card+k=r)
    (deficit : ∑ i ∈ L, (1-M.mass (singles M.G P i)) ≤ 1-M.ρ)
    (budget : ∑ i ∈ L, (1-M.mass (singles M.G P i)) ≤ 0.049115) :
    -rad ≤ M.mass Y-k ∧ M.mass Y-k ≤ 1 := by
  let C := singles M.G P
  have sum : M.mass Y + ∑ i ∈ L, M.mass (B i) = (L.card:ℝ)+k+M.ρ := by
    rw [part,M.mass_sub (subset_univ _),M.mass_sum f.sep,M.totalmass hn rate,
      sub_add_cancel,← Nat.cast_add,count]
  have low := sum_le_sum (s:=L) fun i hi => M.mass_mono (f.sub i hi)
  have upper := sum_le_sum (s:=L) fun i hi => f.bound i hi
  rw [sum_add_distrib,← sum_div] at upper
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at upper deficit budget
  norm_num [pad,div_eq_mul_inv] at upper
  unfold rad
  constructor <;> linarith only [upper,deficit,budget,low,sum,M.pos,M.small]

theorem assemble {U Z : V → Finset V} (hr : 2980000 ≤ r)
    (hn : Fintype.card V = r^2+1) (rate : M.ρ*r=1) (floor : M.Hereditary)
    (l : M.Light P L r) (p : M.Pools P L U Z)
    (count : L.card+k=r) (lo : 1 ≤ k) (hi : k ≤ 347)
    (deficit : ∑ i ∈ L, (1-M.mass (singles M.G P i)) ≤ 1-M.ρ)
    (budget : ∑ i ∈ L, (1-M.mass (singles M.G P i)) ≤ 0.049115)
    (tw : M.mass (M.twins P) ≤ 1) :
    ∃ Y B idx, M.Plan P L Y B idx r k := by
  let C := singles M.G P
  have clq (i) (h : i ∈ L) := l.piv.rowClique i (l.sub h)
  have dis (i j) (hj : j ∈ L) : Disjoint (C i) (U j ∪ Z j) :=
    disjoint_left.mpr fun x m n => M.other_single i m (p.tw j hj x n).1
  have alloc (i) (h : i ∈ L) :=
    M.fill floor (M.tiny hr rate) rate (clq i h) (l.size i h).1 (l.size i h).2
      ((dis i i h).mono_right subset_union_left) ((dis i i h).mono_right subset_union_right)
      (p.dis i h) (p.early i h)
  choose! Q qz qcap qgood qkeep qcdf using alloc
  let B (i) := C i ∪ (U i ∪ Q i)
  let Y := univ \ L.biUnion B
  have em (i) (h : i ∈ L) : U i ∪ Q i ⊆ U i ∪ Z i :=
    union_subset_union Subset.rfl (qz i h)
  have dc (i j) (hj : j ∈ L) := (dis i j hj).mono_right (em j hj)
  have f : M.Fixed P L B := by
    refine ⟨fun _ _ => subset_union_left,?_,?_,?_,?_⟩
    · intro i a j b ne
      exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
        ⟨M.sep_singles P L a b ne,dc i j b⟩,
        disjoint_union_right.mpr ⟨(dc j i a).symm,(p.sep a b ne).mono (em i a) (em j b)⟩⟩
    · intro i a x hx
      rcases mem_union.mp hx with u|u
      · rw [(mem_filter.mp u).2];simp
      exact (p.tw i a x (em i a u)).2
    · intro i h
      rw [show B i = _ from rfl,M.mass_add (dc i i h)]
      exact add_le_add_right (qcap i h) _
    exact fun i h => M.small_miss (clq i h) (dc i i h) (l.size i h).2 (qcap i h) (qgood i h)
  have outside (i) (h : i ∈ L) : Disjoint (B i) Y :=
    disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨i,h,hx⟩)
  have out (i) (h : i ∈ L) := (outside i h).mono_left (f.sub i h)
  have rem (x) (hx : x ∈ Y) (i) (h : i ∈ L) (t : touch M.G i x) : x ∈ Z i \ Q i := by
    have m : i ∈ support M.G P x := mem_filter.mpr ⟨l.sub h,t⟩
    have u : (support M.G P x).card ≠ 1 := by
      intro one
      have e : {i} = support M.G P x :=
        eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (by simp [one])
      exact disjoint_left.mp (out i h) (mem_filter.mpr ⟨mem_univ _,e.symm⟩) hx
    have two : x ∈ M.twins P := mem_filter.mpr ⟨mem_univ _,by
      have := l.piv.floor x;have := l.piv.ceil x;omega⟩
    have a (j) (hj : j ∈ L) : x ∉ U j :=
      fun e => disjoint_left.mp (outside j hj) (mem_union_right _ (mem_union_left _ e)) hx
    exact mem_sdiff.mpr ⟨p.rem x two a i h m,
      fun e => disjoint_left.mp (outside i h) (mem_union_right _ (mem_union_right _ e)) hx⟩
  obtain ⟨o,ho⟩ : ∃ o, o ∉ P := by
    by_contra! e
    have z := card_le_card (show univ ⊆ P from fun x _ => e x)
    rw [card_univ,hn,l.piv.size] at z
    nlinarith
  have select (x) : ∃ i, (i ∈ L ∧ x ∈ Z i \ Q i) ∨
      (i = o ∧ ∀ j ∈ L, x ∉ Z j \ Q j) := by
    by_cases e : ∃ j ∈ L, x ∈ Z j \ Q j
    · obtain ⟨j,h,t⟩ := e;exact ⟨j,.inl ⟨h,t⟩⟩
    push Not at e
    exact ⟨o,.inr ⟨rfl,e⟩⟩
  choose idx spec using select
  have eqi (x i) (h : i ∈ L) (t : x ∈ Z i \ Q i) : idx x = i := by
    rcases spec x with ⟨a,b⟩|⟨_,no⟩
    · by_contra ne
      exact disjoint_left.mp (p.sep a h ne)
        (mem_union_right _ (mem_sdiff.mp b).1) (mem_union_right _ (mem_sdiff.mp t).1)
    exact (no i h t).elim
  have inc (i) (h : i ∈ L) : indexSet Y idx i ⊆ Z i \ Q i := by
    intro x hx
    have e := (mem_filter.mp hx).2
    rcases spec x with ⟨_,t⟩|⟨a,_⟩
    · exact e ▸ t
    exact (ho ((e.symm.trans a) ▸ l.sub h)).elim
  have sub (i) (h : i ∈ L) : indexSet Y idx i ⊆ M.twins P := by
    intro x hx
    exact (p.tw i h x (mem_union_right _ (mem_sdiff.mp (inc i h hx)).1)).1
  have size := M.remaining_size (Y:=Y) f rfl hn rate count deficit budget
  refine ⟨Y,B,idx,⟨?_,f,rfl,l.pair⟩⟩
  refine ⟨l.piv,l.sub,count,lo,hi,size.1,size.2,out,l.size,
    budget,fun x hx i h t => eqi x i h (rem x hx i h t),?_,
    fun i h => (M.mass_mono ((inc i h).trans sdiff_subset)).trans (p.pool i h),?_,?_,?_⟩
  · intro x _ no
    rcases spec x with ⟨a,_⟩|⟨a,_⟩
    · exact (no a).elim
    rwa [a]
  · have sep : (L:Set V).PairwiseDisjoint (indexSet Y idx) := by
      intro i _ j _ ne
      exact disjoint_left.mpr fun _ e b => ne (((mem_filter.mp e).2).symm.trans (mem_filter.mp b).2)
    rw [← M.mass_sum sep]
    exact (M.mass_mono (biUnion_subset.mpr sub)).trans tw
  · intro i h y hy
    rw [M.option_mass]
    exact (qkeep i h y (inc i h hy)).le
  intro i h z hz
  refine (M.mass_mono ?_).trans (qcdf i h z hz)
  intro x hx
  obtain ⟨hx,t⟩ := mem_filter.mp hx
  rw [M.option_mass] at t
  exact mem_filter.mpr ⟨inc i h hx,t⟩

theorem global_rows (hr : 2980000 ≤ r) (hn : Fintype.card V = r^2+1)
    (rate : M.ρ*r=1) (floor : M.Hereditary) (p : Pivots M.G P r)
    (bound : (P.filter fun i => a < 1-M.mass (singles M.G P i)).card ≤ 312 ∧
      (∑ i ∈ P.filter (fun i => 1-M.mass (singles M.G P i) ≤ a), (1-M.mass (singles M.G P i))) ≤ 0.049115) :
    ∃ L Y B idx k, M.Plan P L Y B idx r k := by
  obtain ⟨nn,tot,tw⟩ := M.deficits p hn rate
  obtain ⟨H,s,lo,hi,z⟩ := M.mark P (M.twins P) (support M.G P)
    (fun i => 1-M.mass (singles M.G P i)) (card_pos.mp (by rw [p.size];omega))
    bound.1 tw
  let L := P \ H
  have sm (i) (h : i ∈ L) := And.intro (nn i (mem_sdiff.mp h).1) (z i h).1
  have light : M.Light P L r := ⟨p,sdiff_subset,sm,fun i a j b n =>
    M.light_pair floor (M.tiny hr rate) (M.sep_singles P L a b n)
      (p.rowClique _ (mem_sdiff.mp a).1) (p.rowClique _ (mem_sdiff.mp b).1) (sm i a) (sm j b)⟩
  obtain ⟨U,Z,b⟩ := M.pools light (fun i h => (z i h).2)
  have rem : ∑ i ∈ L, (1-M.mass (singles M.G P i)) ≤ 0.049115 := by
    have incl : L ⊆ P.filter (fun i => 1-M.mass (singles M.G P i) ≤ a) :=
      fun i h => mem_filter.mpr ⟨light.sub h,(sm i h).2⟩
    exact (sum_le_sum_of_subset_of_nonneg incl (fun i hi _ => nn i (mem_filter.mp hi).1)).trans bound.2
  obtain ⟨Y,B,idx,f⟩ := M.assemble hr hn rate floor light b
    ((card_sdiff_add_card_eq_card s).trans p.size) lo hi
    ((sum_le_sum_of_subset_of_nonneg light.sub fun i h _ => nn i h).trans tot) rem tw
  exact ⟨L,Y,B,idx,H.card,f⟩
#print axioms global_rows

end CaseK.Model
end
