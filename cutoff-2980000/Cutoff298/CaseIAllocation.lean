module

public import Cutoff298.Supports
public import Cutoff298.CaseIMass

@[expose] public section

open Davis617
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseI.Model
set_option maxHeartbeats 1600000
variable {V : Type*} (M : Model V) {P L Y : Finset V} {r k : ℕ}

variable [Fintype V]
def duo (P L : Finset V) (x : V) : Prop :=
  ∃ i ∈ L, ∃ j ∈ L, i ≠ j ∧ support M.G P x = {i,j}

lemma full_pair (p : Pivots M.G P r) {x i j : V}
    (hi : i ∈ support M.G P x) (hj : j ∈ support M.G P x) (ne : i ≠ j) :
    support M.G P x = {i,j} := by
  symm
  exact eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
    (by simpa [ne] using p.ceil x)

structure Light (P L : Finset V) (r : ℕ) : Prop where
  piv : Pivots M.G P r
  sub : L ⊆ P
  size : ∀ i ∈ L, 0 ≤ 1-M.mass (singles M.G P i) ∧ 1-M.mass (singles M.G P i) ≤ a
  pair : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → M.cross (singles M.G P i) (singles M.G P j) ≤ g

/-- The optional pool is precisely the doubles with one light support.
Mandatory doubles are assigned once by a single global choice function. -/
structure Pools (P L : Finset V) (U Z : V → Finset V) : Prop where
  pool : ∀ i ∈ L, M.mass (Z i) ≤ 0.022182
  early : ∀ i ∈ L, ∀ x ∈ U i, M.miss (singles M.G P i) x ≤ 0.081987
  dis : ∀ i ∈ L, Disjoint (U i) (Z i)
  tw : ∀ i ∈ L, ∀ x ∈ U i ∪ Z i, x ∈ M.twins P ∧ i ∈ support M.G P x
  sep : (L:Set V).PairwiseDisjoint (fun i => U i ∪ Z i)
  rem : ∀ x ∈ M.twins P, (∀ i ∈ L, x ∉ U i) → ∀ i ∈ L,
      i ∈ support M.G P x → x ∈ Z i

lemma pools {H : Finset V} (h : M.Light P (P \ H) r)
    (limit : ∀ i ∈ P \ H, M.mass (incoming (M.twins P) (support M.G P) H i) ≤ 0.022182) :
    ∃ U Z, M.Pools P (P \ H) U Z := by
  let L := P \ H
  let Z := incoming (M.twins P) (support M.G P) H
  have pick (x : V) : ∃ i, M.duo P L x →
      i ∈ L ∧ i ∈ support M.G P x ∧ M.miss (singles M.G P i) x ≤ 0.081987 := by
    by_cases d : M.duo P L x
    · obtain ⟨i,hi,j,hj,ne,e⟩ := d
      rcases M.double_light h.piv (h.sub hi) (h.sub hj) ne e (h.pair i hi j hj ne) with u|u
      · exact ⟨i,fun _ => ⟨hi,by simp [e],u.le⟩⟩
      exact ⟨j,fun _ => ⟨hj,by simp [e],u.le⟩⟩
    exact ⟨x,fun q => (d q).elim⟩
  choose f good using pick
  let U (i : V) := univ.filter fun x => M.duo P L x ∧ f x = i
  have left (x i) (hx : x ∈ U i) : M.duo P L x ∧ f x = i ∧ i ∈ support M.G P x ∧
      M.miss (singles M.G P i) x ≤ 0.081987 := by
    obtain ⟨_,d,e⟩ := mem_filter.mp hx
    exact ⟨d,e,e ▸ (good x d).2⟩
  have only (i x) (hx : x ∈ Z i) (j) (hj : j ∈ L) (m : j ∈ support M.G P x) : j = i :=
    (mem_insert.mp ((mem_filter.mp hx).2.2 m)).resolve_right (mem_sdiff.mp hj).2
  have excl (i j) (x) (hx : x ∈ U i) (hz : x ∈ Z j) : False := by
    obtain ⟨u,hu,v,hv,ne,e⟩ := (left x i hx).1
    exact ne ((only j x hz u hu (by simp [e])).trans (only j x hz v hv (by simp [e])).symm)
  refine ⟨U,Z,limit,fun i _ x hx => (left x i hx).2.2.2,
    fun i _ => disjoint_left.mpr (excl i i),?_,?_,?_⟩
  · intro i _ x hx
    rcases mem_union.mp hx with t|t
    · obtain ⟨⟨u,_,v,_,ne,e⟩,_,m,_⟩ := left x i t
      exact ⟨mem_filter.mpr ⟨mem_univ _,by simp [e,ne]⟩,m⟩
    exact ⟨(mem_filter.mp t).1,(mem_filter.mp t).2.1⟩
  · intro i hi j _ ne
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with u|u <;> rcases mem_union.mp hy with v|v
    · exact ne ((left x i u).2.1.symm.trans (left x j v).2.1)
    · exact excl i j x u v
    · exact excl j i x v u
    exact ne (only j x v i hi (mem_filter.mp u).2.1)
  intro x tx none i hi m
  refine mem_filter.mpr ⟨tx,m,?_⟩
  intro j hj
  by_cases jh : j ∈ H
  · exact mem_insert_of_mem jh
  by_cases e : i = j
  · simp [e]
  have d : M.duo P L x :=
    ⟨i,hi,j,mem_sdiff.mpr ⟨(mem_filter.mp hj).1,jh⟩,e,M.full_pair h.piv m hj e⟩
  exact (none (f x) (good x d).1 (mem_filter.mpr ⟨mem_univ _,d,rfl⟩)).elim

structure Fixed (P L : Finset V) (B : V → Finset V) : Prop where
  sub : ∀ i ∈ L, singles M.G P i ⊆ B i
  sep : (L:Set V).PairwiseDisjoint B
  supp : ∀ i ∈ L, ∀ x ∈ B i, i ∈ support M.G P x
  bound : ∀ i ∈ L, M.mass (B i) ≤ M.mass (singles M.G P i) +
    (1-M.mass (singles M.G P i))/(1-0.081987-pad)
  miss : ∀ i ∈ L, ∀ x ∈ B i, M.miss (B i) x < 0.238182

lemma other_single (i : V) {x : V} (m : x ∈ singles M.G P i) :
    x ∉ M.twins P := by simp [twins,(mem_filter.mp m).2]

omit [Fintype V] in
lemma small_miss {A B : Finset V} (clq : M.G.IsClique (A:Set V))
    (dis : Disjoint A B) (light : 1-M.mass A ≤ a)
    (bound : M.mass B ≤ (1-M.mass A)/(1-0.081987-pad))
    (good : ∀ x ∈ B, M.miss A x ≤ 0.234652) :
    ∀ x ∈ A ∪ B, M.miss (A ∪ B) x < 0.238182 := by
  intro x hx
  have h : M.miss A x ≤ 0.234652 := by
    rcases mem_union.mp hx with t|t
    · rw [M.miss_sum,sum_eq_zero]
      · norm_num
      intro y hy
      have a : touch M.G x y := or_iff_not_imp_left.mpr (clq t hy)
      simp [cl,a]
    exact good x t
  have u := M.deg_mono (show A ⊆ A ∪ B from subset_union_left) x
  unfold miss at h ⊢
  rw [M.mass_add dis]
  norm_num [pad,div_eq_mul_inv] at bound
  unfold a at light
  linarith only [light,bound,h,u]

end CaseI.Model
end
