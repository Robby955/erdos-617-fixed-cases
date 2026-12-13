module

public import Cutoff298.Supports
public import Cutoff298.CaseDBase
public import Cutoff298.CaseDBridge

@[expose] public section

open Davis617
open Finset
open scoped Classical
noncomputable section
namespace CaseD.Model
variable {V : Type*} [Fintype V] (M : Model V) {r k : ℕ} {P L Y : Finset V}

def options (P : Finset V) (i y : V) :=
  (singles M.G P i).filter fun x => ¬ touch M.G x y

omit [Fintype V] in
lemma deg_mono {A B : Finset V} (inc : A ⊆ B) (x : V) : M.deg A x ≤ M.deg B x :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg inc fun _ _ _ => by
    unfold cl; split <;> norm_num) M.pos.le

omit [Fintype V] in
lemma cross_mono {A B C D : Finset V} (ab : A ⊆ B) (cd : C ⊆ D) :
    M.cross A C ≤ M.cross B D := by
  have nn (x y : V) : 0 ≤ M.cl x y := by unfold cl;split <;> norm_num
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (sum_le_sum (s:=A) fun x _ => sum_le_sum_of_subset_of_nonneg cd
    (f:=M.cl x) (fun _ _ _ => nn _ _)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg ab fun _ _ _ => sum_nonneg fun _ _ => nn _ _

def unit (P : Finset V) (idx : V → V) (y : V) : ℝ :=
  1 / M.mass (M.options P (idx y) y)

/-- Return a pair charge with no dependence on a choice of witnesses. -/
def tariff (P : Finset V) (idx : V → V) (y z : V) :=
  M.unit P idx y*M.deg (singles M.G P (idx y)) z +
  M.unit P idx z*M.deg (singles M.G P (idx z)) y +
  g*M.unit P idx y*M.unit P idx z

/-- The one-light-support construction gives (8). If a point has no
light support, idx may be set to an index outside the pivot set. -/
theorem witness_cap (p : Pivots M.G P r) (light : L ⊆ P)
    (size : L.card + k = r)
    (away : ∀ i ∈ L, Disjoint (singles M.G P i) Y)
    (pair : ∀ i ∈ L, ∀ j ∈ L, i ≠ j →
      M.cross (singles M.G P i) (singles M.G P j) ≤ g)
    (idx : V → V) (unique : ∀ y ∈ Y, ∀ i ∈ L, touch M.G i y → idx y = i)
    (non : ∀ y ∈ Y, ∀ i ∈ L, touch M.G i y → (M.options P i y).Nonempty)
    (paid : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → M.tariff P idx y z ≤ M.cost y z)
    (I : Finset V) (s : I ⊆ Y) (ind : M.G.IsIndepSet (I:Set V)) :
    (I.card:ℝ)-rect M.cost I I/2 ≤ k := by
  let D := L.filter fun i => ∃ y ∈ I, touch M.G i y
  let F := L \ D
  have dl : D ⊆ L := filter_subset ..
  have fl : F ⊆ L := sdiff_subset
  have avoid (i) (hi : i ∈ F) (x) (hx : x ∈ I) : ¬ touch M.G i x :=
    fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨fl hi,x,hx,e⟩)
  have dis : Disjoint I F :=
    disjoint_left.mpr fun x hx hi => avoid x hi x hx (Or.inl rfl)
  have both : M.G.IsIndepSet (↑(I ∪ F):Set V) := by
    intro x hx y hy ne
    rcases mem_union.mp hx with m|m <;> rcases mem_union.mp hy with n|n
    · exact ind m n ne
    · exact fun e => avoid y n x m (Or.inr e.symm)
    · exact fun e => avoid x m y n (Or.inr e)
    · exact p.ind (light (fl m)) (light (fl n)) ne
  have hit (i) (hi : i ∈ D) : ∃ y ∈ I, touch M.G i y := (mem_filter.mp hi).2
  choose! w hw ht using hit
  have idw (i) (hi : i ∈ D) : idx (w i) = i := unique _ (s (hw i hi)) i (dl hi) (ht i hi)
  have inj : Set.InjOn w (D : Set V) := by
    intro i hi j hj h
    exact (idw i hi).symm.trans ((congrArg idx h).trans (idw j hj))
  let J := D.image w
  let A (y) := M.options P (idx y) y
  have js : J ⊆ I := image_subset_iff.mpr hw
  have spec (y) (hy : y ∈ J) : idx y ∈ D ∧ w (idx y) = y ∧ touch M.G (idx y) y := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    rw [idw i hi]
    exact ⟨hi,rfl,ht i hi⟩
  have diff (y) (hy : y ∈ J) (z) (hz : z ∈ J) (ne : y ≠ z) : idx y ≠ idx z :=
    fun h => ne ((spec y hy).2.1.symm.trans ((congrArg w h).trans (spec z hz).2.1))
  have sing (y x) (hx : x ∈ A y) : support M.G P x = {idx y} :=
    (mem_filter.mp (mem_filter.mp hx).1).2
  have untouched (y) (hy : y ∈ J) (x) (hx : x ∈ A y) (i) (hi : i ∈ F) :
      ¬ touch M.G i x := by
    intro e
    have m : i ∈ support M.G P x := mem_filter.mpr ⟨light (fl hi),e⟩
    rw [sing y x hx,mem_singleton] at m
    exact (mem_sdiff.mp hi).2 (m.symm ▸ (spec y hy).1)
  refine M.base_lists p.cap I F J A js ?_ dis both ?_ ?_ ?_ ?_ ?_ ?_
  · unfold J F
    rw [card_image_of_injOn inj,card_sdiff_add_card_eq_card dl,size]
  · intro y hy z hz ne
    apply disjoint_left.mpr
    intro x hx hz'
    exact diff y hy z hz ne (singleton_inj.mp ((sing y x hx).symm.trans (sing z x hz')))
  · intro y hy
    refine disjoint_left.mpr fun x hx h => ?_
    rcases mem_union.mp h with t|t
    · exact disjoint_left.mp (away _ (dl (spec y hy).1)) (mem_filter.mp hx).1 (s t)
    exact untouched y hy x hx x t (Or.inl rfl)
  · exact fun y hy => non y (s (js hy)) _ (dl (spec y hy).1) (spec y hy).2.2
  · exact fun y hy x hx i hi e => untouched y hy x hx i hi (Or.inr e.symm)
  · exact fun _ _ _ hx e => (mem_filter.mp hx).2 (Or.inr e)
  intro y hy z hz ne
  have up (u v : V) :
      (if u ∈ J then M.deg (A u) v / M.mass (A u) else 0) ≤
        M.unit P idx u * M.deg (singles M.G P (idx u)) v := by
    unfold unit
    rw [one_div_mul_eq_div]
    have hp : 0 ≤ M.mass (A u) := mul_nonneg M.pos.le (Nat.cast_nonneg _)
    split
    · exact div_le_div_of_nonneg_right (M.deg_mono (filter_subset ..) v) hp
    exact div_nonneg (mul_nonneg M.pos.le (sum_nonneg fun _ _ => by
      unfold cl;split <;> norm_num)) hp
  refine le_trans (add_le_add (add_le_add (up y z) (up z y)) ?_) (paid y (s hy) z (s hz) ne)
  have mp (x) : 0 ≤ M.mass (A x) := mul_nonneg M.pos.le (Nat.cast_nonneg _)
  have eq : g*M.unit P idx y*M.unit P idx z = g/(M.mass (A y)*M.mass (A z)) := by
    simp only [unit,A,div_eq_mul_inv,mul_inv];ring
  rw [eq]
  split
  · rename_i h
    have b := pair _ (dl (spec y h.1).1) _ (dl (spec z h.2).1) (diff y h.1 z h.2 ne)
    exact div_le_div_of_nonneg_right ((M.cross_mono (filter_subset ..) (filter_subset ..)).trans b)
      (mul_nonneg (mp _) (mp _))
  exact div_nonneg (by unfold g;norm_num) (mul_nonneg (mp _) (mp _))

#print axioms witness_cap
end CaseD.Model
end
