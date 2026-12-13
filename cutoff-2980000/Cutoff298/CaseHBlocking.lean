module

public import Cutoff298.Supports
public import Cutoff298.CaseHJoint

@[expose] public section

open Davis617
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseH.Model
set_option maxHeartbeats 1600000
variable {V : Type*} (M : Model V) {P L Y : Finset V} {r k : ℕ}

def safe (T R : Finset V) := T \ R.biUnion (M.seen T)
lemma safe_sub (T R : Finset V) : M.safe T R ⊆ T := sdiff_subset
lemma safe_mem {T R : Finset V} {y : V} :
    y ∈ M.safe T R ↔ y ∈ T ∧ ∀ x ∈ R, ¬touch M.G x y := by
  constructor
  · intro m
    obtain ⟨u,v⟩ := mem_sdiff.mp m
    exact ⟨u,fun x hx t => v (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨u,t⟩⟩)⟩
  rintro ⟨u,v⟩
  refine mem_sdiff.mpr ⟨u,?_⟩
  intro h
  obtain ⟨x,hx,t⟩ := mem_biUnion.mp h
  exact v x hx (mem_filter.mp t).2
lemma safe_size (T R : Finset V) :
    M.mass T - ∑ x ∈ R, M.deg T x ≤ M.mass (M.safe T R) := by
  have t := M.mass_all R (M.seen T)
  simp only [M.seen_mass] at t
  exact (sub_le_sub_left t _).trans (M.mass_diff _ _)
lemma safe_one (T : Finset V) (x) : M.mass (M.safe T {x}) = M.miss T x := by
  simp only [safe,singleton_biUnion,M.missed]
lemma safe_away {T R : Finset V} {A : Finset V} (inc : A ⊆ M.safe T R)
    {x} (hx : x ∈ R) : M.deg A x = 0 := by
  unfold deg
  rw [sum_eq_zero,mul_zero]
  intro y hy
  simp [cl,(M.safe_mem.mp (inc hy)).2 x hx]
lemma pos_nonempty {T : Finset V} (pos : 0 < M.mass T) : T.Nonempty := by
  by_contra! no
  simp [no,mass] at pos
lemma mass_pos {T : Finset V} (n : T.Nonempty) : 0 < M.mass T :=
  mul_pos M.pos (by exact_mod_cast card_pos.mpr n)

variable [Fintype V]
namespace State
variable {M : Model V} (s : M.State r) (p : Profile)
    {R S L Z : Finset V} {i : V} {f : ℝ}

lemma block_one {x} (out : x ∉ s.B i) :
    ∃ D, M.mass D ≤ 0.076186 ∧ ∀ A ⊆ s.C i \ D, M.deg A x ≤ s.remaining i x := by
  let N := M.seen (s.C i) x
  have eq : M.mass N = M.deg (s.C i) x := M.seen_mass ..
  rcases le_or_gt (M.deg (s.C i) x) 0.076186 with small|large
  · refine ⟨N,eq.le.trans small,?_⟩
    intro A h
    have u : A ⊆ M.safe (s.C i) {x} := by simpa [safe] using h
    rw [M.safe_away u (mem_singleton_self _)]
    exact s.remaining_nn _ _
  have a : 0.076186-M.ρ < M.mass N := by linarith [M.pos]
  obtain ⟨D,d,t,b⟩ := M.slice _ (by linarith [s.tiny]) a
  refine ⟨D,by linarith only [b],?_⟩
  intro A h
  have u : M.seen A x ⊆ N \ D := by
    intro y hy
    obtain ⟨m,e⟩ := mem_filter.mp hy
    obtain ⟨m',n⟩ := mem_sdiff.mp (h m)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨m',e⟩,n⟩
  have v := M.mass_mono u
  rw [M.seen_mass,M.mass_sub d] at v
  unfold remaining
  rw [s.light_credit out large.le]
  refine le_trans ?_ (le_max_left ..)
  linarith only [t,v,eq,s.tiny]

lemma block_many (out : ∀ x ∈ R, x ∉ s.B i) (quota : (R.card:ℝ)*0.076186 = p.v) :
    ∃ D, M.mass D ≤ p.v ∧ ∀ A ⊆ s.C i \ D, ∀ x ∈ R, M.deg A x ≤ s.remaining i x := by
  choose! D d cap using (fun x hx => s.block_one (out x hx))
  refine ⟨R.biUnion D,(M.mass_all ..).trans ((sum_le_sum d).trans_eq ?_),?_⟩
  · rw [sum_const,nsmul_eq_mul,quota]
  intro A h x hx
  apply cap x hx
  exact h.trans (sdiff_subset_sdiff Subset.rfl (subset_biUnion_of_mem D hx))

def active (_s : M.State r) (L R : Finset V) := L.filter fun i => ∃ x ∈ R, touch M.G i x
lemma active_sub (L R) : s.active L R ⊆ L := filter_subset ..
lemma active_card
    (unique : ∀ x ∈ R, ∀ i ∈ L, ∀ j ∈ L, touch M.G i x → touch M.G j x → i = j) :
    (s.active L R).card ≤ R.card := by
  let S := s.active L R
  have e (i) (hi : i ∈ S) : ∃ x ∈ R, touch M.G i x := (mem_filter.mp hi).2
  choose! w hw hit using e
  have inj : Set.InjOn w (S:Set V) := by
    intro i hi j hj eq
    exact unique _ (hw i hi) i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      (hit i hi) (eq.symm ▸ hit j hj)
  exact (card_image_of_injOn inj).symm.le.trans (card_le_card (image_subset_iff.mpr hw))

structure Selection (R S Z : Finset V) (f : ℝ) (i : V) (A : Finset V) : Prop where
  inc : A ⊆ s.C i
  pos : 0 < M.mass A
  ratio : 1/M.mass A ≤ s.factor p S f Z i ∨ A = {i}
  charge : ∀ x ∈ R, M.deg A x/M.mass A ≤ (∑ y ∈ Z, s.wt p i y)*s.remaining i x
  contact : ∀ z ∈ Z, M.deg A z/M.mass A ≤
      force S f i*M.deg (s.C i) z + ∑ y ∈ Z, s.forward p i y z

lemma select_light (hf : 0 < f) (quota : (R.card:ℝ)*0.076186 = p.v)
    (live : Z ⊆ s.kept p) (hi : i ∈ s.L) (out : ∀ x ∈ R, x ∉ s.B i)
    (large : i ∈ S → f ≤ M.mass (M.safe (s.C i) R))
    (forced : ∀ x ∈ R, touch M.G i x → i ∈ S) :
    ∃ A, s.Selection p R S Z f i A := by
  have n := sum_nonneg (s:=Z) fun y _ => s.wt_nn p i y
  have z0 (x) : 0 ≤ (∑ y ∈ Z, s.wt p i y)*s.remaining i x :=
    mul_nonneg n (s.remaining_nn ..)
  have y0 (z) : 0 ≤ ∑ y ∈ Z, s.forward p i y z := sum_nonneg fun _ _ => s.forward_nn ..
  by_cases h : i ∈ S
  · let A := M.safe (s.C i) R
    have u := large h
    refine ⟨A,M.safe_sub ..,hf.trans_le u,Or.inl ?_,?_,?_⟩
    · unfold factor
      rw [show force S f i = 1/f by simp [force,h]]
      exact (one_div_le_one_div_of_le hf u).trans (le_add_of_nonneg_right n)
    · intro x hx
      rw [M.safe_away (show A ⊆ M.safe (s.C i) R from Subset.rfl) hx,zero_div]
      exact z0 x
    intro z _
    rw [show force S f i = 1/f by simp [force,h],one_div_mul_eq_div]
    exact (div_le_div₀ (M.deg_nn ..) (M.deg_mono (M.safe_sub ..) z) hf u).trans
      (le_add_of_nonneg_right (y0 z))
  have eq : force S f i = 0 := by simp [force,h]
  by_cases ch : ∃ y ∈ Z, touch M.G i y
  · obtain ⟨y,hy,t⟩ := ch
    have iy := s.plan.assigned.unique y (mem_sdiff.mp (live hy)).1 i hi t
    have b := s.live p hi (live hy) iy
    obtain ⟨D,d,c⟩ := s.block_many p out quota
    let A := M.options s.P i y \ D
    have inc : A ⊆ s.C i \ D := sdiff_subset_sdiff (filter_subset ..) Subset.rfl
    have sub : A ⊆ s.C i := inc.trans sdiff_subset
    have low : s.b i y-p.v ≤ M.mass A :=
      (sub_le_sub_left d _).trans (M.mass_diff _ _)
    have pos := sub_pos.mpr (p.valid.2.2.trans_le b)
    have cap : 1/M.mass A ≤ s.wt p i y := by
      simp only [wt,iy,↓reduceIte,max_eq_right b]
      exact one_div_le_one_div_of_le pos low
    have lim := cap.trans (single_le_sum (f:=s.wt p i) (fun _ _ => s.wt_nn ..) hy)
    refine ⟨A,sub,pos.trans_le low,Or.inl ?_,?_,?_⟩
    · simpa [factor,eq] using lim
    · intro x hx
      rw [← one_div_mul_eq_div]
      exact mul_le_mul lim (c A inc x hx) (M.deg_nn ..) n
    intro z hz
    rw [eq,zero_mul,zero_add]
    by_cases e : y = z
    · subst z
      have av : A ⊆ M.safe (s.C i) {y} := by
        intro x hx
        apply M.safe_mem.mpr
        exact ⟨sub hx,by
          intro v hv;rw [mem_singleton.mp hv]
          exact fun t => (mem_filter.mp (mem_sdiff.mp hx).1).2 (M.touch_sym t)⟩
      rw [M.safe_away av (mem_singleton_self _),zero_div]
      exact y0 y
    refine le_trans ?_ (single_le_sum (f:=fun u => s.forward p i u z)
      (fun _ _ => s.forward_nn ..) hy)
    simp only [forward,e,↓reduceIte]
    rw [← one_div_mul_eq_div]
    exact mul_le_mul cap (M.deg_mono sub z) (M.deg_nn ..) (s.wt_nn ..)
  refine ⟨{i},singleton_subset_iff.mpr (s.pivot hi),M.mass_pos (singleton_nonempty _),
    Or.inr rfl,?_,?_⟩
  · intro x hx
    have no : ¬touch M.G x i := fun e => h (forced _ hx (M.touch_sym e))
    rw [show M.deg {i} x = 0 by simp only [deg,sum_singleton,cl,no,↓reduceIte,mul_zero],zero_div]
    exact z0 x
  intro z hz
  have no : ¬touch M.G z i := fun e => ch ⟨z,hz,M.touch_sym e⟩
  rw [show M.deg {i} z = 0 by simp only [deg,sum_singleton,cl,no,↓reduceIte,mul_zero],zero_div,eq,zero_mul,zero_add]
  exact y0 z
end State

end CaseH.Model
end
