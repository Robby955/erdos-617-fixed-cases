module

public import Cutoff298.Supports
public import Cutoff298.CaseAArrive
public import Cutoff298.CaseAMark

@[expose] public section

open Davis617
open Finset
open scoped Classical
noncomputable section
namespace CaseA.Model
variable {V : Type*} (M : Model V) {T U Z : Finset V} {r : ℕ}

/-- Allocate one light row. U is mandatory, Z contains doubles still
eligible for this row. The residual distribution includes all ties. -/
theorem fill (floor : M.Hereditary) (tiny : M.ρ ≤ 1/2980000)
    (rate : M.ρ * r = 1) (clq : M.G.IsClique (T:Set V))
    (nn : 0 ≤ 1-M.mass T) (light : 1-M.mass T ≤ a)
    (tu : Disjoint T U) (tz : Disjoint T Z) (uz : Disjoint U Z)
    (early : ∀ y ∈ U, M.miss T y ≤ 0.016849) :
    ∃ Q ⊆ Z, M.mass (U ∪ Q) ≤ (1-M.mass T)/(1-0.016849-pad) ∧
      (∀ y ∈ U ∪ Q, M.miss T y ≤ 0.219812) ∧
      (∀ y ∈ Z \ Q, 0.016849 < M.miss T y) ∧
      ∀ z ∈ Set.Icc (0.016849:ℝ) 0.219812,
        M.mass ((Z \ Q).filter fun y => M.miss T y ≤ z) ≤
          (1-M.mass T)/(1-z-pad)*(z+pad) := by
  let b := (1-M.mass T)/(1-0.016849-pad)
  let n := ⌊b/M.ρ⌋₊
  have hp := M.pos
  have ab : 1-M.mass T ≤ b := by
    unfold b
    norm_num [pad]
    linarith only [nn]
  have bn := nn.trans ab
  have ok (S : Finset V) : S.card ≤ n ↔ M.mass S ≤ b := by
    rw [show n = ⌊b/M.ρ⌋₊ from rfl,Nat.le_floor_iff (div_nonneg bn hp.le),le_div_iff₀' hp]
    rfl
  have un := (ok U).mpr (M.sparse floor tiny clq light tu (by norm_num) early)
  let A := Z.filter fun y => M.miss T y ≤ 0.219812
  obtain ⟨Q,q,sz,top⟩ := Erdos617.WidthIntegral.exists_heaviest A
    (fun y => -M.miss T y) (min A.card (n-U.card)) (min_le_left ..)
  have qz : Q ⊆ Z := q.trans (filter_subset ..)
  have du := uz.mono_right qz
  have ta := disjoint_union_right.mpr ⟨tu,tz.mono_right qz⟩
  have left (y) (hy : y ∈ Z \ Q) (h : M.miss T y ≤ 0.219812) :
      (U ∪ Q).card = n ∧ (∀ x ∈ U ∪ Q, M.miss T x ≤ max 0.016849 (M.miss T y)) := by
    have ya : y ∈ A := mem_filter.mpr ⟨(mem_sdiff.mp hy).1,h⟩
    have lt := card_lt_card (show Q ⊂ A from ⟨q,fun a => (mem_sdiff.mp hy).2 (a ya)⟩)
    refine ⟨by rw [card_union_of_disjoint du];omega,?_⟩
    intro x hx
    rcases mem_union.mp hx with t|t
    · exact le_max_of_le_left (early x t)
    exact le_max_of_le_right (neg_le_neg_iff.mp (top y (mem_sdiff.mpr ⟨ya,(mem_sdiff.mp hy).2⟩) x t))
  refine ⟨Q,qz,(ok _).mp (by rw [card_union_of_disjoint du];omega),?_,?_,?_⟩
  · intro y hy
    rcases mem_union.mp hy with t|t
    · linarith [early y t]
    exact (mem_filter.mp (q t)).2
  · intro y hy
    by_contra! bad
    obtain ⟨full,all⟩ := left y hy (by linarith)
    have yz := (mem_sdiff.mp hy).1
    have fresh : y ∉ U ∪ Q := notMem_union.mpr ⟨disjoint_right.mp uz yz,(mem_sdiff.mp hy).2⟩
    have big := (ok (insert y (U ∪ Q))).mpr (M.sparse floor tiny clq light
      (disjoint_insert_right.mpr ⟨disjoint_right.mp tz yz,ta⟩)
      (show (0.016849:ℝ) ≤ 0.219812 by norm_num) (by
        intro x hx
        rcases mem_insert.mp hx with rfl|t
        · exact bad
        exact (all x t).trans (max_le le_rfl bad)))
    rw [card_insert_of_notMem fresh,full] at big
    omega
  intro z hz
  let R := (Z \ Q).filter fun y => M.miss T y ≤ z
  have z0 := hz.1
  have z1 := hz.2
  rcases R.eq_empty_or_nonempty with emp|⟨y,hy⟩
  · change M.mass R ≤ _
    rw [emp,mass,card_empty,Nat.cast_zero,mul_zero]
    exact mul_nonneg (div_nonneg nn (by unfold pad;linarith)) (by unfold pad;linarith)
  obtain ⟨h1,h2⟩ := mem_filter.mp hy
  obtain ⟨full,all⟩ := left y h1 (h2.trans z1)
  have rz : R ⊆ Z := fun _ hx => (mem_sdiff.mp (mem_filter.mp hx).1).1
  have rd : Disjoint (U ∪ Q) R := disjoint_union_left.mpr ⟨uz.mono_right rz,
    disjoint_right.mpr fun _ hx => (mem_sdiff.mp (mem_filter.mp hx).1).2⟩
  have lower : 1-M.mass T ≤ M.mass (U ∪ Q) := by
    have ct : T.card ≤ r := by
      have u := nn
      unfold mass at u
      exact_mod_cast (le_of_mul_le_mul_left (by linarith only [u,rate] :
        M.ρ*(T.card:ℝ) ≤ M.ρ*(r:ℝ)) hp)
    have x : (r-T.card:ℕ) ≤ n := by
      apply (Nat.le_floor_iff (div_nonneg bn hp.le)).mpr
      rw [le_div_iff₀' hp,Nat.cast_sub ct]
      unfold mass at ab
      linarith only [rate,ab]
    unfold mass
    rw [full]
    have t := mul_le_mul_of_nonneg_left ((Nat.cast_le (α:=ℝ)).mpr x) hp.le
    rw [Nat.cast_sub ct] at t
    linarith only [rate,t]
  have up := M.sparse floor tiny clq light
    (disjoint_union_right.mpr ⟨ta,tz.mono_right rz⟩) z1 (by
      intro x hx
      rcases mem_union.mp hx with t|t
      · exact (all x t).trans (max_le z0 h2)
      exact (mem_filter.mp t).2)
  rw [show M.mass (U ∪ Q ∪ R) = M.mass (U ∪ Q)+M.mass R by
    simp only [mass,card_union_of_disjoint rd,Nat.cast_add,mul_add]] at up
  have den : 0 < 1-z-pad := by unfold pad;linarith
  calc
    M.mass R ≤ (1-M.mass T)/(1-z-pad) - (1-M.mass T) := by linarith
    _ = (1-M.mass T)/(1-z-pad)*(z+pad) := by field_simp;ring

#print axioms fill
end CaseA.Model
end
