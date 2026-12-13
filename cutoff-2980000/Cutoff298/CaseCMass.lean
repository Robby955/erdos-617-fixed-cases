module

public import Cutoff298.Supports
public import Cutoff298.CaseCDouble
public import Cutoff298.CaseCFill
public import Cutoff298.CaseCMove
public import Cutoff298.CaseCExtend

@[expose] public section

open Davis617
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseC.Model
set_option maxHeartbeats 1600000
variable {V : Type*} (M : Model V) {P L Y : Finset V} {r k : ℕ}

lemma mass_nn (A : Finset V) : 0 ≤ M.mass A := mul_nonneg M.pos.le (Nat.cast_nonneg _)
lemma mass_add {A B : Finset V} (d : Disjoint A B) :
    M.mass (A ∪ B) = M.mass A + M.mass B := by
  simp only [mass,card_union_of_disjoint d,Nat.cast_add,mul_add]
lemma mass_sum {ι : Type*} {S : Finset ι} {C : ι → Finset V}
    (d : (S : Set ι).PairwiseDisjoint C) :
    M.mass (S.biUnion C) = ∑ i ∈ S, M.mass (C i) := by
  simp only [mass,card_biUnion d,Nat.cast_sum,mul_sum]
lemma mass_sub {A B : Finset V} (s : B ⊆ A) :
    M.mass (A \ B) = M.mass A - M.mass B := by
  rw [mass,card_sdiff_of_subset s,Nat.cast_sub (card_le_card s),mul_sub];rfl
lemma mass_diff (A B : Finset V) :
    M.mass A - M.mass B ≤ M.mass (A \ B) := by
  have t := M.mass_mono (show A ∩ B ⊆ B from inter_subset_right)
  rw [← sdiff_inter_self_left, M.mass_sub inter_subset_left]
  linarith
lemma mass_union (A B : Finset V) : M.mass (A ∪ B) ≤ M.mass A + M.mass B := by
  unfold mass
  rw [← mul_add,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_union_le ..)) M.pos.le
lemma mass_all {ι : Type*} (S : Finset ι) (C : ι → Finset V) :
    M.mass (S.biUnion C) ≤ ∑ i ∈ S, M.mass (C i) := by
  unfold mass
  rw [← mul_sum,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le) M.pos.le
lemma deg_nn (A : Finset V) (x : V) : 0 ≤ M.deg A x :=
  mul_nonneg M.pos.le (sum_nonneg fun _ _ => by unfold cl;split <;> norm_num)
def seen (A : Finset V) (x : V) := A.filter fun y => touch M.G x y
lemma seen_mass (A : Finset V) (x : V) : M.mass (M.seen A x) = M.deg A x := by
  unfold mass seen deg cl
  rw [sum_boole]
lemma missed (A : Finset V) (x : V) :
    M.mass (A \ M.seen A x) = M.miss A x := by
  rw [M.mass_sub (show M.seen A x ⊆ A from filter_subset ..),M.seen_mass];rfl
lemma deg_le_mass (A : Finset V) (x : V) : M.deg A x ≤ M.mass A := by
  rw [← M.seen_mass];exact M.mass_mono (filter_subset ..)
lemma cross_deg (A B : Finset V) : M.ρ*(∑ y ∈ B, M.deg A y) = M.cross A B := by
  simp only [deg,cross,rect,← mul_sum,sq,mul_assoc]
  rw [sum_comm (s:=B) (t:=A)]
  congr 2
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => M.clsym _ _
lemma touch_sym {x y : V} (a : touch M.G x y) : touch M.G y x :=
  a.elim (fun h => .inl h.symm) (fun h => .inr h.symm)
lemma cross_sym (A B : Finset V) : M.cross A B = M.cross B A := by
  unfold cross rect;rw [sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => M.clsym _ _
lemma tiny (hr : 2980000 ≤ r) (rate : M.ρ*r=1) : M.ρ ≤ 1/2980000 := by
  have cmp : (2980000:ℝ) ≤ r := by exact_mod_cast hr
  linarith only [rate,mul_le_mul_of_nonneg_left cmp M.pos.le]

variable [Fintype V]

lemma sep_singles (P L : Finset V) : (L:Set V).PairwiseDisjoint (singles M.G P) := by
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ hx hy =>
    ne (singleton_inj.mp (((mem_filter.mp hx).2).symm.trans (mem_filter.mp hy).2))

lemma totalmass (hn : Fintype.card V = r^2+1) (rate : M.ρ*r=1) :
    M.mass univ = (r:ℝ)+M.ρ := by
  simp only [mass,card_univ,hn,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  linarith only [congrArg (fun t => t*(r:ℝ)) rate]

def twins (P : Finset V) := univ.filter fun x => (support M.G P x).card = 2

lemma deficits (p : Pivots M.G P r) (hn : Fintype.card V = r^2+1) (rate : M.ρ*r=1) :
    (∀ i ∈ P, 0 ≤ 1-M.mass (singles M.G P i)) ∧
    (∑ i ∈ P, (1-M.mass (singles M.G P i))) ≤ 1-M.ρ ∧ M.mass (M.twins P) ≤ 1 := by
  have bound (A : Finset V) (h : A.card ≤ r) : M.mass A ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) M.pos.le).trans rate.le
  have up : M.mass (M.twins P) ≤ 1 := bound _ p.doubles
  refine ⟨fun i hi => sub_nonneg.mpr (bound _ (p.cl _ (p.rowClique i hi))),?_,up⟩
  have sub : univ ⊆ P.biUnion (singles M.G P) ∪ M.twins P := by
    intro x _
    by_cases e : (support M.G P x).card = 2
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (support M.G P x).card = 1 by
      have := p.ceil x;have := p.floor x;omega)
    have ip : i ∈ P := (mem_filter.mp (show i ∈ support M.G P x by simp [hi])).1
    exact mem_union_left _ (mem_biUnion.mpr ⟨i,ip,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  have t := (M.mass_mono sub).trans (M.mass_union ..)
  rw [M.totalmass hn rate,M.mass_sum (M.sep_singles ..)] at t
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,p.size]
  linarith

end CaseC.Model
end
