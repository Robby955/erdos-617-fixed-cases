module

public import Cutoff298.Supports
public import Cutoff298.CaseKParts

@[expose] public section

open Davis617
namespace CaseK.Model
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {M : Model V} {U S : Finset V} {x : V} {k : ℕ}
variable {P : Finset (Finset V)} {D : Finset V}

theorem Packing.one (p : Packing U k P D) (s : S ∈ P) (xd : x ∈ D) :
    insert x S ∉ P.erase S ∧
    Packing U k (insert (insert x S) (P.erase S)) (D.erase x) := by
  have out (T : Finset V) (ht : T ∈ P) : x ∉ T :=
    fun mem => disjoint_left.mp (p.miss _ ht) mem xd
  have fresh : insert x S ∉ P.erase S :=
    fun mem => out _ (mem_of_mem_erase mem) (mem_insert_self ..)
  have dist (T : Finset V) (ht : T ∈ P.erase S) : Disjoint (insert x S) T := by
    obtain ⟨hne,m⟩ := mem_erase.mp ht
    exact disjoint_insert_left.mpr ⟨out _ m,p.sep s m (Ne.symm hne)⟩
  refine ⟨fresh,⟨?_,?_,?_,?_,?_⟩⟩
  · rw [card_insert_of_notMem fresh,card_erase_add_one s,p.count]
  · intro T ht
    rcases mem_insert.mp ht with rfl|t
    · exact insert_nonempty ..
    · exact p.non _ (mem_of_mem_erase t)
  · intro T ht B hb n
    rcases mem_insert.mp ht with rfl|t <;> rcases mem_insert.mp hb with rfl|b
    · exact (n rfl).elim
    · exact dist _ b
    · exact (dist _ t).symm
    · exact p.sep (mem_of_mem_erase t) (mem_of_mem_erase b) n
  · intro T ht
    rcases mem_insert.mp ht with rfl|t
    · exact disjoint_insert_left.mpr ⟨by simp,(p.miss _ s).mono_right (erase_subset ..)⟩
    · exact (p.miss T (mem_of_mem_erase t)).mono_right (erase_subset ..)
  · have split : P.biUnion id = S ∪ (P.erase S).biUnion id := by
      conv => lhs; rw [← insert_erase s,biUnion_insert]
      rfl
    rw [← p.cover,split,biUnion_insert,id_eq,insert_union,insert_union,← union_insert,insert_erase xd]

lemma Packing.light (p : Packing U k P D) (hk : 1 ≤ k)
    (small : M.mass U ≤ k+0.04) : ∃ S ∈ P, M.mass S ≤ 1.04 := by
  by_contra! large
  have non : P.Nonempty := card_pos.mp (by rw [p.count];omega)
  have total := sum_lt_sum_of_nonempty non large
  have totalmass : ∑ S ∈ P, M.mass S ≤ M.mass U := by
    have sub : P.biUnion id ⊆ U := by rw [← p.cover]; exact subset_union_left
    have size := card_le_card sub
    rw [card_biUnion p.sep] at size
    unfold mass
    rw [← mul_sum,← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast size) M.pos.le
  rw [sum_const,nsmul_eq_mul,p.count] at total
  have low : (1:ℝ) ≤ k := by exact_mod_cast hk
  linarith

lemma block_insert (low : M.mass S ≤ 1.04) (out : x ∉ S) :
    M.block (insert x S) ≤ M.block S+2.17*M.ρ := by
  have pos : 0 ≤ ∑ y ∈ S, M.cl x y :=
    sum_nonneg fun y _ => by unfold cl; split <;> norm_num
  have eq : rect M.cl (insert x S) (insert x S) =
      1 + 2*(∑ i ∈ S, M.cl x i)+rect M.cl S S := by
    unfold rect
    simp only [sum_insert out,show M.cl x x = 1 by simp [cl,touch],sum_add_distrib]
    rw [show (∑ i ∈ S, M.cl i x) = ∑ i ∈ S, M.cl x i from sum_congr rfl fun i _ => M.clsym i x]
    ring
  have eqm : M.mass (insert x S) = M.mass S+M.ρ := by
    unfold mass
    rw [card_insert_of_notMem out,Nat.cast_add,Nat.cast_one];ring
  unfold block W
  rw [eq,eqm]
  linarith only [mul_nonneg (sq_nonneg M.ρ) pos,mul_le_mul_of_nonneg_left low M.pos.le,
    mul_le_mul_of_nonneg_left M.small M.pos.le,M.pos]

theorem complete (p : Packing U k P D) (hk : 1 ≤ k) (small : M.mass U ≤ k+0.04) :
    ∃ B, Packing U k B ∅ ∧
      (∑ S ∈ B, M.block S) ≤ (∑ S ∈ P, M.block S) + 2.17*M.mass D := by
  induction D using Finset.strongInductionOn generalizing P with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl|⟨x,xd⟩
    · exact ⟨P,p,by simp [mass]⟩
    obtain ⟨S,s,low⟩ := p.light hk small
    obtain ⟨fr,t⟩ := p.one s xd
    obtain ⟨B,part,cost⟩ := ih _ (erase_ssubset xd) t
    have first := block_insert low (show x ∉ S from fun h => disjoint_left.mp (p.miss _ s) h xd)
    have ms : M.mass (D.erase x) + M.ρ = M.mass D := by
      have a : ((D.erase x).card:ℝ) + 1 = D.card := by exact_mod_cast card_erase_add_one xd
      unfold mass; rw [← a]; ring
    rw [sum_insert fr] at cost
    refine ⟨B,part,?_⟩
    linarith only [cost,first,ms,add_sum_erase P M.block s]

/-- The partition lemma with symmetric nonnegative pair costs, including
reinsertion of the discarded vertices. The excess and the partition error have separate bounds. -/
theorem penalized (M : Model V) (U : Finset V) {k : ℕ} (hk : 1 ≤ k)
    (cap : ∀ I ⊆ U, M.G.IsIndepSet (I : Set V) → (I.card:ℝ) - rect M.cost I I / 2 ≤ k)
    (sz : M.mass U ≤ k+0.04) {δ : ℝ} (hd : δ ≤ 0.0625)
    (good : k-δ ≤ M.phi U - 6*M.ρ^2*rect M.cost U U) :
    ∃ P, Packing U k P ∅ ∧ (∑ S ∈ P, ((1-M.mass S)^2+M.W S)) ≤ δ := by
  have c : M.Cap U (fun _ => 0) (k+0) := by simpa [Cap] using cap
  have near : k + 2*(0:ℝ) - 0.0625 ≤ M.pot 6 4.5 U (fun _ => 0) := by
    simp only [pot,sum_const_zero,mul_zero,sub_zero,add_zero]
    linarith
  obtain ⟨J,D,p,fee⟩ := partial_partition c (fun _ => le_rfl) le_rfl (by simpa using near)
  obtain ⟨B,b,res⟩ := complete p hk sz
  refine ⟨B,b,res.trans (fee.trans ?_)⟩
  simp only [pot,sum_const_zero,mul_zero,sub_zero,add_zero]
  linarith
#print axioms penalized
end
end CaseK.Model
