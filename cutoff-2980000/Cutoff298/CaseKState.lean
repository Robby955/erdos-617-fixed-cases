module

public import Cutoff298.Supports
public import Cutoff298.CaseKGlobalRows

@[expose] public section

open Davis617
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseK.Model
set_option maxHeartbeats 1600000
variable {V : Type*} (M : Model V) {P L Y : Finset V} {r k : ℕ}

variable [Fintype V]

structure State (r : ℕ) where
  P : Finset V
  L : Finset V
  Y : Finset V
  B : V → Finset V
  idx : V → V
  J : Finset (Finset V)
  H : Finset V → Finset V
  hr : 2980000 ≤ r
  hn : Fintype.card V = r^2+1
  rate : M.ρ*r=1
  floor : M.Hereditary
  plan : M.Plan P L Y B idx r J.card
  rows : Rows Y J H
  cheap : (∑ i ∈ J, M.W (H i)) ≤ 2*0.027694
  move : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x ∈ H i, M.miss (H i) x ≤ M.miss (H j) x
  beta : -0.04167 ≤ M.phi Y-J.card
  top : M.phi Y-J.card ≤ 0.024547
  bud : ∀ S ⊆ L, (S.card = 1 → (∑ i ∈ S, M.cross (singles M.G P i) Y) ≤ 0.033295 - (0.024547-(M.phi Y-J.card))/2) ∧
              (S.card = 2 → (∑ i ∈ S, M.cross (singles M.G P i) Y) ≤ 0.033485 - (0.024547-(M.phi Y-J.card))/2) ∧
              (S.card = 29 → (∑ i ∈ S, M.cross (singles M.G P i) Y) ≤ 0.040393 - (0.024547-(M.phi Y-J.card))/2)

theorem get_state (color : {e : Sym2 V // ¬e.IsDiag} → Fin r)
    (hr : 2980000 ≤ r) (hn : Fintype.card V = r^2+1) (no : ¬Witness color)
    (j : Fin r) (P : Finset V) (p : Pivots (targetGraph color j) P r)
    (bound : (P.filter fun i => a < 1-(1/(r:ℝ))*(singles (targetGraph color j) P i).card).card ≤ 312 ∧
      (∑ i ∈ P.filter (fun i => 1-(1/(r:ℝ))*(singles (targetGraph color j) P i).card ≤ a), (1-(1/(r:ℝ))*(singles (targetGraph color j) P i).card)) ≤ 0.049115) :
    ∃ M : Model V, Nonempty (M.State r) := by
  have u : (2980000:ℝ) ≤ r := by exact_mod_cast hr
  have pos : (0:ℝ) < r := by linarith
  let M : Model V := ⟨targetGraph color j, 1/r,by positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith),
    fun _ _ => 0,fun _ _ => rfl, fun _ _ => le_rfl,fun _ => rfl⟩
  have rate : M.ρ*r=1 := one_div_mul_cancel pos.ne'
  have floor : M.Hereditary := hereditary M color j (by omega) no rfl rate
  obtain ⟨L,Y,B,idx,k,a⟩ := M.global_rows hr hn rate floor p bound
  obtain ⟨_,beta,top,bud,A,part,cheap⟩ := M.recover color j hr no rfl rate a.assigned
  obtain ⟨H,rows,c,m⟩ := M.minimize part cheap
  have eq := part.count
  subst k
  exact ⟨M,⟨⟨P,L,Y,B,idx,A,H,hr,hn,rate,floor,a,rows,c,m,beta,top,bud⟩⟩⟩

namespace State
variable {M : Model V} (s : M.State r)
/-- The same potential occurs in both the contact and the crossing bounds. -/
def gap := (0.024547-(M.phi s.Y-s.J.card))/2
lemma gap_nn : 0 ≤ s.gap := by unfold gap; linarith only [s.top]
lemma gap_le : s.gap ≤ 0.033295 := by unfold gap; linarith only [s.beta]

abbrev C := singles M.G s.P
abbrev U := s.L.disjSum s.J
abbrev row : V ⊕ Finset V → Finset V := Sum.elim s.B s.H

lemma count : s.L.card+s.J.card=r := s.plan.assigned.count
lemma many : 29 ≤ s.L.card := by
  have := s.count;have := s.hr;have := s.plan.assigned.high;omega
include s in
lemma tiny : M.ρ ≤ 1/2980000 := M.tiny s.hr s.rate
lemma lower (i) (hi : i ∈ s.L) : 1-a ≤ M.mass (s.C i) := by
  linarith only [(s.plan.assigned.small i hi).2]
lemma subY {j} (hj : j ∈ s.J) : s.H j ⊆ s.Y := by
  rw [← s.rows.cover];exact subset_biUnion_of_mem s.H hj
lemma hsize (j) (hj : j ∈ s.J) : 1-0.059804 ≤ M.mass (s.H j) :=
  (M.row_bounds s.floor s.tiny s.rows s.plan.assigned.lo s.cheap j hj).2.2.1
lemma outY {i} (hi : i ∈ s.L) : Disjoint (s.B i) s.Y := by
  rw [s.plan.partition]
  exact disjoint_left.mpr fun x h t => (mem_sdiff.mp t).2 (mem_biUnion.mpr ⟨i,hi,h⟩)
lemma pivot {i} (hi : i ∈ s.L) : i ∈ s.C i :=
  mem_filter.mpr ⟨mem_univ _,support_pivot s.plan.assigned.p.ind (s.plan.assigned.light hi)⟩
lemma sep : (s.U:Set (V ⊕ Finset V)).PairwiseDisjoint s.row := by
  intro i hi j hj ne
  cases i <;> cases j
  · exact s.plan.fixed.sep (inl_mem_disjSum.mp hi) (inl_mem_disjSum.mp hj) (fun h => ne (congrArg _ h))
  · exact (s.outY (inl_mem_disjSum.mp hi)).mono_right (s.subY (inr_mem_disjSum.mp hj))
  · exact ((s.outY (inl_mem_disjSum.mp hj)).mono_right (s.subY (inr_mem_disjSum.mp hi))).symm
  exact s.rows.sep (inr_mem_disjSum.mp hi) (inr_mem_disjSum.mp hj) (fun h => ne (congrArg _ h))
lemma cover : s.U.biUnion s.row = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases h : x ∈ s.L.biUnion s.B
  · obtain ⟨i,hi,m⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨.inl i,inl_mem_disjSum.mpr hi,m⟩
  have y : x ∈ s.Y := by rw [s.plan.partition];exact mem_sdiff.mpr ⟨mem_univ _,h⟩
  rw [← s.rows.cover] at y
  obtain ⟨j,hj,m⟩ := mem_biUnion.mp y
  exact mem_biUnion.mpr ⟨.inr j,inr_mem_disjSum.mpr hj,m⟩

def arrive (i : V ⊕ Finset V) := univ.filter fun x =>
  x ∉ s.row i ∧ Sum.elim (fun t => 0.062827 ≤ M.deg (s.C t) x) (fun j => 0.330236 ≤ M.deg (s.H j) x) i
def price (i : V ⊕ Finset V) (x : V) :=
  Sum.elim (fun t => M.deg (s.C t) x-0.031586) (fun j => M.deg (s.H j) x-0.095325) i
def credit (i : V ⊕ Finset V) (x : V) := if x ∈ s.arrive i then s.price i x else 0
def F (x : V) := ∑ i ∈ s.U, s.credit i x

lemma outside (i) : Disjoint (s.row i) (s.arrive i) :=
  disjoint_right.mpr fun _ h => (mem_filter.mp h).2.1
lemma good (i) (x) (hx : x ∈ s.arrive i) : 0 ≤ s.price i x := by
  have h := (mem_filter.mp hx).2.2
  cases i <;> simp only [price,Sum.elim_inl,Sum.elim_inr] at * <;> linarith
lemma credit_nn (i x) : 0 ≤ s.credit i x := by
  unfold credit; split;exact s.good _ _ ‹_›;exact le_rfl
lemma credit_le {i} (hi : i ∈ s.U) (x) : s.credit i x ≤ s.F x :=
  single_le_sum (fun j _ => s.credit_nn j x) hi
lemma light_sum (x) : (∑ i ∈ s.L, s.credit (.inl i) x) ≤ s.F x := by
  unfold F U; rw [sum_disjSum]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => s.credit_nn _ _)
lemma light_credit {i x} (out : x ∉ s.B i) (h : 0.062827 ≤ M.deg (s.C i) x) :
    s.credit (.inl i) x = M.deg (s.C i) x-0.031586 := by
  have q : x ∈ s.arrive (.inl i) := mem_filter.mpr ⟨mem_univ _,out,h⟩
  simp [credit,q,price]
lemma heavy_credit {j x} (out : x ∉ s.H j) (h : 0.330236 ≤ M.deg (s.H j) x) :
    s.credit (.inr j) x = M.deg (s.H j) x-0.095325 := by
  have q : x ∈ s.arrive (.inr j) := mem_filter.mpr ⟨mem_univ _,out,h⟩
  simp [credit,q,price]

theorem close (closed : ∀ i ∈ s.U, ∀ x ∈ s.row i, ∀ y ∈ s.row i, x ≠ y →
    M.miss (s.row i) x > s.F x → M.miss (s.row i) y > s.F y → M.G.Adj x y) : False := by
  refine M.finish s.U s.row s.arrive s.price s.hn s.rate
    (by rw [U,card_disjSum,s.count]) s.cover s.sep (fun i _ => s.outside i)
    s.floor (fun i _ => s.good i) ?_ closed
  intro i hi x _
  cases i with
  | inl i =>
    have h := inl_mem_disjSum.mp hi
    exact M.light_price s.floor s.tiny (s.plan.assigned.p.rowClique _ (s.plan.assigned.light h))
      (s.plan.assigned.small i h).2 (s.plan.fixed.sub _ h) (s.plan.fixed.bound _ h)
      (s.outside (.inl i)) (fun y hy => (mem_filter.mp hy).2.2) x
  | inr j =>
    have h := inr_mem_disjSum.mp hi
    have b := M.row_bounds s.floor s.tiny s.rows s.plan.assigned.lo s.cheap j h
    have t := M.heavy_arrival s.floor s.tiny (s.outside (.inr j))
      (fun y hy => (mem_filter.mp hy).2.2) b.1 b.2.1
    change M.deg (s.H j) x-0.095325 + (M.mass (s.H j)-M.deg (s.H j) x) + _ ≤ _
    change (M.mass (s.H j)-1)+_+_ ≤ _ at t
    linarith
end State
#print axioms get_state
#print axioms State.close

end CaseK.Model
end
