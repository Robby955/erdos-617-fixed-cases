module

public import Cutoff298.Supports
public import Cutoff298.CaseDBlocking

@[expose] public section

open Davis617
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseD.Model
set_option maxHeartbeats 1600000
variable {V : Type*} (M : Model V) {P L Y : Finset V} {r k : ℕ}
variable [Fintype V]
namespace State
variable {M : Model V} (s : M.State r)

variable (p : Profile) {R S Z L : Finset V} {f : ℝ}

lemma pivot_cross {i j : V} (hi : i ∈ s.L) (ne : i ≠ j) {A : Finset V} (sub : A ⊆ s.C j) :
    M.cross {i} A = 0 := by
  have no (x) (hx : x ∈ A) : ¬touch M.G i x := by
    intro t
    have h : i ∈ support M.G s.P x := mem_filter.mpr ⟨s.plan.assigned.light hi,t⟩
    rw [(mem_filter.mp (sub hx)).2,mem_singleton] at h
    exact ne h
  unfold cross rect
  rw [sum_singleton,sum_eq_zero (fun x hx => by simp [cl,no x hx]),mul_zero]

lemma pair_ineq (hf : 0 < f) {A : V → Finset V} {i j : V}
    (hi : i ∈ s.L) (hj : j ∈ s.L) (ne : i ≠ j)
    (u : s.Selection p R S Z f i (A i)) (v : s.Selection p R S Z f j (A j)) :
    M.edges.joint A i j ≤ g*s.factor p S f Z i*s.factor p S f Z j := by
  refine (M.joint_bound A i j ne).trans ?_
  have gn : 0 ≤ g := by norm_num [g]
  have n := mul_nonneg (mul_nonneg gn (s.factor_nn p S f Z hf i)) (s.factor_nn p S f Z hf j)
  rcases u.ratio with a|a
  · rcases v.ratio with b|b
    · have d := (M.cross_mono u.inc v.inc).trans (s.plan.pair i hi j hj ne)
      calc
        _ = M.cross (A i) (A j) * (1/M.mass (A i)) * (1/M.mass (A j)) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul d a (by have := u.pos;positivity) gn)
          b (by have := v.pos;positivity) (mul_nonneg gn (s.factor_nn p S f Z hf i))
    rw [M.cross_sym,b,s.pivot_cross hj ne.symm u.inc,zero_div]
    exact n
  rw [a,s.pivot_cross hi ne v.inc,zero_div]
  exact n

lemma unary_ineq {i : V} {A : Finset V} (dis : Disjoint R Z) (u : s.Selection p R S Z f i A) :
    ave A (fun x => ∑ y ∈ R ∪ Z, M.edges.cost x y) ≤ s.unary p R S f Z i := by
  have b := sum_le_sum (s:=R) fun y hy => (M.edge_avg A y).trans (u.charge y hy)
  have c := sum_le_sum (s:=Z) fun y hy => (M.edge_avg A y).trans (u.contact y hy)
  rw [← mul_sum] at b
  rw [ave_sum A (R ∪ Z) (fun y x => M.edges.cost x y),sum_union dis]
  unfold unary priceSum
  exact (add_le_add b c).trans_eq (add_comm ..)

lemma bill_eq (Z : Finset V) :
    (s.costed p).bill (s.debit p R S f) Z =
    (∑ y ∈ Z, s.debit p R S f y) + rect M.edges.cost Z Z/2 +
      rect (s.direct p) Z Z + rect (s.paired p) Z Z/2 := by
  have eq : rect (s.costed p).cost Z Z =
      rect M.edges.cost Z Z + (rect (s.direct p) Z Z + rect (s.direct p) Z Z +
        rect (s.paired p) Z Z) := by
    change rect (fun y z => M.edges.cost y z + (s.direct p y z + s.direct p z y + s.paired p y z)) Z Z = _
    simp only [rect,sum_add_distrib]
    rw [sum_comm (s:=Z) (t:=Z) (f:=fun y z => s.direct p z y)]
  rw [bill,eq];ring

omit [Fintype V] in
lemma fixed_edges (ind : M.G.IsIndepSet (R:Set V)) (dis : Disjoint R Z)
    (avoid : ∀ z ∈ Z, ∀ x ∈ R, ¬touch M.G x z) :
    rect M.edges.cost (R ∪ Z) (R ∪ Z) = rect M.edges.cost Z Z := by
  have a : rect M.edges.cost R Z = 0 := by
    refine sum_eq_zero fun x hx => sum_eq_zero fun z hz => ?_
    have no : ¬M.G.Adj x z := fun e => avoid z hz x hx (Or.inr e)
    simp [edges,no]
  have k := decomp M.edges.cost M.edges.sym (show R ⊆ Z ∪ R from subset_union_right)
  rw [union_sdiff_cancel_right dis.symm,union_comm Z R] at k
  linarith only [a,k.1,k.2,M.edge_zero ind]

lemma conditional (hf : 0 < f) (sub : L ⊆ s.L) (sl : S ⊆ L)
    (ind : M.G.IsIndepSet (R:Set V)) (dis : Disjoint R Z)
    (avoid : ∀ z ∈ Z, ∀ x ∈ R, ¬touch M.G x z) {A : V → Finset V}
    (sel : ∀ i ∈ L, s.Selection p R S Z f i (A i)) :
    rect M.edges.cost (R ∪ Z) (R ∪ Z)/2 +
    (∑ i ∈ L, ave (A i) (fun x => ∑ y ∈ R ∪ Z, M.edges.cost x y)) +
    rect (M.edges.joint A) L L/2 ≤ (s.costed p).bill (s.debit p R S f) Z + forcedCost S f := by
  have u := sum_le_sum (s:=L) fun i hi => s.unary_ineq p dis (sel i hi)
  have b := s.unary_bound p R S f sl sub hf Z
  have c := s.joint_total p S f Z sl sub hf A fun i hi j hj ne =>
    s.pair_ineq p hf (sub hi) (sub hj) ne (sel i hi) (sel j hj)
  rw [s.bill_eq, fixed_edges ind dis avoid]
  linarith only [u,b,c]

/-- Heavy candidates for an extension. -/
def candidates (R : Finset V) (j : Finset V) := M.safe (s.H j) R \ s.drop p

lemma cand_mass (R : Finset V) (j : Finset V) :
    M.mass (M.safe (s.H j) R)-p.D ≤ M.mass (s.candidates p R j) :=
  (sub_le_sub_left (s.discard p) _).trans (M.mass_diff _ _)

/-- The two lists are disjoint before filtering. Discarded vertices therefore
reduce their combined mass by at most the one global discard allowance. -/
lemma candidate_pair (R : Finset V) {i j} (hi : i ∈ s.J) (hj : j ∈ s.J) (ne : i ≠ j) :
    M.mass (M.safe (s.H i) R) + M.mass (M.safe (s.H j) R) - p.D ≤
      M.mass (s.candidates p R i) + M.mass (s.candidates p R j) := by
  have sep := (s.rows.sep hi hj ne).mono (M.safe_sub (s.H i) R) (M.safe_sub (s.H j) R)
  rw [← M.mass_add sep]
  refine (sub_le_sub_left (s.discard p) _).trans ((M.mass_diff _ _).trans ?_)
  rw [union_sdiff_distrib]
  exact M.mass_union ..

/-- Apply the two-stage choice lemma to lists built from the retained points,
the actual prescribed vertices, and the required rows. -/
theorem deny {J : Finset (Finset V)}
    (sub : L ⊆ s.L) (js : J ⊆ s.J) (ind : M.G.IsIndepSet (R:Set V))
    (sz : R.card+J.card+L.card = r+1)
    (outside : ∀ i ∈ L, ∀ x ∈ R, x ∉ s.B i)
    (quota : (R.card:ℝ)*0.078203 = p.v)
    (hf : 0 < f) (large : ∀ i ∈ s.active L R, f ≤ M.mass (M.safe (s.C i) R))
    {D E : ℝ} (lo : 0 < D) (hi : D ≤ E)
    (each : ∀ j ∈ J, D ≤ M.mass (s.candidates p R j))
    (other : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      D + E ≤ M.mass (s.candidates p R i) + M.mass (s.candidates p R j))
    (budget : (0.007991+p.O+(1-p.Q/36)*s.gap)/(D*E)+s.singleBound p R (s.active L R) f/D+
      forcedCost (s.active L R) f < 1) : False := by
  let A := s.candidates p R
  have inc (j) (_ : j ∈ J) : A j ⊆ s.H j := sdiff_subset.trans (M.safe_sub ..)
  have live : J.biUnion A ⊆ s.kept p := by
    intro x hx
    obtain ⟨j,hj,t⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨s.subY (js hj) (inc j hj t),(mem_sdiff.mp t).2⟩
  refine (s.costed p).extend J A (s.debit p R (s.active L R) f)
    s.plan.assigned.p.cap (s.debit_nn p R _ f hf)
    (s.restricted js inc) lo hi each other (s.debit_bound p R _ f hf live)
    (s.between_all p js inc live) budget ?_
  intro Z z c _
  have avoid (y) (hy : y ∈ Z) (x) (hx : x ∈ R) : ¬touch M.G x y := by
    obtain ⟨j,_,t⟩ := mem_biUnion.mp (z hy)
    exact (M.safe_mem.mp (mem_sdiff.mp t).1).2 x hx
  have dis : Disjoint R Z :=
    disjoint_left.mpr fun x hx t => avoid x t x hx (Or.inl rfl)
  have pick (i) (m : i ∈ L) :=
    s.select_light p hf quota (z.trans live) (sub m) (outside i m) (large i)
      (fun x hx tt => mem_filter.mpr ⟨m,x,hx,tt⟩)
  choose! B sel using pick
  refine ⟨R ∪ Z,L,B,by rw [card_union_of_disjoint dis,c,sz],?_,?_,
    fun i m => M.pos_nonempty (sel i m).pos,?_⟩
  · exact fun i a j b ne => (M.sep_singles s.P L a b ne).mono (sel i a).inc (sel j b).inc
  · intro i m
    refine disjoint_union_right.mpr ⟨?_,?_⟩
    · exact disjoint_right.mpr fun x hx h =>
        outside i m x hx (s.plan.fixed.sub i (sub m) ((sel i m).inc h))
    exact (s.plan.assigned.out i (sub m)).mono (sel i m).inc ((z.trans live).trans sdiff_subset)
  exact s.conditional p hf sub (s.active_sub ..) ind dis avoid sel
#print axioms deny

end State

end CaseD.Model
end
