module

public import Cutoff298.Supports
public import Cutoff298.CaseFNumeric
public import Cutoff298.CaseFCharge
public import Cutoff298.CaseFReinsert

@[expose] public section

open Davis617
namespace CaseF
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V ι : Type*} (M : Model V)

def Model.cross (A B : Finset V) := M.ρ^2 * rect M.cl A B

lemma Model.cross_nn (A B : Finset V) : 0 ≤ M.cross A B :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    unfold Model.cl;split <;> norm_num)

lemma Model.union_phi {A B : Finset V} (dis : Disjoint A B) :
    M.phi (A ∪ B) = M.phi A + M.phi B - 2*M.cross B A := by
  have e := decomp M.cl M.clsym (show B ⊆ A ∪ B from subset_union_right)
  rw [union_sdiff_cancel_right dis] at e
  unfold Model.phi Model.mass Model.cross
  rw [card_union_of_disjoint dis,Nat.cast_add,e.1,← e.2]
  ring

lemma Model.phi_clique {A : Finset V} (clq : M.G.IsClique (A : Set V)) : M.phi A ≤ 1 := by
  have w := M.clique_W clq
  unfold Model.W at w
  unfold Model.phi
  linarith only [w,sq_nonneg (1-M.mass A)]

/-- Add cliques one by one. Edges between cliques only decrease the potential. -/
lemma Model.join (Y : Finset V) (C : ι → Finset V) (S : Finset ι)
    (sep : (S:Set ι).PairwiseDisjoint C)
    (out : ∀ i ∈ S, Disjoint (C i) Y)
    (clq : ∀ i ∈ S, M.G.IsClique (C i : Set V)) :
    M.phi (Y ∪ S.biUnion C) ≤ M.phi Y + S.card - 2*∑ i ∈ S, M.cross (C i) Y := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have sub : (S:Set ι) ⊆ ↑(insert i S) := fun _ h => mem_insert_of_mem h
    have h := ih (fun _ hx _ hy => sep (sub hx) (sub hy)) (fun j hj => out j (sub hj)) (fun j hj => clq j (sub hj))
    have d : Disjoint Y (S.biUnion C) :=
      (disjoint_biUnion_right _ _ _).mpr fun j hj => (out j (sub hj)).symm
    have u : Disjoint (Y ∪ S.biUnion C) (C i) := by
      refine disjoint_union_left.mpr ⟨(out i (mem_insert_self ..)).symm,?_⟩
      exact (disjoint_biUnion_left _ _ _).mpr fun j hj =>
        sep (sub hj) (mem_insert_self ..) fun e => hi (e ▸ hj)
    have z : M.cross (C i) (Y ∪ S.biUnion C) =
        M.cross (C i) Y + M.cross (C i) (S.biUnion C) := by
      simp only [cross,rect,sum_union d,sum_add_distrib,mul_add]
    rw [biUnion_insert,union_comm (C i),← union_assoc,M.union_phi u,z,
      card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,sum_insert hi]
    linarith only [h,M.phi_clique (clq i (mem_insert_self ..)), M.cross_nn (C i) (S.biUnion C)]

lemma majorize (L : Finset ι) (y w : ι → ℝ) {h : ℕ} (pos : 0 < h) (many : h ≤ L.card)
    (nn : ∀ i ∈ L, 0 ≤ y i) (wn : ∀ i ∈ L, 0 ≤ w i)
    {c : ℝ} (cap : ∀ i ∈ L, w i ≤ c) (tot : ∑ i ∈ L, w i ≤ h*c) :
    ∃ S ⊆ L, S.card = h ∧ (∑ i ∈ L, w i*y i) ≤ c*∑ i ∈ S, y i := by
  obtain ⟨S,sub,sz,top⟩ := Erdos617.WidthIntegral.exists_heaviest L y h many
  obtain ⟨j,hj,lo⟩ := S.exists_min_image y (card_pos.mp (sz.symm ▸ pos))
  have tail := sum_le_sum (s := L \ S) fun i hi =>
    mul_le_mul_of_nonneg_left (top i hi j hj) (wn i (mem_sdiff.mp hi).1)
  have frac := sum_le_sum (s := S) fun i hi =>
    mul_le_mul_of_nonneg_left (lo i hi) (sub_nonneg.mpr (cap i (sub hi)))
  simp only [← sum_mul,sum_sub_distrib,sub_mul,sum_const,nsmul_eq_mul,sz,← mul_sum] at frac tail
  rw [← sum_sdiff sub] at tot
  refine ⟨S,sub,sz,?_⟩
  rw [← sum_sdiff sub]
  linarith only [frac,tail,mul_le_mul_of_nonneg_right tot (nn _ (sub hj))]

variable {r k : ℕ} (color : {e : Sym2 V // ¬e.IsDiag} → Fin r)
    (j : Fin r) (hr : 2 ≤ r) (no : ¬Witness color)
    (hg : M.G = targetGraph color j) (rate : M.ρ * r = 1)
    (tiny : M.ρ ≤ 1/2980000)

include hr no hg rate tiny in
lemma lowerBound (Y : Finset V) (l : ℕ) (hl : 1 ≤ l) (z : ℝ) (ord : M.mass Y = l+z)
    (hz : z ≤ 1) {h : ℝ} (lim : (l:ℝ) ≤ 242+h) :
    (l:ℝ)-z^2+2*max z 0-E h ≤ M.phi Y := by
  have cmp := mul_le_mul tiny (pow_le_pow_left₀ (by positivity : 0 ≤ (l:ℝ)+1)
    (show (l:ℝ)+1 ≤ 243+h by linarith) 2) (sq_nonneg _) (by norm_num)
  unfold E
  linarith only [phi_lower M color j hr no hg rate Y l hl z ord hz,cmp]

include hr no hg rate tiny in
lemma bound_set {Y : Finset V} {d : ℝ} (hk : 1 ≤ k) (lim : k ≤ 242)
    (ord : M.mass Y = k+d) (hi : d ≤ 1)
    (C : ι → Finset V) (S : Finset ι) (sep : (S:Set ι).PairwiseDisjoint C)
    (out : ∀ i ∈ S, Disjoint (C i) Y)
    (clq : ∀ i ∈ S, M.G.IsClique (C i : Set V))
    (light : ∀ i ∈ S, 0 ≤ 1-M.mass (C i) ∧ 1-M.mass (C i) ≤ a) :
    2*(∑ i ∈ S, M.cross (C i) Y) ≤
      M.phi Y - k + max (d^2) ((d-S.card*a)^2) + E S.card := by
  let A := ∑ i ∈ S, (1-M.mass (C i))
  have an : 0 ≤ A := sum_nonneg fun i h => (light i h).1
  have au : A ≤ S.card*a := by
    simpa [A] using sum_le_sum (s:=S) fun i h => (light i h).2
  have dis : Disjoint Y (S.biUnion C) :=
    (disjoint_biUnion_right _ _ _).mpr fun i h => (out i h).symm
  have sz : M.mass (Y ∪ S.biUnion C) = ((k+S.card:ℕ):ℝ)+(d-A) := by
    unfold A Model.mass
    rw [card_union_of_disjoint dis,card_biUnion sep,sum_sub_distrib,sum_const,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_add,Nat.cast_sum,← mul_sum]
    unfold Model.mass at ord
    linarith
  have c := lowerBound M color j hr no hg rate tiny _ _ (by omega) _ sz
    (by linarith) (h:=S.card) (by push_cast; exact add_le_add_left (by exact_mod_cast lim) _)
  rw [Nat.cast_add] at c
  have mx : (d-A)^2 ≤ max (d^2) ((d-S.card*a)^2) := by
    rcases le_total A d with q|q
    · exact le_max_of_le_left (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    · rw [← neg_sq (d-A), ← neg_sq (d-S.card*a)]
      exact le_max_of_le_right (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  linarith only [M.join Y C S sep out clq,c,mx,le_max_right (d-A) 0]
end
end CaseF
