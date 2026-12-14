module
public import New617.DeficitGap

@[expose] public section
noncomputable section
open scoped Classical
open Finset Davis617 CaseA
namespace Row617.Exchange

section
variable {V : Type*} {G : SimpleGraph V} {C B M : Finset V} {r D p H K A : ℕ}

private lemma rect_le_holes (bound : ∀ x ∈ M, (holes G C x).card ≤ H) :
    rect (gap G) C M ≤ (H:ℝ) * M.card := by
  unfold rect
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ M, (H:ℝ) := by
      apply sum_le_sum
      intro x hx
      rw [gap_sum]
      exact_mod_cast bound x hx
    _ = _ := by simp [mul_comm]

/-- A (K+1)-set of outsiders missing at most H points per column
would contradict the floor on its union with C. -/
private lemma bound_extras (low : Floor G r) (cl : G.IsClique (C:Set V))
    (wide : r ≤ C.card+D) (dis : Disjoint C M)
    (marks : ∀ x ∈ M, (holes G C x).card ≤ H)
    (cap : 2*(r-1)*(K+1) > 2*(r-1)*D + 2*H*(K+1)+(K+1)*K)
    (pos : 1 ≤ r) : M.card ≤ K := by
  by_contra! many
  obtain ⟨S, sub, size⟩ := exists_subset_card_eq (s := M) (n := K+1) many
  have sep := dis.mono_right sub
  have lower := low (C ∪ S)
  rw [gap_union sep, gap_clique cl, card_union_of_disjoint sep] at lower
  have across := rect_le_holes (G := G) (C := C) (M := S) (fun x hx => marks x (sub hx))
  have inside := within G S
  rw [size] at lower across inside
  push_cast at lower across inside
  have top := (Nat.cast_lt (α := ℝ)).mpr cap
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub pos, Nat.cast_one, Nat.cast_ofNat] at top
  have pad := mul_le_mul_of_nonneg_left
    (show (r:ℝ) ≤ C.card + (D:ℝ) by exact_mod_cast wide)
    (show 0 ≤ (r:ℝ)-1 by exact sub_nonneg.mpr (by exact_mod_cast pos))
  linarith only [lower, across, inside, top, pad]

/-- Assigned outsiders and marked points share the same cap. Applying the floor
separately to assignments gives a smaller cap A. Each mark pays for up to
p+A missing pairs at its endpoint in another filled row. -/
theorem credit (low : Floor G r) (cl : G.IsClique (C:Set V)) (wide : r ≤ C.card+D)
    (sub : C ⊆ B) (dis : Disjoint B M)
    (assigned : ∀ x ∈ B, (holes G C x).card ≤ p)
    (marks : ∀ x ∈ M, (holes G C x).card ≤ H) (small : p ≤ H)
    (own : 2*(r-1)*(A+1) > 2*(r-1)*D + 2*p*(A+1)+(A+1)*A)
    (cap : 2*(r-1)*(K+1) > 2*(r-1)*D + 2*H*(K+1)+(K+1)*K)
    (pay : 2*p+3*A+K+2*H+2 ≤ 2*r) :
    (∀ x ∈ B, (holes G B x).card ≤ p+A) ∧
      2*((r:ℝ)-1)*((B.card:ℝ)-r)+2*((p:ℝ)+A)*M.card ≤ rect (gap G) B B := by
  let X := B \ C
  have out : Disjoint C X := sdiff_disjoint.symm
  have sep : Disjoint X M := dis.mono_left sdiff_subset
  have ownSize : X.card ≤ A := bound_extras low cl wide out
    (fun x hx => assigned x (mem_sdiff.mp hx).1) own (by omega)
  have total : X.card + M.card ≤ K := by
    rw [← card_union_of_disjoint sep]
    refine bound_extras low cl wide (disjoint_union_right.mpr ⟨out, dis.mono_left sub⟩)
      ?_ cap (by omega)
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact (assigned x (mem_sdiff.mp h).1).trans small
    exact marks x h
  have more (x) : (holes G B x).card ≤ (holes G C x).card + X.card := by
    have eq := holes_union G out x
    rw [show C ∪ X = B from union_sdiff_of_subset sub] at eq
    rw [eq]
    exact Nat.add_le_add_left (card_le_card (filter_subset ..)) _
  refine ⟨fun x hx => (more x).trans (Nat.add_le_add (assigned x hx) (by omega)), ?_⟩
  have lower := low (B ∪ M)
  rw [gap_union dis, card_union_of_disjoint dis] at lower
  have across := rect_le_holes (G := G) (C := B) (M := M)
    (fun x hx => (more x).trans (Nat.add_le_add_right (marks x hx) _))
  push_cast at lower across
  have room : 2*((p:ℝ)+A) + M.card + 2*((H:ℝ)+X.card) + 2 ≤ 2*(r:ℝ) := by
    exact_mod_cast (show 2*(p+A) + M.card + 2*(H+X.card) + 2 ≤ 2*r by omega)
  linarith only [lower, across, within G M,
    mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α:=ℝ) M.card),
    Nat.cast_nonneg (α:=ℝ) M.card]

end

variable {V : Type*} {G : SimpleGraph V} {P B L : Finset V} {r m : ℕ}

/-- Count each missing pair at one or both of its marked endpoints. -/
theorem marked_pairs
    (bd : ∀ x ∈ B, (holes G B x).card ≤ m)
    (hit : ∀ x ∈ B, ∀ y ∈ B, x ∉ L → y ∉ L → touch G x y) :
    rect (gap G) B B ≤ 2*(m:ℝ)*(B ∩ L).card := by
  let U := B \ L
  let T := B ∩ L
  have dis : Disjoint U T := disjoint_left.mpr fun _ h t =>
    (mem_sdiff.mp h).2 (mem_inter.mp t).2
  have eq : U ∪ T = B := by ext; simp [U,T]
  have cl : G.IsClique (U:Set V) := by
    intro x hx y hy ne
    obtain ⟨xb,xl⟩ := mem_sdiff.mp hx
    obtain ⟨yb,yl⟩ := mem_sdiff.mp hy
    exact (hit x xb y yb xl yl).resolve_left ne
  have lower : 0 ≤ rect (gap G) T T := by
    unfold rect
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold gap; split <;> norm_num
  have total : rect (gap G) U T + rect (gap G) T T = rect (gap G) B T := by
    unfold rect
    rw [← sum_union dis,eq]
  have bound : rect (gap G) B T ≤ (m:ℝ)*T.card := by
    unfold rect
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ T, (m:ℝ) := sum_le_sum fun x hx => by
        rw [gap_sum]
        exact_mod_cast bd x (mem_inter.mp hx).1
      _ = _ := by simp [mul_comm]
  have decomp := gap_union (G:=G) dis
  rw [eq,gap_clique cl] at decomp
  change _ ≤ 2*(m:ℝ)*T.card
  linarith only [decomp,lower,total,bound]

/-- The credits at all marks pay for every missing pair. The extra
vertex adds a strictly positive term on the other side. -/
theorem balance [Fintype V] (hr : 2 ≤ r) (hn : Fintype.card V = r^2+1)
    (size : P.card = r) {B M : V → Finset V}
    (cover : P.biUnion B = univ)
    (dis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (B i) (B j))
    (pay : ∀ i ∈ P, 2*((r:ℝ)-1)*((B i).card-(r:ℝ)) + 2*(m:ℝ)*(M i).card ≤
      2*(m:ℝ)*(B i ∩ P.biUnion M).card) : False := by
  let L := P.biUnion M
  have partition : (P:Set V).PairwiseDisjoint B := fun i hi j hj => dis i hi j hj
  have n : (∑ i ∈ P, (B i).card) = r^2+1 := by
    rw [← card_biUnion partition,cover,card_univ,hn]
  have partition' : (P:Set V).PairwiseDisjoint (fun i => B i ∩ L) :=
    fun i hi j hj ne => (dis i hi j hj ne).mono inter_subset_left inter_subset_left
  have marks : (∑ i ∈ P, (B i ∩ L).card) ≤ ∑ i ∈ P, (M i).card := by
    rw [← card_biUnion partition']
    refine le_trans (b := L.card) (card_le_card ?_) card_biUnion_le
    intro x hx
    obtain ⟨_,_,m⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp m).2
  have cost : 2*(m:ℝ)*(∑ i ∈ P, ((B i ∩ L).card:ℝ)) ≤
      2*(m:ℝ)*(∑ i ∈ P, ((M i).card:ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast marks
  have tot := sum_le_sum pay
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_sub_distrib,
    ← Nat.cast_sum,n,sum_const,nsmul_eq_mul,size] at tot
  push_cast at tot
  have high : (2:ℝ) ≤ r := by exact_mod_cast hr
  unfold L at cost
  linarith only [tot,cost,high]

end Row617.Exchange
end
