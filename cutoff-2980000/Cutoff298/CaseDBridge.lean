module

public import Cutoff298.Supports
public import Cutoff298.CaseDContact

@[expose] public section

open Davis617
namespace CaseD
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V ι : Type*} (M : Model V) (L : Finset ι) (C : ι → Finset V) (Y : Finset V)

/-- The reciprocal weights are zero unless y is retained with support i.
The form below permits smaller costs and even multiple support indices. -/
structure Lists (t : ι → V → ℝ) (Q : ℝ) : Prop where
  pos : ∀ i ∈ L, ∀ y ∈ Y, 0 ≤ t i y
  total : M.ρ*(∑ i ∈ L, ∑ y ∈ Y, t i y) ≤ Q
  each : ∀ i ∈ L, M.ρ*(∑ y ∈ Y, t i y) ≤ Q/36
  price : ∀ y ∈ Y, ∀ z ∈ Y, M.cost y z ≤
    (∑ i ∈ L, t i y * M.deg (C i) z) + (∑ i ∈ L, t i z * M.deg (C i) y) +
    g*(∑ i ∈ L, t i y)*(∑ i ∈ L, t i z)

def Model.omega (Y : Finset V) := M.ρ^2*rect M.cost Y Y / 2

theorem sum_pairs {t : ι → V → ℝ} {Q : ℝ} (list : Lists M L C Y t Q)
    (many : 36 ≤ L.card) :
    ∃ S ⊆ L, S.card = 36 ∧ M.omega Y ≤ Q/36 * (∑ i ∈ S, M.cross (C i) Y) + g*Q^2/2 := by
  let w (i) := M.ρ * ∑ y ∈ Y, t i y
  have pos (i) (hi : i ∈ L) : 0 ≤ w i :=
    mul_nonneg M.pos.le (sum_nonneg (list.pos i hi))
  have tot : ∑ i ∈ L, w i ≤ Q := by simpa only [w,← mul_sum] using list.total
  obtain ⟨S,ss,sz,h⟩ := majorize L (fun i => M.cross (C i) Y) w (h:=36)
    (by decide) many (fun _ _ => M.cross_nn _ _) pos list.each
    (by push_cast;linarith only [tot])
  have a := sum_le_sum (s:=Y) fun i hi => sum_le_sum (list.price i hi)
  simp only [sum_add_distrib] at a
  have eq : (∑ z ∈ Y, ∑ y ∈ Y, ∑ i ∈ L, t i y*M.deg (C i) z) =
       ∑ y ∈ Y, ∑ z ∈ Y, ∑ i ∈ L, t i y*M.deg (C i) z := sum_comm
  rw [eq] at a
  have term : M.ρ^2 * (∑ y ∈ Y, ∑ z ∈ Y, ∑ i ∈ L, t i y*M.deg (C i) z)
      = ∑ i ∈ L, w i * M.cross (C i) Y := by
    simp_rw [sum_comm (s:=Y) (t:=L)]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [w,Model.cross,Model.deg,rect,← mul_sum,← sum_mul]
    rw [sum_comm (s:=C i) (t:=Y)]
    have sw (z) : (∑ x ∈ C i, M.cl x z) = ∑ x ∈ C i, M.cl z x := sum_congr rfl fun _ _ => M.clsym _ _
    simp_rw [sw]
    ring
  have quad : M.ρ^2 * (∑ y ∈ Y, ∑ z ∈ Y, g*(∑ i ∈ L, t i y)*(∑ i ∈ L, t i z)) =
      g*(∑ i ∈ L, w i)^2 := by
    simp only [w,← mul_sum,← sum_mul]
    rw [sum_comm (s:=L) (t:=Y)]
    ring
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg pos) tot 2)
    (show 0 ≤ g by unfold g;norm_num)
  refine ⟨S,ss,sz,?_⟩
  unfold Model.omega rect
  linarith only [h,term,quad,q,mul_le_mul_of_nonneg_left a (sq_nonneg M.ρ)]

/-- Conditional reduction from the light assignment and the list inequality
for independent sets to a partition and all contact budgets. -/
theorem partitionBound {r k : ℕ}
    (color : {e : Sym2 V // ¬e.IsDiag} → Fin r)
    (j : Fin r) (hr : 2980000 ≤ r) (no : ¬Witness color)
    (hg : M.G = targetGraph color j) (rate : M.ρ * r = 1)
    (hk : 1 ≤ k) (lim : k ≤ 174) {d : ℝ}
    (ord : M.mass Y = k+d) (lo : -rad ≤ d) (hi : d ≤ 1)
    (sep : (L:Set ι).PairwiseDisjoint C) (many : 36 ≤ L.card)
    (out : ∀ i ∈ L, Disjoint (C i) Y)
    (clq : ∀ i ∈ L, M.G.IsClique (C i : Set V))
    (light : ∀ i ∈ L, 0 ≤ 1-M.mass (C i) ∧ 1-M.mass (C i) ≤ a)
    {t : ι → V → ℝ} (list : Lists M L C Y t 6.5284)
    (cap : ∀ I ⊆ Y, M.G.IsIndepSet (I : Set V) → (I.card:ℝ) - rect M.cost I I / 2 ≤ k) :
    d ≤ rad ∧ -0.010741 ≤ M.phi Y-k ∧ M.phi Y-k ≤ 0.021197 ∧
    (∀ S ⊆ L, (S.card = 1 → (∑ i ∈ S, M.cross (C i) Y) ≤ 0.016104 - (0.021197-(M.phi Y-k))/2) ∧
              (S.card = 2 → (∑ i ∈ S, M.cross (C i) Y) ≤ 0.016251 - (0.021197-(M.phi Y-k))/2) ∧
              (S.card = 36 → (∑ i ∈ S, M.cross (C i) Y) ≤ 0.027904 - (0.021197-(M.phi Y-k))/2)) ∧
    ∃ P, Model.Packing Y k P ∅ ∧ (∑ H ∈ P, M.W H) ≤ 2*0.018589 := by
  have tiny : M.ρ ≤ 1/2980000 := by
    have cmp : (2980000:ℝ) ≤ r := by exact_mod_cast hr
    linarith only [rate,mul_le_mul_of_nonneg_left cmp M.pos.le]
  have bd (S) (s : S ⊆ L) := bound_set M color j (by omega) no hg rate tiny hk lim ord hi C S
    (fun _ hx _ hy => sep (s hx) (s hy)) (fun i h => out i (s h))
    (fun i h => clq i (s h)) (fun i h => light i (s h))
  have low := lowerBound M color j (by omega) no hg rate tiny Y k hk d ord hi (h:=0)
    (by simpa only [add_zero] using (show (k:ℝ) ≤ 174 by exact_mod_cast lim))
  have potential : M.Cap Y (fun _ => 0) k := by simpa [Model.Cap] using cap
  have high := potential.potential (fun _ => le_rfl)
  simp only [Model.pot,sum_const_zero,mul_zero,sub_zero] at high
  obtain ⟨S,sub,card,pay⟩ := sum_pairs M L C Y list many
  have b := bd S sub
  rw [card] at b
  push_cast at b
  obtain ⟨dl,bl,bh,near,t1,t2,tMany⟩ := contacts (β:=M.phi Y-k) (Ω:=M.omega Y) lo hi
    (by linarith only [low]) (by unfold Model.omega;linarith only [high])
    (by unfold ratio;linarith only [pay,b])
  refine ⟨dl,bl,bh,?_,?_⟩
  · intro T subT
    have u := bd T subT
    have m : max (d^2) ((d-T.card*a)^2) ≤ (rad+T.card*a)^2 := by
      have p : 0 ≤ T.card*a := mul_nonneg (by positivity) (by unfold a;norm_num)
      apply max_le <;> rw [sq_le_sq] <;> apply abs_le.mpr <;> rw [abs_of_nonneg
        (show 0 ≤ rad+T.card*a by linarith)] <;> constructor <;> linarith
    have w := show 2*(∑ i ∈ T, M.cross (C i) Y) ≤ M.phi Y-k + (rad+T.card*a)^2 + E T.card by
      linarith only [u,m]
    refine ⟨?_,?_,?_⟩ <;> intro q <;> rw [q] at w <;> push_cast at w <;>
      linarith only [w,t1,t2,tMany]
  · obtain ⟨P,p,cost⟩ := M.penalized Y hk cap (by unfold rad at dl;linarith)
      (δ:=0.037178) (by norm_num) (by unfold Model.omega at near;linarith only [near])
    refine ⟨P,p,le_trans ?_ (cost.trans (by norm_num))⟩
    exact sum_le_sum fun T _ => le_add_of_nonneg_left (sq_nonneg _)

#print axioms partitionBound
end
end CaseD
