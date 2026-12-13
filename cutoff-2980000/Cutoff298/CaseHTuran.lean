module

public import Cutoff298.Supports
public import Cutoff298.CaseHCost

@[expose] public section

open Davis617
namespace CaseH
open Finset Erdos617.ColoredLists Erdos617.AuxiliaryMoments
open scoped Classical
noncomputable section
variable {V : Type*} {r : ℕ} (M : Model V)
    (color : {e : Sym2 V // ¬e.IsDiag} → Fin r)

theorem Model.missing (U : Finset V) :
    M.W U = M.ρ^2 * (2*((M.Gᶜ.induce (U:Set V)).edgeFinset.card:ℝ)) := by
  have aux : (∑ x ∈ U, ∑ y ∈ U, if M.Gᶜ.Adj x y then (1:ℝ) else 0) =
      2*((M.Gᶜ.induce (U:Set V)).edgeFinset.card:ℝ) := by
    convert! internal_end_sum M.Gᶜ U using 1 <;> congr 9
    · funext x; apply sum_congr rfl; intro y _; split <;> simp_all
    · exact Subsingleton.elim ..
  rw [← aux]
  have eq : rect M.cl U U + (∑ x ∈ U, ∑ y ∈ U, if M.Gᶜ.Adj x y then (1:ℝ) else 0)
      = (U.card:ℝ)^2 := by
    unfold rect
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ U, ∑ _y ∈ U, (1:ℝ) := by
        apply sum_congr rfl
        intro x _
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro y _
        by_cases h : x = y
        · subst x; simp [Model.cl,touch]
        · by_cases a : M.G.Adj x y <;> simp [Model.cl,touch,h,a]
      _ = _ := by simp [sq]
  unfold Model.W Model.mass
  rw [mul_pow,← eq]
  ring

/-- Sum the integer tangents over all colors other than j, in the units
used for the pair-cost partition. -/
theorem turan (j : Fin r) (hr : 2 ≤ r) (no : ¬Witness color)
    (hg : M.G = targetGraph color j) (rate : M.ρ * r = 1)
    (U : Finset V) (l : ℕ) (z : ℝ) (ord : M.mass U = l+z) :
    (1-M.ρ)*(l*(l-1:ℝ)+2*(l-1:ℝ)*z) ≤ M.W U ∧
    (1-M.ρ)*(l*(l-1:ℝ)+2*l*z) ≤ M.W U := by
  have n : (Fintype.card U:ℝ) = (l:ℝ)*r+z*r := by
    rw [Fintype.card_coe]
    unfold Model.mass at ord
    linarith only [congrArg (fun t => t*(r:ℝ)) ord,congrArg (fun t => t*(U.card:ℝ)) rate]
  let edges (k : Fin r) := (((targetGraph color k).induce (U:Set V)).edgeFinset.card:ℝ)
  have localB (k) :
      (r:ℝ)*(l*(l-1:ℝ)+2*(l-1:ℝ)*z) ≤ 2*edges k ∧
      (r:ℝ)*(l*(l-1:ℝ)+2*l*z) ≤ 2*edges k := by
    have eq : (targetGraph (inducedColor color U) k).edgeFinset =
        ((targetGraph color k).induce (U:Set V)).edgeFinset := by
      ext p
      induction p using Sym2.inductionOn with
      | _ x y =>
        rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeFinset]
        change (targetGraph (inducedColor color U) k).Adj x y ↔ (targetGraph color k).Adj x.val y.val
        rw [induced_target_graph]; rfl
    have t := tangent_floor _ r l (z*r) n (induced_color_cap color no U hr k)
    rw [eq] at t
    unfold edges
    constructor <;> linarith only [t.1,t.2]
  have total (B : ℝ) (each : ∀ k, (r:ℝ)*B ≤ 2*edges k) :
      (1-M.ρ)*B ≤ M.W U := by
    have h := sum_le_sum (s := univ.erase j) fun k _ => each k
    unfold edges at h
    rw [sum_const,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one,
      ← mul_sum,← Nat.cast_sum,sum_other_colors] at h
    rw [M.missing,hg]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (sq_nonneg _))
    calc
      _ = ((M.ρ*r)^2-M.ρ*(M.ρ*r))*B := by rw [rate];ring
      _ = _ := by ring
  exact ⟨total _ (fun k => (localB k).1),total _ (fun k => (localB k).2)⟩

theorem hereditary (j : Fin r) (hr : 2 ≤ r) (no : ¬Witness color)
    (hg : M.G = targetGraph color j) (rate : M.ρ * r = 1) (U : Finset V) :
    (1-M.ρ)*(M.mass U-1) ≤ M.W U/2 := by
  have t := (turan M color j hr no hg rate U 1 (M.mass U-1) (by push_cast;ring)).2
  push_cast at t;linarith

theorem phi_lower (j : Fin r) (hr : 2 ≤ r) (no : ¬Witness color)
    (hg : M.G = targetGraph color j) (rate : M.ρ * r = 1)
    (U : Finset V) (l : ℕ) (hl : 1 ≤ l) (z : ℝ) (ord : M.mass U = l+z) (hz : z ≤ 1) :
    (l:ℝ)-z^2+2*max z 0-M.ρ*((l:ℝ)+1)^2 ≤ M.phi U := by
  have t := turan M color j hr no hg rate U l z ord
  have val : M.phi U = 2*M.mass U - (M.mass U)^2 + M.W U := by
    unfold Model.phi Model.W; ring
  rw [val,ord]
  have hp : (1:ℝ) ≤ l := by exact_mod_cast hl
  rcases le_total z 0 with h|h
  · rw [max_eq_right h]
    linarith only [t.1,M.pos,mul_nonneg M.pos.le (Nat.cast_nonneg (α:=ℝ) l),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg M.pos.le (sub_nonneg.mpr hp)) h]
  · rw [max_eq_left h]
    linarith only [t.2,M.pos,mul_nonneg M.pos.le (Nat.cast_nonneg (α:=ℝ) l),
      mul_le_mul_of_nonneg_left hz (mul_nonneg M.pos.le (Nat.cast_nonneg (α:=ℝ) l))]

#print axioms hereditary
#print axioms phi_lower
end
end CaseH
