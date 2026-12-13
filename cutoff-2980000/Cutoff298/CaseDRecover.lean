module

public import Cutoff298.Supports
public import Cutoff298.CaseDCore

@[expose] public section

open Davis617
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseD.Model
variable {V : Type*} (M : Model V) {P L Y : Finset V} {idx : V → V}
    {k r : ℕ}

theorem light_pair (floor : M.Hereditary) (tiny : M.ρ ≤ 1/2980000) {T U : Finset V}
    (d : Disjoint T U) (c : M.G.IsClique (T:Set V)) (e : M.G.IsClique (U:Set V))
    (lt : 0 ≤ 1-M.mass T ∧ 1-M.mass T ≤ a) (lu : 0 ≤ 1-M.mass U ∧ 1-M.mass U ≤ a) :
    M.cross T U ≤ g := by
  have ph (S : Finset V) : M.phi S = 2*M.mass S-(M.mass S)^2+M.W S := by
    unfold phi W;ring
  have a1 := M.union_phi d.symm
  have z := floor (U ∪ T)
  rw [ph,ph,ph,M.clique_W c,M.clique_W e] at a1
  have m : M.mass (U ∪ T) = M.mass U+M.mass T := by
    simp [mass,card_union_of_disjoint d.symm,mul_add]
  rw [m] at a1 z
  have small := mul_le_mul lt.2 lu.2 lu.1 (lt.1.trans lt.2)
  have b := mul_nonneg M.pos.le (add_nonneg lt.1 lu.1)
  unfold a at small
  unfold g
  linarith only [a1,z,small,b,tiny]

variable [Fintype V]

/-- The coloring, a pivot set and the output of the capped assignment
suffice for the heavy partition. Neither (8) nor (7) is a premise. -/
theorem recover (color : {e : Sym2 V // ¬e.IsDiag} → Fin r)
    (j : Fin r) (hr : 2980000 ≤ r) (no : ¬Witness color)
    (hg : M.G = targetGraph color j) (rate : M.ρ * r = 1)
    (h : M.Assigned P L Y idx r k) :
    M.mass Y-k ≤ rad ∧ -0.010741 ≤ M.phi Y-k ∧ M.phi Y-k ≤ 0.021197 ∧
    (∀ S ⊆ L, (S.card = 1 → (∑ i ∈ S, M.cross (singles M.G P i) Y) ≤ 0.016104 - (0.021197-(M.phi Y-k))/2) ∧
              (S.card = 2 → (∑ i ∈ S, M.cross (singles M.G P i) Y) ≤ 0.016251 - (0.021197-(M.phi Y-k))/2) ∧
              (S.card = 36 → (∑ i ∈ S, M.cross (singles M.G P i) Y) ≤ 0.027904 - (0.021197-(M.phi Y-k))/2)) ∧
    ∃ B, Packing Y k B ∅ ∧ (∑ H ∈ B, M.W H) ≤ 2*0.018589 := by
  have tiny : M.ρ ≤ 1/2980000 := by
    have cmp : (2980000:ℝ) ≤ r := by exact_mod_cast hr
    linarith only [rate,mul_le_mul_of_nonneg_left cmp M.pos.le]
  have floor : M.Hereditary := hereditary M color j (by omega) no hg rate
  have sep : (L:Set V).PairwiseDisjoint (singles M.G P) := by
    intro i _ t _ ne
    apply disjoint_left.mpr
    intro x hx hy
    exact ne (singleton_inj.mp (((mem_filter.mp hx).2).symm.trans (mem_filter.mp hy).2))
  have clq (i) (hi : i ∈ L) := h.p.rowClique i (h.light hi)
  have pair (i) (hi : i ∈ L) (t) (ht : t ∈ L) (ne : i ≠ t) :=
    M.light_pair floor tiny (sep hi ht ne) (clq i hi) (clq t ht) (h.small i hi) (h.small t ht)
  have many : 36 ≤ L.card := by have := h.high;have := h.count;omega
  have opt (y) (hy : y ∈ Y) (i) (hi : i ∈ L) (touching : touch M.G i y) :
      (M.options P i y).Nonempty := by
    have g := h.keep i hi y (mem_filter.mpr ⟨hy,h.unique y hy i hi touching⟩)
    by_contra! empty
    norm_num [empty,mass] at g
  have cap := (M.priced P idx).witness_cap h.p h.light h.count h.out pair idx h.unique opt
    (fun y _ z _ ne => by
      change M.tariff P idx y z ≤ if y = z then 0 else M.tariff P idx y z
      simp [ne])
  exact partitionBound (M.priced P idx) L (singles M.G P) Y color j hr no hg rate
    h.low h.high (by ring_nf; rfl) h.lo h.hi sep many h.out clq h.small (M.base_cost h) cap
#print axioms light_pair
#print axioms recover
end CaseD.Model
end
