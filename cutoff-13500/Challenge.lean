module
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Bounds.Basic

-- Comparator specifications only. The proof module never imports this file.
public section
open scoped Classical
namespace Balanced13500

theorem missing {V : Type*} [Fintype V] {r : ℕ} (large : 13500 ≤ r)
    (size : Fintype.card V = r^2+1)
    (color : {edge : Sym2 V // ¬ edge.IsDiag} → Fin r) :
    ∃ (A : Finset V) (j : Fin r), A.card = r+1 ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ h : x ≠ y,
        color ⟨s(x,y), fun e => h (Sym2.mk_isDiag_iff.mp e)⟩ ≠ j := by sorry

theorem colors (r : ℕ) (large : 13500 ≤ r)
    (color : {p : Fin (r^2+1) × Fin (r^2+1) // p.1 < p.2} → Fin r) :
    ∃ A : Finset (Fin (r^2+1)), A.card = r+1 ∧
      (Finset.univ.filter (fun j : Fin r =>
        ∃ x ∈ A, ∃ y ∈ A, ∃ h : x < y, color ⟨(x,y),h⟩ = j)).card ≤ r-1 := by sorry

theorem cutoff : ∃ R : ℕ, IsLeast
    {m : ℕ | 3 ≤ m ∧ ∀ r : ℕ, m ≤ r →
      ∀ c : {p : Fin (r^2+1) × Fin (r^2+1) // p.1 < p.2} → Fin r,
      ∃ S : Finset (Fin (r^2+1)), S.card = r+1 ∧
        (Finset.univ.filter (fun j : Fin r =>
          ∃ x ∈ S, ∃ y ∈ S, ∃ h : x < y, c ⟨(x,y),h⟩ = j)).card ≤ r-1} R ∧
    R ≤ 13500 :=
  by sorry



theorem erdos_617_ge_13500 :
    ∀ r : ℕ, 13500 ≤ r →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = r^2+1 →
    ∀ c : Sym2 V → Fin r, ∃ (A : Finset V) (j : Fin r), A.card = r+1 ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) ≠ j := by sorry

end Balanced13500
