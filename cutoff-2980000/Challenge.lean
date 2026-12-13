module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Bounds.Basic

/-! # Erdős 617, cutoff for balanced edge colorings

The first statement uses unordered edges of the complete graph. The second
enumerates edges once by increasing endpoints and bounds the least threshold
valid for every larger number of colors, including the threshold itself.
Both statements quantify over all functions into the palette.
-/

public section
open scoped Classical

namespace Check617

/-- No hypothesis on the coloring beyond its domain and codomain. -/
theorem uniform (r : ℕ) (hr : 2_980_000 ≤ r)
    (c : {e : Sym2 (Fin (r^2+1)) // ¬ e.IsDiag} → Fin r) :
    ∃ S : Finset (Fin (r^2+1)), S.card = r+1 ∧
      ((Finset.univ.filter (fun e : {e : Sym2 (Fin (r^2+1)) // ¬ e.IsDiag} =>
         ∀ x ∈ e.val, x ∈ S)).image c).card ≤ r-1 :=
  by sorry

/-- The least admissible threshold, spelled out with ordered representatives. -/
theorem cutoff : ∃ R : ℕ, IsLeast
    {m : ℕ | 3 ≤ m ∧ ∀ r : ℕ, m ≤ r →
      ∀ c : {p : Fin (r^2+1) × Fin (r^2+1) // p.1 < p.2} → Fin r,
      ∃ S : Finset (Fin (r^2+1)), S.card = r+1 ∧
        (Finset.univ.filter (fun j : Fin r =>
          ∃ x ∈ S, ∃ y ∈ S, ∃ h : x < y, c ⟨(x,y),h⟩ = j)).card ≤ r-1} R ∧
    R ≤ 2_980_000 :=
  by sorry


end Check617
