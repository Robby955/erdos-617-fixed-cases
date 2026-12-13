module

public import Cutoff298.Tao101a

public section
open scoped Classical

namespace Check617

/-- No hypothesis on the coloring beyond its domain and codomain. -/
theorem uniform (r : ℕ) (hr : 2_980_000 ≤ r)
    (c : {e : Sym2 (Fin (r^2+1)) // ¬ e.IsDiag} → Fin r) :
    ∃ S : Finset (Fin (r^2+1)), S.card = r+1 ∧
      ((Finset.univ.filter (fun e : {e : Sym2 (Fin (r^2+1)) // ¬ e.IsDiag} =>
         ∀ x ∈ e.val, x ∈ S)).image c).card ≤ r-1 :=
  Davis617.colors r hr c

/-- The least admissible threshold, spelled out with ordered representatives. -/
theorem cutoff : ∃ R : ℕ, IsLeast
    {m : ℕ | 3 ≤ m ∧ ∀ r : ℕ, m ≤ r →
      ∀ c : {p : Fin (r^2+1) × Fin (r^2+1) // p.1 < p.2} → Fin r,
      ∃ S : Finset (Fin (r^2+1)), S.card = r+1 ∧
        (Finset.univ.filter (fun j : Fin r =>
          ∃ x ∈ S, ∃ y ∈ S, ∃ h : x < y, c ⟨(x,y),h⟩ = j)).card ≤ r-1} R ∧
    R ≤ 2_980_000 :=
  Tao101a.bound


end Check617
