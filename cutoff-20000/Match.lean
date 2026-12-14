import Bound
open Finset
open scoped Classical

noncomputable section
namespace Independent101
def property (r : ℕ) : Prop :=
  ∀ coloring : {p : Fin (r^2+1) × Fin (r^2+1) // p.1 < p.2} → Fin r,
    ∃ X : Finset (Fin (r^2+1)), X.card = r+1 ∧
      (univ.filter fun j : Fin r =>
        ∃ x ∈ X, ∃ y ∈ X, ∃ h : x < y, coloring ⟨(x,y),h⟩ = j).card ≤ r-1

def good (n : ℕ) : Prop := 3 ≤ n ∧ ∀ r, n ≤ r → property r

theorem result : good 20000 ∧ (∃ n, IsLeast {m | good m} n ∧ n ≤ 20000) :=
  ⟨⟨by decide, Balanced20000.colors⟩, Balanced20000.cutoff⟩

#print axioms Independent101.result
end Independent101
