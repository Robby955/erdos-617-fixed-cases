import Result
open Finset
open scoped Classical
noncomputable section
namespace Independent13500

/-- A colouring on unordered pairs, with diagonal values allowed. -/
theorem omits : ∀ r : ℕ, 13500 ≤ r → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = r ^ 2 + 1 → ∀ c : Sym2 V → Fin r, ∃ S : Finset V,
    S.card = r + 1 ∧ ∃ k : Fin r, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) ≠ k := by
  intro r hr V _ _ h c
  obtain ⟨S,k,sz,avoid⟩ := Balanced13500.erdos_617_ge_13500 r hr h c
  exact ⟨S,sz,k,avoid⟩

/-- An independently written assertion about the least integer with the uniform property. -/
def holds (r : ℕ) : Prop :=
  ∀ c : {e : Fin (r ^ 2 + 1) × Fin (r ^ 2 + 1) // e.1 < e.2} → Fin r,
    ∃ S : Finset (Fin (r ^ 2 + 1)), S.card = r + 1 ∧
      (univ.filter fun k : Fin r => ∃ i ∈ S, ∃ j ∈ S, ∃ h : i < j, c ⟨(i,j),h⟩ = k).card ≤ r - 1

def works (b : ℕ) := 3 ≤ b ∧ ∀ r ≥ b, holds r

theorem least : ∃ b, 3 ≤ b ∧ b ≤ 13500 ∧ (∀ r ≥ b, holds r) ∧ (∀ m, works m → b ≤ m) := by
  obtain ⟨b,h,hb⟩ := Balanced13500.cutoff
  exact ⟨b,h.1.1,hb,h.1.2,fun _ hm => h.2 hm⟩

#print axioms omits
#print axioms least
#print axioms CaseA.Model.Frame.State.jointLight
#print axioms CaseA.Model.Frame.simultaneousMoment
#print axioms CaseA.Model.Frame.state
#print axioms CaseA.next_rank_credit
end Independent13500
