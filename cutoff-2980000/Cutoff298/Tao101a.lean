module

public import Cutoff298.Matrix

@[expose] public section

/- A second specification of optimization problem 101a. Enumerate the edges
   directly by increasing pairs. Count the colors by testing each label
   for occurrence between two vertices of S. -/
namespace Tao101a
open scoped Classical
noncomputable section

abbrev Vertex (r : ℕ) := Fin (r ^ 2 + 1)
abbrev Edge (r : ℕ) := {p : Vertex r × Vertex r // p.1 < p.2}

variable {r : ℕ}

def palette (c : Edge r → Fin r) (S : Finset (Vertex r)) : Finset (Fin r) :=
  Finset.univ.filter fun j =>
    ∃ x ∈ S, ∃ y ∈ S, ∃ h : x < y, c ⟨(x, y), h⟩ = j

def P (r : ℕ) : Prop :=
  ∀ c : Edge r → Fin r, ∃ S : Finset (Vertex r),
    S.card = r + 1 ∧ (palette c S).card ≤ r - 1

def thresholds : Set ℕ := {m | 3 ≤ m ∧ ∀ r : ℕ, m ≤ r → P r}

abbrev Pair (r : ℕ) := {e : Sym2 (Vertex r) // ¬e.IsDiag}

def forget (e : Edge r) : Pair r :=
  ⟨s(e.val.1, e.val.2), fun d => e.property.ne (Sym2.mk_isDiag_iff.mp d)⟩

theorem exactEdges (r : ℕ) : Function.Bijective (forget (r := r)) := by
  constructor
  · rintro ⟨⟨x,y⟩,h⟩ ⟨⟨a,b⟩,k⟩ e
    change x < y at h
    change a < b at k
    have he : s(x,y) = s(a,b) := congrArg Subtype.val e
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact absurd k (not_lt_of_ge h.le)
  · rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      have ne : x ≠ y := mt Sym2.mk_isDiag_iff.mpr he
      rcases lt_or_gt_of_ne ne with h | h
      · exact ⟨⟨(x,y),h⟩,rfl⟩
      · exact ⟨⟨(y,x),h⟩,Subtype.ext Sym2.eq_swap⟩

/-- Equality of the color sets for every S, including sets of the wrong size. -/
theorem exactPalette (c : Pair r → Fin r) (S : Finset (Vertex r)) :
    palette (c ∘ forget) S =
      ((Finset.univ.filter (fun e : Pair r => ∀ v ∈ e.val, v ∈ S)).image c) := by
  ext j
  simp only [palette, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨x,hx,y,hy,h,rfl⟩
    refine ⟨forget ⟨(x,y),h⟩, ?_, rfl⟩
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hx
    · exact hy
  · rintro ⟨e,he,rfl⟩
    obtain ⟨⟨⟨x,y⟩,h⟩,rfl⟩ := (exactEdges r).2 e
    exact ⟨x, he x (by simp [forget]), y, he y (by simp [forget]), h, rfl⟩

theorem exactThresholds : thresholds = {m : ℕ | Davis617.admissible m} := by
  ext m
  change (3 ≤ m ∧ ∀ r, m ≤ r → P r) ↔ Davis617.admissible m
  constructor
  · rintro ⟨hm,h⟩
    refine ⟨hm, fun r hr c => ?_⟩
    obtain ⟨S,hs,hc⟩ := h r hr (c ∘ forget)
    exact ⟨S,hs,by rwa [exactPalette] at hc⟩
  · rintro ⟨hm,h⟩
    refine ⟨hm, fun r hr c => ?_⟩
    let e : Edge r ≃ Pair r := Equiv.ofBijective forget (exactEdges r)
    obtain ⟨S,hs,hc⟩ := h r hr (c ∘ e.symm)
    have he : (c ∘ e.symm) ∘ forget = c := by
      funext x
      exact congrArg c (e.symm_apply_apply x)
    refine ⟨S,hs,?_⟩
    have hp := exactPalette (c ∘ e.symm) S
    rw [he] at hp
    rwa [hp]

theorem bound : ∃ R : ℕ, IsLeast thresholds R ∧ R ≤ 2_980_000 := by
  rw [exactThresholds]
  exact Davis617.cutoff

#print P
#print thresholds
#print axioms exactEdges
#print axioms exactPalette
#print axioms exactThresholds
#print axioms bound
end
end Tao101a
