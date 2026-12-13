module

public import Cutoff298.Cutoff

@[expose] public section

namespace Independent617

/-- Symmetric colour matrices, with arbitrary diagonal. No image or edge definitions
    from the development occur in the conclusion. -/
theorem missing (r : ℕ) (hr : 2_980_000 ≤ r)
    (c : Fin (r ^ 2 + 1) → Fin (r ^ 2 + 1) → Fin r)
    (symm : ∀ x y, c x y = c y x) :
    ∃ S : Finset (Fin (r ^ 2 + 1)), S.card = r + 1 ∧
      ∃ j : Fin r, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ≠ j := by
  classical
  let f : {e : Sym2 (Fin (r ^ 2 + 1)) // ¬e.IsDiag} → Fin r :=
    fun e ↦ Sym2.lift ⟨c, symm⟩ e.val
  obtain ⟨S, size, colors⟩ := Davis617.colors r hr f
  refine ⟨S, size, ?_⟩
  by_contra! h
  let E := Finset.univ.filter (fun e : {e : Sym2 (Fin (r^2+1)) // ¬e.IsDiag} ↦
    ∀ v ∈ e.val, v ∈ S)
  have full : E.image f = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    obtain ⟨x, hx, y, hy, hxy, hj⟩ := h j
    refine Finset.mem_image.mpr ⟨⟨s(x,y), mt Sym2.mk_isDiag_iff.mp hxy⟩, ?_, ?_⟩
    · simp [E, Sym2.mem_iff, hx, hy]
    · simpa only [f, Sym2.lift_mk] using hj
  change (E.image f).card ≤ r - 1 at colors
  rw [full, Finset.card_univ, Fintype.card_fin] at colors
  omega

#check missing
#print axioms missing
end Independent617
