module
public import Cutoff298.EdgeMap
public import New617.Pair
public import New617.Refined
public import New617.Selector
public import New617.StrongPair

public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
namespace Balanced13500

/-- Every coloring at or above 13,500 omits a color on an (r+1)-set.
The graph is undirected and has no loops. The colors need not all occur. -/
theorem missing {V : Type*} [Fintype V] {r : ℕ} (hr : 13500 ≤ r)
    (hn : Fintype.card V = r^2+1)
    (c : {e : Sym2 V // ¬ e.IsDiag} → Fin r) :
    ∃ (S : Finset V) (j : Fin r), S.card = r+1 ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ h : x ≠ y,
      c ⟨s(x,y),fun a => h (Sym2.mk_isDiag_iff.mp a)⟩ ≠ j := by
  change Witness c
  by_contra no
  obtain ⟨j,P,p⟩ := getPivots c (by omega) hn no
  have low : (13500:ℝ) ≤ r := by exact_mod_cast hr
  have rp : (0:ℝ) < r := by linarith
  let M : CaseA.Model V := {
    G := targetGraph c j
    ρ := 1/r
    pos := by positivity
    small := one_div_le_one_div_of_le (by norm_num) (by linarith)
    cost := fun _ _ => 0
    sym := fun _ _ => rfl
    nn := fun _ _ => le_rfl
    diag := fun _ => rfl
  }
  have rate : M.ρ*r=1 := one_div_mul_cancel rp.ne'
  have floor := M.floors c j (by omega) no rfl rate
  obtain ⟨nn,total,_⟩ := M.deficits p hn rate
  have pair := M.deficit_strong (by omega) hn rate floor p
  obtain ⟨u,T,seed⟩ := CaseA.seed_exists P (fun i => 1-M.mass (singles M.G P i))
    (by rw [p.size];exact hr) nn (CaseA.spent_two (by linarith only [total,M.pos]) pair)
  obtain ⟨_,⟨F⟩⟩ := M.frame hr hn rate floor p seed
  obtain ⟨st⟩ := F.state
  exact st.impossible

/-- Equivalently, count the palette on the increasing pairs of vertices. -/
theorem colors (r : ℕ) (hr : 13500 ≤ r)
    (c : {p : Fin (r^2+1) × Fin (r^2+1) // p.1 < p.2} → Fin r) :
    ∃ S : Finset (Fin (r^2+1)), S.card = r+1 ∧
      (univ.filter (fun j : Fin r =>
        ∃ x ∈ S, ∃ y ∈ S, ∃ h : x < y, c ⟨(x,y),h⟩ = j)).card ≤ r-1 := by
  let e := Equiv.ofBijective _ (Tao101a.exactEdges r)
  obtain ⟨S,j,sz,avoid⟩ := missing hr (Fintype.card_fin _) (c ∘ e.symm)
  refine ⟨S,sz,le_trans (card_le_card (t:=univ.erase j) ?_) ?_⟩
  · intro i hi
    obtain ⟨_,x,hx,y,hy,h,v⟩ := mem_filter.mp hi
    refine mem_erase.mpr ⟨?_,mem_univ i⟩
    intro eq
    have a := avoid x hx y hy h.ne
    change c (e.symm (e ⟨(x,y),h⟩)) ≠ j at a
    rw [e.symm_apply_apply] at a
    exact a (v.trans eq)
  simp [card_erase_of_mem]

/-- The least *uniform* threshold in C101a exists and is at most 13,500. -/
theorem cutoff : ∃ R : ℕ, IsLeast
    {m : ℕ | 3 ≤ m ∧ ∀ r : ℕ, m ≤ r →
      ∀ c : {p : Fin (r^2+1) × Fin (r^2+1) // p.1 < p.2} → Fin r,
      ∃ S : Finset (Fin (r^2+1)), S.card = r+1 ∧
        (univ.filter (fun j : Fin r =>
          ∃ x ∈ S, ∃ y ∈ S, ∃ h : x < y, c ⟨(x,y),h⟩ = j)).card ≤ r-1} R ∧
    R ≤ 13500 := by
  let A : Set ℕ := {m | 3 ≤ m ∧ ∀ r : ℕ, m ≤ r → Tao101a.P r}
  have ok : 13500 ∈ A := ⟨by decide,colors⟩
  have witness : ∃ m, m ∈ A := ⟨_,ok⟩
  exact ⟨Nat.find witness,⟨Nat.find_spec witness,fun _ h => Nat.find_min' witness h⟩,
    Nat.find_min' witness ok⟩

#print axioms Balanced13500.missing
#print axioms Balanced13500.colors
#print axioms Balanced13500.cutoff
end Balanced13500
