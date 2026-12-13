module

public import Cutoff298.Supports
public import Cutoff298.CaseJRecover

@[expose] public section

open Davis617
open Finset
open scoped Classical
noncomputable section
namespace CaseJ.Model
variable {V : Type*} [Fintype V] (M : Model V) {P : Finset V} {r : ℕ}

lemma option_mass (i y : V) :
    M.mass (M.options P i y) = M.miss (singles M.G P i) y := by
  rw [miss_sum]
  unfold mass options
  congr 1
  rw [← sum_boole]
  apply sum_congr rfl
  intro x _
  rw [M.clsym y x]
  by_cases h : touch M.G x y <;> simp [cl,h]

omit [Fintype V] in
lemma independent_insert {S : Finset V} {y : V} (p : M.G.IsIndepSet (S:Set V))
    (a : ∀ v ∈ S, ¬touch M.G v y) :
    M.G.IsIndepSet (↑(insert y S):Set V) ∧ y ∉ S := by
  refine ⟨?_,fun h => a _ h (Or.inl rfl)⟩
  intro i hi j hj ne
  rcases mem_insert.mp hi with h|h <;> rcases mem_insert.mp hj with t|t
  · exact (ne (h.trans t.symm)).elim
  · subst i;exact fun e => a _ t (Or.inr e.symm)
  · subst j;exact fun e => a _ h (Or.inr e)
  exact p h t ne

/-- The two light supports of a double cannot both miss mass at least 0.075101. -/
theorem double_light (p : Pivots M.G P r) {i j y : V} (ip : i ∈ P) (jp : j ∈ P)
    (ne : i ≠ j) (s : support M.G P y = {i,j})
    (cheap : M.cross (singles M.G P i) (singles M.G P j) ≤ g) :
    M.miss (singles M.G P i) y < 0.075101 ∨ M.miss (singles M.G P j) y < 0.075101 := by
  let A := M.options P i y
  let B := M.options P j y
  let R := (P.erase i).erase j
  have ind : M.G.IsIndepSet (R:Set V) := by
    intro a ha b hb
    exact p.ind (mem_of_mem_erase (mem_of_mem_erase ha)) (mem_of_mem_erase (mem_of_mem_erase hb))
  have once {x : V} (t : support M.G P x ⊆ {i,j}) : ∀ v ∈ R, ¬ touch M.G v x := by
    intro v hv h
    obtain ⟨vj,m⟩ := mem_erase.mp hv
    obtain ⟨vi,vp⟩ := mem_erase.mp m
    have c := t (mem_filter.mpr ⟨vp,h⟩)
    simp [vi,vj] at c
  obtain ⟨iy,oy⟩ := M.independent_insert ind (once s.subset)
  have all (x) (hx : x ∈ A) (z) (hz : z ∈ B) : touch M.G x z := by
    by_contra no
    obtain ⟨xs,xy⟩ := mem_filter.mp hx
    obtain ⟨zs,zy⟩ := mem_filter.mp hz
    have xt : support M.G P x ⊆ {i,j} := by rw [(mem_filter.mp xs).2];simp
    have zt : support M.G P z ⊆ {i,j} := by rw [(mem_filter.mp zs).2];simp
    obtain ⟨ix,ox⟩ := M.independent_insert iy (y:=x) (by
      intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact fun e => xy (e.elim (fun u => Or.inl u.symm) (fun u => Or.inr u.symm))
      exact once xt v h)
    obtain ⟨iz,oz⟩ := M.independent_insert ix (y:=z) (by
      intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact no
      rcases mem_insert.mp h with rfl|h'
      · exact fun e => zy (e.elim (fun u => Or.inl u.symm) (fun u => Or.inr u.symm))
      exact once zt v h')
    have t := p.cap _ iz
    rw [card_insert_of_notMem oz,card_insert_of_notMem ox,card_insert_of_notMem oy] at t
    have h1 : R.card+1 = (P.erase i).card := card_erase_add_one (mem_erase.mpr ⟨ne.symm,jp⟩)
    have h2 := card_erase_add_one ip
    have h3 := p.size
    omega
  have eq : M.cross A B = M.mass A * M.mass B := by
    have k : rect M.cl A B = (A.card:ℝ)*B.card := by
      calc
        _ = ∑ _x ∈ A, ∑ _z ∈ B, (1:ℝ) := by
          exact sum_congr rfl fun x hx => sum_congr rfl fun z hz => by simp [cl,all x hx z hz]
        _ = _ := by simp
    rw [cross,k,mass,mass];ring
  have up : M.cross A B ≤ g :=
    (M.cross_mono (filter_subset ..) (filter_subset ..)).trans cheap
  rw [eq] at up
  unfold A B at up
  rw [option_mass,option_mass] at up
  by_contra! t
  unfold g at up
  linarith only [up,mul_le_mul t.1 t.2 (by norm_num) (by linarith [t.1])]
#print axioms double_light
end CaseJ.Model
end
