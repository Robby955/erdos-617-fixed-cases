module

public import Cutoff298.Supports
public import Cutoff298.CaseACost

@[expose] public section

open Davis617
open Finset
open scoped Classical
noncomputable section

namespace CaseA
variable {V ι : Type*}

def ave (A : Finset V) (f : V → ℝ) := (∑ x ∈ A, f x) / A.card

lemma ave_add (A : Finset V) (f g : V → ℝ) :
    ave A (fun x => f x + g x) = ave A f + ave A g := by
  simp [ave,sum_add_distrib,add_div]

lemma ave_sum (A : Finset V) (J : Finset ι) (f : ι → V → ℝ) :
    ave A (fun x => ∑ i ∈ J, f i x) = ∑ i ∈ J, ave A (f i) := by
  unfold ave
  rw [sum_comm,sum_div]

lemma ave_le {A : Finset V} {f : V → ℝ} {a : ℝ} (hn : A.Nonempty)
    (ub : ∀ x ∈ A, f x ≤ a) : ave A f ≤ a := by
  have pos : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hn
  rw [ave,div_le_iff₀' pos]
  simpa using sum_le_sum ub

lemma ave_exists {A : Finset V} (hn : A.Nonempty) (f : V → ℝ) :
    ∃ x ∈ A, f x ≤ ave A f := by
  obtain ⟨x,hx,lo⟩ := A.exists_min_image f hn
  have pos : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hn
  refine ⟨x,hx,(le_div_iff₀' pos).mpr ?_⟩
  simpa using sum_le_sum lo

lemma rect_insert {f : V → V → ℝ} (sym : ∀ x y, f x y = f y x)
    (diag : ∀ x, f x x = 0) {x : V} {A : Finset V} (out : x ∉ A) :
    rect f (insert x A) (insert x A) = rect f A A + 2*∑ y ∈ A, f x y := by
  simp only [rect,sum_insert out,diag,sum_add_distrib]
  rw [show ∑ y ∈ A, f y x = ∑ y ∈ A, f x y from sum_congr rfl fun _ _ => sym _ _]
  ring

namespace Model
variable (M : Model V) (A : ι → Finset V)

def joint (i j : ι) : ℝ :=
  if i = j then 0 else ave (A i) fun x => ave (A j) (M.cost x)

lemma jsym (i j : ι) : M.joint A i j = M.joint A j i := by
  by_cases h : i = j
  · rw [h]
  simp only [joint,h,Ne.symm h,↓reduceIte,ave,← sum_div]
  rw [sum_comm (s:=A j) (t:=A i),div_right_comm]
  congr 2
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => M.sym x y

def bill (f : V → ℝ) (S : Finset V) := (∑ x ∈ S, f x) + rect M.cost S S/2

/-- Conditional expectation by selecting one row at a time.
The output meets every list. There is no probability space assumption. -/
theorem choose (J : Finset ι) (f : V → ℝ)
    (non : ∀ i ∈ J, (A i).Nonempty) (sep : (J:Set ι).PairwiseDisjoint A) :
    ∃ Z ⊆ J.biUnion A, Z.card = J.card ∧ (∀ i ∈ J, ∃ x ∈ Z, x ∈ A i) ∧
      M.bill f Z ≤ (∑ i ∈ J, ave (A i) f) + rect (M.joint A) J J/2 := by
  induction J using Finset.induction_on generalizing f with
  | empty => exact ⟨∅,by simp [bill,rect]⟩
  | @insert i J out ih =>
    let tax := fun x => f x + ∑ j ∈ J, ave (A j) (M.cost x)
    obtain ⟨x,hx,cheap⟩ := ave_exists (non i (mem_insert_self ..)) tax
    have sub : (J:Set ι) ⊆ ↑(insert i J) := fun _ h => mem_insert_of_mem h
    have mean : ave (A i) tax = ave (A i) f + ∑ j ∈ J, M.joint A i j := by
      dsimp [tax]
      rw [ave_add,ave_sum (A i) J (fun j x => ave (A j) (M.cost x))]
      congr 1
      apply sum_congr rfl
      intro j hj
      simp [joint,show i ≠ j from fun h => out (h ▸ hj)]
    rw [mean] at cheap
    obtain ⟨Z,s,sz,meets,cost⟩ := ih (fun y => f y + M.cost x y) (fun j h => non j (sub h))
      (fun _ a _ b => sep (sub a) (sub b))
    have fresh : x ∉ Z := by
      intro q
      obtain ⟨j,hj,t⟩ := mem_biUnion.mp (s q)
      exact disjoint_left.mp (sep (mem_insert_self ..) (sub hj) (fun e => out (e ▸ hj))) hx t
    refine ⟨insert x Z,?_,?_,?_,?_⟩
    · rw [biUnion_insert]
      exact insert_subset (mem_union_left _ hx) (s.trans subset_union_right)
    · rw [card_insert_of_notMem fresh,card_insert_of_notMem out,sz]
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact ⟨x,mem_insert_self ..,hx⟩
      obtain ⟨y,yz,ya⟩ := meets j h
      exact ⟨y,mem_insert_of_mem yz,ya⟩
    · simp only [bill,sum_add_distrib,ave_add] at cost
      rw [bill,sum_insert fresh,rect_insert M.sym M.diag fresh,sum_insert out,
        rect_insert (M.jsym A) (fun i => by simp [joint]) out]
      dsimp [tax] at cheap
      linarith only [cheap,cost]

#print axioms choose
end Model
end CaseA
end
