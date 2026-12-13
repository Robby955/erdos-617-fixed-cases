module
public import Solution

/- A separate test of both quantifier order and edge encoding in problem 101a. -/
@[expose] public section

namespace TwoSets
open Finset
open scoped Classical

abbrev Point (r : ℕ) := Fin (r ^ 2 + 1)
abbrev Edge (r : ℕ) := {e : Finset (Point r) // e.card = 2}

def omits (r : ℕ) : Prop :=
  ∀ c : Edge r → Fin r, ∃ S : Finset (Point r), S.card = r+1 ∧
    ∃ j : Fin r, ∀ e : Edge r, e.val ⊆ S → c e ≠ j

variable {r : ℕ}

def asSet (p : Tao101a.Edge r) : Edge r :=
  ⟨{p.val.1, p.val.2}, card_pair p.property.ne⟩

theorem bijective (r : ℕ) : Function.Bijective (asSet (r := r)) := by
  constructor
  · rintro ⟨⟨x,y⟩,hxy⟩ ⟨⟨a,b⟩,hab⟩ he
    change x < y at hxy
    change a < b at hab
    have eq : ({x,y} : Finset (Point r)) = {a,b} := congrArg Subtype.val he
    have hx : x ∈ ({a,b} : Finset (Point r)) := by rw [← eq]; simp
    have hy : y ∈ ({a,b} : Finset (Point r)) := by rw [← eq]; simp
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with h|h <;> rcases hy with k|k
    · exact (hxy.ne (h.trans k.symm)).elim
    · subst x y
      rfl
    · rw [h,k] at hxy
      exact (asymm hab hxy).elim
    · exact (hxy.ne (h.trans k.symm)).elim
  · rintro ⟨s,hs⟩
    obtain ⟨x,y,h,rfl⟩ := card_eq_two.mp hs
    rcases lt_or_gt_of_ne h with hxy|hyx
    · exact ⟨⟨(x,y),hxy⟩,rfl⟩
    · exact ⟨⟨(y,x),hyx⟩,Subtype.ext (pair_comm y x)⟩

theorem palette_iff (hr : 0 < r) (c : Edge r → Fin r) (S : Finset (Point r)) :
    (Tao101a.palette (c ∘ asSet) S).card ≤ r-1 ↔
      ∃ j : Fin r, ∀ e : Edge r, e.val ⊆ S → c e ≠ j := by
  constructor
  · intro h
    have lt : (Tao101a.palette (c ∘ asSet) S).card < (univ : Finset (Fin r)).card := by
      rw [card_univ,Fintype.card_fin]
      omega
    obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card lt
    refine ⟨j,?_⟩
    intro e
    obtain ⟨⟨⟨x,y⟩,hxy⟩,rfl⟩ := (bijective r).surjective e
    intro sub he
    apply hj
    change ({x,y} : Finset (Point r)) ⊆ S at sub
    exact mem_filter.mpr ⟨mem_univ j,x,sub (by simp),y,sub (by simp),hxy,he⟩
  · rintro ⟨j,hj⟩
    have sub : Tao101a.palette (c ∘ asSet) S ⊆ univ.erase j := by
      intro k hk
      obtain ⟨_,x,hx,y,hy,hxy,rfl⟩ := mem_filter.mp hk
      apply mem_erase.mpr
      exact ⟨hj (asSet ⟨(x,y),hxy⟩) (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩),
        mem_univ _⟩
    simpa [card_erase_of_mem] using card_le_card sub

theorem equivalence (hr : 0 < r) : Tao101a.P r ↔ omits r := by
  constructor
  · intro h c
    obtain ⟨S,n,hS⟩ := h (c ∘ asSet)
    exact ⟨S,n,(palette_iff hr c S).mp hS⟩
  · intro h c
    let e := Equiv.ofBijective asSet (bijective r)
    obtain ⟨S,n,hS⟩ := h (c ∘ e.symm)
    have eq : (c ∘ e.symm) ∘ asSet = c := by
      funext p
      exact congrArg c (e.symm_apply_apply p)
    refine ⟨S,n,?_⟩
    have bound := (palette_iff hr _ S).mpr hS
    rwa [eq] at bound

theorem sameThresholds :
    Tao101a.thresholds = {m : ℕ | 3 ≤ m ∧ ∀ r : ℕ, m ≤ r → omits r} := by
  ext m
  constructor
  · rintro ⟨hm,h⟩
    exact ⟨hm,fun r hr => (equivalence (by omega : 0 < r)).mp (h r hr)⟩
  · rintro ⟨hm,h⟩
    exact ⟨hm,fun r hr => (equivalence (by omega : 0 < r)).mpr (h r hr)⟩

theorem bound : ∃ R : ℕ, IsLeast
    {m : ℕ | 3 ≤ m ∧ ∀ r : ℕ, m ≤ r → omits r} R ∧ R ≤ 2_980_000 := by
  rw [← sameThresholds]
  exact Check617.cutoff

#print axioms sameThresholds
#print axioms bound
end TwoSets
