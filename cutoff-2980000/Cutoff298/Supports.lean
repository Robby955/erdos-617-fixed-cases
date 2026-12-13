module

public import Cutoff298.Pivot

@[expose] public section

namespace Davis617
open Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type*} {r : ℕ}

def support (G : SimpleGraph V) (P : Finset V) (x : V) := P.filter fun i => touch G i x
def singles [Fintype V] (G : SimpleGraph V) (P : Finset V) (i : V) :=
  univ.filter fun x => support G P x = {i}

structure Pivots [Fintype V] (G : SimpleGraph V) (P : Finset V) (r : ℕ) : Prop where
  size : P.card = r
  ind : G.IsIndepSet (P : Set V)
  cap : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ r
  cl : ∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ r
  floor : ∀ x, 1 ≤ (support G P x).card
  ceil : ∀ x, (support G P x).card ≤ 2
  doubles : (univ.filter fun x => (support G P x).card = 2).card ≤ r

variable (color : {e : Sym2 V // ¬e.IsDiag} → Fin r)
    {P : Finset V} {j : Fin r}
lemma dom (ind : (targetGraph color j).IsIndepSet (P : Set V))
    (cap : ∀ S : Finset V, (targetGraph color j).IsIndepSet (S : Set V) → S.card ≤ r)
    (card : P.card = r) (x : V) : 1 ≤ (support (targetGraph color j) P x).card := by
  by_contra small
  have no (y) (hy : y ∈ P) : ¬touch (targetGraph color j) y x :=
    fun h => small (card_pos.mpr ⟨_,mem_filter.mpr ⟨hy,h⟩⟩)
  have bigger : (targetGraph color j).IsIndepSet (insert x P : Finset V) := by
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl|a' <;> rcases mem_insert.mp hb with rfl|b'
    · exact (ne rfl).elim
    · exact fun h => no _ b' (.inr h.symm)
    · exact fun h => no _ a' (.inr h)
    · exact ind a' b' ne
  have t := cap _ bigger
  rw [card_insert_of_notMem (show x ∉ P from fun h => no x h (.inl rfl)),card] at t
  omega

lemma support_pivot {G : SimpleGraph V} (ind : G.IsIndepSet (P : Set V)) {x : V} (hx : x ∈ P) :
    support G P x = {x} := by
  ext i
  rw [support,mem_filter,mem_singleton]
  exact ⟨fun ⟨hi,ht⟩ => ht.elim id fun h => by_contra fun ne => ind hi hx ne h,
    fun e => ⟨e ▸ hx,.inl e⟩⟩

lemma support_total (J : Finset (Fin r)) (x : V) (hx : x ∉ P) :
    (∑ j ∈ J, (support (targetGraph color j) P x).card) ≤ P.card := by
  let f := fun j => support (targetGraph color j) P x
  have d : (J : Set (Fin r)).PairwiseDisjoint f := by
    intro i _ k _ ne
    apply disjoint_left.mpr
    intro y a b
    obtain ⟨hy,ha⟩ := mem_filter.mp a
    have hb := (mem_filter.mp b).2
    have hne : y ≠ x := fun e => hx (e ▸ hy)
    obtain ⟨_,s⟩ := ha.resolve_left hne
    obtain ⟨_,t⟩ := hb.resolve_left hne
    exact ne (s.symm.trans t)
  rw [← card_biUnion d]
  exact card_le_card (biUnion_subset.mpr fun i _ => filter_subset ..)

variable [Fintype V]

theorem getPivots (hr : 3 ≤ r) (hn : Fintype.card V = r^2+1) (no : ¬Witness color) :
    ∃ j P, Pivots (targetGraph color j) P r := by
  have hr' : 2 ≤ r := by omega
  obtain ⟨k,P,sz,cl⟩ := monochromatic hr' hn color no
  let J := univ.erase k
  have js : J.card = r-1 := by simp [J,card_erase_of_mem]
  have ind (j) (hj : j ∈ J) : (targetGraph color j).IsIndepSet (P : Set V) := by
    intro x hx y hy ne e
    obtain ⟨_,a⟩ := cl hx hy ne
    obtain ⟨_,b⟩ := e
    exact (mem_erase.mp hj).1 (b.symm.trans a)
  let n (j) (x) := (support (targetGraph color j) P x).card
  have low (j) (hj : j ∈ J) (x) : 1 ≤ n j x :=
    dom color (ind j hj) (caps_of_no_witness color j hr' no).1 sz x
  have bill (x) : (∑ i ∈ J, (n i x-1)) ≤ if x ∈ P then 0 else 1 := by
    by_cases hx : x ∈ P
    · simp only [hx,↓reduceIte]
      apply le_of_eq
      apply sum_eq_zero
      intro i hi
      simp [n,support_pivot (ind _ hi) hx]
    · have eq : (∑ i ∈ J, (n i x-1)) + J.card = ∑ i ∈ J, n i x := by
        rw [show J.card = ∑ _ ∈ J, (1:ℕ) by simp]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i hi => Nat.sub_add_cancel (low i hi x)
      have h : ∑ i ∈ J, n i x ≤ P.card := support_total color J x hx
      simp only [hx,↓reduceIte]
      omega
  let spent (i) := ∑ x, (n i x - 1)
  have total : ∑ i ∈ J, spent i ≤ r^2+1-r := by
    unfold spent
    rw [sum_comm]
    apply le_trans (sum_le_sum (s:=univ) fun x _ => bill x)
    have swap (x : V) : (if x ∈ P then 0 else 1:ℕ) = if x ∉ P then 1 else 0 := by simp
    simp only [swap, sum_boole,Nat.cast_id]
    rw [show univ.filter (fun x => x ∉ P) = univ \ P by ext; simp,
      card_sdiff_of_subset (subset_univ P),card_univ,sz,hn]
  have existsj : ∃ j ∈ J, spent j ≤ r := by
    by_contra! h
    have lo := sum_le_sum (s:=J) (fun i hi => show r+1 ≤ spent i from h i hi)
    rw [sum_const,smul_eq_mul,js] at lo
    have eq : (r-1)*(r+1)+1=r^2 := by
      have h1 : (r-1)+1=r := by omega
      nlinarith
    have tl : (r-1)*(r+1) ≤ r^2+1-r := lo.trans total
    have l : r ≤ r^2 + 1 := by nlinarith
    have ht := Nat.add_le_of_le_sub l tl
    exact (show (r-1)*(r+1)+r > r^2+1 by linarith only [eq,hr]).not_ge ht
  obtain ⟨j,hj,cheap⟩ := existsj
  have caps := caps_of_no_witness color j hr' no
  refine ⟨j,P,sz,ind j hj,caps.1,caps.2,low j hj,?_,?_⟩
  · intro x
    have b := (single_le_sum (f:=fun i => n i x-1) (fun i _ => Nat.zero_le _) hj).trans (bill x)
    change n j x ≤ 2
    split at b <;> omega
  · change (univ.filter fun x => n j x = 2).card ≤ r
    apply le_trans _ cheap
    unfold spent
    rw [show (univ.filter fun x => n j x = 2).card = ∑ x, if n j x = 2 then 1 else 0 by simp]
    exact sum_le_sum fun x _ => by split <;> omega

theorem Pivots.rowClique {G : SimpleGraph V} (p : Pivots G P r) (i : V) (hi : i ∈ P) :
    G.IsClique (singles G P i : Set V) := by
  intro x hx y hy ne
  by_contra nn
  have avoids (v) (hv : v ∈ singles G P i) (j) (hj : j ∈ P.erase i) : ¬touch G j v := by
    intro t
    have m : j ∈ support G P v := mem_filter.mpr ⟨(mem_erase.mp hj).2,t⟩
    rw [(mem_filter.mp hv).2,mem_singleton] at m
    exact (mem_erase.mp hj).1 m
  have ins {S : Finset V} (v) (ind : G.IsIndepSet (S : Set V))
      (avoid : ∀ j ∈ S, ¬touch G j v) : G.IsIndepSet (insert v S : Finset V) ∧ v ∉ S := by
    refine ⟨?_, fun h => avoid _ h (.inl rfl)⟩
    intro a ha b hb nab
    rcases mem_insert.mp ha with rfl|a' <;> rcases mem_insert.mp hb with rfl|b'
    · exact (nab rfl).elim
    · exact fun t => avoid _ b' (.inr t.symm)
    · exact fun t => avoid _ a' (.inr t)
    · exact ind a' b' nab
  obtain ⟨one,ox⟩ := ins x (S:=P.erase i) (fun _ a _ b => p.ind (mem_of_mem_erase a)
    (mem_of_mem_erase b)) (avoids x hx)
  obtain ⟨two,oy⟩ := ins y one (by
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact fun t => t.elim ne nn
    · exact avoids y hy j h)
  have b := p.cap _ two
  rw [card_insert_of_notMem oy,card_insert_of_notMem ox,card_erase_add_one hi,p.size] at b
  omega
#print axioms getPivots
#print axioms Pivots.rowClique
end
end Davis617
