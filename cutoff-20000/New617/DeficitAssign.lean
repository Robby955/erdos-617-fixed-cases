module
public import New617.DeficitGap

@[expose] public section
noncomputable section
open scoped Classical
open Finset Davis617 CaseA
namespace Row617.Exchange

section
variable {V : Type*} {G : SimpleGraph V} {P X K F : Finset V} {r : ℕ}

lemma independent_insert {S : Finset V} {y : V} (p : G.IsIndepSet (S:Set V))
    (a : ∀ v ∈ S, ¬touch G v y) :
    G.IsIndepSet (↑(insert y S):Set V) ∧ y ∉ S := by
  refine ⟨?_,fun h => a _ h (Or.inl rfl)⟩
  intro i hi j hj ne
  rcases mem_insert.mp hi with h|h <;> rcases mem_insert.mp hj with t|t
  · exact (ne (h.trans t.symm)).elim
  · subst i;exact fun e => a _ t (Or.inr e.symm)
  · subst j;exact fun e => a _ h (Or.inr e)
  exact p h t ne

/-- In a smallest violation of Hall's inequality, every right vertex in
the union occurs at least twice. At most two incidences can have been
removed if the original sets each had size at most two. -/
theorem two_lost (L : V → Finset V) (small : ∀ x ∈ X, (L x).card ≤ 2)
    (bad : (X.biUnion (fun x => L x \ F)).card < X.card) :
    ∃ Y ⊆ X, (Y.biUnion (fun x => L x \ F)).card < Y.card ∧
      (Y.biUnion (fun x => L x ∩ F)).card ≤ 2 := by
  let B := fun x => L x \ F
  let candidates := X.powerset.filter fun Z => (Z.biUnion B).card < Z.card
  obtain ⟨Y,hy,minimal⟩ := exists_min_image candidates card
    ⟨X,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bad⟩⟩
  obtain ⟨inc,lt⟩ := mem_filter.mp hy
  have sub := mem_powerset.mp inc
  refine ⟨Y,sub,lt,?_⟩
  let U := Y.biUnion B
  have erase (x) (hx : x ∈ Y) : (Y.erase x).biUnion B = U := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨y,hy,h⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨y,mem_of_mem_erase hy,h⟩
    by_contra! less
    have cc := card_erase_of_mem hx
    have hd : ((Y.erase x).biUnion B).card < (Y.erase x).card := by
      unfold U at less
      omega
    have m := minimal (Y.erase x) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset x Y).trans sub),hd⟩)
    omega
  have twice (i) (hi : i ∈ U) : 2 ≤ (Y.filter fun x => i ∈ B x).card := by
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hi
    rw [← erase x hx] at hi
    obtain ⟨y,hy,t⟩ := mem_biUnion.mp hi
    have c : {y,x} ⊆ Y.filter fun z => i ∈ B z :=
      insert_subset (mem_filter.mpr ⟨mem_of_mem_erase hy,t⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hx,h⟩))
    simpa [(mem_erase.mp hy).1] using card_le_card c
  have lower : U.card*2 ≤ ∑ x ∈ Y, (B x).card := by
    calc
      _ = ∑ _ ∈ U, 2 := by simp
      _ ≤ ∑ i ∈ U, (Y.filter fun x => i ∈ B x).card := sum_le_sum twice
      _ = ∑ i ∈ U, ∑ x ∈ Y, if i ∈ B x then (1:ℕ) else 0 := by simp [sum_boole]
      _ = ∑ x ∈ Y, ∑ i ∈ U, if i ∈ B x then (1:ℕ) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro x hx
        have hx' : U.filter (fun i => i ∈ B x) = B x := by
          ext i
          exact ⟨fun h => (mem_filter.mp h).2,
            fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,h⟩,h⟩⟩
        simp only [sum_boole,hx',Nat.cast_id]
  have total : (∑ x ∈ Y, (B x).card) + (∑ x ∈ Y, (L x ∩ F).card) ≤ Y.card*2 := by
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _ ∈ Y, 2 := sum_le_sum fun x h =>
        (card_sdiff_add_card_inter (L x) F).le.trans (small x (sub h))
      _ = _ := by simp
  have gap : Y.card ≤ U.card+1 := by
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt lt)
    by_contra! e
    have c := card_erase_of_mem hx
    have h : ((Y.erase x).biUnion B).card < (Y.erase x).card := by
      rw [erase x hx];omega
    have m := minimal (Y.erase x) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset x Y).trans sub),h⟩)
    omega
  exact card_biUnion_le.trans (by omega)

variable [Fintype V]

lemma supported (p : Pivots G P r) (sub : K ⊆ P) (ind : G.IsIndepSet (X:Set V))
    (sup : ∀ x ∈ X, support G P x ⊆ K) :
    X.card ≤ K.card := by
  have away (a) (ha : a ∈ P \ K) (x) (hx : x ∈ X) : ¬touch G a x :=
    fun e => (mem_sdiff.mp ha).2 (sup x hx (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,e⟩))
  have dis : Disjoint (P \ K) X :=
    disjoint_left.mpr fun a ha hx => away a ha a hx (Or.inl rfl)
  have big : G.IsIndepSet (↑((P \ K) ∪ X) : Set V) := by
    intro a ha b hb ne
    rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with t|t
    · exact p.ind (mem_sdiff.mp h).1 (mem_sdiff.mp t).1 ne
    · exact fun e => away a h b t (Or.inr e)
    · exact fun e => away b t a h (Or.inr e.symm)
    exact ind h t ne
  have z := p.cap _ big
  rw [card_union_of_disjoint dis] at z
  have := card_sdiff_add_card_eq_card sub
  have size := p.size
  omega

end

/-- To rule out too large an independent set after suppressing rows, it
suffices to recover representatives in any one or two suppressed rows. -/
theorem recover {V : Type*} [Fintype V] {r p : ℕ} {G : SimpleGraph V}
    {P F X : Finset V} (q : Pivots G P r) (fp : F ⊆ P)
    (ind : G.IsIndepSet (X : Set V)) (big : (P \ F).card < X.card)
    (pos : 0 < p)
    (lists : ∀ i ∈ F, p ≤ ((singles G P i).filter fun a => ∀ x ∈ X, ¬touch G x a).card)
    (cross : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ A ⊆ singles G P i, ∀ B ⊆ singles G P j,
      p ≤ A.card → p ≤ B.card → ∃ a ∈ A, ∃ b ∈ B, ¬touch G a b) : False := by
  have sub : X.biUnion (fun x => support G P x \ F) ⊆ P \ F := by
    intro i hi
    obtain ⟨x,_,h⟩ := mem_biUnion.mp hi
    exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
  obtain ⟨Y,yx,lt,few⟩ := two_lost (support G P) (fun x _ => q.ceil x)
    ((card_le_card sub).trans_lt big)
  let K := Y.biUnion (fun x => support G P x \ F)
  let T := Y.biUnion (fun x => support G P x ∩ F)
  have tf : T ⊆ F := by
    intro i hi
    obtain ⟨x,_,h⟩ := mem_biUnion.mp hi
    exact (mem_inter.mp h).2
  have kp : K ⊆ P := by
    intro i hi
    obtain ⟨x,_,h⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp (mem_sdiff.mp h).1).1
  have iy : G.IsIndepSet (Y : Set V) := fun _ hx _ hy => ind (yx hx) (yx hy)
  have sy : ∀ x ∈ Y, support G P x ⊆ K ∪ T := by
    intro x hx i hi
    by_cases h : i ∈ F
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_inter.mpr ⟨hi,h⟩⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr ⟨hi,h⟩⟩)
  let L := fun i => (singles G P i).filter fun a => ∀ x ∈ X, ¬touch G x a
  have avoid (i a) (ha : a ∈ L i) : ∀ x ∈ Y, ¬touch G x a :=
    fun x hx => (mem_filter.mp ha).2 x (yx hx)
  have hit (i) (hi : i ∈ T) (a) (ha : a ∈ L i) : support G P a ⊆ K ∪ T := by
    rw [(mem_filter.mp (mem_filter.mp ha).1).2]
    exact singleton_subset_iff.mpr (mem_union_right _ hi)
  have done (Z : Finset V) (iz : G.IsIndepSet (Z : Set V))
      (sz : ∀ x ∈ Z, support G P x ⊆ K ∪ T) (card : Z.card = Y.card + T.card) : False := by
    have le := (supported q (union_subset kp (tf.trans fp)) iz sz).trans (card_union_le K T)
    change K.card < Y.card at lt
    omega
  change T.card ≤ 2 at few
  rcases show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega with zero|one|two
  · exact done Y iy sy (by omega)
  · obtain ⟨i,eq⟩ := card_eq_one.mp one
    have hi : i ∈ T := by simp [eq]
    obtain ⟨a,ha⟩ := card_pos.mp (pos.trans_le (lists i (tf hi)))
    obtain ⟨ia,oa⟩ := independent_insert iy (avoid i a ha)
    refine done (insert a Y) ia ?_ (by rw [card_insert_of_notMem oa,one])
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact hit i hi _ ha
    exact sy x h
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp two
  have hi : i ∈ T := by simp [eq]
  have hj : j ∈ T := by simp [eq]
  obtain ⟨a,ha,b,hb,no⟩ := cross i (tf hi) j (tf hj) ne
    (L i) (filter_subset ..) (L j) (filter_subset ..) (lists i (tf hi)) (lists j (tf hj))
  obtain ⟨ia,oa⟩ := independent_insert iy (avoid i a ha)
  obtain ⟨ib,ob⟩ := independent_insert ia (y := b) (by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact no
    exact avoid j b hb x h)
  refine done (insert b (insert a Y)) ib ?_ (by
    rw [card_insert_of_notMem ob,card_insert_of_notMem oa,two])
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · exact hit j hj _ hb
  rcases mem_insert.mp h with rfl|h'
  · exact hit i hi _ ha
  exact sy x h'

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Finset V} {r p H : ℕ}

omit [Fintype V] in
private lemma turn {x y : V} (h : touch G x y) : touch G y x :=
  h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)

/-- Assign each point to a row with fewer than p holes, keeping all
singleton points in their original rows. -/
private lemma select (q : Pivots G P r) (low : Floor G r)
    (test : ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
      r+(r-(singles G P i).card)*(r-(singles G P j).card) < p*p)
    (pos : 0 < p) (x : V) :
    ∃ i ∈ P, (holes G (singles G P i) x).card < p ∧
      ∀ j ∈ P, x ∈ singles G P j → i = j := by
  by_cases own : ∃ i ∈ P, x ∈ singles G P i
  · obtain ⟨i,hi,hx⟩ := own
    refine ⟨i,hi,?_,fun j _ h => singleton_inj.mp
      ((mem_filter.mp hx).2.symm.trans (mem_filter.mp h).2)⟩
    have empty : holes G (singles G P i) x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hm,hn⟩ := mem_filter.mp hy
      exact hn (or_iff_not_imp_left.mpr fun ne => q.rowClique i hi hm hx ne)
    simpa [empty] using pos
  suffices ∃ i ∈ P, (holes G (singles G P i) x).card < p by
    obtain ⟨i,hi,h⟩ := this
    exact ⟨i,hi,h,fun j hj h => (own ⟨j,hj,h⟩).elim⟩
  by_contra! many
  refine recover (X := {x}) q Subset.rfl (by simp) (by simp) pos ?_
    (cross_product q low Subset.rfl test)
  intro i hi
  refine (many i hi).trans (card_le_card ?_)
  intro a ha
  refine mem_filter.mpr ⟨(mem_filter.mp ha).1,?_⟩
  intro y hy
  obtain rfl := mem_singleton.mp hy
  exact fun h => (mem_filter.mp ha).2 (turn h)

/-- In a row of size at most r, two sets of more than H holes
share at least p points. -/
private lemma shared {A : Finset V} {x y : V}
    (small : A.card ≤ r) (guard : r+p ≤ 2*(H+1))
    (hx : H < (holes G A x).card) (hy : H < (holes G A y).card) :
    p ≤ (A.filter fun a => ∀ z ∈ ({y,x} : Finset V), ¬touch G z a).card := by
  have upper := (card_le_card (show holes G A x ∪ holes G A y ⊆ A
    from union_subset (filter_subset ..) (filter_subset ..))).trans small
  have eq := card_union_add_card_inter (holes G A x) (holes G A y)
  refine le_trans (b := (holes G A x ∩ holes G A y).card) (by omega) (card_le_card ?_)
  intro a ha
  obtain ⟨ax,ay⟩ := mem_inter.mp ha
  refine mem_filter.mpr ⟨(mem_filter.mp ax).1,?_⟩
  intro z hz h
  rcases mem_insert.mp hz with rfl|hz
  · exact (mem_filter.mp ay).2 (turn h)
  obtain rfl := mem_singleton.mp hz
  exact (mem_filter.mp ax).2 (turn h)

/-- Fill the rows, then mark outsiders using a row-dependent hole count.
The points unmarked everywhere form a clique within each filled row. -/
theorem assign {J : V → ℕ} (q : Pivots G P r) (low : Floor G r)
    (test : ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
      r+(r-(singles G P i).card)*(r-(singles G P j).card) < p*p)
    (pos : 0 < p) (guard : ∀ i ∈ P, (singles G P i).card + p ≤ 2*(J i+1)) :
    ∃ B M : V → Finset V, (P.biUnion B = univ) ∧
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i ∈ P, singles G P i ⊆ B i) ∧
      (∀ i ∈ P, ∀ x ∈ B i, (holes G (singles G P i) x).card ≤ p) ∧
      (∀ i ∈ P, Disjoint (B i) (M i)) ∧
      (∀ i ∈ P, ∀ x ∈ M i, (holes G (singles G P i) x).card ≤ J i) ∧
      (∀ i ∈ P, ∀ x ∈ B i, ∀ y ∈ B i,
        x ∉ P.biUnion M → y ∉ P.biUnion M → touch G x y) := by
  choose f fp bound keep using select q low test pos
  let B := fun i => univ.filter fun x => f x = i
  let M := fun i => univ.filter fun x => x ∉ B i ∧ (holes G (singles G P i) x).card ≤ J i
  have dis (i j) (ne : i ≠ j) : Disjoint (B i) (B j) := by
    exact disjoint_left.mpr fun x hi hj => ne
      ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  refine ⟨B,M,?_,fun i _ j _ => dis i j,?_,?_,?_,?_,?_⟩
  · exact eq_univ_of_forall fun x =>
      mem_biUnion.mpr ⟨f x,fp x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  · exact fun i hi x hx => mem_filter.mpr ⟨mem_univ _,keep x i hi hx⟩
  · intro i _ x hx
    rw [← (mem_filter.mp hx).2]
    exact (bound x).le
  · exact fun _ _ => disjoint_left.mpr fun _ hx hm => (mem_filter.mp hm).2.1 hx
  · exact fun _ _ _ hx => (mem_filter.mp hx).2.2
  intro i hi x hx y hy mx my
  by_contra no
  obtain ⟨ind,oy⟩ := independent_insert (G := G)
    (show G.IsIndepSet (↑({x} : Finset V) : Set V) by simp) (y := y) (by simpa using no)
  have big : (P \ P.erase i).card < (insert y ({x} : Finset V)).card := by
    rw [card_insert_of_notMem oy,card_singleton]
    have diff := card_sdiff_add_card_eq_card (erase_subset i P)
    have erased := card_erase_add_one hi
    omega
  have far (j) (hj : j ∈ P.erase i) (z) (hz : z ∈ B i) (unmarked : z ∉ P.biUnion M) :
      J j < (holes G (singles G P j) z).card := by
    obtain ⟨ne,jp⟩ := mem_erase.mp hj
    exact lt_of_not_ge fun few => unmarked (mem_biUnion.mpr
      ⟨j,jp,mem_filter.mpr ⟨mem_univ _,disjoint_left.mp (dis i j ne.symm) hz,few⟩⟩)
  refine recover q (erase_subset i P) ind big pos ?_
    (cross_product q low (erase_subset i P) (fun j hj k hk =>
      test j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)))
  intro j hj
  exact shared le_rfl (guard j (mem_of_mem_erase hj))
    (far j hj x hx mx) (far j hj y hy my)

end Row617.Exchange
end
