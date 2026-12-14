module
public import New617.Sampling
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model
set_option maxHeartbeats 1000000
variable {V ι : Type*} (M : Model V)
variable {Y : Finset V} {H : ι → Finset V} {J K : Finset ι} {i : ι} {x y : V}

/-- The nonedge penalty, truncated at the cost of deleting a point. -/
def mild (x y : V) : ℝ :=
  if M.G.Adj x y then 0 else min 1 (M.cost x y)

lemma mild_nn (x y : V) : 0 ≤ M.mild x y := by
  unfold mild
  split
  · exact le_rfl
  exact le_min zero_le_one (M.nn x y)

lemma mild_le (x y : V) : M.mild x y ≤ M.cost x y := by
  unfold mild
  split
  · exact M.nn x y
  exact min_le_right ..

/-- The cost on a graph edge is one. Nonedges carry the truncated penalty. -/
def clipped : Model V where
  G := M.G
  ρ := M.ρ
  pos := M.pos
  small := M.small
  cost := fun x y => if M.G.Adj x y then 1 else min 1 (M.cost x y)
  sym := fun x y => by simp [M.G.adj_comm (v := x),M.sym x y]
  nn := fun x y => by
    split
    · exact zero_le_one
    exact le_min zero_le_one (M.nn x y)
  diag := fun x => by simp [M.diag]

lemma clipped_le (x y : V) : M.clipped.cost x y ≤ 1 := by
  change (if M.G.Adj x y then (1:ℝ) else min 1 (M.cost x y)) ≤ 1
  split
  · exact le_rfl
  exact min_le_left ..

lemma clip_nonedge (n : ¬M.G.Adj x y) : M.clipped.cost x y = M.mild x y := by
  simp [clipped,mild,n]

def weight (Y : Finset V) (x : V) : ℝ := M.ρ * ∑ y ∈ Y, M.mild x y

/-- No independence condition is needed after replacing the pair costs. -/
theorem clipped_cap {k : ℝ}
    (cap : ∀ I ⊆ Y, M.G.IsIndepSet (I : Set V) → (I.card:ℝ) - rect M.cost I I / 2 ≤ k)
    (I : Finset V) (sub : I ⊆ Y) :
    (I.card:ℝ) ≤ k + rect M.clipped.cost I I / 2 := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases good : ∀ x ∈ I, ∀ y ∈ I, M.clipped.cost x y < 1
    · have small {x y} (hx : x ∈ I) (hy : y ∈ I) : ¬M.G.Adj x y ∧ M.cost x y < 1 := by
        have h := good x hx y hy
        by_cases e : M.G.Adj x y
        · simp [clipped,e] at h
        exact ⟨e,by simpa [clipped,e] using h⟩
      have ind : M.G.IsIndepSet (I:Set V) := fun _ hx _ hy _ => (small hx hy).1
      have eq : rect M.clipped.cost I I = rect M.cost I I :=
        sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
          simp [clipped,(small hx hy).1,min_eq_right (small hx hy).2.le]
      rw [eq]
      linarith only [cap I sub ind]
    push Not at good
    obtain ⟨x,hx,y,hy,h⟩ := good
    have ne : y ≠ x := by
      intro e
      subst y
      rw [M.clipped.diag] at h
      norm_num at h
    have sum : 1 ≤ ∑ z ∈ I.erase x, M.clipped.cost x z :=
      h.trans (single_le_sum (f:=M.clipped.cost x) (fun z _ => M.clipped.nn _ _)
        (mem_erase.mpr ⟨ne,hy⟩))
    have bound := ih _ (erase_ssubset hx) ((erase_subset ..).trans sub)
    have eq := rect_insert M.clipped.sym M.clipped.diag (notMem_erase x I)
    rw [insert_erase hx] at eq
    have card : ((I.erase x).card : ℝ) + 1 = I.card := by exact_mod_cast card_erase_add_one hx
    linarith only [bound,eq,sum,card]

def crossPrice (Y : Finset V) (J : Finset ι) (H : ι → Finset V) : ℝ :=
  M.ρ^2 * (∑ i ∈ J, rect M.clipped.cost (H i) (Y \ H i)) / 2

lemma crossPrice_nn : 0 ≤ M.crossPrice Y J H :=
  div_nonneg (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => M.clipped.nn ..)) (by norm_num)

lemma links_le (rows : Rows Y J H) {A : ι → Finset V} (ks : K ⊆ J)
    (sub : ∀ i ∈ K, A i ⊆ H i) :
    M.ρ^2 * links M.clipped.cost K A (fun _ _ => 1) (fun _ _ => 1) / 2 ≤
      M.crossPrice Y J H := by
  have out : K.biUnion A ⊆ Y := by
    rw [← rows.cover]
    exact biUnion_subset.mpr fun i hi => (sub i hi).trans (subset_biUnion_of_mem H (ks hi))
  have sep : (K:Set ι).PairwiseDisjoint A := fun i hi j hj n =>
    (rows.sep (ks hi) (ks hj) n).mono (sub i hi) (sub j hj)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by norm_num)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ks
    (f:=fun i => rect M.clipped.cost (H i) (Y \ H i))
    (fun i _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => M.clipped.nn ..))
  refine sum_le_sum fun i hi => ?_
  let f := fun x y => if y ∉ H i then M.clipped.cost x y else 0
  have nn (x y) : 0 ≤ f x y := by
    unfold f
    split
    · exact M.clipped.nn ..
    exact le_rfl
  calc
    _ ≤ ∑ j ∈ K, rect f (A i) (A j) := by
      refine sum_le_sum fun j hj => ?_
      unfold offPair
      split
      · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn ..
      rename_i n
      simp only [pair,avg,one_mul]
      refine sum_le_sum fun x _ => sum_le_sum fun y hy => ?_
      have no : y ∉ H i := fun h =>
        disjoint_left.mp (rows.sep (ks hi) (ks hj) n) h (sub j hj hy)
      simp [f,no]
    _ = rect f (A i) (K.biUnion A) := by
      unfold rect
      simp only [sum_biUnion sep]
      rw [sum_comm]
    _ ≤ rect f (H i) Y := by
      refine le_trans (b:=rect f (A i) Y) ?_
        (sum_le_sum_of_subset_of_nonneg (sub i hi) (fun _ _ _ => sum_nonneg fun _ _ => nn ..))
      exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg out (fun _ _ _ => nn ..)
    _ = rect M.clipped.cost (H i) (Y \ H i) := by
      simp only [f,rect,← sum_filter,← sdiff_eq_filter]

/-- Choose one representative per list. The prescribed set contributes
its own internal price and the average cost of reaching the lists. -/
lemma extend_price (rows : Rows Y J H)
    (cap : ∀ I ⊆ Y, M.G.IsIndepSet (I : Set V) → (I.card:ℝ) - rect M.cost I I / 2 ≤ J.card)
    {T : Finset V} (ty : T ⊆ Y) {A : ι → Finset V} (ks : K ⊆ J)
    (sub : ∀ i ∈ K, A i ⊆ H i) (out : ∀ i ∈ K, Disjoint (A i) T)
    (sizes : T.card + K.card = J.card+1) {d : ℝ} (dp : 0 < d)
    (large : ∀ i ∈ K, d ≤ M.mass (A i)) :
    1 ≤ rect M.clipped.cost T T / 2 +
      (M.ρ*(∑ x ∈ K.biUnion A, ∑ y ∈ T, M.clipped.cost x y))/d +
      M.crossPrice Y J H/d^2 := by
  let f := fun x => ∑ y ∈ T, M.clipped.cost x y
  have nn (x) : 0 ≤ f x := sum_nonneg fun _ _ => M.clipped.nn ..
  have sep : (K:Set ι).PairwiseDisjoint A := fun i hi j hj n =>
    (rows.sep (ks hi) (ks hj) n).mono (sub i hi) (sub j hj)
  have large' (i) (hi : i ∈ K) : d ≤ M.clipped.ρ * ∑ _ ∈ A i, (1:ℝ) := by
    simpa [mass,clipped] using large i hi
  obtain ⟨B,b,card,bill⟩ := M.clipped.sample K A sep (fun _ => 1) f
    (fun _ => zero_le_one) nn dp dp large' (fun i hi j hj _ => add_le_add (large' i hi) (large' j hj))
  have by' : B ⊆ Y := by
    rw [← rows.cover]
    exact b.trans (biUnion_subset.mpr fun i hi => (sub i hi).trans (subset_biUnion_of_mem H (ks hi)))
  have dis : Disjoint B T := ((disjoint_biUnion_left _ _ _).mpr out).mono_left b
  have split := decomp M.clipped.cost M.clipped.sym (show B ⊆ T ∪ B from subset_union_right)
  rw [union_sdiff_cancel_right dis.symm] at split
  have cost := M.clipped_cap cap (T ∪ B) (union_subset ty by')
  rw [card_union_of_disjoint dis.symm,card,sizes,Nat.cast_add,Nat.cast_one,split.1] at cost
  have lower : 1 ≤ rect M.clipped.cost T T / 2 + M.clipped.bill f B := by
    change 1 ≤ _ + (rect M.clipped.cost B T + rect M.clipped.cost B B/2)
    linarith only [cost,split.2]
  rw [add_assoc]
  refine lower.trans (add_le_add le_rfl (bill.trans (add_le_add ?_ ?_)))
  · simp only [f,clipped,one_mul]
    exact le_rfl
  change M.ρ^2 * _ / (d*d) / 2 ≤ _
  rw [div_right_comm,← pow_two]
  exact div_le_div_of_nonneg_right (M.links_le rows ks sub) (sq_nonneg _)

lemma weight_nn : 0 ≤ M.weight Y x :=
  mul_nonneg M.pos.le (sum_nonneg fun _ _ => M.mild_nn ..)

/-- Sampling nonneighbors of a prescribed point, including one choice
from its own row. The move inequality controls all other lists. -/
theorem one_point (rows : Rows Y J H)
    (cap : ∀ I ⊆ Y, M.G.IsIndepSet (I : Set V) → (I.card:ℝ) - rect M.cost I I / 2 ≤ J.card)
    (hi : i ∈ J) (hx : x ∈ H i)
    (move : ∀ j ∈ J, i ≠ j → M.miss (H i) x ≤ M.miss (H j) x) :
    M.miss (H i) x ^2 ≤ M.crossPrice Y J H + M.weight Y x*M.miss (H i) x := by
  let d := M.miss (H i) x
  have d0 : 0 ≤ d := by
    dsimp only [d]
    rw [← M.safe_one]
    exact M.mass_nn _
  rcases d0.eq_or_lt with z|dp
  · change d^2 ≤ _ + _ * d
    rw [← z]
    simpa using (M.crossPrice_nn (Y:=Y) (J:=J) (H:=H))
  let A := fun j => M.safe (H j) {x}
  have ty : ({x} : Finset V) ⊆ Y := by
    rw [← rows.cover]
    exact singleton_subset_iff.mpr (mem_biUnion.mpr ⟨i,hi,hx⟩)
  have fresh (j) (_ : j ∈ J) : Disjoint (A j) {x} := by
    refine disjoint_singleton_right.mpr fun a => ?_
    exact (M.safe_mem.mp a).2 x (mem_singleton_self _) (Or.inl rfl)
  have large (j) (hj : j ∈ J) : d ≤ M.mass (A j) := by
    dsimp only [A]
    rw [M.safe_one]
    rcases eq_or_ne i j with rfl|ne
    · exact le_rfl
    exact move j hj ne
  have bound := M.extend_price rows cap ty Subset.rfl
    (A:=A) (fun _ _ => M.safe_sub ..) fresh (by simp [add_comm]) dp large
  have total : M.ρ * (∑ z ∈ J.biUnion A, ∑ y ∈ ({x} : Finset V), M.clipped.cost z y) ≤
      M.weight Y x := by
    have subset : J.biUnion A ⊆ Y := by
      rw [← rows.cover]
      exact biUnion_subset.mpr fun j hj => (M.safe_sub ..).trans (subset_biUnion_of_mem H hj)
    unfold weight
    refine mul_le_mul_of_nonneg_left ?_ M.pos.le
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg subset
      (f:=M.mild x) (fun _ _ _ => M.mild_nn ..))
    refine sum_le_sum fun z hz => ?_
    obtain ⟨j,_,a⟩ := mem_biUnion.mp hz
    have no := (M.safe_mem.mp a).2 x (mem_singleton_self _)
    rw [sum_singleton,M.clipped.sym, M.clip_nonedge (show ¬M.G.Adj x z from fun e => no (.inr e))]
  have zero : rect M.clipped.cost {x} {x} = 0 := by simp [rect,M.clipped.diag]
  rw [zero,zero_div,zero_add] at bound
  have h := bound.trans (add_le_add (div_le_div_of_nonneg_right total dp.le) le_rfl)
  field_simp at h
  change d^2 ≤ M.crossPrice Y J H + M.weight Y x*d
  linarith only [h]

def exposure (Y T : Finset V) (q : ℝ) (x : V) : ℝ :=
  min 1 (M.clipped.pay (Y \ T) x / q)

lemma exposure_nn (Y T : Finset V) {q : ℝ} (qp : 0 < q) (x : V) :
    0 ≤ M.exposure Y T q x :=
  le_min zero_le_one (div_nonneg (mul_nonneg M.pos.le
    (sum_nonneg fun _ _ => M.clipped.nn ..)) qp.le)

lemma exposure_le (Y T : Finset V) (q : ℝ) (x : V) :
    M.exposure Y T q x ≤ 1 := min_le_left ..

/-- Two nonadjacent prescribed points in one row need either a direct
penalty, substantial contacts with other rows or expensive cross pairs. -/
theorem two_point (rows : Rows Y J H)
    (cap : ∀ I ⊆ Y, M.G.IsIndepSet (I : Set V) → (I.card:ℝ) - rect M.cost I I / 2 ≤ J.card)
    {q : ℝ} (qp : 0 < q) (mass : ∀ j ∈ J, q ≤ M.mass (H j))
    (hi : i ∈ J) (hx : x ∈ H i) (hy : y ∈ H i) (ne : x ≠ y) (na : ¬M.G.Adj x y) :
    1 - M.crossPrice Y J H / q^2 ≤
      M.mild x y + M.exposure Y (H i) q x + M.exposure Y (H i) q y := by
  have sub : H i ⊆ Y := by rw [← rows.cover]; exact subset_biUnion_of_mem H hi
  have pair : ({x,y} : Finset V) ⊆ H i :=
    insert_subset hx (singleton_subset_iff.mpr hy)
  have out (j) (hj : j ∈ J.erase i) : Disjoint (H j) {x,y} :=
    (rows.sep (mem_of_mem_erase hj) hi (mem_erase.mp hj).1).mono_right pair
  have sz : ({x,y} : Finset V).card+(J.erase i).card = J.card+1 := by
    have := card_erase_add_one hi
    rw [card_insert_of_notMem (by simpa using ne),card_singleton]
    omega
  have ext := M.extend_price rows cap (pair.trans sub) (erase_subset i J)
    (A:=H) (fun _ _ => Subset.rfl) out sz qp (fun j hj => mass j (mem_of_mem_erase hj))
  have sub' : (J.erase i).biUnion H ⊆ Y \ H i := by
    intro z hz
    obtain ⟨j,hj,a⟩ := mem_biUnion.mp hz
    refine mem_sdiff.mpr ⟨?_,fun t =>
      disjoint_left.mp (rows.sep (mem_of_mem_erase hj) hi (mem_erase.mp hj).1) a t⟩
    rw [← rows.cover]
    exact mem_biUnion.mpr ⟨j,mem_of_mem_erase hj,a⟩
  have bound : M.ρ * (∑ z ∈ (J.erase i).biUnion H,
      ∑ t ∈ ({x,y}:Finset V), M.clipped.cost z t) ≤
      M.clipped.pay (Y \ H i) x + M.clipped.pay (Y \ H i) y := by
    unfold pay
    rw [← mul_add,← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ M.pos.le
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub'
      (f:=fun z => M.clipped.cost x z + M.clipped.cost y z)
      (fun _ _ _ => add_nonneg (M.clipped.nn ..) (M.clipped.nn ..)))
    refine sum_le_sum fun z _ => ?_
    rw [sum_insert (by simpa using ne),sum_singleton,M.clipped.sym z x,M.clipped.sym z y]
  have edge : rect M.clipped.cost {x,y} {x,y}/2 = M.mild x y := by
    rw [rect_insert M.clipped.sym M.clipped.diag (by simpa using ne)]
    simp [rect,M.clipped.diag,M.clip_nonedge na]
  have a := M.mild_nn x y
  have b := div_nonneg (M.crossPrice_nn (Y:=Y) (J:=J) (H:=H)) (sq_nonneg q)
  rcases le_total (M.clipped.pay (Y \ H i) x/q) 1 with cx|cx
  · rw [exposure,min_eq_right cx]
    rcases le_total (M.clipped.pay (Y \ H i) y/q) 1 with cy|cy
    · rw [exposure,min_eq_right cy]
      have c := div_le_div_of_nonneg_right bound qp.le
      rw [add_div] at c
      rw [edge] at ext
      linarith only [c,ext]
    rw [exposure,min_eq_left cy]
    have px := M.exposure_nn Y (H i) qp x
    rw [exposure,min_eq_right cx] at px
    linarith only [a,b,px]
  rw [exposure,min_eq_left cx]
  linarith only [a,b,M.exposure_nn Y (H i) qp y]

/-- All four quantities below count unordered pairs. -/
def missMass (J : Finset ι) (H : ι → Finset V) : ℝ :=
  (∑ i ∈ J, M.W (H i))/2

def innerPrice (J : Finset ι) (H : ι → Finset V) : ℝ :=
  M.ρ^2 * (∑ i ∈ J, rect M.mild (H i) (H i)) / 2

def outerPrice (Y : Finset V) (J : Finset ι) (H : ι → Finset V) : ℝ :=
  M.ρ^2 * (∑ i ∈ J, rect M.mild (H i) (Y \ H i)) / 2

def price (Y : Finset V) : ℝ :=
  M.ρ^2 * rect M.cost Y Y / 2

lemma clipped_total (rows : Rows Y J H) :
    M.innerPrice J H + M.outerPrice Y J H ≤ M.price Y := by
  have eq : (∑ i ∈ J, rect M.mild (H i) (H i)) +
      (∑ i ∈ J, rect M.mild (H i) (Y \ H i)) = rect M.mild Y Y := by
    rw [← sum_add_distrib]
    conv => rhs; unfold rect; lhs; rw [← rows.cover]
    rw [sum_biUnion rows.sep]
    refine sum_congr rfl fun i hi => ?_
    have sub : H i ⊆ Y := by rw [← rows.cover]; exact subset_biUnion_of_mem H hi
    unfold rect
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => (add_comm ..).trans (sum_sdiff sub)
  unfold innerPrice outerPrice price
  rw [← add_div,← mul_add,eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => M.mild_le ..) (sq_nonneg _)) (by norm_num)

lemma crossPrice_le (rows : Rows Y J H) :
    M.crossPrice Y J H ≤ M.missMass J H - (M.phi Y-J.card)/2 + M.outerPrice Y J H := by
  have cross := M.row_cross rows (U:=M.missMass J H) (by unfold missMass; linarith)
  refine le_trans ?_ (add_le_add cross le_rfl)
  unfold crossPrice outerPrice Model.cross
  rw [← mul_sum,← add_div,← mul_add,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => ?_) (sq_nonneg _)) (by norm_num)
  unfold rect
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases adj : M.G.Adj x y
  · simp [clipped,mild,cl,adj,touch]
  rw [M.clip_nonedge adj]
  exact le_add_of_nonneg_left (by unfold cl; split <;> norm_num)

/-- The initial lower scale bounds both types of penalties and the surviving
cross-part conflicts. This applies to any partition with the given cap. -/
theorem price_budget (rows : Rows Y J H) {U : ℝ}
    (pre : 4.53 * M.price Y ≤ U + (M.phi Y-J.card)/2) :
    4.53*M.innerPrice J H + 3.53*M.outerPrice Y J H + M.crossPrice Y J H ≤
      M.missMass J H + U := by
  linarith only [M.clipped_total rows,M.crossPrice_le rows,pre]

lemma exposure_sum (Y : Finset V) (J : Finset ι) (H : ι → Finset V)
    {q : ℝ} :
    M.ρ*(∑ i ∈ J, ∑ x ∈ H i, M.exposure Y (H i) q x) ≤ 2*M.crossPrice Y J H/q := by
  have a := mul_le_mul_of_nonneg_left (sum_le_sum (s:=J) fun i _ =>
    sum_le_sum (s:=H i) fun x _ => min_le_right (1:ℝ) (M.clipped.pay (Y \ H i) x/q)) M.pos.le
  refine a.trans_eq ?_
  simp only [pay,← sum_div,← mul_sum,crossPrice,rect,show M.clipped.ρ=M.ρ from rfl]
  ring

lemma miss_sum_rows (J : Finset ι) (H : ι → Finset V) :
    M.ρ * (∑ i ∈ J, ∑ x ∈ H i, M.miss (H i) x) = 2*M.missMass J H := by
  unfold missMass
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [miss,mass,deg,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,W,rect]
  ring

lemma miss_linear {A Z z C w τ : ℝ} (an : 0 ≤ A) (ac : A ≤ C) (wn : 0 ≤ w)
    (one : A^2 ≤ Z+w*A) (zp : 0 < z) (square : Z ≤ z^2) (t : τ ≤ 1)
    (size : C ≤ τ*(C+z)) :
    A ≤ min A z + τ*w := by
  have s : A ≤ τ*(A+z) := by
    linarith only [size,mul_nonneg (sub_nonneg.mpr ac) (sub_nonneg.mpr t)]
  have pos := add_pos_of_nonneg_of_pos an zp
  have tn : 0 ≤ τ := nonneg_of_mul_nonneg_left (an.trans s) pos
  rcases le_total A z with a|a
  · rw [min_eq_left a]
    exact le_add_of_nonneg_right (mul_nonneg tn wn)
  rw [min_eq_right a]
  apply le_of_mul_le_mul_right _ pos
  linarith only [one,square,mul_le_mul_of_nonneg_right s wn]

end CaseA.Model
