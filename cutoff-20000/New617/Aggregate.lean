module
public import New617.Extension
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model
set_option maxHeartbeats 1000000
variable {V ι : Type*} (M : Model V)
variable {Y : Finset V} {H : ι → Finset V} {J : Finset ι} {i : ι} {x y : V}

namespace Refinement
def total (Y : Finset V) (a : V → ℝ) : ℝ := M.ρ * ∑ x ∈ Y, a x
def pairs (Y : Finset V) (b : V → V → ℝ) : ℝ := M.ρ^2*rect b Y Y/2
def localMass (Y : Finset V) (b : V → V → ℝ) (x : V) : ℝ :=
  M.ρ * ∑ y ∈ Y, b x y

lemma tot_mono {a b : V → ℝ} (h : ∀ x ∈ Y, a x ≤ b x) :
    total M Y a ≤ total M Y b := mul_le_mul_of_nonneg_left (sum_le_sum h) M.pos.le
lemma pairs_mono {a b : V → V → ℝ} (h : ∀ x ∈ Y, ∀ y ∈ Y, a x y ≤ b x y) :
    pairs M Y a ≤ pairs M Y b :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_le_sum fun x hx => sum_le_sum (h x hx)) (sq_nonneg _)) (by norm_num)
lemma total_add (Y : Finset V) (a b : V → ℝ) :
    total M Y (fun x => a x + b x) = total M Y a + total M Y b := by
  simp only [total,sum_add_distrib,mul_add]
lemma total_scale (Y : Finset V) (a : V → ℝ) (t : ℝ) :
    total M Y (fun x => t * a x) = t * total M Y a := by
  simp only [total,← mul_sum]
  ring
lemma pairs_add (Y : Finset V) (a b : V → V → ℝ) :
    pairs M Y (fun x y => a x y + b x y) = pairs M Y a + pairs M Y b := by
  simp only [pairs,rect,sum_add_distrib,mul_add,add_div]
lemma pairs_scale (Y : Finset V) (a : V → V → ℝ) (t : ℝ) :
    pairs M Y (fun x y => t * a x y) = t * pairs M Y a := by
  simp only [pairs,rect,← mul_sum]
  ring
lemma pairs_prod (Y : Finset V) (a : V → ℝ) :
    pairs M Y (fun x y => a x * a y) = (total M Y a)^2/2 := by
  simp only [pairs,rect,← mul_sum,← sum_mul,total]
  ring
lemma pairs_incidence (Y : Finset V) (b : V → V → ℝ) (a : V → ℝ)
    (sym : ∀ x y, b x y = b y x) :
    pairs M Y (fun x y => b x y * (a x + a y)) =
      total M Y (fun x => a x * localMass M Y b x) := by
  have flip : (∑ x ∈ Y, ∑ y ∈ Y, b x y * a y) =
      ∑ x ∈ Y, ∑ y ∈ Y, b x y * a x := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [sym y x]
  simp only [pairs,rect,mul_add,sum_add_distrib,flip,localMass,total,← sum_mul]
  simp only [← mul_sum,mul_left_comm (a _) M.ρ,mul_comm (a _)]
  ring

def together (J : Finset ι) (H : ι → Finset V) (x y : V) : Prop :=
  ∃ i ∈ J, x ∈ H i ∧ y ∈ H i
lemma swap (J : Finset ι) (H : ι → Finset V) (x y : V) :
    together J H x y ↔ together J H y x := by
  simp only [together, and_comm (a:=x ∈ H _)]
def own (Y : Finset V) (J : Finset ι) (H : ι → Finset V) (x : V) : Finset V :=
  Y.filter (together J H x)

lemma belongs (rows : Rows Y J H) (hi : i ∈ J) (hx : x ∈ H i) :
    together J H x y ↔ y ∈ H i := by
  constructor
  · rintro ⟨j,hj,t,u⟩
    have eq : i = j := by_contra fun ne => disjoint_left.mp (rows.sep hi hj ne) hx t
    exact eq.symm ▸ u
  exact fun hy => ⟨i,hi,hx,hy⟩
lemma own_eq (rows : Rows Y J H) (hi : i ∈ J) (hx : x ∈ H i) :
    own Y J H x = H i := by
  ext y
  rw [own,mem_filter,belongs rows hi hx]
  exact and_iff_right_of_imp fun hy => by rw [← rows.cover]; exact mem_biUnion.mpr ⟨i,hi,hy⟩

def missEdge (J : Finset ι) (H : ι → Finset V) (x y : V) : ℝ :=
  if together J H x y then 1-M.cl x y else 0
def external (J : Finset ι) (H : ι → Finset V) (b : V → V → ℝ) (x y : V) : ℝ :=
  if together J H x y then 0 else b x y
def internal (J : Finset ι) (H : ι → Finset V) (b : V → V → ℝ) (x y : V) : ℝ :=
  if together J H x y then b x y else 0
def A (Y : Finset V) (J : Finset ι) (H : ι → Finset V) (x : V) : ℝ :=
  M.miss (own Y J H x) x
def v (Y : Finset V) (J : Finset ι) (H : ι → Finset V) (q : ℝ) (x : V) : ℝ :=
  M.exposure Y (own Y J H x) q x

lemma missEdge_sym (x y : V) : missEdge M J H x y = missEdge M J H y x := by
  simp only [missEdge,swap J H x y, M.clsym x y]
lemma external_sym (b : V → V → ℝ) (sym : ∀ x y, b x y = b y x) (x y : V) :
    external J H b x y = external J H b y x := by
  simp only [external,swap J H x y,sym x y]
lemma mild_sym (x y : V) : M.mild x y = M.mild y x := by
  simp only [mild,M.G.adj_comm (v:=x),M.sym x y]

lemma ext_local (Y : Finset V) (J : Finset ι) (H : ι → Finset V) (x : V) :
    localMass M Y (external J H M.clipped.cost) x =
      M.clipped.pay (Y \ own Y J H x) x := by
  change M.ρ * _ = M.ρ * _
  congr 1
  rw [sdiff_eq_filter,sum_filter]
  refine sum_congr rfl fun y hy => ?_
  simp [own,external,hy,ite_not]

lemma A_local (Y : Finset V) (J : Finset ι) (H : ι → Finset V) (x : V) :
    localMass M Y (missEdge M J H) x = A M Y J H x := by
  rw [A,M.miss_sum,own,sum_filter];rfl

lemma A_nn (x : V) : 0 ≤ A M Y J H x := by
  rw [A,← M.safe_one];exact M.mass_nn _

lemma external_sum (rows : Rows Y J H) (b : V → V → ℝ) :
    pairs M Y (external J H b) =
      M.ρ^2 * (∑ i ∈ J, rect b (H i) (Y \ H i)) / 2 := by
  unfold pairs rect
  conv => lhs; enter [1,2,1]; rw [← rows.cover]
  rw [sum_biUnion rows.sep]
  refine congrArg (fun t => M.ρ^2*t/2)
    (sum_congr rfl fun i hi => sum_congr rfl fun x hx => ?_)
  rw [sdiff_eq_filter,sum_filter]
  exact sum_congr rfl fun y _ => by simp [external,belongs rows hi hx,ite_not]

lemma internal_sum (rows : Rows Y J H) (b : V → V → ℝ) :
    pairs M Y (internal J H b) = M.ρ^2 * (∑ i ∈ J, rect b (H i) (H i)) / 2 := by
  unfold pairs rect
  conv => lhs; enter [1,2,1]; rw [← rows.cover]
  rw [sum_biUnion rows.sep]
  refine congrArg (fun t => M.ρ^2*t/2)
    (sum_congr rfl fun i hi => sum_congr rfl fun x hx => ?_)
  rw [← own_eq rows hi hx,own,sum_filter]
  rfl

lemma total_miss (rows : Rows Y J H) :
    total M Y (A M Y J H) = 2*M.missMass J H := by
  unfold total
  conv => lhs; enter [2,1]; rw [← rows.cover]
  rw [sum_biUnion rows.sep,← M.miss_sum_rows]
  exact congrArg (fun t => M.ρ*t) (sum_congr rfl fun i hi =>
    sum_congr rfl fun x hx => by rw [A,own_eq rows hi hx])

lemma pairs_miss (rows : Rows Y J H) :
    pairs M Y (missEdge M J H) = M.missMass J H := by
  have h := total_miss M rows
  simp only [← A_local,total,localMass,← mul_sum] at h
  unfold pairs rect
  linarith only [h]

lemma total_v (rows : Rows Y J H) {q : ℝ} :
    total M Y (v M Y J H q) ≤ 2*M.crossPrice Y J H / q := by
  unfold total
  conv => lhs; enter [2,1]; rw [← rows.cover]
  rw [sum_biUnion rows.sep]
  refine le_trans ?_ (M.exposure_sum Y J H)
  exact le_of_eq (congrArg (fun t => M.ρ*t) (sum_congr rfl fun i hi =>
    sum_congr rfl fun x hx => by rw [v,own_eq rows hi hx]))

/-- Charging both endpoints of each cross-row pair gives the option
of paying once plus a product correction. -/
theorem overlap (rows : Rows Y J H) {z q : ℝ} (zp : 0 < z) (qp : 0 < q)
    (a : V → ℝ) (nn : ∀ x ∈ Y, 0 ≤ a x) (small : ∀ x ∈ Y, a x ≤ z)
    (bound : ∀ x ∈ Y, a x ≤ A M Y J H x) :
    total M Y (fun x => a x * v M Y J H q x) ≤
      min (2*z*M.crossPrice Y J H)
        (z*M.crossPrice Y J H + 2*M.missMass J H^2 / z) / q := by
  let b := external J H M.clipped.cost
  have eb : pairs M Y b = M.crossPrice Y J H := external_sum M rows _
  have bn (x y) : 0 ≤ b x y := by
    unfold b external
    split
    · exact le_rfl
    exact M.clipped.nn ..
  have bh (x y) : b x y ≤ 1 := by
    unfold b external
    split
    · exact zero_le_one
    exact M.clipped_le ..
  rw [le_div_iff₀ qp,← eb,total,mul_assoc,sum_mul]
  change total M Y (fun x => a x * v M Y J H q x * q) ≤ _
  refine le_trans (b:=total M Y (fun x => a x * localMass M Y b x))
    (tot_mono M (fun x hx => ?_)) ?_
  · rw [mul_assoc,ext_local]
    exact mul_le_mul_of_nonneg_left
      ((le_div_iff₀ qp).mp (min_le_right ..)) (nn x hx)
  rw [← pairs_incidence M Y b a (external_sym _ M.clipped.sym)]
  refine le_min ?_ ?_
  · rw [← pairs_scale]
    refine pairs_mono M fun x hx y hy => ?_
    linarith only [mul_le_mul_of_nonneg_left (add_le_add (small x hx) (small y hy)) (bn x y)]
  have prod : pairs M Y (fun x y => (1/z)*(A M Y J H x*A M Y J H y)) =
      2*M.missMass J H^2 / z := by
    rw [pairs_scale,pairs_prod,total_miss M rows]
    ring
  rw [← prod,← pairs_scale,← pairs_add]
  refine pairs_mono M fun x hx y hy => ?_
  have f : a x+a y ≤ z+(1/z)*(A M Y J H x*A M Y J H y) := by
    apply le_of_mul_le_mul_left _ zp
    have g := mul_le_mul (bound x hx) (bound y hy) (nn y hy) (A_nn M x)
    rw [mul_add z z,← mul_assoc z (1/z),mul_one_div_cancel zp.ne']
    linarith only [mul_nonneg (sub_nonneg.mpr (small x hx)) (sub_nonneg.mpr (small y hy)),g]
  have n := mul_nonneg (one_div_nonneg.mpr zp.le)
    (mul_nonneg (A_nn (Y:=Y) (J:=J) (H:=H) M x) (A_nn (Y:=Y) (J:=J) (H:=H) M y))
  linarith only [mul_le_mul_of_nonneg_left f (bn x y),mul_le_of_le_one_left n (bh x y)]

/-- The total exposure of missed pairs must cover all but the direct
penalties and the cost of conflicts among the sampled rows. -/
lemma necessary (rows : Rows Y J H)
    (cap : ∀ I ⊆ Y, M.G.IsIndepSet (I : Set V) → (I.card:ℝ) - rect M.cost I I / 2 ≤ J.card)
    {q : ℝ} (qp : 0 < q) (mass : ∀ j ∈ J, q ≤ M.mass (H j)) :
    (1-M.crossPrice Y J H/q^2)*M.missMass J H ≤
      M.innerPrice J H + total M Y (fun x => A M Y J H x * v M Y J H q x) := by
  have inter : M.innerPrice J H = pairs M Y (internal J H M.mild) := (internal_sum M rows _).symm
  have w := pairs_incidence M Y (missEdge M J H) (v M Y J H q) (missEdge_sym M)
  simp only [A_local,mul_comm (v M Y J H q _)] at w
  rw [inter,← w,← pairs_miss M rows,← pairs_scale,← pairs_add]
  refine pairs_mono M fun x _ y _ => ?_
  by_cases same : together J H x y
  · simp only [internal,missEdge,ite_eq_left same]
    obtain ⟨i,hi,hx,hy⟩ := same
    by_cases edge : touch M.G x y
    · simpa [cl,edge] using M.mild_nn x y
    have h := M.two_point rows cap qp mass hi hx hy
      (fun e => edge (.inl e)) (fun e => edge (.inr e))
    simp only [v,own_eq rows hi hx,own_eq rows hi hy,cl,ite_eq_right edge]
    linarith only [h]
  simp [internal,missEdge,same]

lemma miss_nonneg (J : Finset ι) (H : ι → Finset V) :
    0 ≤ M.missMass J H := div_nonneg (sum_nonneg fun _ _ => M.nonW _) (by norm_num)

/-- Direct beta estimate with the cross-row overlap term. -/
theorem direct_beta (rows : Rows Y J H)
    (cap : ∀ I ⊆ Y, M.G.IsIndepSet (I : Set V) → (I.card:ℝ) - rect M.cost I I / 2 ≤ J.card)
    {C q : ℝ} (qp : 0 < q) (qc : q ≤ C)
    (mass : ∀ j ∈ J, q ≤ M.mass (H j)) (high : ∀ j ∈ J, M.mass (H j) ≤ C) :
    (1-M.crossPrice Y J H/q^2)*M.missMass J H ≤
      M.innerPrice J H + (C*M.crossPrice Y J H + 2*M.missMass J H^2/C)/q := by
  refine (necessary M rows cap qp mass).trans (add_le_add le_rfl ?_)
  refine (overlap M rows (qp.trans_le qc) qp (A M Y J H) (fun _ _ => A_nn M _) ?_
    (fun _ _ => le_rfl)).trans (div_le_div_of_nonneg_right (min_le_right ..) qp.le)
  intro x hx
  rw [← rows.cover] at hx
  obtain ⟨i,hi,a⟩ := mem_biUnion.mp hx
  rw [A,own_eq rows hi a,miss]
  have n : 0 ≤ M.deg (H i) x :=
    mul_nonneg M.pos.le (sum_nonneg fun y _ => by unfold cl; split <;> norm_num)
  exact (sub_le_self _ n).trans (high i hi)

lemma beta_algebra {Z μ I P b F C q D ξ : ℝ} (qp : 0 < q) (qc : q ≤ C)
    (zn : 0 ≤ Z) (inn : 0 ≤ I) (mn : 0 ≤ μ) (md : μ ≤ D)
    (direct : (1-Z/q^2)*μ ≤ I+(C*Z+2*μ^2/C)/q)
    (budget : I+Z ≤ μ-b+P)
    (factor : C/q+D/q^2 ≤ F)
    (fee : (F-1)*D + 2*D^2/(q*C) ≤ F*ξ) : b ≤ P+ξ := by
  have cp := qp.trans_le qc
  have dn := mn.trans md
  have f1 : 1 ≤ F := (le_add_of_le_of_nonneg ((one_le_div qp).mpr qc)
    (div_nonneg dn (sq_nonneg _))).trans factor
  have fp : 0 < F := zero_lt_one.trans_le f1
  have h : μ ≤ I+(C/q+μ/q^2)*Z+2*μ^2/(q*C) := by
    field_simp at direct ⊢
    linarith only [direct]
  have fx := mul_le_mul_of_nonneg_right
    ((add_le_add le_rfl (div_le_div_of_nonneg_right md (sq_nonneg q))).trans factor) zn
  have fi := mul_le_mul_of_nonneg_right f1 inn
  have fx' := mul_le_mul_of_nonneg_left budget fp.le
  have up := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mn md 2) (show (0:ℝ) ≤ 2 by norm_num)) (mul_pos qp cp).le
  apply le_of_mul_le_mul_left _ fp
  linarith only [h,fx,fi,fx',up,fee,mul_le_mul_of_nonneg_left md (sub_nonneg.mpr f1)]

/-- The same partition may be tested with a fresh routing and its own scale. -/
theorem beta_bound (rows : Rows Y J H)
    (cap : ∀ I ⊆ Y, M.G.IsIndepSet (I : Set V) → (I.card:ℝ) - rect M.cost I I / 2 ≤ J.card)
    {C q D F ξ L U : ℝ} (qp : 0 < q) (qc : q ≤ C)
    (mass : ∀ j ∈ J, q ≤ M.mass (H j)) (high : ∀ j ∈ J, M.mass (H j) ≤ C)
    (small : M.missMass J H ≤ D)
    (factor : C/q+D/q^2 ≤ F)
    (fee : (F-1)*D + 2*D^2/(q*C) ≤ F*ξ)
    (lp : 0 ≤ L) (pre : L*M.price Y ≤ U + (M.phi Y-J.card)/2) :
    (L-1)*((M.phi Y-J.card)/2) ≤ U+L*ξ := by
  have inn : 0 ≤ M.innerPrice J H := div_nonneg (mul_nonneg (sq_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => M.mild_nn ..)) (by norm_num)
  have bound : M.innerPrice J H + M.crossPrice Y J H ≤
      M.missMass J H - (M.phi Y-J.card)/2 + M.price Y := by
    linarith only [M.clipped_total rows,M.crossPrice_le rows]
  have h := beta_algebra qp qc (M.crossPrice_nn) inn (miss_nonneg M J H) small
    (direct_beta M rows cap qp qc mass high) bound factor fee
  linarith only [pre,mul_le_mul_of_nonneg_left h lp]

end Refinement
end CaseA.Model
