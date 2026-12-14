module
public import New617.Excess
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Refinement
set_option maxHeartbeats 1200000
variable {V ι : Type*} (M : Model V)
variable {Y : Finset V} {H : ι → Finset V} {J : Finset ι} {i : ι} {x y : V}
variable {τ t κ l : ℝ}

structure Toll (τ t κ l : ℝ) : Prop where
  tp : 0 < τ
  th : τ ≤ 1
  tn : 0 ≤ t
  ln : 0 ≤ l
  side : l ≤ τ
  out : 3.53*t ≥ 2*τ-l
  kn : 0 ≤ κ
  method : 1+τ ≤ 4.53*t ∨ (1+τ-4.53*t)^2 ≤ 4*τ*κ

/-- Both the linear and the quadratic choice permit a common edge charge. -/
lemma Toll.scalar (r : Toll τ t κ l) {u v b : ℝ}
    (un : 0 ≤ u) (uh : u ≤ 1) (vn : 0 ≤ v) (vh : v ≤ 1) (bn : 0 ≤ b) (bh : b ≤ 1) :
    τ*(b*(u+v)) ≤ 3.53*t*b+l*(u*v) ∧
    ∀ c : ℝ, c ≤ 1 → c ≤ b+u+v →
      c+τ*(b*(u+v)) ≤ u+v+(4.53*t*b+κ+l*(u*v)) := by
  have t0 := r.tp
  have pn := mul_nonneg t0.le bn
  have phi : τ*b ≤ 1 := (mul_le_of_le_one_left bn r.th).trans bh
  have cmp : τ*(b*(u+v)) ≤ 3.53*t*b+l*(u*v) := by
    have w := mul_nonneg (sub_nonneg.mpr uh) (sub_nonneg.mpr vh)
    have slack := mul_nonneg (sub_nonneg.mpr r.side) bn
    linarith only [mul_nonneg (mul_nonneg r.ln bn) w, mul_le_mul_of_nonneg_left uh slack,
      mul_le_mul_of_nonneg_left vh slack, mul_le_mul_of_nonneg_right r.out bn,
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (mul_nonneg un vn) bh) r.ln]
  refine ⟨cmp,?_⟩
  intro c hc cost
  rcases le_total c (u+v) with h|h
  · linarith only [h,cmp,mul_nonneg r.tn bn,r.kn]
  have quadratic : (1+τ-4.53*t)*b-τ*b^2 ≤ κ := by
    rcases r.method with ins|ins
    · linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ins) bn,
        mul_nonneg t0.le (sq_nonneg b),r.kn]
    apply le_of_mul_le_mul_left _ (show 0 < 4*τ by positivity)
    linarith only [sq_nonneg (2*τ*b-(1+τ-4.53*t)),ins]
  linarith only [quadratic,mul_nonneg (sub_nonneg.mpr phi) (sub_nonneg.mpr cost),
    mul_le_mul_of_nonneg_left hc pn,mul_nonneg r.ln (mul_nonneg un vn)]

lemma mild_top (x y : V) : M.mild x y ≤ 1 := by
  unfold mild
  split
  · exact zero_le_one
  exact min_le_left ..

lemma miss_edge_zero (h : touch M.G x y) : M.mild x y = 0 := by
  rcases h with rfl|e
  · simp [mild,M.diag]
  simp [mild,e]

variable {q : ℝ}
lemma pair_charge (rows : Rows Y J H)
    (cap : ∀ I ⊆ Y, M.G.IsIndepSet (I : Set V) → (I.card:ℝ) - rect M.cost I I / 2 ≤ J.card)
    (qp : 0 < q) (mass : ∀ j ∈ J, q ≤ M.mass (H j))
    (r : Toll τ t κ l) (x y : V) :
    let u := v M Y J H q
    let b := missEdge M J H
    (1-M.crossPrice Y J H/q^2)*b x y + τ*(M.mild x y*(u x+u y)) ≤
      b x y*(u x+u y) +
        ((4.53*t*internal J H M.mild x y + 3.53*t*external J H M.mild x y) +
          κ*b x y + l*(u x*u y)) := by
  dsimp only
  have a := r.scalar (M.exposure_nn Y (own Y J H x) qp x) (M.exposure_le ..)
    (M.exposure_nn Y (own Y J H y) qp y) (M.exposure_le ..) (M.mild_nn x y) (mild_top M x y)
  by_cases both : together J H x y
  · simp only [missEdge,internal,external,ite_eq_left both]
    by_cases edge : touch M.G x y
    · have p := mul_nonneg r.ln (mul_nonneg (M.exposure_nn Y (own Y J H x) qp x)
        (M.exposure_nn Y (own Y J H y) qp y))
      simpa [miss_edge_zero M edge,cl,edge,v] using p
    have low : 1-M.crossPrice Y J H/q^2 ≤ 1 :=
      sub_le_self _ (div_nonneg M.crossPrice_nn (sq_nonneg _))
    obtain ⟨i,hi,hx,hy⟩ := both
    have bound := M.two_point rows cap qp mass hi hx hy
      (fun e => edge (.inl e)) (fun e => edge (.inr e))
    have e1 := own_eq rows hi hx
    have e2 := own_eq rows hi hy
    have r' := a.2 _ low (by rw [e1,e2]; exact bound)
    simp only [cl,ite_eq_right edge,v]
    linarith only [r']
  simp only [missEdge,internal,external,ite_eq_right both,v]
  linarith only [a.1]

lemma charge_total (rows : Rows Y J H)
    (cap : ∀ I ⊆ Y, M.G.IsIndepSet (I : Set V) → (I.card:ℝ) - rect M.cost I I / 2 ≤ J.card)
    (qp : 0 < q) (mass : ∀ j ∈ J, q ≤ M.mass (H j)) (r : Toll τ t κ l) :
    let u := v M Y J H q
    (1-M.crossPrice Y J H/q^2)*M.missMass J H +
      τ*total M Y (fun x => u x*M.weight Y x) ≤
      total M Y (fun x => u x*A M Y J H x) +
        (4.53*t*M.innerPrice J H + 3.53*t*M.outerPrice Y J H +
          κ*M.missMass J H + l*((total M Y u)^2/2)) := by
  have h := pairs_mono M (Y:=Y) (fun x _ y _ => pair_charge M rows cap qp mass r x y)
  simp only [pairs_add,pairs_scale,pairs_prod,pairs_miss M rows,internal_sum M rows,
    external_sum M rows,pairs_incidence M Y M.mild (v M Y J H q) (mild_sym M),
    pairs_incidence M Y (missEdge M J H) (v M Y J H q) (missEdge_sym M),A_local] at h
  exact h

/-- The two charge estimates combined with the one-point and overlap estimates. -/
theorem aggregate (rows : Rows Y J H)
    (cap : ∀ I ⊆ Y, M.G.IsIndepSet (I : Set V) → (I.card:ℝ) - rect M.cost I I / 2 ≤ J.card)
    {C U z : ℝ} (pre : 4.53*M.price Y ≤ U+(M.phi Y-J.card)/2)
    (qp : 0 < q) (mass : ∀ j ∈ J, q ≤ M.mass (H j)) (high : ∀ j ∈ J, M.mass (H j) ≤ C)
    (move : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x ∈ H i, M.miss (H i) x ≤ M.miss (H j) x)
    (r : Toll τ t κ l) (zp : 0 < z) (square : M.crossPrice Y J H ≤ z^2)
    (size : C ≤ τ*(C+z))
    {h E : ℝ} (hp : 0 < h) (hz : h < z) (ep : 0 < E) (em : 3.4*M.missMass J H ≤ E)
    (eh : 0.6^3*2*E ≤ 27*1.4^2*h^2) :
    let μ := M.missMass J H
    let Z := M.crossPrice Y J H
    (1-Z/q^2)*μ ≤ min (2*z*Z) ((z+h)*Z+1.4^2*μ^2/(2*(z-h)))/q + t*(μ+U-Z) + κ*μ + 2*l*Z^2/q^2 := by
  dsimp only
  let u := v M Y J H q
  let a := fun x => min (A M Y J H x) z
  have un (x : V) : 0 ≤ u x := M.exposure_nn Y (own Y J H x) qp x
  have vn : 0 ≤ total M Y u := mul_nonneg M.pos.le (sum_nonneg fun x _ => un x)
  have cmp : total M Y (fun x => u x*A M Y J H x) ≤
      total M Y (fun x => a x*u x) + τ*total M Y (fun x => u x*M.weight Y x) := by
    rw [← total_scale,← total_add]
    apply tot_mono
    intro x hx
    have b : A M Y J H x ≤ a x + τ*M.weight Y x := by
      rw [← rows.cover] at hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      have n : 0 ≤ M.deg (H i) x :=
        mul_nonneg M.pos.le (sum_nonneg fun y _ => by unfold cl; split <;> norm_num)
      have an := A_nn M (Y:=Y) (J:=J) (H:=H) x
      dsimp only [a,A] at *
      rw [own_eq rows hi hx] at an ⊢
      exact miss_linear an ((sub_le_self _ n).trans (high i hi)) M.weight_nn
        (M.one_point rows cap hi hx fun j hj ne => move i hi j hj ne x hx) zp square r.th size
    linarith only [mul_le_mul_of_nonneg_left b (un x)]
  have ov := tail_overlap M rows qp hp hz ep em eh a (fun _ _ => le_min (A_nn M _) zp.le)
    (fun _ _ => min_le_right ..) (fun _ _ => min_le_left ..)
  have ag := charge_total M rows cap qp mass r
  dsimp only at ag
  have lv := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ vn (total_v M rows (q:=q)) 2) (show (0:ℝ) ≤ 2 by norm_num)) r.ln
  rw [div_pow,show l*((2*M.crossPrice Y J H)^2/q^2/2) =
    2*l*(M.crossPrice Y J H)^2/q^2 by ring] at lv
  dsimp only [u] at cmp lv
  linarith only [ag,cmp,ov,mul_le_mul_of_nonneg_left (M.price_budget rows pre) r.tn,lv]

end CaseA.Model.Refinement
