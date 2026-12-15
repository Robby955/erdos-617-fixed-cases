module
public import New617.Charge

@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Refinement.Multi
set_option maxHeartbeats 2200000

variable {q C z τ c t t₃ e l a b : ℝ}

def g (a b u : ℝ) := u*(a-b*u)
def f (a b u : ℝ) := g a b u*u

/-- Write s = u+v and p = uv. The price slack is affine in p and in the
local nonedge cost r separately, with degree at most four after substitution. -/
def inside (τ t t₃ l a b s r p : ℝ) := ((4*t+3*t₃)*r-1+(1-τ*r)*(a*s^2-b*s^3)) +
    ((1-τ*r)*(3*b*s-2*a)+l)*p

def outside (q z τ t t₃ e l a b s r p : ℝ) :=
    (e+(3*t+2*t₃)*r-z/q*(a*s-b*s^2)-τ*r*(a*s^2-b*s^3)) +
    (l-z/q*(2*b)-τ*r*(3*b*s-2*a))*p

structure Cubic (q C z τ c t t₃ e l a b : ℝ) : Prop where
  qp : 0 < q
  tn : 0 ≤ t
  t₃n : 0 ≤ t₃
  zp : 0 < z
  top : τ ≤ 1
  size : C ≤ τ*(C+z)
  gap : c ≤ 1-z^2/q^2
  th : 1 ≤ (4*t+3*t₃)
  ln : 0 ≤ l
  bn : 0 ≤ b
  ab : b ≤ a
  i0 : ∀ s, 0 ≤ s → s ≤ c → 0 ≤ inside τ t t₃ l a b s (c-s) 0
  i1 : ∀ s, 0 ≤ s → s ≤ c → 0 ≤ inside τ t t₃ l a b s (c-s) (s^2/4)
  i2 : ∀ s, c ≤ s → s ≤ 1 → 0 ≤ inside τ t t₃ l a b s 0 0
  i3 : ∀ s, c ≤ s → s ≤ 1 → 0 ≤ inside τ t t₃ l a b s 0 (s^2/4)
  i4 : ∀ s, 1 ≤ s → s ≤ 2 → 0 ≤ inside τ t t₃ l a b s 0 (s-1)
  i5 : ∀ s, 1 ≤ s → s ≤ 2 → 0 ≤ inside τ t t₃ l a b s 0 (s^2/4)
  o0 : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ outside q z τ t t₃ e l a b s 0 0
  o1 : ∀ s, 1 ≤ s → s ≤ 2 → 0 ≤ outside q z τ t t₃ e l a b s 0 (s-1)
  o2 : ∀ s, 0 ≤ s → s ≤ 2 → 0 ≤ outside q z τ t t₃ e l a b s 0 (s^2/4)
  o3 : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ outside q z τ t t₃ e l a b s 1 0
  o4 : ∀ s, 1 ≤ s → s ≤ 2 → 0 ≤ outside q z τ t t₃ e l a b s 1 (s-1)
  o5 : ∀ s, 0 ≤ s → s ≤ 2 → 0 ≤ outside q z τ t t₃ e l a b s 1 (s^2/4)

lemma affine {p x y α β : ℝ} (lo : x ≤ p) (hi : p ≤ y)
    (L : 0 ≤ α + β*x) (R : 0 ≤ α + β*y) : 0 ≤ α + β*p := by
  rcases le_total 0 β with h|h
  · exact L.trans (by gcongr)
  exact R.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left hi h))

lemma Cubic.gnn (w : Cubic q C z τ c t t₃ e l a b) {u : ℝ} (un : 0 ≤ u) (ut : u ≤ 1) :
    0 ≤ g a b u := mul_nonneg un (sub_nonneg.mpr ((mul_le_of_le_one_right w.bn ut).trans w.ab))

lemma Cubic.scalar (w : Cubic q C z τ c t t₃ e l a b) {u v r : ℝ}
    (un : 0 ≤ u) (ut : u ≤ 1) (vn : 0 ≤ v) (vt : v ≤ 1) (rn : 0 ≤ r) (rt : r ≤ 1) :
    let A := f a b u + f a b v
    let B := z/q*g a b u + z/q*g a b v
    B ≤ e+l*(u*v) ∧ B+τ*A ≤ e+(3*t+2*t₃)+l*(u*v) ∧
    (c ≤ r+u+v → 1+τ*(r*A) ≤ A+(4*t+3*t₃)*r+l*(u*v)) := by
  let s := u+v
  have sn : 0 ≤ s := add_nonneg un vn
  have sh : s ≤ 2 := by unfold s; linarith only [ut,vt]
  have pl : s-1 ≤ u*v := by unfold s; linarith only [mul_nonneg (sub_nonneg.mpr ut) (sub_nonneg.mpr vt)]
  have pn := mul_nonneg un vn
  have ph : u*v ≤ s^2/4 := by unfold s; linarith only [sq_nonneg (u-v)]
  have o : 0 ≤ outside q z τ t t₃ e l a b s 0 (u*v) := by
    rcases le_total s 1 with h|h
    · exact affine pn ph (w.o0 s sn h) (w.o2 s sn sh)
    exact affine pl ph (w.o1 s h sh) (w.o2 s sn sh)
  have p : 0 ≤ outside q z τ t t₃ e l a b s 1 (u*v) := by
    rcases le_total s 1 with h|h
    · exact affine pn ph (w.o3 s sn h) (w.o5 s sn sh)
    exact affine pl ph (w.o4 s h sh) (w.o5 s sn sh)
  dsimp only [outside,s,f,g] at o p ⊢
  refine ⟨by linarith only [o],by linarith only [p],?_⟩
  intro hc
  have low : ∃ r₀, r₀ ≤ r ∧ 0 ≤ inside τ t t₃ l a b s r₀ (u*v) := by
    rcases le_total s c with h|h
    · exact ⟨c-s,by unfold s;linarith only [hc],affine pn ph (w.i0 s sn h) (w.i1 s sn h)⟩
    refine ⟨0,rn,?_⟩
    rcases le_total s 1 with k|k
    · exact affine pn ph (w.i2 s h k) (w.i3 s h k)
    exact affine pl ph (w.i4 s k sh) (w.i5 s k sh)
  obtain ⟨r₀,hr,h⟩ := low
  have an := add_nonneg (mul_nonneg (w.gnn un ut) un) (mul_nonneg (w.gnn vn vt) vn)
  rcases le_total (τ*(f a b u+f a b v)) ((4*t+3*t₃)) with he|he
  · have cmp := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hr)
    dsimp only [inside,s,f,g] at cmp h
    linarith only [cmp,h]
  have cmp := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr rt)
  have ta := mul_le_of_le_one_left an w.top
  dsimp only [f,g] at cmp ta
  linarith only [cmp,ta,w.th,mul_nonneg w.ln pn]

variable {V ι : Type*} (M : Model V)
variable {Y : Finset V} {H : ι → Finset V} {J : Finset ι}

lemma pair_bound (rows : Rows Y J H)
    (cap : ∀ I ⊆ Y, M.G.IsIndepSet (I : Set V) → (I.card:ℝ) - rect M.cost I I / 2 ≤ J.card)
    (mass : ∀ j ∈ J, q ≤ M.mass (H j)) (w : Cubic q C z τ c t t₃ e l a b)
    (square : M.crossPrice Y J H ≤ z^2) (x y : V) :
    let u := v M Y J H q
    let L := fun x => f a b (u x)
    let P := fun x => z/q*g a b (u x)
    let D := missEdge M J H
    let E := external J H M.clipped.cost
    D x y + E x y*(P x+P y) + τ*(M.mild x y*(L x+L y)) ≤
      D x y*(L x+L y) + (4*t+3*t₃)*internal J H M.mild x y + (3*t+2*t₃)*external J H M.mild x y +
      e*E x y + l*(u x*u y) := by
  dsimp only [v]
  have qp := w.qp
  have un := M.exposure_nn Y (own Y J H x) qp x
  have vn := M.exposure_nn Y (own Y J H y) qp y
  have cmp := w.scalar un (M.exposure_le ..) vn (M.exposure_le ..) (M.mild_nn x y) (mild_top M x y)
  dsimp only at cmp
  have pn := mul_nonneg w.ln (mul_nonneg un vn)
  by_cases both : together J H x y
  · simp only [missEdge,internal,external,ite_eq_left both]
    by_cases edge : touch M.G x y
    · simpa [miss_edge_zero M edge,cl,edge] using pn
    obtain ⟨i,hi,hx,hy⟩ := both
    have bound := M.two_point rows cap qp mass hi hx hy
      (fun e => edge (.inl e)) (fun e => edge (.inr e))
    have h := cmp.2.2 (by
      rw [own_eq rows hi hx,own_eq rows hi hy]
      exact le_trans w.gap ((sub_le_sub_left (div_le_div_of_nonneg_right square (sq_nonneg _)) _).trans bound))
    simp only [cl,ite_eq_right edge]
    linarith only [h]
  simp only [missEdge,internal,external,ite_eq_right both]
  by_cases adj : M.G.Adj x y
  · simpa [mild,clipped,adj] using cmp.1
  rw [M.clip_nonedge adj]
  linarith only [mul_le_mul_of_nonneg_left cmp.2.1 (M.mild_nn x y),
    mul_le_of_le_one_right pn (mild_top M x y)]

/-- Assign f(u) to each endpoint of an internal missing pair and
z g(u)/q to each endpoint of a cross pair. Since f(u)=u g(u), the
second payment covers the constant term in the one-point estimate. -/
theorem aggregate (rows : Rows Y J H)
    (cap : ∀ I ⊆ Y, M.G.IsIndepSet (I : Set V) → (I.card:ℝ) - rect M.cost I I / 2 ≤ J.card)
    {U : ℝ} (pre : 4*M.price Y ≤ U+(M.phi Y-J.card)/2)
    (aux : 3*M.price Y ≤ 0.84*U+(M.phi Y-J.card)/2)
    (mass : ∀ j ∈ J, q ≤ M.mass (H j)) (high : ∀ j ∈ J, M.mass (H j) ≤ C)
    (move : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x ∈ H i, M.miss (H i) x ≤ M.miss (H j) x)
    (w : Cubic q C z τ c t t₃ e l a b) (square : M.crossPrice Y J H ≤ z^2) :
    let μ := M.missMass J H
    let Z := M.crossPrice Y J H
    μ ≤ t*(μ+U-Z) + t₃*(μ+0.84*U-Z) + e*Z + 2*l*Z^2/q^2 := by
  dsimp only
  let u := v M Y J H q
  let L := fun x => f a b (u x)
  let P := fun x => z/q*g a b (u x)
  let E := external J H M.clipped.cost
  have ag : M.missMass J H + total M Y (fun x => P x*localMass M Y E x) +
      τ*total M Y (fun x => L x*M.weight Y x) ≤
      total M Y (fun x => L x*A M Y J H x) + (4*t+3*t₃)*M.innerPrice J H + (3*t+2*t₃)*M.outerPrice Y J H +
      e*M.crossPrice Y J H + l*((total M Y u)^2/2) := by
    have h := pairs_mono M (Y:=Y) (fun x _ y _ => pair_bound M rows cap mass w square x y)
    simp only [pairs_add,pairs_scale,pairs_prod,pairs_miss M rows,internal_sum M rows,
      external_sum M rows] at h
    rw [pairs_incidence M Y M.mild L (mild_sym M),
      pairs_incidence M Y (missEdge M J H) L (missEdge_sym M),
      pairs_incidence M Y E P (external_sym _ M.clipped.sym)] at h
    simp only [A_local] at h
    exact h
  have qp := w.qp
  have un (x : V) : 0 ≤ u x := M.exposure_nn Y (own Y J H x) qp x
  have vn : 0 ≤ total M Y u := mul_nonneg M.pos.le (sum_nonneg fun x _ => un x)
  have cmp : total M Y (fun x => L x*A M Y J H x) ≤
      total M Y (fun x => P x*localMass M Y E x) + τ*total M Y (fun x => L x*M.weight Y x) := by
    rw [← total_scale,← total_add]
    apply tot_mono
    intro x hx
    have bnd : A M Y J H x ≤ z + τ*M.weight Y x := by
      rw [← rows.cover] at hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      have n : 0 ≤ M.deg (H i) x :=
        mul_nonneg M.pos.le (sum_nonneg fun y _ => by unfold cl; split <;> norm_num)
      have an := A_nn M (Y:=Y) (J:=J) (H:=H) x
      dsimp only [A] at an ⊢
      rw [own_eq rows hi hx] at an ⊢
      exact (miss_linear an ((sub_le_self _ n).trans (high i hi)) M.weight_nn
        (M.one_point rows cap hi hx fun j hj ne => move i hi j hj ne x hx) w.zp square w.top w.size).trans
        (add_le_add (min_le_right ..) le_rfl)
    have gu := w.gnn (un x) (M.exposure_le ..)
    have e1 : u x ≤ localMass M Y E x / q := by
      dsimp only [E]
      rw [ext_local]
      exact min_le_right ..
    have cmp := mul_le_mul_of_nonneg_left e1 (mul_nonneg w.zp.le gu)
    have bnd' := mul_le_mul_of_nonneg_left bnd (mul_nonneg gu (un x))
    dsimp only [L,P,f]
    norm_num [div_eq_mul_inv] at cmp ⊢
    linarith only [cmp,bnd']
  have lv := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ vn (total_v M rows (q:=q)) 2) (show (0:ℝ) ≤ 2 by norm_num)) w.ln
  rw [div_pow,show l*((2*M.crossPrice Y J H)^2/q^2/2) =
    2*l*(M.crossPrice Y J H)^2/q^2 by ring] at lv
  have p₄ : 4*M.innerPrice J H + 3*M.outerPrice Y J H + M.crossPrice Y J H ≤
      M.missMass J H + U := by
    linarith only [M.clipped_total rows,M.crossPrice_le rows,pre]
  have p₃ : 3*M.innerPrice J H + 2*M.outerPrice Y J H + M.crossPrice Y J H ≤
      M.missMass J H + 0.84*U := by
    linarith only [M.clipped_total rows,M.crossPrice_le rows,aux]
  linarith only [ag,cmp,mul_le_mul_of_nonneg_left p₄ w.tn,
    mul_le_mul_of_nonneg_left p₃ w.t₃n,lv]

/-- A degree-four polynomial with nonnegative coefficients in the
Bernstein basis of [x,y] is nonnegative throughout that interval. -/
lemma cert {s x y P : ℝ} (lo : x ≤ s) (hi : s ≤ y) (gap : x < y) (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (eq : (y-x)^4*P = a*(y-s)^4+b*(y-s)^3*(s-x)+c*(y-s)^2*(s-x)^2+
      d*(y-s)*(s-x)^3+e*(s-x)^4) : 0 ≤ P := by
  have xl := sub_nonneg.mpr lo
  have hx := sub_nonneg.mpr hi
  apply nonneg_of_mul_nonneg_right _ (pow_pos (sub_pos.mpr gap) 4)
  rw [eq]
  positivity
set_option maxHeartbeats 8000000

lemma band0 : Cubic 0.915 1.053 0.24254 0.81279 0.92973 0.449672 0 0.30126 1.05622 3.009218 1.99227 := by
  constructor <;> first | norm_num; done | intro s low high
  · unfold inside
    rcases le_total s 0.464865 with high|low
    ·
      apply cert low high (by norm_num) (2100919357/3125000000) (11581435499/6250000000) (336841183594460627876592213/200000000000000000000000000) (5562441442243703378278121652853/8000000000000000000000000000000) (1859443571127939301156277392853/16000000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (1859443571127939301156277392853/16000000000000000000000000000000) (1875332842268053826346987918559/8000000000000000000000000000000) (1206160771925738229635143658559/4000000000000000000000000000000) (518037941879072184854433132853/2000000000000000000000000000000) (6063533344848041/100000000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    rcases le_total s 0.657527 with high|low
    ·
      apply cert low high (by norm_num) (2100919357/3125000000) (47077839137/31250000000) (7588039401687465361932461213/10000000000000000000000000000) (1475530499691115871885962888647/4000000000000000000000000000000000) (3683639482822361610922646635617/40000000000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (3683639482822361610922646635617/40000000000000000000000000000000000) (1472596906192982022843579269649/4000000000000000000000000000000000) (52200123398237153454425616303851/400000000000000000000000000000000) (10440035225883034346530532790883/40000000000000000000000000000000) (51421659494027868041/400000000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (6063533344848041/100000000000000000000) (3040092517839168041/100000000000000000000) (97824038531179/1250000000000000) (3243347049/50000000000) (4237/250000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (51421659494027868041/400000000000000000000) (261823218787205208041/400000000000000000000) (23884459386958867/20000000000000000) (187763114223/200000000000) (541193/2000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (4237/250000) (281003/250000) (3139783/500000) (3631309/500000) (522529/250000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (541193/2000000) (6251023/2000000) (8027417/1000000) (3631309/500000) (522529/250000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.755223 with high|low
    ·
      apply cert low high (by norm_num) (15063/50000) (4595064693439837/7625000000000000) (459846079963793073447/1525000000000000000000) (169671931841973447/762500000000000000000) (84702587858273447/1525000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (84702587858273447/1525000000000000000000) (507956150392920341/2287500000000000000000) (48760387236949073447/1525000000000000000000) (484218362622727/7625000000000000) (362529151/11437500000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (362529151/11437500000) (1762974473/4575000000) (2847866369/1906250000) (44804408969/22875000000) (4679956651/5718750000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.755211 with high|low
    ·
      apply cert low high (by norm_num) (15063/50000) (4595137679013209/7625000000000000) (919765267493868772053/3050000000000000000000) (368660085943372053/1525000000000000000000) (184124283301572053/3050000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (184124283301572053/3050000000000000000000) (1102710819168116159/4575000000000000000000) (2496894788775652772053/3050000000000000000000) (12480801632615439/7625000000000000) (4679956651/5718750000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (412569/250000) (132753860657/22875000000) (17052297339229/3050000000000) (99594653643/50000000000) (2535224230891/4575000000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (2535224230891/4575000000000) (2830956188741/1143750000000) (6657556462793/3050000000000) (7100752863797/9150000000000) (1176321130891/2287500000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 1.564152 with high|low
    ·
      apply cert low high (by norm_num) (412569/250000) (5102505056656661/953125000000000) (424973415794901993181869/95312500000000000000000) (4800989046885142089426800367/4765625000000000000000000000) (1200246977923347430333350367/4765625000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (1200246977923347430333350367/4765625000000000000000000000) (14402962786123057158014651101/14296875000000000000000000000) (41460857016335508549191/23828125000000000000000) (571367984680454407/381250000000000000) (1176321130891/2287500000000)
      <;> first | norm_num; done | ring

lemma band1 : Cubic 0.915 1.053 0.27617 0.79223 0.9089 0 0.768547 0.335397 0.979585 2.685458 1.622708 := by
  constructor <;> first | norm_num; done | intro s low high
  · unfold inside
    apply cert low high (by norm_num) (10955971049/10000000000) (22867913147/10000000000) (45391515439489586282577/50000000000000000000000) (148502564177225676592433011/250000000000000000000000000) (14526680376987/250000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    rcases le_total s 0.844031 with high|low
    ·
      apply cert low high (by norm_num) (10955971049/10000000000) (2436355940729/1000000000000) (1177723541061535531338607057/1000000000000000000000000000) (92318506584972681484565867429/1000000000000000000000000000000000) (2336923558645142285936372160009/100000000000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (2336923558645142285936372160009/100000000000000000000000000000000000) (93565975295270197507295873013/1000000000000000000000000000000000) (70963378203984615053762634747/10000000000000000000000000000000) (1396864038388819671700404231/100000000000000000000000000000) (6936808409384487/1000000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (14526680376987/250000000000000000) (19646250206911987/250000000000000000) (11048627145307/50000000000000) (256494561/1250000000) (251/4000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (6936808409384487/1000000000000000000) (199069605014926987/1000000000000000000) (223833500062217/400000000000000) (10987984071/20000000000) (727793/4000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (251/4000) (246117/200000) (6000713/1000000) (6937963/1000000) (421017/200000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (727793/4000000) (214881/80000) (29347769/4000000) (6937963/1000000) (421017/200000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.827462 with high|low
    ·
      apply cert low high (by norm_num) (335397/1000000) (15346791825185317/22875000000000000) (1919538811525918806949/5718750000000000000000) (595064581424931949/2859375000000000000000) (297680183260306949/5718750000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (297680183260306949/5718750000000000000000) (595422042064431949/2859375000000000000000) (85167319493476806949/5718750000000000000000) (671811309870433/22875000000000000) (357029/24400000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (357029/24400000) (10411584457/45750000000) (49625340539/45750000000) (70693645207/45750000000) (41080613/61000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.827446 with high|low
    ·
      apply cert low high (by norm_num) (335397/1000000) (15347088482359661/22875000000000000) (7678892935043491103597/22875000000000000000000) (2672961503999603597/11437500000000000000000) (1335095324169103597/22875000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (1335095324169103597/22875000000000000000000) (2666264134838603597/11437500000000000000000) (15411889645566847103597/22875000000000000000000) (505133148977399/375000000000000) (41080613/61000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (1872491/1000000) (305583706207/45750000000) (65565271927039/9150000000000) (1754771628329/571875000000) (17318727247/24400000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (17318727247/24400000000) (275248642619/91500000000) (28622260582789/9150000000000) (3102718643441/2287500000000) (6425274047/12200000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (1872491/1000000) (134250779707/22875000000) (18646995352039/4575000000000) (86655109477/142968750000) (6425274047/12200000000)
      <;> first | norm_num; done | ring

lemma band2 : Cubic 0.915 1.053 0.29045 0.78381 0.89923 0 0.838247 0.355309 1.023639 2.686551 1.612266 := by
  constructor <;> first | norm_num; done | intro s low high
  · unfold inside
    apply cert low high (by norm_num) (126133054943/100000000000) (278399164829/100000000000) (142522418380241147567051223/100000000000000000000000000) (3644530606644508924768439816593/5000000000000000000000000000000) (28279927479876889/500000000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    rcases le_total s 0.897644 with high|low
    ·
      apply cert low high (by norm_num) (126133054943/100000000000) (696995006879/250000000000) (1652057681469784273975886727/1250000000000000000000000000) (47890223770984731493839885049/312500000000000000000000000000000) (60091725041878962488094850859/1562500000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (60091725041878962488094850859/1562500000000000000000000000000000) (96147407285352041046085967561/625000000000000000000000000000000) (58720116154849838483229057873/250000000000000000000000000000000) (16208739064126926680218339763/100000000000000000000000000000000) (85168143305376889/2000000000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (28279927479876889/500000000000000000000) (46494984387756726889/500000000000000000000) (2617450548405537/10000000000000000) (1519354037/6250000000) (14857/200000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (85168143305376889/2000000000000000000000) (382922914519407726889/2000000000000000000000) (23173054460722047/40000000000000000) (58402623833/100000000000) (31379/160000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (14857/200000) (1320779/1000000) (3101589/500000) (7128893/1000000) (2172209/1000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (31379/160000) (1386823/500000) (6027369/800000) (7128893/1000000) (2172209/1000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.83316 with high|low
    ·
      apply cert low high (by norm_num) (355309/1000000) (108384818648263/152500000000000) (677794478206485459/1906250000000000000) (194691051554209/953125000000000000) (97355749910459/1906250000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (97355749910459/1906250000000000000) (194715594579209/953125000000000000) (27740246691085459/1906250000000000000) (4376129825147/152500000000000) (17442209/1220000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (17442209/1220000000) (1390983827/6100000000) (6771569609/6100000000) (9719031917/6100000000) (425123509/610000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.833131 with high|low
    ·
      apply cert low high (by norm_num) (355309/1000000) (4335543605619857/6100000000000000) (1084659256655569960757/3050000000000000000000) (386452440677210757/1525000000000000000000) (193001035712960757/3050000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (193001035712960757/3050000000000000000000) (385371291971210757/1525000000000000000000) (2126580027060745960757/3050000000000000000000) (8503239661025033/6100000000000000) (425123509/610000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (2031803/1000000) (44373934947/6100000000) (49034651649209/6100000000000) (5558030989881/1525000000000) (1035481791463/1220000000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (1035481791463/1220000000000) (1087588773813/305000000000) (24467709293099/6100000000000) (756147518049/381250000000) (420501751463/610000000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (2031803/1000000) (19585938347/3050000000) (14974755699209/3050000000000) (922081314881/762500000000) (420501751463/610000000000)
      <;> first | norm_num; done | ring

lemma band3 : Cubic 0.945 1.032 0.16939 0.85901 0.96786 0.349959 0 0.242603 1.670894 4.088545 3.088475 := by
  constructor <;> first | norm_num; done | intro s low high
  · unfold inside
    rcases le_total s 0.427341 with high|low
    ·
      apply cert low high (by norm_num) (4435565887/12500000000) (205293441941/250000000000) (460334050824377743024997703/1000000000000000000000000000) (21995859470184081319349693020267/200000000000000000000000000000000) (109978686379680021049272804806261/4000000000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (109978686379680021049272804806261/4000000000000000000000000000000000) (21995582719474591915814908118659/200000000000000000000000000000000) (6374970787978092014111491379607/10000000000000000000000000000000) (405637533911198886461448612937/500000000000000000000000000000) (149020063641146677/5000000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    rcases le_total s 0.442483 with high|low
    ·
      apply cert low high (by norm_num) (4435565887/12500000000) (199994362763/250000000000) (840257988754156755136043207/2000000000000000000000000000) (450402809138475858569210412549/800000000000000000000000000000000) (2251799340720507641960891688061/16000000000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (2251799340720507641960891688061/16000000000000000000000000000000000) (450308882658102286691551239093/800000000000000000000000000000000) (23677588945716205278405034674703/40000000000000000000000000000000) (2496586991476923989790414236671/2000000000000000000000000000000) (12124878284013368677/20000000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (149020063641146677/5000000000000000000) (473122875482906677/5000000000000000000) (781325384909/7812500000000) (352590869/10000000000) (7/100000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (12124878284013368677/20000000000000000000) (50168145621627350677/20000000000000000000) (38879857038756991/10000000000000000) (535139917399/200000000000) (2759509/4000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (7/100000) (835587/500000) (9101647/1000000) (10101577/1000000) (1335517/500000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (2759509/4000000) (21468579/4000000) (24215621/2000000) (10101577/1000000) (1335517/500000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.661904 with high|low
    ·
      apply cert low high (by norm_num) (242603/1000000) (573290009463881/1181250000000000) (512367951382168283/2109375000000000000) (1757825977409231/7382812500000000000) (293396234384327/4921875000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (293396234384327/4921875000000000000) (1761680658596731/7382812500000000000) (939687058087427981/14765625000000000000) (149785982962871/1181250000000000) (598579777/9450000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (598579777/9450000000) (1501157471/1260000000) (17708066119/4725000000) (78901080973/18900000000) (229601711/147656250)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.527602 with high|low
    ·
      apply cert low high (by norm_num) (242603/1000000) (5516440177113449/9450000000000000) (924141588559907312381/1890000000000000000000) (26606982203696087483/135000000000000000000) (3449056582019544903/70000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (3449056582019544903/70000000000000000000) (186249557770453612381/945000000000000000000) (3404526548738231312381/1890000000000000000000) (30320269308559259/9450000000000000) (229601711/147656250)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.851556 with high|low
    ·
      apply cert low high (by norm_num) (4039/3125) (7159703228070787/1575000000000000) (98104220412283959361531/26250000000000000000000) (40328374993651387423611791/62500000000000000000000000) (635172632934411003457892833/3937500000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (635172632934411003457892833/3937500000000000000000000000) (7622073115537378848430878499/11812500000000000000000000000) (31068030050793005438893/29531250000000000000000) (777023013475144507/945000000000000000) (480340938377/1890000000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (480340938377/1890000000000) (153926505767/78750000000) (5218210758023/3780000000000) (2142189031469/3780000000000) (837942168377/945000000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 1.34153 with high|low
    ·
      apply cert low high (by norm_num) (4039/3125) (7912972421935097/1890000000000000) (218859365312794054545491/75600000000000000000000) (2771099209681235268712867/3024000000000000000000000000) (98977399153464778438981/432000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (98977399153464778438981/432000000000000000000000000) (2771498703715328472112867/3024000000000000000000000000) (2200262566194327278149/3150000000000000000000) (598948543180414139/378000000000000000) (837942168377/945000000000)
      <;> first | norm_num; done | ring

lemma band4 : Cubic 0.945 1.032 0.18463 0.84825 0.96182 0.395999 0 0.236035 1.028445 3.417411 2.417341 := by
  constructor <;> first | norm_num; done | intro s low high
  · unfold inside
    rcases le_total s 0.566409 with high|low
    ·
      apply cert low high (by norm_num) (6543987909/12500000000) (299221635129/250000000000) (130285396397945277116462367/200000000000000000000000000) (50428804704349824671421470192007/200000000000000000000000000000000) (252144005725163409484709688865647/4000000000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (252144005725163409484709688865647/4000000000000000000000000000000000) (50428798660267872825052673313559/200000000000000000000000000000000) (5113641580639539818091162025941/10000000000000000000000000000000) (191462476386761817004550794853/500000000000000000000000000000) (1317938867796251289/125000000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    rcases le_total s 0.572061 with high|low
    ·
      apply cert low high (by norm_num) (6543987909/12500000000) (296983448781/250000000000) (243917262119631784769985447/400000000000000000000000000) (296884451594318623205947448523/800000000000000000000000000000000) (1485800686165095257265686152527/16000000000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (1485800686165095257265686152527/16000000000000000000000000000000000) (297347968528727446559946543211/800000000000000000000000000000000) (11334692831008996284590191983741/40000000000000000000000000000000) (1151534450243995643145989402057/2000000000000000000000000000000) (140424340775273051289/500000000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (1317938867796251289/125000000000000000000) (4627652230097651289/125000000000000000000) (26635275674007/625000000000000) (810436709/50000000000) (7/100000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (140424340775273051289/500000000000000000000) (601868760525051251289/500000000000000000000) (4816110330011391/2500000000000000) (273007358501/200000000000) (722963/2000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (7/100000) (41149/40000) (3251583/500000) (937887/125000) (405717/200000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (722963/2000000) (2851643/800000) (34710333/4000000) (937887/125000) (405717/200000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.706853 with high|low
    ·
      apply cert low high (by norm_num) (47207/200000) (2124851140084051/4500000000000000) (3190492129739645765821/13500000000000000000000) (1606999361416265821/6750000000000000000000) (802789235339765821/13500000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (802789235339765821/13500000000000000000000) (416108310337513361/1750000000000000000000) (3869096213574316360747/94500000000000000000000) (854806775495941/10500000000000000) (384101509/9450000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (384101509/9450000000) (49456453567/94500000000) (42488659261/23625000000) (68967991249/31500000000) (4128238759/4725000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.676808 with high|low
    ·
      apply cert low high (by norm_num) (47207/200000) (1938232626050969/3937500000000000) (846023080910206026733/2953125000000000000000) (59593095352865901733/1476562500000000000000) (29796719958752526733/2953125000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (29796719958752526733/2953125000000000000000) (59594113557849151733/1476562500000000000000) (909711839576713008911/984375000000000000000) (2982796134827539/1687500000000000) (4128238759/4725000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (44501/31250) (158396145569/31500000000) (622131438037/151200000000) (673249851859/756000000000) (28753196333/75600000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 1.70583 with high|low
    ·
      apply cert low high (by norm_num) (28753196333/75600000000) (2397563079461383/1350000000000000) (13887955033604511124913/7560000000000000000000) (21186790529932782381652579/36000000000000000000000000) (111230458936511797523404159/756000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (111230458936511797523404159/756000000000000000000000000) (444921516756230723596604159/756000000000000000000000000) (1981724612196341390183/1890000000000000000000) (73499894171881763/75600000000000000) (13800007733/37800000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 1.527663 with high|low
    ·
      apply cert low high (by norm_num) (44501/31250) (49099465759719749/10500000000000000) (546470358705404201535497/168000000000000000000000) (44290412317073202199064633/48000000000000000000000000000) (77467786443077344399452431/336000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (77467786443077344399452431/336000000000000000000000000000) (309821137362332477415452431/336000000000000000000000000000) (118016014606971983524643/378000000000000000000000) (511509388834375643/756000000000000000) (13800007733/37800000000)
      <;> first | norm_num; done | ring

lemma band5 : Cubic 0.945 1.032 0.1891 0.84514 0.95995 0.415714 0 0.234496 0.896315 3.239585 2.239515 := by
  constructor <;> first | norm_num; done | intro s low high
  · unfold inside
    rcases le_total s 0.681133 with high|low
    ·
      apply cert low high (by norm_num) (1490646543/2500000000) (156551046619/125000000000) (92659512920224993462932741/200000000000000000000000000) (57210072887820329420410786895173/200000000000000000000000000000000) (715125973112254009123894868782459/10000000000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (715125973112254009123894868782459/10000000000000000000000000000000000) (57210079879796248451723754352331/200000000000000000000000000000000) (1739239674914552382726313507593/4000000000000000000000000000000) (18874475459174355765792478193/80000000000000000000000000000) (6752920525335103/1600000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    rcases le_total s 0.620061 with high|low
    ·
      apply cert low high (by norm_num) (1490646543/2500000000) (169245289323/125000000000) (275203919401615752311736549/400000000000000000000000000) (268210461763145815184025786549/800000000000000000000000000000000) (3343077720993589942374728675739/40000000000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (3343077720993589942374728675739/40000000000000000000000000000000000) (267027294126238975258121899003/800000000000000000000000000000000) (3313227044440437092884834059977/16000000000000000000000000000000) (133442782346819165342077709281/320000000000000000000000000000) (1304750366828935103/6400000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (6752920525335103/1600000000000000000) (28838803665495103/1600000000000000000) (118003228563/5000000000000) (315743/32000000) (7/100000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (1304750366828935103/6400000000000000000) (5729656752272695103/6400000000000000000) (117035557393047/80000000000000) (3377745103/3200000000) (113597/400000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (7/100000) (179319/200000) (118579/20000) (86611/12500) (379291/200000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (113597/400000) (2515261/800000) (6314007/800000) (86611/12500) (379291/200000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.723278 with high|low
    ·
      apply cert low high (by norm_num) (3664/15625) (443310782173967/945000000000000) (36980332916367155311/157500000000000000000) (18877372875405311/78750000000000000000) (28296575134465933/472500000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (28296575134465933/472500000000000000000) (56578241199715933/236250000000000000000) (1820462748821718437/52500000000000000000) (65084092664261/945000000000000) (32485483/945000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (32485483/945000000) (728708167/1890000000) (146849071/105000000) (3360325919/1890000000) (690389921/945000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.723264 with high|low
    ·
      apply cert low high (by norm_num) (3664/15625) (4617909985951/9843750000000) (1719862037624173/7324218750000000) (13224996254047/51269531250000000) (9915729138883/153808593750000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (9915729138883/153808593750000000) (118924818567673/461425781250000000) (112417687229388883/153808593750000000) (14384391203633/9843750000000) (690389921/945000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (740819/500000) (9975972233/1890000000) (2932829977853/630000000000) (815818818179/630000000000) (412321466989/945000000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 1.748129 with high|low
    ·
      apply cert low high (by norm_num) (412321466989/945000000000) (521330398984441/270000000000000) (397545224121493865563591/210000000000000000000000) (143473806467662026177872981813/270000000000000000000000000000) (251079487093276393172791872691/1890000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (251079487093276393172791872691/1890000000000000000000000000000) (1004318387084834376588847872691/1890000000000000000000000000000) (72552727466021056600669/78750000000000000000000) (12248415657191579/15120000000000000) (135756349489/472500000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 1.585388 with high|low
    ·
      apply cert low high (by norm_num) (740819/500000) (330669585307813/67500000000000) (39287270083582073237411/11250000000000000000000) (562734748178296529823995797/5625000000000000000000000000) (422054196115029733355487391/16875000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (422054196115029733355487391/16875000000000000000000000000) (11817540447383206868360411737/118125000000000000000000000000) (1863637441368740832703/4921875000000000000000) (2233703196496697/3780000000000000) (135756349489/472500000000)
      <;> first | norm_num; done | ring

lemma band6 : Cubic 0.945 1.032 0.19249 0.8428 0.9585 0.188346 0.326677 0.23262 0.847118 3.081535 2.079288 := by
  constructor <;> first | norm_num; done | intro s low high
  · unfold inside
    rcases le_total s 0.47925 with high|low
    ·
      apply cert low high (by norm_num) (264591311/400000000) (1452139177/800000000) (25802696743823027163/16000000000000000000) (26704795592864031160367/40000000000000000000000) (9296090873638782206617/80000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (9296090873638782206617/80000000000000000000000) (10479567901691097666101/40000000000000000000000) (7915529393019383712351/20000000000000000000000) (3424978863020603252867/10000000000000000000000) (63577110707/1000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    rcases le_total s 0.660121 with high|low
    ·
      apply cert low high (by norm_num) (264591311/400000000) (300329893357/200000000000) (1514783334864681355803347/2000000000000000000000000) (1369955301899420363580848949/2500000000000000000000000000000) (171340248694003562449764416263/1250000000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (171340248694003562449764416263/1250000000000000000000000000000000) (1371068537374469480898052653/2500000000000000000000000000000) (776988106604361649704078581/5000000000000000000000000000) (3108099708066090022667279/10000000000000000000000000) (609404500739957/4000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (63577110707/1000000000000000) (7576491490457/1000000000000000) (69431461519/4000000000000) (12091951/1000000000) (2247/1000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (609404500739957/4000000000000000) (2757486139748957/4000000000000000) (4617807391009/4000000000000) (425078219/500000000) (9309/40000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (2247/1000000) (428053/500000) (5636371/1000000) (1658531/250000) (462903/250000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (9309/40000) (179783/62500) (1485263/200000) (1658531/250000) (462903/250000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.741007 with high|low
    ·
      apply cert low high (by norm_num) (11631/50000) (8795288515682899/18900000000000000) (917114116111990242037/3937500000000000000000) (468954961084304537/1968750000000000000000) (702953732346976111/11812500000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (702953732346976111/11812500000000000000000) (1405572832625913611/5906250000000000000000) (113268539086154242037/3937500000000000000000) (5391916899604463/94500000000000000) (2690337497/94500000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (2690337497/94500000000) (31497533773/94500000000) (13152754561/10500000000) (153018330767/94500000000) (31725367997/47250000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.740988 with high|low
    ·
      apply cert low high (by norm_num) (11631/50000) (81439943687577/175000000000000) (25478671649661342351/109375000000000000000) (14349442557904851/54687500000000000000) (7179540190092351/109375000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (7179540190092351/109375000000000000000) (55448187408418711/210937500000000000000) (661268835434846081159/984375000000000000000) (10576158877542541/7875000000000000) (31725367997/47250000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (362753/250000) (97833213757/18900000000) (73228499101/15750000000) (208883966503/157500000000) (47506025101/118125000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 1.772882 with high|low
    ·
      apply cert low high (by norm_num) (47506025101/118125000000) (2400655764561691/1350000000000000) (4261437936587074279859/2625000000000000000000) (2434447118307757253718883513/7382812500000000000000000000) (86944652184408356837920859/1054687500000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (86944652184408356837920859/1054687500000000000000000000) (2434451184718511725608383513/7382812500000000000000000000) (23313657557395181714629/39375000000000000000000) (128809252426686187/236250000000000000) (5919267863/29531250000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 1.625338 with high|low
    ·
      apply cert low high (by norm_num) (362753/250000) (45207322780970633/9450000000000000) (52509267952190203670437/15750000000000000000000) (14307243021101191918393759/9843750000000000000000000000) (10729884239899818685806277/29531250000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (10729884239899818685806277/29531250000000000000000000000) (6131290235796502036311611/4218750000000000000000000000) (1568145705358295872761/8750000000000000000000) (89436563769388583/236250000000000000) (5919267863/29531250000)
      <;> first | norm_num; done | ring

lemma band7 : Cubic 0.945 1.032 0.19746 0.8394 0.95633 0 0.593533 0.234719 0.862572 2.964831 1.956801 := by
  constructor <;> first | norm_num; done | intro s low high
  · unfold inside
    rcases le_total s 0.478165 with high|low
    ·
      apply cert low high (by norm_num) (70284024167/100000000000) (391988169169/200000000000) (35929964370387813384081141/20000000000000000000000000) (3017673950575116939814942525637/4000000000000000000000000000000) (1033230238138188610038328425637/8000000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (1033230238138188610038328425637/8000000000000000000000000000000) (1115247001977637500338371176911/4000000000000000000000000000000) (739356014142562179193257076911/2000000000000000000000000000000) (305951129059966297524714325637/1000000000000000000000000000000) (63999183706017263/1000000000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    rcases le_total s 0.684039 with high|low
    ·
      apply cert low high (by norm_num) (70284024167/100000000000) (1593361807319/1000000000000) (800769641704875418924193349/1000000000000000000000000000) (404948019690577349997477682819/2000000000000000000000000000000000) (1007652265488919713636165554713/20000000000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (1007652265488919713636165554713/20000000000000000000000000000000000) (402309715078292960910863980333/2000000000000000000000000000000000) (25427690434975824596592919828251/200000000000000000000000000000000) (5087303258723391330468010339999/20000000000000000000000000000000) (500480742392772717263/4000000000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (63999183706017263/1000000000000000000000) (13437192125795217263/1000000000000000000000) (87188381030223/2500000000000000) (2953215947/100000000000) (803/100000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (500480742392772717263/4000000000000000000000) (2334791300523928617263/4000000000000000000000) (40037363395811559/40000000000000000) (60097175629/80000000000) (835433/4000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (803/100000) (223673/250000) (5600727/1000000) (6592697/1000000) (234829/125000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (835433/4000000) (11055797/4000000) (1817289/250000) (6592697/1000000) (234829/125000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.757571 with high|low
    ·
      apply cert low high (by norm_num) (234719/1000000) (821720075301801/1750000000000000) (411267240990784192859/1750000000000000000000) (203628038082692859/875000000000000000000) (101840387182192859/1750000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (101840387182192859/1750000000000000000000) (203697650411692859/875000000000000000000) (42664549440100192859/1750000000000000000000) (84514274526459/1750000000000000) (526941/21875000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (526941/21875000) (593982251/1750000000) (561137993/437500000) (410825473/250000000) (118305331/175000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.737366 with high|low
    ·
      apply cert low high (by norm_num) (234719/1000000) (60258937239639/125000000000000) (33287844922788854873/125000000000000000000) (1579189063330354873/62500000000000000000) (789595443510854873/125000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (789595443510854873/125000000000000000000) (11054358068829484111/437500000000000000000) (619162582961589984111/875000000000000000000) (1194107689928507/875000000000000) (118305331/175000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (284357/200000) (8868355131/1750000000) (160733425891/35000000000) (45904300501/35000000000) (1277550223/3500000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 1.780981 with high|low
    ·
      apply cert low high (by norm_num) (1277550223/3500000000) (2887299407449511/1750000000000000) (7455171545635991777313/5000000000000000000000) (9620962510531554288651241639/35000000000000000000000000000) (2405247610069831847460241639/35000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (2405247610069831847460241639/35000000000000000000000000000) (9620998272922410277708241639/35000000000000000000000000000) (2175101769031452178781/4375000000000000000000) (16163612949399039/35000000000000000) (298927473/1750000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 1.644065 with high|low
    ·
      apply cert low high (by norm_num) (284357/200000) (1634019717254503/350000000000000) (9092291111330610340039/2800000000000000000000) (603765759905687051570463/1120000000000000000000000000) (151216442071151035970463/1120000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (151216442071151035970463/1120000000000000000000000000) (605103916704739512770463/1120000000000000000000000000) (53541012487655346399/350000000000000000000) (2263693345036647/7000000000000000) (298927473/1750000000)
      <;> first | norm_num; done | ring

lemma band8 : Cubic 0.945 1.032 0.2052 0.83415 0.95284 0 0.597572 0.244497 0.855007 2.977369 1.968706 := by
  constructor <;> first | norm_num; done | intro s low high
  · unfold inside
    rcases le_total s 0.47642 with high|low
    ·
      apply cert low high (by norm_num) (4426071959/6250000000) (24732503713/12500000000) (2281795542976157412683153/1250000000000000000000000) (24144976907985984664192764919/31250000000000000000000000000) (8314297945290870589153352419/62500000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (8314297945290870589153352419/62500000000000000000000000000) (9112214873177497692420644757/31250000000000000000000000000) (5973301234989237200881232257/15625000000000000000000000000) (2409334810984463681113939919/7812500000000000000000000000) (490956513707167/7812500000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    rcases le_total s 0.685983 with high|low
    ·
      apply cert low high (by norm_num) (4426071959/6250000000) (400728338483/250000000000) (804038295837997737779989737/1000000000000000000000000000) (277463293402952617725883445273/1000000000000000000000000000000000) (2783525735562050356571346789341/40000000000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (2783525735562050356571346789341/40000000000000000000000000000000000) (278698515997718135095283890301/1000000000000000000000000000000000) (3050810752793522492676970576287/25000000000000000000000000000000) (152361538714192562520536865223/625000000000000000000000000000) (3746035888606407167/31250000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (490956513707167/7812500000000000000) (116814641654844667/7812500000000000000) (24115945311291/625000000000000) (40448851/1250000000) (8663/1000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (3746035888606407167/31250000000000000000) (17789797440840244667/31250000000000000000) (2473097409478707/2500000000000000) (18752458603/25000000000) (841039/4000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (8663/1000000) (889659/1000000) (87412/15625) (1317141/200000) (1872333/1000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (841039/4000000) (1384691/500000) (29089977/4000000) (1317141/200000) (1872333/1000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.756174 with high|low
    ·
      apply cert low high (by norm_num) (244497/1000000) (21398589251043/43750000000000) (382482022325120469/1562500000000000000) (1275062134718283/5468750000000000000) (637343254343283/10937500000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (637343254343283/10937500000000000000) (1274565389218283/5468750000000000000) (281797544293843283/10937500000000000000) (2233988277079/43750000000000) (4457781/175000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (4457781/175000000) (54317327/175000000) (211016123/175000000) (276911389/175000000) (28938703/43750000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.756163 with high|low
    ·
      apply cert low high (by norm_num) (244497/1000000) (42797800772207/87500000000000) (171364514834660686289/700000000000000000000) (86705568176686289/350000000000000000000) (43402479348686289/700000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (43402479348686289/700000000000000000000) (86968449382686289/350000000000000000000) (463236914359484686289/700000000000000000000) (231531406985017/175000000000000) (28938703/43750000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (1439641/1000000) (447304339/87500000) (649910920411/140000000000) (11804214313/8750000000) (53093710997/140000000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 1.780464 with high|low
    ·
      apply cert low high (by norm_num) (53093710997/140000000000) (36743090365399/21875000000000) (826436782266575220451/546875000000000000000) (4802369028130683379605827/17089843750000000000000000) (1200593037079699928012077/17089843750000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (1200593037079699928012077/17089843750000000000000000) (686053289427663178684761/2441406250000000000000000) (277665505667397404329/546875000000000000000) (205985155548971/437500000000000) (12169330997/70000000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 1.641966 with high|low
    ·
      apply cert low high (by norm_num) (1439641/1000000) (205494157659187/43750000000000) (228047094721637056853979/70000000000000000000000) (20879252868792419223095291/35000000000000000000000000000) (746145628551998890513613/5000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (746145628551998890513613/5000000000000000000000000000) (20894874057859123054095291/35000000000000000000000000000) (10902599456181330261641/70000000000000000000000) (1152029337193267/3500000000000000) (12169330997/70000000000)
      <;> first | norm_num; done | ring

lemma band9 : Cubic 0.945 1.032 0.21558 0.82721 0.94795 0 0.631804 0.252717 0.834109 2.845784 1.828032 := by
  constructor <;> first | norm_num; done | intro s low high
  · unfold inside
    rcases le_total s 0.473975 with high|low
    ·
      apply cert low high (by norm_num) (3983779027/5000000000) (22886453189/10000000000) (889357689956069341095643/400000000000000000000000) (1953042128067828724883790903/2000000000000000000000000000) (674797396032709418144683403/4000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (674797396032709418144683403/4000000000000000000000000000) (746147456063008947694942709/2000000000000000000000000000) (413052216882943686955835209/1000000000000000000000000000) (142528990257698203405575903/500000000000000000000000000) (7892377527023/125000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    rcases le_total s 0.732038 with high|low
    ·
      apply cert low high (by norm_num) (3983779027/5000000000) (224938701493/125000000000) (111790256119556901095977683/125000000000000000000000000) (2698911355663959955844077863/15625000000000000000000000000000) (4240848010134418148409999573/97656250000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (4240848010134418148409999573/97656250000000000000000000000000) (679658791260943064306893659/3906250000000000000000000000000) (12193613175437490343741752999/156250000000000000000000000000) (971514657743396997062706913/6250000000000000000000000000) (76712213258887171/1000000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (7892377527023/125000000000000000) (3071697794254523/125000000000000000) (3348376286691/50000000000000) (75261353/1250000000) (2219/125000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (76712213258887171/1000000000000000000) (3154012009931057/7812500000000000) (1202825806859661/1600000000000000) (23967042211/40000000000) (139529/800000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (2219/125000) (905117/1000000) (5454623/1000000) (6436871/1000000) (1869613/1000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (139529/800000) (5178919/2000000) (1117169/160000) (6436871/1000000) (1869613/1000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.778374 with high|low
    ·
      apply cert low high (by norm_num) (252717/1000000) (55294258327423/109375000000000) (1729498098900824319/6835937500000000000) (110945011416867/488281250000000000) (388659535449319/6835937500000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (388659535449319/6835937500000000000) (6997675660762621/30761718750000000000) (142356345124824319/6835937500000000000) (2703381228329/65625000000000) (161754907/7875000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (161754907/7875000000) (2103177047/7875000000) (2874353729/2625000000) (11583610861/7875000000) (2450985907/3937500000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.778345 with high|low
    ·
      apply cert low high (by norm_num) (252717/1000000) (199066743032609/393750000000000) (15182875861570249091/60000000000000000000) (18540726272447879/70000000000000000000) (83497684277630911/1260000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (83497684277630911/1260000000000000000000) (167197577579630911/630000000000000000000) (261577929165828543637/420000000000000000000) (392199595066651/315000000000000) (2450985907/3937500000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (60653/40000) (2665736659/492187500) (456164807019/87500000000) (230447552389/131250000000) (348274768063/787500000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 1.803234 with high|low
    ·
      apply cert low high (by norm_num) (348274768063/787500000000) (2516770978468841/1312500000000000) (40454532021370493899891/21875000000000000000000) (6136987869069807673223314837/12304687500000000000000000000) (511416093069971409844875779/4101562500000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (511416093069971409844875779/4101562500000000000000000000) (876713486053035450887830691/1757812500000000000000000000) (53432675601525598608961/65625000000000000000000) (6022866565023593/9375000000000000) (79652218063/393750000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 1.680793 with high|low
    ·
      apply cert low high (by norm_num) (60653/40000) (9792816430077973/1968750000000000) (1930640981258500505229043/525000000000000000000000) (12810415135513879573059258477/43750000000000000000000000000) (28823317541344137235751076293/393750000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (28823317541344137235751076293/393750000000000000000000000000) (115293181654906515718539326293/393750000000000000000000000000) (291902876550354153977051/525000000000000000000000) (212109511362203237/393750000000000000) (79652218063/393750000000)
      <;> first | norm_num; done | ring

lemma band10 : Cubic 0.945 1.032 0.23041 0.81749 0.94055 0 0.699304 0.266291 0.812804 2.698064 1.666667 := by
  constructor <;> first | norm_num; done | intro s low high
  · unfold inside
    apply cert low high (by norm_num) (2432977829/2500000000) (4798933487/2500000000) (23559310537427616954549/50000000000000000000000) (9457842176209563382139665303/16000000000000000000000000000) (493589590431423/8000000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    rcases le_total s 0.812034 with high|low
    ·
      apply cert low high (by norm_num) (2432977829/2500000000) (136824290837/62500000000) (66749600321613602793366141/62500000000000000000000000) (133884882829637783303975778269/1000000000000000000000000000000000) (416720579508503431048484553991/12500000000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (416720579508503431048484553991/12500000000000000000000000000000000) (66633012617955405379673102359/500000000000000000000000000000000) (538907789523024851745194179597/20000000000000000000000000000000) (42729895928603452226675607317/800000000000000000000000000000) (847167704386991423/32000000000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (493589590431423/8000000000000000000) (312139653638891423/8000000000000000000) (43838803142423/400000000000000) (2040764997/20000000000) (31397/1000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (847167704386991423/32000000000000000000) (6839838241632011423/32000000000000000000) (773954744722251/1600000000000000) (34561360893/80000000000) (108453/800000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (31397/1000000) (117299/125000) (2662429/500000) (6293461/1000000) (937799/500000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (108453/800000) (9586923/4000000) (2671611/400000) (6293461/1000000) (937799/500000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.809419 with high|low
    ·
      apply cert low high (by norm_num) (266291/1000000) (3146223842148409/5906250000000000) (25190954501169042907667/94500000000000000000000) (1511612801032415381/6750000000000000000000) (195927867405737321/3500000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (195927867405737321/3500000000000000000000) (3526608627206635889/15750000000000000000000) (52834458120985737321/3500000000000000000000) (31230466588037/1050000000000000) (466693741/31500000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (466693741/31500000000) (5061052567/23625000000) (90733817813/94500000000) (63167664857/47250000000) (9074273491/15750000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.809384 with high|low
    ·
      apply cert low high (by norm_num) (266291/1000000) (393294978809503/738281250000000) (787387246670734574363/2953125000000000000000) (398592563716574363/1476562500000000000000) (66414773236858121/984375000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (66414773236858121/984375000000000000000) (132778588408108121/492187500000000000000) (189157987740473952707/328125000000000000000) (453766765602137/393750000000000) (9074273491/15750000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (1664899/1000000) (17723929043/2953125000) (14686702935137/2362500000000) (46305113886779/18900000000000) (3592681726961/6300000000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (3592681726961/6300000000000) (11510239449683/4725000000000) (19724167383197/9450000000000) (9636917010311/18900000000000) (908582476961/3150000000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 1.734274 with high|low
    ·
      apply cert low high (by norm_num) (1664899/1000000) (16297461996268907/2953125000000000) (5282648987834510903521553/1181250000000000000000000) (7790145258044052869559672396011/9450000000000000000000000000000) (1947536193428468041387248396011/9450000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (1947536193428468041387248396011/9450000000000000000000000000000) (7790144699504651709177081396011/9450000000000000000000000000000) (12403032656190869828789833/9450000000000000000000000) (9286171580997686161/9450000000000000000) (908582476961/3150000000000)
      <;> first | norm_num; done | ring

lemma band11 : Cubic 0.945 1.032 0.25116 0.80427 0.92936 0 0.821935 0.290214 0.842599 2.630929 1.585029 := by
  constructor <;> first | norm_num; done | intro s low high
  · unfold inside
    apply cert low high (by norm_num) (3229051337/2500000000) (7187154011/2500000000) (282955386925426166058821/195312500000000000000000) (1993504015027883688680043643/2441406250000000000000000000) (118830861866223/1953125000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    rcases le_total s 0.928708 with high|low
    ·
      apply cert low high (by norm_num) (3229051337/2500000000) (143823465463/50000000000) (210609742063013754711311781/156250000000000000000000000) (13972483981413563264139330463/78125000000000000000000000000000) (69955604126372895835378319957/1562500000000000000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (69955604126372895835378319957/1562500000000000000000000000000000) (13991133909281820821469417991/78125000000000000000000000000000) (1051930615767518328832442511/3906250000000000000000000000000) (35237347086372178280080477/195312500000000000000000000000) (354968021766223/7812500000000000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (118830861866223/1953125000000000000) (108524737713591223/1953125000000000000) (12297306317819/78125000000000) (1847521207/12500000000) (459/10000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (354968021766223/7812500000000000000) (1000239129533391223/7812500000000000000) (24120099240843/62500000000000) (19389670759/50000000000) (129857/1000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (459/10000) (1026199/1000000) (2717063/500000) (3194113/500000) (1934399/1000000)
      <;> first | norm_num; done | ring
  · unfold inside
    apply cert low high (by norm_num) (129857/1000000) (9531539/4000000) (26827419/4000000) (3194113/500000) (1934399/1000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.829931 with high|low
    ·
      apply cert low high (by norm_num) (145107/500000) (653099628766199/1125000000000000) (108928707429857085877/375000000000000000000) (13131015585861959/62500000000000000000) (59114757173257631/1125000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (59114757173257631/1125000000000000000000) (118239836973757631/562500000000000000000) (4687421692125085877/375000000000000000000) (27651550159601/1125000000000000) (275333/22500000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (275333/22500000) (13521419/70312500) (346783961/375000000) (743371127/562500000) (25958657/45000000)
      <;> first | norm_num; done | ring
  · unfold outside
    rcases le_total s 0.829897 with high|low
    ·
      apply cert low high (by norm_num) (145107/500000) (653126374790413/1125000000000000) (435803723341936727051/1500000000000000000000) (64324587036909017/250000000000000000000) (289171702506181153/4500000000000000000000)
        <;> first | norm_num; done | ring
    apply cert low high (by norm_num) (289171702506181153/4500000000000000000000) (577528632630181153/2250000000000000000000) (865769433141000727051/1500000000000000000000) (649038514232531/562500000000000) (25958657/45000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (483521/250000) (7916730229/1125000000) (781206482917/100000000000) (1057192896451/300000000000) (7334289263/9000000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (7334289263/9000000000) (7656841471/2250000000) (1087465201351/300000000000) (1417609294553/900000000000) (2422606763/4500000000)
      <;> first | norm_num; done | ring
  · unfold outside
    apply cert low high (by norm_num) (483521/250000) (3565041229/562500000) (243111232917/50000000000) (149522196451/150000000000) (2422606763/4500000000)
      <;> first | norm_num; done | ring

/-- Divide both prices by the raw budget and take its upper endpoint
in the quadratic correction. -/
lemma normalized {U μ Z m x : ℝ} (Up : 0 < U) (Umax : U ≤ 0.038)
    (me : m*U = μ) (xe : x*U = Z)
    (estimate : ∀ {z τ c t t₃ e l a b : ℝ}, Cubic q C z τ c t t₃ e l a b → Z ≤ z^2 →
      μ ≤ t*(μ+U-Z) + t₃*(μ+0.84*U-Z) + e*Z + 2*l*Z^2/q^2)
    (w : Cubic q C z τ c t t₃ e l a b) (hz : x*U ≤ z^2) :
    m ≤ t*(m+1-x) + t₃*(m+0.84-x) + e*x + 2*l*x^2*0.038/q^2 := by
  have ag := estimate w (xe ▸ hz)
  rw [← me,← xe] at ag
  have base : m ≤ t*(m+1-x) + t₃*(m+0.84-x) + e*x + 2*l*x^2*U/q^2 := by
    apply le_of_mul_le_mul_right _ Up
    convert ag using 1; ring
  refine base.trans ?_
  have := w.ln
  gcongr

lemma first {μ Z U : ℝ} (Up : 0 < U) (Umax : U ≤ 0.038)
    (initial : μ ≤ 1.38*U) (Zn : 0 ≤ Z) (budget : Z ≤ μ + 0.84*U)
    (estimate : ∀ {z τ c t t₃ e l a b : ℝ}, Cubic 0.915 1.053 z τ c t t₃ e l a b → Z ≤ z^2 →
      μ ≤ t*(μ+U-Z) + t₃*(μ+0.84*U-Z) + e*Z + 2*l*Z^2/0.915^2) : μ ≤ 0.82*U := by
  by_contra! too
  let m := μ/U
  let x := Z/U
  have ml : 0.82 ≤ m := (le_div_iff₀ Up).mpr too.le
  have xl : 0 ≤ x := div_nonneg Zn Up.le
  have xh : x ≤ 2.22 := (div_le_iff₀ Up).mpr (by linarith only [budget,initial])
  have me : m*U = μ := div_mul_cancel₀ μ Up.ne'
  have xe : x*U = Z := div_mul_cancel₀ Z Up.ne'
  have xm : x ≤ m + 0.84 := by
    apply le_of_mul_le_mul_right _ Up
    linarith only [budget,me,xe]
  rcases le_total x 1.548 with h0|h0
  · have a := normalized Up Umax me xe @estimate band0
      (by linarith only [mul_le_mul_of_nonneg_right h0 Up.le,Umax])
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,xm,xl,h0,mul_nonneg xl (sub_nonneg.mpr h0)]
  rcases le_total x 2.007 with h1|h1
  · have a := normalized Up Umax me xe @estimate band1
      (by linarith only [mul_le_mul_of_nonneg_right h1 Up.le,Umax])
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,xm,h0,h1,mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)]
  have a := normalized Up Umax me xe @estimate band2
    (by linarith only [mul_le_mul_of_nonneg_right xh Up.le,Umax])
  norm_num [div_eq_mul_inv] at a
  linarith only [a,ml,xm,h1,xh,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr xh)]

lemma second {μ Z U : ℝ} (Up : 0 < U) (Umax : U ≤ 0.038)
    (initial : μ ≤ 0.82*U) (Zn : 0 ≤ Z) (budget : Z ≤ μ + 0.84*U)
    (estimate : ∀ {z τ c t t₃ e l a b : ℝ}, Cubic 0.945 1.032 z τ c t t₃ e l a b → Z ≤ z^2 →
      μ ≤ t*(μ+U-Z) + t₃*(μ+0.84*U-Z) + e*Z + 2*l*Z^2/0.945^2) : μ ≤ 0.54*U := by
  by_contra! too
  let m := μ/U
  let x := Z/U
  have ml : 0.54 ≤ m := (le_div_iff₀ Up).mpr too.le
  have xl : 0 ≤ x := div_nonneg Zn Up.le
  have xh : x ≤ 1.66 := (div_le_iff₀ Up).mpr (by linarith only [budget,initial])
  have me : m*U = μ := div_mul_cancel₀ μ Up.ne'
  have xe : x*U = Z := div_mul_cancel₀ Z Up.ne'
  have xm : x ≤ m + 0.84 := by
    apply le_of_mul_le_mul_right _ Up
    linarith only [budget,me,xe]
  rcases le_total x 0.755 with h3|h3
  · have a := normalized Up Umax me xe @estimate band3
      (by linarith only [mul_le_mul_of_nonneg_right h3 Up.le,Umax])
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,xm,xl,h3,mul_nonneg xl (sub_nonneg.mpr h3)]
  rcases le_total x 0.897 with h4|h4
  · have a := normalized Up Umax me xe @estimate band4
      (by linarith only [mul_le_mul_of_nonneg_right h4 Up.le,Umax])
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,xm,h3,h4,mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)]
  rcases le_total x 0.941 with h5|h5
  · have a := normalized Up Umax me xe @estimate band5
      (by linarith only [mul_le_mul_of_nonneg_right h5 Up.le,Umax])
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,xm,h4,h5,mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h5)]
  rcases le_total x 0.975 with h6|h6
  · have a := normalized Up Umax me xe @estimate band6
      (by linarith only [mul_le_mul_of_nonneg_right h6 Up.le,Umax])
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,xm,h5,h6,mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h6)]
  rcases le_total x 1.026 with h7|h7
  · have a := normalized Up Umax me xe @estimate band7
      (by linarith only [mul_le_mul_of_nonneg_right h7 Up.le,Umax])
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,xm,h6,h7,mul_nonneg (sub_nonneg.mpr h6) (sub_nonneg.mpr h7)]
  rcases le_total x 1.108 with h8|h8
  · have a := normalized Up Umax me xe @estimate band8
      (by linarith only [mul_le_mul_of_nonneg_right h8 Up.le,Umax])
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,xm,h7,h8,mul_nonneg (sub_nonneg.mpr h7) (sub_nonneg.mpr h8)]
  rcases le_total x 1.223 with h9|h9
  · have a := normalized Up Umax me xe @estimate band9
      (by linarith only [mul_le_mul_of_nonneg_right h9 Up.le,Umax])
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,xm,h8,h9,mul_nonneg (sub_nonneg.mpr h8) (sub_nonneg.mpr h9)]
  rcases le_total x 1.397 with h10|h10
  · have a := normalized Up Umax me xe @estimate band10
      (by linarith only [mul_le_mul_of_nonneg_right h10 Up.le,Umax])
    norm_num [div_eq_mul_inv] at a
    linarith only [a,ml,xm,h9,h10,mul_nonneg (sub_nonneg.mpr h9) (sub_nonneg.mpr h10)]
  have a := normalized Up Umax me xe @estimate band11
    (by linarith only [mul_le_mul_of_nonneg_right xh Up.le,Umax])
  norm_num [div_eq_mul_inv] at a
  linarith only [a,ml,xm,h10,xh,mul_nonneg (sub_nonneg.mpr h10) (sub_nonneg.mpr xh)]

/-- Apply the two moment prices to one partition, first with the broad
row bounds allowing discarded vertices and then with the refined bounds. -/
theorem shrink (rows : Rows Y J H)
    (cap : ∀ I ⊆ Y, M.G.IsIndepSet (I : Set V) → (I.card:ℝ) - rect M.cost I I / 2 ≤ J.card)
    {U : ℝ} (pre : 4*M.price Y ≤ U+(M.phi Y-J.card)/2)
    (aux : 3*M.price Y ≤ 0.84*U+(M.phi Y-J.card)/2)
    (mass : ∀ j ∈ J, 0.915 ≤ M.mass (H j)) (high : ∀ j ∈ J, M.mass (H j) ≤ 1.053)
    (move : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x ∈ H i, M.miss (H i) x ≤ M.miss (H j) x)
    (Up : 0 < U) (Umax : U ≤ 0.038) (initial : M.missMass J H ≤ 1.38*U)
    (tighter : M.missMass J H ≤ 0.82*U →
      (∀ i ∈ J, 0.945 ≤ M.mass (H i)) ∧ (∀ i ∈ J, M.mass (H i) ≤ 1.032)) :
    M.missMass J H ≤ 0.54*U := by
  have inn : 0 ≤ M.innerPrice J H := div_nonneg (mul_nonneg (sq_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => M.mild_nn ..)) (by norm_num)
  have out : 0 ≤ M.outerPrice Y J H := div_nonneg (mul_nonneg (sq_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => M.mild_nn ..)) (by norm_num)
  have budget : M.crossPrice Y J H ≤ M.missMass J H + 0.84*U := by
    linarith only [inn,out,M.clipped_total rows,M.crossPrice_le rows,aux]
  have stage : M.missMass J H ≤ 0.82*U := by
    apply first Up Umax initial M.crossPrice_nn budget
    intro z τ c t t₃ e l a b w hz
    exact aggregate M rows cap pre aux mass high move w hz
  obtain ⟨low',high'⟩ := tighter stage
  apply second Up Umax stage M.crossPrice_nn budget
  intro z τ c t t₃ e l a b w hz
  exact aggregate M rows cap pre aux low' high' move w hz

end CaseA.Model.Refinement.Multi
