module
public import New617.Special

@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Frame
set_option maxHeartbeats 1500000

variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} {F : M.Frame u r}

/-- A single marked clique can use the actual integer tangent at k+1.
For a positive excess, either tangent cancels the error from its mass. -/
lemma State.sharpG (s : F.State) {i} (hi : i ∈ F.L)
    (g0 : u.β+u.η^2+2*u.η*u.a+eps*u.K*(u.K+1) ≤ 2*u.G)
    (g1 : u.x ≤ 2*(1-eps*(u.K+1))) :
    M.cross (F.C i) F.Y ≤ u.G := by
  have di := (F.outside i hi).symm
  have ord : M.mass (F.Y ∪ F.C i) = ((F.k+1:ℕ):ℝ)+(F.d-F.a i) := by
    rw [M.mass_add di,Nat.cast_add,Nat.cast_one]
    unfold d a
    ring
  have hi' : F.k+1 ≤ r := by
    have hl : 0 < F.L.card := card_pos.mpr ⟨i,hi⟩
    have := F.count
    omega
  have t := F.floor.int _ _ (by omega : 1 ≤ F.k+1) hi' _ ord
  have eq : M.phi (F.C i) = 1-(F.a i)^2 := by
    have w := M.clique_W (F.clq i hi)
    unfold phi a
    unfold Model.W at w
    linarith only [w]
  rw [M.union_phi di,eq,Nat.cast_add,Nat.cast_one] at t
  have en : 0 ≤ eps := by norm_num [eps]
  have kp : 0 ≤ u.K := u.kp.le
  have k1 := add_le_add_left F.high 1
  have bill := mul_le_mul (mul_le_mul F.hρ F.high (Nat.cast_nonneg _) en)
    k1 (by positivity) (by positivity)
  have top := s.top
  unfold beta at top
  have lo : -u.η ≤ F.d := F.lo
  have ai := F.a0 hi
  rcases le_total F.d 0 with neg|pos
  · have a := pow_le_pow_left₀ (neg_nonneg.mpr neg) (neg_le.mp lo) 2
    have b := mul_le_mul (neg_le.mp lo) (F.a1 hi) ai u.ep.le
    linarith only [t.1,a,b,bill,top,g0]
  have nn := mul_nonneg u.ep.le u.ap.le
  rcases le_total F.d (F.a i) with h|h
  · linarith only [t.1,bill,top,g0,sq_nonneg u.η,nn,
      mul_le_mul_of_nonneg_left h pos,sq_nonneg (F.a i),sq_nonneg F.d]
  have bound : F.d ≤ 2*(1-M.ρ*(F.k+1)) := by
    have k := mul_le_mul F.hρ k1 (by positivity) en
    linarith only [s.dx,g1,k]
  linarith only [t.2,bill,top,g0,sq_nonneg u.η,nn,mul_nonneg pos ai,
    mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr h)]

/-- A clique pair pays for its actual deficits. -/
lemma cross_deficits {i j} (hi : i ∈ F.L) (hj : j ∈ F.L) :
    M.offCross F.C i j ≤ u.a*F.a j + eps := by
  have an := F.a0 hi
  have bn := F.a0 hj
  unfold offCross
  split
  · exact add_nonneg (mul_nonneg u.ap.le bn) (by norm_num [eps])
  rename_i ne
  have ph (S : Finset V) : M.phi S = 2*M.mass S-(M.mass S)^2+M.W S := by
    unfold phi Model.W; ring
  have a1 := M.union_phi (F.csep hi hj ne).symm
  have z := F.floor.base (F.C j ∪ F.C i)
  rw [ph,ph,ph,M.clique_W (F.clq i hi),M.clique_W (F.clq j hj)] at a1
  rw [M.mass_add (F.csep hi hj ne).symm] at a1 z
  have sm := mul_le_mul_of_nonneg_right (F.a1 hi) bn
  have b := mul_nonneg M.pos.le (add_nonneg an bn)
  unfold a at sm b ⊢
  linarith only [a1,z,sm,b,F.hρ]

/-- The weighted sum of deficits gives a sharper special-list cost. -/
theorem State.sharpSpecial (s : F.State) {S : Finset V} (sub : S ⊆ F.L)
    (card : S.card ≤ 1) (O : Finset V)
    (g0 : u.β+u.η^2+2*u.η*u.a+eps*u.K*(u.K+1) ≤ 2*u.G)
    (g1 : u.x ≤ 2*(1-eps*(u.K+1)))
    (gs1 : u.G+u.a^2*u.single.RQ u.x+eps*u.single.Q u.x ≤ u.W) :
    F.specialCost S (F.active u.single O) ≤ u.W := by
  let w := F.active u.single O
  have wn (i) (hi : i ∈ F.L) : 0 ≤ w i := by
    unfold w active
    split
    · exact (F.load_bounds u.fs hi).1
    exact le_rfl
  have wh (i) (hi : i ∈ F.L) : w i ≤ F.load u.single i := by
    unfold w active
    split
    · exact le_rfl
    exact (F.load_bounds u.fs hi).1
  have sum := (sum_le_sum wh).trans (F.loads u.fs zero_lt_one s.dx u.xp.le).1
  have wt := (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (wh i hi) (F.a0 hi)).trans
    (F.deficitLoads u.fs s.dx)
  change F.specialCost S w ≤ u.W
  unfold specialCost
  rw [mul_add,F.hit_const,sumMark sub,F.markCross sub,← sum_add_distrib]
  have b (i) (hi : i ∈ S) : M.cross (F.C i) F.Y +
      (∑ j ∈ F.L, w j * M.offCross F.C i j) ≤ u.W := by
    have eq := sum_le_sum (s:=F.L) fun j hj =>
      mul_le_mul_of_nonneg_left (cross_deficits (F:=F) (sub hi) hj) (wn j hj)
    simp only [mul_add,mul_left_comm (w _) u.a,sum_add_distrib,← mul_sum,← sum_mul] at eq
    linarith only [eq,s.sharpG (sub hi) g0 g1,gs1,
      mul_le_mul_of_nonneg_left wt u.ap.le,
      mul_le_mul_of_nonneg_left sum (show 0 ≤ eps by norm_num [eps])]
  have h := sum_le_sum b
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_of_le_one_left u.Wp (by exact_mod_cast card))
end CaseA.Model.Frame
