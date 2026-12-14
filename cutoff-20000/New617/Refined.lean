module
public import New617.Shrink
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Frame
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} (F : M.Frame u r)

/-- Row bounds at either stage, using only the budget supplied at that stage. -/
private lemma rowBounds {P : Finset (Finset V)} {H : Finset V → Finset V}
    (rows : Rows F.Y P H) (card : P.card = F.k) {U q C : ℝ}
    (cost : M.missMass P H ≤ U)
    (lo : U ≤ (1-q-u.η)*(1-M.ρ)) (hi : U ≤ (C-1)*(1-M.ρ)) :
    (∀ i ∈ P, q ≤ M.mass (H i)) ∧ (∀ i ∈ P, M.mass (H i) ≤ C) := by
  have p : 0 < 1-M.ρ := by linarith only [M.small]
  let slack := fun i => M.W (H i)/2 - (1-M.ρ)*(M.mass (H i)-1)
  have total : ∑ j ∈ P, M.mass (H j) = M.mass F.Y := by
    simp only [mass,← mul_sum,← Nat.cast_sum,← card_biUnion rows.sep,rows.cover]
  unfold missMass at cost
  have limit : ∑ i ∈ P, slack i ≤ U+(1-M.ρ)*u.η := by
    unfold slack
    rw [sum_sub_distrib,← sum_div,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,total,card]
    linarith only [cost,mul_le_mul_of_nonneg_left F.lo p.le]
  constructor
  · intro i h
    have b := (single_le_sum (f:=slack) (fun j _ =>
      sub_nonneg.mpr (F.floor.base (H j))) h).trans limit
    unfold slack at b
    apply le_of_mul_le_mul_left _ p
    linarith only [b,lo,M.nonW (H i)]
  intro i h
  have single := single_le_sum (f:=fun j => M.W (H j)) (fun _ _ => M.nonW _) h
  apply le_of_mul_le_mul_left _ p
  linarith only [single,cost,hi,F.floor.base (H i)]

/-- First localize with the potential bound. Minimize at scale 4.53, shrink the
missing-pair budget, then test the same rows again at scale 6.0157. -/
theorem state : Nonempty F.State := by
  obtain ⟨p⟩ := F.route (O:=F.L) (B:=fun _ => ∅) u.fg Subset.rfl (by simp [mass,u.v0])
  have cap := p.packed u.d0 rfl
  have cap' : p.price.Cap F.Y (fun _ => 0) F.k := by
    intro I hi ind
    simpa only [sum_const_zero,sub_zero] using cap I hi ind
  have hb : F.beta ≤ 2*p.charge := by
    have b := cap'.potential (fun _ => le_rfl)
    simp only [pot,sum_const_zero,mul_zero,sub_zero] at b
    rw [p.baseEq u.d0]
    change M.phi F.Y - 2*M.ρ^2*rect p.price.cost F.Y F.Y ≤ F.k at b
    unfold beta; linarith only [b]
  have dx := F.major p hb
  have bd := F.smallMoment u.fg (by norm_num) p dx u.uneg u.upos u.upos'
  obtain ⟨q⟩ := F.route (O:=F.L) (B:=fun _ => ∅) u.fc Subset.rfl (by simp [mass,u.vc])
  have cp := q.packed u.dc rfl
  have hc := F.smallMoment u.fc (by norm_num) q dx u.cneg u.cpos u.cpos'
  rw [q.baseEq u.dc] at hc
  unfold d at dx
  unfold beta at hc
  obtain ⟨P,pack,cheap⟩ := q.price.penalized F.Y F.kpos cp
    (show M.mass F.Y ≤ F.k+0.043 by linarith only [dx,u.xp'])
    (show 2*u.rawU ≤ 0.066 by linarith only [u.rawCost])
    (show (F.k:ℝ)-2*u.rawU ≤ M.phi F.Y - 4.53*M.ρ^2*rect q.price.cost F.Y F.Y by linarith only [hc])
  obtain ⟨H,rows,cost,move⟩ := M.minimize pack (U:=u.rawU) cheap
  have initial : M.missMass P H ≤ u.rawU := by
    unfold missMass
    linarith only [cost]
  have loPos : 0 < 0.06-u.η :=
    pos_of_mul_pos_left (u.rawPos.trans_le u.rawLo) (by norm_num [eps])
  obtain ⟨rawLow,rawHigh⟩ := F.rowBounds rows pack.count initial (q:=0.94) (C:=1.035)
    (by linarith only [u.rawLo,mul_le_mul_of_nonneg_left F.hρ loPos.le])
    (by rw [show (1.035:ℝ)-1=0.035 by norm_num]
        exact u.rawHi.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left F.hρ 1) (by norm_num)))
  have capq : ∀ I ⊆ F.Y, q.price.G.IsIndepSet (I : Set V) →
      (I.card:ℝ) - rect q.price.cost I I / 2 ≤ P.card := by
    rw [pack.count]
    exact cp
  have preq : 4.53*q.price.price F.Y ≤ u.rawU+(q.price.phi F.Y-P.card)/2 := by
    rw [pack.count]
    change 4.53*(M.ρ^2*rect q.price.cost F.Y F.Y/2) ≤ u.rawU+(M.phi F.Y-F.k)/2
    linarith only [hc]
  have strong : M.missMass P H ≤ u.U :=
    (Refinement.shrink q.price rows capq preq (by norm_num : (0:ℝ) < 0.94)
      rawLow rawHigh move u.rawCost le_rfl le_rfl initial u.rawPos).trans u.reduced
  have non : 0 ≤ 1-M.ρ := by linarith only [M.small]
  have adj := mul_le_mul_of_nonneg_left F.hρ u.pp.le
  obtain ⟨low,high⟩ := F.rowBounds rows pack.count strong (q:=1-u.minus) (C:=1+u.plus)
    (by linarith only [u.pp',adj,mul_le_mul_of_nonneg_left u.pm non])
    (by linarith only [u.pp',adj])
  have capp : ∀ I ⊆ F.Y, p.price.G.IsIndepSet (I : Set V) →
      (I.card:ℝ) - rect p.price.cost I I / 2 ≤ P.card := by
    rw [pack.count]
    exact cap
  have prep : 6.0157*p.price.price F.Y ≤ u.Ub+(p.price.phi F.Y-P.card)/2 := by
    rw [pack.count]
    change 6.0157*(M.ρ^2*rect p.price.cost F.Y F.Y/2) ≤ u.Ub+(M.phi F.Y-F.k)/2
    rw [p.baseEq u.d0] at bd
    unfold beta at bd
    linarith only [bd]
  have bt := Refinement.beta_bound p.price rows capp
    (show 0 < 1-u.minus by linarith only [u.pm'])
    (show 1-u.minus ≤ 1+u.plus by linarith only [u.pm,u.pp,u.ep])
    low high strong u.mult u.fee (by norm_num : (0:ℝ) ≤ 6.0157) prep
  rw [pack.count] at bt
  change (6.0157-1)*((M.phi F.Y-F.k)/2) ≤ u.Ub+6.0157*u.extra at bt
  have top : F.beta ≤ u.β := by unfold beta; linarith only [bt,u.bet]
  unfold missMass at strong
  exact ⟨⟨P,H,rows,pack.count,by linarith only [strong],move,top,dx⟩⟩
end CaseA.Model.Frame
