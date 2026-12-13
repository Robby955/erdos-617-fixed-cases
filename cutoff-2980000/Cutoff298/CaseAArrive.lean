module

public import Cutoff298.Supports
public import Cutoff298.CaseAContact

@[expose] public section

open Davis617
namespace CaseA.Model
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} (M : Model V) {T A : Finset V}

lemma slice (b : ℝ) (hb : 0 ≤ b) (high : b < M.mass A) :
    ∃ B ⊆ A, b < M.mass B ∧ M.mass B ≤ b+M.ρ := by
  have hp := M.pos
  have a : b / M.ρ < A.card := (div_lt_iff₀' hp).mpr high
  have t : ⌊b / M.ρ⌋₊ < A.card := Nat.floor_lt (by positivity) |>.mpr a
  obtain ⟨B,s,c⟩ := exists_subset_card_eq (s:=A) (Nat.succ_le_of_lt t)
  refine ⟨B,s,?_⟩
  unfold mass
  rw [c,Nat.cast_succ]
  constructor
  · exact (div_lt_iff₀' hp).mp (Nat.lt_floor_add_one _)
  · linarith only [(le_div_iff₀' hp).mp (Nat.floor_le (div_nonneg hb hp.le))]

def Hereditary := ∀ S, (1-M.ρ)*(M.mass S-1) ≤ M.W S/2

variable (floor : M.Hereditary)
include floor

lemma influx (dis : Disjoint T A) {c : ℝ} (contacts : ∀ x ∈ A, c ≤ M.deg T x) :
    M.mass A*(1-M.mass T+c-M.ρ/2-M.mass A/2) ≤ M.W T/2-(1-M.ρ)*(M.mass T-1) := by
  let credit := fun _ : V => 1-M.mass T+c-M.ρ/2-M.mass A/2
  have h := M.arrival_floor T A credit dis (floor _) (by
    intro x hx; dsimp [credit,miss];linarith only [contacts x hx])
  simp only [credit,sum_const,nsmul_eq_mul,← mul_assoc] at h
  unfold mass at *
  linarith only [h]

lemma sparse (tiny : M.ρ ≤ 1/2980000) (clq : M.G.IsClique (T:Set V))
    (light : 1-M.mass T ≤ a) (dis : Disjoint T A) {z : ℝ} (hz : z ≤ 0.219812)
    (small : ∀ x ∈ A, M.miss T x ≤ z) :
    M.mass A ≤ (1-M.mass T)/(1-z-pad) := by
  have hp := M.pos
  have f (B) (s : B ⊆ A) :
      M.mass B*(1-z-M.ρ/2-M.mass B/2) ≤ 1-M.mass T := by
    have b := M.influx floor (dis.mono_right s) (c:=M.mass T-z) (by
      intro x hx; have v := small x (s hx);unfold miss at v;linarith)
    have nn := floor T
    rw [M.clique_W clq] at b nn
    have le : M.mass T ≤ 1 := by
      by_contra! h;linarith [mul_pos (show 0 < 1-M.ρ by linarith) (sub_pos.mpr h)]
    linarith only [b,mul_nonneg hp.le (sub_nonneg.mpr le)]
  have lim : M.mass A ≤ 2*a := by
    by_contra! h
    obtain ⟨B,s,lo,hi⟩ := M.slice _ (by unfold a;norm_num) h
    unfold a at *
    have t : (0.5:ℝ) ≤ 1-z-M.ρ/2-M.mass B/2 := by linarith
    linarith only [f B s,light,lo,mul_le_mul_of_nonneg_left t (show 0 ≤ M.mass B by linarith)]
  apply (le_div_iff₀ (show 0 < 1-z-pad by unfold pad;linarith)).mpr
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ M.mass A by unfold mass;positivity))
    (f A Subset.rfl)
  unfold a at lim
  unfold pad
  linarith

lemma light_arrival (tiny : M.ρ ≤ 1/2980000) (clq : M.G.IsClique (T:Set V))
    (light : 1-M.mass T ≤ a) (dis : Disjoint T A)
    (contacts : ∀ x ∈ A, 0.078322 ≤ M.deg T x) :
    M.mass A ≤ 0.077533 := by
  by_contra! h
  obtain ⟨B,s,lo,hi⟩ := M.slice _ (by norm_num) h
  have b := M.influx floor (dis.mono_right s) (c:=0.078322) (fun x hx => contacts x (s hx))
  rw [M.clique_W clq] at b
  unfold a at light
  have p := M.pos
  have u : 0 ≤ 1-M.ρ-M.mass B := by linarith
  have t := mul_le_mul_of_nonneg_left light u
  have c : (0.04287316:ℝ) ≤ 0.078322+0.003318-M.ρ/2-M.mass B/2 := by linarith
  linarith only [mul_le_mul_of_nonneg_left c (show 0 ≤ M.mass B by linarith),p,b,t,lo]

lemma heavy_arrival (tiny : M.ρ ≤ 1/2980000) (dis : Disjoint T A)
    (contacts : ∀ x ∈ A, 0.288506 ≤ M.deg T x)
    (cost : M.W T/2 ≤ 0.017536)
    (slack : M.W T/2-(1-M.ρ)*(M.mass T-1) ≤ 0.017536+rad) :
    (M.mass T-1)+M.mass A/2+M.ρ/2 ≤ 0.065044 := by
  have z : M.mass T-1 ≤ 0.0175361 := by
    by_contra! h
    linarith only [cost,floor T,tiny,mul_pos (show 0 < 1-M.ρ by linarith) (sub_pos.mpr h)]
  by_contra! no
  have hp := M.pos
  let b := 2*(0.065044-(M.mass T-1))-M.ρ
  obtain ⟨B,s,lo,hi⟩ := M.slice (A:=A) b (by dsimp [b];linarith) (by dsimp [b];linarith)
  have lower := M.influx floor (dis.mono_right s) (c:=0.288506) (fun x hx => contacts x (s hx))
  dsimp [b] at hi lo
  unfold rad at slack
  have w : (0.22346183:ℝ) ≤ 1-M.mass T+0.288506-M.ρ/2-M.mass B/2 := by linarith
  have e := mul_le_mul_of_nonneg_left w (show 0 ≤ M.mass B by linarith)
  rcases le_total (M.mass T-1) (-0.020717) with low|low
  · linarith only [lo,low,e,lower,slack,tiny]
  have p := mul_nonneg (show 0 ≤ 1-M.ρ-0.44692366 by linarith) (sub_nonneg.mpr low)
  linarith only [p,lo,e,lower,hp,cost,tiny]

lemma light_price (tiny : M.ρ ≤ 1/2980000) (clq : M.G.IsClique (T:Set V))
    (light : 1-M.mass T ≤ a) {B : Finset V} (inc : T ⊆ B)
    (cap : M.mass B ≤ M.mass T + (1-M.mass T)/(1-0.016849-pad))
    (dis : Disjoint B A) (contacts : ∀ x ∈ A, 0.078322 ≤ M.deg T x) (x : V) :
    M.deg T x-0.038836 + M.miss B x + (M.mass A-M.ρ)/2 ≤ 1-M.ρ := by
  have q := M.light_arrival floor tiny clq light (dis.mono_left inc) contacts
  have mono : M.deg T x ≤ M.deg B x :=
    mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg inc
      fun _ _ _ => by unfold cl;split <;> norm_num) M.pos.le
  unfold miss
  unfold a at light
  norm_num [pad,div_eq_mul_inv] at cap
  have u := floor T
  rw [M.clique_W clq] at u
  have t : M.mass T ≤ 1 := by
    by_contra! h
    linarith only [u,mul_pos (show 0 < 1-M.ρ by linarith) (sub_pos.mpr h)]
  linarith only [cap,q,light,mono,tiny,t]

#print axioms sparse
#print axioms heavy_arrival
#print axioms light_price
end
end CaseA.Model
