/-- Charge the extra vertices already assigned to a light row twice.
Their stronger contact bound pays for the second charge. -/
lemma jointLight (i) (hi : i ∈ F.L)
    (dense : u.lam+u.a-eps-u.q/2 ≤ 1-u.a-u.V-u.lam+(u.q-2*u.a)/2)
    (room : 2*u.a*u.P ≤ u.q) (small : u.P ≤ 2) (half : 2*(u.lam+u.a) ≤ 1) :
    M.mass (s.arrive (.inl i)) + 2*(M.mass (F.B i)-1) ≤ u.q - 2*u.a := by
  let X := F.B i \ F.C i
  let Y := s.arrive (.inl i)
  let d := 1-M.mass (F.C i)
  let t := u.lam+u.a-eps-u.q/2
  have dn : 0 ≤ d := F.a0 hi
  have da : d ≤ u.a := F.a1 hi
  have inc : F.C i ⊆ F.B i := F.inc i hi
  have sep : Disjoint (F.C i) X := sdiff_disjoint.symm
  have out : Disjoint (F.B i) Y := s.outside (.inl i)
  have split : M.mass (F.B i) = M.mass (F.C i) + M.mass X := by
    rw [← M.mass_add sep,show F.C i ∪ X = F.B i from union_sdiff_of_subset inc]
  have xa : M.mass X ≤ d*u.P := by
    have p : M.mass (F.B i) ≤ M.mass (F.C i) + d*u.P := F.more i hi
    linarith only [p,split]
  let b := u.q-2*(u.a-d)-2*M.mass X
  have bn : 0 ≤ b := by
    unfold b
    linarith only [room,xa,mul_nonneg (sub_nonneg.mpr da) (sub_nonneg.mpr u.pmin)]
  have enough : M.mass Y ≤ b := by
    by_contra! bad
    obtain ⟨Z,sub,lo,up⟩ := M.slice _ bn bad
    have xz : Disjoint X Z := out.mono sdiff_subset sub
    have dis : Disjoint (F.C i) (X ∪ Z) :=
      disjoint_union_right.mpr ⟨sep,out.mono inc sub⟩
    let c := t + M.mass X/2
    let h := t - (u.q-2*u.a)/2
    let fee (x : V) := if x ∈ X then c+h else c
    have price (x) (hx : x ∈ X ∪ Z) :
        fee x + M.miss (F.C i) x + (M.mass (X ∪ Z)-M.ρ)/2 ≤ 1-M.ρ := by
      rw [M.mass_add xz]
      unfold b d at up
      rcases mem_union.mp hx with a|a
      · change (if x ∈ X then c+h else c) + _ + _ ≤ _
        rw [ite_eq_left a]
        have p : M.miss (F.C i) x ≤ u.V := F.miss i hi x (mem_sdiff.mp a).1
        unfold c h t
        unfold d at da
        linear_combination p + dense + da + up/2 + F.hρ
      · change (if x ∈ X then c+h else c) + _ + _ ≤ _
        rw [ite_eq_right (fun g => disjoint_left.mp xz g a)]
        have p : u.lam ≤ M.deg (F.C i) x := (mem_filter.mp (sub a)).2.2
        unfold c t Model.miss
        linear_combination p + up/2 + F.hρ
    have total : M.ρ*(∑ x ∈ X ∪ Z, fee x) = M.mass X*(c+h)+M.mass Z*c := by
      have a (x) (hx : x ∈ X) : fee x = c+h := ite_eq_left hx
      have z (x) (hx : x ∈ Z) : fee x = c := ite_eq_right fun g => disjoint_left.mp xz g hx
      rw [sum_union xz,sum_congr rfl a,sum_congr rfl z]
      simp only [sum_const,nsmul_eq_mul,mass,mul_add,mul_assoc]
    have cap := M.arrival_floor _ _ fee dis (F.floor.base _) price
    rw [M.clique_W (F.clq i hi),total] at cap
    have tp : 0 < t := by
      by_contra! h
      unfold t at h
      linarith only [u.qfull,u.ap,mul_nonpos_of_nonneg_of_nonpos u.qp.le h]
    have th : t ≤ 1/2 := by
      unfold t
      linarith only [half,u.qp,show 0 < eps by norm_num [eps]]
    have bound : d < (u.q-2*(u.a-d))*t := by
      have paid : u.a < u.q*t := u.qfull
      linarith only [paid,mul_le_mul_of_nonneg_left th (sub_nonneg.mpr da)]
    have boost : 0 ≤ M.mass X + M.mass Z - (u.q-2*u.a) := by
      unfold b at lo
      linarith only [lo,xa,mul_le_mul_of_nonneg_left small dn]
    have cost := mul_nonneg (M.mass_nn X) boost
    have aim := mul_lt_mul_of_pos_right lo tp
    unfold c h at cap
    unfold b at aim
    have dn' := mul_nonneg M.pos.le dn
    unfold d at bound aim dn'
    linarith only [cost,cap,aim,bound,dn']
  unfold b Y d at enough
  linarith only [enough,split]
