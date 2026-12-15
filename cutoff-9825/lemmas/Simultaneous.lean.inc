omit [Fintype V] in
private lemma momentEnds {x y z n b : ℝ} (lo : x ≤ z) (hi : z ≤ y)
    (A B C D : ℝ)
    (l : (A*x+B)^2+eps*((C*x+D)^2-n) ≤ b)
    (h : (A*y+B)^2+eps*((C*y+D)^2-n) ≤ b) :
    (A*z+B)^2+eps*((C*z+D)^2-n) ≤ b := by
  rcases lo.eq_or_lt with e|lt
  · exact e ▸ l
  have t := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr lo)
  have s := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hi)
  have slope : 0 ≤ A^2+eps*C^2 := by unfold eps; positivity
  have v := mul_nonneg (mul_nonneg slope (sub_nonneg.mpr lo))
    (mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (lo.trans hi)))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (lt.trans_le hi))
  linarith only [t,s,v]

omit [Fintype V] in
private lemma tiltMoment {s : Scale} {L E c d R v δ : ℝ}
    (tp : 0 ≤ c) (cp : 0 < s.c) (dx : d ≤ u.x) (dl : -u.η ≤ d) (rp : 0 ≤ R)
    (neg0 : u.η^2+eps*((s.T (-u.η)+δ*u.A)^2-u.N) ≤ 2*E)
    (neg : (u.η+u.a*L*(s.R-v*u.η))^2+eps*(((s.T (-u.η)+δ*u.A)-c*L*(s.R-v*u.η))^2-u.N) ≤ 2*E)
    (mid : (u.a*L*s.RQ 0)^2+eps*(((s.T 0+δ*u.A)-c*L*s.RQ 0)^2-u.N) ≤ 2*E)
    (pos : u.x^2+eps*((s.T u.x+δ*u.A)^2-u.N) ≤ 2*E)
    (pos' : (u.a*L*s.RQ u.x)^2+eps*(((s.T u.x+δ*u.A)-c*L*s.RQ u.x)^2-u.N) ≤ 2*E)
    (rcap : R ≤ L*(if 0 ≤ d then s.RQ u.x else s.R+v*d))
    (nn : 0 ≤ (s.T (if 0 ≤ d then u.x else d)+δ*u.A) - c*R) :
    (d-u.a*R)^2 + eps*(((s.T (if 0 ≤ d then u.x else d)+δ*u.A)-c*R)^2-u.N) ≤ 2*E := by
  have ep : 0 ≤ eps := by norm_num [eps]
  by_cases dd : 0 ≤ d
  · rw [ite_eq_left dd] at nn ⊢
    have rh : R ≤ L*s.RQ u.x := by simpa [dd] using rcap
    rcases le_total d (u.a*R) with h|h
    · have ss := pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self (u.a*R) dd) 2
      rw [sub_sq_comm] at ss
      have b := momentEnds (n:=u.N) (b:=2*E) rp rh u.a 0 (-c) ((s.T u.x+δ*u.A))
        (by linarith only [pos,sq_nonneg u.x]) (by linarith only [pos'])
      linarith only [ss,b]
    have sq := pow_le_pow_left₀ (sub_nonneg.mpr h)
      ((sub_le_self _ (mul_nonneg u.ap.le rp)).trans dx) 2
    have t := pow_le_pow_left₀ nn (sub_le_self _ (mul_nonneg tp rp)) 2
    linarith only [sq,mul_le_mul_of_nonneg_left t ep,pos]
  rw [ite_eq_right dd] at nn ⊢
  have dz := le_of_not_ge dd
  have rh : R ≤ L*(s.R+v*d) := by
    simpa [dd] using rcap
  have tn : 0 ≤ (s.T 0+δ*u.A) := by
    unfold Scale.T at nn ⊢
    linarith only [nn,mul_nonneg tp rp,mul_nonpos_of_nonneg_of_nonpos cp.le dz]
  have t := pow_le_pow_left₀ tn (show (s.T 0+δ*u.A) ≤ (s.T u.x+δ*u.A) by
    unfold Scale.T; linarith only [mul_pos cp u.xp]) 2
  have zero : eps*((s.T 0+δ*u.A)^2-u.N) ≤ 2*E := by
    linarith only [pos,sq_nonneg u.x,mul_le_mul_of_nonneg_left t ep]
  unfold Scale.T at zero neg0 neg mid ⊢
  have b0 := momentEnds (n:=u.N) (b:=2*E) dl dz 1 0 s.c (s.t+δ*u.A)
    (by linarith only [neg0]) (by linarith only [zero])
  simp only [Scale.RQ,mul_zero,add_zero] at mid
  have b1 := momentEnds (n:=u.N) (b:=2*E) dl dz (1-u.a*L*v) (-u.a*L*s.R)
    (s.c-c*L*v) (s.t+δ*u.A-c*L*s.R) (by linarith only [neg]) (by linarith only [mid])
  have b := momentEnds (n:=u.N) (b:=2*E) rp rh (-u.a) d (-c) (s.t+s.c*d+δ*u.A)
    (by linarith only [b0]) (by linarith only [b1])
  linarith only [b]

/-- Pay an additional δ per unit of deficit to increase the simultaneous
deduction on the total load. The entire surcharge is bounded by δA. -/
private lemma tiltLoads {s : Scale} {L c z δ : ℝ}
    (fit : Fits s u.a u.m u.w u.V u.p u.drift u.A u.N u.K u.paid u.P 0 L)
    (hp : 0 < L) (tp : 0 ≤ c) (dp : 0 ≤ δ) (tm : L*s.b*u.m*c ≤ u.a*(s.c+δ))
    (th : L*s.h*(1+c) ≤ s.c+δ) (tB : L*s.B*(1+c) ≤ s.c) (h : F.d ≤ z) :
    F.k + (∑ i ∈ F.L, L*F.active s F.L i) ≤
      (s.T z+δ*u.A) - c*((∑ i ∈ F.L, L*F.active s F.L i*F.a i)/u.a) := by
  let g := c/u.a
  have gp : 0 ≤ g := div_nonneg tp u.ap.le
  have ga : g*u.a = c := div_mul_cancel₀ c u.ap.ne'
  have gm : L*s.b*g*u.m ≤ s.c+δ := by
    unfold g
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ u.ap]
    linarith only [tm]
  have t (i) (hi : i ∈ F.L) : L*F.active s F.L i+g*(L*F.active s F.L i*F.a i) ≤
      s.c*(F.a i+M.mass (F.W i))+δ*F.a i := by
    simp only [active,ite_eq_left hi,load,Scale.load]
    have a := F.a0 hi
    have b := M.mass_nn (F.W i)
    rcases max_choice (s.h*F.a i+s.B*M.mass (F.W i)) (s.b*M.mass (F.W i)) with e|e
    · rw [e]
      have v : g*F.a i ≤ c := (mul_le_mul_of_nonneg_left (F.a1 hi) gp).trans_eq ga
      have nn := mul_nonneg hp.le (add_nonneg (mul_nonneg fit.hp.le a) (mul_nonneg fit.Bp b))
      linarith only [mul_le_mul_of_nonneg_left v nn,mul_le_mul_of_nonneg_right th a,
        mul_le_mul_of_nonneg_right tB b]
    rw [e]
    have v := (mul_le_mul_of_nonneg_left (F.small i hi)
      (mul_nonneg (mul_nonneg hp.le fit.bp.le) gp)).trans gm
    linarith only [mul_le_mul_of_nonneg_right fit.sb b,mul_le_mul_of_nonneg_right v a]
  have w := sum_le_sum t
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
    sum_add_distrib] at w
  have ww : (∑ i ∈ F.L, L*F.active s F.L i) +
      c*((∑ i ∈ F.L, L*F.active s F.L i*F.a i)/u.a) ≤
      s.c*((∑ i ∈ F.L, F.a i)+(∑ i ∈ F.L, M.mass (F.W i)))+δ*(∑ i ∈ F.L, F.a i) := by
    rw [← mul_sum,← mul_div_assoc,← div_mul_eq_mul_div]
    exact w
  have lo : (u.N:ℝ) ≤ F.k := Nat.cast_le.mpr F.low
  have cap : (∑ i ∈ F.L, F.a i)+(∑ i ∈ F.L, M.mass (F.W i)) ≤
      1-u.paid-u.m*(F.k-u.N:ℝ)+F.d := F.total
  have wd := mul_le_mul_of_nonneg_left (show (∑ i ∈ F.L, F.a i) ≤ u.A from F.deficit) dp
  have t1 := mul_le_mul_of_nonneg_left cap fit.cp.le
  have t2 := mul_le_mul_of_nonneg_left h fit.cp.le
  unfold Scale.T
  by_cases m : 1 ≤ s.c*u.m
  · linarith only [ww,wd,t1,t2,fit.ct,mul_le_mul_of_nonneg_right m (sub_nonneg.mpr lo)]
  have km := mul_le_mul_of_nonneg_left F.high (sub_nonneg.mpr (le_of_not_ge m))
  linarith only [ww,wd,t1,t2,km,fit.ct']

/-- On the negative interval, use either a signed affine bound on weighted
deficit or the constant cap. Both choices preserve convexity at the endpoints. -/
lemma simultaneousMoment {s : Scale} {L E c v δ : ℝ}
    (fit : Fits s u.a u.m u.w u.V u.p u.drift u.A u.N u.K u.paid u.P 0 L) (hl : 1 ≤ L)
    (p : F.Route s F.L (fun _ => ∅)) (dx : F.d ≤ u.x)
    (tp : 0 ≤ c) (dp : 0 ≤ δ) (tm : L*s.b*u.m*c ≤ u.a*(s.c+δ))
    (th : L*s.h*(1+c) ≤ s.c+δ) (tB : L*s.B*(1+c) ≤ s.c)
    (slope : v = 0 ∨ (v = s.B ∧ s.B*(1-u.paid) ≤ s.R ∧ s.B*(1-u.paid)+(s.h-s.B)*u.A ≤ s.R))
    (neg0 : u.η^2+eps*((s.T (-u.η)+δ*u.A)^2-u.N) ≤ 2*E)
    (neg : (u.η+u.a*L*(s.R-v*u.η))^2+eps*(((s.T (-u.η)+δ*u.A)-c*L*(s.R-v*u.η))^2-u.N) ≤ 2*E)
    (mid : (u.a*L*s.RQ 0)^2+eps*(((s.T 0+δ*u.A)-c*L*s.RQ 0)^2-u.N) ≤ 2*E)
    (pos : u.x^2+eps*((s.T u.x+δ*u.A)^2-u.N) ≤ 2*E)
    (pos' : (u.a*L*s.RQ u.x)^2+eps*(((s.T u.x+δ*u.A)-c*L*s.RQ u.x)^2-u.N) ≤ 2*E) :
    L*p.charge ≤ F.beta + 2*E := by
  have hp : 0 < L := zero_lt_one.trans_le hl
  let q := fun i => L*F.active s F.L i
  have val (i) (hi : i ∈ F.L) : q i ∈ Set.Icc (0:ℝ) 1 := by
    have bd := F.load_bounds fit hi
    simp only [q,active,ite_eq_left hi]
    exact ⟨mul_nonneg hp.le bd.1, (mul_le_mul_of_nonneg_left bd.2 hp.le).trans fit.cap⟩
  let P := if 0 ≤ F.d then s.RQ u.x else s.R+v*F.d
  have weighted : (∑ i ∈ F.L, F.load s i*F.a i) ≤ u.a*P := by
    unfold P
    split
    · exact F.deficitLoads fit dx u.xp.le
    next h =>
      rcases slope with e|⟨e,f,g⟩
      · simpa [Scale.RQ,e] using F.deficitLoads fit (le_of_not_ge h) le_rfl
      rw [e]
      exact F.deficitLoadsAffine fit le_rfl f g
  have ht := F.tiltLoads fit hp tp dp tm th tB (z:=if 0 ≤ F.d then u.x else F.d)
    (by split; exact dx; exact le_rfl)
  let R := (∑ i ∈ F.L, q i*F.a i)/u.a
  have eq : u.a*R = ∑ i ∈ F.L, q i*F.a i := mul_div_cancel₀ _ u.ap.ne'
  obtain ⟨b,n,g⟩ := F.moment val (Q:=L*P)
    (by
      have e : ∑ i ∈ F.L, q i * F.a i = L*(∑ i ∈ F.L, F.load s i * F.a i) := by
        rw [mul_sum]; exact sum_congr rfl fun i hi => by simp [q,active,hi,mul_assoc]
      rw [e]
      linarith only [mul_le_mul_of_nonneg_left weighted hp.le]) ht
  have rp : 0 ≤ R := div_nonneg n u.ap.le
  have cap : R ≤ L*P := le_of_mul_le_mul_left (eq.trans_le g) u.ap
  have non := (add_nonneg (Nat.cast_nonneg (α:=ℝ) F.k)
    (sum_nonneg (s:=F.L) (f:=q) fun i hi => (val i hi).1)).trans ht
  have bd := tiltMoment tp fit.cp dx F.lo rp neg0 neg mid pos pos' cap non
  rw [eq] at bd
  refine (p.frac hl).trans (b.trans ?_)
  rw [add_assoc]
  exact add_le_add_right bd _


/-- The same routing matrix can be priced at a second scale. Only the
linear upper bound on the sum changes. For k ≤ K, take three quarters
of the scale-four bound and add one quarter of K. -/
lemma auxiliaryMoment (p : F.Route u.coarse F.L (fun _ => ∅)) (dx : F.d ≤ u.x) :
    3*p.charge ≤ F.beta + 2*(0.84*u.rawU) := by
  let s : Scale := {u.coarse with
    c := 0.75*u.coarse.c
    t := u.K + 0.75*(u.coarse.t-u.K)}
  have fc := u.fc
  have nk : (u.N:ℝ) ≤ u.K := (Nat.cast_le.mpr u.order).trans u.kcap
  have fit : Fits s u.a u.m u.w u.V u.p u.drift u.A u.N u.K u.paid u.P 0 3 := by
    refine ⟨fc.vp,fc.vV,fc.bp,fc.hp,?_,fc.mp,fc.dp,fc.qp,?_,fc.large,fc.small,
      fc.glob,fc.loc,?_,?_,?_,fc.cq,fc.cq',fc.Bp,fc.Bb,fc.rp,fc.Bs,fc.cr,fc.cr',?_,?_⟩
    · exact mul_pos (by norm_num) fc.cp
    · dsimp only [s];linarith only [u.kp,fc.tp]
    · dsimp only [s];linarith only [fc.mp,fc.cap]
    · dsimp only [s];linarith only [fc.sh]
    · dsimp only [s];linarith only [fc.sb]
    · dsimp only [s];linarith only [fc.ct,nk]
    · dsimp only [s];linarith only [fc.ct']
  let q : F.Route s F.L (fun _ => ∅) :=
    ⟨p.t,p.π,p.tn,p.th,p.loss,p.credit,p.pn,p.src,p.full,p.col⟩
  have price (z : ℝ) : s.T z + (0.75*u.surcharge)*u.A =
      u.K+0.75*(u.coarse.T z+u.surcharge*u.A-u.K) := by
    unfold Scale.T
    dsimp only [s]
    ring
  refine F.simultaneousMoment (E:=0.84*u.rawU) (v:=u.Bneg) fit (by norm_num) q dx
    u.tilt0 (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.75) u.cost) ?_ ?_ ?_ u.slope ?_ ?_ ?_ ?_ ?_
  · dsimp only [s];linarith only [u.tiltm]
  · dsimp only [s];linarith only [u.tilth]
  · dsimp only [s];linarith only [u.tiltB]
  · rw [price];exact u.aneg0
  · rw [price];exact u.aneg
  · rw [price];exact u.amid
  · rw [price];exact u.apos
  · rw [price];exact u.apos'
