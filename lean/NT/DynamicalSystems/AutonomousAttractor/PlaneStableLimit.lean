import NT.DynamicalSystems.AutonomousAttractor.PlaneLeastStretchOrbit

namespace AutonomousStrange.BaseProjective

open Filter Function Set
open scoped Topology
noncomputable section

/-- Determinant-one plane products with uniformly bounded factors. -/
structure PlaneProductSequence where
  product : ℕ → ℂ →L[ℝ] ℂ
  step : ℕ → ℂ →L[ℝ] ℂ
  succ_eq : ∀ n, product (n+1)=(step n).comp (product n)
  area_product : ∀ n u v, wedge (product n u) (product n v)=wedge u v
  area_step : ∀ n u v, wedge (step n u) (step n v)=wedge u v
  bound : ℝ
  step_le : ∀ n, ‖step n‖≤bound

namespace PlaneProductSequence
variable (P : PlaneProductSequence)

def stretch (n : ℕ) : ℝ := ‖P.product n‖

theorem stretch_pos (n : ℕ) : 0<P.stretch n :=
  plane_area_opNorm_pos _ (P.area_product n)

theorem bound_nonneg : 0≤P.bound := (norm_nonneg _).trans (P.step_le 0)

def leastLine (n : ℕ) : UnitAddCircle := leastStretchLine (P.product n) (P.area_product n)

theorem leastLine_step (n : ℕ) :
    dist (P.leastLine n) (P.leastLine (n+1))≤P.bound/(2*(P.stretch n*P.stretch (n+1))) := by
  unfold leastLine stretch
  have he : P.product (n+1)=(P.step n).comp (P.product n) := P.succ_eq n
  simp only [he]
  exact leastStretchLine_step _ _ (P.area_product n) (P.area_step n) _ (P.step_le n)

/-- A positive log-operator-norm exponent controls the finite most
contracting lines by a summable geometric bound. -/
theorem leastLine_step_eventually_geometric {L κ : ℝ} (hκ : 0<κ) (hκL : κ<L)
    (hGrowth : Tendsto (fun n : ℕ => Real.log (P.stretch n)/(n:ℝ)) atTop (𝓝 L)) :
    ∀ᶠ n : ℕ in atTop, dist (P.leastLine n) (P.leastLine (n+1))≤
      (P.bound/2)*(Real.exp (-2*κ))^n := by
  have hLo : ∀ᶠ n : ℕ in atTop, Real.exp (κ*(n:ℝ))≤P.stretch n := by
    filter_upwards [eventually_gt_atTop (0:ℕ),hGrowth.eventually (lt_mem_nhds hκL)]
      with n hn hr
    exact (Real.le_log_iff_exp_le (P.stretch_pos n)).mp
      ((lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp hr).le
  obtain ⟨N,hN⟩ := eventually_atTop.mp hLo
  filter_upwards [eventually_ge_atTop N] with n hn
  have ha := hN n hn
  have hb : Real.exp (κ*(n:ℝ))≤P.stretch (n+1) := by
    have hlt : κ*(n:ℝ)≤κ*((n+1:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) hκ.le
    exact (Real.exp_le_exp.mpr hlt).trans (hN (n+1) (hn.trans (Nat.le_succ n)))
  refine (P.leastLine_step n).trans ?_
  have hd : 0<2*(Real.exp (κ*(n:ℝ))*Real.exp (κ*(n:ℝ))) := by positivity
  have hD : 2*(Real.exp (κ*(n:ℝ))*Real.exp (κ*(n:ℝ)))≤2*(P.stretch n*P.stretch (n+1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul ha hb (Real.exp_pos _).le (P.stretch_pos _).le) (by norm_num)
  refine (div_le_div_of_nonneg_left P.bound_nonneg hd hD).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_nat_mul,div_mul_eq_div_div]
  have he : κ*(n:ℝ)+κ*(n:ℝ)=-((n:ℝ)*(-2*κ)) := by ring
  rw [he,Real.exp_neg,div_inv_eq_mul]

/-- Convergence of the finite least stretch lines, with a tail estimate
valid for every positive rate strictly below the operator norm exponent. -/
theorem leastLine_limit {L : ℝ} (hL : 0<L)
    (hGrowth : Tendsto (fun n : ℕ => Real.log (P.stretch n)/(n:ℝ)) atTop (𝓝 L)) :
    ∃ s : UnitAddCircle, Tendsto P.leastLine atTop (𝓝 s) ∧ ∀ κ : ℝ, 0<κ → κ<L →
      ∀ᶠ n : ℕ in atTop, dist (P.leastLine n) s ≤
        ((P.bound/2)/(1-Real.exp (-2*κ)))*(Real.exp (-2*κ))^n := by
  have hTail (κ : ℝ) (hκ : 0<κ) (hκL : κ<L) :
      ∃ N : ℕ, ∀ n : ℕ, dist (P.leastLine (n+N)) (P.leastLine (n+1+N))≤
        ((P.bound/2)*(Real.exp (-2*κ))^N)*(Real.exp (-2*κ))^n := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (P.leastLine_step_eventually_geometric hκ hκL hGrowth)
    refine ⟨N,fun n => ?_⟩
    have h := hN (n+N) (by omega)
    rw [show n+N+1=n+1+N by omega,pow_add] at h
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  obtain ⟨N,hN⟩ := hTail (L/2) (half_pos hL) (half_lt_self hL)
  have hr (κ : ℝ) (hκ : 0<κ) : Real.exp (-2*κ)<1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hc : CauchySeq (fun n => P.leastLine (n+N)) :=
    cauchySeq_of_le_geometric _ _ (hr _ (half_pos hL)) hN
  obtain ⟨s,hs⟩ := cauchySeq_tendsto_of_complete hc
  have hsFull : Tendsto P.leastLine atTop (𝓝 s) := (tendsto_add_atTop_iff_nat N).mp hs
  refine ⟨s,hsFull,fun κ hκ hκL => ?_⟩
  obtain ⟨M,hM⟩ := hTail κ hκ hκL
  have hmLim := (tendsto_add_atTop_iff_nat M).mpr hsFull
  filter_upwards [eventually_ge_atTop M] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := dist_le_of_le_geometric_of_tendsto _ _ (hr _ hκ) hM hmLim j
  rw [show M+j=j+M by omega,pow_add]
  simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h

theorem stretch_exp_bounds {L : ℝ}
    (hGrowth : Tendsto (fun n : ℕ => Real.log (P.stretch n)/(n:ℝ)) atTop (𝓝 L))
    {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, Real.exp ((L-δ)*(n:ℝ))≤P.stretch n ∧
      P.stretch n≤Real.exp ((L+δ)*(n:ℝ)) := by
  have h1 : L-δ<L := by linarith
  have h2 : L<L+δ := by linarith
  filter_upwards [eventually_gt_atTop (0:ℕ),hGrowth.eventually (lt_mem_nhds h1),
    hGrowth.eventually (gt_mem_nhds h2)] with n hn hlo hhi
  have h : (0:ℝ)<(n:ℝ) := Nat.cast_pos.mpr hn
  exact ⟨(Real.le_log_iff_exp_le (P.stretch_pos n)).mp ((lt_div_iff₀ h).mp hlo).le,
    (Real.log_le_iff_le_exp (P.stretch_pos n)).mp ((div_lt_iff₀ h).mp hhi).le⟩

/-- The limiting least-stretch line attains the negative of the positive
operator norm exponent. The lower bound is forced by area preservation;
the upper bound compares the limit line to each finite least-stretch line. -/
theorem exists_unit_vector_with_negative_exponent {L : ℝ} (hL : 0<L)
    (hGrowth : Tendsto (fun n : ℕ => Real.log (P.stretch n)/(n:ℝ)) atTop (𝓝 L)) :
    ∃ v : ℂ, ‖v‖=1 ∧
      Tendsto (fun n : ℕ => Real.log ‖P.product n v‖/(n:ℝ)) atTop (𝓝 (-L)) := by
  obtain ⟨s,_,hS⟩ := P.leastLine_limit hL hGrowth
  let v := representativeVector s
  have hv : ‖v‖=1 := by
    change ‖(Circle.exp (Real.pi*representativeAngle s):ℂ)‖=1
    exact Circle.norm_coe _
  have hv' : v≠0 := representativeVector_ne s
  have hLine : circleLine v hv'=s := representativeVector_line s
  refine ⟨v,hv,?_⟩
  have hLower (n : ℕ) : (P.stretch n)⁻¹≤‖P.product n v‖ := by
    have h := plane_area_norm_lower (P.product n) (P.area_product n) v
    rw [hv] at h
    rw [← one_div]
    exact (div_le_iff₀' (P.stretch_pos n)).2 h
  have hpos (n : ℕ) : 0<‖P.product n v‖ :=
    (inv_pos.mpr (P.stretch_pos n)).trans_le (hLower n)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := min (L/2) (ε/8)
  have hδ : 0<δ := lt_min (half_pos hL) (by positivity)
  have hδL : δ≤L/2 := min_le_left _ _
  have hδε : δ≤ε/8 := min_le_right _ _
  let κ := L-δ
  have hκ : 0<κ := by dsimp [κ]; linarith
  have hκL : κ<L := by dsimp [κ]; linarith
  let r := Real.exp (-2*κ)
  let D := (P.bound/2)/(1-r)
  let C := 1+Real.pi*D
  have hr : r<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hD : 0≤D := div_nonneg (div_nonneg P.bound_nonneg (by norm_num)) (sub_nonneg.mpr hr.le)
  have hC : 0<C := by dsimp [C]; positivity
  have hConst : ∀ᶠ n : ℕ in atTop, Real.log C/(n:ℝ)<ε/4 :=
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log C)).eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_gt_atTop (0:ℕ),hConst,P.stretch_exp_bounds hGrowth hδ,
    hS κ hκ hκL] with n hn hcn hExp hDist
  have hN : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hlo : -L-δ≤Real.log ‖P.product n v‖/(n:ℝ) := by
    have hA := Real.log_le_log (inv_pos.mpr (P.stretch_pos n)) (hLower n)
    have hB := Real.log_le_log (P.stretch_pos n) hExp.2
    rw [Real.log_inv] at hA
    rw [Real.log_exp] at hB
    apply (le_div_iff₀ hN).2
    linarith only [hA,hB]
  have hInv : (P.stretch n)⁻¹≤Real.exp ((-L+3*δ)*(n:ℝ)) := by
    have hA := (inv_le_inv₀ (P.stretch_pos n) (Real.exp_pos _)).2 hExp.1
    rw [← Real.exp_neg] at hA
    exact hA.trans (Real.exp_le_exp.mpr (by nlinarith only [hδ,hN]))
  have hDist' : dist (P.leastLine n) s≤D*Real.exp ((-2*κ)*(n:ℝ)) := by
    rw [mul_comm (-2*κ),Real.exp_nat_mul]
    exact hDist
  have hProduct : Real.pi*dist (P.leastLine n) s*P.stretch n≤
      Real.pi*D*Real.exp ((-L+3*δ)*(n:ℝ)) := by
    calc
      _ ≤ (Real.pi*(D*Real.exp ((-2*κ)*(n:ℝ))))*Real.exp ((L+δ)*(n:ℝ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hDist' Real.pi_pos.le) hExp.2
        · exact (P.stretch_pos n).le
        · positivity
      _ = _ := by
        rw [← mul_assoc Real.pi D,mul_assoc (Real.pi*D),← Real.exp_add]
        have he : (-2*κ)*(n:ℝ)+(L+δ)*(n:ℝ)=(-L+3*δ)*(n:ℝ) := by dsimp [κ]; ring
        rw [he]
  have hNorm : ‖P.product n v‖≤C*Real.exp ((-L+3*δ)*(n:ℝ)) := by
    have h := norm_apply_le_of_leastStretchLine (P.product n) (P.area_product n) hv hv'
    change ‖P.product n v‖≤(P.stretch n)⁻¹+
      Real.pi*dist (P.leastLine n) (circleLine v hv')*P.stretch n at h
    rw [hLine] at h
    exact (h.trans (add_le_add hInv hProduct)).trans_eq (by dsimp [C]; ring)
  have hLog := Real.log_le_log (hpos n) hNorm
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at hLog
  have hhi : Real.log ‖P.product n v‖/(n:ℝ)≤Real.log C/(n:ℝ)+(-L+3*δ) := by
    have he := div_le_div_of_nonneg_right hLog hN.le
    rwa [add_div,mul_div_cancel_right₀ _ hN.ne'] at he
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hlo,hδε,hε],by linarith only [hhi,hcn,hδε,hε]⟩

/-- A line independent of the limiting contracting line grows at the
positive operator norm exponent. The preserved nonzero area gives the
lower bound; the operator norm gives the upper bound. -/
theorem exponent_of_independent_contracting_vector {L : ℝ} {s v : ℂ}
    (hW : wedge v s≠0)
    (hGrowth : Tendsto (fun n : ℕ => Real.log (P.stretch n)/(n:ℝ)) atTop (𝓝 L))
    (hStable : Tendsto (fun n : ℕ => Real.log ‖P.product n s‖/(n:ℝ)) atTop (𝓝 (-L))) :
    Tendsto (fun n : ℕ => Real.log ‖P.product n v‖/(n:ℝ)) atTop (𝓝 L) := by
  have hv : v≠0 := fun h => hW (by simp [h,wedge])
  have hs : s≠0 := fun h => hW (by simp [h,wedge])
  have hpos (n : ℕ) (u : ℂ) (hu : u≠0) : 0<‖P.product n u‖ := by
    by_contra! h
    have hz : ‖P.product n u‖=0 := le_antisymm h (norm_nonneg _)
    have hLo := plane_area_norm_lower (P.product n) (P.area_product n) u
    rw [hz,mul_zero] at hLo
    exact (norm_pos_iff.mpr hu).not_ge hLo
  let c := Real.log |wedge v s|
  let k := Real.log ‖v‖
  have hlo := (tendsto_const_div_atTop_nhds_zero_nat c).sub hStable
  rw [zero_sub,neg_neg] at hlo
  have hhi := hGrowth.add (tendsto_const_div_atTop_nhds_zero_nat k)
  rw [add_zero] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have he := abs_wedge_le_norm_mul (P.product n v) (P.product n s)
    rw [P.area_product] at he
    have hlog := Real.log_le_log (abs_pos.mpr hW) he
    rw [Real.log_mul (hpos n v hv).ne' (hpos n s hs).ne'] at hlog
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by dsimp [c]; linarith only [hlog]) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hlog := Real.log_le_log (hpos n v hv) ((P.product n).le_opNorm v)
    change Real.log ‖P.product n v‖≤Real.log (P.stretch n*‖v‖) at hlog
    rw [Real.log_mul (P.stretch_pos n).ne' (norm_ne_zero_iff.mpr hv)] at hlog
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _)

#print axioms leastLine_step
#print axioms leastLine_limit
#print axioms exists_unit_vector_with_negative_exponent
#print axioms exponent_of_independent_contracting_vector

end PlaneProductSequence
end
end AutonomousStrange.BaseProjective
