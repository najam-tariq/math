import NT.DynamicalSystems.BasinCrisis.PerturbedQuarterPhase

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology BoundedContinuousFunction BasinCrisis

noncomputable section

/-- Pointwise contraction toward the fixed center is enough
for convergence on the entire closed neighborhood. -/
theorem local_point_contraction_geom {Z : Type*} [MetricSpace Z] (T : Z→Z)
    (z₀ : Z) {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hq' : q<1)
    (h : ∀ z, dist z z₀ ≤ a → dist (T z) z₀ ≤ q*dist z z₀)
    {z : Z} (hz : dist z z₀ ≤ a) :
    ∀ n : ℕ, dist ((T^[n]) z) z₀ ≤ q^n*a := by
  intro n
  induction n with
  | zero => simpa only [iterate_zero_apply,pow_zero,one_mul] using hz
  | succ n ih =>
    have hq₁ : q^n*a ≤ a := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq'.le) ha
    rw [iterate_succ_apply',pow_succ']
    exact (h _ (ih.trans hq₁)).trans ((mul_le_mul_of_nonneg_left ih hq).trans_eq (by ring))

theorem local_point_contraction_tendsto {Z : Type*} [MetricSpace Z] (T : Z→Z)
    (z₀ : Z) {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hq' : q<1)
    (h : ∀ z, dist z z₀ ≤ a → dist (T z) z₀ ≤ q*dist z z₀)
    {z : Z} (hz : dist z z₀ ≤ a) :
    Tendsto (fun n : ℕ => (T^[n]) z) atTop (𝓝 z₀) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (local_point_contraction_geom T z₀ ha hq hq' h hz) (by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const a)

private theorem projected_center_distance (p q : CenterVector) :
    dist (((p.1:ℝ):Circle),p.2) (((q.1:ℝ):Circle),q.2) ≤ ‖p-q‖ := by
  change max (dist (p.1:Circle) (q.1:Circle)) (dist p.2 q.2) ≤ max ‖p.1-q.1‖ ‖p.2-q.2‖
  apply max_le_max
  · rw [dist_eq_norm,←AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  · rfl

set_option maxHeartbeats 1400000 in
/-- In the invariant quarter graph, a local center block
bound plus the horizontal feedback times the sheet slope
gives a strict contraction toward the actual continued
fixed point. No differentiability of the invariant sheet is
needed. -/
theorem ContinuedQuarterSheets.attracts_near_fixed_geom
    {L : LiftState→LiftState} {F : State→State}
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {k : ℕ} {w τ : ℝ} (S : ContinuedQuarterSheets L F hIn k w τ)
    (hL : Differentiable ℝ L) (hLift : Semiconj liftProjection L F)
    {p : LiftState} (hp : p.2.2∈Icc 0 highTop)
    (hShift : L p=p+deckTranslation (k:ℤ) 0)
    (hFix : F (liftProjection p)=liftProjection p)
    {a d B : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hMargin : d+B*τ<1)
    (hD : ∀ q∈Metric.closedBall p a, ‖derivativeBlockD (fderiv ℝ L q)‖ ≤ d)
    (hHoriz : ∀ x y z, dist (sheetCenter F hIn x z) (sheetCenter F hIn y z) ≤ B*|x-y|)
    (z : UpperSheetCenter) (hz : dist z ((p.2.1:Circle),⟨p.2.2,hp⟩) ≤ a) :
    ∀ n : ℕ, dist ((F^[n]) (upperSheetPoint (S.stable z:Circle) z)) (liftProjection p) ≤
      (max 1 τ*a)*(d+B*τ)^n := by
  let z₀ : UpperSheetCenter := ((p.2.1:Circle),⟨p.2.2,hp⟩)
  let T (z : UpperSheetCenter) := sheetCenter F hIn (S.stable z) z
  have hX : p.1=S.stable z₀ := S.contains_shift_fixed hLift hτ p hp hShift
  have hAt : upperSheetPoint (S.stable z₀:Circle) z₀=liftProjection p := by
    rw [←hX]
    rfl
  have hY : sheetCenter F hIn p.1 z₀=z₀ := by
    have h' := congrArg Prod.snd hFix
    change ((sheetCenter F hIn p.1 z₀).1,(sheetCenter F hIn p.1 z₀).2.val)=(z₀.1,z₀.2.val) at h'
    have hθ : (sheetCenter F hIn p.1 z₀).1=z₀.1 := congrArg (fun w : Circle×ℝ => w.1) h'
    have hh : (sheetCenter F hIn p.1 z₀).2.val=z₀.2.val := congrArg (fun w : Circle×ℝ => w.2) h'
    exact Prod.ext hθ (Subtype.ext hh)
  have hDirect (c : UpperSheetCenter) (hc : dist c z₀ ≤ a) :
      dist (sheetCenter F hIn p.1 c) z₀ ≤ d*dist c z₀ := by
    obtain ⟨v,hv,hDist⟩ := nearby_circle_representative p.2.1 c.1
    let v₁ : CenterVector := (v,c.2.val)
    have hDist' : ‖v₁-p.2‖=dist c z₀ := by
      change max ‖v-p.2.1‖ ‖c.2.val-p.2.2‖ =
        max (dist c.1 (p.2.1:Circle)) (dist c.2.val p.2.2)
      rw [Real.norm_eq_abs,hDist]
      rfl
    let A : Set CenterVector := Metric.closedBall p.2 a
    have hp₂ : p.2∈A := Metric.mem_closedBall_self ha
    have hv₁ : v₁∈A := Metric.mem_closedBall.mpr (by rw [dist_eq_norm,hDist']; exact hc)
    let f (u : CenterVector) := (L (p.1,u)).2
    have hDer (u : CenterVector) :
        HasFDerivAt f (derivativeBlockD (fderiv ℝ L (p.1,u))) u := by
      have h' := (hL (p.1,u)).hasFDerivAt.comp u
        ((hasFDerivAt_const p.1 u).prodMk (hasFDerivAt_id u))
      exact h'.snd
    have hOp (u : CenterVector) (hu : u∈A) : ‖derivativeBlockD (fderiv ℝ L (p.1,u))‖ ≤ d := by
      apply hD
      apply Metric.mem_closedBall.mpr
      change max (dist p.1 p.1) (dist u p.2) ≤ a
      rw [dist_self,max_eq_right dist_nonneg]
      exact Metric.mem_closedBall.mp hu
    have hM := (convex_closedBall p.2 a).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hDer x).hasFDerivWithinAt) hOp hp₂ hv₁
    have hx := sheetCenter_on_real hLift (hIn:=hIn) p.1 v c hv
    have hz' := sheetCenter_on_real hLift (hIn:=hIn) p.1 p.2.1 z₀ rfl
    rw [hY] at hz'
    change dist ((sheetCenter F hIn p.1 c).1,(sheetCenter F hIn p.1 c).2.val)
      (z₀.1,z₀.2.val) ≤ _
    rw [hx,hz']
    exact (projected_center_distance (f v₁) (f p.2)).trans (by rwa [hDist'] at hM)
  have hContract (c : UpperSheetCenter) (hc : dist c z₀ ≤ a) :
      dist (T c) z₀ ≤ (d+B*τ)*dist c z₀ := by
    have hSlope : |S.stable c-p.1| ≤ τ*dist c z₀ := by
      rw [hX]
      exact S.stable_small.2 _ _
    have hm := dist_triangle (T c) (sheetCenter F hIn p.1 c) z₀
    have hh := (hHoriz (S.stable c) p.1 c).trans (mul_le_mul_of_nonneg_left hSlope hB)
    change dist (T c) (sheetCenter F hIn p.1 c) ≤ B*(τ*dist c z₀) at hh
    nlinarith only [hm,hh,hDirect c hc]
  have hGeom := local_point_contraction_geom T z₀ ha (add_nonneg hd (mul_nonneg hB hτ)) hMargin hContract hz
  have hSemi : Semiconj (fun c : UpperSheetCenter => upperSheetPoint (S.stable c:Circle) c) T F :=
    fun c => (S.stable_maps hLift c).symm
  have hGraph (c : UpperSheetCenter) :
      dist (upperSheetPoint (S.stable c:Circle) c) (liftProjection p) ≤ (max 1 τ)*dist c z₀ := by
    rw [←hAt]
    change max (dist (S.stable c:Circle) (S.stable z₀:Circle)) (dist c z₀) ≤ _
    apply max_le
    · have hProj : dist (S.stable c:Circle) (S.stable z₀:Circle) ≤ |S.stable c-S.stable z₀| := by
        rw [dist_eq_norm,←AddCircle.coe_sub,←Real.norm_eq_abs]
        exact QuotientAddGroup.norm_mk_le_norm
      exact hProj.trans ((S.stable_small.2 c z₀).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) τ) (dist_nonneg (x:=c) (y:=z₀))
  intro n
  rw [←hSemi.iterate_right]
  exact (hGraph _).trans ((mul_le_mul_of_nonneg_left (hGeom n)
    (zero_le_one.trans (le_max_left _ _))).trans_eq (by ring))

theorem ContinuedQuarterSheets.attracts_near_fixed
    {L : LiftState→LiftState} {F : State→State}
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {k : ℕ} {w τ : ℝ} (S : ContinuedQuarterSheets L F hIn k w τ)
    (hL : Differentiable ℝ L) (hLift : Semiconj liftProjection L F)
    {p : LiftState} (hp : p.2.2∈Icc 0 highTop)
    (hShift : L p=p+deckTranslation (k:ℤ) 0)
    (hFix : F (liftProjection p)=liftProjection p)
    {a d B : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hMargin : d+B*τ<1)
    (hD : ∀ q∈Metric.closedBall p a, ‖derivativeBlockD (fderiv ℝ L q)‖ ≤ d)
    (hHoriz : ∀ x y z, dist (sheetCenter F hIn x z) (sheetCenter F hIn y z) ≤ B*|x-y|)
    (z : UpperSheetCenter) (hz : dist z ((p.2.1:Circle),⟨p.2.2,hp⟩) ≤ a) :
    Tendsto (fun n : ℕ => (F^[n]) (upperSheetPoint (S.stable z:Circle) z)) atTop
      (𝓝 (liftProjection p)) := by
  have hq := add_nonneg hd (mul_nonneg hB hτ)
  have hBound := S.attracts_near_fixed_geom hL hLift hp hShift hFix ha hd hB hτ hMargin hD hHoriz z hz
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) hBound (by simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq hMargin).const_mul (max 1 τ*a))

#print axioms local_point_contraction_geom
#print axioms local_point_contraction_tendsto
#print axioms ContinuedQuarterSheets.attracts_near_fixed_geom
#print axioms ContinuedQuarterSheets.attracts_near_fixed

end
end BasinCrisis
