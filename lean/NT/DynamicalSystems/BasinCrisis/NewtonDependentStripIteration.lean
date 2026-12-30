import NT.DynamicalSystems.BasinCrisis.NewtonTubeIteration

namespace BasinCrisis

open Set Filter Finset Metric
open scoped Topology
noncomputable section

/-- Newton iteration on shrinking domains. The step bound is measured
on the next domain before making the next step. Traces on the limiting
domain serve only to take the limit and to evaluate the residual. -/
theorem newton_restricting_iteration
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    {Z Y : Type*} [MetricSpace Z] [CompleteSpace Z] [MetricSpace Y]
    (seed : ∀ n, X n)
    (restrict : ∀ n, X n → X (n+1)) (view : ∀ n, X n → Z)
    (hRestrict : ∀ n x y, dist (restrict n x) (restrict n y) ≤ dist x y)
    (hSeed : ∀ n, restrict n (seed n) = seed (n+1))
    (hView : ∀ n x y, dist (view n x) (view n y) ≤ dist x y)
    (hViewRestrict : ∀ n x, view (n+1) (restrict n x) = view n x)
    (target : Y) (E : ∀ n, X n → ℝ) (observe : Z → Y)
    (Admissible : ∀ n, X n → Prop) (Step : ∀ n, X n → X (n+1) → Prop)
    {r A b B q : ℝ} (hA : 0 < A) (hb : 1 ≤ b) (hB : 0 ≤ B)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hRoom : (B/(A*b))*q/(1-q) ≤ r)
    (hAdmissible : Admissible 0 (seed 0)) (hInit : E 0 (seed 0) ≤ newtonTolerance A b q 0)
    (hCont : ContinuousOn observe (closedBall (view 0 (seed 0)) r))
    (hObserve : ∀ n x, Admissible n x → dist x (seed n) ≤ r → dist (observe (view n x)) target ≤ E n x)
    (hStep : ∀ n x, Admissible n x → dist x (seed n) ≤ r → E n x ≤ newtonTolerance A b q n →
      ∃ y, Admissible (n+1) y ∧ Step n x y ∧ dist (restrict n x) y ≤ B*b^n*E n x ∧
        E (n+1) y ≤ A*b^n*(E n x)^2) :
    ∃ (x : ∀ n, X n) (xLim : Z), x 0 = seed 0 ∧
      (∀ n, Admissible n (x n) ∧ Step n (x n) (x (n+1)) ∧
        E n (x n) ≤ newtonTolerance A b q n ∧
        dist (x n) (seed n) ≤ ∑ j ∈ range n, (B/(A*b))*q^(j+1)) ∧
      Tendsto (fun n => view n (x n)) atTop (𝓝 xLim) ∧
        dist xLim (view 0 (seed 0)) ≤ r ∧ observe xLim = target := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  let D := B/(A*b)
  have hD : 0 ≤ D := div_nonneg hB (mul_pos hA hb₀).le
  let a (n : ℕ) := D*q^(n+1)
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have hsum := newtonGeometric_displacement_sum hD hq₀ hq₁
  let budget (n : ℕ) := ∑ j ∈ range n, a j
  have hbudget (n : ℕ) : budget n ≤ r :=
    (hsum.summable.sum_le_tsum (range n) (fun j _ => ha j)).trans (hsum.tsum_eq.symm ▸ hRoom)
  let F (n : ℕ) := {x : X n // Admissible n x ∧ dist x (seed n) ≤ budget n ∧ E n x ≤ newtonTolerance A b q n}
  let xStart : F 0 := ⟨seed 0,hAdmissible,by simp [budget],hInit⟩
  have next (n : ℕ) (x : F n) :
      ∃ y : F (n+1), Step n x.val y.val ∧ dist (restrict n x.val) y.val ≤ a n := by
    have hx := x.property.2.1.trans (hbudget n)
    have hE₀ := dist_nonneg.trans (hObserve n x.val x.property.1 hx)
    obtain ⟨y,hyA,hys,hyd,hyE⟩ := hStep n x.val x.property.1 hx x.property.2.2
    have hdist : dist (restrict n x.val) y ≤ a n :=
      hyd.trans ((mul_le_mul_of_nonneg_left x.property.2.2 (by positivity)).trans
        (newtonTolerance_correction hA hb₀ hB hq₀ hq₁.le n))
    have hyB : dist y (seed (n+1)) ≤ budget (n+1) := by
      change dist y (seed (n+1)) ≤ ∑ j ∈ range (n+1), a j
      rw [sum_range_succ,← hSeed n]
      calc
        _ ≤ dist y (restrict n x.val) + dist (restrict n x.val) (restrict n (seed n)) := dist_triangle _ _ _
        _ ≤ a n + budget n := add_le_add (by simpa only [dist_comm] using hdist)
          ((hRestrict n _ _).trans x.property.2.1)
        _ = _ := add_comm _ _
    have hyR : E (n+1) y ≤ newtonTolerance A b q (n+1) := by
      rw [← newtonTolerance_succ hA hb₀ n]
      have hp : (E n x.val)^2 ≤ (newtonTolerance A b q n)^2 := by gcongr; exact x.property.2.2
      exact hyE.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    exact ⟨⟨y,hyA,hyB,hyR⟩,hys,hdist⟩
  let u : ∀ n, F n := fun n => Nat.rec xStart (fun n x => (next n x).choose) n
  let x (n : ℕ) := (u n).val
  let z (n : ℕ) := view n (x n)
  have hstep (n : ℕ) : Step n (x n) (x (n+1)) ∧ dist (restrict n (x n)) (x (n+1)) ≤ a n :=
    (next n (u n)).choose_spec
  have hball (n : ℕ) : dist (x n) (seed n) ≤ r := (u n).property.2.1.trans (hbudget n)
  have href (n : ℕ) : view n (seed n) = view 0 (seed 0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← hSeed n,hViewRestrict,ih]
  have hzball (n : ℕ) : dist (z n) (view 0 (seed 0)) ≤ r := by
    rw [← href n]
    exact (hView n _ _).trans (hball n)
  have hzd (n : ℕ) : dist (z n) (z (n+1)) ≤ a n := by
    change dist (view n (x n)) (view (n+1) (x (n+1))) ≤ a n
    rw [← hViewRestrict n (x n)]
    exact (hView (n+1) _ _).trans (hstep n).2
  obtain ⟨xLim,hLim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable a hzd hsum.summable)
  have hlim : dist xLim (view 0 (seed 0)) ≤ r :=
    isClosed_closedBall.mem_of_tendsto hLim (Eventually.of_forall hzball)
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁
  have hpow : Tendsto (fun n : ℕ => (1/A)*q^(n+1)) atTop (𝓝 0) := by
    have hh := hq.const_mul ((1/A)*q)
    convert hh using 1
    · funext n; rw [pow_succ]; ring
    · rw [mul_zero]
  have hz : Tendsto (fun n => dist (observe (z n)) target) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hObserve n _ (u n).property.1 (hball n)).trans ((u n).property.2.2.trans
        (newtonTolerance_geometric hA hb hq₀ hq₁.le n))) hpow
  have hWithin : Tendsto z atTop (𝓝[closedBall (view 0 (seed 0)) r] xLim) :=
    tendsto_nhdsWithin_iff.mpr ⟨hLim,Eventually.of_forall hzball⟩
  have htarget : Tendsto (fun n => dist (observe (z n)) target) atTop
      (𝓝 (dist (observe xLim) target)) :=
    ((hCont xLim hlim).tendsto.comp hWithin).dist (tendsto_const_nhds : Tendsto (fun _ : ℕ => target) atTop (𝓝 target))
  refine ⟨x,xLim,rfl,fun n => ⟨(u n).property.1,(hstep n).1,(u n).property.2.2,(u n).property.2.1⟩,
    hLim,hlim,dist_eq_zero.mp (tendsto_nhds_unique htarget hz)⟩

#print axioms newton_restricting_iteration

end
end BasinCrisis
