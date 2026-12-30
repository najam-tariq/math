import NT.DynamicalSystems.BasinCrisis.NewtonMesh

namespace BasinCrisis

open Set Filter Finset Metric
open scoped Topology

noncomputable section

/-- One geometric-majorant estimate controlling the entire
displacement, including all infinitely many steps. -/
theorem newtonGeometric_displacement_sum {D q : ℝ} (_hD : 0 ≤ D)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    HasSum (fun n : ℕ => D*q^(n+1)) (D*q/(1-q)) := by
  have hh := (hasSum_geometric_of_lt_one hq₀ hq₁).mul_left (D*q)
  convert hh using 1
  · funext n
    rw [pow_succ]
    ring

/-- Construct the dependent Newton sequence while keeping every
iterate inside one prescribed closed neighborhood. The initial
smallness and total displacement conditions are separate. The
verified step is required only for points still in the neighborhood
and within the current successive-square residual budget. -/
theorem newton_tube_iteration {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MetricSpace Y]
    (x0 : X) (target : Y) (E : ℕ → X → ℝ) (observe : X → Y)
    (Admissible : ℕ → X → Prop) (Step : ℕ → X → X → Prop)
    {r A b B q : ℝ} (_hr : 0 ≤ r) (hA : 0 < A) (hb : 1 ≤ b) (hB : 0 ≤ B)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hRoom : (B/(A*b))*q/(1-q) ≤ r)
    (hAdmissible : Admissible 0 x0) (hInit : E 0 x0 ≤ newtonTolerance A b q 0)
    (hCont : ContinuousOn observe (closedBall x0 r))
    (hObserve : ∀ n x, Admissible n x → dist x x0 ≤ r → dist (observe x) target ≤ E n x)
    (hStep : ∀ n x, Admissible n x → dist x x0 ≤ r → E n x ≤ newtonTolerance A b q n →
      ∃ y, Admissible (n+1) y ∧ Step n x y ∧ dist x y ≤ B*b^n*E n x ∧ E (n+1) y ≤ A*b^n*(E n x)^2) :
    ∃ (x : ℕ → X) (xLim : X), x 0=x0 ∧
      (∀ n, Admissible n (x n) ∧ Step n (x n) (x (n+1)) ∧
        E n (x n) ≤ newtonTolerance A b q n ∧
        dist (x n) x0 ≤ r) ∧
      Tendsto x atTop (𝓝 xLim) ∧ dist xLim x0 ≤ r ∧ observe xLim = target := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  let D := B/(A*b)
  have hD : 0 ≤ D := div_nonneg hB (mul_pos hA hb₀).le
  let a (n : ℕ) := D*q^(n+1)
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have hsum := newtonGeometric_displacement_sum hD hq₀ hq₁
  let budget (n : ℕ) := ∑ j ∈ range n, a j
  have hbudget (n : ℕ) : budget n ≤ r := by
    exact (hsum.summable.sum_le_tsum (range n) (fun j _ => ha j)).trans (hsum.tsum_eq.symm ▸ hRoom)
  let F (n : ℕ) := {x : X // Admissible n x ∧ dist x x0 ≤ budget n ∧ E n x ≤ newtonTolerance A b q n}
  let xStart : F 0 := ⟨x0,hAdmissible,by simp [budget],hInit⟩
  have next (n : ℕ) (x : F n) : ∃ y : F (n+1), Step n x.val y.val ∧ dist x.val y.val ≤ a n := by
    have hx : dist x.val x0 ≤ r := x.property.2.1.trans (hbudget n)
    have hE₀ : 0 ≤ E n x.val := dist_nonneg.trans (hObserve n x.val x.property.1 hx)
    obtain ⟨y,hyA,hys,hyd,hyE⟩ := hStep n x.val x.property.1 hx x.property.2.2
    have hdist : dist x.val y ≤ a n := by
      apply hyd.trans
      exact (mul_le_mul_of_nonneg_left x.property.2.2 (by positivity)).trans
        (newtonTolerance_correction hA hb₀ hB hq₀ hq₁.le n)
    have hyB : dist y x0 ≤ budget (n+1) := by
      change dist y x0 ≤ ∑ j ∈ range (n+1), a j
      rw [sum_range_succ]
      calc
        _ ≤ dist y x.val + dist x.val x0 := dist_triangle _ _ _
        _ ≤ _ := by rw [dist_comm y x.val,add_comm]; exact add_le_add x.property.2.1 hdist
    have hyR : E (n+1) y ≤ newtonTolerance A b q (n+1) := by
      rw [← newtonTolerance_succ hA hb₀ n]
      have hp : (E n x.val)^2 ≤ (newtonTolerance A b q n)^2 := by gcongr; exact x.property.2.2
      exact hyE.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    exact ⟨⟨y,hyA,hyB,hyR⟩,hys,hdist⟩
  let u : (n : ℕ) → F n := fun n => Nat.rec xStart (fun n x => (next n x).choose) n
  let x := fun n => (u n).val
  have hstep' (n : ℕ) : Step n (x n) (x (n+1)) ∧ dist (x n) (x (n+1))≤a n :=
    (next n (u n)).choose_spec
  have hball (n : ℕ) : dist (x n) x0 ≤ r := (u n).property.2.1.trans (hbudget n)
  have hc : CauchySeq x :=
    cauchySeq_of_dist_le_of_summable a (fun n => (hstep' n).2) hsum.summable
  obtain ⟨xLim,hLim⟩ := cauchySeq_tendsto_of_complete hc
  have hlim : dist xLim x0 ≤ r := isClosed_closedBall.mem_of_tendsto hLim (Eventually.of_forall hball)
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁
  have hpow : Tendsto (fun n : ℕ => (1/A)*q^(n+1)) atTop (𝓝 0) := by
    have hh := hq.const_mul ((1/A)*q)
    convert hh using 1
    · funext n; rw [pow_succ]; ring
    · rw [mul_zero]
  have hz : Tendsto (fun n => dist (observe (x n)) target) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hObserve n _ (u n).property.1 (hball n)).trans ((u n).property.2.2.trans
        (newtonTolerance_geometric hA hb hq₀ hq₁.le n))) hpow
  have hWithin : Tendsto x atTop (𝓝[closedBall x0 r] xLim) :=
    tendsto_nhdsWithin_iff.mpr ⟨hLim,Eventually.of_forall hball⟩
  have htarget : Tendsto (fun n : ℕ => dist (observe (x n)) target) atTop
      (𝓝 (dist (observe xLim) target)) :=
    ((hCont xLim hlim).tendsto.comp hWithin).dist (tendsto_const_nhds : Tendsto (fun _ : ℕ => target) atTop (𝓝 target))
  have hzero := tendsto_nhds_unique htarget hz
  refine ⟨x,xLim,rfl,fun n => ⟨(u n).property.1,(hstep' n).1,(u n).property.2.2,hball n⟩,hLim,hlim,dist_eq_zero.mp hzero⟩

#print axioms newtonGeometric_displacement_sum
#print axioms newton_tube_iteration

end
end BasinCrisis
