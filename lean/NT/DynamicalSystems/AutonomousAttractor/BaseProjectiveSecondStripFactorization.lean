import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondStripSeedOrbits

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

def forwardPhaseSeed (p : Parameter) (m : ℕ) (θ x : UnitAddCircle) : Torus :=
  (backPhaseOrbit p θ (m-1),x)

def backwardPhaseSeed (p : Parameter) (m : ℕ) (θ x : UnitAddCircle) : Torus :=
  (phaseOrbit p θ (m+1),x)

def forwardSplitFiber (p : Parameter) (M m : ℕ) (θ x : UnitAddCircle) : UnitAddCircle :=
  (((baseReturn p)^[m-M]) (forwardPhaseSeed p m θ x)).2

def backwardSplitFiber (p : Parameter) (M m : ℕ) (θ x : UnitAddCircle) : UnitAddCircle :=
  (((baseReturn p).symm^[m-M]) (backwardPhaseSeed p m θ x)).2

theorem forwardPhaseSeed_mem (b : ℝ) (p : Parameter) (J : Set UnitAddCircle) (m : ℕ)
    {θ x : UnitAddCircle} (hθ : θ∈J) (hx : x∈firstContracting b) :
    forwardPhaseSeed p m θ x∈criticalForwardSeed b p J m := by
  refine ⟨?_,hx⟩
  change phaseOrbit p (backPhaseOrbit p θ (m-1)) (m-1)∈J
  simpa only [phaseOrbit,backPhaseOrbit,sub_add_cancel] using hθ

theorem backwardPhaseSeed_mem (b : ℝ) (p : Parameter) (J : Set UnitAddCircle) (m : ℕ)
    {θ x : UnitAddCircle} (hθ : θ∈J) (hx : x∈firstExpanding b) :
    backwardPhaseSeed p m θ x∈criticalBackwardSeed b p J m := by
  refine ⟨?_,hx⟩
  change backPhaseOrbit p (phaseOrbit p θ (m+1)) (m+1)∈J
  simpa only [phaseOrbit,backPhaseOrbit,add_sub_cancel_right] using hθ

private theorem forward_split (p : Parameter) {M m : ℕ} (hM : 0 < M) (hm : M ≤ m)
    (θ x : UnitAddCircle) :
    ((baseReturn p)^[m-M]) (forwardPhaseSeed p m θ x) =
      forwardPhaseSeed p M θ (forwardSplitFiber p M m θ x) := by
  refine Prod.ext ?_ ?_
  · rw [baseReturn_first_iterate]
    change (θ-(m-1) • (p.1:UnitAddCircle))+(m-M) • (p.1:UnitAddCircle) =
      θ-(M-1) • (p.1:UnitAddCircle)
    nth_rw 1 [show m-1=(M-1)+(m-M) by omega]
    rw [add_nsmul]
    abel
  · rfl

private theorem backward_split (p : Parameter) {M m : ℕ} (hm : M ≤ m)
    (θ x : UnitAddCircle) :
    ((baseReturn p).symm^[m-M]) (backwardPhaseSeed p m θ x) =
      backwardPhaseSeed p M θ (backwardSplitFiber p M m θ x) := by
  refine Prod.ext ?_ ?_
  · rw [baseReturn_symm_first_iterate]
    change (θ+(m+1) • (p.1:UnitAddCircle))-(m-M) • (p.1:UnitAddCircle) =
      θ+(M+1) • (p.1:UnitAddCircle)
    nth_rw 1 [show m+1=(M+1)+(m-M) by omega]
    rw [add_nsmul]
    abel
  · rfl

theorem forwardStripCurve_eq_iterate (α : ℝ) (a : Pos) (τ : ℝ)
    (x : UnitAddCircle) (m : ℕ) (u : ℝ) :
    firstForwardStripCurve α a id (fun _ => τ) x m u =
      (((baseReturn (α,a,τ))^[m]) (forwardPhaseSeed (α,a,τ) m (u:UnitAddCircle) x)).2 := by
  unfold firstForwardStripCurve forwardCurveFiber forwardPhaseSeed
  rw [forwardSeed_coe α a id (fun _ => τ) m u] <;> rfl

theorem backwardStripCurve_eq_iterate (α : ℝ) (a : Pos) (τ : ℝ)
    (x : UnitAddCircle) (m : ℕ) (u : ℝ) :
    firstBackwardStripCurve α a id (fun _ => τ) x m u =
      (((baseReturn (α,a,τ)).symm^[m]) (backwardPhaseSeed (α,a,τ) m (u:UnitAddCircle) x)).2 := by
  unfold firstBackwardStripCurve backwardCurveFiber backwardPhaseSeed
  rw [backwardSeed_coe α a id (fun _ => τ) m u] <;> rfl

/-- At each lifted phase, the long strips factor through the actual
short strips by using their fibers (m-M) steps into the long legs. -/
theorem secondStripCurves_factor (α : ℝ) (a : Pos) (τ : ℝ)
    {M m : ℕ} (hM : 0 < M) (hm : M ≤ m) (u : ℝ) (x y : UnitAddCircle) :
    let p : Parameter := (α,a,τ)
    firstForwardStripCurve α a id (fun _ => τ) x m u =
      firstForwardStripCurve α a id (fun _ => τ) (forwardSplitFiber p M m (u:UnitAddCircle) x) M u ∧
    firstBackwardStripCurve α a id (fun _ => τ) y m u =
      firstBackwardStripCurve α a id (fun _ => τ) (backwardSplitFiber p M m (u:UnitAddCircle) y) M u := by
  dsimp only
  constructor
  · rw [forwardStripCurve_eq_iterate,forwardStripCurve_eq_iterate,← forward_split _ hM hm,← iterate_add_apply,
      show M+(m-M)=m by omega]
  · rw [backwardStripCurve_eq_iterate,backwardStripCurve_eq_iterate,← backward_split _ hm,← iterate_add_apply,
      show M+(m-M)=m by omega]

private theorem forwardSplitFiber_continuous (p : Parameter) (M m : ℕ) (x : UnitAddCircle) :
    Continuous (fun u : ℝ => forwardSplitFiber p M m (u:UnitAddCircle) x) :=
  continuous_snd.comp (((baseReturn p).continuous.iterate _).comp
    (((AddCircle.continuous_mk' (1:ℝ)).sub continuous_const).prodMk continuous_const))

private theorem backwardSplitFiber_continuous (p : Parameter) (M m : ℕ) (x : UnitAddCircle) :
    Continuous (fun u : ℝ => backwardSplitFiber p M m (u:UnitAddCircle) x) :=
  continuous_snd.comp (((baseReturn p).symm.continuous.iterate _).comp
    (((AddCircle.continuous_mk' (1:ℝ)).add continuous_const).prodMk continuous_const))

/-- The band membership of the intermediate fibers extends from
any lifted parent component to its closure. -/
theorem splitFibers_mem_on_closure (b : ℝ) (p : Parameter) (M m : ℕ)
    (hb : 1 < b) (S : Set ℝ) {u : ℝ} (hu : u∈closure S) (x y : UnitAddCircle)
    (hF : ∀ v∈S, forwardSplitFiber p M m (v:UnitAddCircle) x∈firstContracting b)
    (hB : ∀ v∈S, backwardSplitFiber p M m (v:UnitAddCircle) y∈firstExpanding b) :
    forwardSplitFiber p M m (u:UnitAddCircle) x∈firstContracting b ∧
    backwardSplitFiber p M m (u:UnitAddCircle) y∈firstExpanding b := by
  have hclosed := firstScale_closed_regions b hb
  exact ⟨closure_minimal hF (hclosed.2.1.preimage (forwardSplitFiber_continuous p M m x)) hu,
    closure_minimal hB (hclosed.1.preimage (backwardSplitFiber_continuous p M m y)) hu⟩

/-- The second orbit certificate supplies the intermediate band
membership for the factorization through the first strips. -/
theorem secondStrip_splitFibers_mem_on_closure (b : ℝ) (p : Parameter) {M m L : ℕ}
    (hb : 1 < b) (hm : M < m) (hM : 0 < M) (hc : SecondOverlapOrbitControl b p M m L)
    (i : InitialArcLabel) {u : ℝ} (hu : u∈closure (firstHigherArcLift b p M i))
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    forwardSplitFiber p M m (u:UnitAddCircle) x∈firstContracting b ∧
    backwardSplitFiber p M m (u:UnitAddCircle) y∈firstExpanding b := by
  apply splitFibers_mem_on_closure b p M m hb _ hu x y
  · intro v hv
    exact (hc.forward _ (forwardPhaseSeed_mem b p _ m hv.2 hx)).1 (m-M) ⟨le_rfl,by omega⟩
  · intro v hv
    exact (hc.backward _ (backwardPhaseSeed_mem b p _ m hv.2 hy)).1 (m-M) ⟨le_rfl,by omega⟩

#print axioms secondStripCurves_factor
#print axioms splitFibers_mem_on_closure
#print axioms secondStrip_splitFibers_mem_on_closure

end
end AutonomousStrange.BaseProjective
