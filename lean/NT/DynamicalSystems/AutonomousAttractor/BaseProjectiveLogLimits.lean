import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveLogSubadditivity
import NT.DynamicalSystems.AutonomousAttractor.BoundedSubadditiveErgodic
import Mathlib.Analysis.Subadditive
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

variable (p : Parameter)

def backPhaseShift (θ : UnitAddCircle) : UnitAddCircle := θ-(p.1:UnitAddCircle)

theorem backPhaseShift_iterate (θ : UnitAddCircle) (n : ℕ) :
    ((backPhaseShift p)^[n]) θ=backPhaseOrbit p θ n := by
  induction n with
  | zero => simp [backPhaseOrbit]
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    simp only [backPhaseShift,backPhaseOrbit,succ_nsmul,sub_sub]

theorem basePhaseShift_ergodic (hα : Irrational p.1) :
    Ergodic (basePhaseShift p) (volume : Measure UnitAddCircle) := by
  have hd : DenseRange (fun k : ℤ => k • (p.1:UnitAddCircle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa only [div_one] using hα)
  have he := (ergodic_add_left_iff_denseRange_zsmul (g := (p.1:UnitAddCircle))
    (volume : Measure UnitAddCircle)).mpr hd
  convert he using 1
  funext x
  exact add_comm _ _

theorem backPhaseShift_ergodic (hα : Irrational p.1) :
    Ergodic (backPhaseShift p) (volume : Measure UnitAddCircle) := by
  have hd : DenseRange (fun k : ℤ => k • ((-p.1:ℝ):UnitAddCircle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by
      simpa only [div_one] using (irrational_neg_iff.mpr hα))
  have he := (ergodic_add_left_iff_denseRange_zsmul (g := ((-p.1:ℝ):UnitAddCircle))
    (volume : Measure UnitAddCircle)).mpr hd
  convert he using 1
  funext x
  rw [backPhaseShift,sub_eq_add_neg,AddCircle.coe_neg,add_comm]

theorem integral_forwardLogCost_eq_backward (n : ℕ) :
    (∫ θ : UnitAddCircle, forwardLogCost p n θ)=∫ θ : UnitAddCircle, backwardLogCost p n θ := by
  have h := phaseOrbit_measurePreserving p n
  have he := integral_map (μ := (volume : Measure UnitAddCircle)) h.measurable.aemeasurable
    (f := backwardLogCost p n) (backwardLogCost_continuous p n).aestronglyMeasurable
  rw [h.map_eq] at he
  rw [he]
  apply integral_congr_ae
  exact Eventually.of_forall fun θ => congrArg Real.log (terminal_backward_norm_eq_forward p θ n).symm

theorem integrated_forwardLogCost_subadditive :
    Subadditive (fun n => ∫ θ : UnitAddCircle, forwardLogCost p n θ) := by
  intro n m
  have hi (j : ℕ) : Integrable (forwardLogCost p j) (volume : Measure UnitAddCircle) :=
    (forwardLogCost_continuous p j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let τ := fun θ => phaseOrbit p θ n
  have hτ := phaseOrbit_measurePreserving p n
  have hmeas : Integrable (forwardLogCost p m) (Measure.map τ (volume : Measure UnitAddCircle)) :=
    hτ.map_eq.symm ▸ hi m
  have hComp : Integrable (fun θ => forwardLogCost p m (τ θ)) (volume : Measure UnitAddCircle) :=
    hmeas.comp_measurable hτ.measurable
  have hInv := integral_map hτ.measurable.aemeasurable
    (f := forwardLogCost p m) hmeas.aestronglyMeasurable
  rw [hτ.map_eq] at hInv
  have hh := integral_mono (hi (n+m)) ((hi n).add hComp) (forwardLogCost_subadditive p n m)
  change (∫ θ : UnitAddCircle, forwardLogCost p (n+m) θ)≤
    ∫ θ : UnitAddCircle, forwardLogCost p n θ+forwardLogCost p m (τ θ) at hh
  rwa [integral_add (hi n) hComp,← hInv] at hh

/-- For every irrational base rotation, the exact plane cocycle has a
common almost-sure forward and backward log-operator-norm limit. It is
the infimum of the normalized mean forward log norms. -/
theorem operator_norm_exponents_ae (hα : Irrational p.1) :
    ∃ L∈Icc 0 (planeLogBound p),
      L=sInf ((fun n : ℕ => (∫ θ : UnitAddCircle, forwardLogCost p n θ)/(n:ℝ)) '' Ici 1) ∧
      (∀ᵐ θ ∂(volume : Measure UnitAddCircle),
        Tendsto (fun n : ℕ => Real.log ‖planeOrbitCLM p θ n‖/(n:ℝ)) atTop (𝓝 L)) ∧
      (∀ᵐ θ ∂(volume : Measure UnitAddCircle),
        Tendsto (fun n : ℕ => Real.log ‖planeBackOrbitCLM p θ n‖/(n:ℝ)) atTop (𝓝 L)) := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hF (n m : ℕ) (x : UnitAddCircle) : forwardLogCost p (n+m) x≤
      forwardLogCost p n x+forwardLogCost p m (((basePhaseShift p)^[n]) x) := by
    rw [basePhaseShift_iterate]
    exact forwardLogCost_subadditive p n m x
  have hB (n m : ℕ) (x : UnitAddCircle) : backwardLogCost p (n+m) x≤
      backwardLogCost p n x+backwardLogCost p m (((backPhaseShift p)^[n]) x) := by
    rw [backPhaseShift_iterate]
    exact backwardLogCost_subadditive p n m x
  obtain ⟨L,hL,hForward⟩ := normalizedCost_ae_tendsto_of_ergodic (basePhaseShift_ergodic p hα)
    (forwardLogCost p) (fun n => (forwardLogCost_continuous p n).measurable) (planeLogBound_nonneg p)
    (forwardLogCost_nonneg p) (forwardLogCost_le p) hF
  obtain ⟨Lb,_,hBackward⟩ := normalizedCost_ae_tendsto_of_ergodic (backPhaseShift_ergodic p hα)
    (backwardLogCost p) (fun n => (backwardLogCost_continuous p n).measurable) (planeLogBound_nonneg p)
    (backwardLogCost_nonneg p) (backwardLogCost_le p) hB
  have hInt (A : ℕ→UnitAddCircle→ℝ) {u : ℝ}
      (hA : ∀ n, Measurable (A n)) (hNonneg : ∀ n x, 0≤A n x)
      (hBound : ∀ n : ℕ, ∀ x, A n x≤planeLogBound p*(n:ℝ))
      (h : ∀ᵐ x ∂(volume : Measure UnitAddCircle), Tendsto (fun n => normalizedCost A n x) atTop (𝓝 u)) :
      Tendsto (fun n : ℕ => (∫ x : UnitAddCircle, A n x)/(n:ℝ)) atTop (𝓝 u) := by
    have hDom := tendsto_integral_of_dominated_convergence (fun _ : UnitAddCircle => planeLogBound p)
      (fun n => ((hA n).div_const (n:ℝ)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => by
        have hb := normalizedCost_mem_Icc A (planeLogBound_nonneg p) hNonneg hBound n x
        change ‖normalizedCost A n x‖≤_
        rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
        exact hb.2) h
    simpa only [normalizedCost,integral_div,integral_const,measureReal_def,measure_univ,
      ENNReal.toReal_one,one_smul] using hDom
  have hLf := hInt (forwardLogCost p) (fun n => (forwardLogCost_continuous p n).measurable)
    (forwardLogCost_nonneg p) (forwardLogCost_le p) hForward
  have hLb := hInt (backwardLogCost p) (fun n => (backwardLogCost_continuous p n).measurable)
    (backwardLogCost_nonneg p) (backwardLogCost_le p) hBackward
  have hEq : L=Lb := tendsto_nhds_unique hLf
    (hLb.congr fun n => by rw [integral_forwardLogCost_eq_backward])
  have hSub := integrated_forwardLogCost_subadditive p
  have hBdd : BddBelow (range fun n : ℕ => (∫ θ : UnitAddCircle, forwardLogCost p n θ)/(n:ℝ)) :=
    ⟨0,by rintro _ ⟨n,rfl⟩; exact div_nonneg (integral_nonneg (forwardLogCost_nonneg p n)) (Nat.cast_nonneg _)⟩
  have hInf := tendsto_nhds_unique hLf (hSub.tendsto_lim hBdd)
  rw [Subadditive.lim] at hInf
  exact ⟨L,hL,hInf,hForward,hEq.symm ▸ hBackward⟩

/-- The integrated scalar exponent of the literal plane cocycle.
This definition refers only to finite-length matrix products. -/
def averagedPlaneExponent : ℝ :=
  sInf ((fun n : ℕ => (∫ θ : UnitAddCircle, forwardLogCost p n θ)/(n:ℝ)) '' Ici 1)

theorem operator_norm_exponents_ae_averaged (hα : Irrational p.1) :
    (∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      Tendsto (fun n : ℕ => Real.log ‖planeOrbitCLM p θ n‖/(n:ℝ))
        atTop (𝓝 (averagedPlaneExponent p))) ∧
    (∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      Tendsto (fun n : ℕ => Real.log ‖planeBackOrbitCLM p θ n‖/(n:ℝ))
        atTop (𝓝 (averagedPlaneExponent p))) := by
  obtain ⟨L,_,hL,hF,hB⟩ := operator_norm_exponents_ae p hα
  change L=averagedPlaneExponent p at hL
  exact ⟨hL ▸ hF,hL ▸ hB⟩

#print axioms operator_norm_exponents_ae
#print axioms operator_norm_exponents_ae_averaged

end
end AutonomousStrange.BaseProjective
