import NT.DynamicalSystems.BasinCrisis.NewtonGaugeRestoredReadUniform
import NT.DynamicalSystems.BasinCrisis.NewtonFourierCoefficientNeighborhood
import NT.DynamicalSystems.BasinCrisis.CommonCriticalParameterWindow

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 2400000 in
/-- Return the positive-measure family to the physical variables
as actual analytic reads arbitrarily close to their own seeds.
The displacement target, and any real four-jet tolerance, are
chosen before the open Fourier coefficient neighborhood. -/
theorem open_fourier_family_restored_near_seed
    (modes : ι→NewtonFourierMode) (k : ℕ) (hk : 1 ≤ k)
    {δ ε η a W lo hi s t w τ target σ K : ℝ} {n : ℕ} {hw : 0 < w}
    (hε : 0 < ε) (hab : lo < hi) (haW : a < W) (hs : 0 < s) (ht : t < s)
    (hsw : s+w ≤ 1) (hOuter : newtonFiveOuter s w 0 ≤ a)
    (hτ : 1 < τ) (hn : τ ≤ n) (hTarget : 0 < target) (hσ : 0 < σ)
    (hK : 2 ≤ K) (hGap : 1/((s-t)/2) ≤ K) :
    ∃ U : Set (ι→ℝ), IsOpen U ∧ 0∈U ∧ ∀ c∈U,
      let A := FourierCoefficientAmbient k δ ε η modes c
      let L := FourierCoefficientLift k δ ε η modes c
      ContDiff ℝ 4 L ∧
      (∀ p, ∀ j : ℕ, j ≤ 4 → ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖ ≤ σ) ∧
      (∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) ∧
      (∀ p, L (p+(0,1))=L p+(4*(k:ℝ)+1,0,0)) ∧
      ∃ V : Set ℝ, IsCompact V ∧ 0 < volume V ∧
        ∀ ν∈V, ∃ α : ℝ, lo < α ∧ α < hi ∧
          ∃ y : NewtonLimitState t, ∃ Y : y.AnalyticRead, y.Real ∧
            dist y (newtonActiveSeed t α) ≤ target ∧ Y.criticalAngleParameter=ν ∧
            (∀ z : fourierStrip t, y.tracePath z∈A.tube) ∧
            ∀ z : fourierStrip t, A.G (y.tracePath z)=y.traceLift ((z:ℂ)+(α:ℂ)) := by
  let m : ℝ := 4*(k:ℝ)+1
  have hm : 1 < m := by
    dsimp [m]
    exact_mod_cast (show 1 < 4*k+1 by omega)
  let P : Set ℝ := Icc (lo-1) (hi+1)
  obtain ⟨J,hJ,hRestore⟩ := uniform_gauge_trace_shift hm δ s (isCompact_Icc (a:=lo-1) (b:=hi+1))
  let Q := K^50*(1+J)
  have hQ : 0 < Q := mul_pos (pow_pos (by linarith only [hK]) _) (by linarith only [hJ])
  let Dmax := min 1 (target/Q)
  have hDmax : 0 < Dmax := lt_min zero_lt_one (div_pos hTarget hQ)
  obtain ⟨G,U,hU,hU₀,l,u,γ,ρ,D,hl,hlu,hu,hγ,hρ,hD,hDmax',hFamily⟩ :=
    open_fourier_family_with_physical_angles (δ:=δ) (η:=η) (hw:=hw) modes k hk
      hε hab haW hs ht hsw hOuter hτ hn hDmax hσ
  have hD₁ : D ≤ 1 := hDmax'.trans (min_le_left _ _)
  have hBound : Q*D ≤ target := by
    rw [mul_comm]
    exact (le_div_iff₀ hQ).mp (hDmax'.trans (min_le_right _ _))
  refine ⟨U,hU,hU₀,fun c hc => ?_⟩
  obtain ⟨hL,hJets,hPhase,hFast,F,hFc,hFpos,hRead⟩ := hFamily c hc
  refine ⟨hL,hJets,hPhase,hFast,F.physicalAngle '' (Icc l u ∩ diophantineAngles γ τ),hFc,hFpos,?_⟩
  rintro _ ⟨α,hα,rfl⟩
  have hαlo : lo < α := hl.trans_le hα.1.1
  have hαhi : α < hi := hα.1.2.trans_lt hu
  refine ⟨α,hαlo,hαhi,?_⟩
  let A := FourierCoefficientAmbient k δ ε η modes c
  let B := G.transport A
  let x := (F.traces α hα).limit
  obtain ⟨⟨r,C,σ₁,σ₂,tube,hGeo⟩,_⟩ := hRead α hα
  obtain ⟨Y,hReal,_,_,hOrbit,_,_,_,_,_⟩ := hGeo
  have hsA : s ≤ a := (newtonMesh_lower s (show 0 < 6*w/5 by positivity) 0).le.trans hOuter
  have hRoom : dist x (newtonActiveSeed s α) ≤ D := (F.traces α hα).room
  have hν := (Y.critical_parameter_seed_error hRoom).2
  have hP : Y.criticalAngleParameter∈P := by
    change lo-1 ≤ Y.criticalAngleParameter ∧ Y.criticalAngleParameter ≤ hi+1
    exact ⟨by linarith only [hαlo,hD₁,(abs_le.mp hν).1],
      by linarith only [hαhi,hD₁,(abs_le.mp hν).2]⟩
  have hTube (z : fourierStrip s) : x.tracePath z∈B.tube :=
    x.tracePath_mem_tube tube.jets hsA tube.room hRoom z
  have hSource (z : ℂ) (hz : z∈fourierStrip s) : x.tracePath z∈G.source :=
    (hTube ⟨z,hz⟩).1
  obtain ⟨y,Y',hyR,hyNear,_,hyParam,hyTrace⟩ :=
    restored_analytic_read_from_gauge_bound Y G ht hK hGap hReal hRoom
      (mul_nonneg hJ hD.le) hSource (hRestore Y hReal hP hRoom hD₁)
  have hDist : dist y (newtonActiveSeed t α) ≤ target :=
    hyNear.trans ((by dsimp only [Q]; ring : K^50*(D+J*D)=Q*D).le.trans hBound)
  have hAngle : Y'.criticalAngleParameter=F.physicalAngle α := by
    rw [F.physicalAngle_eq hα]
    exact congrArg (fun q : ℂ × ℂ => q.2.re) hyParam
  refine ⟨y,Y',hyR,hDist,hAngle,?_,?_⟩
  · intro z
    rw [hyTrace z z.property]
    exact (hTube ⟨z,z.property.trans ht⟩).2.1
  · intro z
    have hz' : (z:ℂ)+(α:ℂ)∈fourierStrip t := strip_real_add_mem z.property α
    have hh := G.trace_conjugacy_original A x hTube hOrbit (⟨z,z.property.trans ht⟩ : fourierStrip s)
    change A.passiveLift (complexReferenceGauge m δ (x.tracePath z))=
      complexReferenceGauge m δ (x.tracePath ((z:ℂ)+(α:ℂ))) at hh
    rw [←hyTrace z z.property,←hyTrace _ hz'] at hh
    exact congrArg Prod.fst hh

#print axioms open_fourier_family_restored_near_seed

end
end CoupledNewtonData
end BasinCrisis
