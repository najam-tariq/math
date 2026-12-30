import NT.DynamicalSystems.BasinCrisis.NewtonLiteralMeshLimit
import NT.DynamicalSystems.BasinCrisis.NewtonActualScaleLimit

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric
noncomputable section

/-- A vanishing log-scale residual makes the scaled slow normal
vector carry with multiplier one. This is a statement about the
normal block, which is the quotient by the tangent direction. -/
theorem scaled_slow_vector_of_zero {s α : ℝ}
    (F : NewtonSlowOperatorFrame s α) (u : NewtonAnalytic s)
    (hzero : newtonSampleScaleDefect F u = 0) (z : fourierStrip s) :
    let w := stripTranslation s α z
    (Complex.exp (u.val z)*(F.N.lam.val z*F.P.val z+F.N.b.val z),
      Complex.exp (u.val z)*(F.N.a.val z+F.N.c.val z*F.P.val z)) =
    (Complex.exp (u.val w)*F.P.val w,Complex.exp (u.val w)) := by
  let w := stripTranslation s α z
  let n := F.nSlow.val z
  have hn : n ≠ 0 := slow_multiplier_nonzero (F.slowNear z)
  have he := congrArg (fun f : NewtonAnalytic s => f.val z) hzero
  have heq : Complex.log n+u.val z-u.val w = 0 := by
    change (newtonSampleScaleDefect F u).val z = 0 at he
    rw [newtonSampleScaleDefect_eval] at he
    exact he
  have hexp : Complex.exp (u.val z)*Complex.exp (-u.val w)*n = 1 := by
    rw [← newton_slow_exp_defect hn,heq,Complex.exp_zero]
  have hScale : Complex.exp (u.val z)*n = Complex.exp (u.val w) := by
    have h : (Complex.exp (u.val z)*Complex.exp (-u.val w)*n)*Complex.exp (u.val w) =
        1*Complex.exp (u.val w) := congrArg (fun a : ℂ => a*Complex.exp (u.val w)) hexp
    rw [one_mul] at h
    calc
      _ = (Complex.exp (u.val z)*Complex.exp (-u.val w)*n)*Complex.exp (u.val w) := by
        rw [show (Complex.exp (u.val z)*Complex.exp (-u.val w)*n)*Complex.exp (u.val w) =
          (Complex.exp (-u.val w)*Complex.exp (u.val w))*(Complex.exp (u.val z)*n) by ring]
        rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]
      _ = _ := h
  have hGraph := (slow_graph_triangularization F.large F.near F.small F.graph z).1
  change F.N.lam.val z*F.P.val z+F.N.b.val z = F.P.val w*n at hGraph
  unfold n at hGraph hScale
  change (Complex.exp (u.val z)*(F.N.lam.val z*F.P.val z+F.N.b.val z),
      Complex.exp (u.val z)*(F.N.a.val z+F.N.c.val z*F.P.val z)) =
    (Complex.exp (u.val w)*F.P.val w,Complex.exp (u.val w))
  refine Prod.ext ?_ ?_
  · change Complex.exp (u.val z)*(F.N.lam.val z*F.P.val z+F.N.b.val z) = _
    rw [hGraph,show Complex.exp (u.val z)*(F.P.val w*F.nSlow.val z) =
      (Complex.exp (u.val z)*F.nSlow.val z)*F.P.val w by ring,hScale]
  · exact hScale

/-- The small literal seed yields a real analytic conjugacy and the
actual normalized neutral slow normal line on any smaller strip.
The normalized line is sampled from the derivative of the analytic
limit, with no independent choice of a limiting multiplier. -/
theorem literal_scaled_conjugacy_from_small_seed
    {Ambient : NewtonDeckAmbient} {s t w a α L δ ε r C D γ τ ηref : ℝ} {n : ℕ}
    (hA : NewtonAmbientReal Ambient)
    (hs : 0 < s) (ht : t < s) (hw : 0 < w) (ha : s+w ≤ 1) (hOuter : newtonFiveOuter s w 0 ≤ a)
    (hL : 3 ≤ L) (hε : 0 < ε) (hC : 0 ≤ C) (hD : 0 < D)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n) :
    ∃ b σ₀ : ℝ, 0 < b ∧ 0 < σ₀ ∧
      ∀ σ σ₂ ρ : ℝ, 0 ≤ σ → σ ≤ σ₀ → ρ ≤ b → σ₂+C*D ≤ b →
        ∀ tube : NewtonLiteralTubeData Ambient a α L δ ε r C σ σ₂ ρ D,
        (∀ z ∈ fourierStrip (newtonMeasuredOuter s w 0),
          ‖Ambient.G (newtonSeedInput α z) -
            complexLiteralReference L δ ε ηref (newtonSeedInput α z)‖ ≤ σ) →
        ∃ (xLim : NewtonLimitState s) (Y : xLim.AnalyticRead)
          (hRoom : dist xLim (newtonActiveSeed s α) ≤ D),
          xLim.Real ∧ NewtonVectorReal Y.k ∧ NewtonStripReal Y.logScale ∧
          (∀ z : fourierStrip s, Ambient.G (xLim.tracePath z) = xLim.traceLift ((z:ℂ)+(α:ℂ))) ∧
          let hsa : s ≤ a :=
            (newtonMesh_lower s (show 0 < 6*w/5 by positivity) 0).le.trans hOuter
          let I := Y.admitted tube.jets hsa tube.room hRoom
          let Z := newtonSampledColumns I ht α
          ∃ (hy : ∀ z, (1/2:ℝ) ≤ ‖Z.tangent.1.val z‖)
            (hnear : NearStripNormal t (Z.normal hy).stripValues L),
            let F := Z.solveSlowFrame α hy hL hnear
            let u := newtonRestrict ht.le Y.logScale
            NewtonStripReal F.P ∧ newtonSampleScaleDefect F u = 0 ∧
            ∀ z : fourierStrip t,
              Complex.exp (u.val z)*F.nSlow.val z =
                Complex.exp (u.val (stripTranslation t α z)) := by
  obtain ⟨b,σ₀,hb,hσ₀,hSolved⟩ :=
    literal_mesh_limit_from_small_seed (ηref:=ηref) hA hs hw ha hOuter hL hε hC hD hγ hα hn
  refine ⟨b,σ₀,hb,hσ₀,?_⟩
  intro σ σ₂ ρ hσ hσSmall hρ hRoom tube hValue
  obtain ⟨E,x,xLim,hE,hlim,hReal,⟨Y⟩,hDist,hEach⟩ :=
    hSolved σ σ₂ ρ hσ hσSmall hρ hRoom tube hValue
  let hsa : s ≤ a := (newtonMesh_lower s (show 0 < 6*w/5 by positivity) 0).le.trans hOuter
  have hConj := literal_stage_limit_conjugacy tube.jets hsa tube.room hE hlim hDist
  obtain ⟨hy,hnear,hScale⟩ := literal_stage_limit_scale tube hsa hL ht x Y hE hlim hDist hEach
  let I := Y.admitted tube.jets hsa tube.room hDist
  let F := (newtonSampledColumns I ht α).solveSlowFrame α hy hL hnear
  have hI : I.Real := ⟨hA,Y.embedding_real hReal,hReal.2.2.2.1,hReal.2.2.2.2⟩
  have hN : NewtonNormalReal F.N := (newtonSampledColumns_real (α:=α) hI ht).normal_real (ht:=hy)
  refine ⟨xLim,Y,hDist,hReal,Y.embedding_real hReal,Y.scale_real hReal,hConj,hy,hnear,F.slope_real hN,hScale,?_⟩
  intro z
  have he := congrArg Prod.snd (scaled_slow_vector_of_zero _ _ hScale z)
  exact he

#print axioms scaled_slow_vector_of_zero
#print axioms literal_scaled_conjugacy_from_small_seed

end
end CoupledNewtonData
end BasinCrisis
