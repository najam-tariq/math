import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveScheduledLayers

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped ENNReal
noncomputable section

/-- The scheduled layers start from the actual fifth critical
region of the concrete sine-forced map. Every twist in the
positive-measure intersection has one compatible branch, with
all later actual overlap stages on that same twist. -/
theorem concrete_allScale_parameter_branches (σ : ℝ) (hσ : 0 < σ)
    (M L : ℕ) (hM : 0 < M) (hL : 512*(M+2) ≤ L+1) :
    ∃ B : ℝ, 256 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb₀ : 0 < b) (m n q r : ℕ),
        let A := fourthSelfHorizon b M
        let c := sixthStartConstant L
        let p (τ : ℝ) : Parameter := (α,scaleAnisotropy b hb₀,τ)
        ∃ (P : ScheduleParameters b α σ c A (2*M))
          (I : ScheduledInterval b α hb₀ c A M L 0),
          let X := ScheduledLayer.single I
          let good := ⋂ j,(X.run P j).carrier
          MeasurableSet good ∧ 0 < volume good ∧ good⊆initialTwistWindow ∧
          I.state.split=q ∧ I.state.next=r ∧ FifthSchedulePrefix I.state m n q ∧
          (∀ τ∈I.carrier, I.state.current τ=fifthHigherCritical b (p τ) M m n q r) ∧
          ∀ τ∈good, ∃ path : (j : ℕ)→Fin (X.run P j).count,
            (∀ j, τ∈((X.run P j).interval (path j)).carrier) ∧
            (∀ j, ((X.run P j).interval (path j)).state.IsChild
              ((X.run P (j+1)).interval (path (j+1))).state) := by
  obtain ⟨B,hB,h⟩ := concrete_scheduledMovingCell_start σ hσ M L hM hL
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb₀,m,n,q,r,v,d,hb',hA,hSA,hAb,hc,hc₈,hP,hQ,hE,hErr,hd,hμ,D,hq,hr,hPrefix,hD⟩ := h b hb α hα
  let A := fourthSelfHorizon b M
  let c := sixthStartConstant L
  let P : ScheduleParameters b α σ c A (2*M) :=
    ⟨hb',hσ,hc,hc₈,hA,by omega,hAb,hP,hQ,hE,hErr,hα⟩
  let I : ScheduledInterval b α hb₀ c A M L 0 :=
    ⟨v-2*d,v+2*d,hd.trans_eq (by ring),D⟩
  let X := ScheduledLayer.single I
  let good := ⋂ j,(X.run P j).carrier
  refine ⟨hb₀,m,n,q,r,P,I,?_,?_,?_,hq,hr,hPrefix,hD,?_⟩
  · exact MeasurableSet.iInter (fun j => MeasurableSet.iUnion
        (fun _ => measurableSet_Ioo))
  · apply X.retained_pos P
    · rw [ScheduledLayer.single_carrier]
      exact hμ.ne'
    · rw [ScheduledLayer.single_carrier]
      change volume (Ioo (v-2*d) (v+2*d))≠∞
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
  · intro τ hτ
    have h₀ : τ∈X.carrier := mem_iInter.mp hτ 0
    rw [ScheduledLayer.single_carrier] at h₀
    exact D.window h₀
  · intro τ hτ
    obtain ⟨path,hPath,hPred⟩ := X.retained_path P hτ
    refine ⟨path,hPath,fun j => ?_⟩
    have hchild := (X.runStep P j).child (path (j+1))
    rw [hPred j] at hchild
    exact hchild

#print axioms concrete_allScale_parameter_branches

end
end AutonomousStrange.BaseProjective
