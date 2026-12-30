import NT.DynamicalSystems.AutonomousAttractor.PhaseWindow
import NT.DynamicalSystems.AutonomousAttractor.NowhereLipschitz

namespace AutonomousStrange

open Set Filter
open scoped Topology NNReal

/-- The same response which has no Lipschitz graph also has an actual
compact invariant graph equal to every forward limit set, under the
specified minimal-base and same-phase exponential-pair hypotheses. -/
theorem compact_nonLipschitz_forward_graph
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    (F : X ≃ₜ X) (hmin : ForwardMinimal (F : X→X))
    {ρ k M A : ℝ} (hρ : 0<ρ) (hρ₁ : ρ<1) (hk : 0≤k) (hkr : k<ρ)
    (hM₀ : 0≤M)
    {phase : X→Y} (hphase : Continuous phase) {w : X→ℝ} {L : ℝ≥0}
    (hw : LipschitzWith L w) (hM : ∀ z, |w z|≤M) {x y : X} (hxy : w x≠w y)
    (hd : ∀ n, dist ((F^[n]) x) ((F^[n]) y)≤A*k^n)
    (hfor : ∀ n, phase ((F^[n]) x)=phase ((F^[n]) y))
    (hback : ∀ n, phase ((F.symm^[n]) x)=phase ((F.symm^[n]) y))
    (hfor0 : ∀ n, phase ((F^[n+1]) x)≠phase x)
    (hback0 : ∀ n, phase ((F.symm^[n+1]) x)≠phase x) :
    ∃ h : X→ℝ, Continuous h ∧ (∀ z, |h z|≤M) ∧
      (¬∃ L' : ℝ≥0, LipschitzWith L' (responseGraph F ρ h)) ∧
      (∀ K J : ℝ≥0, LipschitzWith K (F : X→X) → LipschitzWith J phase →
        ∀ z, ¬LipschitzNear (responseGraph F ρ h) z) ∧
      IsCompact (range (fun z => (z,responseGraph F ρ h z))) ∧
      (∀ z, responseGraph F ρ h (F z)=ρ*responseGraph F ρ h z+h z) ∧
      ∀ p : X×ℝ,
        {z | MapClusterPt z atTop (fun n : ℕ => (responseMap F ρ h)^[n] p)}=
          range (fun z => (z,responseGraph F ρ h z)) := by
  obtain ⟨h,hh,hBh,hLip,hno⟩ :=
    exists_nonLipschitz_response F hρ hρ₁ hk hkr hM₀ hphase hw hM hxy hd
      hfor hback hfor0 hback0
  have hg := responseGraph_continuous F hρ.le hρ₁ hh hBh
  have heq := responseGraph_equation F hρ.le hρ₁ h hBh
  refine ⟨h,hh,hBh,hno,?_,?_,heq,?_⟩
  · intro K J hF hP
    obtain ⟨H,hhL⟩ := hLip J hP
    exact nowhere_lipschitz_of_minimal hmin hF hhL hρ heq hno
  · exact isCompact_range (continuous_id.prodMk hg)
  · exact graph_is_full_forward_limit F hmin hρ.le hρ₁ hh hBh

#print axioms compact_nonLipschitz_forward_graph

end AutonomousStrange
