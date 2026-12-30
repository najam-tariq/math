import NT.DynamicalSystems.BasinCrisis.NewtonAngleFamilyLimitGeometry
import NT.DynamicalSystems.BasinCrisis.NewtonCompactAngleSeedJets

namespace BasinCrisis
namespace CoupledNewtonData

open Metric Set MeasureTheory
open scoped Topology

noncomputable section

/-- The physical angle correction is a contraction on the good set,
so the original rotation labels and their physical parameters are
bi-Lipschitz on that set. -/
theorem NewtonPairedAngleFamily.physicalAngle_dist_bounds
    {A : NewtonDeckAmbient} {s w L δ ε ρ D : ℝ} {hw : 0 < w} {S : Set ℝ}
    (F : NewtonPairedAngleFamily A s w L δ ε ρ D hw S) {α β : ℝ}
    (hα : α ∈ S) (hβ : β ∈ S) :
    (1/2)*dist α β ≤ dist (F.physicalAngle α) (F.physicalAngle β) ∧
      dist (F.physicalAngle α) (F.physicalAngle β) ≤ (3/2)*dist α β := by
  let u := F.physicalAngle α
  let v := F.physicalAngle β
  have h := F.physicalAngle_correction hα hβ
  rw [Real.dist_eq,Real.dist_eq] at h
  change |(u-α)-(v-β)| ≤ (1/2)*|α-β| at h
  have h₁ : |α-β| ≤ |u-v|+|(u-α)-(v-β)| := by
    have he : α-β=(u-v)-((u-α)-(v-β)) := by ring
    conv_lhs => rw [he]
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (u-v) (-((u-α)-(v-β)))
  have h₂ : |u-v| ≤ |α-β|+|(u-α)-(v-β)| := by
    have he : u-v=(α-β)+((u-α)-(v-β)) := by ring
    conv_lhs => rw [he]
    exact abs_add_le _ _
  simp only [Real.dist_eq]
  exact ⟨by linarith only [h,h₁],by linarith only [h,h₂]⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4650 in
/-- A common seed tube on a compact angle interval, together with
the stated small reference-jet tests, gives a compact physical-angle
image of positive Lebesgue measure. All members of the realized
family carry the same exact analytic conjugacy and neutral-line
certificates used in the physical geometry. -/
theorem literal_compact_positive_physical_angles_from_seed_tube
    {A : NewtonDeckAmbient} {W s t w a lo hi L δ ε r D τ ηref : ℝ} {n : ℕ} {hw : 0 < w}
    (hA : NewtonAmbientReal A) (hs : 0 < s) (ht : t < s) (ha : s+w ≤ 1)
    (hOuter : newtonFiveOuter s w 0 ≤ a) (haW : a < W) (hr : 0 ≤ r)
    (hab : lo < hi) (hτ : 1 < τ) (hn : τ ≤ n) (hL : 3 ≤ L) (hε : 0 < ε) (hD : 0 < D)
    (hBall : ∀ θ ∈ Icc lo hi, ∀ z ∈ fourierStrip W, closedBall (newtonSeedInput θ z) r ⊆ A.tube) :
    ∃ C γ b σ₀ : ℝ, 0 ≤ C ∧ 0 < γ ∧ 0 < b ∧ 0 < σ₀ ∧
      (∀ θ ∈ Icc lo hi, NewtonUniformSeedJets A a θ r C) ∧
      ∀ σ σ₂ ρ Dangle : ℝ, 0 ≤ σ → σ ≤ σ₀ → 0 ≤ ρ → ρ ≤ b →
        0 ≤ σ₂ → σ₂+C*D ≤ b → 0 ≤ Dangle →
        3*Dangle+σ/((newtonSeedMidWidth s w-newtonFiveWork s w 0 0)/2)/2 ≤ 2*σ₀ →
        ρ+2*(hi-lo)+D ≤ r →
      ∀ tube : ∀ θ ∈ Icc lo hi, NewtonLiteralTubeData A a θ L δ ε r C σ σ₂ ρ D,
        (∀ θ ∈ Icc lo hi, ∀ z ∈ fourierStrip (newtonMeasuredOuter s w 0),
          ‖A.G (newtonSeedInput θ z)-complexLiteralReference L δ ε ηref (newtonSeedInput θ z)‖ ≤ σ) →
        (∀ θ ∈ Icc lo hi, ∀ z : fourierStrip (newtonMeasuredOuter s w 0),
          ‖A.first (newtonSeedInput θ z) newtonAmbientAngleUnit-newtonTangentUnit‖ ≤ 2*σ₀) →
        (∀ θ ∈ Icc lo hi, ∀ z : fourierStrip (newtonMeasuredOuter s w 0),
          ‖A.second (newtonSeedInput θ z) ((0,0,1):NewtonParameterizedState)‖ ≤ Dangle) →
        let S := Icc lo hi ∩ diophantineAngles γ τ
        ∃ F : NewtonPairedAngleFamily A s w L δ ε ρ D hw S, IsCompact (F.physicalAngle '' S) ∧
          0 < volume (F.physicalAngle '' S) ∧
          ∀ θ (hθ : θ ∈ S), (F.traces θ hθ).ScaledGeometry (tube θ hθ.1)
            ((newtonMesh_lower s (show 0 < 6*w/5 by positivity) 0).le.trans hOuter) ht hL := by
  obtain ⟨C,hC,hJets⟩ := uniform_seed_and_scale_jets_on_angles A haW hr isCompact_Icc hBall
  obtain ⟨γ,hγ,hImage⟩ := diophantine_parameter_image_positive hab hτ
  obtain ⟨b,σ₀,hb,hσ₀,hFamily⟩ :=
    literal_uniform_small_seed_angle_family (hw:=hw) (γ:=γ) (τ:=τ) (n:=n) (r:=r) (lo:=lo) (hi:=hi)
      (ηref:=ηref) (δ:=δ) hA hs ha hOuter hL hε hC hD hγ hn
  refine ⟨C,γ,b,σ₀,hC,hγ,hb,hσ₀,(fun θ hθ => (hJets θ hθ).1),?_⟩
  intro σ σ₂ ρ Dangle hσ hσ₁ hρ hρb hσ₂ hCDr hDa hMix hRoom tube hValue hCol hDer S
  obtain ⟨F⟩ := hFamily σ σ₂ ρ Dangle hσ hσ₁ hρ hρb hσ₂ hCDr hDa hMix hRoom tube
    (fun θ hθ => (hJets θ hθ).2) hValue hCol hDer
  let c (θ : ℝ) := F.physicalAngle θ-θ
  have hp (α : ℝ) (hα : α ∈ S) (β : ℝ) (hβ : β ∈ S) : dist (c α) (c β) ≤ (1/2)*dist α β :=
    F.physicalAngle_correction hα hβ
  have hI := hImage c (1/2) (by norm_num) (by norm_num) hp
  have he : (fun θ => θ+c θ) = F.physicalAngle := by funext θ; unfold c; ring
  rw [he] at hI
  refine ⟨F,hI.1,hI.2,?_⟩
  intro θ hθ
  have hsa : s ≤ a := (newtonMesh_lower s (show 0 < 6*w/5 by positivity) 0).le.trans hOuter
  exact (F.traces θ hθ).limit_geometry (tube θ hθ.1) hA hsa ht hL F.error_limit

#print axioms NewtonPairedAngleFamily.physicalAngle_dist_bounds
#print axioms literal_compact_positive_physical_angles_from_seed_tube

end
end CoupledNewtonData
end BasinCrisis
