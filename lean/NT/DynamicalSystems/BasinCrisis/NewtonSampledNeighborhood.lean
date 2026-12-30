import NT.DynamicalSystems.BasinCrisis.NewtonNearbyFrameBounds
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonFixedTangentPivot

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The coefficients of one literal shifted frame on a strip. This
records the identity of the supplied strip coefficients with the
ambient derivative reads at each phase. -/
structure NewtonFrameSamples (s : ℝ) where
  tangent : fourierStrip s → NewtonFrameVec
  tangent_ne : ∀ z, (tangent z).1 ≠ 0
  derivative : fourierStrip s → NewtonFrameVec →ₗ[ℂ] NewtonFrameVec
  tilt : fourierStrip s → ℂ
  tiltShift : fourierStrip s → ℂ
  scaleLog : fourierStrip s → ℂ
  scaleLogShift : fourierStrip s → ℂ
  heightParameter : fourierStrip s → NewtonFrameVec
  angleParameter : fourierStrip s → NewtonFrameVec

def NewtonFrameSamples.shiftedFrame {s : ℝ} (X : NewtonFrameSamples s) (z : fourierStrip s) :
    NewtonFrameVec ≃ₗ[ℂ] NewtonFrameVec :=
  newtonCoupledFrame (X.tangent z) (X.tangent_ne z) (X.tiltShift z) (X.scaleLogShift z)

def NewtonFrameSamples.fastColumn {s : ℝ} (X : NewtonFrameSamples s) (z : fourierStrip s) :
    NewtonFrameVec :=
  (newtonBaseFrame (X.tangent z) (X.tangent_ne z)).symm (X.derivative z newtonFastUnit)

def NewtonFrameSamples.slowColumn {s : ℝ} (X : NewtonFrameSamples s) (z : fourierStrip s) :
    NewtonFrameVec :=
  (newtonBaseFrame (X.tangent z) (X.tangent_ne z)).symm (X.derivative z newtonSlowUnit)

structure ReadsNewtonFrameSamples {s : ℝ}
    (B : CoupledNewtonData (NewtonAnalytic s)) (X : NewtonFrameSamples s) : Prop where
  U : ∀ z, B.U.val z = (X.fastColumn z).1
  T : ∀ z, B.T.val z = Complex.exp (X.scaleLog z) * (X.tilt z*(X.fastColumn z).1 + (X.slowColumn z).1)
  D : ∀ z, B.D.val z = Complex.exp (-X.scaleLogShift z) * (X.fastColumn z).2.2
  height : ∀ z, (B.tm.val z,B.fm.val z,B.sm.val z) = (X.shiftedFrame z).symm (X.heightParameter z)
  angle : ∀ z, (B.tv.val z,B.fv.val z,B.sv.val z) = (X.shiftedFrame z).symm (X.angleParameter z)

structure NearNewtonFrameSamples {s : ℝ} (X : NewtonFrameSamples s) (ε ρ : ℝ) : Prop where
  tangent : ∀ z, ‖X.tangent z-newtonTangentUnit‖ ≤ ρ
  tilt : ∀ z, ‖X.tilt z‖ ≤ ρ
  tiltShift : ∀ z, ‖X.tiltShift z‖ ≤ ρ
  scaleLog : ∀ z, ‖X.scaleLog z‖ ≤ ρ
  scaleLogShift : ∀ z, ‖X.scaleLogShift z‖ ≤ ρ
  fastPhase : ∀ z, ‖(X.derivative z newtonFastUnit).1‖ ≤ 2*ρ
  slowPhase : ∀ z, ‖(X.derivative z newtonSlowUnit).1‖ ≤ ρ
  fastSlow : ∀ z, ‖(X.derivative z newtonFastUnit).2.2‖ ≤ ρ
  height : ∀ z, ‖X.heightParameter z-(0,0,-(ε:ℂ))‖ ≤ ρ
  angle : ∀ z, ‖X.angleParameter z-newtonTangentUnit‖ ≤ ρ

set_option maxHeartbeats 1050000 in
/-- Uniform first-two-pivot input estimates from the actual frame
reads. The two parameter columns are compared with their physical
reference directions before changing frames. -/
theorem nearFirstTwoPivots_of_frame_samples {s ε ρ : ℝ} (hε : 0 ≤ ε)
    (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1/4)
    (B : CoupledNewtonData (NewtonAnalytic s)) (X : NewtonFrameSamples s)
    (hRead : ReadsNewtonFrameSamples B X) (h : NearNewtonFrameSamples X ε ρ) :
    NearFirstTwoPivots B ε ((6+4*ε)*ρ) := by
  let K := (6+4*ε)*ρ
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hhNorm : ‖((0,0,-(ε:ℂ)):NewtonFrameVec)‖ = ε := by
    simp [Prod.norm_def,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hε,hε]
  have haNorm : ‖newtonTangentUnit‖ = 1 := by norm_num [newtonTangentUnit,Prod.norm_def]
  have hhpoint (z : fourierStrip s) :
      ‖(B.tm.val z,B.fm.val z,B.sm.val z)-((0,0,-(ε:ℂ)):NewtonFrameVec)‖ ≤ K := by
    rw [hRead.height]
    exact (newtonFrame_parameter_column_close (X.tangent_ne z) hρ₀ hρ
      (h.tangent z) (h.tiltShift z) (h.scaleLogShift z) (h.height z)).trans
      (by rw [hhNorm]; dsimp [K]; nlinarith)
  have hapoint (z : fourierStrip s) :
      ‖(B.tv.val z,B.fv.val z,B.sv.val z)-newtonTangentUnit‖ ≤ K := by
    rw [hRead.angle]
    exact (newtonFrame_parameter_column_close (X.tangent_ne z) hρ₀ hρ
      (h.tangent z) (h.tiltShift z) (h.scaleLogShift z) (h.angle z)).trans
      (by rw [haNorm]; dsimp [K]; nlinarith)
  have hShear (z : fourierStrip s) :
      ‖B.U.val z‖ ≤ 4*ρ ∧ ‖B.T.val z‖ ≤ 5*ρ ∧ ‖B.D.val z‖ ≤ 3*ρ := by
    rw [hRead.U,hRead.T,hRead.D]
    exact newtonFrame_retained_shears_small (X.tangent_ne z) hρ₀ hρ
      (h.tangent z) (h.tilt z) (h.scaleLog z) (h.scaleLogShift z)
      (h.fastPhase z) (h.slowPhase z) (h.fastSlow z)
  have supBound (f : StripFunction s) (hf : ∀ z, ‖f z‖ ≤ K) : ‖f‖ ≤ K :=
    (BoundedContinuousFunction.norm_le hk).2 hf
  have hPhase (v : NewtonFrameVec) : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
  have hFast (v : NewtonFrameVec) : ‖v.2.1‖ ≤ ‖v‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hSlow (v : NewtonFrameVec) : ‖v.2.2‖ ≤ ‖v‖ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨supBound _ (fun z => (hShear z).2.2.trans (by dsimp [K]; nlinarith)),
    supBound _ (fun z => (hShear z).1.trans (by dsimp [K]; nlinarith)),
    supBound _ (fun z => (hShear z).2.1.trans (by dsimp [K]; nlinarith)),
    supBound _ ?_,supBound _ ?_,supBound _ ?_,supBound _ ?_,supBound _ ?_,supBound _ ?_⟩
  · intro z
    simpa only [Prod.snd_sub,Prod.fst_sub,sub_zero] using (hFast _).trans (hhpoint z)
  · intro z
    simpa only [newtonTangentUnit,Prod.snd_sub,Prod.fst_sub,sub_zero] using (hFast _).trans (hapoint z)
  · intro z
    change ‖B.sm.val z+(ε:ℂ)*1‖ ≤ K
    rw [mul_one,← sub_neg_eq_add]
    exact (hSlow _).trans (hhpoint z)
  · intro z
    simpa only [newtonTangentUnit,Prod.snd_sub,sub_zero] using (hSlow _).trans (hapoint z)
  · intro z
    simpa only [Prod.fst_sub,sub_zero] using (hPhase _).trans (hhpoint z)
  · intro z
    exact (hPhase _).trans (hapoint z)

/-- Transfer uniform closeness of the ambient family to the moving
base points in the Newton neighborhood. No estimate mixes the
perturbation error with motion of the base point. -/
theorem sampled_jet_near_through_tube {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {Ω : Set X} {actual reference : X → Y} {d r K : ℝ} (hK : 0 ≤ K)
    (hNear : ∀ y ∈ Ω, ‖actual y-reference y‖ ≤ d)
    (hLip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖reference y-reference x‖ ≤ K*‖y-x‖)
    {x y : X} (hx : x ∈ Ω) (hy : y ∈ Ω) (hMove : ‖y-x‖ ≤ r) :
    ‖actual y-reference x‖ ≤ d+K*r := by
  rw [show actual y-reference x = (actual y-reference y)+(reference y-reference x) by abel]
  exact (norm_add_le _ _).trans (add_le_add (hNear y hy)
    ((hLip x hx y hy).trans (mul_le_mul_of_nonneg_left hMove hK)))

#print axioms nearFirstTwoPivots_of_frame_samples
#print axioms sampled_jet_near_through_tube

end
end CoupledNewtonData
end BasinCrisis
