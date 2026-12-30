import NT.DynamicalSystems.BasinCrisis.NewtonGaugeSeedTests
import Mathlib.Analysis.Complex.Schwarz

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function Filter Metric
open scoped Topology
noncomputable section

/-- Iterated complex derivatives from a single bound on the
larger open ball. At each step the usable radius is reduced by
the same fixed positive margin. -/
theorem analytic_iterated_jet_sup_bound
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f : X→Y} {c : X} {R b d : ℝ} (hd : 0<d) (hb : 0≤b)
    (hf : AnalyticOnNhd ℂ f (ball c R)) (hSup : ∀ y∈ball c R, ‖f y‖≤b) :
    ∀ (n : ℕ) (p : X), p∈ball c (R-(n:ℝ)*d) →
      ‖iteratedFDeriv ℂ n f p‖≤b*(2/d)^n := by
  intro n
  induction n with
  | zero =>
    intro p hp
    simpa only [Nat.cast_zero,zero_mul,sub_zero,norm_iteratedFDeriv_zero,pow_zero,mul_one] using
      hSup p (by simpa only [Nat.cast_zero,zero_mul,sub_zero] using hp)
  | succ n ih =>
    intro p hp
    let g := iteratedFDeriv ℂ n f
    let b₀ := b*(2/d)^n
    have hb₀ : 0≤b₀ := by unfold b₀; positivity
    have hprev : p∈ball c (R-(n:ℝ)*d) := by
      apply ball_subset_ball _ hp
      push_cast
      linarith only [hd]
    have hsub : ball p d ⊆ ball c (R-(n:ℝ)*d) := by
      intro q hq
      rw [mem_ball] at *
      have h := (dist_triangle q p c).trans_lt (add_lt_add hq hp)
      push_cast at h
      linarith only [h]
    have hR : ball c (R-(n:ℝ)*d) ⊆ ball c R :=
      ball_subset_ball (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hd.le))
    have hga : DifferentiableOn ℂ g (ball p d) :=
      ((hf.iteratedFDeriv_of_isOpen isOpen_ball n).mono (hsub.trans hR)).differentiableOn
    have hMaps : MapsTo g (ball p d) (closedBall (g p) (2*b₀)) := by
      intro q hq
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans ((add_le_add (ih q (hsub hq)) (ih p hprev)).trans_eq (by ring))
    have h := Complex.norm_fderiv_le_div_of_mapsTo_ball hga hMaps hd
    change ‖fderiv ℂ (iteratedFDeriv ℂ n f) p‖≤2*b₀/d at h
    rw [norm_fderiv_iteratedFDeriv] at h
    exact h.trans_eq (by unfold b₀; rw [pow_succ]; ring)

private theorem ambient_jet_comparison_from_sup
    {A B : NewtonDeckAmbient} {p : NewtonParameterizedState} {r e : ℝ}
    (hr : 0<r) (he : 0≤e)
    (hA : ball p r⊆A.tube) (hB : ball p r⊆B.tube)
    (hSup : ∀ q∈ball p r, ‖A.G q-B.G q‖≤e) :
    ‖A.first p-B.first p‖≤e*(6/r) ∧ ‖A.second p-B.second p‖≤e*(6/r)^2 := by
  let f := A.G-B.G
  have hf : AnalyticOnNhd ℂ f (ball p r) := (A.analytic.mono hA).sub (B.analytic.mono hB)
  have hSup' : ∀ q∈ball p r, ‖f q‖≤e := hSup
  have hd : 0<r/3 := by positivity
  have hp₁ : p∈ball p (r-(1:ℝ)*(r/3)) := by
    rw [mem_ball,dist_self]
    linarith only [hr]
  have hp₂ : p∈ball p (r-(2:ℝ)*(r/3)) := by
    rw [mem_ball,dist_self]
    linarith only [hr]
  have hf₁ := analytic_iterated_jet_sup_bound hd he hf hSup' 1 p (by simpa only [Nat.cast_one] using hp₁)
  have hf₂ := analytic_iterated_jet_sup_bound hd he hf hSup' 2 p (by simpa only [Nat.cast_ofNat] using hp₂)
  have hArg : 2/(r/3)=6/r := by field_simp [hr.ne']; ring
  rw [hArg,pow_one,norm_iteratedFDeriv_one] at hf₁
  rw [hArg,←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at hf₂
  have hpA := hA (mem_ball_self hr)
  have hpB := hB (mem_ball_self hr)
  have heq : fderiv ℂ f =ᶠ[𝓝 p] A.first-B.first := by
    filter_upwards [A.openTube.mem_nhds hpA,B.openTube.mem_nhds hpB] with q hqA hqB
    change fderiv ℂ (A.G-B.G) q=fderiv ℂ A.G q-fderiv ℂ B.G q
    exact fderiv_sub (A.analytic _ hqA).differentiableAt (B.analytic _ hqB).differentiableAt
  have hm₁ := heq.eq_of_nhds
  change fderiv ℂ f p=A.first p-B.first p at hm₁
  rw [hm₁] at hf₁
  rw [heq.fderiv_eq,fderiv_sub (A.first_analytic _ hpA).differentiableAt
    (B.first_analytic _ hpB).differentiableAt] at hf₂
  exact ⟨hf₁,hf₂⟩

/-- An open-ball value comparison with the exact gauged reference
gives all four small seed errors used by the zero-shear Newton route.
Neither projected Hessian entries nor mixed angle derivatives need
to be assumed small independently. -/
theorem gauged_seed_tests_of_sup_ball
    {A B : NewtonDeckAmbient} {m ε η W lo hi : ℝ}
    (hB : GaugeAxisReferenceAgreement B m ε η W (Icc lo hi))
    {ν : ℝ} (hν : ν∈Ioo lo hi) {θ : ℂ} (hθ : θ∈fourierStrip W)
    {r e : ℝ} (hr : 0<r) (he : 0≤e) :
    let p := newtonSeedInput ν θ
    ball p r⊆A.tube → ball p r⊆B.tube →
    (∀ q∈ball p r, ‖A.G q-B.G q‖≤e) →
    ‖A.G p-complexLiteralReference m 0 ε η p‖≤e ∧
    ‖A.first p-complexReferenceAxisJet m 0 ε θ 0‖≤e*(6/r) ∧
    ‖A.first p newtonAmbientAngleUnit-newtonTangentUnit‖≤e*(6/r) ∧
    ‖A.second p newtonAmbientAngleUnit‖≤e*(6/r)^2 ∧
    ‖A.second p ambientSlowDirection ambientFastDirection‖≤e*(6/r)^2 ∧
    ‖A.second p ambientSlowDirection ambientSlowDirection-(0,0,-(2*(ε:ℂ)))‖≤e*(6/r)^2 := by
  dsimp only
  intro hA hBT hSup
  let p := newtonSeedInput ν θ
  have hν' : ν∈Icc lo hi := Ioo_subset_Icc_self hν
  have hνN : Icc lo hi∈𝓝 ν := mem_of_superset (isOpen_Ioo.mem_nhds hν) Ioo_subset_Icc_self
  obtain ⟨hAB₁,hAB₂⟩ := ambient_jet_comparison_from_sup hr he hA hBT hSup
  have hExact := hB ν hν' θ hθ 0 0
  have hB₀ : B.G p=complexLiteralReference m 0 ε η p := hExact.2.1
  have hB₁ : B.first p=complexReferenceAxisJet m 0 ε θ 0 := hExact.2.2
  have hBangle : B.first p newtonAmbientAngleUnit=newtonTangentUnit :=
    congrArg (fun f : NewtonParameterizedState→L[ℂ] NewtonFrameVec => f newtonAmbientAngleUnit) hB₁
      |>.trans (reference_zero_shear_angle_column m ε θ 0)
  have hBangle₂ : B.second p newtonAmbientAngleUnit=0 := hB.angular_second hνN hθ 0 0
  have hBS := hB.vertical_second hν' hθ 0 0
  have hm := literalReferenceHessian_vertical m 0 ε η ν θ univ isOpen_univ
    (mapsTo_univ _ _) (mem_univ _)
  have hBfast : B.second p ambientSlowDirection ambientFastDirection=0 :=
    (congrArg (fun f : NewtonParameterizedState→L[ℂ] NewtonFrameVec => f ambientFastDirection) hBS).trans hm.1
  have hBslow : B.second p ambientSlowDirection ambientSlowDirection=(0,0,-(2*(ε:ℂ))) :=
    (congrArg (fun f : NewtonParameterizedState→L[ℂ] NewtonFrameVec => f ambientSlowDirection) hBS).trans hm.2
  have hnA : ‖newtonAmbientAngleUnit‖=1 := by norm_num [newtonAmbientAngleUnit,Prod.norm_def]
  have hns : ‖ambientSlowDirection‖=1 := by norm_num [ambientSlowDirection,newtonSlowUnit,Prod.norm_def]
  have hnf : ‖ambientFastDirection‖=1 := by norm_num [ambientFastDirection,newtonFastUnit,Prod.norm_def]
  change ‖A.G p-complexLiteralReference m 0 ε η p‖≤e ∧ _
  refine ⟨hB₀ ▸ hSup p (mem_ball_self hr),hB₁ ▸ hAB₁,?_,?_,?_,?_⟩
  · rw [←hBangle,←ContinuousLinearMap.sub_apply]
    exact (((A.first p-B.first p).le_opNorm _).trans_eq (by rw [hnA,mul_one])).trans hAB₁
  · have h := ((A.second p-B.second p).le_opNorm newtonAmbientAngleUnit).trans_eq (by rw [hnA,mul_one])
    rw [ContinuousLinearMap.sub_apply,hBangle₂,sub_zero] at h
    exact h.trans hAB₂
  · have h := (((A.second p-B.second p) ambientSlowDirection).le_opNorm ambientFastDirection).trans_eq
      (by rw [hnf,mul_one])
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,hBfast,sub_zero] at h
    exact h.trans ((((A.second p-B.second p).le_opNorm ambientSlowDirection).trans_eq
      (by rw [hns,mul_one])).trans hAB₂)
  · have h := (((A.second p-B.second p) ambientSlowDirection).le_opNorm ambientSlowDirection).trans_eq
      (by rw [hns,mul_one])
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,hBslow] at h
    exact h.trans ((((A.second p-B.second p).le_opNorm ambientSlowDirection).trans_eq
      (by rw [hns,mul_one])).trans hAB₂)

#print axioms analytic_iterated_jet_sup_bound
#print axioms gauged_seed_tests_of_sup_ball

end
end CoupledNewtonData
end BasinCrisis
