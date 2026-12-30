import Witness.LanfordQuadraticModels
import Witness.LanfordWienerQuadratic
import Witness.LanfordWeightedReturnBlocks

namespace FeigenbaumTangency
open Set Function
noncomputable section

theorem wienerComp_local_quadratic_model (p : WienerPair) (hp : ‖p.2‖<1) :
    LocalQuadraticModel (fun z : WienerPair => wienerComp z.1 z.2) p := by
  let R := (‖p.2‖+1)/2
  let r := (1-‖p.2‖)/2
  have hR : R<1 := by dsimp [R]; linarith
  have hR₀ : 0≤R := by dsimp [R]; positivity
  have hr : 0<r := by dsimp [r]; linarith
  have hpR : ‖p.2‖≤R := by dsimp [R]; linarith
  let M := (1/(1-R))+(∑' n,wienerSecondRate R n)*‖p.1‖
  have hM : 0≤M := add_nonneg (by positivity [sub_pos.mpr hR])
    (mul_nonneg (tsum_nonneg (fun n => wienerSecondRate_nonneg hR₀ n)) (norm_nonneg _))
  refine ⟨wienerCompDifferential p,wienerComp_hasFDerivAt p hp,r,hr,M,hM,fun q hq => ?_⟩
  have hqR : ‖q.2‖≤R := by
    have hh := norm_add_le (q.2-p.2) p.2
    rw [sub_add_cancel] at hh
    have hb : ‖q.2-p.2‖≤r := (norm_snd_le (q-p)).trans hq
    dsimp [r,R] at *
    linarith only [hh,hb]
  exact wienerComp_joint_quadratic_remainder hpR hqR hR

private theorem lanfordWienerSquareAt_local_quadratic
    {G X : WienerCoeffs→WienerCoeffs} {p : WienerCoeffs}
    (hG : LocalQuadraticModel G p) (hX : LocalQuadraticModel X p)
    (hZ : ‖lanfordWienerZ (X p)‖<1) :
    LocalQuadraticModel (fun x => lanfordWienerSquareAt (G x) (X x)) p := by
  let Z := fun x => lanfordWienerZ (X x)
  have hZm : LocalQuadraticModel Z p :=
    (LocalQuadraticModel.of_clm (((2:ℝ)/5) • ContinuousLinearMap.id ℝ WienerCoeffs) _).comp
      (hX.sub (LocalQuadraticModel.const (wienerConst 1) p))
  have hC : LocalQuadraticModel (fun x => wienerComp (G x) (Z x)) p :=
    (wienerComp_local_quadratic_model (G p,Z p) hZ).comp (f := fun x : WienerCoeffs => (G x,Z x)) (hG.prod hZm)
  have hProd : LocalQuadraticModel (fun x => wienerMul (X x) (wienerComp (G x) (Z x))) p :=
    (LocalQuadraticModel.bilinear wienerMul_isBoundedBilinear _).comp (hX.prod hC)
  exact (LocalQuadraticModel.const (wienerConst 1) p).sub hProd

theorem lanfordWienerReturn_local_quadratic {p : WienerCoeffs} (D : LanfordWienerDomain p) :
    LocalQuadraticModel lanfordWienerReturn p := by
  have hId : LocalQuadraticModel (fun x : WienerCoeffs => x) p :=
    LocalQuadraticModel.of_clm (ContinuousLinearMap.id ℝ WienerCoeffs) p
  have hA : LocalQuadraticModel lanfordWienerScale p :=
    (LocalQuadraticModel.of_clm (wienerCoeffCLM 0) p).sub (LocalQuadraticModel.const 1 p)
  have hA₂ : LocalQuadraticModel (fun x => (lanfordWienerScale x)^2) p := by
    simp only [pow_two]
    exact (LocalQuadraticModel.bilinear (isBoundedBilinearMap_mul (𝕜:=ℝ) (A:=ℝ)) _).comp (hA.prod hA)
  have hX1 : LocalQuadraticModel lanfordWienerX1 p :=
    (LocalQuadraticModel.bilinear (isBoundedBilinearMap_smul (𝕜:=ℝ) (A:=ℝ) (E:=WienerCoeffs)) _).comp
      (hA₂.prod (LocalQuadraticModel.const lanfordWienerInput p))
  have hB : LocalQuadraticModel lanfordWienerB p :=
    lanfordWienerSquareAt_local_quadratic hId hX1 (D.first_argument_norm.trans_lt (by norm_num))
  have hX2 : LocalQuadraticModel lanfordWienerX2 p :=
    (LocalQuadraticModel.bilinear wienerMul_isBoundedBilinear _).comp (hB.prod hB)
  have hC : LocalQuadraticModel (fun x => lanfordWienerSquareAt x (lanfordWienerX2 x)) p :=
    lanfordWienerSquareAt_local_quadratic hId hX2 (D.second_argument_norm.trans_lt (by norm_num))
  have hInv : LocalQuadraticModel (fun x => (lanfordWienerScale x)⁻¹) p :=
    (LocalQuadraticModel.inv (show lanfordWienerScale p≠0 from ne_of_gt (by have h := D.scale_interval.1; linarith))).comp hA
  have hProd : LocalQuadraticModel
      (fun x => (lanfordWienerScale x)⁻¹ • lanfordWienerSquareAt x (lanfordWienerX2 x)) p :=
    (LocalQuadraticModel.bilinear (isBoundedBilinearMap_smul (𝕜:=ℝ) (A:=ℝ) (E:=WienerCoeffs)) _).comp
      (hInv.prod hC)
  have hN : LocalQuadraticModel lanfordWienerNumerator p :=
    (LocalQuadraticModel.const (wienerConst 1) p).add hProd
  exact (LocalQuadraticModel.of_clm lanfordWienerDivideCLM _).comp hN

/-- The true weighted return has a quadratic norm remainder at every point
of its checked domain, using the already identified derivative. -/
theorem lanfordWeightedReturn_local_quadratic_remainder {p : WienerCoeffs}
    (D : LanfordWienerDomain (lanfordUnweight p)) :
    ∃ r>0, ∃ M≥0, ∀ x, ‖x-p‖≤r →
      ‖lanfordWeightedReturn x-lanfordWeightedReturn p-lanfordReturnDerivative p (x-p)‖≤M*‖x-p‖^2 := by
  let J := lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 1 0
  let V := ContinuousLinearMap.id ℝ WienerCoeffs+
    J.comp ((-((9:ℝ)/10)) • wienerCoeffCLM 0)
  let W := ContinuousLinearMap.id ℝ WienerCoeffs+
    J.comp ((9:ℝ) • wienerCoeffCLM 0)
  have hWhole : LocalQuadraticModel lanfordWeightedReturn p :=
    (LocalQuadraticModel.of_clm W _).comp
      ((lanfordWienerReturn_local_quadratic D).comp (LocalQuadraticModel.of_clm V p))
  obtain ⟨A,hA,r,hr,M,hM,hB⟩ := hWhole
  have he : A=lanfordReturnDerivative p := hA.unique (lanfordWeightedReturn_hasFDerivAt D)
  have hB' := hB
  rw [he] at hB'
  exact ⟨r,hr,M,hM,hB'⟩

#print axioms wienerComp_local_quadratic_model
#print axioms lanfordWeightedReturn_local_quadratic_remainder
end
end FeigenbaumTangency
