import Witness.LanfordWeightedReturnBlocks

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

private theorem strict_wienerSquare
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E→WienerCoeffs} {f' g' : E →L[ℝ] WienerCoeffs} {x : E}
    (hf : HasStrictFDerivAt f f' x) (hg : HasStrictFDerivAt g g' x)
    (hZ : ‖lanfordWienerZ (g x)‖<1) :
    ∃ D : E →L[ℝ] WienerCoeffs, HasStrictFDerivAt (fun y => lanfordWienerSquareAt (f y) (g y)) D x := by
  have hG := (hg.sub_const (wienerConst 1)).const_smul ((2:ℝ)/5)
  have hP := hf.prodMk hG
  have hc := (wienerComp_hasStrictFDerivAt (f x,lanfordWienerZ (g x)) hZ)
  have hS := hc.comp x hP
  have hm := (wienerMul_isBoundedBilinear.hasStrictFDerivAt
    (g x,wienerComp (f x) (lanfordWienerZ (g x)))).comp x (hg.prodMk hS)
  exact ⟨_,(hasStrictFDerivAt_const (wienerConst 1) x).sub hm⟩

private theorem strict_lanfordWienerReturn {H : WienerCoeffs} (D : LanfordWienerDomain H) :
    ∃ Q : WienerCoeffs →L[ℝ] WienerCoeffs, HasStrictFDerivAt lanfordWienerReturn Q H := by
  have hA := ((wienerCoeffCLM 0).hasStrictFDerivAt (x:=H)).sub_const 1
  have hA' : lanfordWienerScale H≠0 := by have ha:=D.scale_interval.1; linarith only [ha]
  have hX1 := (hA.pow 2).smul_const lanfordWienerInput
  obtain ⟨B',hB⟩ :=
    strict_wienerSquare (hasStrictFDerivAt_id H) hX1
      (D.first_argument_norm.trans_lt (by norm_num))
  have hB' : HasStrictFDerivAt lanfordWienerB B' H := hB
  have hX2 := (wienerMul_isBoundedBilinear.hasStrictFDerivAt
    (lanfordWienerB H,lanfordWienerB H)).comp H (hB'.prodMk hB')
  obtain ⟨_,hC⟩ :=
    strict_wienerSquare (hasStrictFDerivAt_id H) hX2
      (D.second_argument_norm.trans_lt (by norm_num))
  have hAI := (hasStrictFDerivAt_inv' hA').comp H hA
  have hN := (hAI.smul hC).const_add (wienerConst 1)
  exact ⟨_,lanfordWienerDivideCLM.hasStrictFDerivAt.comp H hN⟩

/-- Strict differentiability of the unpreconditioned
renormalization in the complete weighted coefficient chart. -/
theorem lanfordWeightedReturn_hasStrictFDerivAt {p : WienerCoeffs}
    (D : LanfordWienerDomain (lanfordUnweight p)) :
    HasStrictFDerivAt lanfordWeightedReturn (lanfordReturnDerivative p) p := by
  let J := lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 1 0
  let V := ContinuousLinearMap.id ℝ WienerCoeffs+
    J.comp ((-((9:ℝ)/10)) • wienerCoeffCLM 0)
  let W := ContinuousLinearMap.id ℝ WienerCoeffs+
    J.comp ((9:ℝ) • wienerCoeffCLM 0)
  have hU : ∀ x, V x=lanfordUnweight x := fun x => rfl
  have hW : ∀ x, W x=lanfordWeight x := fun x => rfl
  obtain ⟨Q,hQ⟩ := strict_lanfordWienerReturn D
  have h := W.hasStrictFDerivAt.comp p (hQ.comp p V.hasStrictFDerivAt)
  have hh : HasStrictFDerivAt lanfordWeightedReturn (W.comp (Q.comp V)) p := h
  have he := hh.hasFDerivAt.unique (lanfordWeightedReturn_hasFDerivAt D)
  rwa [he] at hh

#print axioms lanfordWeightedReturn_hasStrictFDerivAt

end
end FeigenbaumTangency
