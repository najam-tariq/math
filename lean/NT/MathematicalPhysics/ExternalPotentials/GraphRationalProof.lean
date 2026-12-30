import NT.MathematicalPhysics.ExternalPotentials.GraphIdentityCore

namespace KontsevichExternal
open NatPolynomialCheck
noncomputable section
theorem three_rational_of_polynomial (hc : fastSum (threeGraphs.map (fastClearedGraphPoly threeD)) =
    fastMul (fastProd (threeD.map denPoly)) rhsThree) (x : Fin 3 → ℂ) (hx : ∀ i, x i ≠ 0)
    (hs : ∀ i j, x i+x j ≠ 0) :
    (threeGraphs.map (weightedGraphValue x)).sum =
      1200*(x 0^3*x 1*x 2 + x 0*x 1^3*x 2 + x 0*x 1*x 2^3) := by
  have h := congrArg (eval (liftLabel x)) hc
  rw [eval_fastClearedGraphPoly_sum x hx hs threeD threeGraphs (fun g hg =>
      hasDenominator_sound threeD g (List.all_eq_true.mp threeDenChecked g hg)),eval_fastMul,eval_fastProd] at h
  simp only [List.map_map,Function.comp_def,eval_denPoly] at h
  change denominatorValue threeD x * _=denominatorValue threeD x * eval (liftLabel x) rhsThree at h
  rw [mul_left_cancel₀ (denominatorValue_ne_zero threeD x hs) h]
  simp [rhsThree,eval,evalTerm,liftLabel]
  ring

theorem five_rational_of_polynomial (hc : fastSum (fiveGraphs.map (fastClearedGraphPoly fiveD)) =
    fastMul (fastProd (fiveD.map denPoly)) rhsFive) (x : Fin 5 → ℂ) (hx : ∀ i, x i ≠ 0)
    (hs : ∀ i j, x i+x j ≠ 0) :
    (fiveGraphs.map (weightedGraphValue x)).sum = 21600*(x 0*x 1*x 2*x 3*x 4) := by
  have h := congrArg (eval (liftLabel x)) hc
  rw [eval_fastClearedGraphPoly_sum x hx hs fiveD fiveGraphs (fun g hg =>
      hasDenominator_sound fiveD g (List.all_eq_true.mp fiveDenChecked g hg)),eval_fastMul,eval_fastProd] at h
  simp only [List.map_map,Function.comp_def,eval_denPoly] at h
  change denominatorValue fiveD x * _=denominatorValue fiveD x * eval (liftLabel x) rhsFive at h
  rw [mul_left_cancel₀ (denominatorValue_ne_zero fiveD x hs) h]
  simp [rhsFive,eval,evalTerm,liftLabel]
  ring

#print axioms three_rational_of_polynomial
#print axioms five_rational_of_polynomial

end
end KontsevichExternal
