import NT.QuantumInformation.BellInjection.HaarTraceDistance

open Finset Matrix WithLp
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace
namespace FastScramblers
noncomputable section

lemma dotProduct_self_euclideanSize {I : Type*} [Fintype I] [DecidableEq I] (a : I → ℂ) :
    star a ⬝ᵥ a = ((euclideanSize a:ℝ):ℂ)^2 := by
  change (∑ i,star (a i)*a i) = _
  rw [← coordinate_inner_eq,inner_self_eq_norm_sq_to_K]
  rfl

lemma euclideanSize_mulVec_of_gram {I K : Type*} [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K]
    (W : Matrix K I ℂ) (hW : Wᴴ*W=1) (a : I → ℂ) :
    euclideanSize (W *ᵥ a)=euclideanSize a := by
  apply (sq_eq_sq₀ (euclideanSize_nonneg _) (euclideanSize_nonneg _)).mp
  have h : star (W *ᵥ a) ⬝ᵥ (W *ᵥ a) = star a ⬝ᵥ a := by
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hW,Matrix.one_mulVec]
  rw [dotProduct_self_euclideanSize,dotProduct_self_euclideanSize] at h
  exact_mod_cast h

lemma traceBound_outer_sub {U : Type*} [Fintype U] [DecidableEq U] (a b : U → ℂ) :
    TraceBound (outer a a-outer b b)
      ((euclideanSize a+euclideanSize b)*euclideanSize (a-b)) := by
  have h : outer a a-outer b b=outer (a-b) a+outer b (a-b) := by
    ext i j
    simp only [outer,Matrix.sub_apply,Matrix.add_apply,Pi.sub_apply,star_sub]
    ring
  rw [h]
  intro W hW
  rw [Matrix.mul_add,Matrix.trace_add]
  have ha := traceBound_outer (a-b) a W hW
  have hb := traceBound_outer b (a-b) W hW
  exact (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))

variable {X A B : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma sphereCoordinates_size_sub (ξ ζ : ComplexUnitSphere X) :
    euclideanSize (sphereCoordinates X ξ-sphereCoordinates X ζ) = dist ξ ζ := by
  change ‖ξ.1-ζ.1‖ = dist ξ ζ
  exact (dist_eq_norm ξ.1 ζ.1).symm

/-- The exact trace distance observable in Eq. (3) is 2-Lipschitz on the
actual complex Haar input sphere, for every isometric injection W. -/
theorem haarCutDelta_traceNorm_lipschitz (W : Matrix (A×B) X ℂ) (hW : Wᴴ*W=1) :
    LipschitzWith 2 (fun ξ => dualTraceNorm (haarCutDelta W ξ)) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro ξ ζ
  rw [Real.dist_eq]
  apply (abs_dualTraceNorm_sub_le _ _).trans
  let a := W *ᵥ sphereCoordinates X ξ
  let b := W *ᵥ sphereCoordinates X ζ
  let C := traceOutRight (averageIsometryOutput W)
  change dualTraceNorm (traceOutRight (outer a a)-C -
    (traceOutRight (outer b b)-C)) ≤ _
  rw [sub_sub_sub_cancel_right,← traceOutRight_sub]
  have ha : euclideanSize a=1 :=
    (euclideanSize_mulVec_of_gram W hW _).trans (sphereCoordinates_size X ξ)
  have hb : euclideanSize b=1 :=
    (euclideanSize_mulVec_of_gram W hW _).trans (sphereCoordinates_size X ζ)
  have hab : euclideanSize (a-b)=dist ξ ζ := by
    change euclideanSize (W *ᵥ sphereCoordinates X ξ-W *ᵥ sphereCoordinates X ζ)=dist ξ ζ
    rw [← Matrix.mulVec_sub,euclideanSize_mulVec_of_gram _ hW,sphereCoordinates_size_sub]
  have ht := (traceBound_outer_sub a b).traceOutRight
  rw [ha,hb,hab] at ht
  apply (dualTraceNorm_le_iff _ _).mpr
  norm_num at ht ⊢
  exact ht

#print axioms haarCutDelta_traceNorm_lipschitz

end
end FastScramblers
