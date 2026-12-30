import NT.MathematicalPhysics.Aklt.PhysicalSiteComparison
import NT.MathematicalPhysics.Aklt.CoherentObservables

open Complex Finset MeasureTheory
open scoped BigOperators ENNReal Matrix ComplexConjugate

namespace AKLT.FiniteTensor

noncomputable def cartesianSpin (z : ℕ) (a : Fin 3) : Matrix (Fin (z+1)) (Fin (z+1)) ℂ :=
  if a=0 then fun i j => (1/2:ℂ)*occupationSpin z .raising i j+(1/2:ℂ)*occupationSpin z .lowering i j
  else if a=1 then fun i j => -(I/2)*occupationSpin z .raising i j+(I/2)*occupationSpin z .lowering i j
  else occupationSpin z .longitudinal

private theorem siteMoment_linear (z : ℕ) (f g : Sphere → ℂ) (u v : ℂ)
    (hf : Continuous f) (hg : Continuous g) (i j : Fin (z+1)) :
    coherentSiteMoment z (fun x => u*f x+v*g x) i j =
      u*coherentSiteMoment z f i j+v*coherentSiteMoment z g i j := by
  let K := coherentSphereEntry z i j
  have hK := continuous_coherentSphereEntry z i j
  have hF : Integrable (fun x => K x*f x) sphereUniform := sphere_integrable_continuous (hK.mul hf)
  have hG : Integrable (fun x => K x*g x) sphereUniform := sphere_integrable_continuous (hK.mul hg)
  unfold coherentSiteMoment
  have h (x : Sphere) : K x*(u*f x+v*g x)=u*(K x*f x)+v*(K x*g x) := by ring
  change ((z:ℂ)+1)*(∫ x, K x*(u*f x+v*g x) ∂sphereUniform) = _
  simp_rw [h]
  rw [integral_add (hF.const_mul u) (hG.const_mul v)]
  have h1 : (∫ x, u*(K x*f x) ∂sphereUniform) = u*(∫ x, K x*f x ∂sphereUniform) :=
    integral_const_mul u _
  have h2 : (∫ x, v*(K x*g x) ∂sphereUniform) = v*(∫ x, K x*g x ∂sphereUniform) :=
    integral_const_mul v _
  rw [h1,h2]
  ring

private theorem siteMoment_mul (z : ℕ) (f : Sphere → ℂ) (u : ℂ) (i j : Fin (z+1)) :
    coherentSiteMoment z (fun x => u*f x) i j = u*coherentSiteMoment z f i j := by
  unfold coherentSiteMoment
  simp_rw [mul_left_comm (coherentSphereEntry z i j _) u]
  have h : (∫ x, u*(coherentSphereEntry z i j x*f x) ∂sphereUniform) =
      u*(∫ x, coherentSphereEntry z i j x*f x ∂sphereUniform) := integral_const_mul u _
  rw [h]
  ring

private theorem raise_sphere (x : Sphere) :
    spinTestFunction .raising x = (direction x 0:ℂ)+(direction x 1:ℂ)*I := by
  simp only [spinTestFunction,transverse,sxCoord,syCoord]
  ring

private theorem lower_sphere (x : Sphere) :
    spinTestFunction .lowering x = (direction x 0:ℂ)-(direction x 1:ℂ)*I := by
  change 2 * (starRingEnd ℂ) (((direction x 0:ℂ)+(direction x 1:ℂ)*I)/2) = _
  have h2 : (starRingEnd ℂ) (2:ℂ)=2 := map_natCast (starRingEnd ℂ) 2
  simp [h2]
  ring

theorem coherentSiteMoment_cartesian (z : ℕ) (a : Fin 3) (i j : Fin (z+1)) :
    coherentSiteMoment z (fun x => (direction x a:ℂ)) i j =
      ((z:ℂ)/2+1)⁻¹ * cartesianSpin z a i j := by
  have hR : SpinTest.raising≠.identity := by decide
  have hL : SpinTest.lowering≠.identity := by decide
  fin_cases a
  · have he (x : Sphere) : (direction x 0:ℂ) =
        (1/2:ℂ)*spinTestFunction .raising x+(1/2:ℂ)*spinTestFunction .lowering x := by
      rw [raise_sphere,lower_sphere]
      ring
    change coherentSiteMoment z (fun x => (direction x 0:ℂ)) i j = _
    rw [funext he, siteMoment_linear _ _ _ _ _ (continuous_spinTestFunction .raising)
      (continuous_spinTestFunction .lowering),coherentSiteMoment_spin,coherentSiteMoment_spin]
    norm_num [spinConversion,cartesianSpin,hR,hL]
    ring
  · have he (x : Sphere) : (direction x 1:ℂ) =
        -(I/2)*spinTestFunction .raising x+(I/2)*spinTestFunction .lowering x := by
      rw [raise_sphere,lower_sphere]
      linear_combination (direction x 1:ℂ) * Complex.I_sq
    change coherentSiteMoment z (fun x => (direction x 1:ℂ)) i j = _
    rw [funext he, siteMoment_linear _ _ _ _ _ (continuous_spinTestFunction .raising)
      (continuous_spinTestFunction .lowering),coherentSiteMoment_spin,coherentSiteMoment_spin]
    norm_num [spinConversion,cartesianSpin,hR,hL]
    ring
  · simpa [cartesianSpin,spinTestFunction,spinConversion,szCoord] using coherentSiteMoment_spin z .longitudinal i j

noncomputable def spinScale (z : ℕ) : ℝ := (z:ℝ)/2+1

noncomputable def scaledCartesianTest (z : ℕ) (a : Option (Fin 3)) (x : Sphere) : ℝ :=
  match a with
  | none => 1
  | some j => spinScale z * direction x j

noncomputable def cartesianInsertion (z : ℕ) (a : Option (Fin 3)) :
    Matrix (Fin (z+1)) (Fin (z+1)) ℂ :=
  match a with
  | none => occupationSpin z .identity
  | some j => cartesianSpin z j

theorem coherentSiteMoment_scaledCartesian (z : ℕ) (a : Option (Fin 3)) (i j : Fin (z+1)) :
    coherentSiteMoment z (fun x => (scaledCartesianTest z a x:ℂ)) i j =
      cartesianInsertion z a i j := by
  cases a with
  | none => simpa [scaledCartesianTest,cartesianInsertion,spinTestFunction,spinConversion] using
      coherentSiteMoment_spin z .identity i j
  | some a =>
    simp only [scaledCartesianTest,cartesianInsertion,ofReal_mul,spinScale,ofReal_add,ofReal_div,
      ofReal_natCast,ofReal_ofNat,ofReal_one]
    rw [siteMoment_mul,coherentSiteMoment_cartesian,←mul_assoc,mul_inv_cancel₀,one_mul]
    have hz : (z:ℂ)+2≠0 := by exact_mod_cast Nat.succ_ne_zero (z+1)
    intro h
    apply hz
    linear_combination 2*h

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The real expectation of the tensor product of the specified
Cartesian occupation-basis spin matrices and identities. -/
noncomputable def cartesianExpectation {z : ℕ} (A : Occupancy V z → ℂ)
    (op : V → Option (Fin 3)) : ℝ :=
  (∑ i : Occupancy V z, ∑ j : Occupancy V z, conj (A i)*A j*
    ∏ v, cartesianInsertion z (op v) (i v) (j v)).re

theorem finiteCoherentLaw_cartesian_moment {z : ℕ} (A : Occupancy V z → ℂ)
    (op : V → Option (Fin 3)) :
    (∫ x : Directions V, ∏ v, scaledCartesianTest z (op v) (x v) ∂finiteCoherentLaw A) =
      cartesianExpectation A op := by
  have hc (v : V) : Continuous (fun x : Sphere => (scaledCartesianTest z (op v) x:ℂ)) := by
    apply Complex.continuous_ofReal.comp
    cases op v with
    | none => exact continuous_const
    | some a => exact continuous_const.mul (continuous_direction a)
  have he := finiteCoherentLaw_moment A _ hc
  simp only [coherentSiteMoment_scaledCartesian] at he
  simp_rw [←Complex.ofReal_prod] at he
  rw [integral_complex_ofReal] at he
  exact congrArg Complex.re he

def cartesianAt [DecidableEq V] (v : V) (a : Fin 3) (w : V) : Option (Fin 3) :=
  if w=v then some a else none

def cartesianPair [DecidableEq V] (v w : V) (a b : Fin 3) (t : V) : Option (Fin 3) :=
  if t=v then some a else cartesianAt w b t

omit [LinearOrder V] in
theorem product_cartesianAt [DecidableEq V] (z : ℕ) (v : V) (a : Fin 3) (x : Directions V) :
    ∏ w, scaledCartesianTest z (cartesianAt v a w) (x w) = spinScale z * direction (x v) a := by
  rw [prod_eq_single v]
  · simp [cartesianAt,scaledCartesianTest]
  · intro w _ hw
    simp [cartesianAt,scaledCartesianTest,hw]
  · simp

theorem cartesian_one_expectation [DecidableEq V] {z : ℕ} (A : Occupancy V z → ℂ)
    (v : V) (a : Fin 3) :
    cartesianExpectation A (cartesianAt v a) =
      spinScale z * ∫ x : Directions V, direction (x v) a ∂finiteCoherentLaw A := by
  rw [←finiteCoherentLaw_cartesian_moment]
  simp_rw [product_cartesianAt]
  exact integral_const_mul _ _

theorem cartesian_pair_expectation [DecidableEq V] {z : ℕ} (A : Occupancy V z → ℂ)
    (v w : V) (hv : v≠w) (a b : Fin 3) :
    cartesianExpectation A (cartesianPair v w a b) =
      (spinScale z)^2 * ∫ x : Directions V, direction (x v) a * direction (x w) b ∂finiteCoherentLaw A := by
  have he (t : V) (y : Sphere) :
      scaledCartesianTest z (cartesianPair v w a b t) y =
        scaledCartesianTest z (cartesianAt v a t) y * scaledCartesianTest z (cartesianAt w b t) y := by
    by_cases ht : t=v
    · subst t; simp [cartesianPair,cartesianAt,scaledCartesianTest,hv]
    · simp [cartesianPair,cartesianAt,scaledCartesianTest,ht]
  rw [←finiteCoherentLaw_cartesian_moment]
  simp_rw [he,prod_mul_distrib,product_cartesianAt]
  calc
    _ = ∫ x : Directions V, (spinScale z)^2 * (direction (x v) a * direction (x w) b)
        ∂finiteCoherentLaw A := integral_congr_ae (ae_of_all _ (fun _ => by ring))
    _ = _ := integral_const_mul _ _

#print axioms coherentSiteMoment_cartesian
#print axioms finiteCoherentLaw_cartesian_moment
#print axioms cartesian_one_expectation
#print axioms cartesian_pair_expectation

end AKLT.FiniteTensor

namespace AKLT.CoarseRegion

open FiniteTensor

/-- The finite quantum connected spin covariance in the occupation
basis decays exponentially under the literal graph-distance and box
margin hypotheses. Both sites and both Cartesian components are
arbitrary; all other sites carry the identity insertion. -/
theorem actual_cube_quantum_covariance_of_graph_distance (d N n : ℕ)
    (ψ : State (Region (cube d N) (8*(d+1))) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds (cube d N) (8*(d+1))) (2*(d+1)) *ᵥ ψ=0)
    (p q : PhysicalProbe (cube d N) (8*(d+1))) (a b : Fin 3)
    (hbox : ∀ j : Axis d, (n:ℤ)+1 ≤ Site.anchor (regionIndex (cube d N) (8*(d+1)) p).val j ∧
      Site.anchor (regionIndex (cube d N) (8*(d+1)) p).val j+(n:ℤ)+1 < (N:ℤ))
    (hdist : Site.hubStepLength (8*(d+1)) * (2+(d+1)*n) <
      (Site.lattice d (8*(d+1))).dist (regionIndex (cube d N) (8*(d+1)) p).val
        (regionIndex (cube d N) (8*(d+1)) q).val) :
    let r := 8*(d+1)
    let v := regionIndex (cube d N) r p
    let w := regionIndex (cube d N) r q
    let A := occupationCoeff ψ
    |cartesianExpectation A (cartesianPair v w a b) -
      cartesianExpectation A (cartesianAt v a) * cartesianExpectation A (cartesianAt w b)| ≤
      (spinScale (2*(d+1)))^2 * (8 * (1/2 : ℝ)^n) := by
  dsimp only
  let r := 8*(d+1)
  let v := regionIndex (cube d N) r p
  let w := regionIndex (cube d N) r q
  let A := occupationCoeff ψ
  let K := spinScale (2*(d+1))
  change |cartesianExpectation A (cartesianPair v w a b) -
    cartesianExpectation A (cartesianAt v a) * cartesianExpectation A (cartesianAt w b)| ≤
    K^2 * (8 * (1/2 : ℝ)^n)
  have hvw : v≠w := by
    intro he
    have h := congrArg Subtype.val he
    change Site.hubStepLength r*(2+(d+1)*n) < (Site.lattice d r).dist v.val w.val at hdist
    rw [h,SimpleGraph.dist_self] at hdist
    omega
  rw [cartesian_pair_expectation A v w hvw a b,cartesian_one_expectation A v a,
    cartesian_one_expectation A w b]
  let X := ∫ x : Directions (Region (cube d N) r), direction (x v) a * direction (x w) b
    ∂finiteCoherentLaw A
  let Y := ∫ x : Directions (Region (cube d N) r), direction (x v) a ∂finiteCoherentLaw A
  let Z := ∫ x : Directions (Region (cube d N) r), direction (x w) b ∂finiteCoherentLaw A
  change |K^2*X - (K*Y)*(K*Z)| ≤ _
  have he : K^2*X-(K*Y)*(K*Z)=K^2*(X-Y*Z) := by ring
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg K)]
  exact mul_le_mul_of_nonneg_left
    (actual_cube_direction_covariance_of_graph_distance d N n ψ hψ hs hu hk p q a b hbox hdist)
    (sq_nonneg K)

#print axioms actual_cube_quantum_covariance_of_graph_distance

end AKLT.CoarseRegion
