import NT.MathematicalPhysics.Aklt.RegionChains
import NT.MathematicalPhysics.Aklt.CoherentTensor

open Finset Complex MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal Matrix

namespace AKLT.FiniteTensor

open ManySite

variable {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype V] [LinearOrder V] in
/-- The polynomial evaluation used for the physical bra is
measurable on the full product of spheres. -/
theorem measurable_braPolynomial (Q : SpinPoly V ℂ) :
    Measurable (fun n : Directions V =>
      spinorEval (fun v => braArgument (sphereSpinor (n v))) Q) := by
  classical
  have hx (i : V × Bool) :
      Measurable (fun n : Directions V => spinorValue (fun v => braArgument (sphereSpinor (n v))) i) := by
    rcases i with ⟨v,b⟩
    cases b
    · change Measurable (fun n : Directions V => conj (sphereSpinor (n v)).v)
      exact continuous_conj.measurable.comp (measurable_sphereSpinor_v.comp (measurable_pi_apply v))
    · change Measurable (fun n : Directions V => conj (sphereSpinor (n v)).u)
      exact continuous_conj.measurable.comp (measurable_sphereSpinor_u.comp (measurable_pi_apply v))
  rw [Q.as_sum]
  simp only [spinorEval,map_sum,MvPolynomial.eval_monomial,Finsupp.prod]
  apply Finset.measurable_sum
  intro e _
  apply measurable_const.mul
  exact Finset.measurable_prod _ (fun i _ => (hx i).pow_const _)

end AKLT.FiniteTensor

namespace AKLT.CoarseRegion

open FiniteTensor ManySite

variable {d r : ℕ}

theorem braSphere_bloch (n : Sphere) : (braArgument (sphereSpinor n)).bloch =
    fun i => if i=2 then -direction n i else direction n i := by
  rw [braArgument_bloch,sphereSpinor_bloch]

noncomputable def staggeredSphereDirection (U : Finset (Base d)) (r : ℕ) (n : Directions (Region U r))
    (v : Region U r) : Vec3 :=
  fun i => regionSign U r v*direction (n v) i

noncomputable def sphereChainWeight (U : Finset (Base d)) (r : ℕ)
    (n : Directions (Region U r)) (c : ChainKey d) : ℝ := by
  classical
  exact ∏ e ∈ (internalBonds U r).filter (fun e => bondChain U e=some c),
    (1+dot (staggeredSphereDirection U r n e.lo)
      (staggeredSphereDirection U r n e.hi))/2

/-- The bra reflection is the same orthogonal reflection at every
site, so all staggered physical edge dot products are unchanged. -/
theorem sphereChainWeight_eq (U : Finset (Base d)) (r : ℕ)
    (n : Directions (Region U r)) (c : ChainKey d) :
    pointwiseChainWeight U r (fun v => braArgument (sphereSpinor (n v))) c =
      sphereChainWeight U r n c := by
  classical
  unfold pointwiseChainWeight sphereChainWeight
  apply prod_congr rfl
  intro e _
  congr 2
  unfold dot
  apply sum_congr rfl
  intro i _
  simp only [staggeredDirection,braSphere_bloch,staggeredSphereDirection]
  by_cases h : i=2 <;> simp [h,mul_neg]

/-- The genuine measured Born law on an assembled region has a
measurable weight on boundary hubs and the exact product of
complete-chain weights. It is expressed in physical sphere
coordinates, with the lattice signs in the chain factors. -/
theorem region_finiteCoherentLaw_chains (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hk : finiteHamiltonian (internalBonds U r) (2*(d+1)) *ᵥ ψ=0) :
    ∃ D : Directions (Region U r) → ℝ, Measurable D ∧ (∀ n, 0≤D n) ∧
      (∀ n m, (∀ v, BoundaryHub U v → n v=m v) → D n=D m) ∧
      finiteCoherentLaw (occupationCoeff ψ) = (sphereProduct (Region U r)).withDensity
        (fun n => ENNReal.ofReal (D n*∏ c ∈ eligibleChains U, sphereChainWeight U r n c)) := by
  classical
  let E := internalBonds U r
  let z := 2*(d+1)
  let x (n : Directions (Region U r)) (v : Region U r) := braArgument (sphereSpinor (n v))
  obtain ⟨Q,hQ,hdegrees,hvars⟩ := (finiteHamiltonian_kernel_boundary E ψ hs hψ).mp hk
  obtain ⟨P,hP,_,hamp⟩ := finiteHamiltonian_boundary_amplitude E ψ hs hψ hk
    (regionSign U r) (regionSign_bond U)
  have hsame : P=Q := mul_left_cancel₀ (bondProduct_ne_zero ℂ E) (hP.symm.trans hQ)
  let D (n : Directions (Region U r)) := coherentScalar (Region U r) z*normSq (spinorEval (x n) Q)
  have hD : Measurable D := measurable_const.mul (continuous_normSq.measurable.comp
    (measurable_braPolynomial Q))
  refine ⟨D,hD,?_,?_,?_⟩
  · intro n
    exact mul_nonneg (by unfold coherentScalar; positivity) (normSq_nonneg _)
  · intro n m hnm
    unfold D
    congr 2
    exact spinorEval_depends_only_boundary E z Q hvars (x n) (x m)
      (fun v hne => by
        have hv : BoundaryHub U v := by
          by_contra hn
          exact hne (not_boundary_full_degree U v hn)
        simp only [x,hnm v hv])
  · unfold finiteCoherentLaw
    congr 1
    funext n
    congr 1
    have hx : ∀ v, (x n v).mass=1 := fun v =>
      (braArgument_mass _).trans (sphereSpinor_mass (n v))
    rw [coherentDensity_physical ψ hs,show (fun v => braArgument (sphereSpinor (n v)))=x n from rfl,
      hamp (x n) hx,hsame]
    rw [region_prod_by_chains]
    change coherentScalar (Region U r) z*(normSq (spinorEval (x n) Q)*
      ∏ c ∈ eligibleChains U, pointwiseChainWeight U r (x n) c) =
      (coherentScalar (Region U r) z*normSq (spinorEval (x n) Q))*
        ∏ c ∈ eligibleChains U, sphereChainWeight U r n c
    have hc : (∏ c ∈ eligibleChains U, pointwiseChainWeight U r (x n) c) =
        ∏ c ∈ eligibleChains U, sphereChainWeight U r n c :=
      prod_congr rfl (fun c _ => sphereChainWeight_eq U r n c)
    rw [hc,mul_assoc]

#print axioms measurable_braPolynomial
#print axioms region_finiteCoherentLaw_chains

end AKLT.CoarseRegion
