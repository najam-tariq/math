import NT.MathematicalPhysics.Aklt.SpinRelabel
import NT.MathematicalPhysics.Aklt.TranslatedCubeGeometry

open Complex Finset Filter
open scoped BigOperators ComplexOrder Topology

namespace AKLT.CoarseRegion

open FiniteTensor LocalAlgebra

attribute [local instance] siteDecEq

/-- A pullback by a lattice isomorphism preserves the actual
bondwise frustration-free condition, even for a state with no
translation invariance of its own. -/
theorem frustrationFree_pullback_iso (d : ℕ) (ω : AKLTAlgebraicState d)
    (hF : IsFrustrationFree d ω)
    (e : Site.lattice d (8*(d+1)) ≃g Site.lattice d (8*(d+1))) :
    IsFrustrationFree d (ω.pullback e.toEquiv) := by
  intro x y hxy
  rw [AlgebraicState.pullback_evalLocal ω e.toEquiv (pair_relabel e.toEquiv x y),
    relabelMatrix_physicalPairOn]
  exact hF _ _ (e.toHom.map_adj hxy)

private theorem translated_one_expectation (d : ℕ) (ω : AKLTAlgebraicState d) (w : Base d)
    (x : Site d (8*(d+1))) (a : Fin 3) :
    (ω.pullback (Site.translation w).symm.toEquiv).expect
      (cartesianObservable (2*(d+1)) (Site.translate w x) a) =
      ω.expect (cartesianObservable (2*(d+1)) x a) := by
  let e := Site.translation (r:=8*(d+1)) w
  change (ω.pullback e.symm.toEquiv).expect
      (cartesianObservable (2*(d+1)) (e.toEquiv x) a) = _
  rw [AlgebraicState.pullback_expect_cartesian,
    show e.symm.toEquiv (e.toEquiv x)=x from e.symm_apply_apply x]

private theorem translated_pair_expectation (d : ℕ) (ω : AKLTAlgebraicState d) (w : Base d)
    (x y : Site d (8*(d+1))) (a b : Fin 3) :
    (ω.pullback (Site.translation w).symm.toEquiv).expect
      (cartesianPairObservable (2*(d+1)) (Site.translate w x) (Site.translate w y) a b) =
      ω.expect (cartesianPairObservable (2*(d+1)) x y a b) := by
  let e := Site.translation (r:=8*(d+1)) w
  change (ω.pullback e.symm.toEquiv).expect
      (cartesianPairObservable (2*(d+1)) (e.toEquiv x) (e.toEquiv y) a b) = _
  rw [AlgebraicState.pullback_expect_cartesianPair,
    show e.symm.toEquiv (e.toEquiv x)=x from e.symm_apply_apply x,
    show e.symm.toEquiv (e.toEquiv y)=y from e.symm_apply_apply y]

/-- Exact vanishing of every Cartesian one-point spin expectation
in an infinite algebraic frustration-free AKLT state. -/
theorem frustrationFree_infinite_mean_zero (d : ℕ) (ω : AKLTAlgebraicState d)
    (hF : IsFrustrationFree d ω) (x : Site d (8*(d+1))) (a : Fin 3) :
    (ω.expect (cartesianObservable (2*(d+1)) x a)).re=0 := by
  let M := (ω.expect (cartesianObservable (2*(d+1)) x a)).re
  let K := spinScale (2*(d+1))
  have hb (m : ℕ) : |M| ≤ K*(2*(1/2:ℝ)^m) := by
    obtain ⟨N,w,p,q,hp,hq,hm⟩ := translated_pair_has_deep_cube x x m
    let η := ω.pullback (Site.translation w).symm.toEquiv
    have hη := frustrationFree_pullback_iso d ω hF (Site.translation w).symm
    have h := frustrationFree_cube_observable_mean_bound d N m η hη p a (hm p (Or.inl rfl))
    dsimp only at h
    rw [hp,translated_one_expectation] at h
    exact h
  have ht : Tendsto (fun m : ℕ => K*(2*(1/2:ℝ)^m)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num)
      (by norm_num : (1/2:ℝ)<1)).const_mul (2:ℝ) |>.const_mul K
    simpa using h
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto ht (Eventually.of_forall hb)) (abs_nonneg _))

/-- The infinite-state two-point estimate has no finite-volume face
term. The graph-distance threshold is quantitative for every d and
uses the literal physical walk length of a coarse step. -/
theorem frustrationFree_infinite_pair_decay (d n : ℕ) (ω : AKLTAlgebraicState d)
    (hF : IsFrustrationFree d ω) (x y : Site d (8*(d+1))) (a b : Fin 3)
    (hdist : Site.hubStepLength (8*(d+1)) * (2+(d+1)*n) <
      (Site.lattice d (8*(d+1))).dist x y) :
    |(ω.expect (cartesianPairObservable (2*(d+1)) x y a b)).re| ≤
      (spinScale (2*(d+1)))^2 * (8 * (1/2 : ℝ)^n) := by
  let K := spinScale (2*(d+1))
  let C := (ω.expect (cartesianPairObservable (2*(d+1)) x y a b)).re
  have hb (m : ℕ) (hmn : n ≤ m) :
      |C| ≤ K^2*(8*(1/2:ℝ)^n+(2*(1/2:ℝ)^m)^2) := by
    obtain ⟨N,w,p,q,hp,hq,hbox⟩ := translated_pair_has_deep_cube x y m
    let η := ω.pullback (Site.translation w).symm.toEquiv
    have hη := frustrationFree_pullback_iso d ω hF (Site.translation w).symm
    have hd : Site.hubStepLength (8*(d+1)) * (2+(d+1)*n) <
        (Site.lattice d (8*(d+1))).dist (regionIndex (cube d N) (8*(d+1)) p).val
          (regionIndex (cube d N) (8*(d+1)) q).val := by
      rw [hp,hq,Site.dist_translate]
      exact hdist
    have h := frustrationFree_cube_observable_pair_bound d N n m hmn η hη p q a b hbox hd
    dsimp only at h
    rw [hp,hq,translated_pair_expectation] at h
    exact h
  have ht : Tendsto (fun m : ℕ => K^2*(8*(1/2:ℝ)^n+(2*(1/2:ℝ)^m)^2)) atTop
      (𝓝 (K^2*(8*(1/2:ℝ)^n))) := by
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num)
      (by norm_num : (1/2:ℝ)<1)).const_mul (2:ℝ)
    have hh := ((hz.pow 2).const_add (8*(1/2:ℝ)^n)).const_mul (K^2)
    simpa using hh
  exact ge_of_tendsto ht (eventually_atTop.mpr ⟨n,hb⟩)

#print axioms frustrationFree_pullback_iso
#print axioms frustrationFree_infinite_mean_zero
#print axioms frustrationFree_infinite_pair_decay

end AKLT.CoarseRegion
