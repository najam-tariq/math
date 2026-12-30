import NT.QuantumInformation.BellInjection.FinalSiteCoordinates
import NT.QuantumInformation.BellInjection.PhysicalNestedCutBounds
import NT.QuantumInformation.BellInjection.ReservoirWindowRegimes

open Finset Matrix
open scoped Classical BigOperators ComplexOrder Matrix
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d] {n : ℕ} (m : ℕ) [NeZero m] (hdm : d=2*m)
variable {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]

/-- One global evolved density on the actual physical sites and the
input reference, before discarding any site. -/
def finalPhysicalDensity (g t : ℝ) (ψ : ComplexUnitSphere (R×Site d))
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) :
    Matrix (R×(ScramblingSites n→Site d)) (R×(ScramblingSites n→Site d)) ℂ :=
  let v := (pureReservoirOutput d (J := Fin n) m g t (sphereCoordinates _ ψ) *ᵥ
      sphereCoordinates _ ξ) ∘ (referencePhysicalSiteArray d m hdm R).symm
  outer v v

lemma finalPhysicalDensity_normalized (g t : ℝ) (ψ : ComplexUnitSphere (R×Site d))
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) :
    (finalPhysicalDensity d m hdm g t ψ ξ).PosSemidef ∧
      (finalPhysicalDensity d m hdm g t ψ ξ).trace=1 := by
  let W := pureReservoirOutput d (J := Fin n) m g t (sphereCoordinates _ ψ)
  let a := sphereCoordinates (GlobalReservoirBasis d m n) ξ
  let v := (W *ᵥ a) ∘ (referencePhysicalSiteArray d m hdm R).symm
  change (outer v v).PosSemidef ∧ (outer v v).trace=1
  have hW : Wᴴ*W=1 := pureReservoirOutput_gram d (J := Fin n) m g t _ (sphereCoordinates_size _ ψ)
  have hv : euclideanSize v=1 := by
    unfold v
    rw [euclideanSize_comp_equiv,euclideanSize_mulVec_of_gram _ hW]
    exact sphereCoordinates_size _ ξ
  constructor
  · exact Matrix.posSemidef_vecMulVec_self_star v
  · rw [trace_outer_self,hv,Complex.ofReal_one,one_pow]

variable (S : ScramblingLargestCut n)

theorem finalPhysical_largest_referenceMarginal (g t : ℝ) (ψ : ComplexUnitSphere (R×Site d))
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) :
    (referenceSiteMarginal S.1 (finalPhysicalDensity d m hdm g t ψ ξ)).submatrix
      (visibleReferenceSitesEquiv d m hdm S R) (visibleReferenceSitesEquiv d m hdm S R) =
    haarOutputCut (commonReservoirCutOutput d S m g t (sphereCoordinates _ ψ)) ξ := by
  let e := visibleReferenceSitesEquiv d m hdm S R
  let f := hiddenSitesEquiv d m hdm S
  let N := finalPhysicalDensity d m hdm g t ψ ξ
  let W := pureReservoirOutput d (J := Fin n) m g t (sphereCoordinates _ ψ)
  let a := sphereCoordinates (GlobalReservoirBasis d m n) ξ
  let q := cutReferenceOutputEquiv d (R := R) S m
  let E := referenceSiteCutEquiv R S.1 (Site d)
  let G := referencePhysicalSiteArray (n := n) d m hdm R
  have he (x : _) : G (q x)=E ((e.prodCongr f) x) := largestCut_site_layout d m hdm S R x
  have hrow (x : _) : G.symm (E ((e.prodCongr f) x))=q x := by rw [← he,G.symm_apply_apply]
  have hM :
      (N.submatrix E E).submatrix (e.prodCongr f) (e.prodCongr f) =
        outer ((W *ᵥ a) ∘ q) ((W *ᵥ a) ∘ q) := by
    ext x y
    change (W *ᵥ a) (G.symm (E ((e.prodCongr f) x))) *
        star ((W *ᵥ a) (G.symm (E ((e.prodCongr f) y)))) =
      (W *ᵥ a) (q x)*star ((W *ᵥ a) (q y))
    rw [hrow,hrow]
  change (traceOutRight (N.submatrix E E)).submatrix e e =
    haarOutputCut (commonReservoirCutOutput d S m g t (sphereCoordinates _ ψ)) ξ
  rw [← traceOutRight_relabel_prod e f,hM]
  rfl

lemma commonReservoirEntropyOutput_discardReference (g t : ℝ) (ψ : R×Site d→ℂ)
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) :
    haarOutputCut (commonReservoirEntropyOutput d S m g t ψ) ξ =
      discardObservedReference (haarOutputCut (commonReservoirCutOutput d S m g t ψ) ξ) := by
  let w := commonReservoirCutOutput d S m g t ψ *ᵥ sphereCoordinates _ ξ
  unfold commonReservoirEntropyOutput haarOutputCut
  rw [submatrix_rows_mulVec]
  ext ⟨u,σ⟩ ⟨u',σ'⟩
  change (∑ x : (R×ScramblingHiddenHubs S d)×BathBasis (ScramblingHiddenBath S) m,
      w (((x.1.1,u),σ),(x.1.2,x.2))*star (w (((x.1.1,u'),σ'),(x.1.2,x.2)))) =
    ∑ r : R,∑ b : ScramblingHiddenHubs S d×BathBasis (ScramblingHiddenBath S) m,
      w (((r,u),σ),b)*star (w (((r,u'),σ'),b))
  simp only [Fintype.sum_prod_type]

theorem finalPhysical_largest_entropyMarginal (g t : ℝ) (ψ : ComplexUnitSphere (R×Site d))
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) :
    (siteMarginal S.1 (traceOutLeft (finalPhysicalDensity d m hdm g t ψ ξ))).submatrix
      (visibleSitesEquiv d m hdm S) (visibleSitesEquiv d m hdm S) =
    haarOutputCut (commonReservoirEntropyOutput d S m g t (sphereCoordinates _ ψ)) ξ := by
  let N := finalPhysicalDensity d m hdm g t ψ ξ
  let W := commonReservoirCutOutput d S m g t (sphereCoordinates _ ψ)
  let e := visibleSitesEquiv d m hdm S
  let f := visibleReferenceSitesEquiv d m hdm S R
  have h := finalPhysical_largest_referenceMarginal d m hdm S g t ψ ξ
  rw [commonReservoirEntropyOutput_discardReference,← traceOutLeft_referenceSiteMarginal]
  ext ⟨u,b⟩ ⟨u',b'⟩
  change (∑ r : R,(referenceSiteMarginal S.1 N) (r,e (u,b)) (r,e (u',b'))) =
    ∑ r : R,haarOutputCut W ξ ((r,u),b) ((r,u'),b')
  exact Finset.sum_congr rfl (fun r _ =>
    congrArg (fun M => M ((r,u),b) ((r,u'),b')) h)

theorem finalPhysical_largest_uniform_target (ψ : R×Site d→ℂ) :
    (withUniform (CutSitesBasis (Site d) S.1) (referenceMarginal d (outer ψ ψ))).submatrix
      (visibleReferenceSitesEquiv d m hdm S R) (visibleReferenceSitesEquiv d m hdm S R) =
      physicalCutUniform d (O := ScramblingVisibleBath S) (U := ScramblingVisibleHubs S d) m ψ := by
  let e := (Equiv.refl R).prodCongr (visibleSitesEquiv d m hdm S)
  let a := Equiv.prodAssoc R (ScramblingVisibleHubs S d) (BathBasis (ScramblingVisibleBath S) m)
  let σ := referenceMarginal d (outer ψ ψ)
  change (withUniform (CutSitesBasis (Site d) S.1) σ).submatrix
    (a.trans e) (a.trans e) = _
  calc
    _ = ((withUniform (CutSitesBasis (Site d) S.1) σ).submatrix e e).submatrix a a := rfl
    _ = _ := by
      unfold e a physicalCutUniform
      rw [withUniform_relabel_right,withUniform_relabel_prod_assoc]

/-- The largest-cut estimates for the selected reservoir give the
same two budgets on every smaller literal evolved physical cut. -/
theorem finalPhysical_allCut_bounds (g t : ℝ) (ψ : ComplexUnitSphere (R×Site d))
    (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) {ε η : ℝ}
    (hξ : ∀ S : ScramblingLargestCut n,
      dualTraceNorm
        (haarOutputCut (commonReservoirCutOutput d S m g t (sphereCoordinates _ ψ)) ξ-
          physicalCutUniform d (O := ScramblingVisibleBath S) (U := ScramblingVisibleHubs S d)
            m (sphereCoordinates _ ψ))≤ε ∧
      commonFinalEntropyDeficit d S m g t ψ ξ≤η)
    (T : Finset (ScramblingSites n)) (hT : T.card≤n/2) :
    dualTraceNorm (referenceSiteMarginal T (finalPhysicalDensity d m hdm g t ψ ξ)-
      withUniform (CutSitesBasis (Site d) T)
        (referenceMarginal d (outer (sphereCoordinates _ ψ) (sphereCoordinates _ ψ))))≤ε ∧
    (T.card:ℝ)*Real.log (d:ℝ)-
      vonNeumannEntropy (siteMarginal T (traceOutLeft (finalPhysicalDensity d m hdm g t ψ ξ)))≤η := by
  obtain ⟨S,hTS⟩ := final_largestCut_extension T hT
  let N := finalPhysicalDensity d m hdm g t ψ ξ
  let Z := referenceSiteMarginal S.1 N
  let P := siteMarginal S.1 (traceOutLeft N)
  let χ := sphereCoordinates (R×Site d) ψ
  let σ := referenceMarginal d (outer χ χ)
  let e := visibleReferenceSitesEquiv d m hdm S R
  let f := visibleSitesEquiv d m hdm S
  have hN := finalPhysicalDensity_normalized d m hdm g t ψ ξ
  have hP : P.PosSemidef := traceOutRight_posSemidef ((traceOutLeft_posSemidef hN.1).submatrix _)
  have hlarge := hξ S
  have hε' : dualTraceNorm (Z-withUniform (CutSitesBasis (Site d) S.1) σ)≤ε := by
    have h := dualTraceNorm_relabel e (Z-withUniform (CutSitesBasis (Site d) S.1) σ)
    change dualTraceNorm (Z.submatrix e e-(withUniform (CutSitesBasis (Site d) S.1) σ).submatrix e e)=_ at h
    unfold Z σ χ e N at h
    rw [finalPhysical_largest_referenceMarginal,finalPhysical_largest_uniform_target] at h
    exact h.symm.le.trans hlarge.1
  have hη' : (S.1.card:ℝ)*Real.log (d:ℝ)-vonNeumannEntropy P≤η := by
    rw [← vonNeumannEntropy_relabel f hP.isHermitian]
    unfold f P N
    rw [finalPhysical_largest_entropyMarginal,S.2]
    exact hlarge.2
  exact physical_nestedCut_inherits d hTS N hN.1 hN.2 σ hε' hη'

/-- One reservoir simultaneously controls every initial and evolved
physical cut of size at most half the spectator count, not just the
largest cuts used by the probabilistic net argument. -/
def JointAllPhysicalCutBounds (d : ℕ) [NeZero d] (n m : ℕ) [NeZero m]
    {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    (hdm : d=2*m) (γ T : ℝ) (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n)) : Prop :=
  let g := collectiveScale γ n
  let δ := (1+|g| *(n:ℝ))*(scramblingMesh n:ℝ)
  (∀ S : Finset (Fin (n+1)),S.card≤n/2 →
      dualTraceNorm (siteMarginal S (initialPhysicalDensity d m hdm ξ)-
        cutUniformMatrix (CutSitesBasis (Site d) S)) ≤ Real.sqrt (1/(d:ℝ))+((n:ℝ)^2)⁻¹ ∧
      (S.card:ℝ)*Real.log (d:ℝ)-vonNeumannEntropy (siteMarginal S (initialPhysicalDensity d m hdm ξ)) ≤
        Real.log (1+1/(d:ℝ))+((n:ℝ)^2)⁻¹) ∧
    (∀ (S : Finset (ScramblingSites n)) (ψ : ComplexUnitSphere (R×Site d)) (t : ℝ),
      S.card≤n/2 → t∈Set.Icc T (2*T) →
      let P := finalPhysicalDensity d m hdm g t ψ ξ
      dualTraceNorm (referenceSiteMarginal S P-
        withUniform (CutSitesBasis (Site d) S)
          (referenceMarginal d (outer (sphereCoordinates _ ψ) (sphereCoordinates _ ψ)))) ≤
        scramblingTraceBudget d γ T+((n:ℝ)^2)⁻¹+4*δ+uniformCutError d γ T ∧
      (S.card:ℝ)*Real.log (d:ℝ)-vonNeumannEntropy (siteMarginal S (traceOutLeft P)) ≤
        scramblingEntropyBudget d γ T+((n:ℝ)^2)⁻¹+20*(1+(n/2:ℕ)*Real.log (d:ℝ))*δ)

theorem joint_largestCut_to_allPhysical (γ T : ℝ) (ξ : ComplexUnitSphere (GlobalReservoirBasis d m n))
    (h : JointLargestCutBounds d n m (R := R) hdm γ T ξ) :
    JointAllPhysicalCutBounds d n m (R := R) hdm γ T ξ := by
  refine ⟨fun S hs => initialPhysical_allCut_bounds d m hdm ξ h.1 S hs,?_⟩
  intro S ψ t hs ht
  exact finalPhysical_allCut_bounds d m hdm (collectiveScale γ n) t ψ ξ
    (fun U => h.2 U ψ t ht) S hs

theorem exists_joint_scrambling_allPhysical (hn : 8≤n) (heven : Even n) (hR : Fintype.card R=d)
    {γ T : ℝ} (hγ : 0≤γ) (hT : 0≤T) (hsize : (4*γ*T)^2≤(n:ℝ))
    (hbudget : reservoirGridVarianceBudget n d T<1) :
    ∃ ξ, JointAllPhysicalCutBounds d n m (R := R) hdm γ T ξ := by
  obtain ⟨ξ,hξ⟩ := exists_joint_scrambling_reservoir_uniform d m hdm hn heven hR hγ hT hsize hbudget
  exact ⟨ξ,joint_largestCut_to_allPhysical d m hdm γ T ξ hξ⟩

#print axioms finalPhysicalDensity_normalized
#print axioms finalPhysical_largest_referenceMarginal
#print axioms finalPhysical_largest_entropyMarginal
#print axioms finalPhysical_largest_uniform_target
#print axioms finalPhysical_allCut_bounds
#print axioms exists_joint_scrambling_allPhysical

end
end FastScramblers
