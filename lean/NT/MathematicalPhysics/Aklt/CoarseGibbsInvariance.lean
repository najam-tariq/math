import NT.MathematicalPhysics.Aklt.CoarseDisagreementStep
import NT.MathematicalPhysics.Aklt.SiteCoordinates
import NT.MathematicalPhysics.Aklt.GibbsResampling

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Matrix

namespace AKLT.CoarseRegion

open FiniteTensor

variable {d : ℕ}

noncomputable def coarseBoundaryDensity (U : Finset (Base d)) (r : ℕ)
    (B : HubDirections U → ℝ) (h : HubDirections U) : ℝ≥0∞ :=
  ENNReal.ofReal (B h * ∏ c : Eligible U, coarseTransferWeight U r h c)

noncomputable def coarseBoundaryLaw (U : Finset (Base d)) (r : ℕ)
    (B : HubDirections U → ℝ) : Measure (HubDirections U) :=
  (hubSphereLaw U).withDensity (coarseBoundaryDensity U r B)

theorem coarseTransferWeight_continuous (U : Finset (Base d)) (r : ℕ) (c : Eligible U) :
    Continuous (fun h : HubDirections U => coarseTransferWeight U r h c) := by
  unfold coarseTransferWeight
  apply continuous_const.add
  apply continuous_const.mul
  unfold dot
  exact continuous_finset_sum _ (fun i _ =>
    ((continuous_direction i).comp (continuous_apply (leftHub U c))).mul
      ((continuous_direction i).comp (continuous_apply (rightHub U c))))

theorem coarseTransferWeight_nonneg (U : Finset (Base d)) (r : ℕ)
    (h : HubDirections U) (c : Eligible U) :
    0 ≤ coarseTransferWeight U r h c :=
  (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))).trans (coarseTransferWeight_lower U r h c)

theorem coarseBoundaryDensity_measurable (U : Finset (Base d)) (r : ℕ)
    (B : HubDirections U → ℝ) (hB : Measurable B) :
    Measurable (coarseBoundaryDensity U r B) :=
  (hB.mul (Finset.measurable_prod _ (fun c _ => (coarseTransferWeight_continuous U r c).measurable))).ennreal_ofReal

private theorem otherHub_away (U : Finset (Base d)) (v : HubSlots U) (c : Eligible U) :
    otherHub U v c ≠ v := by
  classical
  unfold otherHub
  split_ifs with h
  · exact fun he => leftHub_ne_rightHub U c (h.trans he.symm)
  · exact h

private theorem oneHubWeight_join_eq (U : Finset (Base d)) (r : ℕ) (v : HubSlots U)
    (a : SiteCoordinates.Exterior (S:=Sphere) v) (w z : Sphere) :
    oneHubWeight U r ((SiteCoordinates.split v).symm (a,w)) v =
      oneHubWeight U r ((SiteCoordinates.split v).symm (a,z)) v := by
  funext u
  apply prod_congr rfl
  intro c _
  rw [SiteCoordinates.join_away _ _ _ _ (otherHub_away U v c),
    SiteCoordinates.join_away _ _ _ _ (otherHub_away U v c)]

private noncomputable def heatBathReferenceSpin : Sphere :=
  ⟨WithLp.toLp 2 ![(1:ℝ),0,0],by
    rw [Metric.mem_sphere,dist_zero_right,EuclideanSpace.norm_eq,Fin.sum_univ_three]
    change Real.sqrt (‖(1:ℝ)‖^2+‖(0:ℝ)‖^2+‖(0:ℝ)‖^2)=1
    norm_num⟩

private noncomputable def exteriorDensity (U : Finset (Base d)) (r : ℕ) (v : HubSlots U) :
    Coupling.DensityFamily (Ω:=SiteCoordinates.Exterior (S:=Sphere) v) sphereUniform := by
  let e : HubDirections U ≃ᵐ (SiteCoordinates.Exterior (S:=Sphere) v × Sphere) :=
    SiteCoordinates.split v
  let q (a : SiteCoordinates.Exterior (S:=Sphere) v) : HubDirections U :=
    e.symm (a,heatBathReferenceSpin)
  have hq : Measurable q := e.symm.measurable.comp measurable_prodMk_right
  exact Coupling.DensityFamily.precompose (oneHubDensity U r v) hq

/-- Exact Gibbs invariance for any nonnegative measurable weight which is
constant under replacement at the updated hub. This also covers weights
tilted at an additional marked hub, whenever the update is away from it. -/
theorem singleHubUpdate_preserves_coarseLaw (U : Finset (Base d)) (r : ℕ)
    (v : HubSlots U) (B : HubDirections U → ℝ) (hB : Measurable B)
    (hBnonneg : ∀ h, 0≤B h) (hconst : ∀ h w, B (siteReplace U v h w)=B h) :
    singleHubUpdate U r v ∘ₘ coarseBoundaryLaw U r B = coarseBoundaryLaw U r B := by
  classical
  let e : HubDirections U ≃ᵐ (SiteCoordinates.Exterior (S:=Sphere) v × Sphere) :=
    SiteCoordinates.split v
  let μ := Measure.pi (fun _ : {a : HubSlots U // a ≠ v} => sphereUniform)
  let g₀ (a : SiteCoordinates.Exterior (S:=Sphere) v) := e.symm (a,heatBathReferenceSpin)
  let F a := oneHubWeight U r (g₀ a) v
  let Z a := ∫ u, F a u ∂sphereUniform
  let C a := B (g₀ a) * ∏ c ∈ nonincidentChains U v, coarseTransferWeight U r (g₀ a) c
  have hZ (a) : 0 < Z a := oneHubWeight_integral_pos U r (g₀ a) v
  have hC (a) : 0 ≤ C a :=
    mul_nonneg (hBnonneg _) (prod_nonneg (fun c _ => coarseTransferWeight_nonneg U r _ c))
  have he : MeasurePreserving e.symm (μ.prod sphereUniform) (hubSphereLaw U) :=
    (SiteCoordinates.split_preserving sphereUniform v).symm e
  have hreplace (a : SiteCoordinates.Exterior (S:=Sphere) v) (w z : Sphere) :
      siteReplace U v (e.symm (a,w)) z = e.symm (a,z) :=
    SiteCoordinates.join_update v a w z
  have hc (a : SiteCoordinates.Exterior (S:=Sphere) v) (w : Sphere) :
      coarseBoundaryDensity U r B (e.symm (a,w)) = ENNReal.ofReal (C a * F a w) := by
    -- The factorization with unit external weight requires no geometric
    -- assumption; split the product directly at this chosen update.
    have hweight :
        (∏ c : Eligible U, coarseTransferWeight U r (e.symm (a,w)) c) =
          (∏ c ∈ nonincidentChains U v,coarseTransferWeight U r (g₀ a) c)*F a w := by
      rw [← hreplace a heatBathReferenceSpin w,← prod_filter_mul_prod_filter_not univ (Incident U v)]
      have hI : (∏ c ∈ univ.filter (Incident U v),
          coarseTransferWeight U r (siteReplace U v (g₀ a) w) c) = F a w :=
        prod_congr rfl (fun c hm => coarseTransferWeight_update_incident U r (g₀ a) v w c (mem_filter.mp hm).2)
      have hN : (∏ c ∈ univ.filter (fun c => ¬Incident U v c),
          coarseTransferWeight U r (siteReplace U v (g₀ a) w) c) =
          ∏ c ∈ nonincidentChains U v, coarseTransferWeight U r (g₀ a) c :=
        prod_congr rfl (fun c hm => coarseTransferWeight_update_disjoint U r (g₀ a) v w c (mem_filter.mp hm).2)
      rw [hI,hN,mul_comm]
    unfold coarseBoundaryDensity
    rw [hweight,show B (e.symm (a,w)) = B (g₀ a) from (congrArg B (hreplace a heatBathReferenceSpin w)).symm.trans
      (hconst (g₀ a) w)]
    congr 1
    simp only [C,mul_assoc]
  unfold coarseBoundaryLaw
  refine Coupling.resampling_preserves_density μ sphereUniform _ e he _
    (coarseBoundaryDensity_measurable U r B hB) (fun a => ENNReal.ofReal (C a * Z a))
    (exteriorDensity U r v) ?_ _ ?_
  · intro a w
    rw [hc a w]
    change ENNReal.ofReal (C a * F a w) = ENNReal.ofReal (C a * Z a) * ENNReal.ofReal (F a w/Z a)
    rw [←ENNReal.ofReal_mul (mul_nonneg (hC a) (hZ a).le)]
    congr 1
    change C a * F a w = (C a * Z a) * (F a w/Z a)
    calc
      _ = C a * (F a w/Z a * Z a) := by rw [div_mul_cancel₀ _ (hZ a).ne']
      _ = _ := by ac_rfl
  · intro a w
    rw [singleHubUpdate_apply,oneHubUpdate]
    have hLaw : oneHubLaw U r (e.symm (a,w)) v = oneHubLaw U r (g₀ a) v := by
      unfold oneHubLaw
      rw [oneHubWeight_join_eq U r v a w heatBathReferenceSpin]
    rw [hLaw]
    change Measure.map (siteReplace U v (e.symm (a,w))) (oneHubLaw U r (g₀ a) v) =
      Measure.map (fun z => e.symm (a,z)) (oneHubLaw U r (g₀ a) v)
    exact congrArg (fun k => Measure.map k (oneHubLaw U r (g₀ a) v)) (funext (hreplace a w))

theorem singleHubUpdate_preserves_boundaryLaw (U : Finset (Base d)) (r : ℕ)
    (v : HubSlots U) (hv : ¬BoundaryHub U (regionIndex U r (Sum.inl v)))
    (B : HubDirections U → ℝ) (hB : Measurable B) (hBnonneg : ∀ h, 0≤B h)
    (hdep : ∀ h h', (∀ a : HubSlots U, BoundaryHub U (regionIndex U r (Sum.inl a)) →
      h a=h' a) → B h=B h') :
    singleHubUpdate U r v ∘ₘ coarseBoundaryLaw U r B = coarseBoundaryLaw U r B := by
  apply singleHubUpdate_preserves_coarseLaw U r v B hB hBnonneg
  intro h w
  apply hdep
  intro a ha
  exact siteReplace_away U v a h w (fun he => hv (he ▸ ha))

/-- Invariance of the original staggered hub marginal from the finite
AKLT tensor, at every interior hub. -/
theorem region_actual_hub_update_invariant (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hk : finiteHamiltonian (internalBonds U r) (2*(d+1)) *ᵥ ψ=0)
    (v : HubSlots U) (hv : ¬BoundaryHub U (regionIndex U r (Sum.inl v))) :
    let ρ := Measure.map (staggerHubs U r ∘ readHubs U r) (finiteCoherentLaw (occupationCoeff ψ))
    singleHubUpdate U r v ∘ₘ ρ = ρ := by
  obtain ⟨B,hB,hBnonneg,hdep,hρ⟩ := region_staggered_hub_gibbs U r ψ hψ hs hk
  dsimp only
  rw [hρ]
  exact singleHubUpdate_preserves_boundaryLaw U r v hv B hB hBnonneg hdep

#print axioms singleHubUpdate_preserves_coarseLaw
#print axioms singleHubUpdate_preserves_boundaryLaw
#print axioms region_actual_hub_update_invariant

end AKLT.CoarseRegion
