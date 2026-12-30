import NT.MathematicalPhysics.Aklt.CoarseGibbsLaw

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace AKLT.CoarseRegion

variable {d : ℕ}

def Incident (U : Finset (Base d)) (v : HubSlots U) (c : Eligible U) : Prop :=
  leftHub U c=v ∨ rightHub U c=v

noncomputable def incidentChains (U : Finset (Base d)) (v : HubSlots U) :
    Finset (Eligible U) := by
  classical
  exact univ.filter (Incident U v)

theorem mem_incidentChains (U : Finset (Base d)) (v : HubSlots U) (c : Eligible U) :
    c∈incidentChains U v ↔ Incident U v c := by
  classical
  simp [incidentChains]

theorem leftHub_ne_rightHub (U : Finset (Base d)) (c : Eligible U) :
    leftHub U c≠rightHub U c := by
  intro h
  exact chain_ends_distinct c.val (congrArg Subtype.val h).symm

noncomputable def otherHub (U : Finset (Base d)) (v : HubSlots U) (c : Eligible U) : HubSlots U :=
  if leftHub U c=v then rightHub U c else leftHub U c

noncomputable def incidentDirection (U : Finset (Base d)) (v : HubSlots U)
    (c : Eligible U) : Bool × Axis d :=
  (if leftHub U c=v then false else true,c.val.2)

theorem incidentDirection_injOn (U : Finset (Base d)) (v : HubSlots U) :
    Set.InjOn (incidentDirection U v) (↑(incidentChains U v) : Set (Eligible U)) := by
  classical
  intro a ha b hb he
  have hia : Incident U v a := (mem_incidentChains U v a).mp ha
  have hib : Incident U v b := (mem_incidentChains U v b).mp hb
  have hi : a.val.2=b.val.2 := congrArg (fun p : Bool × Axis d => p.2) he
  have hs := congrArg Prod.fst he
  apply Subtype.ext
  apply Prod.ext _ hi
  by_cases hL : leftHub U a=v <;> by_cases hR : leftHub U b=v
  · exact congrArg Subtype.val (hL.trans hR.symm)
  · simp [incidentDirection,hL,hR] at hs
  · simp [incidentDirection,hL,hR] at hs
  · have ht := congrArg Subtype.val ((hia.resolve_left hL).trans (hib.resolve_left hR).symm)
    change a.val.1+Site.unit a.val.2=b.val.1+Site.unit b.val.2 at ht
    rw [hi] at ht
    exact add_right_cancel ht

theorem incidentChains_card_le (U : Finset (Base d)) (v : HubSlots U) :
    (incidentChains U v).card ≤ 2*(d+1) := by
  classical
  rw [← card_image_of_injOn (incidentDirection_injOn U v)]
  simpa using (card_le_univ ((incidentChains U v).image (incidentDirection U v)))

/-- A vertex has at most 2(d+1) possible one-edge perturbations, so
the checked scalar influence estimate gives the row bound on this
literal finite family, including at boundary vertices. -/
theorem incident_influence_row (U : Finset (Base d)) (v : HubSlots U) :
    let r := 8*(d+1)
    ∑ _c ∈ incidentChains U v, (2*|coarseCoupling d r|/(1-|coarseCoupling d r|)) ≤ 1/2 := by
  let r := 8*(d+1)
  let η := 2*|coarseCoupling d r|/(1-|coarseCoupling d r|)
  have hη : 0 ≤ η := div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
    (sub_nonneg.mpr (coarseCoupling_lt_one d r).le)
  have hr : (2*((d+1:ℕ):ℝ))*η ≤ 1/2 := by
    apply influence_row_sum (d:=d+1) (r:=r+1) _ (by omega) (coarseCoupling_bound d r)
    have h := power_three_large (r+1)
    dsimp [r] at h ⊢
    omega
  change (∑ c ∈ incidentChains U v, η) ≤ _
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right
    (by exact_mod_cast incidentChains_card_le U v) hη).trans hr

theorem coarseTransferWeight_update_incident (U : Finset (Base d)) (r : ℕ)
    (h : HubDirections U) (v : HubSlots U) (w : Sphere) (c : Eligible U)
    (hc : Incident U v c) :
    coarseTransferWeight U r (Function.update h v w) c =
      biasedFactor (coarseCoupling d r) (h (otherHub U v c)) w := by
  classical
  by_cases hL : leftHub U c=v
  · have hR : rightHub U c≠v := fun he => leftHub_ne_rightHub U c (hL.trans he.symm)
    have hu : Function.update h v w (leftHub U c)=w := by rw [hL,Function.update_self]
    simp only [coarseTransferWeight,biasedFactor,otherHub,if_pos hL,hu,Function.update_of_ne hR]
  · have hR := hc.resolve_left hL
    have hu : Function.update h v w (rightHub U c)=w := by rw [hR,Function.update_self]
    simp only [coarseTransferWeight,biasedFactor,otherHub,if_neg hL,hu,Function.update_of_ne hL]
    rw [show dot (direction (h (leftHub U c))) (direction w) =
        dot (direction w) (direction (h (leftHub U c))) by
      unfold dot
      exact sum_congr rfl (fun i _ => mul_comm _ _)]

theorem coarseTransferWeight_update_disjoint (U : Finset (Base d)) (r : ℕ)
    (h : HubDirections U) (v : HubSlots U) (w : Sphere) (c : Eligible U)
    (hc : ¬Incident U v c) :
    coarseTransferWeight U r (Function.update h v w) c = coarseTransferWeight U r h c := by
  classical
  have hn := not_or.mp hc
  simp [coarseTransferWeight,Function.update_of_ne hn.1,Function.update_of_ne hn.2]

noncomputable def oneHubWeight (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (v : HubSlots U) (w : Sphere) : ℝ :=
  ∏ c ∈ incidentChains U v, biasedFactor (coarseCoupling d r) (h (otherHub U v c)) w

noncomputable def nonincidentChains (U : Finset (Base d)) (v : HubSlots U) :
    Finset (Eligible U) := by
  classical
  exact univ.filter (fun c => ¬Incident U v c)

/-- For an interior hub the boundary weight and all nonincident
coarse bonds are constant in its coordinate. The remaining factor
is the product of exactly the one-hub incident edge weights. -/
theorem coarse_density_oneHub_factor (U : Finset (Base d)) (r : ℕ) (B : HubDirections U → ℝ)
    (hB : ∀ h h', (∀ v : HubSlots U, BoundaryHub U (regionIndex U r (Sum.inl v)) → h v=h' v) →
      B h=B h') (h : HubDirections U) (v : HubSlots U)
    (hv : ¬BoundaryHub U (regionIndex U r (Sum.inl v))) (w : Sphere) :
    B (Function.update h v w) * (∏ c : Eligible U,
      coarseTransferWeight U r (Function.update h v w) c) =
      (B h*∏ c ∈ nonincidentChains U v,
        coarseTransferWeight U r h c)*oneHubWeight U r h v w := by
  classical
  have hB' : B (Function.update h v w)=B h := by
    apply hB
    intro a ha
    have hne : a≠v := fun he => hv (he ▸ ha)
    exact Function.update_of_ne hne _ _
  rw [hB',← prod_filter_mul_prod_filter_not univ (Incident U v)]
  have hI : (∏ c ∈ univ.filter (Incident U v),
      coarseTransferWeight U r (Function.update h v w) c) = oneHubWeight U r h v w :=
    prod_congr rfl (fun c hc => coarseTransferWeight_update_incident U r h v w c (mem_filter.mp hc).2)
  have hN : (∏ c ∈ univ.filter (fun c => ¬Incident U v c),
      coarseTransferWeight U r (Function.update h v w) c) =
      ∏ c ∈ univ.filter (fun c => ¬Incident U v c), coarseTransferWeight U r h c :=
    prod_congr rfl (fun c hc => coarseTransferWeight_update_disjoint U r h v w c (mem_filter.mp hc).2)
  rw [hI,hN,nonincidentChains]
  ring

theorem oneHubWeight_continuous (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (v : HubSlots U) : Continuous (oneHubWeight U r h v) := by
  unfold oneHubWeight
  apply continuous_finset_prod
  intro c _
  unfold biasedFactor
  apply continuous_const.add
  apply continuous_const.mul
  unfold dot
  exact continuous_finset_sum _ (fun i _ => (continuous_direction i).mul continuous_const)

theorem oneHubWeight_lower (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (v : HubSlots U) (w : Sphere) :
    (1-|coarseCoupling d r|)^(incidentChains U v).card ≤ oneHubWeight U r h v w := by
  unfold oneHubWeight
  have h := prod_le_prod (s:=incidentChains U v) (f:=fun _ => (1-|coarseCoupling d r|))
    (g:=fun c => biasedFactor (coarseCoupling d r) (h (otherHub U v c)) w)
    (fun _ _ => sub_nonneg.mpr (coarseCoupling_lt_one d r).le)
    (fun _ _ => biasedFactor_lower _ _ _)
  simpa only [prod_const] using h

/-- The normalized one-site Gibbs kernel for a fixed exterior
configuration. It is well defined even for exterior slices on
which the original global boundary weight vanishes. -/
noncomputable def oneHubLaw (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (v : HubSlots U) : Measure Sphere :=
  sphereUniform.withDensity (fun w =>
    ENNReal.ofReal (oneHubWeight U r h v w / ∫ x, oneHubWeight U r h v x ∂sphereUniform))

theorem oneHubLaw_probability (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (v : HubSlots U) : IsProbabilityMeasure (oneHubLaw U r h v) := by
  let f := oneHubWeight U r h v
  let Z := ∫ x, f x ∂sphereUniform
  have hi : Integrable f sphereUniform :=
    sphere_integrable_continuous (oneHubWeight_continuous U r h v)
  have hm : 0<(1-|coarseCoupling d r|)^(incidentChains U v).card :=
    pow_pos (sub_pos.mpr (coarseCoupling_lt_one d r)) _
  have hZ : 0<Z := hm.trans_le (by
    simpa using (integral_mono (integrable_const ((1-|coarseCoupling d r|)^(incidentChains U v).card))
      hi (oneHubWeight_lower U r h v)))
  have hnon (w : Sphere) : 0≤f w/Z := div_nonneg
    (hm.le.trans (oneHubWeight_lower U r h v w)) hZ.le
  constructor
  unfold oneHubLaw
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change (∫⁻ w, ENNReal.ofReal (f w/Z) ∂sphereUniform)=1
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const Z) (ae_of_all _ hnon)]
  have he : (∫ w, f w/Z ∂sphereUniform)=Z/Z := by
    simp_rw [div_eq_mul_inv,integral_mul_const,Z]
  rw [he,div_self hZ.ne',ENNReal.ofReal_one]

#print axioms incidentChains_card_le
#print axioms incident_influence_row
#print axioms coarse_density_oneHub_factor
#print axioms oneHubLaw_probability

end AKLT.CoarseRegion
