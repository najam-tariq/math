import NT.MathematicalPhysics.Aklt.RegionProductCoordinates

open Finset Set Complex MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace AKLT.CoarseRegion

open FiniteTensor ManySite Site

variable {d r : ℕ}

theorem continuous_sphereChainWeight (U : Finset (Base d)) (r : ℕ) (c : ChainKey d) :
    Continuous (fun n : Directions (Region U r) => sphereChainWeight U r n c) := by
  classical
  unfold sphereChainWeight
  apply continuous_finset_prod
  intro e _
  apply Continuous.div_const
  apply continuous_const.add
  unfold dot
  apply continuous_finset_sum
  intro i _
  unfold staggeredSphereDirection
  exact (continuous_const.mul ((continuous_direction i).comp (continuous_apply e.lo))).mul
    (continuous_const.mul ((continuous_direction i).comp (continuous_apply e.hi)))

theorem sphereChainWeight_bounds (U : Finset (Base d)) (r : ℕ)
    (n : Directions (Region U r)) (c : ChainKey d) :
    0 ≤ sphereChainWeight U r n c ∧ sphereChainWeight U r n c≤1 := by
  classical
  let E := (internalBonds U r).filter (fun e => bondChain U e=some c)
  let f (e : Bond (Region U r)) :=
    (1+dot (staggeredSphereDirection U r n e.lo) (staggeredSphereDirection U r n e.hi))/2
  have hb (e : Bond (Region U r)) (he : e∈E) : 0 ≤ f e ∧ f e≤1 := by
    have hsign := regionSign_bond U e (mem_filter.mp he).1
    have hdot : dot (staggeredSphereDirection U r n e.lo) (staggeredSphereDirection U r n e.hi) =
        -dot (direction (n e.lo)) (direction (n e.hi)) := by
      unfold dot staggeredSphereDirection
      calc
        _ = ∑ i, (regionSign U r e.lo*regionSign U r e.hi)*
            (direction (n e.lo) i*direction (n e.hi) i) :=
          sum_congr rfl (fun _ _ => by ring)
        _ = _ := by rw [←mul_sum,hsign,neg_one_mul]
    have hb := abs_le.mp (dot_bound_unit (direction_unit (n e.lo)) (direction_unit (n e.hi)))
    dsimp only [f]
    rw [hdot]
    exact ⟨by linarith only [hb.2],by linarith only [hb.1]⟩
  refine ⟨prod_nonneg (fun e he => (hb e he).1),?_⟩
  change (∏ e ∈ E, f e)≤1
  simpa only [prod_const_one] using prod_le_prod (g:=fun _ => (1:ℝ))
    (fun e he => (hb e he).1) (fun e he => (hb e he).2)

theorem sphereChainWeight_only_chain (U : Finset (Base d)) (r : ℕ) (c : ChainKey d)
    (n m : Directions (Region U r)) (h : ∀ v, OnChain c v.val → n v=m v) :
    sphereChainWeight U r n c=sphereChainWeight U r m c := by
  rw [←sphereChainWeight_eq U r n c,←sphereChainWeight_eq U r m c]
  apply pointwiseChainWeight_local U r c
  intro v hv
  rw [h v hv]

private noncomputable def baseDirection : Sphere :=
  ⟨WithLp.toLp 2 ![(1:ℝ),0,0],by
    rw [Metric.mem_sphere,dist_zero_right,EuclideanSpace.norm_eq,Fin.sum_univ_three]
    change Real.sqrt (‖(1:ℝ)‖^2+‖(0:ℝ)‖^2+‖(0:ℝ)‖^2)=1
    norm_num⟩

noncomputable def fillChain (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (b : ChainDirections d r) : InteriorDirections U r := by
  classical
  exact Function.update (fun _ _ => baseDirection) c b

noncomputable def chainAt (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (c : Eligible U) (b : ChainDirections d r) : ℝ :=
  sphereChainWeight U r (pasteDirections U r (h,fillChain U r c b)) c.val

theorem measurable_chainAt (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (c : Eligible U) : Measurable (chainAt U r h c) := by
  classical
  have hf : Measurable (fillChain U r c) := by
    apply measurable_pi_lambda
    intro a
    by_cases he : a=c
    · subst a
      simpa only [fillChain,Function.update_self] using (measurable_id :
        Measurable (id : ChainDirections d r → ChainDirections d r))
    · simpa only [fillChain,Function.update_of_ne he] using (measurable_const :
        Measurable (fun _ : ChainDirections d r => (fun _ : ChainSlots d r => baseDirection)))
  exact (continuous_sphereChainWeight U r c.val).measurable.comp
    ((pasteDirections_preserving U r).measurable.comp ((measurable_const : Measurable (fun _ : ChainDirections d r => h)).prodMk hf))

theorem chainAt_integrable (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (c : Eligible U) : Integrable (chainAt U r h c) (sphereProduct (ChainSlots d r)) := by
  apply Integrable.of_bound (measurable_chainAt U r h c).aestronglyMeasurable 1
  refine ae_of_all _ (fun b => ?_)
  obtain ⟨hn,hp⟩ := sphereChainWeight_bounds U r (pasteDirections U r (h,fillChain U r c b)) c.val
  change ‖sphereChainWeight U r (pasteDirections U r (h,fillChain U r c b)) c.val‖ ≤ 1
  rwa [Real.norm_of_nonneg hn]

noncomputable def integratedChain (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (c : Eligible U) : ℝ :=
  ∫ b : ChainDirections d r, chainAt U r h c b ∂sphereProduct (ChainSlots d r)

theorem measurable_integratedChain (U : Finset (Base d)) (r : ℕ) (c : Eligible U) :
    Measurable (fun h : HubDirections U => integratedChain U r h c) := by
  classical
  have hf : Measurable (fillChain U r c) := by
    apply measurable_pi_lambda
    intro a
    by_cases he : a=c
    · subst a
      simpa only [fillChain,Function.update_self] using (measurable_id :
        Measurable (id : ChainDirections d r → ChainDirections d r))
    · simpa only [fillChain,Function.update_of_ne he] using (measurable_const :
        Measurable (fun _ : ChainDirections d r => (fun _ : ChainSlots d r => baseDirection)))
  have hjoint : Measurable (fun p : HubDirections U × ChainDirections d r =>
      chainAt U r p.1 c p.2) :=
    (continuous_sphereChainWeight U r c.val).measurable.comp
      ((pasteDirections_preserving U r).measurable.comp (measurable_fst.prodMk
        (hf.comp measurable_snd)))
  exact (hjoint.stronglyMeasurable.integral_prod_right'
    (ν:=sphereProduct (ChainSlots d r))).measurable

theorem chainFactor_split (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (b : InteriorDirections U r) (c : Eligible U) :
    sphereChainWeight U r (pasteDirections U r (h,b)) c.val=chainAt U r h c (b c) := by
  classical
  apply sphereChainWeight_only_chain
  intro v hv
  obtain ⟨q,rfl⟩ := (regionIndex U r).surjective v
  rcases q with a|⟨c',i⟩
  · simp
  · rw [pasteDirections_node,pasteDirections_node]
    obtain ⟨k,s,a⟩ := i
    have he : c'=c := by
      change OnChain c.val (node c'.val.1 c'.val.2 k s a) at hv
      rcases hv with he|he|he
      · exact Subtype.ext (Option.some.inj he)
      · cases he
      · cases he
    subst c'
    simp [fillChain]

theorem paste_boundary_only_hubs (U : Finset (Base d)) (r : ℕ)
    (h : HubDirections U) (b b' : InteriorDirections U r) (v : Region U r)
    (hv : BoundaryHub U v) :
    pasteDirections U r (h,b) v=pasteDirections U r (h,b') v := by
  obtain ⟨x,hx,_⟩ := hv
  have hm : x∈U := (hub_mem_region U x).mp (hx ▸ v.property)
  let a : HubSlots U := ⟨x,hm⟩
  have he : v=regionIndex U r (Sum.inl a) := Subtype.ext hx
  rw [he,pasteDirections_hub,pasteDirections_hub]

set_option maxHeartbeats 900000 in
/-- Integrating out every chain interior gives the actual hub
marginal of the finite quantum Born law. The interaction for each
coarse bond is the integral of its own complete chain; no
independence of the interacting quantum law has been assumed. -/
theorem region_hubCoherentLaw (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hk : finiteHamiltonian (internalBonds U r) (2*(d+1)) *ᵥ ψ=0) :
    ∃ B : HubDirections U → ℝ, Measurable B ∧ (∀ h, 0 ≤ B h) ∧
      (∀ h h', (∀ v : HubSlots U, BoundaryHub U (regionIndex U r (Sum.inl v)) → h v=h' v) →
        B h=B h') ∧
      Measure.map (readHubs U r) (finiteCoherentLaw (occupationCoeff ψ)) =
        (hubSphereLaw U).withDensity
          (fun h => ENNReal.ofReal (B h*∏ c : Eligible U, integratedChain U r h c)) := by
  classical
  obtain ⟨D,hD,hDpos,hdep,hLaw⟩ := region_finiteCoherentLaw_chains U r ψ hψ hs hk
  let b₀ : InteriorDirections U r := fun _ _ => baseDirection
  let B (h : HubDirections U) := D (pasteDirections U r (h,b₀))
  have hB : Measurable B :=
    hD.comp ((pasteDirections_preserving U r).measurable.comp ((measurable_id : Measurable (id : HubDirections U → HubDirections U)).prodMk measurable_const))
  refine ⟨B,hB,fun h => hDpos _,?_,?_⟩
  · intro h h' he
    apply hdep
    intro v hv
    have hv' := hv
    obtain ⟨x,hx,_⟩ := hv
    let u : HubSlots U := ⟨x,(hub_mem_region U x).mp (hx ▸ v.property)⟩
    have hu : v=regionIndex U r (Sum.inl u) := Subtype.ext hx
    have hbu : BoundaryHub U (regionIndex U r (Sum.inl u)) := hu ▸ hv'
    rw [hu,pasteDirections_hub,pasteDirections_hub]
    exact he u hbu
  · ext s hS
    rw [Measure.map_apply (measurable_readHubs U r) hS,hLaw,
      withDensity_apply _ ((measurable_readHubs U r) hS),withDensity_apply _ hS,
      ← lintegral_indicator ((measurable_readHubs U r) hS),←lintegral_indicator hS]
    let F (n : Directions (Region U r)) :=
      (readHubs U r ⁻¹' s).indicator
        (fun n => ENNReal.ofReal (D n*∏ c ∈ eligibleChains U, sphereChainWeight U r n c)) n
    have hF : Measurable F :=
      ((hD.mul (Finset.measurable_prod _ (fun c _ =>
          (continuous_sphereChainWeight U r c).measurable))).ennreal_ofReal).indicator
        ((measurable_readHubs U r) hS)
    change (∫⁻ n, F n ∂sphereProduct (Region U r)) = _
    rw [← (pasteDirections_preserving U r).lintegral_comp hF]
    let G (x : HubDirections U × InteriorDirections U r) := F (pasteDirections U r x)
    change (∫⁻ x, G x ∂(hubSphereLaw U).prod (interiorSphereLaw U r)) = _
    rw [lintegral_prod G (hF.comp (pasteDirections_preserving U r).measurable).aemeasurable]
    apply lintegral_congr
    intro h
    by_cases hh : h∈s
    · rw [Set.indicator_of_mem hh]
      have hrow (b : InteriorDirections U r) : F (pasteDirections U r (h,b)) =
          ENNReal.ofReal (B h*∏ c : Eligible U, chainAt U r h c (b c)) := by
        have hmem : pasteDirections U r (h,b) ∈ readHubs U r ⁻¹' s := by
          change readHubs U r (pasteDirections U r (h,b))∈s
          rwa [readHubs_pasteDirections]
        dsimp only [F]
        rw [Set.indicator_of_mem hmem]
        have hD' : D (pasteDirections U r (h,b))=B h :=
          hdep _ _ (fun v hv => paste_boundary_only_hubs U r h b b₀ v hv)
        rw [hD']
        congr 1
        rw [← Finset.prod_attach,Finset.attach_eq_univ]
        congr 1
        exact prod_congr rfl (fun c _ => chainFactor_split U r h b c)
      change (∫⁻ b : InteriorDirections U r, F (pasteDirections U r (h,b)) ∂interiorSphereLaw U r) = _
      simp_rw [hrow]
      have hi : Integrable (fun b : InteriorDirections U r =>
          ∏ c : Eligible U, chainAt U r h c (b c)) (interiorSphereLaw U r) := by
        apply Integrable.of_bound
          (Finset.measurable_prod _ (fun c _ => (measurable_chainAt U r h c).comp
            (measurable_pi_apply c))).aestronglyMeasurable 1
        refine ae_of_all _ (fun b => ?_)
        have hb (c : Eligible U) : 0 ≤ chainAt U r h c (b c) ∧ chainAt U r h c (b c)≤1 :=
          sphereChainWeight_bounds U r (pasteDirections U r (h,fillChain U r c (b c))) c.val
        change ‖∏ c : Eligible U, chainAt U r h c (b c)‖ ≤ 1
        rw [Real.norm_of_nonneg (prod_nonneg (fun c _ => (hb c).1))]
        simpa only [prod_const_one] using
          prod_le_prod (g:=fun _ => (1:ℝ)) (fun c _ => (hb c).1) (fun c _ => (hb c).2)
      have hnon : ∀ᵐ b ∂interiorSphereLaw U r, 0 ≤ B h *
          ∏ c : Eligible U, chainAt U r h c (b c) :=
        ae_of_all _ (fun b => mul_nonneg (hDpos _)
          (prod_nonneg (fun c _ => (sphereChainWeight_bounds U r
            (pasteDirections U r (h,fillChain U r c (b c))) c.val).1)))
      rw [←ofReal_integral_eq_lintegral_ofReal (hi.const_mul (B h)) hnon]
      congr 1
      calc
        _ = B h*∫ b : InteriorDirections U r,
            (∏ c : Eligible U, chainAt U r h c (b c)) ∂interiorSphereLaw U r :=
          integral_const_mul _ _
        _ = _ := by
          congr 1
          exact integral_fintype_prod_eq_prod (μ:=fun _ => sphereProduct (ChainSlots d r))
            (chainAt U r h)
    · rw [Set.indicator_of_notMem hh]
      have hrow (b : InteriorDirections U r) : F (pasteDirections U r (h,b))=0 := by
        apply Set.indicator_of_notMem
        change readHubs U r (pasteDirections U r (h,b))∉s
        rwa [readHubs_pasteDirections]
      change (∫⁻ b : InteriorDirections U r, F (pasteDirections U r (h,b)) ∂interiorSphereLaw U r) = _
      simp_rw [hrow,lintegral_zero]

theorem region_hubCoherentLaw_probability (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (hs : LocalSymmetry ψ)
    (hu : (∑ w, normSq (ψ w))=1) :
    IsProbabilityMeasure (Measure.map (readHubs U r) (finiteCoherentLaw (occupationCoeff ψ))) := by
  letI := finiteCoherentLaw_probability ψ hs hu
  constructor
  rw [Measure.map_apply (measurable_readHubs U r) MeasurableSet.univ,preimage_univ,measure_univ]

#print axioms chainFactor_split
#print axioms measurable_integratedChain
#print axioms region_hubCoherentLaw
#print axioms region_hubCoherentLaw_probability

end AKLT.CoarseRegion
