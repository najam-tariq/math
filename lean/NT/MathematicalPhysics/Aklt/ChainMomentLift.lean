import NT.MathematicalPhysics.Aklt.ChainConditional

open Finset MeasureTheory Set
open scoped BigOperators ENNReal Matrix

namespace AKLT.CoarseRegion

open FiniteTensor

variable {d : ℕ}

noncomputable def readChain (U : Finset (Base d)) (r : ℕ) (c : Eligible U) (n : Directions (Region U r)) :
    ChainDirections d r := fun i => n (regionIndex U r (Sum.inr (c,i)))

theorem measurable_readChain (U : Finset (Base d)) (r : ℕ) (c : Eligible U) :
    Measurable (readChain U r c) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (regionIndex U r (Sum.inr (c,i))))

@[simp] theorem readChain_paste (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (h : HubDirections U) (b : InteriorDirections U r) :
    readChain U r c (pasteDirections U r (h,b)) = b c := by
  funext i
  exact pasteDirections_node U r (h,b) c i

def UnitObservable.piProduct {X I : Type*} [MeasurableSpace X] [Fintype I]
    (f : I → UnitObservable X) : UnitObservable X where
  f x := ∏ i, (f i).f x
  measurable_f := Finset.measurable_prod _ (fun i _ => (f i).measurable_f)
  nonneg x := prod_nonneg (fun i _ => (f i).nonneg x)
  le_one x := prod_le_one (fun i _ => (f i).nonneg x) (fun i _ => (f i).le_one x)

private theorem chainAt_le_one (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (c : Eligible U) (b : ChainDirections d r) : chainAt U r h c b ≤ 1 :=
  (sphereChainWeight_bounds U r (pasteDirections U r (h,fillChain U r c b)) c.val).2

/-- Integrating a product of independent chain factors with a test on
each literal chain gives the product of the individual chain moments. -/
theorem product_chainMoment (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (F : Eligible U → UnitObservable (ChainDirections d r)) :
    (∫⁻ b : InteriorDirections U r, ENNReal.ofReal
      (∏ c : Eligible U, chainAt U r h c (b c) * (F c).f (b c)) ∂interiorSphereLaw U r) =
      ENNReal.ofReal (∏ c : Eligible U, chainMoment U r c (F c) h) := by
  let G (c : Eligible U) (x : ChainDirections d r) := chainAt U r h c x * (F c).f x
  let J (b : InteriorDirections U r) := ∏ c : Eligible U, G c (b c)
  have hGnonneg (c x) : 0 ≤ G c x :=
    mul_nonneg (chainAt_nonneg U r h c x) ((F c).nonneg x)
  have hGle (c x) : G c x ≤ 1 :=
    mul_le_one₀ (chainAt_le_one U r h c x) ((F c).nonneg x) ((F c).le_one x)
  have hJ : Measurable J :=
    Finset.measurable_prod _ (fun c _ =>
      (((measurable_chainAt U r h c).mul (F c).measurable_f).comp (measurable_pi_apply c)))
  have hJnonneg (b) : 0≤J b := prod_nonneg (fun c _ => hGnonneg c (b c))
  have hJint : Integrable J (interiorSphereLaw U r) :=
    Integrable.of_bound hJ.aestronglyMeasurable 1 (ae_of_all _ (fun b => by
      rw [Real.norm_of_nonneg (hJnonneg b)]
      exact prod_le_one (fun c _ => hGnonneg c (b c)) (fun c _ => hGle c (b c))))
  change (∫⁻ b, ENNReal.ofReal (J b) ∂interiorSphereLaw U r) = _
  rw [←ofReal_integral_eq_lintegral_ofReal hJint (ae_of_all _ hJnonneg)]
  exact congrArg ENNReal.ofReal (integral_fintype_prod_eq_prod G
    (μ:=fun _ => sphereProduct (ChainSlots d r)))

def UnitObservable.const {X : Type*} [MeasurableSpace X] (x : ℝ) (h₀ : 0≤x) (h₁ : x≤1) :
    UnitObservable X := ⟨fun _ => x,measurable_const,fun _ => h₀,fun _ => h₁⟩

private theorem product_chainMoment_constant_reductions
    (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (F : Eligible U → UnitObservable (ChainDirections d r)) :
    ∏ c : Eligible U, chainMoment U r c
      (UnitObservable.const ((reducedChainObservable U r c (F c)).f h)
        ((reducedChainObservable U r c (F c)).nonneg h)
        ((reducedChainObservable U r c (F c)).le_one h)) h =
      ∏ c : Eligible U, chainMoment U r c (F c) h := by
  apply prod_congr rfl
  intro c _
  simp only [chainMoment,UnitObservable.const]
  rw [integral_mul_const]
  change integratedChain U r h c *
    (chainMoment U r c (F c) h / integratedChain U r h c) = chainMoment U r c (F c) h
  exact mul_div_cancel₀ _ (integratedChain_pos U r h c).ne'

#print axioms product_chainMoment

/-- All complete chains can be integrated conditionally on the actual
hub spins in the finite AKLT Born law. The identity holds for arbitrary
measurable [0,1]-valued tests on each chain and on the hubs, including
nonconstant tests on distinct chains at the same time. -/
theorem actual_chain_product_moment (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds U r) (2*(d+1)) *ᵥ ψ=0)
    (f : UnitObservable (HubDirections U)) (F : Eligible U → UnitObservable (ChainDirections d r)) :
    let ρ := finiteCoherentLaw (occupationCoeff ψ)
    (∫ n, f.f (readHubs U r n) * ∏ c : Eligible U, (F c).f (readChain U r c n) ∂ρ) =
      ∫ h, f.f h * ∏ c : Eligible U, (reducedChainObservable U r c (F c)).f h ∂ρ.map (readHubs U r) := by
  classical
  dsimp only
  let ρ := finiteCoherentLaw (occupationCoeff ψ)
  letI : IsProbabilityMeasure ρ := finiteCoherentLaw_probability ψ hs hu
  let R (c : Eligible U) := reducedChainObservable U r c (F c)
  let P : UnitObservable (Directions (Region U r)) :=
    (f.pull (measurable_readHubs U r)).mul
      (UnitObservable.piProduct (fun c : Eligible U => (F c).pull (measurable_readChain U r c)))
  let J := f.mul (UnitObservable.piProduct R)
  let T := J.pull (measurable_readHubs U r)
  change (∫ n, P.f n ∂ρ) = ∫ h, J.f h ∂ρ.map (readHubs U r)
  rw [integral_map (measurable_readHubs U r).aemeasurable J.measurable_f.aestronglyMeasurable]
  change (∫ n, P.f n ∂ρ) = ∫ n, T.f n ∂ρ
  obtain ⟨D,hD,hDnonneg,hdep,hρ⟩ := region_finiteCoherentLaw_chains U r ψ hψ hs hk
  let b₀ : InteriorDirections U r := fun _ _ => Classical.choice (nonempty_of_isProbabilityMeasure sphereUniform)
  let B (h : HubDirections U) := D (pasteDirections U r (h,b₀))
  let W (n : Directions (Region U r)) := D n * ∏ c ∈ eligibleChains U, sphereChainWeight U r n c
  have hWnonneg (n) : 0 ≤ W n := mul_nonneg (hDnonneg n)
    (prod_nonneg (fun c _ => (sphereChainWeight_bounds U r n c).1))
  have hWmeas : Measurable W :=
    hD.mul (Finset.measurable_prod _ (fun c _ => (continuous_sphereChainWeight U r c).measurable))
  have hW (h : HubDirections U) (b : InteriorDirections U r) :
      W (pasteDirections U r (h,b)) = B h * ∏ c : Eligible U, chainAt U r h c (b c) := by
    have he : D (pasteDirections U r (h,b))=B h :=
      hdep _ _ (fun v hv => paste_boundary_only_hubs U r h b b₀ v hv)
    unfold W
    rw [he]
    congr 1
    rw [←Finset.prod_attach,Finset.attach_eq_univ]
    exact prod_congr rfl (fun c _ => chainFactor_split U r h b c)
  have hTransform (G : UnitObservable (Directions (Region U r))) :
      (∫⁻ n, ENNReal.ofReal (G.f n) ∂ρ) = ∫⁻ h, ∫⁻ b : InteriorDirections U r,
        ENNReal.ofReal (W (pasteDirections U r (h,b)) * G.f (pasteDirections U r (h,b)))
        ∂interiorSphereLaw U r ∂hubSphereLaw U := by
    change ρ=(sphereProduct (Region U r)).withDensity (fun n => ENNReal.ofReal (W n)) at hρ
    rw [hρ,lintegral_withDensity_eq_lintegral_mul _ hWmeas.ennreal_ofReal G.measurable_f.ennreal_ofReal]
    have hm : Measurable (fun n => ENNReal.ofReal (W n * G.f n)) :=
      (hWmeas.mul G.measurable_f).ennreal_ofReal
    have he (n) : ((fun n => ENNReal.ofReal (W n)) * (fun n => ENNReal.ofReal (G.f n))) n =
        ENNReal.ofReal (W n * G.f n) := (ENNReal.ofReal_mul (hWnonneg n)).symm
    simp_rw [he]
    rw [←(pasteDirections_preserving U r).lintegral_comp hm]
    exact lintegral_prod _ (hm.comp (pasteDirections_preserving U r).measurable).aemeasurable
  have hRow (h : HubDirections U) (G : UnitObservable (Directions (Region U r)))
      (K : Eligible U → UnitObservable (ChainDirections d r))
      (hk' : ∀ b : InteriorDirections U r, G.f (pasteDirections U r (h,b)) =
        f.f h * ∏ c : Eligible U, (K c).f (b c)) :
      (∫⁻ b : InteriorDirections U r,
        ENNReal.ofReal (W (pasteDirections U r (h,b)) * G.f (pasteDirections U r (h,b)))
        ∂interiorSphereLaw U r) =
      ENNReal.ofReal (B h * f.f h) * ENNReal.ofReal (∏ c : Eligible U, chainMoment U r c (K c) h) := by
    let S (b : InteriorDirections U r) := ∏ c : Eligible U, chainAt U r h c (b c) * (K c).f (b c)
    have hS : Measurable S := Finset.measurable_prod _ (fun c _ =>
      (((measurable_chainAt U r h c).mul (K c).measurable_f).comp (measurable_pi_apply c)))
    have hPos : 0 ≤ B h * f.f h := mul_nonneg (hDnonneg _) (f.nonneg h)
    calc
      _ = ∫⁻ b, ENNReal.ofReal (B h * f.f h) * ENNReal.ofReal (S b) ∂interiorSphereLaw U r := by
        apply lintegral_congr
        intro b
        rw [hW h b,hk' b,←ENNReal.ofReal_mul hPos]
        congr 1
        simp only [S,prod_mul_distrib]
        ring
      _ = _ := by rw [lintegral_const_mul _ hS.ennreal_ofReal,product_chainMoment]
  have hEq : (∫⁻ n, ENNReal.ofReal (P.f n) ∂ρ) =
      ∫⁻ n, ENNReal.ofReal (T.f n) ∂ρ := by
    rw [hTransform P,hTransform T]
    apply lintegral_congr
    intro h
    let K (c : Eligible U) : UnitObservable (ChainDirections d r) :=
      UnitObservable.const ((R c).f h) ((R c).nonneg h) ((R c).le_one h)
    have hA (b : InteriorDirections U r) :
        P.f (pasteDirections U r (h,b))=f.f h * ∏ c : Eligible U, (F c).f (b c) := by
      simp [P,UnitObservable.mul,UnitObservable.pull,UnitObservable.piProduct,readHubs_pasteDirections]
    have hB (b : InteriorDirections U r) :
        T.f (pasteDirections U r (h,b))=f.f h * ∏ c : Eligible U, (K c).f (b c) := by
      simp [T,J,UnitObservable.mul,UnitObservable.pull,UnitObservable.piProduct,K,UnitObservable.const,
        readHubs_pasteDirections]
    rw [hRow h P F hA,hRow h T K hB,product_chainMoment_constant_reductions]
  rw [←ofReal_integral_eq_lintegral_ofReal (P.integrable ρ) (ae_of_all _ P.nonneg),
    ←ofReal_integral_eq_lintegral_ofReal (T.integrable ρ) (ae_of_all _ T.nonneg)] at hEq
  simpa only [ENNReal.toReal_ofReal (integral_nonneg P.nonneg),
    ENNReal.toReal_ofReal (integral_nonneg T.nonneg)] using congrArg ENNReal.toReal hEq

#print axioms actual_chain_product_moment

end AKLT.CoarseRegion
