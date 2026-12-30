import NT.MathematicalPhysics.Aklt.ChainMomentLift

open Finset MeasureTheory Set
open scoped BigOperators ENNReal Matrix

namespace AKLT.CoarseRegion

open FiniteTensor

variable {d : ℕ}

private def unitOne (X : Type*) [MeasurableSpace X] : UnitObservable X :=
  UnitObservable.const 1 zero_le_one le_rfl

private theorem unit_eq {X : Type*} [MeasurableSpace X] {f g : UnitObservable X} (h : f.f=g.f) :
    f=g := by
  cases f; cases g
  cases h
  rfl

@[simp] private theorem unit_mul_one {X : Type*} [MeasurableSpace X] (f : UnitObservable X) :
    f.mul (unitOne X)=f :=
  unit_eq (funext (fun h => mul_one (f.f h)))

@[simp] private theorem unit_one_mul {X : Type*} [MeasurableSpace X] (f : UnitObservable X) :
    (unitOne X).mul f=f :=
  unit_eq (funext (fun h => one_mul (f.f h)))

@[simp] private theorem reduced_unitOne (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (h : HubDirections U) : (reducedChainObservable U r c (unitOne (ChainDirections d r))).f h = 1 := by
  simp only [reducedChainObservable,chainMoment,unitOne,UnitObservable.const,mul_one]
  exact div_self (integratedChain_pos U r h c).ne'

private noncomputable def markChain (U : Finset (Base d)) (r : ℕ)
    (c : Eligible U) (f : UnitObservable (ChainDirections d r)) (k : Eligible U) :
    UnitObservable (ChainDirections d r) := by
  classical
  exact if k=c then f else unitOne _

private theorem marked_chain_product (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (f : UnitObservable (ChainDirections d r)) (b : Eligible U → ChainDirections d r) :
    (∏ k : Eligible U, (markChain U r c f k).f (b k)) = f.f (b c) := by
  classical
  rw [Finset.prod_eq_single c]
  · simp [markChain]
  · intro k _ hk
    simp [markChain,hk,unitOne,UnitObservable.const]
  · simp

private theorem reduced_marked_chain_product (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (f : UnitObservable (ChainDirections d r)) (h : HubDirections U) :
    (∏ k : Eligible U, (reducedChainObservable U r k (markChain U r c f k)).f h) =
      (reducedChainObservable U r c f).f h := by
  classical
  rw [Finset.prod_eq_single c]
  · simp [markChain]
  · intro k _ hk
    simp [markChain,hk]
  · simp

private theorem reduced_two_marks (U : Finset (Base d)) (r : ℕ) (c e : Eligible U)
    (hce : c≠e) (f g : UnitObservable (ChainDirections d r)) (k : Eligible U) (h : HubDirections U) :
    (reducedChainObservable U r k ((markChain U r c f k).mul (markChain U r e g k))).f h =
      (reducedChainObservable U r k (markChain U r c f k)).f h *
        (reducedChainObservable U r k (markChain U r e g k)).f h := by
  classical
  by_cases hc : k=c
  · subst k
    simp [markChain,hce]
  · simp [markChain,hc]

theorem actual_staggered_hub_pull_integral (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (f : HubDirections U → ℝ) (hf : Measurable f) :
    (∫ h, f (staggerHubs U r h) ∂actualStaggeredHubLaw U r ψ) =
      ∫ h, f h ∂(finiteCoherentLaw (occupationCoeff ψ)).map (readHubs U r) := by
  have hm : Measurable (fun h => f (staggerHubs U r h)) :=
    hf.comp (staggerHubs_preserving U r).measurable
  unfold actualStaggeredHubLaw
  rw [integral_map ((staggerHubs_preserving U r).measurable.comp (measurable_readHubs U r)).aemeasurable
    hm.aestronglyMeasurable,
    integral_map (measurable_readHubs U r).aemeasurable hf.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (fun n => congrArg f
    (staggerHubs_involutive U r (readHubs U r n))))

theorem actual_chain_one_moment (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds U r) (2*(d+1)) *ᵥ ψ=0)
    (c : Eligible U) (f : UnitObservable (ChainDirections d r)) :
    (∫ n, f.f (readChain U r c n) ∂finiteCoherentLaw (occupationCoeff ψ)) =
      ∫ h, (reducedChainObservable U r c f).f (staggerHubs U r h) ∂actualStaggeredHubLaw U r ψ := by
  rw [actual_staggered_hub_pull_integral _ _ _ _ (reducedChainObservable U r c f).measurable_f]
  have h := actual_chain_product_moment U r ψ hψ hs hu hk (unitOne _) (markChain U r c f)
  dsimp only at h
  simpa only [unitOne,UnitObservable.const,one_mul,marked_chain_product,reduced_marked_chain_product] using h

/-- A hub test and a complete-chain test have the same mixed moment
as the hub test times the exact conditional mean of the chain test. -/
theorem actual_hub_chain_moment (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds U r) (2*(d+1)) *ᵥ ψ=0)
    (f : UnitObservable (HubDirections U)) (c : Eligible U)
    (g : UnitObservable (ChainDirections d r)) :
    (∫ n, f.f (readHubs U r n) * g.f (readChain U r c n) ∂finiteCoherentLaw (occupationCoeff ψ)) =
      ∫ h, f.f (staggerHubs U r h) * (reducedChainObservable U r c g).f (staggerHubs U r h)
        ∂actualStaggeredHubLaw U r ψ := by
  have h := actual_staggered_hub_pull_integral U r ψ
    (fun h => f.f h * (reducedChainObservable U r c g).f h)
    (f.measurable_f.mul (reducedChainObservable U r c g).measurable_f)
  change (∫ h, (fun h => f.f h * (reducedChainObservable U r c g).f h) (staggerHubs U r h)
    ∂actualStaggeredHubLaw U r ψ) = _ at h
  rw [h]
  have h' := actual_chain_product_moment U r ψ hψ hs hu hk f (markChain U r c g)
  simpa only [marked_chain_product,reduced_marked_chain_product] using h'

theorem actual_two_chain_moment (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds U r) (2*(d+1)) *ᵥ ψ=0)
    (c e : Eligible U) (hce : c≠e) (f g : UnitObservable (ChainDirections d r)) :
    (∫ n, f.f (readChain U r c n) * g.f (readChain U r e n) ∂finiteCoherentLaw (occupationCoeff ψ)) =
      ∫ h, (reducedChainObservable U r c f).f (staggerHubs U r h) *
        (reducedChainObservable U r e g).f (staggerHubs U r h) ∂actualStaggeredHubLaw U r ψ := by
  have hr := actual_staggered_hub_pull_integral U r ψ
    (fun h => (reducedChainObservable U r c f).f h * (reducedChainObservable U r e g).f h)
    ((reducedChainObservable U r c f).measurable_f.mul (reducedChainObservable U r e g).measurable_f)
  change (∫ h, (fun h => (reducedChainObservable U r c f).f h * (reducedChainObservable U r e g).f h)
    (staggerHubs U r h) ∂actualStaggeredHubLaw U r ψ) = _ at hr
  rw [hr]
  let J (k : Eligible U) := (markChain U r c f k).mul (markChain U r e g k)
  have h := actual_chain_product_moment U r ψ hψ hs hu hk (unitOne _) J
  have hL (n : Directions (Region U r)) :
      (∏ k : Eligible U, (J k).f (readChain U r k n)) =
        f.f (readChain U r c n) * g.f (readChain U r e n) := by
    simp only [J,UnitObservable.mul,prod_mul_distrib,marked_chain_product]
  have hR (b : HubDirections U) :
      (∏ k : Eligible U, (reducedChainObservable U r k (J k)).f b) =
        (reducedChainObservable U r c f).f b * (reducedChainObservable U r e g).f b := by
    simp only [J,reduced_two_marks U r c e hce f g,prod_mul_distrib,reduced_marked_chain_product]
  simpa only [unitOne,UnitObservable.const,one_mul,hL,hR] using h

/-- Finite connected covariance of bounded physical tests inside
distinct complete chains, controlled by their actual hub endpoints. -/
theorem actual_two_chain_covariance (U : Finset (Base d)) (H : Finset (HubSlots U)) (n : ℕ)
    (ψ : State (Region U (8*(d+1))) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds U (8*(d+1))) (2*(d+1)) *ᵥ ψ=0)
    (c e : Eligible U) (hce : c≠e) (hH : H⊆interiorHubs U (8*(d+1)))
    (hc : chainEndpoints U c⊆hubLayer U H n) (he : Disjoint H (chainEndpoints U e))
    (f g : UnitObservable (ChainDirections d (8*(d+1)))) :
    let ρ := finiteCoherentLaw (occupationCoeff ψ)
    let fc := fun x => f.f (readChain U (8*(d+1)) c x)
    let ge := fun x => g.f (readChain U (8*(d+1)) e x)
    |(∫ x, fc x * ge x ∂ρ) - (∫ x, fc x ∂ρ) * (∫ x, ge x ∂ρ)| ≤
      2 * (1/2 : ℝ)^n := by
  classical
  let r := 8*(d+1)
  let F := (reducedChainObservable U r c f).pull (staggerHubs_preserving U r).measurable
  let G := (reducedChainObservable U r e g).pull (staggerHubs_preserving U r).measurable
  have h := actualStaggeredHub_covariance U H (chainEndpoints U c) (chainEndpoints U e) n
    hH hc he ψ hψ hs hu hk F G (staggered_reducedChainObservable_support U r c f)
    (staggered_reducedChainObservable_support U r e g)
  dsimp only
  rw [actual_two_chain_moment U r ψ hψ hs hu hk c e hce f g,
    actual_chain_one_moment U r ψ hψ hs hu hk c f,
    actual_chain_one_moment U r ψ hψ hs hu hk e g]
  simpa only [chainEndpoints,card_pair (leftHub_ne_rightHub U c),Nat.cast_ofNat] using h

#print axioms actual_chain_one_moment
#print axioms actual_hub_chain_moment
#print axioms actual_two_chain_moment
#print axioms actual_two_chain_covariance

noncomputable def UnitObservable.ofSigned {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) : UnitObservable X where
  f x := (1 + f x)/2
  measurable_f := (measurable_const.add hf).div_const _
  nonneg x := by linarith only [(abs_le.mp (hb x)).1]
  le_one x := by linarith only [(abs_le.mp (hb x)).2]

theorem covariance_affine {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x*g x) μ) :
    (∫ x, ((1+f x)/2)*((1+g x)/2) ∂μ) -
      (∫ x, (1+f x)/2 ∂μ) * (∫ x, (1+g x)/2 ∂μ) =
    ((∫ x, f x*g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ))/4 := by
  have hsingle (k : X → ℝ) (hk : Integrable k μ) :
      (∫ x, (1+k x)/2 ∂μ) = (1+∫ x, k x ∂μ)/2 := by
    rw [integral_div,integral_add (integrable_const 1) hk]
    simp
  have hpair :
      (∫ x, ((1+f x)/2)*((1+g x)/2) ∂μ) =
        (1+(∫ x, f x ∂μ)+(∫ x, g x ∂μ)+(∫ x, f x*g x ∂μ))/4 := by
    calc
      _ = ∫ x, (((1+f x)+g x)+f x*g x)/4 ∂μ :=
        integral_congr_ae (ae_of_all _ (fun x => by ring))
      _ = _ := by
        have hi : Integrable (fun x => 1+f x) μ := (integrable_const 1).add hf
        have hj : Integrable (fun x => 1+f x+g x) μ := hi.add hg
        rw [integral_div,integral_add hj hfg,integral_add hi hg,integral_add (integrable_const 1) hf]
        simp
  rw [hsingle f hf,hsingle g hg,hpair]
  ring

/-- The chain covariance bound in the natural [-1,1] normalization
of the physical sphere directions. -/
theorem actual_two_chain_signed_covariance (U : Finset (Base d)) (H : Finset (HubSlots U)) (n : ℕ)
    (ψ : State (Region U (8*(d+1))) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds U (8*(d+1))) (2*(d+1)) *ᵥ ψ=0)
    (c e : Eligible U) (hce : c≠e) (hH : H⊆interiorHubs U (8*(d+1)))
    (hc : chainEndpoints U c⊆hubLayer U H n) (he : Disjoint H (chainEndpoints U e))
    (f g : ChainDirections d (8*(d+1)) → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf₁ : ∀ x, |f x|≤1) (hg₁ : ∀ x, |g x|≤1) :
    let ρ := finiteCoherentLaw (occupationCoeff ψ)
    let fc := fun x => f (readChain U (8*(d+1)) c x)
    let ge := fun x => g (readChain U (8*(d+1)) e x)
    |(∫ x, fc x * ge x ∂ρ) - (∫ x, fc x ∂ρ) * (∫ x, ge x ∂ρ)| ≤
      8 * (1/2 : ℝ)^n := by
  dsimp only
  let r := 8*(d+1)
  let ρ := finiteCoherentLaw (occupationCoeff ψ)
  let F := fun x => f (readChain U r c x)
  let G := fun x => g (readChain U r e x)
  letI : IsProbabilityMeasure ρ := finiteCoherentLaw_probability ψ hs hu
  have hF : Measurable F := hf.comp (measurable_readChain U r c)
  have hG : Measurable G := hg.comp (measurable_readChain U r e)
  have hIF : Integrable F ρ :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ (fun x => hf₁ _))
  have hIG : Integrable G ρ :=
    Integrable.of_bound hG.aestronglyMeasurable 1 (ae_of_all _ (fun x => hg₁ _))
  have hIP : Integrable (fun x => F x * G x) ρ :=
    Integrable.of_bound (hF.mul hG).aestronglyMeasurable 1 (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_one₀ (hf₁ _) (abs_nonneg _) (hg₁ _)))
  have heq := covariance_affine ρ F G hIF hIG hIP
  have hb := actual_two_chain_covariance U H n ψ hψ hs hu hk c e hce hH hc he
    (UnitObservable.ofSigned f hf hf₁) (UnitObservable.ofSigned g hg hg₁)
  change |(∫ x, ((1+F x)/2)*((1+G x)/2) ∂ρ) -
    (∫ x, (1+F x)/2 ∂ρ) * (∫ x, (1+G x)/2 ∂ρ)| ≤ _ at hb
  rw [heq,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at hb
  change |(∫ x, F x * G x ∂ρ) - (∫ x, F x ∂ρ) * (∫ x, G x ∂ρ)| ≤ _
  linarith only [hb]

theorem sphere_direction_abs_le_one (w : Sphere) (i : Fin 3) : |direction w i|≤1 := by
  have h : (direction w i)^2 ≤ 1 := by
    rw [← direction_unit w]
    unfold dot
    simpa only [pow_two] using
      (single_le_sum (f:=fun a : Fin 3 => direction w a*direction w a)
        (fun a _ => mul_self_nonneg _) (mem_univ i))
  nlinarith [sq_abs (direction w i),abs_nonneg (direction w i)]

/-- A specialization to two actual decorated sites and any chosen sphere
components; the coherent spin conversion is recorded separately. -/
theorem actual_two_chain_direction_covariance (U : Finset (Base d)) (H : Finset (HubSlots U)) (n : ℕ)
    (ψ : State (Region U (8*(d+1))) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds U (8*(d+1))) (2*(d+1)) *ᵥ ψ=0)
    (c e : Eligible U) (hce : c≠e) (hH : H⊆interiorHubs U (8*(d+1)))
    (hc : chainEndpoints U c⊆hubLayer U H n) (he : Disjoint H (chainEndpoints U e))
    (i j : ChainSlots d (8*(d+1))) (a b : Fin 3) :
    let r := 8*(d+1)
    let ρ := finiteCoherentLaw (occupationCoeff ψ)
    let fc := fun x : Directions (Region U r) => direction (x (regionIndex U r (Sum.inr (c,i)))) a
    let ge := fun x : Directions (Region U r) => direction (x (regionIndex U r (Sum.inr (e,j)))) b
    |(∫ x, fc x * ge x ∂ρ) - (∫ x, fc x ∂ρ) * (∫ x, ge x ∂ρ)| ≤
      8 * (1/2 : ℝ)^n :=
  actual_two_chain_signed_covariance U H n ψ hψ hs hu hk c e hce hH hc he
    (fun x => direction (x i) a) (fun x => direction (x j) b)
    ((continuous_direction a).measurable.comp (measurable_pi_apply i))
    ((continuous_direction b).measurable.comp (measurable_pi_apply j))
    (fun x => sphere_direction_abs_le_one (x i) a) (fun x => sphere_direction_abs_le_one (x j) b)

#print axioms actual_two_chain_signed_covariance
#print axioms actual_two_chain_direction_covariance

end AKLT.CoarseRegion
