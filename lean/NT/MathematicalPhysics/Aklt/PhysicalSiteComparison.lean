import NT.MathematicalPhysics.Aklt.PhysicalChainCovariance
import NT.MathematicalPhysics.Aklt.CoarseLayerGeometry
import NT.MathematicalPhysics.Aklt.LatticeDistance

open Finset MeasureTheory Set
open scoped BigOperators ENNReal Matrix

namespace AKLT.CoarseRegion

open FiniteTensor

variable {d : ℕ}

abbrev PhysicalProbe (U : Finset (Base d)) (r : ℕ) :=
  HubSlots U ⊕ (Eligible U × ChainSlots d r)

noncomputable def probeSupport (U : Finset (Base d)) (r : ℕ) :
    PhysicalProbe U r → Finset (HubSlots U)
  | .inl v => {v}
  | .inr (c,_) => chainEndpoints U c

def probeChain (U : Finset (Base d)) (r : ℕ) : PhysicalProbe U r → Option (Eligible U)
  | .inl _ => none
  | .inr (c,_) => some c

noncomputable def physicalRead (U : Finset (Base d)) (r : ℕ) (p : PhysicalProbe U r)
    (x : Directions (Region U r)) : Sphere :=
  x (regionIndex U r p)

theorem measurable_physicalRead (U : Finset (Base d)) (r : ℕ) (p : PhysicalProbe U r) :
    Measurable (physicalRead U r p) := measurable_pi_apply _

noncomputable def rawProbeReduction (U : Finset (Base d)) (r : ℕ) (f : UnitObservable Sphere) :
    PhysicalProbe U r → UnitObservable (HubDirections U)
  | .inl v => f.pull (measurable_pi_apply v)
  | .inr (c,i) => reducedChainObservable U r c (f.pull (measurable_pi_apply i))

noncomputable def probeReduction (U : Finset (Base d)) (r : ℕ) (f : UnitObservable Sphere)
    (p : PhysicalProbe U r) : UnitObservable (HubDirections U) :=
  (rawProbeReduction U r f p).pull (staggerHubs_preserving U r).measurable

theorem probeReduction_support (U : Finset (Base d)) (r : ℕ) (f : UnitObservable Sphere)
    (p : PhysicalProbe U r) : HubSupport (probeSupport U r p) (probeReduction U r f p).f := by
  cases p with
  | inl v =>
    intro h h' he
    simp only [probeReduction,rawProbeReduction,UnitObservable.pull,staggerHubs,
      he v (mem_singleton_self v)]
  | inr z =>
    rcases z with ⟨c,i⟩
    exact staggered_reducedChainObservable_support U r c (f.pull (measurable_pi_apply i))

theorem probeSupport_card (U : Finset (Base d)) (r : ℕ) (p : PhysicalProbe U r) :
    (probeSupport U r p).card ≤ 2 := by
  classical
  cases p with
  | inl v => simp [probeSupport]
  | inr z =>
    rcases z with ⟨c,i⟩
    simp [probeSupport,chainEndpoints,leftHub_ne_rightHub U c]

private theorem actual_hub_only_moment (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (F : UnitObservable (HubDirections U)) :
    (∫ x, F.f (readHubs U r x) ∂finiteCoherentLaw (occupationCoeff ψ)) =
      ∫ h, F.f (staggerHubs U r h) ∂actualStaggeredHubLaw U r ψ := by
  rw [actual_staggered_hub_pull_integral U r ψ F.f F.measurable_f]
  exact (integral_map (measurable_readHubs U r).aemeasurable F.measurable_f.aestronglyMeasurable).symm

theorem actual_probe_one_moment (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds U r) (2*(d+1)) *ᵥ ψ=0)
    (p : PhysicalProbe U r) (f : UnitObservable Sphere) :
    (∫ x, f.f (physicalRead U r p x) ∂finiteCoherentLaw (occupationCoeff ψ)) =
      ∫ h, (probeReduction U r f p).f h ∂actualStaggeredHubLaw U r ψ := by
  cases p with
  | inl v => exact actual_hub_only_moment U r ψ (f.pull (measurable_pi_apply v))
  | inr z =>
    rcases z with ⟨c,i⟩
    exact actual_chain_one_moment U r ψ hψ hs hu hk c (f.pull (measurable_pi_apply i))

theorem actual_probe_two_moment (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds U r) (2*(d+1)) *ᵥ ψ=0)
    (p q : PhysicalProbe U r) (f g : UnitObservable Sphere)
    (hsep : ∀ c, probeChain U r p=some c → probeChain U r q≠some c) :
    (∫ x, f.f (physicalRead U r p x) * g.f (physicalRead U r q x)
      ∂finiteCoherentLaw (occupationCoeff ψ)) =
      ∫ h, (probeReduction U r f p).f h * (probeReduction U r g q).f h
        ∂actualStaggeredHubLaw U r ψ := by
  rcases p with v|⟨c,i⟩ <;> rcases q with w|⟨e,j⟩
  · exact actual_hub_only_moment U r ψ
      ((f.pull (measurable_pi_apply v)).mul (g.pull (measurable_pi_apply w)))
  · exact actual_hub_chain_moment U r ψ hψ hs hu hk (f.pull (measurable_pi_apply v)) e
      (g.pull (measurable_pi_apply j))
  · simpa only [mul_comm] using actual_hub_chain_moment U r ψ hψ hs hu hk
      (g.pull (measurable_pi_apply w)) c (f.pull (measurable_pi_apply i))
  · have hec : e≠c := fun hec => hsep c rfl (congrArg some hec)
    exact actual_two_chain_moment U r ψ hψ hs hu hk c e hec.symm
      (f.pull (measurable_pi_apply i)) (g.pull (measurable_pi_apply j))

theorem actual_probe_covariance (U : Finset (Base d)) (H : Finset (HubSlots U)) (n : ℕ)
    (ψ : State (Region U (8*(d+1))) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds U (8*(d+1))) (2*(d+1)) *ᵥ ψ=0)
    (p q : PhysicalProbe U (8*(d+1))) (f g : UnitObservable Sphere)
    (hsep : ∀ c, probeChain U _ p=some c → probeChain U _ q≠some c)
    (hH : H⊆interiorHubs U (8*(d+1)))
    (hp : probeSupport U _ p⊆hubLayer U H n) (hq : Disjoint H (probeSupport U _ q)) :
    let ρ := finiteCoherentLaw (occupationCoeff ψ)
    let F := fun x => f.f (physicalRead U (8*(d+1)) p x)
    let G := fun x => g.f (physicalRead U (8*(d+1)) q x)
    |(∫ x, F x * G x ∂ρ) - (∫ x, F x ∂ρ) * (∫ x, G x ∂ρ)| ≤ 2 * (1/2 : ℝ)^n := by
  dsimp only
  rw [actual_probe_two_moment U _ ψ hψ hs hu hk p q f g hsep,
    actual_probe_one_moment U _ ψ hψ hs hu hk p f,
    actual_probe_one_moment U _ ψ hψ hs hu hk q g]
  refine (actualStaggeredHub_covariance U H _ _ n hH hp hq ψ hψ hs hu hk
    (probeReduction U _ f p) (probeReduction U _ g q)
    (probeReduction_support U _ f p) (probeReduction_support U _ g q)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast probeSupport_card U _ p) (by positivity)

theorem actual_probe_direction_covariance (U : Finset (Base d)) (H : Finset (HubSlots U)) (n : ℕ)
    (ψ : State (Region U (8*(d+1))) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds U (8*(d+1))) (2*(d+1)) *ᵥ ψ=0)
    (p q : PhysicalProbe U (8*(d+1))) (a b : Fin 3)
    (hsep : ∀ c, probeChain U _ p=some c → probeChain U _ q≠some c)
    (hH : H⊆interiorHubs U (8*(d+1)))
    (hp : probeSupport U _ p⊆hubLayer U H n) (hq : Disjoint H (probeSupport U _ q)) :
    let ρ := finiteCoherentLaw (occupationCoeff ψ)
    let F := fun x => direction (physicalRead U (8*(d+1)) p x) a
    let G := fun x => direction (physicalRead U (8*(d+1)) q x) b
    |(∫ x, F x * G x ∂ρ) - (∫ x, F x ∂ρ) * (∫ x, G x ∂ρ)| ≤ 8 * (1/2 : ℝ)^n := by
  dsimp only
  let r := 8*(d+1)
  let ρ := finiteCoherentLaw (occupationCoeff ψ)
  let F := fun x => direction (physicalRead U r p x) a
  let G := fun x => direction (physicalRead U r q x) b
  letI : IsProbabilityMeasure ρ := finiteCoherentLaw_probability ψ hs hu
  have hF : Measurable F := (continuous_direction a).measurable.comp (measurable_physicalRead U r p)
  have hG : Measurable G := (continuous_direction b).measurable.comp (measurable_physicalRead U r q)
  have hF₁ (x) : |F x|≤1 := sphere_direction_abs_le_one _ _
  have hG₁ (x) : |G x|≤1 := sphere_direction_abs_le_one _ _
  have hIF : Integrable F ρ := Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ hF₁)
  have hIG : Integrable G ρ := Integrable.of_bound hG.aestronglyMeasurable 1 (ae_of_all _ hG₁)
  have hIP : Integrable (fun x => F x * G x) ρ :=
    Integrable.of_bound (hF.mul hG).aestronglyMeasurable 1 (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_one₀ (hF₁ x) (abs_nonneg _) (hG₁ x)))
  have heq := covariance_affine ρ F G hIF hIG hIP
  have hb := actual_probe_covariance U H n ψ hψ hs hu hk p q
    (UnitObservable.ofSigned (fun x => direction x a) (continuous_direction a).measurable
      (fun x => sphere_direction_abs_le_one x a))
    (UnitObservable.ofSigned (fun x => direction x b) (continuous_direction b).measurable
      (fun x => sphere_direction_abs_le_one x b)) hsep hH hp hq
  change |(∫ x, ((1+F x)/2)*((1+G x)/2) ∂ρ) -
    (∫ x, (1+F x)/2 ∂ρ) * (∫ x, (1+G x)/2 ∂ρ)| ≤ _ at hb
  rw [heq,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at hb
  change |(∫ x, F x * G x ∂ρ) - (∫ x, F x ∂ρ) * (∫ x, G x ∂ρ)| ≤ _
  linarith only [hb]

#print axioms actual_probe_one_moment
#print axioms actual_probe_two_moment
#print axioms actual_probe_direction_covariance

theorem probeSupport_near_anchor (U : Finset (Base d)) (r : ℕ) (p : PhysicalProbe U r)
    (v : HubSlots U) (hv : v∈probeSupport U r p) (a : Axis d) :
    Site.anchor (regionIndex U r p).val a ≤ v.val a ∧
      v.val a ≤ Site.anchor (regionIndex U r p).val a+1 := by
  rcases p with w|⟨c,k,s,j⟩
  · change v∈({w} : Finset (HubSlots U)) at hv
    obtain rfl := mem_singleton.mp hv
    change v.val a ≤ v.val a ∧ v.val a ≤ v.val a+1
    omega
  · exact chainEndpoints_coordinate_step U c v hv a

theorem probeChain_anchor (U : Finset (Base d)) (r : ℕ) (p : PhysicalProbe U r)
    (c : Eligible U) (hc : probeChain U r p=some c) :
    Site.anchor (regionIndex U r p).val = c.val.1 := by
  rcases p with w|⟨e,k,s,j⟩
  · cases hc
  · have he : e=c := Option.some.inj hc
    subst e
    rfl

/-- A lattice-distance version of the connected covariance bound on the
actual finite coherent law. The two sites may be hubs or decorated nodes.
The first anchor needs the stated margin so that updates do not meet
the finite boundary before the nth protected layer. -/
theorem actual_cube_direction_covariance_of_graph_distance (d N n : ℕ)
    (ψ : State (Region (cube d N) (8*(d+1))) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds (cube d N) (8*(d+1))) (2*(d+1)) *ᵥ ψ=0)
    (p q : PhysicalProbe (cube d N) (8*(d+1))) (a b : Fin 3)
    (hbox : ∀ j : Axis d, (n:ℤ)+1 ≤ Site.anchor (regionIndex (cube d N) (8*(d+1)) p).val j ∧
      Site.anchor (regionIndex (cube d N) (8*(d+1)) p).val j+(n:ℤ)+1 < (N:ℤ))
    (hdist : Site.hubStepLength (8*(d+1)) * (2+(d+1)*n) <
      (Site.lattice d (8*(d+1))).dist (regionIndex (cube d N) (8*(d+1)) p).val
        (regionIndex (cube d N) (8*(d+1)) q).val) :
    let ρ := finiteCoherentLaw (occupationCoeff ψ)
    let F := fun x => direction (physicalRead (cube d N) (8*(d+1)) p x) a
    let G := fun x => direction (physicalRead (cube d N) (8*(d+1)) q x) b
    |(∫ x, F x * G x ∂ρ) - (∫ x, F x ∂ρ) * (∫ x, G x ∂ρ)| ≤ 8 * (1/2 : ℝ)^n := by
  let U := cube d N
  let r := 8*(d+1)
  let x := Site.anchor (regionIndex U r p).val
  let y := Site.anchor (regionIndex U r q).val
  let T := probeSupport U r q
  let H := updatesAway U r T
  obtain ⟨j,hj⟩ := Site.large_graph_distance_has_coordinate _ _ n hdist
  change (n:ℤ)+1 ≤ |x j-y j| at hj
  have hA : probeSupport U r p ⊆ hubLayer U H n := by
    intro v hv
    apply cube_hubLayer_of_margin N r T n v
    · intro i
      have hb := hbox i
      have hv' := probeSupport_near_anchor U r p v hv i
      change x i ≤ v.val i ∧ v.val i ≤ x i+1 at hv'
      change (n:ℤ)+1 ≤ x i ∧ x i+(n:ℤ)+1 < (N:ℤ) at hb
      omega
    · intro t ht
      refine ⟨j,?_⟩
      have hv' := probeSupport_near_anchor U r p v hv j
      have ht' := probeSupport_near_anchor U r q t ht j
      change x j ≤ v.val j ∧ v.val j ≤ x j+1 at hv'
      change y j ≤ t.val j ∧ t.val j ≤ y j+1 at ht'
      have hd : |(x j-y j)-(v.val j-t.val j)|≤1 := abs_le.mpr (by omega)
      have hs := abs_add_le ((x j-y j)-(v.val j-t.val j)) (v.val j-t.val j)
      rw [sub_add_cancel] at hs
      omega
  have hC (c) (hp : probeChain U r p=some c) (hq : probeChain U r q=some c) : False := by
    have hx : x=c.val.1 := probeChain_anchor U r p c hp
    have hy : y=c.val.1 := probeChain_anchor U r q c hq
    rw [hx,hy,sub_self,abs_zero] at hj
    omega
  exact actual_probe_direction_covariance U H n ψ hψ hs hu hk p q a b hC
    (updatesAway_subset U r T) hA (updatesAway_disjoint U r T)

#print axioms actual_cube_direction_covariance_of_graph_distance

end AKLT.CoarseRegion
