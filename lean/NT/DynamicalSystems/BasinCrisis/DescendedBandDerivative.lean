import NT.DynamicalSystems.BasinCrisis.CenterFieldConvergence
import NT.DynamicalSystems.BasinCrisis.CoupledCocycleRateTransfer
import Mathlib.Topology.Algebra.Group.Quotient

namespace BasinCrisis

open Set Function Filter Topology
open scoped Topology BoundedContinuousFunction

noncomputable section

/-- Translation equivariance for both circle coordinates. The
translation of the image can depend on the deck element. -/
def LiftDeckEquivariant (L : LiftState→LiftState) : Prop :=
  ∀ j k : ℤ, ∃ b : LiftState, ∀ p, L (p+deckTranslation j k)=L p+b

theorem liftProjection_openQuotient : IsOpenQuotientMap liftProjection := by
  have h : IsOpenQuotientMap ((↑) : ℝ→Circle) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact h.prodMap (h.prodMap (IsOpenQuotientMap.id : IsOpenQuotientMap (id : ℝ→ℝ)))

theorem liftProjection_fiber_translation {p q : LiftState} (h : liftProjection q=liftProjection p) :
    ∃ j k : ℤ, q=p+deckTranslation j k := by
  have hx := congrArg Prod.fst h
  have hθ := congrArg (fun u : State => u.2.1) h
  have hz := congrArg (fun u : State => u.2.2) h
  change ((q.1:ℝ):Circle)=(p.1:Circle) at hx
  change ((q.2.1:ℝ):Circle)=(p.2.1:Circle) at hθ
  change q.2.2=p.2.2 at hz
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff (p:=(1:ℝ))).mp
    (show ((q.1-p.1:ℝ):Circle)=0 by rw [AddCircle.coe_sub,hx,sub_self])
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (p:=(1:ℝ))).mp
    (show ((q.2.1-p.2.1:ℝ):Circle)=0 by rw [AddCircle.coe_sub,hθ,sub_self])
  simp only [zsmul_eq_mul,mul_one] at hj hk
  refine ⟨j,k,Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · change q.1=p.1+(j:ℝ)
    linarith only [hj]
  · change q.2.1=p.2.1+(k:ℝ)
    linarith only [hk]
  · simpa only [deckTranslation,Prod.snd_add,add_zero] using hz

private def liftSection (x : State) : LiftState :=
  (liftProjection_openQuotient.surjective x).choose

private theorem liftSection_proj (x : State) : liftProjection (liftSection x)=x :=
  (liftProjection_openQuotient.surjective x).choose_spec

theorem periodic_lift_derivative (L : LiftState→LiftState) (hL : Differentiable ℝ L)
    (hDeck : LiftDeckEquivariant L) {p q : LiftState} (h : liftProjection q=liftProjection p) :
    fderiv ℝ L q=fderiv ℝ L p := by
  obtain ⟨j,k,rfl⟩ := liftProjection_fiber_translation h
  obtain ⟨b,hb⟩ := hDeck j k
  exact fderiv_eq_of_translation L hL (deckTranslation j k) b hb p

/-- The genuine derivative, descended to physical coordinates
using deck equivariance. The definition does not require a
continuous choice of a lift. -/
def physicalLiftDerivative (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L)
    (hDeck : LiftDeckEquivariant L) : C(State,LiftState→L[ℝ] LiftState) :=
  ⟨fun x => fderiv ℝ L (liftSection x),by
    apply liftProjection_openQuotient.continuous_comp_iff.mp
    have he : (fun x => fderiv ℝ L (liftSection x)) ∘ liftProjection=fderiv ℝ L :=
      funext fun p => periodic_lift_derivative L (hL.differentiable (by norm_num)) hDeck (liftSection_proj _)
    rw [he]
    exact (hL.fderiv_right (show (0:WithTop ℕ∞)+1≤2 by norm_num)).continuous⟩

@[simp] theorem physicalLiftDerivative_on_lift (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L)
    (hDeck : LiftDeckEquivariant L) (p : LiftState) :
    physicalLiftDerivative L hL hDeck (liftProjection p)=fderiv ℝ L p :=
  periodic_lift_derivative L (hL.differentiable (by norm_num)) hDeck (liftSection_proj _)

theorem physicalLiftDerivative_band_bound
    (L R : LiftState→LiftState) (hL : ContDiff ℝ 2 L) (hR : ContDiff ℝ 2 R)
    (hDL : LiftDeckEquivariant L) (hDR : LiftDeckEquivariant R)
    (lo hi ρ : ℝ)
    (hNear : ∀ p : LiftState, p.2.2∈Icc lo hi → ‖fderiv ℝ L p-fderiv ℝ R p‖≤ρ) :
    ∀ x : BandState lo hi, ‖physicalLiftDerivative L hL hDL x.val-
      physicalLiftDerivative R hR hDR x.val‖≤ρ := by
  intro x
  obtain ⟨p,hp⟩ := liftProjection_openQuotient.surjective x.val
  have hb := x.property
  rw [←hp]
  rw [physicalLiftDerivative_on_lift,physicalLiftDerivative_on_lift]
  exact hNear p (by simpa only [←hp,physicalWindow,liftProjection,mem_setOf_eq] using hb)

theorem physicalLiftMap_band_bound
    (L R : LiftState→LiftState) (F G : State→State)
    (hL : Semiconj liftProjection L F) (hR : Semiconj liftProjection R G)
    (lo hi ρ : ℝ)
    (hNear : ∀ p : LiftState, p.2.2∈Icc lo hi → ‖L p-R p‖≤ρ)
    (hF : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    (hG : MapsTo G (physicalWindow lo hi) (physicalWindow lo hi)) :
    ∀ x : BandState lo hi, dist (bandDynamics F lo hi hF x) (bandDynamics G lo hi hG x)≤ρ := by
  intro x
  obtain ⟨p,hp⟩ := liftProjection_openQuotient.surjective x.val
  have hb := x.property
  change dist (F x.val) (G x.val)≤ρ
  rw [←hp,←hL p,←hR p]
  exact (liftProjection_dist_le _ _).trans (by
    rw [dist_eq_norm]
    exact hNear p (by simpa only [←hp,physicalWindow,liftProjection,mem_setOf_eq] using hb))

/-- A pointwise uniform distance bound going to zero implies
compact-open convergence on a compact domain. -/
theorem continuousMap_tendsto_of_uniform_bound {X Y I : Type*}
    [TopologicalSpace X] [CompactSpace X] [PseudoMetricSpace Y]
    {l : Filter I} {F : I→C(X,Y)} {G : C(X,Y)} {ρ : I→ℝ}
    (hρ : Tendsto ρ l (𝓝 0)) (hρ₀ : ∀ i, 0≤ρ i)
    (hD : ∀ i x, dist (F i x) (G x)≤ρ i) : Tendsto F l (𝓝 G) := by
  let E := ContinuousMap.equivBoundedOfCompact X Y
  have hE := (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact X Y).isUniformInducing.isInducing
  apply hE.tendsto_nhds_iff.mpr
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun i =>
      (BoundedContinuousFunction.dist_le (hρ₀ i)).mpr (hD i)) hρ)

#print axioms liftProjection_openQuotient
#print axioms periodic_lift_derivative
#print axioms physicalLiftDerivative_band_bound
#print axioms physicalLiftMap_band_bound
#print axioms continuousMap_tendsto_of_uniform_bound

end
end BasinCrisis
