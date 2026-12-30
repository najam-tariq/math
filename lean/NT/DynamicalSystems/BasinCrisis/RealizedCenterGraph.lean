import NT.DynamicalSystems.BasinCrisis.UniformCoupledBlocks
import NT.DynamicalSystems.BasinCrisis.ReferenceCenterDerivative

namespace BasinCrisis

open Set Function Real Filter
open scoped Topology BoundedContinuousFunction

noncomputable section

/-- The ordinary center block of a descended derivative. -/
def physicalCenterBlock (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L)
    (hDeck : LiftDeckEquivariant L) (lo hi : ℝ) :
    C(BandState lo hi,CenterVector→L[ℝ] CenterVector) :=
  ⟨fun x => derivativeBlockD (physicalLiftDerivative L hL hDeck x.val),
    derivativeBlockD_continuous.comp ((physicalLiftDerivative L hL hDeck).continuous.comp continuous_subtype_val)⟩

theorem physicalCenterBlock_converges {I : Type*} {l : Filter I}
    (Ls : I→LiftState→LiftState) (R : LiftState→LiftState)
    (hLs : ∀ i, ContDiff ℝ 2 (Ls i)) (hR : ContDiff ℝ 2 R)
    (hDs : ∀ i, LiftDeckEquivariant (Ls i)) (hDR : LiftDeckEquivariant R)
    (lo hi : ℝ) (ρ : I→ℝ) (hρ₀ : ∀ i, 0≤ρ i) (hρ : Tendsto ρ l (𝓝 0))
    (hNear : ∀ i, UniformLiftJetNear (Ls i) R lo hi (ρ i)) :
    Tendsto (fun i => physicalCenterBlock (Ls i) (hLs i) (hDs i) lo hi) l
      (𝓝 (physicalCenterBlock R hR hDR lo hi)) := by
  letI : CompactSpace (BandState lo hi) :=
    isCompact_iff_compactSpace.mp (show IsCompact (physicalWindow lo hi) from slab_compact lo hi)
  apply continuousMap_tendsto_of_uniform_bound hρ hρ₀
  intro i x
  change dist (derivativeBlockD (physicalLiftDerivative (Ls i) (hLs i) (hDs i) x.val))
    (derivativeBlockD (physicalLiftDerivative R hR hDR x.val))≤ρ i
  rw [dist_eq_norm]
  exact (derivativeBlockD_norm_sub_le _ _).trans
    (physicalLiftDerivative_band_bound (Ls i) R (hLs i) hR (hDs i) hDR lo hi (ρ i) (hNear i).first_error x)

theorem reference_physicalCenterBlock_diagonal (k : ℕ) (δ ν ε η μ lo hi : ℝ)
    (x : BandState lo hi) :
    physicalCenterBlock (referenceRealLift k δ ν ε η μ) (referenceRealLift_contDiff k δ ν ε η μ)
      (fun j l => ⟨_,referenceRealLift_deck k δ ν ε η μ j l⟩) lo hi x =
      centerDiagonal (physicalAngularMultiplier δ x.val) (referenceHeightMultiplier ε x.val) := by
  obtain ⟨p,hp⟩ := liftProjection_openQuotient.surjective x.val
  apply ContinuousLinearMap.ext
  intro v
  change (physicalLiftDerivative (referenceRealLift k δ ν ε η μ) _ _ x.val (0,v)).2 =
    centerDiagonal (physicalAngularMultiplier δ x.val) (referenceHeightMultiplier ε x.val) v
  rw [←hp,physicalLiftDerivative_on_lift,reference_center_derivative]
  rfl

/-- The norm of the center graph coordinates agrees with the
physical max norm when its slope is at most one. -/
theorem centerGraphCoordinates_isometry (s : CenterVector→L[ℝ] ℝ) (hs : ‖s‖≤1)
    (v : CenterVector) : ‖(s v,v)‖=‖v‖ := by
  have H : ‖s v‖≤‖v‖ := (s.le_opNorm v).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (norm_nonneg v))
  exact max_eq_right H

set_option maxHeartbeats 650000 in
/-- The center product is exactly the projection of the
derivative of the true lifted iterate on its invariant graph. -/
theorem realized_center_iterates
    (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L) (hDeck : LiftDeckEquivariant L)
    (F : State→State) (hLift : Semiconj liftProjection L F)
    (lo hi : ℝ) (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    (s : BandState lo hi→CenterVector→L[ℝ] ℝ)
    (A : BandState lo hi→CenterVector→L[ℝ] CenterVector)
    (hA : ∀ x, A x=centerForwardBlock (derivativeBlockC (physicalLiftDerivative L hL hDeck x.val))
      (derivativeBlockD (physicalLiftDerivative L hL hDeck x.val)) (s x))
    (hGraph : ∀ x, derivativeBlockA (physicalLiftDerivative L hL hDeck x.val) • s x+
      derivativeBlockB (physicalLiftDerivative L hL hDeck x.val)=
      (s (bandDynamics F lo hi hIn x)).comp (A x))
    (p : LiftState) (hp : p.2.2∈Icc lo hi) (n : ℕ) (v : CenterVector) :
    let x : BandState lo hi := ⟨liftProjection p,hp⟩
    let G := bandDynamics F lo hi hIn
    let u := centerBlockProduct G A n x v
    fderiv ℝ (L^[n]) p (s x v,v)=(s ((G^[n]) x) u,u) := by
  let x : BandState lo hi := ⟨liftProjection p,hp⟩
  let G := bandDynamics F lo hi hIn
  have hDiff : Differentiable ℝ L := hL.differentiable (by norm_num)
  have hProj : Semiconj (Subtype.val : BandState lo hi→State) G F := fun _ => rfl
  have hOrbit (n : ℕ) : ((G^[n]) x).val=liftProjection ((L^[n]) p) := by
    rw [hProj.iterate_right,hLift.iterate_right]
  have hStep (n : ℕ) (u : CenterVector) :
      fderiv ℝ L ((L^[n]) p) (s ((G^[n]) x) u,u)=
        (s (G ((G^[n]) x)) (A ((G^[n]) x) u),A ((G^[n]) x) u) := by
    let y := (G^[n]) x
    let D := physicalLiftDerivative L hL hDeck y.val
    have hd : D=fderiv ℝ L ((L^[n]) p) := by
      unfold D y
      rw [hOrbit,physicalLiftDerivative_on_lift]
    change fderiv ℝ L ((L^[n]) p) (s y u,u)=(s (G y) (A y u),A y u)
    rw [←hd]
    have h := hGraph y
    change derivativeBlockA D • s y+derivativeBlockB D=(s (G y)).comp (A y) at h
    rw [hA y] at h ⊢
    exact center_graph_action D (derivativeBlockA D) (derivativeBlockB D) (derivativeBlockC D)
      (derivativeBlockD D) (derivative_block_decompose D) (s y) (s (G y)) h u
  change fderiv ℝ (L^[n]) p (s x v,v)=_
  induction n with
  | zero =>
    simp only [iterate_zero,fderiv_id,ContinuousLinearMap.id_apply,centerBlockProduct,id_eq,x]
  | succ n ih =>
    rw [iterate_succ',fderiv_comp p (hDiff _) ((hDiff.iterate n) _),ContinuousLinearMap.comp_apply,ih]
    rw [hStep]
    simp only [iterate_succ_apply',centerBlockProduct,ContinuousLinearMap.comp_apply,x,G]

#print axioms physicalCenterBlock_converges
#print axioms reference_physicalCenterBlock_diagonal
#print axioms realized_center_iterates

end

end BasinCrisis
