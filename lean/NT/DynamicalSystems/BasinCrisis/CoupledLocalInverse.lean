import NT.DynamicalSystems.BasinCrisis.StableBasinTransport
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace BasinCrisis

open Real Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction BasinCrisis

noncomputable section

private theorem reference_fderiv_injective_on_upper
    {k : ℕ} {δ ν ε η μ B₀ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8) (hε : 0≤ε)
    (hεB : ε*B₀ < 1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀)
    (p : LiftState) (hp : p.2.2∈Icc 0 highTop) :
    Injective (fderiv ℝ (referenceRealLift k δ ν ε η μ) p) := by
  let A := fderiv ℝ (referenceRealLift k δ ν ε η μ) p
  have hk : 0 < 4*(k:ℝ)+1 := by positivity
  have hθ : 0 < physicalAngularMultiplier δ (liftProjection p) :=
    (by norm_num : (0:ℝ)<3/4).trans_le (reference_angular_multiplier_bounds hδ hδ' _).1
  have hz : p.2.2∈Icc (-2:ℝ) 2 :=
    ⟨by linarith only [hp.1],hp.2.trans (by norm_num)⟩
  have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB₀ _ hz)) hε
  have hZ : 0 < referenceHeightMultiplier ε (liftProjection p) := by
    change 0 < 1-ε*deriv radial p.2.2
    linarith only [hh,hεB]
  have hZero (u : LiftState) (hu : A u=0) : u=0 := by
    have h0 := congrArg Prod.fst hu
    have hx : (4*(k:ℝ)+1)*u.1=0 := by
      change (fderiv ℝ (referenceRealLift k δ ν ε η μ) p u).1=0 at h0
      rw [referenceRealLift_fderiv] at h0
      exact h0
    have hX := (mul_eq_zero.mp hx).resolve_left hk.ne'
    have hU : u=(0,u.2) := Prod.ext hX rfl
    rw [hU] at hu
    change fderiv ℝ (referenceRealLift k δ ν ε η μ) p (0,u.2)=0 at hu
    rw [reference_center_derivative] at hu
    have hY : physicalAngularMultiplier δ (liftProjection p)*u.2.1=0 :=
      congrArg (fun h : LiftState => h.2.1) hu
    have hZ' : referenceHeightMultiplier ε (liftProjection p)*u.2.2=0 :=
      congrArg (fun h : LiftState => h.2.2) hu
    exact Prod.ext hX (Prod.ext ((mul_eq_zero.mp hY).resolve_left hθ.ne')
      ((mul_eq_zero.mp hZ').resolve_left hZ.ne'))
  intro u v h
  apply sub_eq_zero.mp
  exact hZero (u-v) (by rw [A.map_sub,h,sub_self])

def HasLiftLocalInverseAt (L : LiftState→LiftState) (p : LiftState) : Prop :=
    Injective (fderiv ℝ L p) ∧
        ∃ e : OpenPartialHomeomorph LiftState LiftState, (e : LiftState→LiftState)=L ∧
          p∈e.source ∧ L p∈e.target ∧ ContDiffAt ℝ 2 e.symm (L p)

set_option maxHeartbeats 900000 in
/-- One positive first-derivative radius (independent of the
height parameter) gives genuine smooth local inverse charts
throughout the lifted upper band. -/
theorem nearby_lift_upper_local_inverse
    (k : ℕ) {δ ν ε η B₀ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8) (hε : 0≤ε)
    (hεB : ε*B₀ < 1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ (μ : ℝ) (L : LiftState→LiftState), ContDiff ℝ 2 L →
      (∀ p : LiftState, p.2.2∈Icc 0 highTop →
        ‖fderiv ℝ L p-fderiv ℝ (referenceRealLift k δ ν ε η μ) p‖≤r) →
      ∀ p : LiftState, p.2.2∈Icc 0 highTop →
        HasLiftLocalInverseAt L p := by
  let X := UpperBandState
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (show IsCompact (physicalWindow 0 highTop)
    from slab_compact 0 highTop)
  let R := referenceRealLift k δ ν ε η 0
  let hR := referenceRealLift_contDiff k δ ν ε η 0
  let hD : LiftDeckEquivariant R := fun j l => ⟨_,referenceRealLift_deck k δ ν ε η 0 j l⟩
  let A : X→LiftOperator := fun x => physicalLiftDerivative R hR hD x.val
  have hA : Continuous A := (physicalLiftDerivative R hR hD).continuous.comp continuous_subtype_val
  let H : X×LiftState→ℝ := fun q => ‖A q.1 q.2‖
  have hH : Continuous H := (Continuous.clm_apply (hA.comp continuous_fst) continuous_snd).norm
  let S : Set (X×LiftState) := univ ×ˢ Metric.sphere 0 1
  have hS : IsCompact S :=
    (isCompact_univ : IsCompact (univ : Set X)).prod (isCompact_sphere _ _)
  let x₀ : X := ⟨liftProjection 0,by change (0:ℝ)∈Icc 0 highTop; norm_num⟩
  have hS' : S.Nonempty := ⟨(x₀,(1,0)), mem_univ _, by
    simp only [Metric.mem_sphere,dist_zero_right,Prod.norm_mk,norm_one,norm_zero,max_eq_left zero_le_one]⟩
  have hPos (q : X×LiftState) (hq : q∈S) : 0 < H q := by
    obtain ⟨p,hp⟩ := liftProjection_openQuotient.surjective q.1.val
    have hpb : p.2.2∈Icc 0 highTop := by
      have ht := q.1.property
      rw [←hp] at ht
      exact ht
    have hNorm : ‖q.2‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hq.2
    have hv : q.2≠0 := by intro hh; rw [hh,norm_zero] at hNorm; exact zero_ne_one hNorm
    apply norm_pos_iff.mpr
    intro he
    change physicalLiftDerivative R hR hD q.1.val q.2=0 at he
    rw [←hp,physicalLiftDerivative_on_lift] at he
    have hI := reference_fderiv_injective_on_upper (k:=k) (ν:=ν) (η:=η) (μ:=0) hδ hδ' hε hεB hB₀ p hpb
    apply hv
    exact hI (he.trans ((fderiv ℝ R p).map_zero).symm)
  obtain ⟨q,hq,hMin⟩ := hS.exists_isMinOn hS' hH.continuousOn
  have hqP := hPos q hq
  refine ⟨H q/2,half_pos hqP,fun μ L hL hNear p hp => ?_⟩
  let M := fderiv ℝ L p
  let x : X := ⟨liftProjection p,hp⟩
  have he : A x=fderiv ℝ (referenceRealLift k δ ν ε η μ) p := by
    rw [show A x=fderiv ℝ R p from physicalLiftDerivative_on_lift R hR hD p]
    exact reference_lift_height_first_eq k δ ν ε η 0 μ p
  have hInj : Injective M := by
    intro a b hab
    by_contra hne
    let u := a-b
    have hu : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let v := ‖u‖⁻¹ • u
    have hv : ‖v‖=1 := by simp only [v,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hu.le),
      inv_mul_cancel₀ hu.ne']
    have hm : M v=0 := by rw [show v=‖u‖⁻¹ • (a-b) by rfl,M.map_smul,M.map_sub,hab,sub_self,smul_zero]
    have hvS : (x,v)∈S := ⟨mem_univ _,by simpa only [Metric.mem_sphere,dist_zero_right] using hv⟩
    have hmn : H q≤‖A x v‖ := hMin hvS
    have hErr := (M-A x).le_opNorm v
    rw [hv,mul_one] at hErr
    have hEq : ‖(M-A x) v‖=‖A x v‖ := by
      change ‖M v-A x v‖=_
      rw [hm,zero_sub,norm_neg]
    rw [hEq] at hErr
    have hClose : ‖M-A x‖≤H q/2 := by rw [he]; exact hNear p hp
    linarith only [hmn,hErr,hClose,hqP]
  let T := (LinearEquiv.ofInjectiveEndo M.toLinearMap hInj).toContinuousLinearEquiv
  have hT : HasFDerivAt L (T : LiftState→L[ℝ] LiftState) p :=
    (hL.differentiable (by norm_num) p).hasFDerivAt
  have hn : (2:WithTop ℕ∞)≠0 := by norm_num
  let e := hL.contDiffAt.toOpenPartialHomeomorph L hT hn
  exact ⟨hInj,e,rfl,hL.contDiffAt.mem_toOpenPartialHomeomorph_source hT hn,
    hL.contDiffAt.image_mem_toOpenPartialHomeomorph_target hT hn,
    hL.contDiffAt.to_localInverse hT hn⟩

/-- A single concrete comparison radius gives the complete
generic plaque subset and the smooth local inverse charts
needed for a subsequent stable-manifold construction. -/
theorem concrete_precritical_plaque_seed_neighborhood
    {δ ν ε η ρ B₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hεB : ε*B₀ < 1)
    (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r : ℝ, 0 < r ∧
      ∀ (μ : ℝ), μ≤0 → |μ|≤ρ →
        ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
          UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
          CompactPlaqueCenterSeed L F hIn δ ε η ∧
            (∀ p : LiftState, p.2.2∈Icc 0 highTop → HasLiftLocalInverseAt L p) := by
  obtain ⟨k₀,h₀⟩ := concrete_precritical_center_neighborhood (ν:=ν) hδ hδ' P hεB hB₀
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨r₁,hr₁,h₁⟩ := h₀ k hk
  obtain ⟨r₂,hr₂,h₂⟩ := nearby_lift_upper_local_inverse k (ν:=ν) (η:=η) hδ.le hδ'
    P.positive_step.le hεB hB₀
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,fun μ hμ hρ L F hL hF hD hSemi hIn hNear => ?_⟩
  have hNear₁ : UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r₁ :=
    ⟨fun p hp => (hNear.map_error p hp).trans (min_le_left _ _),
     fun p hp => (hNear.first_error p hp).trans (min_le_left _ _),
     fun p hp => (hNear.second_error p hp).trans (min_le_left _ _)⟩
  have hNeg := h₁ μ hμ hρ L F hL hF hD hSemi hIn hNear₁
  exact ⟨hNeg.exists_compact_plaque_seed hF hδ P.positive_step P.positive_forcing,
    h₂ μ L hL (fun p hp => (hNear.first_error p hp).trans (min_le_right _ _))⟩

#print axioms nearby_lift_upper_local_inverse
#print axioms concrete_precritical_plaque_seed_neighborhood

end
end BasinCrisis
