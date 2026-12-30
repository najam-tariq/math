import NT.DynamicalSystems.BasinCrisis.ShiftedCenterCosts
import NT.DynamicalSystems.BasinCrisis.CoupledLocalInverse

namespace BasinCrisis

open Function Set Real Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction BasinCrisis

noncomputable section

theorem RealizedBandCenterLaw.field_injective_of_lift {L : LiftState→LiftState} {F : State→State}
    {lo hi : ℝ} {hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi)}
    (D : RealizedBandCenterLaw L F lo hi hIn)
    (hI : ∀ p : LiftState, p.2.2∈Icc lo hi → Injective (fderiv ℝ L p))
    (x : BandState lo hi) : Injective (D.field x) := by
  obtain ⟨p,hp⟩ := liftProjection_openQuotient.surjective x.val
  have hpb : p.2.2∈Icc lo hi := by
    have ht := x.property
    rw [←hp] at ht
    exact ht
  have he : (⟨liftProjection p,hpb⟩ : BandState lo hi)=x := Subtype.ext hp
  have hReal (v : CenterVector) :
      fderiv ℝ L p (D.slope x v,v)=
        (D.slope (bandDynamics F lo hi hIn x) (D.field x v),D.field x v) := by
    simpa only [iterate_one,iterate_zero_apply,centerBlockProduct,ContinuousLinearMap.comp_id,he]
      using D.realizes p hpb 1 v
  intro u v huv
  have hh : fderiv ℝ L p (D.slope x u,u)=fderiv ℝ L p (D.slope x v,v) := by
    rw [hReal,hReal,huv]
  exact congrArg Prod.snd (hI p hpb hh)

theorem uniform_center_conorm {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (A : C(X,CenterVector→L[ℝ] CenterVector)) (hI : ∀ x, Injective (A x)) :
    ∃ r : ℝ, 0<r ∧ r≤1 ∧ ∀ x v, r*‖v‖≤‖A x v‖ := by
  let S : Set (X×CenterVector) := univ ×ˢ Metric.sphere 0 1
  let g (q : X×CenterVector) := ‖A q.1 q.2‖
  have hC : Continuous g :=
    ((A.continuous.comp continuous_fst).clm_apply continuous_snd).norm
  have hS : IsCompact S := isCompact_univ.prod (isCompact_sphere _ _)
  have hS' : S.Nonempty := ⟨(Classical.choice inferInstance,(1,0)),mem_univ _,by
    simp only [Metric.mem_sphere,dist_zero_right,Prod.norm_mk,norm_one,norm_zero,max_eq_left zero_le_one]⟩
  obtain ⟨p,hp,hMin⟩ := hS.exists_isMinOn hS' hC.continuousOn
  have hNorm : ‖p.2‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hp.2
  have hg : 0 < g p := by
    apply norm_pos_iff.mpr
    intro hz
    have he := hI p.1 (hz.trans (ContinuousLinearMap.map_zero (A p.1)).symm)
    rw [he,norm_zero] at hNorm
    exact zero_ne_one hNorm
  let r := min 1 (g p)
  refine ⟨r,lt_min zero_lt_one hg,min_le_left _ _,fun x v => ?_⟩
  by_cases hv : v=0
  · simp [hv]
  have hv' := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖=1 := by
    simp only [w,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hv'.le),inv_mul_cancel₀ hv'.ne']
  have hW : (x,w)∈S := ⟨mem_univ _,by simpa only [Metric.mem_sphere,dist_zero_right] using hw⟩
  have hh : r≤‖A x w‖ := (min_le_right _ _).trans (hMin hW)
  rw [show ‖A x w‖=‖A x v‖/‖v‖ by
    rw [show w=‖v‖⁻¹ • v by rfl,ContinuousLinearMap.map_smul,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hv'.le),div_eq_mul_inv,mul_comm]] at hh
  exact (le_div_iff₀ hv').mp hh

/-- A complete plaque has a positive-length compact subset
whose points are generic for the same law, with a common
contraction estimate starting at every age of the forward orbit. -/
def TemperedPlaqueSeedFor {L : LiftState→LiftState} {F : State→State}
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    (D : RealizedBandCenterLaw L F 0 highTop hIn) (δ ε η delay : ℝ) : Prop :=
  ∃ (Γ : HistoryCharts UpperBandState)
    (K : Set PlaqueInterval) (C : ℝ),
    let gamma := min (δ^2/16) (ε^2*η)/8
    let G := bandDynamics F 0 highTop hIn
    Γ∈chartWrapSet (bandHorizontal 0 highTop) ∧
    (∀ i, Γ∈chartGoodAt G D.backward_expansion i) ∧
    (∀ i, Γ∈D.source.tail i) ∧
    0<gamma ∧ 0<C ∧ IsCompact K ∧ 0<(unitPlaqueLength : Measure PlaqueInterval) K ∧
    ∀ t : PlaqueInterval, t∈K → t.val∈Ioo (0:ℝ) 1 ∧ ((Γ 0).1 t)∈forwardBasin G D.law ∧
      ((Γ 0).1 t)∈(D.law : Measure UpperBandState).support ∧
      ∀ (j n : ℕ) (p : LiftState) (hp : p.2.2∈Icc 0 highTop),
        liftProjection p=((G^[j]) ((Γ 0).1 t)).val →
        ‖D.liftOperator p hp n‖≤C*exp (delay*(j:ℝ)-gamma*(n:ℝ))

def TemperedPlaqueSeed (L : LiftState→LiftState) (F : State→State)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (δ ε η delay : ℝ) : Prop :=
  ∃ D : RealizedBandCenterLaw L F 0 highTop hIn, TemperedPlaqueSeedFor D δ ε η delay

set_option maxHeartbeats 1300000 in
theorem RealizedBandCenterLaw.exists_tempered_plaque_seed {L : LiftState→LiftState}
    {F : State→State} (hF : Continuous F)
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {δ ε η delay : ℝ} (hδ : 0<δ) (hε : 0<ε) (hη : 0<η) (hDelay : 0<delay)
    (hI : ∀ p : LiftState, p.2.2∈Icc 0 highTop → Injective (fderiv ℝ L p))
    (D : RealizedBandCenterLaw L F 0 highTop hIn) {rate : ℝ}
    (hr : rate < -(min (δ^2/16) (ε^2*η))/2)
    (hRate : ∀ᵐ x ∂(D.law : Measure (BandState 0 highTop)),
      Tendsto (fun n => log ‖centerBlockProduct (bandDynamics F 0 highTop hIn) D.field n x‖/(n:ℝ))
        atTop (𝓝 rate)) :
    TemperedPlaqueSeedFor D δ ε η delay := by
  let X := UpperBandState
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (show IsCompact (physicalWindow 0 highTop)
    from slab_compact 0 highTop)
  letI : Nonempty X := ⟨⟨liftProjection 0,by change (0:ℝ)∈Icc 0 highTop; norm_num⟩⟩
  let G : C(X,X) := ⟨bandDynamics F 0 highTop hIn,bandDynamics_cont F hF 0 highTop hIn⟩
  let gamma := min (δ^2/16) (ε^2*η)/8
  have hG : 0<gamma := by dsimp [gamma]; positivity
  have hMargin : rate < -2*gamma := by dsimp [gamma] at *; linarith only [hr,hG]
  let tol := min (delay/2) gamma
  have ht : 0<tol := lt_min (half_pos hDelay) hG
  have htG : tol≤gamma := min_le_right _ _
  have htD : 2*tol≤delay := by
    have htd : tol≤delay/2 := min_le_left _ _
    linarith only [htd]
  obtain ⟨r,hr₀,hr₁,hrA⟩ := uniform_center_conorm D.field (D.field_injective_of_lift hI)
  let M := max 1 ‖BoundedContinuousFunction.mkOfCompact D.field‖
  have hM : 1≤M := le_max_left _ _
  have hM₀ : 0<M := zero_lt_one.trans_le hM
  have hMA : ∀ x, ‖D.field x‖≤M := fun x =>
    ((BoundedContinuousFunction.mkOfCompact D.field).norm_coe_le_norm x).trans (le_max_right _ _)
  let P (n : ℕ) := centerBlockProduct G D.field n
  let a (n : ℕ) (x : X) := log ‖P n x‖
  let ell := log r
  let cap := log M-log r
  have hCap : 0≤cap := sub_nonneg.mpr (log_le_log hr₀ (hr₁.trans hM))
  have hb (n : ℕ) (x : X) := centerBlockProduct_norm_bounds G D.field hr₀.le hM₀.le hrA hMA n x
  have hp (n : ℕ) (x : X) : 0<‖P n x‖ := (pow_pos hr₀ n).trans_le (hb n x).1
  have hP (n : ℕ) : Continuous (P n) :=
    (centerBlockProduct_continuous (X:=X) (Z:=CenterVector) n).comp
      ((continuous_const (y:=(G,D.field))).prodMk continuous_id)
  have ha (n : ℕ) : Continuous (a n) := (hP n).norm.log (fun x => (hp n x).ne')
  have hLo (n : ℕ) (x : X) : (n:ℝ)*ell≤a n x := by
    change (n:ℝ)*log r≤log ‖P n x‖
    rw [←log_pow]
    exact log_le_log (pow_pos hr₀ n) (hb n x).1
  have hHi (n : ℕ) (x : X) : a n x≤(n:ℝ)*(ell+cap) := by
    change log ‖P n x‖≤(n:ℝ)*(log r+(log M-log r))
    rw [show log r+(log M-log r)=log M by ring,←log_pow]
    exact log_le_log (hp n x) (hb n x).2
  have hSub (i j : ℕ) (x : X) : a (i+j) x≤a i x+a j ((G^[i]) x) := by
    change log ‖centerBlockProduct G D.field (i+j) x‖≤log ‖P i x‖+log ‖P j ((G^[i]) x)‖
    rw [centerBlockProduct_split,add_comm,←log_mul (hp j _).ne' (hp i _).ne']
    exact log_le_log (by rw [←centerBlockProduct_split]; exact hp _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _)
  have hAE := shifted_cost_bound_of_rate G a ha D.law D.ergodic hCap hLo hHi hSub
    ht htG hMargin hRate
  let S (N : ℕ) : Set X := forwardBasin G D.law ∩
    ((D.law : Measure X).support ∩ ⋂ j : ℕ, ⋂ n : ℕ, {x | a n ((G^[j]) x)≤(N:ℝ)+delay*(j:ℝ)-gamma*(n:ℝ)})
  have hS (N : ℕ) : MeasurableSet (S N) := by
    refine (forwardBasin_measurable G.continuous.measurable D.law).inter
      ((D.law : Measure X).isClosed_support.measurableSet.inter ?_)
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun n =>
      measurableSet_le ((ha n).comp (G.continuous.iterate j)).measurable measurable_const
  have hSup : ∀ᵐ x ∂(D.law : Measure X), x∈(D.law : Measure X).support := Measure.support_mem_ae
  have hFull : ∀ᵐ x ∂(D.law : Measure X), ∃ N, x∈S N := by
    filter_upwards [forward_orbit_empirical_ae D.ergodic,hSup,hAE] with x hx hs hC'
    obtain ⟨C,_,hC'⟩ := hC'
    obtain ⟨N,hN⟩ := exists_nat_gt C
    refine ⟨N,hx,hs,mem_iInter.mpr fun j => mem_iInter.mpr fun n => ?_⟩
    have hd := mul_le_mul_of_nonneg_right htD (Nat.cast_nonneg j)
    have hh := hC' j n
    change a n ((G^[j]) x)≤(N:ℝ)+delay*(j:ℝ)-gamma*(n:ℝ)
    linarith only [hh,hd,hN]
  obtain ⟨Γ,K,N,hW,hH,hTail,hKc,hKm,hK⟩ := D.exists_compact_plaque_subset S hS hFull
  refine ⟨Γ,K,exp (N:ℝ),hW,hH,hTail,hG,exp_pos _,hKc,hKm,fun t ht' => ?_⟩
  obtain ⟨hi,hh⟩ := hK t ht'
  refine ⟨hi,hh.1,hh.2.1,fun j n p hp' hpProj => ?_⟩
  rw [realized_center_operator_norm,←exp_add]
  have he : (⟨liftProjection p,hp'⟩ : X)=((G^[j]) ((Γ 0).1 t)) := Subtype.ext hpProj
  rw [he]
  have hB := mem_iInter.mp (mem_iInter.mp hh.2.2 j) n
  have hB' : log ‖P n ((G^[j]) ((Γ 0).1 t))‖≤(N:ℝ)+delay*(j:ℝ)-gamma*(n:ℝ) := hB
  rw [add_sub_assoc] at hB'
  exact (log_le_iff_le_exp (hp _ _)).mp hB'

theorem NegativeRealizedCenter.exists_tempered_plaque_seed {L : LiftState→LiftState}
    {F : State→State} (hF : Continuous F)
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {δ ε η delay : ℝ} (hδ : 0<δ) (hε : 0<ε) (hη : 0<η) (hDelay : 0<delay)
    (hI : ∀ p : LiftState, p.2.2∈Icc 0 highTop → Injective (fderiv ℝ L p))
    (h : NegativeRealizedCenter L F hIn δ ε η) :
    TemperedPlaqueSeed L F hIn δ ε η delay := by
  obtain ⟨D,rate,hr,hRate⟩ := h
  exact ⟨D,D.exists_tempered_plaque_seed hF hδ hε hη hDelay hI hr hRate⟩

/-- Uniform in the precritical parameter after imposing upper-band
trapping. The tolerance in the starting age can be arbitrarily small. -/
theorem concrete_precritical_tempered_plaque_neighborhood_for_source
    {δ ν ε η ρ B₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hεB : ε*B₀ < 1)
    (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, 321≤k₀ ∧ ∀ k≥k₀, ∃ r : ℝ, 0 < r ∧
      ∀ (μ : ℝ), μ≤0 → |μ|≤ρ →
        ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
          UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
          ∀ Q : CenterChartSource L 0 highTop→Prop,
            UpperBandSourceSupply L F hIn (4*(k:ℝ)) (4*δ/(4*(k:ℝ)-1)) Q →
            ∀ delay : ℝ, 0<delay →
              ∃ D : RealizedBandCenterLaw L F 0 highTop hIn,
                Q D.source ∧ D.HasNegativeCenterRate δ ε η ∧ TemperedPlaqueSeedFor D δ ε η delay := by
  obtain ⟨k₀,h321,h₀⟩ := concrete_precritical_center_neighborhood_for_source (ν:=ν) hδ hδ' P hεB hB₀
  refine ⟨k₀,h321,fun k hk => ?_⟩
  obtain ⟨r₁,hr₁,h₁⟩ := h₀ k hk
  obtain ⟨r₂,hr₂,h₂⟩ := nearby_lift_upper_local_inverse k (ν:=ν) (η:=η) hδ.le hδ'
    P.positive_step.le hεB hB₀
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,fun μ hμ hρ L F hL hF hD hSemi hIn hNear Q hSup delay hDelay => ?_⟩
  have hNear₁ : UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r₁ :=
    ⟨fun p hp => (hNear.map_error p hp).trans (min_le_left _ _),
     fun p hp => (hNear.first_error p hp).trans (min_le_left _ _),
     fun p hp => (hNear.second_error p hp).trans (min_le_left _ _)⟩
  obtain ⟨D,hSeed,rate,hr,hRate⟩ := h₁ μ hμ hρ L F hL hF hD hSemi hIn hNear₁ Q hSup
  have hI := h₂ μ L hL (fun p hp => (hNear.first_error p hp).trans (min_le_right _ _))
  exact ⟨D,hSeed,⟨rate,hr,hRate⟩,D.exists_tempered_plaque_seed hF hδ P.positive_step P.positive_forcing hDelay
    (fun p hp => (hI p hp).1) hr hRate⟩

theorem concrete_precritical_tempered_plaque_neighborhood_from_seed
    {δ ν ε η ρ B₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hεB : ε*B₀ < 1)
    (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r : ℝ, 0 < r ∧
      ∀ (μ : ℝ), μ≤0 → |μ|≤ρ →
        ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
          UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
          ∀ (z : CenterVector), z.2∈Icc 0 highTop →
            ∀ (W : SeedInterval) (delay : ℝ), 0<delay →
              ∃ D : RealizedBandCenterLaw L F 0 highTop hIn,
                D.source=CenterChartSource.horizontal L 0 highTop z W ∧ TemperedPlaqueSeedFor D δ ε η delay := by
  obtain ⟨k₀,h321,h⟩ := concrete_precritical_tempered_plaque_neighborhood_for_source (ν:=ν) hδ hδ' P hεB hB₀
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨r,hr,hn⟩ := h k hk
  refine ⟨min r δ,lt_min hr hδ,fun μ hμ hμρ L F hL hF hDeck hLift hIn hNear z hz W delay hDelay => ?_⟩
  have hJet : UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r :=
    ⟨fun p hp => (hNear.map_error p hp).trans (min_le_left _ _),
     fun p hp => (hNear.first_error p hp).trans (min_le_left _ _),
     fun p hp => (hNear.second_error p hp).trans (min_le_left _ _)⟩
  obtain ⟨D,hS,_,hRest⟩ := hn μ hμ hμρ L F hL hF hDeck hLift hIn hJet _
    (horizontal_upperBand_source_supply (by omega : 2≤k) hδ.le hδ' ν ε η μ hL hF hLift hIn
      (fun p hp => (hNear.first_error p hp).trans (min_le_right _ _)) z hz W) delay hDelay
  exact ⟨D,hS,hRest⟩

theorem concrete_precritical_tempered_plaque_neighborhood
    {δ ν ε η ρ B₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hεB : ε*B₀ < 1)
    (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r : ℝ, 0 < r ∧
      ∀ (μ : ℝ), μ≤0 → |μ|≤ρ →
        ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
          UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
          ∀ delay : ℝ, 0<delay → TemperedPlaqueSeed L F hIn δ ε η delay := by
  obtain ⟨k₀,h⟩ := concrete_precritical_tempered_plaque_neighborhood_from_seed (ν:=ν) hδ hδ' P hεB hB₀
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨r,hr,hn⟩ := h k hk
  refine ⟨r,hr,fun μ hμ hμρ L F hL hF hDeck hLift hIn hNear delay hDelay => ?_⟩
  obtain ⟨D,_,hD⟩ := hn μ hμ hμρ L F hL hF hDeck hLift hIn hNear (0,0) (by norm_num) SeedInterval.unit delay hDelay
  exact ⟨D,hD⟩

#print axioms RealizedBandCenterLaw.field_injective_of_lift
#print axioms uniform_center_conorm
#print axioms RealizedBandCenterLaw.exists_tempered_plaque_seed
#print axioms NegativeRealizedCenter.exists_tempered_plaque_seed
#print axioms concrete_precritical_tempered_plaque_neighborhood_for_source
#print axioms concrete_precritical_tempered_plaque_neighborhood_from_seed
#print axioms concrete_precritical_tempered_plaque_neighborhood

end
end BasinCrisis
