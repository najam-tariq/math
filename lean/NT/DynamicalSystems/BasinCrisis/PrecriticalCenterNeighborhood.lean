import NT.DynamicalSystems.BasinCrisis.ConcretePrecriticalCenter

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology BoundedContinuousFunction BasinCrisis

noncomputable section

def RealizedBandCenterLaw.HasNegativeCenterRate {L : LiftState→LiftState} {F : State→State}
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    (D : RealizedBandCenterLaw L F 0 highTop hIn) (δ ε η : ℝ) : Prop :=
  ∃ rate : ℝ, rate < -(min (δ^2/16) (ε^2*η))/2 ∧
    ∀ᵐ x ∂(D.law : Measure (BandState 0 highTop)),
      Tendsto (fun n => log ‖centerBlockProduct (bandDynamics F 0 highTop hIn) D.field n x‖/(n:ℝ))
        atTop (𝓝 rate)

def NegativeRealizedCenter (L : LiftState→LiftState) (F : State→State)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (δ ε η : ℝ) : Prop :=
  ∃ D : RealizedBandCenterLaw L F 0 highTop hIn, D.HasNegativeCenterRate δ ε η

def NegativeRealizedCenterForSource (L : LiftState→LiftState) (F : State→State)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (δ ε η : ℝ) (Q : CenterChartSource L 0 highTop→Prop) : Prop :=
  ∃ D : RealizedBandCenterLaw L F 0 highTop hIn, Q D.source ∧ D.HasNegativeCenterRate δ ε η

def NegativeRealizedCenterFromSeed (L : LiftState→LiftState) (F : State→State)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (δ ε η : ℝ) (z : CenterVector) (W : SeedInterval) : Prop :=
  NegativeRealizedCenterForSource L F hIn δ ε η
    (fun Q => Q=CenterChartSource.horizontal L 0 highTop z W)

set_option maxHeartbeats 1200000 in
/-- An open C² neighborhood works uniformly for the compact
precritical height-parameter interval, for lifts whose
physical maps trap the stated upper band. The center fields
and ergodic plaque laws are obtained from the actual lifts. -/
theorem concrete_precritical_center_neighborhood_for_source
    {δ ν ε η ρ B₀ : ℝ} (hδ : 0 < δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hεB : ε*B₀ < 1)
    (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, 321≤k₀ ∧ ∀ k≥k₀, ∃ r : ℝ, 0 < r ∧
      ∀ (μ : ℝ), μ≤0 → |μ|≤ρ →
        ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
          UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
          ∀ (Q : CenterChartSource L 0 highTop→Prop),
            UpperBandSourceSupply L F hIn (4*(k:ℝ)) (4*δ/(4*(k:ℝ)-1)) Q →
            NegativeRealizedCenterForSource L F hIn δ ε η Q := by
  obtain ⟨k₀,h321,hMain⟩ := concrete_precritical_negative_center_sequence_of_joint_sources (ν:=ν) hδ hδ' P hεB hB₀
  refine ⟨k₀,h321,fun k hk => ?_⟩
  by_contra hFail
  let r (n : ℕ) := min δ (1/((n:ℝ)+1))
  have hr (n : ℕ) : 0 < r n := lt_min hδ (by positivity)
  have hr₀ : Tendsto r atTop (𝓝 0) := by
    simpa only [r,min_eq_right hδ.le] using
      (tendsto_const_nhds (x:=δ)).min tendsto_one_div_add_atTop_nhds_zero_nat
  have hBad (n : ℕ) :
      ∃ (μ : ℝ), μ≤0 ∧ |μ|≤ρ ∧
        ∃ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L ∧ Continuous F ∧
        LiftDeckEquivariant L ∧ Semiconj liftProjection L F ∧
        ∃ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
          UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop (r n) ∧
          ∃ Q : CenterChartSource L 0 highTop→Prop,
            UpperBandSourceSupply L F hIn (4*(k:ℝ)) (4*δ/(4*(k:ℝ)-1)) Q ∧
            ¬NegativeRealizedCenterForSource L F hIn δ ε η Q := by
    have h := fun hAll => hFail ⟨r n,hr n,hAll⟩
    have h' : ¬ (∀ (μ : ℝ), μ≤0 → |μ|≤ρ →
        ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
          LiftDeckEquivariant L → Semiconj liftProjection L F →
          ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
            UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop (r n) →
            ∀ (Q : CenterChartSource L 0 highTop→Prop),
              UpperBandSourceSupply L F hIn (4*(k:ℝ)) (4*δ/(4*(k:ℝ)-1)) Q →
              NegativeRealizedCenterForSource L F hIn δ ε η Q) := h
    push Not at h'
    exact h'
  choose μs hμs hμρ Ls Fs hLs hFs hDeck hLift hIn hNear Qs hSupply hFalse using hBad
  have hMem (n : ℕ) : μs n∈Icc (-ρ) 0 := ⟨(abs_le.mp (hμρ n)).1,hμs n⟩
  obtain ⟨μ,hμ,φ,hφ,hLim⟩ := isCompact_Icc.tendsto_subseq hMem
  have hφ' : Tendsto φ atTop atTop := hφ.tendsto_atTop
  let R (n : ℕ) := r (φ n)+|ε*(μ-μs (φ n))|
  have hR (n : ℕ) : 0≤R n := add_nonneg (hr (φ n)).le (abs_nonneg _)
  have hR₀ : Tendsto R atTop (𝓝 0) := by
    have hm : Tendsto (fun n => μ-μs (φ n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,sub_self] using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => μ) atTop (𝓝 μ)).sub hLim)
    simpa only [R,Function.comp_def,mul_zero,abs_zero,add_zero] using
      (hr₀.comp hφ').add (hm.const_mul ε).abs
  have hSmall : ∀ᶠ n in atTop, R n < δ := hR₀.eventually (gt_mem_nhds hδ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hSmall
  let ψ (n : ℕ) := φ (N+n)
  have hψ : Tendsto (fun n : ℕ => N+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id
  have hμlim : |μ|≤ρ := abs_le.mpr ⟨hμ.1,hμ.2.trans P.positive_window.le⟩
  obtain ⟨D,hSeed,hRate⟩ := hMain k hk μ hμ.2 hμlim
    (fun n => Ls (ψ n)) (fun n => Fs (ψ n)) (fun n => hLs (ψ n)) (fun n => hFs (ψ n))
    (fun n => hDeck (ψ n)) (fun n => hLift (ψ n)) (fun n => hIn (ψ n))
    (fun n => Qs (ψ n)) (fun n => hSupply (ψ n))
    (fun n => R (N+n)) (fun n => hR (N+n)) (fun n => (hN (N+n) (Nat.le_add_right N n)).le)
    (hR₀.comp hψ) (fun n => (hNear (ψ n)).shift_reference_height (μ':=μ))
  obtain ⟨n,hn⟩ := hRate.exists
  exact hFalse (ψ n) ⟨D n,hSeed n,hn⟩

theorem concrete_precritical_center_neighborhood_from_seed
    {δ ν ε η ρ B₀ : ℝ} (hδ : 0 < δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hεB : ε*B₀ < 1)
    (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r : ℝ, 0 < r ∧
      ∀ (μ : ℝ), μ≤0 → |μ|≤ρ →
        ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
          UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
          ∀ (z : CenterVector), z.2∈Icc 0 highTop →
            ∀ W : SeedInterval, NegativeRealizedCenterFromSeed L F hIn δ ε η z W := by
  obtain ⟨k₀,h321,h⟩ := concrete_precritical_center_neighborhood_for_source (ν:=ν) hδ hδ' P hεB hB₀
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨r,hr,hn⟩ := h k hk
  refine ⟨min r δ,lt_min hr hδ,fun μ hμ hμρ L F hL hF hDeck hLift hIn hNear z hz W => ?_⟩
  have hJet : UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r :=
    ⟨fun p hp => (hNear.map_error p hp).trans (min_le_left _ _),
     fun p hp => (hNear.first_error p hp).trans (min_le_left _ _),
     fun p hp => (hNear.second_error p hp).trans (min_le_left _ _)⟩
  exact hn μ hμ hμρ L F hL hF hDeck hLift hIn hJet _
    (horizontal_upperBand_source_supply (by omega : 2≤k) hδ.le hδ' ν ε η μ hL hF hLift hIn
      (fun p hp => (hNear.first_error p hp).trans (min_le_right _ _)) z hz W)

theorem concrete_precritical_center_neighborhood
    {δ ν ε η ρ B₀ : ℝ} (hδ : 0 < δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hεB : ε*B₀ < 1)
    (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r : ℝ, 0 < r ∧
      ∀ (μ : ℝ), μ≤0 → |μ|≤ρ →
        ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
          UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
          NegativeRealizedCenter L F hIn δ ε η := by
  obtain ⟨k₀,h⟩ := concrete_precritical_center_neighborhood_from_seed (ν:=ν) hδ hδ' P hεB hB₀
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨r,hr,hn⟩ := h k hk
  refine ⟨r,hr,fun μ hμ hμρ L F hL hF hDeck hLift hIn hNear => ?_⟩
  obtain ⟨D,_,hRate⟩ := hn μ hμ hμρ L F hL hF hDeck hLift hIn hNear (0,0) (by norm_num) SeedInterval.unit
  exact ⟨D,hRate⟩

#print axioms concrete_precritical_center_neighborhood_for_source
#print axioms concrete_precritical_center_neighborhood_from_seed
#print axioms concrete_precritical_center_neighborhood

end
end BasinCrisis
