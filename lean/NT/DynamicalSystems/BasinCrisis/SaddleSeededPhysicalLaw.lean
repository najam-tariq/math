import NT.DynamicalSystems.BasinCrisis.SupportedStableTransport
import NT.DynamicalSystems.BasinCrisis.PerturbedPlaqueAttraction
import NT.DynamicalSystems.BasinCrisis.UnstablePrefixInputLaw

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal BasinCrisis

noncomputable section

/-- A complete piece really comes from one increasing interval of the
original seed, including its two endpoints. -/
theorem SeedPresentPiece.input_chart
    {L : LiftState→LiftState} {z : CenterVector} {lo hi : ℝ} {n : ℕ}
    {q : C(PlaqueInterval,BandState lo hi)} {W : SeedInterval} (h : SeedPresentPiece L z lo hi n q W)
    (hMono : StrictMono (fun t : ℝ => ((L^[n]) (t,z)).1)) :
    ∃ (j : ℤ) (a : C(PlaqueInterval,ℝ)), StrictMono a ∧ MapsTo a univ (Icc W.left W.right) ∧
      ∀ t, ((L^[n]) (a t,z)).1=(j:ℝ)+t.val ∧
        (q t).val=liftProjection ((L^[n]) (a t,z)) := by
  obtain ⟨j,hj,inv,hinv,hq⟩ := h
  let g (t : ℝ) := ((L^[n]) (t,z)).1
  have hInv : StrictMono inv := by
    intro a b hab
    exact hMono.lt_iff_lt.mp (by rwa [hinv,hinv])
  have hSurj : Surjective inv := fun x => ⟨g x,hMono.injective (hinv (g x))⟩
  let a : C(PlaqueInterval,ℝ) :=
    ⟨fun t => inv ((j:ℝ)+t.val),
      (hInv.monotone.continuous_of_surjective hSurj).comp (continuous_const.add continuous_subtype_val)⟩
  have hj' := Finset.mem_Ico.mp hj
  change ⌈g W.left⌉≤j ∧ j<⌊g W.right⌋ at hj'
  have hLo : g W.left≤(j:ℝ) := (Int.le_ceil _).trans (by exact_mod_cast hj'.1)
  have hj₁ : j+1≤⌊g W.right⌋ := by omega
  have hHi : (j:ℝ)+1≤g W.right := (by exact_mod_cast hj₁ : (j:ℝ)+1≤(⌊g W.right⌋:ℤ)).trans (Int.floor_le _)
  refine ⟨j,a,fun x y hxy => hInv (by linarith only [(show x.val<y.val from hxy)]),fun t _ => ?_,
    fun t => ⟨hinv _,hq t⟩⟩
  · refine ⟨hMono.le_iff_le.mp ?_,hMono.le_iff_le.mp ?_⟩
    · change g W.left≤g (inv ((j:ℝ)+t.val))
      simp only [g,hinv]
      linarith only [hLo,t.property.1]
    · change g (inv ((j:ℝ)+t.val))≤g W.right
      simp only [g,hinv]
      linarith only [hHi,t.property.2]

/-- Every tail approximant has an increasing parametrization in the
prescribed seed window, with the exact integer lift of its unit width. -/
theorem seedTailCharts_uniform_lifted_piece
    {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L) {z : CenterVector} {lo hi : ℝ}
    {K : Set LiftState} {Λ A B H : ℝ} (D : HorizontalConeJetBounds L K Λ A B H)
    (hK : ∀ n t, (L^[n]) (t,z)∈K) {W : SeedInterval}
    {Γ : HistoryCharts (BandState lo hi)} {N : ℕ} (hΓ : Γ∈seedTailCharts L z lo hi N W)
    {ε : ℝ} (hε : 0<ε) :
    ∃ n≥N, ∃ (j : ℤ) (a : C(PlaqueInterval,ℝ)),
      StrictMono a ∧ MapsTo a univ (Icc W.left W.right) ∧
      ∀ t, ((L^[n]) (a t,z)).1=(j:ℝ)+t.val ∧
        dist (liftProjection ((L^[n]) (a t,z))) (((Γ 0).1 t).val)<ε := by
  obtain ⟨n,hn,q,hq,hDist⟩ := seedTailCharts_uniform_approx hΓ hε
  obtain ⟨J,C,hC,h₀,hg,hStep,hJ,hLog⟩ := lifted_horizontal_jacobian L hL D z hK
  have hDer := (horizontal_iterate_log_distortion _ J D.expander hC h₀ hg hStep hJ hLog).1
  have hMono : StrictMono (fun t : ℝ => ((L^[n]) (t,z)).1) :=
    strictMono_of_deriv_pos (fun t => (pow_pos (zero_lt_one.trans D.expander) n).trans_le (hDer n t))
  obtain ⟨j,a,hA,hIn,hEq⟩ := hq.input_chart hMono
  refine ⟨n,hn,j,a,hA,hIn,fun t => ⟨(hEq t).1,?_⟩⟩
  rw [←(hEq t).2]
  exact hDist t

/-- A physical law whose selected complete plaque is a limit of forward arcs of
any horizontal seed interval through the actual continued saddle. On the same map,
each qualifying length-two plaque has an interior point converging to that
saddle. The conclusion does not transfer the basin fraction to these plaques. -/
theorem concrete_precritical_saddle_seeded_physical_law
    {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ≤1/8) (hν : δ/(8*π)≤ν) (hν' : ν<δ/(4*π))
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀)
    (hμ : μ≤0) (hμρ : |μ|≤ρ) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r : ℝ, 0<r ∧
      ∀ (L : LiftState→LiftState) (F : State→State) (hL : ContDiff ℝ 2 L) (hF : Continuous F),
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
        UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
        ∃ p : LiftState, p.1∈Ioo (0:ℝ) 1 ∧ p.2.2∈Ioo 0 highTop ∧
          L p=p+deckTranslation (k:ℤ) 0 ∧ F (liftProjection p)=liftProjection p ∧
          LiftedSaddleSplit (fderiv ℝ L p) ∧ HasLocalUnstableLiftGraph L p (k:ℤ) ∧
          HasShrinkingUnstableSeedPrefixes L F p (k:ℤ) (4*(k:ℤ)+1) ∧
          HasWeakUnstableSeedRecords L F hL.continuous hF p (k:ℤ) ∧
          (∀ a : ℝ, ∀ z : ℝ→UpperSheetCenter, ContinuousOn z (Icc a (a+2)) →
            (∀ x∈Icc a (a+2), ∀ y∈Icc a (a+2), dist (z x).1 (z y).1≤(δ/320)*|x-y|) →
            ∃ x∈Ioo a (a+2),
              Tendsto (fun n : ℕ => (F^[n]) (upperSheetPoint (x:Circle) (z x))) atTop
                (𝓝 (liftProjection p))) ∧
          ∀ W : SeedInterval, p.1∈Ioo W.left W.right →
          ∃ D : RealizedBandCenterLaw L F 0 highTop hIn,
            D.source=CenterChartSource.horizontal L 0 highTop p.2 W ∧ SupportedStablePlaqueFor D δ ε η ∧
            let m := D.law.map measurable_subtype_coe.aemeasurable
            Ergodic F (m : Measure State) ∧ 0 < (volume : Measure State) (forwardBasin F m) := by
  obtain ⟨k₁,h₁⟩ := perturbed_plaques_access_continued_quarter P hδ hδ' hν hν' hεB hB₀ hμ hμρ
  obtain ⟨k₂,h₂⟩ := concrete_precritical_pos_physical_basin_from_seed (ν:=ν) hδ hδ' P hεB hB₀
  refine ⟨max k₁ k₂,fun k hk => ?_⟩
  obtain ⟨r₁,hr₁,ha⟩ := h₁ k ((le_max_left _ _).trans hk)
  obtain ⟨r₂,hr₂,hb⟩ := h₂ k ((le_max_right _ _).trans hk)
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,fun L F hL hF hDeck hLift hIn hNear => ?_⟩
  have smaller (s : ℝ) (hs : min r₁ r₂ ≤ s) :
      UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop s :=
    ⟨fun q hq => (hNear.map_error q hq).trans hs,
     fun q hq => (hNear.first_error q hq).trans hs,
     fun q hq => (hNear.second_error q hq).trans hs⟩
  obtain ⟨p,hpx,hpz,hShift,hFix,hSaddle,hUnstable,hAccess⟩ := ha L F hL hDeck hLift hIn (smaller r₁ (min_le_left _ _))
  have hExact (i : ℤ) (q : LiftState) :
      L (q+deckTranslation i 0)=L q+deckTranslation ((4*(k:ℤ)+1)*i) 0 := by
    simpa only [deckTranslation,Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat,Int.cast_natCast]
      using nearby_lift_exact_deck hDeck hNear.map_error i 0 q
  have hPrefix := hUnstable.shrinking_horizontal_seed_prefixes hLift hExact
  have hRecords := hPrefix.exists_future_record_limit hL.continuous hF hLift
  refine ⟨p,hpx,hpz,hShift,hFix,hSaddle,hUnstable,hPrefix,hRecords,hAccess,fun W _ => ?_⟩
  obtain ⟨D,hSeed,hPlaque,hVol⟩ := hb μ hμ hμρ L F hL hF hDeck hLift hIn
    (smaller r₂ (min_le_right _ _)) p.2 (Ioo_subset_Icc_self hpz) W
  exact ⟨D,hSeed,hPlaque.to_supported hF hLift,
    D.physical_law_ergodic hF.measurable,hVol⟩

#print axioms SeedPresentPiece.input_chart
#print axioms seedTailCharts_uniform_lifted_piece
#print axioms concrete_precritical_saddle_seeded_physical_law

end
end BasinCrisis
