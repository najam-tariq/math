import NT.DynamicalSystems.BasinCrisis.UnstablePrefixJointLimit
import NT.DynamicalSystems.BasinCrisis.CoupledErgodicHistory

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction BasinCrisis

noncomputable section

set_option maxHeartbeats 1800000 in
/-- The exact unstable seed observations, with their actual limiting input
probability, select an invariant joint history law. Its charts retain
every tail of complete forward arcs of the same unstable graph. -/
theorem unstable_invariant_joint_plaque_law
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L) (hF : Continuous F)
    (hLift : Semiconj liftProjection L F) {M : ℤ}
    (hDeck : ∀ d q, L (q+deckTranslation d 0)=L q+deckTranslation (M*d) 0)
    (lo hi : ℝ) (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H Hₓ : ℝ} (D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    (hHₓ : 0≤Hₓ)
    (hHorizontal : ∀ y∈liftProjection ⁻¹' physicalWindow lo hi, ∀ v : CenterVector, ‖v‖≤1 →
      |(fderiv ℝ (fderiv ℝ L) y (1,v) (1,v)).1|≤Hₓ)
    {p : LiftState} (hp : p.2.2∈Icc lo hi) {j : ℤ}
    (hSeed : HasWeakUnstableSeedRecords L F hL.continuous hF p j)
    (R : Set (HistoryCharts (BandState lo hi))) (hR : IsClosed R)
    (hRclip : ∀ n, MapsTo (clipHistoryCharts n) R R)
    (hKeep : ∀ W, PresentChartProperty L p.2 lo hi R W) :
    let δ := ((Hₓ+A*(2*H/(Λ^2-A-B)))/Λ)/(Λ-1)
    let X := BandState lo hi
    let G := bandDynamics F lo hi hIn
    let hG := bandDynamics_cont F hF lo hi hIn
    let P := HistoryCharts X
    ∃ (r ρ : ℝ) (_ : 0<r) (_ : 0<ρ) (g : LocalLiftGraphSpace p r ρ)
      (baseLaw : ProbabilityMeasure (LocalGraphBase r))
      (hBand : ∀ x, liftProjection (liftGraphPoint p g x)∈physicalWindow lo hi)
      (Ξ : ProbabilityMeasure (P×PlaqueInterval)) (N : ℕ) (ψ : ℕ→ℕ),
      let law := (Ξ : Measure (P×PlaqueInterval))
      let e : P×PlaqueInterval→ℕ→X := chartEvaluation
      let hist := law.map e
      let σ (n : ℕ) := exactLineRecordOn G hG (bandGraphStart lo hi p g hBand)
        (bandGraphStart_continuous lo hi p g hBand) baseLaw (N+n)
      LocalSaddleTransformFor L p j g ∧
      (∀ x : LocalGraphBase r, x.val=0 → liftGraphPoint p g x=p) ∧
      (∀ x : LocalGraphBase r, ∃ b : ℕ→LocalGraphBase r, b 0=x ∧
        (∀ n, L (liftGraphPoint p g (b (n+1)))=liftGraphPoint p g (b n)+deckTranslation j 0) ∧
        Tendsto (fun n => liftGraphPoint p g (b n)) atTop (𝓝 p)) ∧
      StrictMono ψ ∧ Tendsto (fun n => plaqueAverage σ (ψ n)) atTop
        (𝓝 (Ξ.map chartEvaluation_continuous.measurable.aemeasurable)) ∧
      MeasurePreserving (appendPresent G) hist hist ∧
      ENNReal.ofReal (exp (-δ)) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) law≤law ∧
      law≤ENNReal.ofReal (exp δ) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) law ∧
      law ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal lo hi))ᶜ)=0 ∧
      (∀ i, law ((Prod.fst ⁻¹' chartGoodAt G Λ i)ᶜ)=0) ∧
      law ((Prod.fst ⁻¹' R)ᶜ)=0 ∧
      ∀ i, law ((Prod.fst ⁻¹' unstableForwardTailCharts L p g i)ᶜ)=0 := by
  dsimp only
  let X := BandState lo hi
  let G := bandDynamics F lo hi hIn
  have hG : Continuous G := bandDynamics_cont F hF lo hi hIn
  let P := HistoryCharts X
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (slab_compact lo hi)
  obtain ⟨r,ρ,hr,hρ,g,W,a,gLocal,deck,φ,μ,hφ,_,hConv,hRange,hExact,hWidth,_,hTransform,hAnch,hBack,hRec⟩ := hSeed
  have hBand := physical_prefix_graph_in_band hLift hIn hp gLocal a deck hExact hConv
  let start := bandGraphStart lo hi p g hBand
  have hStart : Continuous start := bandGraphStart_continuous lo hi p g hBand
  let δ := ((Hₓ+A*(2*H/(Λ^2-A-B)))/Λ)/(Λ-1)
  let w := 2*r
  let v := exp (-(δ*w))*w
  have hv : 0<v := mul_pos (exp_pos _) (by dsimp [w]; positivity)
  have hEv : ∀ᶠ n : ℕ in atTop, 2≤(Λ^n*exp (-(δ*w)))*w := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt D.expander).eventually_ge_atTop (2/v)] with n hn
    simpa only [v,mul_assoc] using (div_le_iff₀ hv).mp hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp hEv
  let σ (n : ℕ) := exactLineRecordOn G hG start hStart μ (N+n)
  have hLim (n : ℕ) := weak_clipped_band_prefix_records hF lo hi hIn hp hBand W φ μ hRec (N+n)
  have hSamples (n : ℕ) := unstable_joint_sample_limit_at hL hF hLift hDeck lo hi hIn D hHₓ
    hHorizontal hp g gLocal hConv W a deck hRange hExact hWidth (N+n) φ hφ.tendsto_atTop
    (σ n) (hLim n) R hR (hRclip _) (fun m => hKeep (W m) (m+(N+n))) (hN _ (by omega))
  choose ζ hLo hHi hW hPast hRdata hArc hGap using hSamples
  let err (n : ℕ) := 2/((Λ^(N+n)*exp (-(δ*w)))*w)
  have hErr : Tendsto err atTop (𝓝 0) := by
    have hN' : Tendsto (fun n : ℕ => N+n) atTop atTop :=
      tendsto_atTop_mono (fun n => by change n≤N+n; omega) tendsto_id
    have hΛ : 0<Λ := zero_lt_one.trans D.expander
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hΛ.le)
      ((inv_lt_one₀ hΛ).mpr D.expander)).comp hN'
    have h1 := h0.const_mul (2/v)
    rw [mul_zero] at h1
    refine h1.congr fun i => ?_
    change (2/v)*(Λ⁻¹)^(N+i)=err i
    simp only [err,v,div_eq_mul_inv,mul_inv,inv_pow,mul_assoc]
    ring
  have hε (f : (ℕ→X)→ᵇ ℝ) : Tendsto
      (fun n => (∫ x, f x ∂((ζ n : Measure (P×PlaqueInterval)).map chartEvaluation))-
        (∫ x, f x ∂(σ n : Measure (ℕ→X)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a:=fun n => (2*‖f‖)*err n) (fun n => ?_) ?_
    · rw [norm_sub_rev]
      exact hGap n f
    · simpa only [mul_zero] using hErr.const_mul (2*‖f‖)
  have hShift (n : ℕ) : (σ n).map (appendPresent_continuous hG).measurable.aemeasurable=σ (n+1) := by
    simpa only [σ,Nat.add_assoc] using exactLineRecordOn_shift G hG start hStart μ (N+n)
  let Q (i : ℕ) : Set P := unstableForwardTailCharts L p g i
  have hQ (i : ℕ) : IsClosed (Q i) := isClosed_closure
  have hQdata (i : ℕ) : ∀ᶠ n in atTop, (ζ n : Measure (P×PlaqueInterval))
      ((Prod.fst ⁻¹' Q i)ᶜ)=0 := by
    filter_upwards [eventually_ge_atTop i] with n hn
    have hs : Q (N+n)⊆Q i := closure_mono fun _ ⟨m,hm,j',hj'⟩ =>
      ⟨m,(hn.trans (by omega : n≤N+n)).trans hm,j',hj'⟩
    exact measure_mono_null (compl_subset_compl.mpr (preimage_mono hs)) (hArc n)
  have hP (i : ℕ) : ∀ᶠ n in atTop, (ζ n : Measure (P×PlaqueInterval))
      ((Prod.fst ⁻¹' chartGoodAt G Λ i)ᶜ)=0 := by
    filter_upwards [eventually_gt_atTop i] with n hn
    exact hPast n i (by omega)
  obtain ⟨Ξ,ψ,hψ,hCmp,hInv,hL',hH',hWrap,hPast',hR',hQ'⟩ :=
    invariant_history_from_joint_observables G hG (bandHorizontal lo hi) (bandHorizontal_cont lo hi)
      Λ ζ σ hShift (Real.toNNReal (exp (-δ))) (Real.toNNReal (exp δ))
      (fun n => by simpa only [ENNReal.ofReal_eq_coe_nnreal] using And.intro (hLo n) (hHi n))
      hW hP R hR hRdata Q hQ hQdata hε
  exact ⟨r,ρ,hr,hρ,g,μ,hBand,Ξ,N,ψ,hTransform,hAnch,hBack,hψ,hCmp,hInv,
    by simpa only [ENNReal.ofReal_eq_coe_nnreal] using hL',
    by simpa only [ENNReal.ofReal_eq_coe_nnreal] using hH',hWrap,hPast',hR',hQ'⟩

#print axioms unstable_invariant_joint_plaque_law

end
end BasinCrisis
