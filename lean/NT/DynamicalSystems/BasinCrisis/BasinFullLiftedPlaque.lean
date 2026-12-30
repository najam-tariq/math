import NT.DynamicalSystems.BasinCrisis.UniformUnstableItinerary

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BasinCrisis

noncomputable section

theorem iterate_lift_deck_pair {L : LiftState→LiftState} {M : ℤ}
    (hDeck : ∀ j l q, L (q+deckTranslation j l)=L q+deckTranslation (M*j) l)
    (n : ℕ) (q : LiftState) (j l : ℤ) :
    (L^[n]) (q+deckTranslation j l)=(L^[n]) q+deckTranslation (M^n*j) l := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,hDeck,pow_succ',mul_assoc]

private theorem deck_pair_add (j l j' l' : ℤ) :
    deckTranslation j l+deckTranslation j' l'=deckTranslation (j+j') (l+l') := by
  simp [deckTranslation,Int.cast_add]

theorem local_cropped_graph_iterates_lifted
    {L : LiftState→LiftState} {M : ℤ}
    (hDeck : ∀ i l q, L (q+deckTranslation i l)=L q+deckTranslation (M*i) l)
    {p : LiftState} {r ρ : ℝ} {j : ℤ}
    (T : LocalLiftGraphSpace p r ρ→LocalLiftGraphSpace p r ρ)
    (u : LocalLiftGraphSpace p r ρ→C(LocalGraphBase r,LocalGraphBase r))
    (hStep : ∀ g y, L (liftGraphPoint p g (u g y))=liftGraphPoint p (T g) y+deckTranslation j 0)
    (n : ℕ) :
    ∃ d : ℤ, ∀ (f : LocalLiftGraphSpace p r ρ) (y : LocalGraphBase r),
      ∃ x : LocalGraphBase r, (L^[n]) (liftGraphPoint p f x)=
        liftGraphPoint p ((T^[n]) f) y+deckTranslation d 0 := by
  induction n with
  | zero =>
    exact ⟨0,fun f y => ⟨y,by simp [deckTranslation]⟩⟩
  | succ n ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨j+M*d,fun f y => ?_⟩
    obtain ⟨x,hx⟩ := hd f (u ((T^[n]) f) y)
    refine ⟨x,?_⟩
    rw [iterate_succ_apply',hx,hDeck,hStep,add_assoc,deck_pair_add,add_zero,iterate_succ_apply']

theorem cone_image_horizontal_lipschitz
    {L : LiftState→LiftState} (hL : Differentiable ℝ L) {S : Set LiftState}
    (hS : Convex ℝ S) {M : ℝ} (hM : 0≤M) (hDer : ∀ q∈S, ‖fderiv ℝ L q‖≤M)
    {l u : ℝ} (v : ℝ→CenterVector) (hV : LipschitzOnWith 1 v (Icc l u))
    (hOrb : ∀ x∈Icc l u, ∀ n, (L^[n]) (x,v x)∈S) (n : ℕ) :
    LipschitzOnWith (Real.toNNReal (M^n)) (fun x => ((L^[n]) (x,v x)).1) (Icc l u) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hDist (k : ℕ) : dist ((L^[k]) (x,v x)) ((L^[k]) (y,v y)) ≤ M^k*dist x y := by
    induction k with
    | zero =>
      simp only [iterate_zero_apply,pow_zero,one_mul]
      have hv := hV.dist_le_mul x hx y hy
      change max (dist x y) (dist (v x) (v y))≤dist x y
      exact max_le le_rfl (by simpa only [NNReal.coe_one,one_mul] using hv)
    | succ k ih =>
      have h := hS.norm_image_sub_le_of_norm_fderiv_le (fun p _ => hL p) hDer
        (hOrb y hy k) (hOrb x hx k)
      rw [iterate_succ_apply',iterate_succ_apply',pow_succ',mul_assoc,dist_eq_norm]
      exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using ih) hM)
  rw [Real.coe_toNNReal _ (pow_nonneg hM _)]
  exact (norm_fst_le ((L^[n]) (x,v x)-(L^[n]) (y,v y))).trans
    (by simpa only [dist_eq_norm] using hDist n)

private theorem supported_lifted_slice_measurable {F : State→State} (hF : Continuous F)
    (m : ProbabilityMeasure State) {a b : ℝ} (v : ℝ→CenterVector) (hv : ContinuousOn v (Icc a b)) :
    MeasurableSet {x∈Icc a b | liftProjection (x,v x)∈supportedForwardBasin F m} := by
  let I := Icc a b
  let f (x : I) := liftProjection (x.val,v x.val)
  have hf : Continuous f := continuous_projection_of_lift.comp
    (continuous_subtype_val.prodMk (continuousOn_iff_continuous_restrict.mp hv))
  have h := (MeasurableEmbedding.subtype_coe (measurableSet_Icc (a:=a) (b:=b))).measurableSet_image'
    ((supportedForwardBasin_measurable hF m).preimage hf.measurable)
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx,hP⟩
    exact ⟨⟨x,hx⟩,hP,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,hx⟩

set_option maxHeartbeats 2300000 in
/-- A uniform positive supported-basin length pulls back to any
qualifying lifted length-two cone plaque under the actual map. -/
theorem uniform_supported_basin_length_on_lifted_plaques
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L) (hF : Continuous F)
    (hLift : Semiconj liftProjection L F)
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {Λ A B H M' : ℝ} (D : HorizontalConeJetBounds L (liftHeightBand 0 highTop) Λ A B H)
    (hM : 1≤M') (hDer : ∀ q∈liftHeightBand 0 highTop, ‖fderiv ℝ L q‖≤M')
    {M j : ℤ} (hDeck : ∀ i l q, L (q+deckTranslation i l)=L q+deckTranslation (M*i) l)
    {p : LiftState} {δ : ℝ} (hApproach : UniformQuarterPlaqueApproach F p δ)
    {law : RealizedBandCenterLaw L F 0 highTop hIn}
    (hSource : UnstableCenterChartSourceAt L 0 highTop p j law.source)
    (hCapture : StableConeCaptureFor law) :
    ∃ mass : ℝ≥0∞, 0 < mass ∧ ∀ (a : ℝ) (v : ℝ→CenterVector),
      LipschitzOnWith 1 v (Icc a (a+2)) →
      (∀ x∈Icc a (a+2), (v x).2∈Icc 0 highTop) →
      (∀ x∈Icc a (a+2), ∀ y∈Icc a (a+2),
        dist ((v x).1:Circle) ((v y).1:Circle)≤(δ/320)*|x-y|) →
      ∃ U : Set ℝ, MeasurableSet U ∧ U⊆Icc a (a+2) ∧ mass≤volume U ∧
        ∀ x∈U, liftProjection (x,v x)∈supportedForwardBasin F
          (law.law.map measurable_subtype_coe.aemeasurable) := by
  obtain ⟨r,ρ,hr,hρ,g,hSource',hTransform,hBand,_,_⟩ := hSource
  obtain ⟨hRatio,hRect,κ,θ,T,u,hT,hθ,hStep,hAnch,hg,hLim⟩ := hTransform
  have hrρ : r≤ρ := hRatio.trans (by linarith only [hρ])
  have hAllBand (f : LocalLiftGraphSpace p r ρ) (x : LocalGraphBase r) :
      liftProjection (liftGraphPoint p f x)∈physicalWindow 0 highTop :=
    hRect x (f.val x) (f.property.1 x)
  obtain ⟨N,k,μ,hμ,hCap⟩ := hCapture.fixed_itinerary hL hLift D hρ hrρ hSource' hAllBand hT hg
  obtain ⟨n₀,hCrop⟩ := hApproach.crops_forward_lift hL hLift hIn D hr hρ hRatio
  obtain ⟨d,hIter⟩ := local_cropped_graph_iterates_lifted hDeck T u (fun f => (hStep f).2.2) N
  let J := (n₀+N)+k
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (M'^J)
  have hc : c₀≠0 := (ENNReal.ofReal_pos.mpr (pow_pos (zero_lt_one.trans_le hM) _)).ne'
  let mass := μ/c₀
  refine ⟨mass,ENNReal.div_pos hμ.ne' ENNReal.ofReal_ne_top,fun a v hV hHeight hPhase => ?_⟩
  obtain ⟨i,l,f,inv,_,hInv,hCropEq⟩ := hCrop n₀ le_rfl a v hV hHeight hPhase
  obtain ⟨s,U,hMeas,hU,hMass,hGet⟩ := hCap f
  let τ : ℝ := ((s+M^k*(d+M^N*i):ℤ):ℝ)
  let m : ProbabilityMeasure State := law.law.map measurable_subtype_coe.aemeasurable
  let V : Set ℝ := {x∈Icc a (a+2) | liftProjection (x,v x)∈supportedForwardBasin F m}
  have hVmeas : MeasurableSet V := supported_lifted_slice_measurable hF m v hV.continuousOn
  have hOrb (x : ℝ) (hx : x∈Icc a (a+2)) (n : ℕ) : (L^[n]) (x,v x)∈liftHeightBand 0 highTop := by
    change liftProjection ((L^[n]) (x,v x))∈physicalWindow 0 highTop
    rw [hLift.iterate_right]
    exact (hIn.iterate n) (hHeight x hx)
  let h (x : ℝ) := ((L^[J]) (x,v x)).1
  have hLip : LipschitzOnWith (Real.toNNReal (M'^J)) h (Icc a (a+2)) :=
    cone_image_horizontal_lipschitz (hL.differentiable (by norm_num)) (liftHeightBand_convex _ _)
      (zero_le_one.trans hM) hDer v hV hOrb J
  have hPiece (t : ℝ) (ht : t∈U) : ∃ x∈V, h x=t+τ := by
    obtain ⟨y,hy,hBasin⟩ := hGet t ht
    obtain ⟨x,hx⟩ := hIter f y
    let q := forwardLiftGraphPoint L p k ((T^[N]) f,y)
    have hMid : (L^[n₀+N]) (inv x,v (inv x))=
        liftGraphPoint p ((T^[N]) f) y+deckTranslation (d+M^N*i) l := by
      rw [Nat.add_comm n₀ N,iterate_add_apply,hCropEq,iterate_lift_deck_pair hDeck,hx,add_assoc,deck_pair_add,zero_add]
    have hEnd : (L^[J]) (inv x,v (inv x))=q+deckTranslation (M^k*(d+M^N*i)) l := by
      change (L^[(n₀+N)+k]) (inv x,v (inv x))=_
      rw [Nat.add_comm (n₀+N) k,iterate_add_apply,hMid,iterate_lift_deck_pair hDeck]
      rfl
    have hSup : liftProjection (inv x,v (inv x))∈supportedForwardBasin F m := by
      apply (supportedForwardBasin_iterate_iff F m _ J).mp
      rw [←hLift.iterate_right,hEnd,liftProjection_add_deck_pair]
      exact hBasin
    refine ⟨inv x,⟨hInv (mem_univ x),hSup⟩,?_⟩
    change ((L^[J]) (inv x,v (inv x))).1=t+τ
    rw [hEnd,Prod.fst_add]
    change q.1+((M^k*(d+M^N*i):ℤ):ℝ)=t+τ
    rw [show q.1=(s:ℝ)+t from hy]
    dsimp only [τ]
    push_cast
    ring
  let S : Set ℝ := (fun x : ℝ => x+(-τ)) ⁻¹' U
  have hS : (volume : Measure ℝ) S=volume U :=
    (measurePreserving_add_right (volume : Measure ℝ) (-τ)).measure_preimage hMeas.nullMeasurableSet
  have hIncl : S⊆h '' V := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hPiece (x+(-τ)) hx
    exact ⟨y,hy,he.trans (by ring)⟩
  have hVsub : V⊆Icc a (a+2) := fun _ hx => hx.1
  have hVol := (hLip.mono hVsub).hausdorffMeasure_image_le (d:=1) zero_le_one
  have hVol' : (volume : Measure ℝ) (h '' V)≤c₀*volume V := by
    simpa only [hausdorffMeasure_real,ENNReal.rpow_one,ENNReal.ofReal_eq_coe_nnreal,c₀] using hVol
  have hMass' : μ≤c₀*volume V :=
    hMass.trans ((hS.symm.le.trans (measure_mono hIncl)).trans hVol')
  exact ⟨V,hVmeas,hVsub,(ENNReal.div_le_iff' hc ENNReal.ofReal_ne_top).mpr hMass',fun _ hx => hx.2⟩

#print axioms iterate_lift_deck_pair
#print axioms local_cropped_graph_iterates_lifted
#print axioms cone_image_horizontal_lipschitz
#print axioms uniform_supported_basin_length_on_lifted_plaques

end
end BasinCrisis
