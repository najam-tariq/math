import NT.Analysis.CrackSupport.VerticalExtrusion

open Set MeasureTheory Filter
open scoped ENNReal Interval BigOperators

namespace MumfordShah
noncomputable section

theorem bulk_lifted_eq_base {μ a b : ℝ} (j : ℕ) (hab : a≤b) (hb : b≤testRight j)
    (u : Piece) : bulk μ a b (liftedTrial j).f u=bulk μ a b baseDatum u := by
  unfold bulk
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro t ht
  have he : (liftedTrial j).f t=baseDatum t := if_pos (ht.2.trans hb)
  change (u.d t)^2+μ^2*(u.f t-(liftedTrial j).f t)^2=_
  rw [he]

/-- The initial interval of the physical copy comes from the terminal
part of the lifted wrap piece, with exactly the same bulk energy. -/
theorem bulk_wrap_left_shift (μ : ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Icc (testLeft j) (testRight j))
    (u : Piece) :
    bulk μ (testLeft j) x baseDatum (u.translate (-testPeriod j) (-testTwist j)) =
      bulk μ (testRight j) (x+testPeriod j) (liftedTrial j).f u := by
  let A := testLeft j
  let T := testPeriod j
  let Δ := testTwist j
  unfold bulk
  rw [← test_left_add_period j,← intervalIntegral.integral_comp_add_right _ T]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1]
  intro t ht
  have hg := (lifted_datum_shift j ⟨ht.1,ht.2.trans hx.2⟩).1
  change (u.d (t-(-T)))^2+μ^2*(u.f (t-(-T))+(-Δ)-baseDatum t)^2 =
    (u.d (t+T))^2+μ^2*(u.f (t+T)-liftedBaseDatum j (t+T))^2
  rw [sub_neg_eq_add,hg]
  ring

private theorem extrusion_bulk_eq_piece {μ : ℝ} (j n : ℕ)
    (c : Fin (n+1) → ℝ) (hs : StrictMono c) (hc : ∀ i, c i ∈ testInterval j)
    {x y : ℝ} (hx : x ∈ testInterval j) (hy : y ∈ Ioo 0 1) (hcut : x ∉ range c)
    (w : Piece) (hf : cutRefitValue μ j n c x=w.f x)
    (hd : HasDerivAt (cutRefitValue μ j n c) (w.d x) x) :
    ((verticalExtrusion μ j n c hs hc).horizontalBulk μ stripBaseImage (point x y)).toReal =
      (w.d x)^2+μ^2*(w.f x-baseDatum x)^2 := by
  let P := verticalExtrusion μ j n c hs hc
  have hz : point x y ∈ unitSquare \ P.cracks.cut := by
    refine ⟨⟨testInterval_subset_square j hx,hy⟩,fun h => ?_⟩
    exact hcut ((verticalCracks_cut_iff c (testCuts_closed_square hc) hs.injective).mp h).2.2
  have hder := P.horizontal_fit_hasDerivAt hz
  change HasDerivAt (cutRefitValue μ j n c) (P.horizontalDerivative (point x y)) x at hder
  rw [P.horizontalBulk_toReal_intact μ hz stripBaseImage,hder.unique hd]
  change (w.d x)^2+μ^2*(cutRefitValue μ j n c x-baseDatum x)^2=_
  rw [hf]

set_option maxHeartbeats 1000000 in
/-- For each actual height the extruded horizontal energy is exactly the
one-dimensional refitted objective, including one price for each
physical intersection. -/
theorem verticalExtrusion_horizontal_energy {μ : ℝ} (hμ : 0<μ) (j n : ℕ)
    (c : Fin (n+1) → ℝ) (hs : StrictMono c) (hc : ∀ i, c i ∈ testInterval j)
    {y : ℝ} (hy : y ∈ Ioo 0 1) :
    (verticalExtrusion μ j n c hs hc).horizontalSliceEnergy (testInterval j) μ (2/μ) stripBaseImage y =
      ENNReal.ofReal (orderedStripCost μ j n c) := by
  let P := verticalExtrusion μ j n c hs hc
  let A := testLeft j
  let B := testRight j
  let T := testPeriod j
  let Δ := testTwist j
  let J := testInterval j
  let a := c 0
  let b := c (Fin.last n)
  let W := refitIntervalCost μ (liftedTrial j)
  let u := wrapRefit μ j b a
  let uL := u.translate (-T) (-Δ)
  let H (t : ℝ) := P.horizontalBulk μ stripBaseImage (point t y)
  let D (t : ℝ) := (H t).toReal
  have hL : A<a := (hc 0).1
  have hR : b<B := (hc (Fin.last n)).2
  have hB : B<a+T := by
    have hAB := test_left_add_period j
    change A+T=B at hAB
    linarith only [hAB,hL]
  have hJ := test_left_lt_right j
  have intervalOfPiece (α β : ℝ) (h : α≤β) (w : Piece)
      (he : EqOn (fun t => (w.d t)^2+μ^2*(w.f t-baseDatum t)^2) D (Ioo α β)) :
      IntervalIntegrable D volume α β ∧ (∫ x in α..β, D x)=bulk μ α β baseDatum w :=
    ⟨intervalIntegrable_congr_open_real h he ((bulk_continuous μ baseDatum baseDatum_continuous_refit w).intervalIntegrable _ _),
      (intervalIntegral_congr_open_real h he).symm⟩
  have hLeft := intervalOfPiece A a hL.le uL (by
    intro t ht
    have ht' : t ∈ J := ⟨ht.1,ht.2.trans (hc 0).2⟩
    have hnot : t ∉ range c := by
      rintro ⟨i,rfl⟩
      exact (not_lt_of_ge (hs.monotone (Fin.zero_le i))) ht.2
    symm
    exact extrusion_bulk_eq_piece j n c hs hc ht' hy hnot uL
      (by simpa only [uL,Piece.translate,sub_neg_eq_add,← sub_eq_add_neg] using cutRefitValue_left μ j n c ht.2)
      (by simpa only [uL,Piece.translate,sub_neg_eq_add] using cutRefitValue_left_derivative μ j n c ht.2))
  have hRight := intervalOfPiece b B hR.le u (by
    intro t ht
    have ht' : t ∈ J := ⟨(hc (Fin.last n)).1.trans ht.1,ht.2⟩
    have hnot : t ∉ range c := by
      rintro ⟨i,rfl⟩
      exact (not_lt_of_ge (hs.monotone (Fin.le_last i))) ht.1
    symm
    exact extrusion_bulk_eq_piece j n c hs hc ht' hy hnot u
      (cutRefitValue_right μ j n c hs.monotone ht.1)
      (cutRefitValue_right_derivative μ j n c hs.monotone ht.1))
  have hEdge (i : Fin n) : IntervalIntegrable D volume (c i.castSucc) (c i.succ) ∧
      (∫ t in c i.castSucc..c i.succ, D t)=W (c i.castSucc,c i.succ) := by
    let w := middleRefit μ j (c i.castSucc) (c i.succ)
    have hlt := hs (Fin.castSucc_lt_succ (i := i))
    have he := intervalOfPiece (c i.castSucc) (c i.succ) hlt.le w (by
      intro t ht
      have ht' : t ∈ J := ⟨(hc _).1.trans ht.1,ht.2.trans (hc _).2⟩
      have hnot : t ∉ range c := by
        rintro ⟨k,rfl⟩
        have h1 := hs.lt_iff_lt.mp ht.1
        have h2 := hs.lt_iff_lt.mp ht.2
        simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at h1 h2
        omega
      symm
      exact extrusion_bulk_eq_piece j n c hs hc ht' hy hnot w
        (cutRefitValue_middle μ j n c hs.monotone i ht)
        (cutRefitValue_middle_derivative μ j n c hs.monotone i ht))
    refine ⟨he.1,?_⟩
    have hf : W (c i.castSucc,c i.succ) =
        bulk μ (c i.castSucc) (c i.succ) (liftedTrial j).f w := if_pos hlt
    rw [he.2,hf,bulk_lifted_eq_base j hlt.le (hc i.succ).2.le]
  have hIntAB := intervalIntegrable_fin_adjacent c (fun i => (hEdge i).1) (Fin.last n)
  have hInt := (hLeft.1.trans hIntAB).trans hRight.1
  have hMid := fin_integral_adjacent c (fun i => (hEdge i).1)
  have hEqS : (∑ i : Fin n, ∫ t in c i.castSucc..c i.succ, D t) =
      ∑ i : Fin n, W (c i.castSucc,c i.succ) :=
    Finset.sum_congr rfl fun i _ => (hEdge i).2
  rw [hEqS] at hMid
  have hLV : (∫ t in A..a, D t)=bulk μ B (a+T) (liftedTrial j).f u :=
    hLeft.2.trans (bulk_wrap_left_shift μ j (Ioo_subset_Icc_self (hc 0)) u)
  have hRV : (∫ t in b..B, D t)=bulk μ b B (liftedTrial j).f u :=
    hRight.2.trans (bulk_lifted_eq_base j hR.le le_rfl u).symm
  have hsplit := bulk_split (μ := μ) (a := b) (c := B) (b := a+T) (liftedTrial j).continuous u
  have hwrap : W (b,a+T)=bulk μ b (a+T) (liftedTrial j).f u := if_pos (hR.trans hB)
  have hp1 := intervalIntegral.integral_add_adjacent_intervals hLeft.1 hIntAB
  have hp2 := intervalIntegral.integral_add_adjacent_intervals (hLeft.1.trans hIntAB) hRight.1
  have hCost : orderedStripCost μ j n c = (∫ t in A..B, D t) + (2/μ)*((n:ℝ)+1) := by
    change (∑ i : Fin n, W (c i.castSucc,c i.succ)) + W (b,a+T) + _ = _
    linarith only [hMid,hLV,hRV,hsplit,hwrap,hp1,hp2]
  have hOF : ENNReal.ofReal (∫ t in A..B, D t) = ∫⁻ t in J, H t := by
    rw [intervalIntegral.integral_of_le hJ.le,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    change ENNReal.ofReal (∫ t in J, D t) = ∫⁻ t in J, H t
    have hIo : IntegrableOn D J := (intervalIntegrable_iff_integrableOn_Ioo_of_le hJ.le).mp hInt
    rw [ofReal_integral_eq_lintegral_ofReal hIo (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))]
    exact lintegral_congr fun t => ENNReal.ofReal_toReal (P.horizontalBulk_ne_top μ stripBaseImage (point t y))
  have hcnt : P.cracks.patchSectionCount (stripRegion J) 1 y = ((n+1:ℕ):ℝ≥0∞) := by
    rw [P.horizontalCutCount j hy]
    rw [verticalExtrusion_horizontalCuts μ j n c hs hc hy,← image_univ,hs.injective.encard_image,Set.encard_univ]
    simp [ENat.toENNReal_coe]
  have hD₀ : 0≤∫ t in A..B, D t :=
    intervalIntegral.integral_nonneg_of_forall hJ.le fun _ => ENNReal.toReal_nonneg
  have hPrice₀ : 0≤2/μ := by positivity
  change P.horizontalSliceEnergy J μ (2/μ) stripBaseImage y = _
  rw [AdmissiblePair.horizontalSliceEnergy,hcnt,← hOF,hCost,
    ENNReal.ofReal_add hD₀ (by positivity),ENNReal.ofReal_mul hPrice₀]
  norm_num
  rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (zero_le_one : (0:ℝ)≤1),
    ENNReal.ofReal_natCast,ENNReal.ofReal_one]

/-- The actual ordinary planar extrusion has the exact unperturbed strip
energy. It carries no vertical Dirichlet energy or Euclidean tilt. -/
theorem verticalExtrusion_strip_energy {μ : ℝ} (hμ : 0<μ) (j n : ℕ)
    (c : Fin (n+1) → ℝ) (hs : StrictMono c) (hc : ∀ i, c i ∈ testInterval j) :
    (verticalExtrusion μ j n c hs hc).stripEnergy (testInterval j) μ (2/μ) stripBaseImage =
      ENNReal.ofReal (orderedStripCost μ j n c) := by
  let P := verticalExtrusion μ j n c hs hc
  let J := testInterval j
  change P.stripEnergy J μ (2/μ) stripBaseImage = _
  rw [P.stripEnergy_split (J := J) measurableSet_Ioo (testInterval_subset_square j) μ (2/μ) stripBaseImage_measurable]
  have hV : P.stripVerticalL2 J=0 := by
    unfold AdmissiblePair.stripVerticalL2
    simp [P,verticalExtrusion_vertical_zero]
  have hT : P.cracks.patchTilt (stripRegion J) 1=0 :=
    verticalCracks_no_tilt c (testCuts_closed_square hc) hs.injective _
  have he : (∫⁻ y in Ioo (0:ℝ) 1, P.horizontalSliceEnergy J μ (2/μ) stripBaseImage y) =
      ∫⁻ _ in Ioo (0:ℝ) 1, ENNReal.ofReal (orderedStripCost μ j n c) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact verticalExtrusion_horizontal_energy hμ j n c hs hc hy
  rw [hV,hT,he]
  simp [Real.volume_Ioo]

#print axioms verticalExtrusion_horizontal_energy
#print axioms verticalExtrusion_strip_energy

/-- There is an ordinary finite-arc planar extrusion of the actual optimum
at each archived site. Its only arcs are inside the bump; in particular
both seam buffers are intact. It attains the reference on the unperturbed
test strip and has the exact trace twist. -/
theorem exists_optimal_verticalExtrusion (j : ℕ) :
    ∃ (n : ℕ) (c : Fin (n+1) → ℝ) (hs : StrictMono c) (hc : ∀ i, c i ∈ testInterval j),
      (∀ i, c i ∈ Ioo (center j-radius j) (center j+radius j)) ∧
      (∀ y, FitHasTestTwist j (fun x => (verticalExtrusion (siteMu j) j n c hs hc).fit (point x y))) ∧
      (verticalExtrusion (siteMu j) j n c hs hc).stripEnergy
        (testInterval j) (siteMu j) (2/siteMu j) stripBaseImage =
          ENNReal.ofReal (testReferenceCost (siteMu_pos j) j) := by
  let q := testReferenceChoice (siteMu_pos j) j
  have hmin (p : StripTrialChoice j) : stripTrialCost (siteMu j) j q ≤ stripTrialCost (siteMu j) j p :=
    (testReference_spec (siteMu_pos j) j).2 p
  have hη : 0<siteEta j/(2*siteMu j) := by
    have h := eta_pos j
    have h' := siteMu_pos j
    positivity
  have hN : q≠none := near_site_trial_nonempty j q hη (by
    change testReferenceCost (siteMu_pos j) j ≤ testReferenceCost (siteMu_pos j) j+0
    rw [add_zero])
  rcases hq : q with _|⟨n,⟨c,hc⟩⟩
  · exact (hN hq).elim
  have hOpt : ∀ p : StripTrialChoice j, orderedStripCost (siteMu j) j n c ≤ stripTrialCost (siteMu j) j p := by
    intro p
    have h := hmin p
    rw [hq] at h
    exact h
  have hLoc := optimal_ordered_strip_cuts_localized (siteMu_pos j) j n c hc hOpt
  have hIn (i : Fin (n+1)) : c i ∈ testInterval j := by
    obtain ⟨hL,hR⟩ := hLoc i
    change c i ∈ Ioo (testLeft j) (testRight j)
    unfold testLeft testRight
    exact ⟨by linarith only [hL,radius_pos j],by linarith only [hR,radius_pos j]⟩
  have hDist : StrictMono c := (stripTrialCost_minimizer_distinct (siteMu_pos j) j
    (p := some ⟨n,⟨c,hc⟩⟩) hOpt).1
  refine ⟨n,c,hDist,hIn,hLoc,fun y => ?_,?_⟩
  · simpa only [verticalExtrusion_fit_point] using cutRefitValue_test_twist (siteMu j) j n c hDist.monotone hIn
  · rw [verticalExtrusion_strip_energy (siteMu_pos j)]
    change ENNReal.ofReal (orderedStripCost (siteMu j) j n c) =
      ENNReal.ofReal (stripTrialCost (siteMu j) j q)
    rw [hq]
    rfl

#print axioms exists_optimal_verticalExtrusion

end
end MumfordShah
