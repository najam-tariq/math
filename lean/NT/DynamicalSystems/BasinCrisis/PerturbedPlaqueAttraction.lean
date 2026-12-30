import NT.DynamicalSystems.BasinCrisis.QuarterSheetLocalAttraction
import NT.DynamicalSystems.BasinCrisis.ContinuedSaddleUnstableGraph

namespace BasinCrisis

open Real Set Function Filter Finset
open scoped Topology BoundedContinuousFunction BigOperators BasinCrisis

noncomputable section

private theorem iterate_lipschitz_on_band {E : Type*} [NormedAddCommGroup E]
    {F : E→E} {S : Set E} (hMap : MapsTo F S S) {M : ℝ} (hM : 0 ≤ M)
    (hLip : ∀ x∈S, ∀ y∈S, ‖F x-F y‖ ≤ M*‖x-y‖)
    {p q : E} (hp : p∈S) (hq : q∈S) (n : ℕ) :
    ‖(F^[n]) p-(F^[n]) q‖ ≤ M^n*‖p-q‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',pow_succ',mul_assoc]
    exact (hLip _ (hMap.iterate n hp) _ (hMap.iterate n hq)).trans (mul_le_mul_of_nonneg_left ih hM)

private theorem upper_center_distance_le_graph_distance
    (a b : Circle) (c d : UpperSheetCenter) :
    dist c d ≤ dist (upperSheetPoint a c) (upperSheetPoint b d) := by
  change dist c d ≤ max (dist a b) (dist c d)
  exact le_max_right _ _

/-- One entry time and one geometric bound work for every qualifying
length-two plaque. The crossing is at least a quarter turn from
either end of the lifted interval. -/
def UniformQuarterPlaqueApproach (F : State→State) (p : LiftState) (δ : ℝ) : Prop :=
  ∃ (N : ℕ) (q C : ℝ), 0≤q ∧ q<1 ∧ 0≤C ∧
    ∀ (a : ℝ) (z : ℝ→UpperSheetCenter), ContinuousOn z (Icc a (a+2)) →
      (∀ x∈Icc a (a+2), ∀ y∈Icc a (a+2), dist (z x).1 (z y).1≤(δ/320)*|x-y|) →
      ∃ x∈Icc (a+1/4) (a+7/4), ∀ n : ℕ,
        dist ((F^[N+n]) (upperSheetPoint (x:Circle) (z x))) (liftProjection p)≤C*q^n

theorem UniformQuarterPlaqueApproach.converges {F : State→State} {p : LiftState} {δ : ℝ}
    (h : UniformQuarterPlaqueApproach F p δ) :
    ∀ (a : ℝ) (z : ℝ→UpperSheetCenter), ContinuousOn z (Icc a (a+2)) →
      (∀ x∈Icc a (a+2), ∀ y∈Icc a (a+2), dist (z x).1 (z y).1≤(δ/320)*|x-y|) →
        ∃ x∈Ioo a (a+2), Tendsto (fun n : ℕ => (F^[n]) (upperSheetPoint (x:Circle) (z x)))
          atTop (𝓝 (liftProjection p)) := by
  obtain ⟨N,q,C,hq,hq₁,_,hA⟩ := h
  intro a z hz hPhase
  obtain ⟨x,hx,hBound⟩ := hA a z hz hPhase
  refine ⟨x,⟨by linarith only [hx.1],by linarith only [hx.2]⟩,?_⟩
  apply (tendsto_add_atTop_iff_nat (f:=fun n => (F^[n]) (upperSheetPoint (x:Circle) (z x))) N).mp
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g:=fun n => C*q^n) (fun _ => dist_nonneg) (fun n => ?_) ?_
  · simpa only [Nat.add_comm n N] using hBound n
  · simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).const_mul C

set_option maxHeartbeats 3500000 in
/-- For every nearby lift preserving the upper band, one
interior point of each qualifying length-two plaque converges
to the same actual continued quarter saddle. The phase margin
selects an entry already on the invariant graph. -/
theorem perturbed_plaques_access_continued_quarter_quantitative
    {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ ≤ 1/8) (hν : δ/(8*π) ≤ ν) (hν' : ν<δ/(4*π))
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z| ≤ B₀)
    (hμ : μ ≤ 0) (hμρ : |μ| ≤ ρ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ r : ℝ, 0<r ∧
      ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
        UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
        ∃ p : LiftState, p.1∈Ioo (0:ℝ) 1 ∧ p.2.2∈Ioo 0 highTop ∧ L p=p+deckTranslation (k:ℤ) 0 ∧
          F (liftProjection p)=liftProjection p ∧ LiftedSaddleSplit (fderiv ℝ L p) ∧
          HasLocalUnstableLiftGraph L p (k:ℤ) ∧
          UniformQuarterPlaqueApproach F p δ := by
  have hν₀ : 0<ν := (div_pos hδ (by positivity)).trans_le hν
  obtain ⟨rep,hRep,_,hCos,hFθ,hOpp⟩ := quarter_repelling_phase hδ hν₀ hν'
  obtain ⟨z₀,hz₀,hFh,hHeight⟩ := referenceQuarter_height_attracts P hεB hB₀ hμ hμρ
  obtain ⟨k₁,hSheets⟩ := concrete_quarter_sheets_uniform_width δ ν ε η
  obtain ⟨k₂,B,hB,hBlocks⟩ := uniform_reference_coupled_blocks δ ν ε η 0 0 highTop
  refine ⟨max 321 (max k₁ k₂),fun k hk => ?_⟩
  have hk₀ : 321 ≤ k := (le_max_left _ _).trans hk
  have hk₁ : k₁ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk₂ : k₂ ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hkpos : 0<k := (by norm_num : 0<321).trans_le hk₀
  let D := reference_quarter_saddle_at P hδ hδ' hεB hB₀ k hCos hFθ hz₀ hFh
  let R := referenceRealLift k δ ν ε η μ
  let G := reference k δ ν ε η μ
  let p₀ := D.p
  have hp₀ : p₀=(1/4,1/2-rep,z₀) := rfl
  let d₀ := max D.angleFactor D.heightFactor
  have hd₀ : d₀<1 := max_lt D.angle_stable.2 D.height_stable.2
  have hd₀' : 0 ≤ d₀ := D.angle_stable.1.le.trans (le_max_left _ _)
  let eD := (1-d₀)/4
  let d := d₀+2*eD
  have heD : 0<eD := div_pos (sub_pos.mpr hd₀) (by norm_num)
  have hd : 0 ≤ d := add_nonneg hd₀' (by positivity)
  have hd' : d<1 := by dsimp [d,eD]; linarith only [hd₀]
  have hB' : 0 ≤ B := zero_le_one.trans hB
  let τ := min 1 ((1-d)/(2*(B+1)))
  have hDen : 0<2*(B+1) := by positivity
  have hτ : 0<τ := lt_min zero_lt_one (div_pos (sub_pos.mpr hd') hDen)
  have hτ' : τ ≤ 1 := min_le_left _ _
  have hMargin₂ : d+2*τ*B<1 := by
    have h : τ ≤ (1-d)/(2*(B+1)) := min_le_right _ _
    have hh := (le_div_iff₀ hDen).mp h
    nlinarith only [hh,hd',hτ]
  have hMargin : d+B*τ<1 := by
    have hh := mul_nonneg hτ.le hB'
    nlinarith only [hMargin₂,hh]
  obtain ⟨a₀,ha₀,hRefNear⟩ := Metric.continuousAt_iff.1
    ((referenceRealLift_contDiff k δ ν ε η μ).continuous_fderiv (by norm_num)).continuousAt eD heD
  let a := min (a₀/4) (min (z₀/4) ((highTop-z₀)/4))
  have ha : 0<a := lt_min (div_pos ha₀ (by norm_num))
    (lt_min (div_pos hz₀.1 (by norm_num)) (div_pos (sub_pos.mpr hz₀.2) (by norm_num)))
  have haR : a ≤ a₀/4 := min_le_left _ _
  have haz : a ≤ z₀/4 := (min_le_right _ _).trans (min_le_left _ _)
  have haz' : a ≤ (highTop-z₀)/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s,rFix,hs,hsa,hrFix,hFixed⟩ := D.fixed_point_near hkpos (a/4) (div_pos ha (by norm_num))
  let β := ν/8
  have hβ : 0<β := by positivity
  have hβ' : β<1 := by
    have hh := (lt_div_iff₀ (by positivity : 0<4*π)).mp hν'
    dsimp [β]
    nlinarith only [hh,hδ',mul_nonneg hν₀.le (sub_nonneg.mpr pi_gt_three.le)]
  obtain ⟨N,hEnter⟩ := reference_quarter_uniform_sheet_entry_at P hδ hδ' hεB hB₀ hμ hμρ k
    hRep hFθ hHeight hβ hβ' (div_pos ha (by norm_num : (0:ℝ)<4))
  let T := liftHeightBand 0 highTop
  have hR := referenceRealLift_contDiff k δ ν ε η μ
  have hProjR : Semiconj liftProjection R G := referenceRealLift_semiconj k δ ν ε η μ
  obtain ⟨M,_,hM,_,hMBound⟩ := derivative_bounds_on_lift_band R hR
    (fun j l => ⟨_,referenceRealLift_deck k δ ν ε η μ j l⟩) 0 highTop
  let C := ∑ j ∈ range N, M^j
  have hC : 0 ≤ C := sum_nonneg fun _ _ => pow_nonneg hM _
  let w := min τ (min (1/4) (min (ν/16) ((a/4)/(C+M^N+1))))
  have hDen' : 0<C+M^N+1 := by positivity
  have hw : 0<w := lt_min hτ (lt_min (by norm_num)
    (lt_min (div_pos hν₀ (by norm_num)) (div_pos (div_pos ha (by norm_num)) hDen')))
  have hwτ : w≤τ := min_le_left _ _
  have hw' : w≤1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hwν : w≤ν/16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwErr : w*(C+M^N)≤a/4 := by
    have h := (le_div_iff₀ hDen').mp
      (show w≤(a/4)/(C+M^N+1) from
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [h,hw]
  obtain ⟨rSheet,hrSheet,hSheet⟩ := hSheets k hk₁ w τ hw hτ hτ'
  let e := localUnstableFeedbackRoom B d
  have he : 0<e := localUnstableFeedbackRoom_pos hB' hd'
  let r := min rFix (min rSheet (min w (min eD (min e 1))))
  have hr : 0<r := lt_min hrFix (lt_min hrSheet (lt_min hw (lt_min heD (lt_min he zero_lt_one))))
  have hm₁ : r ≤ rFix := min_le_left _ _
  have hm₂ : r ≤ rSheet := (min_le_right _ _).trans (min_le_left _ _)
  have hmw : r ≤ w := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hme : r ≤ eD := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hmSmall : r≤e := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hmr : r ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨r,hr,fun L F hL hDeck hLift hIn hNear => ?_⟩
  have small (r' : ℝ) (hh : r ≤ r') : UniformLiftJetNear L R 0 highTop r' :=
    ⟨fun q hq => (hNear.map_error q hq).trans hh,
     fun q hq => (hNear.first_error q hq).trans hh,
     fun q hq => (hNear.second_error q hq).trans hh⟩
  obtain ⟨p,hp,hHeight',hShift,hFix,_⟩ := hFixed L F hL hLift (small rFix hm₁)
  have hp₁ : p.2.2∈Icc 0 highTop := Ioo_subset_Icc_self hHeight'
  obtain ⟨S⟩ := hSheet μ L F hL hDeck hLift hIn (small rSheet hm₂)
  have hpNear : ‖p-p₀‖ ≤ a/4 := by
    have h := (Metric.mem_closedBall.mp hp).trans hsa.le
    rwa [dist_eq_norm] at h
  have hBall (q : LiftState) (hq : q∈Metric.closedBall p a) : ‖q-p₀‖ ≤ 2*a := by
    have h := Metric.mem_closedBall.mp hq
    rw [dist_eq_norm] at h
    have h' : ‖q-p₀‖≤‖q-p‖+‖p-p₀‖ := by
      rw [show q-p₀=(q-p)+(p-p₀) by abel]
      exact norm_add_le _ _
    linarith only [h,h',hpNear,ha]
  have hBand (q : LiftState) (hq : q∈Metric.closedBall p a) : q.2.2∈Icc (0:ℝ) highTop := by
    have hh := (norm_snd_le (q-p₀).2).trans ((norm_snd_le (q-p₀)).trans (hBall q hq))
    change |q.2.2-p₀.2.2| ≤ 2*a at hh
    rw [hp₀] at hh
    change |q.2.2-z₀|≤2*a at hh
    have hHigh : 2*a≤highTop-z₀ := by
      have h₁ : 2*a≤a*4 := by linarith only [ha]
      exact h₁.trans ((le_div_iff₀ (by norm_num : (0:ℝ)<4)).mp haz')
    exact ⟨by linarith only [(abs_le.mp hh).1,haz,hz₀.1],
      (sub_le_sub_iff_right z₀).mp ((abs_le.mp hh).2.trans hHigh)⟩
  have hD (q : LiftState) (hq : q∈Metric.closedBall p a) : ‖derivativeBlockD (fderiv ℝ L q)‖ ≤ d := by
    have hHeight := hBand q hq
    have hG := hRefNear (show dist q p₀<a₀ by
      rw [dist_eq_norm]; linarith only [hBall q hq,haR,ha₀])
    change dist (fderiv ℝ R q) (fderiv ℝ R p₀)<eD at hG
    rw [dist_eq_norm] at hG
    have hStep : ‖fderiv ℝ L q-fderiv ℝ R p₀‖ ≤ 2*eD := by
      rw [show fderiv ℝ L q-fderiv ℝ R p₀=
        (fderiv ℝ L q-fderiv ℝ R q)+(fderiv ℝ R q-fderiv ℝ R p₀) by abel]
      exact (norm_add_le _ _).trans (by
        have ht := (hNear.first_error q hHeight).trans hme
        linarith only [ht,hG])
    exact (norm_le_norm_sub_add (derivativeBlockD (fderiv ℝ L q))
      (derivativeBlockD (fderiv ℝ R p₀))).trans (by
      have hh := (derivativeBlockD_norm_sub_le (fderiv ℝ L q) (fderiv ℝ R p₀)).trans hStep
      have hRef : ‖derivativeBlockD (fderiv ℝ R p₀)‖ ≤ d₀ := D.blockD_stable
      dsimp [d]
      linarith only [hh,hRef])
  obtain ⟨_,H,hBnd⟩ := hBlocks k hk₂
  have hJ := hBnd L hr.le hmr
    (fun q hq => by rw [←reference_lift_height_first_eq k δ ν ε η μ 0]; exact hNear.first_error q hq)
    (fun q hq => by rw [←reference_lift_height_second_eq k δ ν ε η μ 0]; exact hNear.second_error q hq)
  have hPhysical := physical_sheet_bounds (hL.differentiable (by norm_num)) S.angle_deck hLift hIn hJ.2.2
  have hRW : MapsTo R T T := fun x hx => by
    change liftProjection (R x)∈physicalWindow 0 highTop
    rw [hProjR.eq]
    exact (reference_precritical_band_forward P hμ hμρ) hx
  have hLW : MapsTo L T T := fun x hx => by
    change liftProjection (L x)∈physicalWindow 0 highTop
    rw [hLift.eq]
    exact hIn hx
  have hRLip (x : LiftState) (hx : x∈T) (y : LiftState) (hy : y∈T) :
      ‖R x-R y‖ ≤ M*‖x-y‖ := (liftHeightBand_convex 0 highTop).norm_image_sub_le_of_norm_fderiv_le
    (fun q _ => hR.differentiable (by norm_num) q) (fun q hq => (hMBound q hq).1) hy hx
  have hItLip (x y : LiftState) (hx : x∈T) (hy : y∈T) (n : ℕ) :
      ‖(R^[n]) x-(R^[n]) y‖ ≤ M^n*‖x-y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply',pow_succ',mul_assoc]
      exact (hRLip _ (hRW.iterate n hx) _ (hRW.iterate n hy)).trans (mul_le_mul_of_nonneg_left ih hM)
  let centerP : UpperSheetCenter := ((p.2.1:Circle),⟨p.2.2,hp₁⟩)
  let q := d+B*τ
  let C₀ := max 1 τ*a
  have hq : 0≤q := add_nonneg hd (mul_nonneg hB' hτ.le)
  have hC₀ : 0≤C₀ := mul_nonneg (zero_le_one.trans (le_max_left _ _)) ha.le
  have hEnterActual (c : UpperSheetCenter) (hc : β ≤ dist c.1 (rep:Circle)) :
      ∀ n : ℕ, dist ((F^[N+n]) (upperSheetPoint (S.stable c:Circle) c)) (liftProjection p)≤C₀*q^n := by
    let x : LiftState := (S.stable c,realAngleRep c.1,c.2.val)
    let y : LiftState := (quarterSheetCenter,realAngleRep c.1,c.2.val)
    have xT : x∈T := c.2.property
    have yT : y∈T := c.2.property
    have hdiff : ‖x-y‖ ≤ w := by
      change max ‖S.stable c-quarterSheetCenter‖ (max ‖realAngleRep c.1-realAngleRep c.1‖
        ‖c.2.val-c.2.val‖) ≤ w
      rw [sub_self,sub_self,norm_zero,max_self,max_eq_left (norm_nonneg _),Real.norm_eq_abs]
      exact S.stable_small.1 c
    have hNearX := iterate_error_of_lipschitz_on L R hLW hRW hM hr.le hRLip hNear.map_error xT N
    have hDiff := (hItLip x y xT yT N).trans (mul_le_mul_of_nonneg_left hdiff (pow_nonneg hM _))
    have hTri : ‖(L^[N]) x-(R^[N]) y‖ ≤ r*C+M^N*w := by
      rw [show (L^[N]) x-(R^[N]) y=((L^[N]) x-(R^[N]) x)+((R^[N]) x-(R^[N]) y) by abel]
      exact (norm_add_le _ _).trans (add_le_add hNearX hDiff)
    have hSmall : ‖(L^[N]) x-(R^[N]) y‖ ≤ a/4 := by
      have h := mul_le_mul_of_nonneg_right hmw hC
      exact hTri.trans (by nlinarith only [h,hwErr])
    have hX : liftProjection x=upperSheetPoint (S.stable c:Circle) c := by
      simp only [x,liftProjection,upperSheetPoint,realAngleRep_coe]
    have hY : liftProjection y=(quarter,c.1,c.2.val) := by
      simp only [y,liftProjection,quarter,quarterSheetCenter,realAngleRep_coe]
    have hpRef : liftProjection p₀=(quarter,((1/2-rep:ℝ):Circle),z₀) := by
      rw [hp₀]
      rfl
    have hpNear' : dist (liftProjection p₀) (liftProjection p) ≤ a/4 := by
      have h := (liftProjection_dist_le p p₀).trans (by simpa only [dist_eq_norm] using hpNear)
      rwa [dist_comm] at h
    have hPair := (liftProjection_dist_le ((L^[N]) x) ((R^[N]) y)).trans
      (by simpa only [dist_eq_norm] using hSmall)
    rw [hLift.iterate_right,hProjR.iterate_right,hX,hY] at hPair
    have hRef := hEnter N le_rfl c.1 c.2.val c.2.property hc
    rw [←hpRef] at hRef
    let T (z : UpperSheetCenter) := sheetCenter F hIn (S.stable z) z
    have hSemi : Semiconj (fun z : UpperSheetCenter => upperSheetPoint (S.stable z:Circle) z) T F :=
      fun z => (S.stable_maps hLift z).symm
    have hAtN : upperSheetPoint (S.stable ((T^[N]) c):Circle) ((T^[N]) c)=
        (F^[N]) (upperSheetPoint (S.stable c:Circle) c) := hSemi.iterate_right N c
    have hDist : dist (upperSheetPoint (S.stable ((T^[N]) c):Circle) ((T^[N]) c)) (liftProjection p) ≤ a := by
      rw [hAtN]
      have h₁ := dist_triangle ((F^[N]) (upperSheetPoint (S.stable c:Circle) c))
        ((G^[N]) (quarter,c.1,c.2.val)) (liftProjection p)
      have h₂ := dist_triangle ((G^[N]) (quarter,c.1,c.2.val)) (liftProjection p₀) (liftProjection p)
      linarith only [h₁,h₂,hPair,hRef,hpNear',ha]
    have hCenter : dist ((T^[N]) c) centerP ≤ a := by
      exact (upper_center_distance_le_graph_distance _ _ _ _).trans hDist
    have hConv := S.attracts_near_fixed_geom (hL.differentiable (by norm_num)) hLift hp₁ hShift hFix
      ha.le hd hB' hτ.le hMargin hD hPhysical.y_horiz ((T^[N]) c) hCenter
    intro n
    rw [hAtN] at hConv
    simpa only [Nat.add_comm N n,iterate_add_apply] using hConv n
  have hSaddle : LiftedSaddleSplit (fderiv ℝ L p) := by
    obtain ⟨ha',hb,hc,hd'⟩ := hJ.2.2 p hp₁
    apply lifted_saddle_split_of_blocks _ hB' hr.le (hmr.trans hB) ha' hb hc hd'
    have hLocal := hD p (Metric.mem_closedBall_self ha.le)
    have hρ := mul_le_mul_of_nonneg_right (hmw.trans hwτ) hB'
    nlinarith only [hLocal,hρ,hMargin₂]
  have hSeedInterior : p.1∈Ioo (0:ℝ) 1 := by
    have hpX := (norm_fst_le (p-p₀)).trans hpNear
    rw [hp₀] at hpX
    change |p.1-1/4|≤a/4 at hpX
    have hzMax := hz₀.2
    change z₀<1/4 at hzMax
    exact ⟨by linarith only [(abs_le.mp hpX).1,haz,hzMax],
      by linarith only [(abs_le.mp hpX).2,haz,hzMax]⟩
  have hUnstable : HasLocalUnstableLiftGraph L p (k:ℤ) :=
    local_unstable_lift_graph_of_blocks (hL.differentiable (by norm_num)) hShift ha hr.le
      hB' hd hd' hmSmall (fun q hq => hBand q hq) (fun q hq =>
        let h := hJ.2.2 q (hBand q hq)
        ⟨h.1,h.2.1,h.2.2.1,hD q hq⟩)
  refine ⟨p,hSeedInterior,hHeight',hShift,hFix,hSaddle,hUnstable,N+1,q,C₀,hq,hMargin,hC₀,
    fun a₁ z hZ hPhase => ?_⟩
  obtain ⟨x,hx,c,j,hj,hAt,hPhase'⟩ := S.crossing_phase_margin hLift hδ hδ' hν hν' hk₀ hOpp
    hw hw' hτ.le hwν hmw hNear.map_error a₁ z hZ hPhase
  refine ⟨x,hx,fun n => ?_⟩
  have hGeom := hEnterActual c hPhase' (n+(1-j))
  rw [←hAt,←iterate_add_apply] at hGeom
  have hAge : (N+(n+(1-j)))+j=N+1+n := by omega
  rw [hAge] at hGeom
  refine hGeom.trans (mul_le_mul_of_nonneg_left ?_ hC₀)
  rw [pow_add]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (pow_le_one₀ hq hMargin.le) (pow_nonneg hq n)

theorem perturbed_plaques_access_continued_quarter
    {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ ≤ 1/8) (hν : δ/(8*π) ≤ ν) (hν' : ν<δ/(4*π))
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z| ≤ B₀)
    (hμ : μ ≤ 0) (hμρ : |μ| ≤ ρ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ r : ℝ, 0<r ∧
      ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
        UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
        ∃ p : LiftState, p.1∈Ioo (0:ℝ) 1 ∧ p.2.2∈Ioo 0 highTop ∧ L p=p+deckTranslation (k:ℤ) 0 ∧
          F (liftProjection p)=liftProjection p ∧ LiftedSaddleSplit (fderiv ℝ L p) ∧
          HasLocalUnstableLiftGraph L p (k:ℤ) ∧
          ∀ a : ℝ, ∀ z : ℝ→UpperSheetCenter, ContinuousOn z (Icc a (a+2)) →
            (∀ x∈Icc a (a+2), ∀ y∈Icc a (a+2), dist (z x).1 (z y).1 ≤ (δ/320)*|x-y|) →
            ∃ x∈Ioo a (a+2),
              Tendsto (fun n : ℕ => (F^[n]) (upperSheetPoint (x:Circle) (z x))) atTop
                (𝓝 (liftProjection p)) := by
  obtain ⟨k₀,h⟩ := perturbed_plaques_access_continued_quarter_quantitative P hδ hδ' hν hν' hεB hB₀ hμ hμρ
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨r,hr,hn⟩ := h k hk
  refine ⟨r,hr,fun L F hL hDeck hLift hIn hNear => ?_⟩
  obtain ⟨p,hp,hZ,hS,hF,hSplit,hUnstable,hA⟩ := hn L F hL hDeck hLift hIn hNear
  exact ⟨p,hp,hZ,hS,hF,hSplit,hUnstable,hA.converges⟩

#print axioms UniformQuarterPlaqueApproach.converges
#print axioms perturbed_plaques_access_continued_quarter_quantitative
#print axioms perturbed_plaques_access_continued_quarter

end
end BasinCrisis
