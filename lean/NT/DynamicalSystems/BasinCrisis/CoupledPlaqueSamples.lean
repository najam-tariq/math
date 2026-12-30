import NT.DynamicalSystems.BasinCrisis.PlaqueHistoryObservation
import NT.DynamicalSystems.BasinCrisis.FullPlaqueDecomposition

namespace BasinCrisis

open Filter Function Set MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction BasinCrisis

noncomputable section

def realUnitLineLength : ProbabilityMeasure ℝ :=
  ⟨(volume : Measure ℝ).restrict (Ioc 0 1),⟨by
    simp only [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,sub_zero,ENNReal.ofReal_one]⟩⟩

def SeedInterval.lengthLaw (W : SeedInterval) : ProbabilityMeasure ℝ :=
  ⟨(ENNReal.ofReal W.width)⁻¹ • (volume : Measure ℝ).restrict (Ioc W.left W.right),⟨by
    rw [Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul,Real.volume_Ioc]
    change (ENNReal.ofReal W.width)⁻¹ * ENNReal.ofReal W.width = 1
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr W.width_pos).ne' ENNReal.ofReal_ne_top⟩⟩

theorem continuous_pastRecord {X : Type*} [TopologicalSpace X] {F : X→X}
    (hF : Continuous F) (n : ℕ) : Continuous (fun x => pastRecord F x n) :=
  continuous_pi fun j => hF.iterate (n-j)

def exactLineRecord {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (F : X→X) (hF : Continuous F) (start : ℝ→X) (hStart : Continuous start) (n : ℕ) (W : SeedInterval := .unit) :
    ProbabilityMeasure (ℕ→X) :=
  W.lengthLaw.map (f:=fun t => pastRecord F (start t) n)
    ((continuous_pastRecord hF n).comp hStart).measurable.aemeasurable

theorem exactLineRecord_shift {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (F : X→X) (hF : Continuous F) (start : ℝ→X) (hStart : Continuous start) (n : ℕ) (W : SeedInterval := .unit) :
    (exactLineRecord F hF start hStart n W).map (appendPresent_continuous hF).measurable.aemeasurable=
      exactLineRecord F hF start hStart (n+1) W := by
  apply Subtype.ext
  change ((W.lengthLaw : Measure ℝ).map (fun t => pastRecord F (start t) n)).map
    (appendPresent F) = (W.lengthLaw : Measure ℝ).map (fun t => pastRecord F (start t) (n+1))
  have hM : Measurable (fun t => pastRecord F (start t) n) := ((continuous_pastRecord hF n).comp hStart).measurable
  rw [Measure.map_map (appendPresent_continuous hF).measurable hM]
  congr 1
  exact funext fun t => pastRecord_append F (start t) n

abbrev BandState (lo hi : ℝ) := ↥(physicalWindow lo hi)

def bandDynamics (F : State→State) (lo hi : ℝ)
    (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi)) : BandState lo hi→BandState lo hi :=
  fun p => ⟨F p.val,hIn p.property⟩

theorem bandDynamics_cont (F : State→State) (hF : Continuous F) (lo hi : ℝ) (hIn) :
    Continuous (bandDynamics F lo hi hIn) :=
  (hF.comp continuous_subtype_val).subtype_mk _

def bandLine (lo hi : ℝ) (z : ℝ×ℝ) (hz : z.2∈Icc lo hi) (t : ℝ) : BandState lo hi :=
  ⟨liftProjection (t,z),hz⟩

theorem bandLine_cont (lo hi : ℝ) (z : ℝ×ℝ) (hz : z.2∈Icc lo hi) :
    Continuous (bandLine lo hi z hz) := by
  refine Continuous.subtype_mk ?_ _
  change Continuous (fun t : ℝ => ((t:Circle),((z.1:Circle),z.2)))
  exact (AddCircle.continuous_mk' (p := (1:ℝ))).prodMk continuous_const

def bandRecordLaw (F : State→State) (hF : Continuous F) (lo hi : ℝ)
    (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    (z : ℝ×ℝ) (hz : z.2∈Icc lo hi) (n : ℕ) (W : SeedInterval := .unit) : ProbabilityMeasure (ℕ→BandState lo hi) :=
  exactLineRecord _ (bandDynamics_cont F hF lo hi hIn) _ (bandLine_cont lo hi z hz) n W

def bandHorizontal (lo hi : ℝ) (p : BandState lo hi) : Circle := p.val.1

theorem bandHorizontal_cont (lo hi : ℝ) : Continuous (bandHorizontal lo hi) :=
  continuous_fst.comp continuous_subtype_val

private theorem measure_graph_bad_zero {P I : Type*} [MeasurableSpace P] [MeasurableSpace I]
    (p : P) (ν : ProbabilityMeasure I) {s : Set P} (hs : MeasurableSet s) (hp : p∈s) :
    (graphWithLaw p ν : Measure (P×I)) ((Prod.fst ⁻¹' s)ᶜ)=0 := by
  change ((ν : Measure I).map (Prod.mk p)) ((Prod.fst ⁻¹' s)ᶜ)=0
  have h : Measurable (Prod.mk p : I→P×I) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply h (hs.preimage measurable_fst).compl]
  have hE : Prod.mk p ⁻¹' (Prod.fst ⁻¹' s)ᶜ=(∅ : Set I) := by ext x; simp [hp]
  rw [hE,measure_empty]

/-- Present chart properties are checked on complete pieces of
the actual image of the original seed interval. -/
def PresentChartPropertyAt (L : LiftState→LiftState) (z : ℝ×ℝ) (lo hi : ℝ)
    (R : Set (HistoryCharts (BandState lo hi))) (n : ℕ) (W : SeedInterval := .unit) : Prop :=
  ∀ (j : ℤ) (inv : ℝ→ℝ) (H : HistoryCharts (BandState lo hi)),
    j∈completePlaqueIndices (fun t => ((L^[n]) (t,z)).1) W →
    (∀ t, ((L^[n]) (inv t,z)).1=t) →
    (∀ t : PlaqueInterval, (((H 0).1 t : BandState lo hi) : State)=
      liftProjection ((L^[n]) (inv ((j:ℝ)+(t:ℝ)),z))) → H∈R

def PresentChartProperty (L : LiftState→LiftState) (z : ℝ×ℝ) (lo hi : ℝ)
    (R : Set (HistoryCharts (BandState lo hi))) (W : SeedInterval := .unit) : Prop :=
  ∀ n, PresentChartPropertyAt L z lo hi R n W

def SeedPresentPiece (L : LiftState→LiftState) (z : ℝ×ℝ) (lo hi : ℝ) (n : ℕ)
    (q : C(PlaqueInterval,BandState lo hi)) (W : SeedInterval := .unit) : Prop :=
  ∃ j∈completePlaqueIndices (fun t => ((L^[n]) (t,z)).1) W, ∃ inv : ℝ→ℝ,
    (∀ u : ℝ, ((L^[n]) (inv u,z)).1=u) ∧
    ∀ t : PlaqueInterval, (q t).val=liftProjection ((L^[n]) (inv ((j:ℝ)+(t:ℝ)),z))

/-- The present chart is in the uniform closure of the
complete unit pieces generated from the seed after time N. -/
def seedTailCharts (L : LiftState→LiftState) (z : ℝ×ℝ) (lo hi : ℝ) (N : ℕ) (W : SeedInterval := .unit) :
    Set (HistoryCharts (BandState lo hi)) :=
  (fun H => (H 0).1) ⁻¹' closure {q | ∃ n≥N, SeedPresentPiece L z lo hi n q W}

theorem seedTailCharts_closed (L : LiftState→LiftState) (z : ℝ×ℝ) (lo hi : ℝ) (N : ℕ) (W : SeedInterval := .unit) :
    IsClosed (seedTailCharts L z lo hi N W) :=
  isClosed_closure.preimage (continuous_subtype_val.comp (continuous_apply 0))

theorem seedTailCharts_anti (L : LiftState→LiftState) (z : ℝ×ℝ) (lo hi : ℝ)
    {N M : ℕ} (h : N≤M) (W : SeedInterval := .unit) : seedTailCharts L z lo hi M W⊆seedTailCharts L z lo hi N W :=
  preimage_mono (closure_mono (fun _ ⟨n,hn,hq⟩ => ⟨n,h.trans hn,hq⟩))

theorem seedTailCharts_at (L : LiftState→LiftState) (z : ℝ×ℝ) (lo hi : ℝ)
    {N n : ℕ} (hn : N≤n) (W : SeedInterval := .unit) : PresentChartPropertyAt L z lo hi (seedTailCharts L z lo hi N W) n W := by
  intro j inv H hj hinv hh
  exact subset_closure ⟨n,hn,j,hj,inv,hinv,hh⟩

theorem seedTailCharts_uniform_approx {L : LiftState→LiftState} {z : ℝ×ℝ} {lo hi : ℝ}
    {H : HistoryCharts (BandState lo hi)} {N : ℕ} {W : SeedInterval} (h : H∈seedTailCharts L z lo hi N W)
    {ε : ℝ} (hε : 0<ε) :
    ∃ n≥N, ∃ q : C(PlaqueInterval,BandState lo hi), SeedPresentPiece L z lo hi n q W ∧
      ∀ t : PlaqueInterval, dist (q t) ((H 0).1 t)<ε := by
  obtain ⟨q,⟨n,hn,hq⟩,hDist⟩ := Metric.mem_closure_iff.1 h ε hε
  exact ⟨n,hn,q,hq,fun t =>
    (ContinuousMap.dist_apply_le_dist (f:=q) (g:=(H 0).1) t).trans_lt (by simpa only [dist_comm] using hDist)⟩

set_option maxHeartbeats 1000000 in
/-- At a finite time the complete pieces give a joint law with
the exact weights of the original horizontal line. Filling in
the small discarded mass on a retained graph leaves the exact
and approximate history laws with a shared part. -/
theorem coupled_joint_history_sample_of_trim
    (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L)
    (F : State→State) (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    (lo hi : ℝ) (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    {Hₓ : ℝ} (hHₓ : 0≤Hₓ)
    (hHorizontal : ∀ y∈liftProjection ⁻¹' physicalWindow lo hi, ∀ v : ℝ×ℝ, ‖v‖≤1 →
      |(fderiv ℝ (fderiv ℝ L) y (1,v) (1,v)).1|≤Hₓ)
    (z : ℝ×ℝ) (hz : z.2∈Icc lo hi)
    (W : SeedInterval) (R : Set (HistoryCharts (BandState lo hi))) (hR : MeasurableSet R)
    (n : ℕ) (hKeep : PresentChartPropertyAt L z lo hi R n W) (err : ℝ≥0∞)
    (hTrim : (2≤Λ^n*W.width ∧ ENNReal.ofReal (W.width⁻¹*(2/Λ^n))≤err) ∨
      let f (t : ℝ) := ((L^[n]) (t,z)).1
      2≤f W.right-f W.left ∧
      ∃ a b : ℝ, f a=(⌈f W.left⌉:ℤ) ∧ f b=(⌊f W.right⌋:ℤ) ∧
        (W.lengthLaw : Measure ℝ) (Ioc W.left W.right \ Ioc a b)≤err) :
    let δ := ((Hₓ+A*(2*H/(Λ^2-A-B)))/Λ)/(Λ-1)
    let X := BandState lo hi
    let e : HistoryCharts X × PlaqueInterval→ℕ→X := chartEvaluation
    ∃ ζ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval),
      ENNReal.ofReal (Real.exp (-δ)) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ : Measure (HistoryCharts X × PlaqueInterval))≤(ζ : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (ζ : Measure (HistoryCharts X × PlaqueInterval))≤ENNReal.ofReal (Real.exp δ) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (ζ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal lo hi))ᶜ)=0 ∧
      (∀ i < n, (ζ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt (bandDynamics F lo hi hIn) Λ i)ᶜ)=0) ∧
      (ζ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0 ∧
      ∃ common r s : Measure (ℕ→X),
        (bandRecordLaw F hF lo hi hIn z hz n W : Measure _)=common+r ∧
        (ζ : Measure (HistoryCharts X × PlaqueInterval)).map e=common+s ∧ r univ≤err ∧ s univ≤err := by
  let X := BandState lo hi
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (show IsCompact (physicalWindow lo hi) from slab_compact lo hi)
  let G := bandDynamics F lo hi hIn
  let start := bandLine lo hi z hz
  let recd (t : ℝ) := pastRecord G (start t) n
  let e : HistoryCharts X × PlaqueInterval→ℕ→X := chartEvaluation
  have hE : Measurable e := by
    apply measurable_pi_lambda
    intro i
    have hc : Continuous (fun p : HistoryCharts X × PlaqueInterval => (p.1 i).1) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
    exact (hc.eval continuous_snd).measurable
  have hG : Continuous G := bandDynamics_cont F hF lo hi hIn
  have hRec : Measurable recd := by
    apply measurable_pi_lambda
    intro i
    exact ((hG.iterate (n-i)).comp (bandLine_cont lo hi z hz)).measurable
  have hProj (k : ℕ) (t : ℝ) : (((G^[k]) (start t)) : State)=liftProjection ((L^[k]) (t,z)) := by
    have h₁ : Semiconj (Subtype.val : X→State) G F := fun _ => rfl
    rw [h₁.iterate_right k,hLift.iterate_right k]
    rfl
  have hK (k : ℕ) (t : ℝ) : (L^[k]) (t,z)∈liftProjection ⁻¹' physicalWindow lo hi := by
    change liftProjection ((L^[k]) (t,z))∈physicalWindow lo hi
    rw [←hProj]
    exact ((G^[k]) (start t)).property
  let g (k : ℕ) (t : ℝ) := (((L^[k]) (t,z))).1
  let C := (Hₓ+A*(2*H/(Λ^2-A-B)))/Λ
  let δ := C/(Λ-1)
  have hpΛ : 0 < Λ := zero_lt_one.trans D.expander
  have hC : 0≤C := div_nonneg (add_nonneg hHₓ (mul_nonneg D.horizontalCross_nonneg
    (div_nonneg (mul_nonneg (by norm_num) D.hessian_nonneg) (by linarith only [D.curvature_room])))) hpΛ.le
  have hδ : 0≤δ := div_nonneg hC (by linarith only [D.expander])
  obtain ⟨J,h₀,hg,hStep,hJ,hLog⟩ := lifted_horizontal_jacobian_sharp L hL D hHₓ hHorizontal z hK
  obtain ⟨hGrow,hDist⟩ := horizontal_iterate_log_distortion g J D.expander hC h₀ hg hStep hJ hLog
  have hp (t : ℝ) : 0 < deriv (g n) t := (pow_pos hpΛ n).trans_le (hGrow n t)
  have hMon : StrictMono (g n) := strictMono_of_deriv_pos hp
  have hWide : 2≤g n W.right-g n W.left := hTrim.elim
    (fun h => h.1.trans (mul_sub_le_image_sub_of_le_deriv (hg n) (hGrow n) W.proper.le))
    (fun h => h.1)
  obtain ⟨a,b,inv,ha,hab,hb,hA,hB,hInv,p,hpLaw,hSplit,hRawLoss⟩ :=
    pushforward_complete_piece_decomposition_on (g n) (hg n)
      (one_le_pow₀ D.expander.le) (hGrow n) W hWide recd hRec
  let I := ↥(completePlaqueIndices (g n) W : Set ℤ)
  let raw (j : I) := ENNReal.ofReal (inv ((j.val:ℝ)+1)-inv (j.val:ℝ))
  let scale := (ENNReal.ofReal W.width)⁻¹
  let dis (j : I) := scale * raw j
  let ends : Measure (ℕ→X) := scale • ((volume : Measure ℝ).restrict (Ioc W.left W.right \ Ioc a b)).map recd
  have hLoss : ends univ ≤ err := by
    rcases hTrim with ⟨_,hBound⟩ | ⟨_,a',b',ha',hb',hBound⟩
    · apply le_trans _ hBound
      rw [Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_mul (inv_nonneg.mpr W.width_pos.le),
        ENNReal.ofReal_inv_of_pos W.width_pos]
      exact mul_le_mul_right hRawLoss _
    · have hEq1 : a=a' := hMon.injective (hA.trans ha'.symm)
      have hEq2 : b=b' := hMon.injective (hB.trans hb'.symm)
      dsimp only [ends]
      rw [Measure.smul_apply,Measure.map_apply hRec MeasurableSet.univ,preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter,
        hEq1,hEq2]
      change (scale • (volume : Measure ℝ).restrict (Ioc W.left W.right))
        (Ioc W.left W.right \ Ioc a' b')≤err at hBound
      rwa [Measure.smul_apply,Measure.restrict_apply (measurableSet_Ioc.diff measurableSet_Ioc),
        inter_eq_left.mpr diff_subset] at hBound
  have hSample (j : I) :
      ∃ H : HistoryCharts X, ∃ ν : ProbabilityMeasure PlaqueInterval,
        H∈chartWrapSet (bandHorizontal lo hi) ∧ (∀ i < n, H∈chartGoodAt G Λ i) ∧ H∈R ∧
        ENNReal.ofReal (Real.exp (-δ)) • (unitPlaqueLength : Measure PlaqueInterval)≤(ν : Measure _) ∧
        (ν : Measure _)≤ENNReal.ofReal (Real.exp δ) • (unitPlaqueLength : Measure PlaqueInterval) ∧
        (graphWithLaw H ν : Measure _).map e=(p j : Measure ℝ).map recd := by
    let t := (j.val:ℝ)
    let x := inv t
    let y := inv (t+1)
    have hxy : x < y := hMon.lt_iff_lt.mp (by change g n (inv t) < g n (inv (t+1)); rw [hInv,hInv]; linarith)
    have hDᵤ (u : ℝ) (hu : u∈Icc x y) (v : ℝ) (hv : v∈Icc x y) :
        |Real.log (deriv (g n) u)-Real.log (deriv (g n) v)|≤δ := by
      have h1 := hMon.monotone hu.1
      have h2 := hMon.monotone hu.2
      have h3 := hMon.monotone hv.1
      have h4 := hMon.monotone hv.2
      dsimp [x,y] at h1 h2 h3 h4
      rw [hInv] at h1 h2 h3 h4
      have hW : |g n u-g n v|≤1 := abs_le.mpr ⟨by linarith only [h1,h4],by linarith only [h2,h3]⟩
      exact (hDist n u v).trans ((mul_le_mul_of_nonneg_left hW hδ).trans_eq (mul_one _))
    obtain ⟨ν,hν,hLo,hHi⟩ := normalized_full_plaque_law (g n) (hg n) hp hxy (hInv t) (hInv (t+1)) hDᵤ
    obtain ⟨H,hH,hWrap,hPast,hBack⟩ :=
      coupled_unit_history_plaque L hL F hLift lo hi D z hK n j.val inv hInv
    have hProtected : H∈R := hKeep j.val inv H j.property hInv (fun t => by
      simpa only [pastRecord,Nat.sub_zero] using hH 0 t)
    refine ⟨H,ν,hWrap,?_,hProtected,hLo,hHi,?_⟩
    · intro i hi
      refine ⟨fun s => Subtype.ext (hPast i hi s),fun s u => ?_⟩
      simpa only [min_eq_left hi.le] using hBack i s u
    · let T (u : ℝ) := g n u-t
      have hTm : Measurable T := (hg n).continuous.measurable.sub_const _
      have hpEq : (p j : Measure ℝ) =
          (raw j)⁻¹ • (volume : Measure ℝ).restrict (Ioc x y) := hpLaw j
      have hA : ∀ᵐ u ∂(p j : Measure ℝ), u∈Ioc x y := by
        rw [hpEq]
        exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
      have hBound (u : ℝ) (hu : u∈Ioc x y) : T u∈Icc (0:ℝ) 1 := by
        have h1 := hMon.monotone hu.1.le
        have h2 := hMon.monotone hu.2
        dsimp [x,y] at h1 h2
        rw [hInv] at h1 h2
        exact ⟨by change 0≤g n u-t; linarith only [h1],by change g n u-t≤1; linarith only [h2]⟩
      have hMap : (p j : Measure ℝ).map (unitize ∘ T)=(ν : Measure PlaqueInterval) := by
        rw [unitize_mapped_law (p j : Measure ℝ) T hTm (hA.mono fun {u} hu => hBound u hu),hν,hpEq]
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
      change ((ν : Measure PlaqueInterval).map (Prod.mk H)).map e=_
      have hMk : Measurable (Prod.mk H : PlaqueInterval→HistoryCharts X × PlaqueInterval) :=
        measurable_const.prodMk measurable_id
      rw [←hMap,Measure.map_map hMk (unitize_continuous.measurable.comp hTm),
        Measure.map_map hE (hMk.comp (unitize_continuous.measurable.comp hTm))]
      apply Measure.map_congr
      filter_upwards [hA] with u hu
      let s := unitize (T u)
      have hB := hBound u hu
      have hs : (s:ℝ)=T u := by
        change max 0 (min (T u) 1)=T u
        rw [min_eq_left hB.2,max_eq_right hB.1]
      have hIx : inv (t+(s:ℝ))=u := by
        apply hMon.injective
        rw [hInv,hs]
        unfold T
        ring
      funext i
      apply Subtype.ext
      change (((H i).1 s : BandState lo hi) : State) = ((G^[n-i]) (start u) : State)
      rw [hH i s,hIx,hProj]
      rfl
  choose H ν hWrap hPast hProtected hLo hHi hPush using hSample
  have hIndex : ⌈g n W.left⌉ ∈ completePlaqueIndices (g n) W := by
    refine Finset.mem_Ico.mpr ⟨le_rfl,?_⟩
    change ⌈g n W.left⌉ < ⌊g n W.right⌋
    exact_mod_cast (show (⌈g n W.left⌉:ℝ) < (⌊g n W.right⌋:ℝ) by
      linarith only [Int.ceil_lt_add_one (g n W.left),Int.lt_floor_add_one (g n W.right),hWide])
  let j₀ : I := ⟨⌈g n W.left⌉,hIndex⟩
  let backup := H j₀
  have hσ : (bandRecordLaw F hF lo hi hIn z hz n W : Measure (ℕ→X))=
      Measure.sum (fun j : I => dis j • ((graphWithLaw (H j) (ν j) : Measure _).map e))+ends := by
    change (scale • (volume : Measure ℝ).restrict (Ioc W.left W.right)).map recd=_
    rw [Measure.map_smul,hSplit]
    ext v hv
    simp only [Measure.smul_apply,Measure.add_apply,Measure.sum_apply _ hv,smul_eq_mul,
      dis,ends,hPush,mul_assoc,ENNReal.tsum_mul_left,mul_add]
    rfl
  have hcl : ENNReal.ofReal (Real.exp (-δ))≤1 := by rw [←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ))
  have hch : 1≤ENNReal.ofReal (Real.exp δ) := by rw [←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr hδ)
  obtain ⟨ζ,hζ,hL',hU',hZ⟩ := fill_joint_mixture e hE unitPlaqueLength H ν dis backup _ ends
    _ _ hcl hch (fun j => ⟨hLo j,hHi j⟩) hσ
  have hGood {U : Set (HistoryCharts X)} (hU : MeasurableSet U)
      (hHU : ∀ j, H j∈U) (hBU : backup∈U) :
      (ζ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' U)ᶜ)=0 := by
    rw [hζ,Measure.add_apply,Measure.sum_apply _ (hU.preimage measurable_fst).compl,
      Measure.smul_apply,measure_graph_bad_zero _ _ hU hBU,smul_zero,add_zero]
    simp only [Measure.smul_apply,smul_eq_mul,measure_graph_bad_zero _ _ hU (hHU _),mul_zero,tsum_zero]
  refine ⟨ζ,hL',hU',hGood (chartWrapSet_closed (bandHorizontal_cont lo hi)).measurableSet hWrap (hWrap j₀),
    fun i hi => hGood (chartGoodAt_closed hG Λ i).measurableSet (fun j => hPast j i hi) (hPast j₀ i hi),
    hGood hR hProtected (hProtected j₀),_,ends,ends univ • ((graphWithLaw backup unitPlaqueLength : Measure (HistoryCharts X × PlaqueInterval)).map e),
    hσ,hZ,hLoss,?_⟩
  · have hB : (graphWithLaw backup unitPlaqueLength : Measure (HistoryCharts X × PlaqueInterval)) univ=1 :=
      measure_univ
    rw [Measure.smul_apply,Measure.map_apply hE MeasurableSet.univ,preimage_univ,hB,smul_eq_mul,mul_one]
    exact hLoss

theorem coupled_joint_history_sample
    (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L)
    (F : State→State) (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    (lo hi : ℝ) (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    {Hₓ : ℝ} (hHₓ : 0≤Hₓ)
    (hHorizontal : ∀ y∈liftProjection ⁻¹' physicalWindow lo hi, ∀ v : ℝ×ℝ, ‖v‖≤1 →
      |(fderiv ℝ (fderiv ℝ L) y (1,v) (1,v)).1|≤Hₓ)
    (z : ℝ×ℝ) (hz : z.2∈Icc lo hi)
    (W : SeedInterval) (R : Set (HistoryCharts (BandState lo hi))) (hR : MeasurableSet R)
    (n : ℕ) (hKeep : PresentChartPropertyAt L z lo hi R n W) (hn : 2≤Λ^n*W.width) :
    let δ := ((Hₓ+A*(2*H/(Λ^2-A-B)))/Λ)/(Λ-1)
    let X := BandState lo hi
    let e : HistoryCharts X × PlaqueInterval→ℕ→X := chartEvaluation
    ∃ ζ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval),
      ENNReal.ofReal (Real.exp (-δ)) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ : Measure (HistoryCharts X × PlaqueInterval))≤(ζ : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (ζ : Measure (HistoryCharts X × PlaqueInterval))≤ENNReal.ofReal (Real.exp δ) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (ζ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal lo hi))ᶜ)=0 ∧
      (∀ i < n, (ζ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt (bandDynamics F lo hi hIn) Λ i)ᶜ)=0) ∧
      (ζ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0 ∧
      ∃ common r s : Measure (ℕ→X),
        (bandRecordLaw F hF lo hi hIn z hz n W : Measure _)=common+r ∧
        (ζ : Measure (HistoryCharts X × PlaqueInterval)).map e=common+s ∧ r univ≤ENNReal.ofReal (W.width⁻¹*(2/Λ^n)) ∧ s univ≤ENNReal.ofReal (W.width⁻¹*(2/Λ^n)) := by
  exact coupled_joint_history_sample_of_trim L hL F hF hLift lo hi hIn D hHₓ hHorizontal z hz W R hR n hKeep _
    (Or.inl ⟨hn,le_rfl⟩)

#print axioms SeedInterval.lengthLaw
#print axioms seedTailCharts_closed
#print axioms seedTailCharts_at
#print axioms seedTailCharts_uniform_approx
#print axioms exactLineRecord_shift
#print axioms coupled_joint_history_sample_of_trim
#print axioms coupled_joint_history_sample

end
end BasinCrisis
