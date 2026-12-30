import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveScheduledSeedVisits

namespace AutonomousStrange.BaseProjective

open Set Filter Function MeasureTheory
open scoped Topology ENNReal BigOperators
noncomputable section

/-- The initial region is the union of four components whose
circle diameter is at most 3/b. -/
theorem firstCritical_measure_le (b τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow) :
    volume (firstCritical b τ) ≤ ENNReal.ofReal (24/b) := by
  have hb₀ : 0 < b := by linarith
  rw [firstCritical_four_arcs b τ hb hτ]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  have h (i : InitialArcLabel) :
      volume (initialArc (initialBandRadius b) τ i) ≤ ENNReal.ofReal (2*(3/b)) := by
    by_cases hn : (initialArc (initialBandRadius b) τ i).Nonempty
    · obtain ⟨x,hx⟩ := hn
      have hSub : initialArc (initialBandRadius b) τ i⊆Metric.closedBall x (3/b) :=
        fun y hy => Metric.mem_closedBall.mpr (initialArc_dist_le b τ hb hτ i hy hx)
      apply (measure_mono hSub).trans
      rw [AddCircle.volume_closedBall]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    · rw [not_nonempty_iff_eq_empty.mp hn,measure_empty]
      exact zero_le _
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  simp only [Finset.sum_const,Finset.card_univ,InitialArcLabel,Fintype.card_prod,Fintype.card_bool]
  apply ENNReal.ofReal_le_ofReal
  rw [nsmul_eq_mul]
  push_cast
  ring_nf
  norm_num

private theorem window_volume_le_real (J : Set UnitAddCircle) (hJ : MeasurableSet J)
    (ω : UnitAddCircle) (s : ℕ) (w : ℝ) (hw : volume J ≤ ENNReal.ofReal w) :
    volume (twoSidedBaseWindow J ω s) ≤ ENNReal.ofReal (((2*s+3:ℕ):ℝ)*w) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact (twoSidedBaseWindow_measure_le J hJ ω s).trans (mul_le_mul_left' hw _)

private theorem inv_pow_times_power_le (b : ℝ) (hb : 1 ≤ b) (k n l : ℕ) (h : k+l ≤ n) :
    b^k*(b⁻¹)^n ≤ (b⁻¹)^l := by
  have hb₀ : 0<b := zero_lt_one.trans_le hb
  calc
    _ ≤ b^k*(b⁻¹)^(k+l) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hb) h) (by positivity)
    _ = _ := by rw [pow_add,←mul_assoc,←mul_pow,mul_inv_cancel₀ hb₀.ne',one_pow,one_mul]

private theorem window_card_le_power {b : ℝ} (hb : 1 ≤ b) {s k : ℕ} (hs : (s:ℝ) ≤ b^k) :
    ((2*s+3:ℕ):ℝ) ≤ 5*b^k := by
  push_cast
  linarith only [hs,(one_le_pow₀ hb : 1 ≤ b^k)]

private theorem first_higher_window_real_le (b : ℝ) (hb : 24 ≤ b) (M m : ℕ)
    (hM : 0<M) (hm : m ≤ firstNextReturnHorizon b M) :
    ((2*m+3:ℕ):ℝ)*(8*firstHigherWidth b M) ≤ 160*(1+(4:ℝ)^M)/b := by
  have hb₀ : 0<b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  let N := firstNextReturnHorizon b M
  have hN₀ : 1 ≤ N := (one_le_pow₀ (by decide : (1:ℕ)≤4)).trans (firstNextReturnHorizon_bounds b hb M).1
  have hN₁ : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN₀
  have hN : (N:ℝ) ≤ b^M := by
    calc
      _ = (N:ℝ)*1 := (mul_one _).symm
      _ ≤ (N:ℝ)^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hN₁ (Nat.cast_nonneg _)
      _ ≤ _ := (firstNextReturnHorizon_bounds b hb M).2
  have hm' : (m:ℝ) ≤ b^M := (by exact_mod_cast hm : (m:ℝ) ≤ (N:ℝ)).trans hN
  have hfac : 32/Real.pi ≤ (32:ℝ) := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith only [Real.pi_gt_three]
  have hw : 8*firstHigherWidth b M ≤ 32*(1+(4:ℝ)^M)*(b⁻¹)^(2*M) := by
    have hd : ((2/b:ℝ)^2)^M=(4:ℝ)^M*(b⁻¹)^(2*M) := by
      rw [show (2/b:ℝ)^2=4*(b⁻¹)^2 by rw [div_eq_mul_inv]; ring,mul_pow,pow_mul]
    unfold firstHigherWidth
    rw [hd,pow_mul]
    calc
      _ = (32/Real.pi)*((1+(4:ℝ)^M)*((b⁻¹)^2)^M) := by ring
      _ ≤ 32*((1+(4:ℝ)^M)*((b⁻¹)^2)^M) := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (5*b^M)*(32*(1+(4:ℝ)^M)*(b⁻¹)^(2*M)) :=
      mul_le_mul (window_card_le_power hb₁ hm') hw (by unfold firstHigherWidth; positivity) (by positivity)
    _ = (160*(1+(4:ℝ)^M))*(b^M*(b⁻¹)^(2*M)) := by ring
    _ ≤ (160*(1+(4:ℝ)^M))*b⁻¹ :=
      mul_le_mul_of_nonneg_left (by simpa only [pow_one] using
        (inv_pow_times_power_le b hb₁ M (2*M) 1 (by omega))) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]

private theorem next_higher_window_real_le (b : ℝ) (hb : 24 ≤ b) (M s u : ℕ)
    (hs : (s:ℝ) ≤ b^(4*M)) (hu : 4*M+1 ≤ u/2) :
    ((2*s+3:ℕ):ℝ)*(8*secondBaseDiameter b u) ≤ 320/b := by
  have hb₀ : 0<b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  have hpi : 64/Real.pi ≤ (64:ℝ) := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith only [Real.pi_gt_three]
  have hw : 8*secondBaseDiameter b u ≤ 64*(b⁻¹)^(u/2) := by
    unfold secondBaseDiameter
    rw [←mul_assoc,show 8*(8/Real.pi)=64/Real.pi by ring]
    exact mul_le_mul_of_nonneg_right hpi (by positivity)
  calc
    _ ≤ (5*b^(4*M))*(64*(b⁻¹)^(u/2)) :=
      mul_le_mul (window_card_le_power hb₁ hs) hw (by unfold secondBaseDiameter; positivity) (by positivity)
    _ = 320*(b^(4*M)*(b⁻¹)^(u/2)) := by ring
    _ ≤ 320*b⁻¹ := mul_le_mul_of_nonneg_left (by simpa only [pow_one] using
      (inv_pow_times_power_le b hb₁ (4*M) (u/2) 1 hu)) (by norm_num)
    _ = _ := by rw [div_eq_mul_inv]

def cleanStartConstant (M : ℕ) : ℝ :=
  24*((2*M+3:ℕ):ℝ)+160*(1+(4:ℝ)^M)+3*320+256

private def prefixCharges (M : ℕ) : Fin 4→ℝ :=
  ![24*((2*M+3:ℕ):ℝ),160*(1+(4:ℝ)^M),320,320]

set_option maxHeartbeats 1000000 in
/-- The actual finite prefix costs only a constant divided by b.
This uses all four old marks and the fifth certificate's parent. -/
theorem FifthSchedulePrefix.initial_window_bound {b α : ℝ} {hb₀ : 0 < b} {c : ℝ}
    {A M L : ℕ} {U : Set ℝ} (D : ScheduledMovingCell b α hb₀ c A M L 0 3 U)
    {m n q : ℕ} (D₀ : FifthSchedulePrefix D m n q) (hb : 24 ≤ b) (hM : 0 < M)
    (hAb : (A:ℝ) ≤ b^(2*M)) {τ : ℝ} (hτ : τ∈U) :
    let W (I : Set UnitAddCircle) (s : ℕ) := twoSidedBaseWindow I (α:UnitAddCircle) s
    volume (markWindows W (D.level τ) D.size ∪ W (closure (D.parent τ)) D.next) ≤
      ENNReal.ofReal ((cleanStartConstant M-256)/b) := by
  dsimp only
  let W (I : Set UnitAddCircle) (s : ℕ) := twoSidedBaseWindow I (α:UnitAddCircle) s
  have hb₁ : 1 ≤ b := by linarith
  have hPow : b^(2*M) ≤ b^(4*M) := pow_le_pow_right₀ hb₁ (by omega)
  have hq : (q:ℝ) ≤ b^(4*M) := ((by exact_mod_cast D₀.last_cap : (q:ℝ) ≤ (A:ℝ)).trans hAb).trans hPow
  have hn : (n:ℝ) ≤ b^(4*M) := (by exact_mod_cast D₀.order₂ : (n:ℝ) ≤ (q:ℝ)).trans hq
  have hr : (D.next:ℝ) ≤ b^(4*M) := by
    have hK : (2:ℕ)*scaleGapMultiplier 0=1024 := by decide
    have ht := D.time.2
    have hA₁ : squareHorizon A 1=A^2 := by simp [squareHorizon]
    rw [hK,hA₁] at ht
    have h' : D.next ≤ A^2 := by omega
    have h'' : (D.next:ℝ) ≤ (A:ℝ)^2 := by exact_mod_cast h'
    exact h''.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hAb 2).trans_eq (by rw [←pow_mul]; congr 1 <;> omega))
  have hmlo : 4*M+1 ≤ m/2 := by have := D₀.lower; omega
  have hnlo : 4*M+1 ≤ n/2 := by have := D₀.order₁; omega
  have hqlo : 4*M+1 ≤ q/2 := by have := D₀.order₁; have := D₀.order₂; omega
  have hVol (i : Fin 3) : volume (D.level τ i.succ) ≤ ENNReal.ofReal (8*(D.past i).width) := by
    rw [D.past_region τ hτ,measure_congr ((D.past i).arcs.closure_region_ae_eq hτ)]
    have hw : 0 ≤ (D.past i).width := by
      rw [D₀.widths]
      fin_cases i
      · exact (firstHigherWidth_pos b hb₀ M).le
      · exact (secondBaseDiameter_pos b hb₀ m).le
      · exact (secondBaseDiameter_pos b hb₀ n).le
    exact (D.past i).arcs.measure_region_le hw hτ
  have hTerms (i : Fin 4) :
      volume (W (D.level τ i) (D.size i)) ≤ ENNReal.ofReal (prefixCharges M i/b) := by
    cases i using Fin.cases with
    | zero =>
      have hI : D.level τ 0=firstCritical b τ := (D.history.stage τ hτ).scheme.initial
      rw [hI,D.initial_size]
      refine (window_volume_le_real _ (firstCritical_isOpen b τ).measurableSet _ _
        (24/b) (firstCritical_measure_le b τ hb (D.window hτ))).trans (ENNReal.ofReal_le_ofReal ?_)
      change ((2*M+3:ℕ):ℝ)*(24/b) ≤ (24*((2*M+3:ℕ):ℝ))/b
      exact (by ring : ((2*M+3:ℕ):ℝ)*(24/b)=(24*((2*M+3:ℕ):ℝ))/b).le
    | succ i =>
      have hMeas : MeasurableSet (D.level τ i.succ) := by
        rw [D.past_region τ hτ]
        exact isClosed_closure.measurableSet
      refine (window_volume_le_real _ hMeas _ _ _ (hVol i)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [D₀.widths,D₀.size_eq]
      fin_cases i
      · exact first_higher_window_real_le b hb M m hM D₀.first_cap
      · exact next_higher_window_real_le b hb M n m hn hmlo
      · exact next_higher_window_real_le b hb M q n hq hnlo
  have hTop : volume (W (closure (D.parent τ)) D.next) ≤ ENNReal.ofReal (320/b) := by
    have hVolTop : volume (closure (D.parent τ)) ≤ ENNReal.ofReal (8*secondBaseDiameter b q) := by
      rw [←D.top_eq τ hτ,measure_congr (D.top.closure_region_ae_eq hτ),←D₀.split_eq]
      exact D.top.measure_region_le (secondBaseDiameter_pos b hb₀ _).le hτ
    exact (window_volume_le_real _ isClosed_closure.measurableSet _ _ _ hVolTop).trans
      (ENNReal.ofReal_le_ofReal (next_higher_window_real_le b hb M _ _ hr hqlo))
  have hSum : volume (markWindows W (D.level τ) D.size) ≤
      ENNReal.ofReal ((24*((2*M+3:ℕ):ℝ)+160*(1+(4:ℝ)^M)+2*320)/b) := by
    unfold markWindows
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    refine (Finset.sum_le_sum fun i _ => hTerms i).trans ?_
    have hp (i : Fin 4) : 0≤prefixCharges M i/b := by
      fin_cases i
      · change 0≤(24*((2*M+3:ℕ):ℝ))/b; positivity
      · change 0≤(160*(1+(4:ℝ)^M))/b; positivity
      · change 0≤(320:ℝ)/b; positivity
      · change 0≤(320:ℝ)/b; positivity
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),Fin.sum_univ_four]
    apply ENNReal.ofReal_le_ofReal
    change 24*((2*M+3:ℕ):ℝ)/b + 160*(1+(4:ℝ)^M)/b + 320/b + 320/b ≤ _
    ring_nf
    exact le_rfl
  refine (measure_union_le _ _).trans ((add_le_add hSum hTop).trans ?_)
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold cleanStartConstant
  ring_nf
  exact le_rfl

/-- The full set uses measurable windows, including individual
closed marks at all the scheduled levels. -/
theorem ScheduledLayer.allBaseExclusions_measurable {b α σ : ℝ} {hb : 0<b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count) (hτ : τ∈((X.run P 0).interval (path 0)).carrier) :
    MeasurableSet (X.allBaseExclusions P path τ) := by
  unfold ScheduledLayer.allBaseExclusions
  let D := ((X.run P 0).interval (path 0)).state
  refine MeasurableSet.union ?_ (MeasurableSet.union ?_
    (X.closedFutureExclusions_measurable P τ path 0))
  · unfold markWindows
    apply MeasurableSet.iUnion
    intro i
    apply twoSidedBaseWindow_measurable
    cases i using Fin.cases with
    | zero =>
      have h : D.level τ 0=firstCritical b τ := (D.history.stage τ hτ).scheme.initial
      rw [h]
      exact (firstCritical_isOpen b τ).measurableSet
    | succ i =>
      rw [D.past_region τ hτ]
      exact isClosed_closure.measurableSet
  · exact twoSidedBaseWindow_measurable _ isClosed_closure.measurableSet _ _

set_option maxHeartbeats 950000 in
/-- For a concrete fifth-cell bootstrap, the complete exclusion
set, not just its tail, has measure at most C(M)/b. -/
theorem ScheduledLayer.single_allBaseExclusions_bound {b α σ : ℝ} {hb : 0<b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (I : ScheduledInterval b α hb c A M L 0) {m n q : ℕ}
    (D₀ : FifthSchedulePrefix I.state m n q) (hM : 0<M) (hAb : (A:ℝ) ≤ b^(2*M))
    {τ : ℝ} (path : (j : ℕ)→Fin ((ScheduledLayer.single I).run P j).count)
    (hPath : ∀ j, τ∈(((ScheduledLayer.single I).run P j).interval (path j)).carrier) :
    volume ((ScheduledLayer.single I).allBaseExclusions P path τ) ≤ ENNReal.ofReal (cleanStartConstant M/b) := by
  let X := ScheduledLayer.single I
  let W (J : Set UnitAddCircle) (s : ℕ) := twoSidedBaseWindow J (α:UnitAddCircle) s
  let F := markWindows W (I.state.level τ) I.state.size
  let V := W (closure (I.state.parent τ)) I.state.next
  let Z := X.closedFutureExclusions P path τ 0
  have hb₁ : 1 ≤ b := by have := P.base; linarith
  have ht : 4 ≤ I.state.next := by
    have hA := P.horizon
    have h := (squareHorizon_return_lower A 0 hA).trans I.state.time.1
    have ha : squareHorizon A 0=A := by simp [squareHorizon]
    rw [ha] at h
    omega
  have hF : volume (F∪V) ≤ ENNReal.ofReal ((cleanStartConstant M-256)/b) :=
    D₀.initial_window_bound I.state P.base hM hAb (hPath 0)
  have hZ : volume Z ≤ ENNReal.ofReal (256/b) := by
    unfold Z
    rw [measure_congr (X.closedFutureExclusions_ae_eq P path hPath 0)]
    refine (X.path_base_window_tail P path hPath 0).trans (ENNReal.ofReal_le_ofReal ?_)
    change 256*(b⁻¹)^(I.state.next/4) ≤ 256/b
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [pow_one] using pow_le_pow_of_le_one (inv_nonneg.mpr hb.le)
        (inv_le_one_of_one_le₀ hb₁) (show 1 ≤ I.state.next/4 by omega)) (by norm_num)
  change volume (F∪(V∪Z)) ≤ _
  rw [←union_assoc]
  refine (measure_union_le _ _).trans ((add_le_add hF hZ).trans ?_)
  rw [←ENNReal.ofReal_add (by unfold cleanStartConstant; norm_num; positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

theorem cleanStartConstant_pos (M : ℕ) : 0<cleanStartConstant M := by
  unfold cleanStartConstant
  positivity

/-- On the actual retained twists the complement of the full
exclusion set and its one-step preimage has measure at least
63/64 once b is enlarged by a fixed amount. -/
theorem concrete_large_clean_base (σ : ℝ) (hσ : 0<σ) (M L : ℕ) (hM : 0<M)
    (hL : 512*(M+2) ≤ L+1) :
    ∃ B : ℝ, 256 ≤ B ∧ ∀ b≥B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb₀ : 0<b),
        let A := fourthSelfHorizon b M
        let c := sixthStartConstant L
        ∃ (P : ScheduleParameters b α σ c A (2*M))
          (I : ScheduledInterval b α hb₀ c A M L 0),
          let X := ScheduledLayer.single I
          let good := ⋂ j,(X.run P j).carrier
          MeasurableSet good ∧ 0<volume good ∧ good⊆initialTwistWindow ∧
          ∀ τ∈good, ∃ path : (j : ℕ)→Fin (X.run P j).count,
            (∀ j, τ∈((X.run P j).interval (path j)).carrier) ∧
            (∀ j, ((X.run P j).interval (path j)).state.IsChild
              ((X.run P (j+1)).interval (path (j+1))).state) ∧
            let E := X.allBaseExclusions P path τ
            let clean := (E∪(fun θ : UnitAddCircle => θ+(α:UnitAddCircle)) ⁻¹' E)ᶜ
            MeasurableSet clean ∧ ENNReal.ofReal (63/64:ℝ) ≤ volume clean := by
  obtain ⟨B,hB,h⟩ := concrete_allScale_parameter_branches σ hσ M L hM hL
  refine ⟨max B (128*cleanStartConstant M),hB.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  obtain ⟨hb₀,m,n,q,r,P,I,hMeas,hPos,hWin,_,_,hPrefix,_,hPath⟩ :=
    h b ((le_max_left _ _).trans hb) α hα
  let X := ScheduledLayer.single I
  refine ⟨hb₀,P,I,hMeas,hPos,hWin,?_⟩
  intro τ hτ
  obtain ⟨path,hCells,hNext⟩ := hPath τ hτ
  refine ⟨path,hCells,hNext,?_⟩
  let E := X.allBaseExclusions P path τ
  let φ (θ : UnitAddCircle) := θ+(α:UnitAddCircle)
  let Z := E∪φ ⁻¹' E
  have hE : MeasurableSet E := X.allBaseExclusions_measurable P path (hCells 0)
  have hΦ : MeasurePreserving φ (volume : Measure UnitAddCircle) volume := measurePreserving_add_right volume _
  have hZ : MeasurableSet Z := hE.union (hE.preimage hΦ.measurable)
  have hSmall : volume E ≤ ENNReal.ofReal (1/128:ℝ) := by
    refine (ScheduledLayer.single_allBaseExclusions_bound P I hPrefix hM P.growth path hCells).trans ?_
    have hR : cleanStartConstant M/b ≤ (1:ℝ)/128 := by
      apply (div_le_iff₀ hb₀).mpr
      have hb' := (le_max_right B (128*cleanStartConstant M)).trans hb
      linarith only [hb']
    exact ENNReal.ofReal_le_ofReal hR
  have hSum : volume Z ≤ ENNReal.ofReal (1/64:ℝ) := by
    unfold Z
    refine (measure_union_le _ _).trans ?_
    rw [hΦ.measure_preimage hE.nullMeasurableSet]
    refine (add_le_add hSmall hSmall).trans_eq ?_
    rw [←ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1
    norm_num
  change MeasurableSet Zᶜ ∧ ENNReal.ofReal (63/64:ℝ) ≤ volume Zᶜ
  refine ⟨hZ.compl,?_⟩
  rw [measure_compl hZ (measure_ne_top _ _),UnitAddCircle.measure_univ]
  have hc : ENNReal.ofReal (63/64:ℝ)≤1-ENNReal.ofReal (1/64:ℝ) := by
    rw [←ENNReal.ofReal_one,←ENNReal.ofReal_sub 1 (by norm_num : (0:ℝ)≤1/64)]
    apply ENNReal.ofReal_le_ofReal
    norm_num
  exact hc.trans (tsub_le_tsub_left hSum (1:ℝ≥0∞))

#print axioms firstCritical_measure_le
#print axioms FifthSchedulePrefix.initial_window_bound
#print axioms ScheduledLayer.allBaseExclusions_measurable
#print axioms ScheduledLayer.single_allBaseExclusions_bound
#print axioms concrete_large_clean_base

end
end AutonomousStrange.BaseProjective
