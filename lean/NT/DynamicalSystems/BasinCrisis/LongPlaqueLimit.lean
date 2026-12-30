import NT.DynamicalSystems.BasinCrisis.FullPlaqueLaw
import NT.DynamicalSystems.BasinCrisis.FullPlaqueCut

namespace BasinCrisis

open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal

noncomputable section

/-- A sequence of deeper actual plaque charts and their horizontal
laws has a joint subsequential limit. The limit chart wraps once
across the base, its past satisfies the exact map equations at
every depth, and the limit law retains the density bounds. -/
theorem limit_of_deep_history_plaques {X : Type*} [MetricSpace X] [CompactSpace X]
    (F : X→X) (hF : Continuous F) (base : X→Circle) (hBase : Continuous base)
    (Λ : ℝ) (Γ : ℕ→ℕ→UnitLipPlaque PlaqueInterval X)
    (μ : ℕ→ProbabilityMeasure PlaqueInterval) (c C : ℝ≥0)
    (hWrap : ∀ n (t : PlaqueInterval), base ((Γ n 0).1 t)=((t:ℝ):Circle))
    (hPast : ∀ n i : ℕ, i < n → ∀ t, F ((Γ n (i+1)).1 t)=((Γ n i).1 t))
    (hDist : ∀ n i (s t : PlaqueInterval),
      dist ((Γ n i).1 s) ((Γ n i).1 t) ≤ (Λ⁻¹)^min i n*dist s t)
    (hDensity : ∀ n, (c:ℝ≥0∞) • (unitPlaqueLength : Measure PlaqueInterval) ≤
      (μ n : Measure PlaqueInterval) ∧
      (μ n : Measure PlaqueInterval) ≤ (C:ℝ≥0∞) • (unitPlaqueLength : Measure PlaqueInterval)) :
    ∃ H : ℕ→UnitLipPlaque PlaqueInterval X, ∃ ν : ProbabilityMeasure PlaqueInterval,
      ∃ φ : ℕ→ℕ, StrictMono φ ∧
      Tendsto (fun n => (Γ (φ n),μ (φ n))) atTop (𝓝 (H,ν)) ∧
      (∀ t : PlaqueInterval, base ((H 0).1 t)=((t:ℝ):Circle)) ∧
      (∀ i t, F ((H (i+1)).1 t)=((H i).1 t)) ∧
      (∀ i (s t : PlaqueInterval), dist ((H i).1 s) ((H i).1 t) ≤ (Λ⁻¹)^i*dist s t) ∧
      (c:ℝ≥0∞) • (unitPlaqueLength : Measure PlaqueInterval) ≤ (ν : Measure PlaqueInterval) ∧
      (ν : Measure PlaqueInterval) ≤ (C:ℝ≥0∞) • (unitPlaqueLength : Measure PlaqueInterval) := by
  obtain ⟨⟨H,ν⟩,φ,hφ,hLim⟩ := CompactSpace.tendsto_subseq (fun n => (Γ n,μ n))
  have hEval (i : ℕ) (t : PlaqueInterval) :
      Tendsto (fun n => (Γ (φ n) i).1 t) atTop (𝓝 ((H i).1 t)) := by
    have hC : Continuous (fun p : (ℕ→UnitLipPlaque PlaqueInterval X) × ProbabilityMeasure PlaqueInterval =>
      (p.1 i).1 t) :=
      (continuous_eval_const t).comp
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))
    exact hC.continuousAt.tendsto.comp hLim
  have hLaw : Tendsto (fun n => μ (φ n)) atTop (𝓝 ν) := continuous_snd.continuousAt.tendsto.comp hLim
  have hDepth : Tendsto φ atTop atTop := hφ.tendsto_atTop
  refine ⟨H,ν,φ,hφ,hLim,?_,?_,?_,?_,?_⟩
  · intro t
    have hh := hBase.continuousAt.tendsto.comp (hEval 0 t)
    have he : (fun n => base ((Γ (φ n) 0).1 t))=(fun _ : ℕ => ((t:ℝ):Circle)) :=
      funext fun n => hWrap (φ n) t
    change Tendsto (fun n => base ((Γ (φ n) 0).1 t)) atTop (𝓝 (base ((H 0).1 t))) at hh
    rw [he] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  · intro i t
    have hh := hF.continuousAt.tendsto.comp (hEval (i+1) t)
    apply tendsto_nhds_unique hh
    refine (hEval i t).congr' ?_
    filter_upwards [hDepth.eventually_ge_atTop (i+1)] with n hn
    exact (hPast (φ n) i (by omega) t).symm
  · intro i s t
    have hh := continuous_dist.continuousAt.tendsto.comp ((hEval i s).prodMk_nhds (hEval i t))
    apply le_of_tendsto hh
    filter_upwards [hDepth.eventually_ge_atTop i] with n hn
    simpa only [min_eq_left hn] using hDist (φ n) i s t
  · exact smul_probability_le_of_tendsto c tendsto_const_nhds hLaw
      (Eventually.of_forall fun n => (hDensity (φ n)).1)
  · exact probability_le_smul_of_tendsto hLaw tendsto_const_nhds tendsto_const_nhds
      (Eventually.of_forall fun n => (hDensity (φ n)).2)

set_option maxHeartbeats 800000 in
/-- An actual coupled lift with an invariant physical band has
complete history plaques obtained as limits of its forward images.
The chart and its normalized horizontal law are limits along the
same subsequence. This construction uses no physical inverse. -/
theorem coupled_complete_history_limit
    (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L)
    (F : State→State) (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    (lo hi : ℝ) (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    {Hₓ : ℝ} (hHₓ : 0 ≤ Hₓ)
    (hHorizontal : ∀ y∈liftProjection ⁻¹' physicalWindow lo hi, ∀ v : ℝ×ℝ, ‖v‖ ≤ 1 →
      |(fderiv ℝ (fderiv ℝ L) y (1,v) (1,v)).1| ≤ Hₓ)
    (z : ℝ×ℝ) (hz : z.2∈Icc lo hi) :
    let D₀ := ((Hₓ+A*(2*H/(Λ^2-A-B)))/Λ)/(Λ-1)
    ∃ Γ : ℕ→UnitLipPlaque PlaqueInterval (physicalWindow lo hi),
      ∃ ν : ProbabilityMeasure PlaqueInterval,
      (∀ t : PlaqueInterval, (((Γ 0).1 t : physicalWindow lo hi) : State).1=((t:ℝ):Circle)) ∧
      (∀ i t, F (((Γ (i+1)).1 t : physicalWindow lo hi) : State)=(((Γ i).1 t : physicalWindow lo hi) : State)) ∧
      (∀ i (s t : PlaqueInterval), dist ((Γ i).1 s) ((Γ i).1 t) ≤ (Λ⁻¹)^i*dist s t) ∧
      ENNReal.ofReal (Real.exp (-D₀)) • (unitPlaqueLength : Measure PlaqueInterval) ≤ (ν : Measure PlaqueInterval) ∧
      (ν : Measure PlaqueInterval) ≤ ENNReal.ofReal (Real.exp D₀) • (unitPlaqueLength : Measure PlaqueInterval) := by
  let W := physicalWindow lo hi
  letI : CompactSpace W := isCompact_iff_compactSpace.mp (show IsCompact (physicalWindow lo hi) from slab_compact lo hi)
  let G : W→W := fun p => ⟨F p,hIn p.property⟩
  have hG : Continuous G := (hF.comp continuous_subtype_val).subtype_mk _
  let base : W→Circle := fun p => p.val.1
  have hBase : Continuous base := continuous_fst.comp continuous_subtype_val
  have hK (n : ℕ) (t : ℝ) : (L^[n]) (t,z)∈liftProjection ⁻¹' physicalWindow lo hi := by
    change liftProjection ((L^[n]) (t,z))∈physicalWindow lo hi
    rw [hLift.iterate_right n]
    exact (hIn.iterate n) hz
  let g (n : ℕ) (t : ℝ) := (((L^[n]) (t,z))).1
  let K := (Hₓ+A*(2*H/(Λ^2-A-B)))/Λ
  let D₀ := K/(Λ-1)
  let c : ℝ≥0 := Real.toNNReal (Real.exp (-D₀))
  let C : ℝ≥0 := Real.toNNReal (Real.exp D₀)
  have hΛ : 0 < Λ := zero_lt_one.trans D.expander
  have hK₀ : 0 ≤ K := div_nonneg
    (add_nonneg hHₓ (mul_nonneg D.horizontalCross_nonneg
      (div_nonneg (mul_nonneg (by norm_num) D.hessian_nonneg) (by linarith only [D.curvature_room])))) hΛ.le
  have hD₀ : 0 ≤ D₀ := div_nonneg hK₀ (by linarith only [D.expander])
  obtain ⟨J,h₀,hg,hStep,hJ,hLog⟩ := lifted_horizontal_jacobian_sharp L hL D hHₓ hHorizontal z hK
  obtain ⟨hGrow,hDist⟩ := horizontal_iterate_log_distortion g J D.expander hK₀ h₀ hg hStep hJ hLog
  have hEv : ∀ᶠ n : ℕ in atTop, (2:ℝ) ≤ Λ^n :=
    (tendsto_pow_atTop_atTop_of_one_lt D.expander).eventually_ge_atTop 2
  obtain ⟨N,hN⟩ := eventually_atTop.mp hEv
  have hSample (n : ℕ) :
      ∃ Γ : ℕ→UnitLipPlaque PlaqueInterval W, ∃ μ : ProbabilityMeasure PlaqueInterval,
        (∀ t : PlaqueInterval, base ((Γ 0).1 t)=((t:ℝ):Circle)) ∧
        (∀ i < n, ∀ t, G ((Γ (i+1)).1 t)=((Γ i).1 t)) ∧
        (∀ i (s t : PlaqueInterval), dist ((Γ i).1 s) ((Γ i).1 t) ≤ (Λ⁻¹)^min i n*dist s t) ∧
        (c:ℝ≥0∞) • (unitPlaqueLength : Measure PlaqueInterval) ≤ (μ : Measure PlaqueInterval) ∧
        (μ : Measure PlaqueInterval) ≤ (C:ℝ≥0∞) • (unitPlaqueLength : Measure PlaqueInterval) := by
    let m := N+n
    have hm : 2 ≤ Λ^m := hN m (by dsimp [m]; omega)
    have hM := mul_sub_le_image_sub_of_le_deriv (hg m) (hGrow m)
      (show (0:ℝ) ≤ 1 by norm_num)
    rw [sub_zero,mul_one] at hM
    have hW : 2 ≤ g m 1-g m 0 := hm.trans hM
    obtain ⟨a,b,inv,hA,hab,hB,hC,hD,hInv,hInt,hSplit,hDis,hLoss⟩ :=
      complete_plaque_cut (g m) (hg m) ((by norm_num : (1:ℝ) ≤ 2).trans hm) (hGrow m) hW
    let j := ⌈g m 0⌉
    have hj : j∈completePlaqueIndices (g m) := by
      refine Finset.mem_Ico.mpr ⟨le_rfl,?_⟩
      change ⌈g m 0⌉ < ⌊g m 1⌋
      exact_mod_cast (show (⌈g m 0⌉:ℝ) < (⌊g m 1⌋:ℝ) by
        linarith only [Int.ceil_lt_add_one (g m 0),Int.lt_floor_add_one (g m 1),hW])
    obtain ⟨ha,hs,hb⟩ := hInt j hj
    have hPos (t : ℝ) : 0 < deriv (g m) t := (pow_pos hΛ m).trans_le (hGrow m t)
    have hMono := (strictMono_of_deriv_pos hPos).monotone
    have hDist₁ (u : ℝ) (hu : u∈Icc (inv (j:ℝ)) (inv ((j:ℝ)+1)))
        (v : ℝ) (hv : v∈Icc (inv (j:ℝ)) (inv ((j:ℝ)+1))) :
        |Real.log (deriv (g m) u)-Real.log (deriv (g m) v)| ≤ D₀ := by
      have hu₁ := hMono hu.1
      have hu₂ := hMono hu.2
      have hv₁ := hMono hv.1
      have hv₂ := hMono hv.2
      rw [hInv] at hu₁ hu₂ hv₁ hv₂
      have hh : |g m u-g m v| ≤ 1 := abs_le.mpr
        ⟨by linarith only [hu₁,hv₂],by linarith only [hu₂,hv₁]⟩
      exact (hDist m u v).trans ((mul_le_mul_of_nonneg_left hh hD₀).trans_eq (mul_one _))
    obtain ⟨μ,hμ,hLo,hHi⟩ :=
      normalized_full_plaque_law (g m) (hg m) hPos hs (hInv _) (hInv _) hDist₁
    obtain ⟨Γ,hΓ,hWrap,hPast,hBack⟩ :=
      coupled_unit_history_plaque L hL F hLift lo hi D z hK m j inv hInv
    refine ⟨Γ,μ,hWrap,?_,?_,hLo,hHi⟩
    · intro i hi t
      exact Subtype.ext (hPast i (by dsimp [m]; omega) t)
    · intro i s t
      have hmn : min i n ≤ min i m := by dsimp [m]; omega
      have hPow := pow_le_pow_of_le_one (inv_nonneg.mpr hΛ.le) ((inv_lt_one₀ hΛ).mpr D.expander).le hmn
      exact (hBack i s t).trans (mul_le_mul_of_nonneg_right hPow dist_nonneg)
  choose Γ μ hWrap hPast hBack hLo hHi using hSample
  obtain ⟨J,p,φ,hφ,hLim,hWrap',hPast',hBack',hLo',hHi'⟩ :=
    limit_of_deep_history_plaques G hG base hBase Λ Γ μ c C hWrap hPast hBack
      (fun n => ⟨hLo n,hHi n⟩)
  exact ⟨J,p,hWrap',fun i t => congrArg Subtype.val (hPast' i t),hBack',hLo',hHi'⟩

#print axioms limit_of_deep_history_plaques
#print axioms coupled_complete_history_limit

end
end BasinCrisis
