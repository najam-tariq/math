import NT.DynamicalSystems.BasinCrisis.NewtonPrecriticalParameterTransfer
import NT.DynamicalSystems.BasinCrisis.PhysicalCenterFoldComparisons

namespace BasinCrisis
open Function Set

/-- The phase-height iterates are the actual full iterates for as long
as the incoming points stay on the invariant centre rectangle. -/
theorem physicalCenterStep_iterates_on_sheet
    (T : PhysicalSheetInput→PhysicalSheetInput) (μ ν r θ w : ℝ)
    (hPass : ∀ p, (T p).1.2=p.1.2)
    (hAxis : ∀ θ w, |w|≤r → (T (physicalCenterInput μ ν θ w)).2=0) (n : ℕ)
    (hStay : ∀ i<n, |(((physicalCenterStep T μ ν)^[i]) (θ,w)).2|≤r) :
    let p := ((physicalCenterStep T μ ν)^[n]) (θ,w)
    (T^[n]) (physicalCenterInput μ ν θ w)=physicalCenterInput μ ν p.1 p.2 := by
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih =>
    let q := ((physicalCenterStep T μ ν)^[n]) (θ,w)
    rw [Function.iterate_succ_apply',ih (fun i hi => hStay i (hi.trans (Nat.lt_succ_self n))),
      Function.iterate_succ_apply']
    change T (physicalCenterInput μ ν q.1 q.2)=physicalCenterInput μ ν
      (physicalCenterStep T μ ν q).1 (physicalCenterStep T μ ν q).2
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact hPass _
    · exact hAxis _ _ (hStay n (Nat.lt_succ_self _))

namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Set Filter Function
open scoped Topology BoundedContinuousFunction
noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

set_option maxHeartbeats 1800000 in
/-- The square-root fold estimates apply to the original normalized
map on the actual invariant centre sheet. The radius comes from the
literal radial curvature, while local germs transfer both parameter
directions without replacing the original map on the slab. -/
theorem actual_normalized_center_fold
    {k : ℕ} {δ ε η w₀ τ : ℝ} (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) (hSmall : newtonAxisJetFactor 3 s*D ≤ 1/2)
    (L : PhysicalSheetInput→LiftState)
    (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w₀ τ)
    (hF : ContDiff ℝ 3 (physicalSlabLocalLift k δ ε η b L))
    (hS : ∀ θ, (Y.physicalCircleInput θ).2=S.graph (Y.physicalCircleInput θ).1)
    (hK : ∀ θ, physicalSheetMap L (Y.physicalCircleInput θ)=Y.physicalCircleInput (θ+α)) :
    let T := Y.normalizedPhysicalChart hs hd hRoom L S.graph
    let μc := Y.criticalHeightParameter
    let ν := Y.criticalAngleParameter
    (∀ θ, HasDerivAt (physicalCenterHeight T ν μc θ) 1 0) →
    ∃ r : ℝ, 0 < r ∧ r≤ 1 ∧
      ∀ μ e : ℝ, 0≤ e → e < ε →
        D+max (Real.exp D*r) |μ-μc| < b.rIn →
        (∀ θ w, |w|≤ r →
          ‖iteratedFDeriv ℝ 2 (T-physicalSheetMap (physicalReferenceFamily k δ ε η))
            (physicalCenterInput μc ν θ w)‖≤ e) →
        (∀ θ w u, |w|≤ r → u∈Icc (min μ μc) (max μ μc) →
          let p := physicalCenterInput u ν θ w
          ‖fderiv ℝ T p-fderiv ℝ (physicalSheetMap (physicalReferenceFamily k δ ε η)) p‖≤ e) →
        let G := physicalCenterHeight T ν
        let m := ε-e
        let M := ε+e
        let C := 3*ε+e
        (∀ u∈Icc (min μ μc) (max μ μc), ∀ θ w, |w|≤ r → (T (physicalCenterInput u ν θ w)).2=0) ∧
        (μ≤μc → ∀ θ w, |w|≤ r →
          m*(μc-μ)-(C/2)*w^2≤ G μ θ w-w ∧ G μ θ w-w≤ M*(μc-μ)-(m/2)*w^2) ∧
        (μc≤μ → ∀ θ w, |w|≤ r →
          -M*(μ-μc)-(C/2)*w^2≤ G μ θ w-w ∧ G μ θ w-w≤-m*(μ-μc)-(m/2)*w^2) ∧
        (μ<μc → ∀ Dr : ℝ, ε*Dr+e<1 →
          (∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤Dr) →
          Real.sqrt (4*M/m)*Real.sqrt (μc-μ)<r →
            PrecriticalCenterBrackets (physicalCenterStep T μ ν) r (μc-μ) m C m M) ∧
        (μc<μ → ∀ θ w, w∈Ioc (-r) r →
          let f := physicalCenterStep T μ ν
          ∃ n : ℕ, (∀ i≤n, ((f^[i]) (θ,w)).2∈Ioc (-r) r) ∧
            ((f^[n+1]) (θ,w)).2≤-r ∧
            (((T^[n+1]) (physicalCenterInput μ ν θ w)).1.1.2≤-r ∧
              ((T^[n+1]) (physicalCenterInput μ ν θ w)).2=0)) := by
  dsimp only
  intro hUnit
  let T := Y.normalizedPhysicalChart hs hd hRoom L S.graph
  let U := Y.normalizedPhysicalChart hs hd hRoom (physicalSlabLocalLift k δ ε η b L) S.graph
  let μc := Y.criticalHeightParameter
  let ν := Y.criticalAngleParameter
  let Tref := physicalSheetMap (physicalReferenceFamily k δ ε η)
  have hUc : ContDiff ℝ 2 U := by
    obtain ⟨hP,hQ,_,_⟩ := Y.critical_phase_height_chart_bounds hs hd hReal hRoom hSmall
    have h3 : ContDiff ℝ 3 U := by
      unfold U normalizedPhysicalChart
      exact hQ.comp ((sheetCoordinateMap_contDiff (physicalSheetMap_contDiff hF) S.smooth).comp hP)
    exact h3.of_le (by norm_num)
  obtain ⟨r,hr,hr₁,hCompare⟩ := physical_center_fold_comparisons
  refine ⟨r,hr,hr₁,?_⟩
  intro μ e he heε hWidth h2 h1
  have hcenter (θ z u : ℝ) (hz : |z|≤ r) (hu : u∈Icc (min μ μc) (max μ μc)) :
      U =ᶠ[𝓝 (physicalCenterInput u ν θ z)] T := by
    let p := physicalCenterInput u ν θ z
    have hμ : |u-μc|≤|μ-μc| := by
      rcases le_total μ μc with hlo|hhi
      · have hh := hu
        rw [min_eq_left hlo,max_eq_right hlo] at hh
        rw [abs_of_nonpos (sub_nonpos.mpr hh.2),abs_of_nonpos (sub_nonpos.mpr hlo)]
        linarith only [hh.1]
      · have hh := hu
        rw [min_eq_right hhi,max_eq_left hhi] at hh
        rw [abs_of_nonneg (sub_nonneg.mpr hh.1),abs_of_nonneg (sub_nonneg.mpr hhi)]
        linarith only [hh.2]
    have hp : D+max (Real.exp D*|p.1.1.2|) |p.1.2.1-μc|< b.rIn :=
      (add_le_add_right (max_le_max (mul_le_mul_of_nonneg_left hz (Real.exp_nonneg D)) hμ) D).trans_lt hWidth
    exact Y.normalizedPhysicalChart_varyHeight_germ b hs hd hReal hRoom L S.graph S.smooth.continuous p rfl hp
  have hmem : μc∈Icc (min μ μc) (max μ μc) := ⟨min_le_right _ _,le_max_right _ _⟩
  have hzero (θ : ℝ) : physicalCenterHeight U ν μc θ 0=0 := by
    have hh := Y.normalizedPhysicalChart_axis_rotation hs hd hRoom L S.graph S.smooth.continuous hS hK θ
    have hT0 : physicalCenterHeight T ν μc θ 0=0 :=
      congrArg (fun p : PhysicalSheetInput => p.1.1.2) hh
    unfold physicalCenterHeight at hT0 ⊢
    rw [(hcenter θ 0 μc (by simpa using hr.le) hmem).eq_of_nhds]
    exact hT0
  have htan (θ : ℝ) : deriv (physicalCenterHeight U ν μc θ) 0=1 := by
    let p := physicalCenterInput μc ν θ
    have hp : Continuous p := by unfold p physicalCenterInput; fun_prop
    have he : physicalCenterHeight U ν μc θ =ᶠ[𝓝 0] physicalCenterHeight T ν μc θ := by
      filter_upwards [(hcenter θ 0 μc (by simpa using hr.le) hmem).comp_tendsto
        (show Tendsto p (𝓝 0) (𝓝 (p 0)) from hp.continuousAt)] with y hy
      exact congrArg (fun z : PhysicalSheetInput => z.1.1.2) hy
    rw [he.deriv_eq]
    exact (hUnit θ).deriv
  have hU₂ (θ w : ℝ) (hw : |w|≤ r) :
      ‖iteratedFDeriv ℝ 2 (U-Tref) (physicalCenterInput μc ν θ w)‖≤ e := by
    have hh : (U-Tref) =ᶠ[𝓝 (physicalCenterInput μc ν θ w)] (T-Tref) :=
      (hcenter θ w μc hw hmem).sub EventuallyEq.rfl
    rw [(hh.iteratedFDeriv ℝ 2).eq_of_nhds]
    exact h2 θ w hw
  have hU₁ (θ w u : ℝ) (hw : |w|≤ r) (hu : u∈Icc (min μ μc) (max μ μc)) :
      let p := physicalCenterInput u ν θ w
      ‖fderiv ℝ U p-fderiv ℝ Tref p‖≤ e := by
    dsimp only
    rw [(hcenter θ w u hw hu).fderiv_eq]
    exact h1 θ w u hw hu
  obtain ⟨hBefore,hAfter⟩ := hCompare U hUc k δ ε η ν μc μ e he heε hzero htan hU₂ hU₁
  have hEq (θ w u : ℝ) (hw : |w|≤ r) (hu : u∈Icc (min μ μc) (max μ μc)) :
      physicalCenterHeight U ν u θ w=physicalCenterHeight T ν u θ w :=
    congrArg (fun z : PhysicalSheetInput => z.1.1.2) (hcenter θ w u hw hu).eq_of_nhds
  have hUzero (u θ z : ℝ) : (U (physicalCenterInput u ν θ z)).2=0 := by
    unfold U normalizedPhysicalChart
    simp only [Function.comp_apply,phaseHeightUnpack]
    change (sheetCoordinateMap (physicalSheetMap (physicalSlabLocalLift k δ ε η b L)) S.graph (_,0)).2=0
    exact sheetCoordinateMap_invariant_zero S.invariant _
  have hTzero (u : ℝ) (hu : u∈Icc (min μ μc) (max μ μc)) (θ w : ℝ) (hw : |w|≤ r) :
      (T (physicalCenterInput u ν θ w)).2=0 := by
    rw [← (hcenter θ w u hw hu).eq_of_nhds]
    exact hUzero u θ w
  have hp : μ∈Icc (min μ μc) (max μ μc) := ⟨min_le_left _ _,le_max_left _ _⟩
  have hB (h : μ≤μc) (θ w : ℝ) (hw : |w|≤ r) :
      (ε-e)*(μc-μ)-((3*ε+e)/2)*w^2≤ physicalCenterHeight T ν μ θ w-w ∧
        physicalCenterHeight T ν μ θ w-w≤(ε+e)*(μc-μ)-((ε-e)/2)*w^2 := by
    rw [← hEq θ w μ hw hp]
    exact hBefore h θ w hw
  have hA (h : μc≤μ) (θ w : ℝ) (hw : |w|≤ r) :
      -(ε+e)*(μ-μc)-((3*ε+e)/2)*w^2≤ physicalCenterHeight T ν μ θ w-w ∧
        physicalCenterHeight T ν μ θ w-w≤-(ε-e)*(μ-μc)-((ε-e)/2)*w^2 := by
    rw [← hEq θ w μ hw hp]
    exact hAfter h θ w hw
  refine ⟨hTzero,hB,hA,?_,?_⟩
  · intro hb Dr hBudget hDr hSquare
    have hMono (θ : ℝ) : MonotoneOn (physicalCenterHeight T ν μ θ) (Icc (-r) r) := by
      have hD (z : ℝ) (hz : |z|≤r) : DifferentiableAt ℝ (physicalCenterHeight T ν μ θ) z ∧
          0<deriv (physicalCenterHeight T ν μ θ) z := by
        have hG := hcenter θ z μ hz hp
        have hTd := (hUc.differentiable (by norm_num) (physicalCenterInput μ ν θ z)).congr_of_eventuallyEq hG.symm
        have hh := physicalCenterHeight_vertical_reference_error k δ ε η μ ν θ z hTd (h1 θ z μ hz hp)
        have hz' : z∈Icc (-2:ℝ) 2 := abs_le.mp (hz.trans (hr₁.trans (by norm_num)))
        have hε : 0≤ε := he.trans heε.le
        have hrad := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hDr z hz')) hε
        exact ⟨(physicalCenterHeight_vertical_hasDerivAt μ ν θ z hTd).differentiableAt,
          by linarith only [(abs_le.mp hh).1,hrad,hBudget]⟩
      exact (strictMonoOn_of_deriv_pos (convex_Icc (-r) r)
        (fun z hz => (hD z (abs_le.mpr hz)).1.continuousAt.continuousWithinAt)
        (fun z hz => (hD z (abs_le.mpr (show z∈Icc (-r) r from interior_subset hz))).2)).monotoneOn
    have hPos : 0<ε-e := sub_pos.mpr heε
    have hε : 0<ε := he.trans_lt heε
    exact precritical_square_root_brackets (physicalCenterStep T μ ν) (sub_pos.mpr hb)
      hPos (by linarith) hPos (by linarith) hSquare (hB hb.le) hMono
  intro h θ w hw
  obtain ⟨n,hPrior,hExit⟩ := postcritical_center_local_descent (physicalCenterStep T μ ν)
    (sub_pos.mpr h) (sub_pos.mpr heε) (sub_nonneg.mpr heε.le) (fun θ z hz => (hA h.le θ z hz).2) θ w hw
  have hPass (p : PhysicalSheetInput) : (T p).1.2=p.1.2 := rfl
  have hLift := physicalCenterStep_iterates_on_sheet T μ ν r θ w hPass (hTzero μ hp) (n+1)
    (fun i hi => abs_le.mpr ⟨(hPrior i (Nat.le_of_lt_succ hi)).1.le,(hPrior i (Nat.le_of_lt_succ hi)).2⟩)
  refine ⟨n,hPrior,hExit,?_⟩
  rw [hLift]
  exact ⟨hExit,rfl⟩

#print axioms physicalCenterStep_iterates_on_sheet
#print axioms actual_normalized_center_fold

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
