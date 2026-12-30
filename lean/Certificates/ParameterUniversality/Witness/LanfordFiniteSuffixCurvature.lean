import Witness.LanfordSuffixVariationStep
import Witness.LanfordActualSmoothPrefix
import Witness.LanfordRawFourExclusion
import Mathlib.Analysis.Convex.Deriv

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

private theorem old_tip_maps_interval {G : ℝ→ℝ} {L M : ℝ}
    (h : OldTipControl G L M) (hW : OldTipStepWindow G) :
    MapsTo G (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) := by
  intro x hx
  have hA : |x|∈Icc (0:ℝ) 1 := ⟨abs_nonneg _,abs_le.mpr hx⟩
  have hh := h.eq_abs hx
  rw [hh]
  exact ⟨hW.1.1.le.trans (h.decreasing hA (by norm_num) hA.2),
    (h.decreasing (by norm_num) hA hA.1).trans_eq h.tip⟩

/-- A denominator schedule fixes the budget independently of the choice
of late orbit. The proof uses local smooth lifts only at interior points. -/
theorem oldReturnTimeBudget_finite_suffix_uniform {I : Set ℝ} {k : ℕ} {M : ℝ} (hM : 1≤M)
    (b : ℕ→ℝ) (hb : ∀ j<k, 0<b j) :
    ∃ C≥1, ∀ U : ℝ→ℝ→ℝ,
      (∀ t∈interior I, ∃ P : ℝ×ℝ→ℝ,
        OldSmoothReturnLift P U t ∧ OldReturnTimeBudget P t M) →
      (∀ j<k, ∀ s∈I, ∃ L D : ℝ,
        let G := (normalizedRealReturn^[j]) (U s)
        OldTipControl G L D ∧ OldTipStepWindow G ∧ b j≤|G 1|) →
      ∀ t∈interior I, ∃ P : ℝ×ℝ→ℝ,
        OldSmoothReturnLift P (fun s => (normalizedRealReturn^[k]) (U s)) t ∧
          OldReturnTimeBudget P t C := by
  induction k with
  | zero => exact ⟨M,hM,fun _ hLocal _ => hLocal⟩
  | succ k ih =>
    obtain ⟨D,hD,hDof⟩ := ih (fun j hj => hb j (hj.trans (Nat.lt_succ_self _)))
    have hb' := hb k (Nat.lt_succ_self _)
    obtain ⟨C,hC,hBudget⟩ := OldReturnTimeBudget.normalizedRealReturn hb' hD
    refine ⟨C,hC,?_⟩
    intro U hLocal hWin t ht
    have hStep := hWin k (Nat.lt_succ_self _)
    obtain ⟨P,hP,hD⟩ := hDof U hLocal (fun j hj => hWin j (hj.trans (Nat.lt_succ_self _))) t ht
    let G := fun s => (normalizedRealReturn^[k]) (U s)
    let J := Icc (-1:ℝ) 1
    have h1 : (1:ℝ)∈J := by norm_num [J]
    have htI : t∈I := interior_subset ht
    have hEvent : ∀ᶠ s in 𝓝 t, s∈I := mem_interior_iff_mem_nhds.mp ht
    obtain ⟨L,D',hTip,hW,hS⟩ := hStep t htI
    have hEq1 : P (t,1)=G t 1 := hP.agrees.self_of_nhds h1
    have hS' : b k≤|P (t,1)| := hEq1.symm ▸ hS
    have hNz : P (t,1)≠0 := abs_pos.mp (hb'.trans_le hS')
    obtain ⟨Q,hQ,hQe,hQtip,hQret⟩ := exists_smooth_real_return_germ hP.smooth hP.even hP.tip t hNz
    have hInner (s : ℝ) (hs : s∈I) :
        MapsTo (G s) J J ∧ MapsTo (fun x => G s 1*x) J J := by
      obtain ⟨_,_,ht',hw',_⟩ := hStep s hs
      have hMap := old_tip_maps_interval ht' hw'
      have hScale : |G s 1|≤1 := abs_le.mpr (hMap h1)
      refine ⟨hMap,fun x hx => ?_⟩
      apply abs_le.mp
      rw [abs_mul]
      exact mul_le_one₀ hScale (abs_nonneg _) (abs_le.mpr hx)
    have hPmap : MapsTo (fun x => P (t,x)) J J := fun x hx => by
      rw [hP.agrees.self_of_nhds hx]
      exact (hInner t htI).1 hx
    have hPu : MapsTo (fun x => P (t,1)*x) J J := by
      rw [hEq1]
      exact (hInner t htI).2
    have hPv : MapsTo (fun x => P (t,P (t,1)*x)) J J := hPmap.comp hPu
    refine ⟨Q,⟨hQ,hQe,hQtip,?_⟩,hBudget P Q t hP.smooth hD hS' hPu hPv hQret⟩
    filter_upwards [hQret,hP.agrees,hEvent] with s hs he hsI x hx
    have h := normalizedRealReturn_eqOn_preserved h1 (hInner s hsI).2 (hInner s hsI).1 he
    change Q (s,x)=((normalizedRealReturn^[k+1]) (U s)) x
    rw [iterate_succ_apply',hs]
    exact h hx

/-- Take a fixed finite suffix of actual real returns using local smooth
lifts only at interior parameter points. The window hypotheses concern
the actual functions, not the smooth extensions outside their germs. -/
theorem oldReturnTimeBudget_finite_suffix
    {U : ℝ→ℝ→ℝ} {I : Set ℝ} {k : ℕ} {M : ℝ} (hM : 1≤M)
    (hLocal : ∀ t∈interior I, ∃ P : ℝ×ℝ→ℝ,
      OldSmoothReturnLift P U t ∧ OldReturnTimeBudget P t M)
    (hWin : ∀ j<k, ∃ b>0, ∀ s∈I, ∃ L D : ℝ,
      let G := (normalizedRealReturn^[j]) (U s)
      OldTipControl G L D ∧ OldTipStepWindow G ∧ b≤|G 1|) :
    ∃ C≥1, ∀ t∈interior I, ∃ P : ℝ×ℝ→ℝ,
      OldSmoothReturnLift P (fun s => (normalizedRealReturn^[k]) (U s)) t ∧
        OldReturnTimeBudget P t C := by
  classical
  have hChoice (j : Fin k) := hWin j.val j.isLt
  choose δ hδ hD using hChoice
  let b := fun j => if hj : j<k then δ ⟨j,hj⟩ else 1
  have hb (j : ℕ) (hj : j<k) : 0<b j := by simpa only [b,dif_pos hj] using hδ ⟨j,hj⟩
  obtain ⟨C,hC,hB⟩ := oldReturnTimeBudget_finite_suffix_uniform (I:=I) hM b hb
  refine ⟨C,hC,hB U hLocal ?_⟩
  intro j hj s hs
  simpa only [b,dif_pos hj] using hD ⟨j,hj⟩ s hs

/-- Upper curvature on the actual amplitude interval controlled by
a fixed denominator schedule, uniformly over all admitted entry families. -/
theorem oldReturnTimeBudget_finite_suffix_concave_uniform
    {l h : ℝ} {k : ℕ} {M : ℝ} (hM : 1≤M)
    (b : ℕ→ℝ) (hb : ∀ j<k, 0<b j) :
    ∃ C≥0, ∀ U : ℝ→ℝ→ℝ,
      ContinuousOn (fun s => ((normalizedRealReturn^[k]) (U s)) 1) (Icc l h) →
      (∀ t∈interior (Icc l h), ∃ P : ℝ×ℝ→ℝ,
        OldSmoothReturnLift P U t ∧ OldReturnTimeBudget P t M) →
      (∀ j<k, ∀ s∈Icc l h, ∃ L D : ℝ,
        let G := (normalizedRealReturn^[j]) (U s)
        OldTipControl G L D ∧ OldTipStepWindow G ∧ b j≤|G 1|) →
      ConcaveOn ℝ (Icc l h) (fun s => ((normalizedRealReturn^[k]) (U s)) 1-C*s^2) := by
  obtain ⟨C,hC,hBudget⟩ := oldReturnTimeBudget_finite_suffix_uniform (I:=Icc l h) hM b hb
  have hC0 : 0≤C := zero_le_one.trans hC
  refine ⟨C,hC0,?_⟩
  intro U hCont hLocal hWin
  have hB := hBudget U hLocal hWin
  let J := Icc l h
  let F := fun s => ((normalizedRealReturn^[k]) (U s)) 1
  let X := fun s => F s-C*s^2
  have hPoly : ContDiff ℝ shapeSmoothOrder (fun s : ℝ => C*s^2) := contDiff_const.mul (contDiff_id.pow 2)
  have hContX : ContinuousOn X J := hCont.sub hPoly.continuous.continuousOn
  apply concaveOn_of_deriv2_nonpos (convex_Icc l h) hContX
  · intro s hs
    obtain ⟨P,hP,_⟩ := hB s hs
    let Y := fun t => P (t,1)-C*t^2
    have hY : ContDiff ℝ shapeSmoothOrder Y := (hP.smooth.comp (contDiff_id.prodMk contDiff_const)).sub hPoly
    have he : Y =ᶠ[𝓝 s] X :=
      hP.agrees.mono (fun y hy => congrArg (·-C*y^2) (hy (by norm_num : (1:ℝ)∈Icc (-1) 1)))
    exact ((hY.differentiable (by simp [shapeSmoothOrder]) s).congr_of_eventuallyEq he.symm).differentiableWithinAt
  · intro s hs
    obtain ⟨P,hP,_⟩ := hB s hs
    let Y := fun t => P (t,1)-C*t^2
    have hY : ContDiff ℝ shapeSmoothOrder Y := (hP.smooth.comp (contDiff_id.prodMk contDiff_const)).sub hPoly
    have he : Y =ᶠ[𝓝 s] X :=
      hP.agrees.mono (fun y hy => congrArg (·-C*y^2) (hy (by norm_num : (1:ℝ)∈Icc (-1) 1)))
    have hY' := (contDiff_infty_iff_deriv.mp hY).2.differentiable (by simp) s
    exact (hY'.congr_of_eventuallyEq he.deriv.symm).differentiableWithinAt
  · intro s hs
    obtain ⟨P,hP,hBJ⟩ := hB s hs
    let Y := fun t => P (t,1)-C*t^2
    let Z := fun t => P (t,1)
    have hZ : ContDiff ℝ shapeSmoothOrder Z := hP.smooth.comp (contDiff_id.prodMk contDiff_const)
    have he : Y =ᶠ[𝓝 s] X :=
      hP.agrees.mono (fun y hy => congrArg (·-C*y^2) (hy (by norm_num : (1:ℝ)∈Icc (-1) 1)))
    have hf : deriv Y=fun t => deriv Z t-2*C*t := by
      funext t
      have hD : HasDerivAt (fun t : ℝ => C*t^2) (2*C*t) t := by
        convert ((hasDerivAt_id t).pow 2).const_mul C using 1
        simp
        ring
      exact (((hZ.differentiable (by simp [shapeSmoothOrder]) t).hasDerivAt).sub hD).deriv
    have hD' := ((contDiff_infty_iff_deriv.mp hZ).2.differentiable (by simp) s).hasDerivAt
    have hDD : HasDerivAt (fun t : ℝ => deriv Z t-2*C*t) (deriv (deriv Z) s-2*C) s := by
      simpa only [id_eq,mul_one] using hD'.sub ((hasDerivAt_id s).const_mul (2*C))
    change deriv (deriv X) s≤0
    rw [←he.deriv.deriv_eq,hf,hDD.deriv]
    have hh := hBJ.acceleration 0 le_rfl 1 (by norm_num)
    rw [iteratedDeriv_zero] at hh
    change |deriv (deriv Z) s|≤C at hh
    linarith only [(abs_le.mp hh).2,hC0]

/-- A finite suffix with controlled denominators gives a genuine upper
curvature bound on its endpoint, whenever its endpoint is continuous
on the closed amplitude bracket. -/
theorem oldReturnTimeBudget_finite_suffix_concave
    {U : ℝ→ℝ→ℝ} {l h : ℝ} {k : ℕ} {M : ℝ} (hM : 1≤M)
    (hCont : ContinuousOn (fun s => ((normalizedRealReturn^[k]) (U s)) 1) (Icc l h))
    (hLocal : ∀ t∈interior (Icc l h), ∃ P : ℝ×ℝ→ℝ,
      OldSmoothReturnLift P U t ∧ OldReturnTimeBudget P t M)
    (hWin : ∀ j<k, ∃ b>0, ∀ s∈Icc l h, ∃ L D : ℝ,
      let G := (normalizedRealReturn^[j]) (U s)
      OldTipControl G L D ∧ OldTipStepWindow G ∧ b≤|G 1|) :
    ∃ C≥0, ConcaveOn ℝ (Icc l h) (fun s => ((normalizedRealReturn^[k]) (U s)) 1-C*s^2) := by
  classical
  have hChoice (j : Fin k) := hWin j.val j.isLt
  choose δ hδ hD using hChoice
  let b := fun j => if hj : j<k then δ ⟨j,hj⟩ else 1
  have hb (j : ℕ) (hj : j<k) : 0<b j := by simpa only [b,dif_pos hj] using hδ ⟨j,hj⟩
  obtain ⟨C,hC,hB⟩ := oldReturnTimeBudget_finite_suffix_concave_uniform (l:=l) (h:=h) hM b hb
  refine ⟨C,hC,hB U hCont hLocal ?_⟩
  intro j hj s hs
  simpa only [b,dif_pos hj] using hD ⟨j,hj⟩ s hs

#print axioms oldReturnTimeBudget_finite_suffix_uniform
#print axioms oldReturnTimeBudget_finite_suffix
#print axioms oldReturnTimeBudget_finite_suffix_concave_uniform
#print axioms oldReturnTimeBudget_finite_suffix_concave

end
end FeigenbaumTangency
