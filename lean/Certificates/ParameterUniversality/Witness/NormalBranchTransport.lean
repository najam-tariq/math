import Witness.NormalTestLocalization

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- An old field that vanishes near the tip admits a smooth
right-branch push without any endpoint compatibility condition. -/
theorem SquarePushforwardChart.smooth_push_of_vanishing_near_tip
    {F ψ W U : ℝ → ℝ} {lo hi : ℝ} (C : SquarePushforwardChart F ψ W U lo hi)
    {v : ℝ → ℝ} (hv : ContDiff ℝ shapeSmoothOrder v)
    (hZero : v =ᶠ[𝓝 (0:ℝ)] 0) :
    ∃ b : ℝ → ℝ, ContDiff ℝ shapeSmoothOrder b ∧
      EqOn b (pushOddField F ψ v) (Icc lo hi) := by
  let b := fun y => if 0 < U y then deriv F (Real.sqrt (U y)) * v (Real.sqrt (U y)) else 0
  have hF' : ContDiff ℝ shapeSmoothOrder (deriv F) :=
    (contDiff_infty_iff_deriv.mp C.smoothF).2
  refine ⟨b,contDiff_iff_contDiffAt.mpr fun y => ?_,?_⟩
  · by_cases hp : 0 < U y
    · have hSq : ContDiffAt ℝ shapeSmoothOrder (Real.sqrt ∘ U) y :=
        C.smoothU.contDiffAt.sqrt hp.ne'
      have he : b =ᶠ[𝓝 y] (deriv F ∘ (Real.sqrt ∘ U)) * (v ∘ (Real.sqrt ∘ U)) := by
        have hUp := continuousAt_const.eventually_lt C.smoothU.continuous.continuousAt hp
        filter_upwards [hUp] with z hz
        simp [b,show 0 < U z from hz]
      exact ((hF'.contDiffAt.comp y hSq).mul (hv.contDiffAt.comp y hSq)).congr_of_eventuallyEq he
    · have hSq0 : Real.sqrt (U y)=0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hp)
      have hT : Tendsto (Real.sqrt ∘ U) (𝓝 y) (𝓝 0) :=
        hSq0 ▸ (Real.continuous_sqrt.comp C.smoothU.continuous).continuousAt.tendsto
      have he : b =ᶠ[𝓝 y] 0 := by
        filter_upwards [hT.eventually hZero] with z hz
        have hvz : v (Real.sqrt (U z))=0 := hz
        by_cases hpz : 0 < U z <;> simp [b,hpz,hvz]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro y hy
    rw [pushOddField_apply,C.branch_formula hy]
    change b y = deriv F (Real.sqrt (U y)) * v (Real.sqrt (U y))
    by_cases hp : 0 < U y
    · simp [b,hp]
    · have hSq0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hp)
      have hv0 : v 0=0 := hZero.eq_of_nhds
      simp [b,hp,hSq0,hv0]

/-- Oddize a compact test near a regular point whose
reflection misses the normal's support, then push it. -/
theorem TangencyRightBranch.normalTestSupport_forward_regular
    {F ψ W U : ℝ → ℝ} {a : ℝ} (R : TangencyRightBranch F ψ a)
    (C : SquarePushforwardChart F ψ W U (-a) 1)
    (ell : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    (hLocal : ∀ f g : ℝ → ℝ, EqOn f g (Icc (-a) 1) → ell f = ell g)
    (hTransport : ∀ v b : ℝ → ℝ, ContDiff ℝ shapeSmoothOrder v → IsOddField v →
      ContDiff ℝ shapeSmoothOrder b → EqOn b (pushOddField F ψ v) (Icc (-a) 1) →
      ell v = ell b)
    {x : ℝ} (hx : x∈normalTestSupport ell) (hx0 : x ≠ 0)
    (hReflect : -x ∉ normalTestSupport ell) :
    F x ∈ normalTestSupport ell := by
  intro O hO hyO
  obtain ⟨δ,hδ,hδO⟩ := Metric.isOpen_iff.mp hO (F x) hyO
  let l := F x-δ
  let r := F x+δ
  have hWin : Ioo l r ⊆ O := by
    intro y hy
    apply hδO
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  let A := F ⁻¹' Ioo l r ∩ {0}ᶜ ∩
    (fun t : ℝ => -t) ⁻¹' (normalTestSupport ell)ᶜ
  have hA : IsOpen A := ((isOpen_Ioo.preimage R.smoothF.continuous).inter
    isOpen_compl_singleton).inter ((normalTestSupport_isClosed ell).isOpen_compl.preimage continuous_neg)
  have hxA : x∈A :=
    ⟨⟨⟨by dsimp [l]; linarith,by dsimp [r]; linarith⟩,hx0⟩,hReflect⟩
  obtain ⟨t,ht,hKt,htA,hDetect⟩ := hx A hA hxA
  let v : ℝ→ℝ := fun z => t z-t (-z)
  have hv : ContDiff ℝ shapeSmoothOrder v := ht.sub (ht.comp contDiff_id.neg)
  have hOdd : IsOddField v := by
    intro z
    change t (-z) - t (-(-z)) = -(t z-t (-z))
    rw [neg_neg]
    ring
  have h0 : t =ᶠ[𝓝 (0:ℝ)] 0 := by
    have hNo : (0:ℝ)∉tsupport t := fun h => (htA h).1.2 rfl
    filter_upwards [(isClosed_tsupport t).isOpen_compl.mem_nhds hNo] with z hz
    exact notMem_support.mp fun hh => hz (subset_tsupport t hh)
  have hv0 : v =ᶠ[𝓝 (0:ℝ)] 0 := by
    have hN : Tendsto (fun z : ℝ => -z) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
    filter_upwards [h0,hN.eventually h0] with z hz hzneg
    have hneg : t (-z)=0 := hzneg
    simp [v,hz,hneg]
  let P := (fun z : ℝ => -z) ⁻¹' (tsupport t)ᶜ
  have hP : IsOpen P := (isClosed_tsupport t).isOpen_compl.preimage continuous_neg
  have hPs : normalTestSupport ell ⊆ P := by
    intro z hz hz'
    have hh := (htA hz').2
    exact hh (by simpa using hz)
  have hPair : ell v = ell t := normal_eq_of_eq_near_testSupport ell C.ordered.le hLocal
    hP hPs hv ht (fun z hz => by
      change t z-t (-z)=t z
      rw [show t (-z)=0 from notMem_support.mp (fun h => hz (subset_tsupport t h)),sub_zero])
  obtain ⟨b,hb,hPush⟩ := C.smooth_push_of_vanishing_near_tip hv hv0
  have hbDetect : ell b ≠ 0 := by
    rw [←hTransport _ _ hv hOdd hb hPush,hPair]
    exact hDetect
  let J := F '' tsupport t
  have hJ : IsCompact J := hKt.image R.smoothF.continuous
  have hJwin : J ⊆ Ioo l r := by
    rintro y ⟨z,hz,rfl⟩
    exact (htA hz).1.1
  have hJne : J.Nonempty := by
    by_contra! hn
    have hz : t=0 := by
      funext q
      exact notMem_support.mp (fun h => by
        have hh : F q ∈ J := ⟨q,subset_tsupport t h,rfl⟩
        rwa [hn] at hh)
    exact hDetect (by simp [hz])
  obtain ⟨ρ,hρ,hρK,hρwin,_,hρOne⟩ := exists_interval_plateau hJ hJne hJwin
  let b' := fun y => ρ y*b y
  have hEqB : EqOn b' b (Icc (-a) 1) := by
    intro y hy
    change ρ y*b y=b y
    by_cases hj : y∈J
    · rw [show ρ y=1 from hρOne hj,one_mul]
    · have hF : F (ψ y)=y := (R.inverse_data y hy).2
      have hFneg : F (-(ψ y))=y := (C.evenF (ψ y)).trans hF
      have htPos : t (ψ y)=0 := notMem_support.mp fun hh => hj ⟨_,subset_tsupport t hh,hF⟩
      have htNeg : t (-(ψ y))=0 := notMem_support.mp fun hh => hj ⟨_,subset_tsupport t hh,hFneg⟩
      rw [hPush hy,pushOddField_apply]
      simp [v,htPos,htNeg]
  exact ⟨b',hρ.mul hb,hρK.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left,
    tsupport_mul_subset_left.trans (hρwin.trans hWin),fun hh => hbDetect ((hLocal _ _ hEqB).symm.trans hh)⟩

/-- Pull a local detector back through a regular branch,
divide by its nonzero derivative, and reflect with odd parity. -/
theorem TangencyRightBranch.normalTestSupport_backward_regular
    {F ψ W U : ℝ → ℝ} {a : ℝ} (R : TangencyRightBranch F ψ a)
    (C : SquarePushforwardChart F ψ W U (-a) 1)
    (ell : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    (hLocal : ∀ f g : ℝ → ℝ, EqOn f g (Icc (-a) 1) → ell f = ell g)
    (hTransport : ∀ v b : ℝ → ℝ, ContDiff ℝ shapeSmoothOrder v → IsOddField v →
      ContDiff ℝ shapeSmoothOrder b → EqOn b (pushOddField F ψ v) (Icc (-a) 1) →
      ell v = ell b)
    {x : ℝ} (hxi : x ∈ Icc (-1) 1) (hx0 : x ≠ 0)
    (hReflect : -x ∉ normalTestSupport ell) (hx : F x ∈ normalTestSupport ell) :
    x ∈ normalTestSupport ell := by
  intro O hO hxO
  let I := Icc (-a) 1
  have hxAbs : |x| ∈ Ioc (0:ℝ) 1 := ⟨abs_pos.mpr hx0,abs_le.mpr hxi⟩
  have hFy : F x ∈ I := C.old_mapsTo hxi
  have hEvenAbs : F |x| = F x := by
    by_cases hp : 0 ≤ x
    · rw [abs_of_nonneg hp]
    · rw [abs_of_neg (lt_of_not_ge hp),C.evenF x]
  have hInvAbs : ψ (F x) = |x| := R.decreasing.injOn
    (R.inverse_data _ hFy).1 ⟨hxAbs.1.le,hxAbs.2⟩
    ((R.inverse_data _ hFy).2.trans hEvenAbs.symm)
  have hOld : deriv F x ≠ 0 := by
    have hN := (R.branch_deriv _ hxAbs).ne
    by_cases hp : 0 ≤ x
    · rwa [abs_of_nonneg hp] at hN
    · rw [abs_of_neg (lt_of_not_ge hp),even_derivative_odd C.evenF x,neg_ne_zero] at hN
      exact hN
  have hFs : ContDiff ℝ shapeSmoothOrder (deriv F) := (contDiff_infty_iff_deriv.mp R.smoothF).2
  let A := O ∩ {z : ℝ | 0 < z*x} ∩ {z : ℝ | deriv F z ≠ 0} ∩
    (fun z : ℝ => -z) ⁻¹' (normalTestSupport ell)ᶜ
  have hA : IsOpen A := by
    have hSide : IsOpen {z : ℝ | 0 < z*x} := isOpen_lt continuous_const (continuous_id.mul continuous_const)
    have hReg : IsOpen {z : ℝ | deriv F z ≠ 0} := isOpen_ne_fun hFs.continuous continuous_const
    exact ((hO.inter hSide).inter hReg).inter
      ((normalTestSupport_isClosed ell).isOpen_compl.preimage continuous_neg)
  have hxA : x∈A := ⟨⟨⟨hxO,mul_self_pos.mpr hx0⟩,hOld⟩,hReflect⟩
  obtain ⟨ε,hε,hεA⟩ := Metric.isOpen_iff.mp hA x hxA
  let D := Ioo (x-ε) (x+ε)
  let J := Metric.closedBall x (ε/2)
  have hDA : D ⊆ A := by
    intro z hz
    apply hεA
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hJD : J ⊆ D := by
    intro z hz
    have hBall := (Metric.closedBall_subset_ball (half_lt_self hε)) hz
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hBall
    exact ⟨by linarith only [hBall.1],by linarith only [hBall.2]⟩
  have hJx : x∈J := Metric.mem_closedBall_self (half_pos hε).le
  obtain ⟨ρ,hρ,hρK,hρD,_,hρOne⟩ := exists_interval_plateau (isCompact_closedBall x (ε/2)) ⟨x,hJx⟩ hJD
  have hρA := hρD.trans hDA
  let H := fun y => if 0 < x then ψ y else -(ψ y)
  have hH : ContinuousOn H I := by
    by_cases hp : 0 < x
    · simpa [H,hp] using R.inverse_cont
    · simpa [H,hp] using R.inverse_cont.neg
  have hHx : H (F x)=x := by
    by_cases hp : 0 < x
    · simp [H,hp,hInvAbs,abs_of_pos hp]
    · have hn : x < 0 := lt_of_le_of_ne (le_of_not_gt hp) hx0
      simp [H,hp,hInvAbs,abs_of_neg hn]
  obtain ⟨δ,hδ,hδJ⟩ := Metric.continuousWithinAt_iff.mp (hH _ hFy) (ε/2) (half_pos hε)
  have hV (y : ℝ) (hy : y ∈ I) (hy' : y ∈ Metric.ball (F x) δ) : H y ∈ J := by
    have h := hδJ hy (Metric.mem_ball.mp hy')
    rw [hHx] at h
    exact Metric.mem_closedBall.mpr h.le
  obtain ⟨b,hb,_,hbV,hbd⟩ := hx (Metric.ball (F x) δ) Metric.isOpen_ball (Metric.mem_ball_self hδ)
  let t := fun z => ρ z * (b (F z)/deriv F z)
  have htA : tsupport t ⊆ A := tsupport_mul_subset_left.trans hρA
  have ht : ContDiff ℝ shapeSmoothOrder t := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z∈tsupport ρ
    · have hdz : deriv F z ≠ 0 := (hρA hz).1.2
      exact hρ.contDiffAt.mul ((hb.comp R.smoothF).contDiffAt.div hFs.contDiffAt hdz)
    · have he : t =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hz] with u hu
        have hzero : ρ u=0 := notMem_support.mp (fun hh => hu (subset_tsupport ρ hh))
        simp [t,hzero]
      exact contDiffAt_const.congr_of_eventuallyEq he
  let v : ℝ→ℝ := fun z => t z-t (-z)
  have hv : ContDiff ℝ shapeSmoothOrder v := ht.sub (ht.comp contDiff_id.neg)
  have hOdd : IsOddField v := by
    intro z
    change t (-z)-t (-(-z)) = -(t z-t (-z))
    rw [neg_neg]
    ring
  have hvPair : ell v = ell t := by
    let P := (fun z : ℝ => -z) ⁻¹' (tsupport t)ᶜ
    have hP : IsOpen P := (isClosed_tsupport t).isOpen_compl.preimage continuous_neg
    have hSub : normalTestSupport ell ⊆ P := by
      intro z hz hz'
      exact (htA hz').2 (by simpa using hz)
    exact normal_eq_of_eq_near_testSupport ell C.ordered.le hLocal hP hSub hv ht
      (fun z hz => by
        change t z-t (-z)=t z
        rw [show t (-z)=0 from notMem_support.mp (fun hh => hz (subset_tsupport t hh)),sub_zero])
  have hPush : EqOn b (pushOddField F ψ v) I := by
    intro y hy
    rw [pushOddField_apply]
    change b y = deriv F (ψ y)*(t (ψ y)-t (-ψ y))
    have hyF : F (ψ y) = y := (R.inverse_data _ hy).2
    have hyNegF : F (-ψ y) = y := (C.evenF (ψ y)).trans hyF
    by_cases hyb : b y=0
    · simp [t,hyF,hyNegF,hyb]
    · have hyJ : H y ∈ J := hV y hy (hbV (subset_tsupport b hyb))
      have hySide : 0 < H y*x := (hDA (hJD hyJ)).1.1.2
      have hyDer : deriv F (H y) ≠ 0 := (hDA (hJD hyJ)).1.2
      have hyOne : ρ (H y)=1 := hρOne hyJ
      have hOther : ρ (-H y)=0 := notMem_support.mp fun hh => by
        have hh' := (hρA (subset_tsupport ρ hh)).1.1.2
        change 0 < -H y * x at hh'
        rw [neg_mul] at hh'
        linarith only [hh',hySide]
      by_cases hp : 0 < x
      · have hHψ : H y = ψ y := if_pos hp
        rw [hHψ] at hyOne hyDer hOther
        simp [t,hyF,hyOne,hOther]
        field_simp [hyDer]
      · have hHψ : H y = -(ψ y) := if_neg hp
        rw [hHψ,neg_neg] at hOther
        rw [hHψ] at hyOne hyDer
        have hDerEq : deriv F (-(ψ y)) = -deriv F (ψ y) := even_derivative_odd C.evenF (ψ y)
        simp [t,hyNegF,hyOne,hOther,hDerEq]
        rw [hDerEq,neg_ne_zero] at hyDer
        field_simp [hyDer]
  refine ⟨t,ht,hρK.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left,?_,?_⟩
  · exact fun z hz => (htA hz).1.1.1
  · rw [←hvPair,hTransport _ _ hv hOdd hb hPush]
    exact hbd

#print axioms SquarePushforwardChart.smooth_push_of_vanishing_near_tip
#print axioms TangencyRightBranch.normalTestSupport_forward_regular
#print axioms TangencyRightBranch.normalTestSupport_backward_regular

end
end FeigenbaumTangency
