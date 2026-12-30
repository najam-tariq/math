import Witness.SquarePushforward
import Witness.FeigenbaumAnalyticTangencyDirection

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology Polynomial
noncomputable section

/-- The total inverse of an injective function agrees locally
with the inverse-function theorem construction wherever the
derivative does not vanish. -/
theorem contDiffAt_invFun_of_deriv_ne {W : ℝ→ℝ} {x : ℝ} {n : WithTop ℕ∞}
    (hInj : Injective W) (hW : ContDiffAt ℝ n W x) (hn : n≠0) (hDer : deriv W x≠0) :
    ContDiffAt ℝ n (invFun W) (W x) := by
  have hF := (hW.differentiableAt hn).hasDerivAt.hasFDerivAt_equiv hDer
  let J := hW.toOpenPartialHomeomorph W hF hn
  have hj : W x ∈ J.target := hW.image_mem_toOpenPartialHomeomorph_target hF hn
  have hc : ContDiffAt ℝ n J.symm (W x) := hW.to_localInverse hF hn
  have he : invFun W =ᶠ[𝓝 (W x)] J.symm := by
    filter_upwards [J.open_target.mem_nhds hj] with y hy
    have hr : W (J.symm y)=y := J.right_inv hy
    exact hInj ((invFun_eq ⟨J.symm y,hr⟩).trans hr.symm)
  exact hc.congr_of_eventuallyEq he

/-- A regular decreasing squared map provides both inverses:
a smooth and analytic inverse in the squared coordinate, and
the continuous ordinary inverse with its possible endpoint
singularity. The squared inverse is extended smoothly off the
working interval without changing it near that interval. -/
theorem regular_square_chart_and_right_branch
    {F W : ℝ→ℝ} {a R : ℝ} (ha : 0 < a) (ha₁ : a < 1) (hR : 1 < R)
    (hF : ContDiff ℝ shapeSmoothOrder F) (hEven : Function.Even F)
    (hW : ContDiff ℝ shapeSmoothOrder W) (hWa : AnalyticOnNhd ℝ W (Icc 0 1))
    (hAnti : StrictAnti W) (hD : ∀ x, deriv W x < 0)
    (hW0 : W 0=1) (hW1 : W 1= -a)
    (hSquare : EqOn F (fun x => W (x^2)) (Ioo (-R) R)) :
    ∃ ψ U : ℝ→ℝ, SquarePushforwardChart F ψ W U (-a) 1 ∧ TangencyRightBranch F ψ a := by
  let I := Icc (-a:ℝ) 1
  let J := Ioo (W 2) (W (-1))
  let P := Icc (W (3/2)) (W (-1/2))
  have hPi : I⊆Ioo (W (3/2)) (W (-1/2)) := by
    intro y hy
    exact ⟨(hAnti (by norm_num : (1:ℝ) < 3/2)).trans_le (hW1.symm ▸ hy.1),
      (hW0.symm ▸ hy.2).trans_lt (hAnti (by norm_num : (-1/2:ℝ) < 0))⟩
  have hPj : P⊆J := by
    intro y hy
    exact ⟨(hAnti (by norm_num : (3/2:ℝ) < 2)).trans_le hy.1,
      hy.2.trans_lt (hAnti (by norm_num : (-1:ℝ) < -1/2))⟩
  have hPne : P.Nonempty := ⟨_,left_mem_Icc.mpr (hAnti (by norm_num : (-1/2:ℝ) < 3/2)).le⟩
  obtain ⟨ρ,hρ,_,hρJ,_,hρOne⟩ := exists_interval_plateau isCompact_Icc hPne hPj
  let V := invFun W
  let U := fun y => ρ y*V y
  let ψ := Real.sqrt ∘ U
  have hVL : LeftInverse V W := Function.leftInverse_invFun hAnti.injective
  have hRange (y : ℝ) (hy : y ∈ J) : ∃ x : ℝ, W x=y := by
    have hi : y ∈ Icc (W 2) (W (-1)) := Ioo_subset_Icc_self hy
    obtain ⟨x,_,h⟩ := intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 2) hW.continuous.continuousOn hi
    exact ⟨x,h⟩
  have hUS : ContDiff ℝ shapeSmoothOrder U := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport ρ
    · obtain ⟨x,hx⟩ := hRange y (hρJ hy)
      subst y
      have hInv := contDiffAt_invFun_of_deriv_ne hAnti.injective hW.contDiffAt
        (by simp [shapeSmoothOrder]) (hD x).ne
      exact hρ.contDiffAt.mul hInv
    · have hEv : U =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_tsupport ρ |>.isOpen_compl.mem_nhds hy] with z hz
        have hf : ρ z=0 := notMem_support.mp (fun h => hz (subset_tsupport ρ h))
        simp [U,hf]
      exact contDiffAt_const.congr_of_eventuallyEq hEv
  have hEq (y : ℝ) (hy : y ∈ I) : U =ᶠ[𝓝 y] V := by
    filter_upwards [isOpen_Ioo.mem_nhds (hPi hy)] with z hz
    have he := hρOne (Ioo_subset_Icc_self hz)
    change ρ z=1 at he
    simp [U,he]
  have hY (y : ℝ) (hy : y ∈ I) : ∃ x ∈ Icc (0:ℝ) 1, W x=y := by
    have hy' : y ∈ Icc (W 1) (W 0) := by rw [hW0,hW1]; exact hy
    exact intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hW.continuous.continuousOn hy'
  have hUv (y : ℝ) (hy : y ∈ I) : U y=V y := (hEq y hy).eq_of_nhds
  have hUR : MapsTo U I (Icc 0 1) := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hY y hy
    rw [hUv y hy,←hxy,hVL]
    exact hx
  have hWR : MapsTo W (Icc 0 1) I := by
    intro x hx
    exact ⟨hW1 ▸ hAnti.antitone hx.2,hW0 ▸ hAnti.antitone hx.1⟩
  have hRight : EqOn (W ∘ U) id I := by
    intro y hy
    obtain ⟨x,_,hxy⟩ := hY y hy
    change W (U y)=y
    rw [hUv y hy,←hxy,hVL]
  have hLeft : EqOn (U ∘ W) id (Icc 0 1) := by
    intro x hx
    change U (W x)=x
    rw [hUv _ (hWR hx),hVL]
  have hUa : AnalyticOnNhd ℝ U I := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hY y hy
    have h := contDiffAt_invFun_of_deriv_ne (n:=⊤) hAnti.injective (hWa x hx).contDiffAt (by simp)
      (hD x).ne
    have h' : ContDiffAt ℝ ⊤ V y := hxy ▸ h
    exact (h'.congr_of_eventuallyEq (hEq y hy)).analyticAt
  have hChart : SquarePushforwardChart F ψ W U (-a) 1 :=
    ⟨(by linarith only [ha]),hF,hEven,hW,hUS,hWa,hUa,⟨R,hR,hSquare⟩,hWR,hUR,hLeft,hRight,
      fun _ _ => rfl⟩
  have hF0 : F 0=1 := by
    have hh := hSquare (show (0:ℝ) ∈ Ioo (-R) R from ⟨by linarith only [hR],by linarith only [hR]⟩)
    simpa only [zero_pow (by norm_num : (2:ℕ)≠0),hW0] using hh
  have hF1 : F 1= -a := by
    have hh := hSquare (show (1:ℝ) ∈ Ioo (-R) R from ⟨by linarith only [hR],hR⟩)
    simpa only [one_pow,hW1] using hh
  refine ⟨ψ,U,hChart,⟨ha,ha₁,hF,hF0,hF1,?_,?_,(Real.continuous_sqrt.comp hUS.continuous).continuousOn,?_,?_⟩⟩
  · intro x hx y hy hxy
    rw [hSquare (show x ∈ Ioo (-R) R from ⟨(by linarith only [hR] : -R < 0).trans_le hx.1,hx.2.trans_lt hR⟩),
      hSquare (show y ∈ Ioo (-R) R from ⟨(by linarith only [hR] : -R < 0).trans_le hy.1,hy.2.trans_lt hR⟩)]
    exact hAnti (pow_lt_pow_left₀ hxy hx.1 (by norm_num : (2:ℕ)≠0))
  · intro x hx
    rw [hChart.deriv_old ⟨hx.1.le,hx.2⟩]
    exact mul_neg_of_pos_of_neg (by positivity [hx.1]) (hD _)
  · intro y hy
    have hPos : 0 < U y := by
      have h₀ := (hUR (Ioo_subset_Icc_self hy)).1
      by_contra hn
      have he : U y=0 := le_antisymm (le_of_not_gt hn) h₀
      have hh : W (U y)=y := hRight (Ioo_subset_Icc_self hy)
      rw [he,hW0] at hh
      exact (not_le_of_gt hy.2) hh.le
    exact (hUS.contDiffAt.sqrt hPos.ne').contDiffWithinAt
  · intro y hy
    have huy := hUR hy
    have hψ : ψ y ∈ Icc (0:ℝ) 1 :=
      ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt huy.2).trans_eq Real.sqrt_one⟩
    refine ⟨hψ,?_⟩
    rw [hSquare (show ψ y ∈ Ioo (-R) R from ⟨(by linarith only [hR] : -R < 0).trans_le hψ.1,hψ.2.trans_lt hR⟩)]
    change W ((Real.sqrt (U y))^2)=y
    rw [Real.sq_sqrt huy.1]
    exact hRight hy

/-- With the explicit regular square form, no inverse-chart or
positive base field has to be supplied separately. The actual
hybrid normal and its odd transport are still inputs. -/
theorem exists_signed_analytic_tangency_of_regular_square_form
    {F W : ℝ→ℝ} {a R : ℝ} (ha : 0 < a) (ha₁ : a < 1) (hR : 1 < R)
    (hF : ContDiff ℝ shapeSmoothOrder F) (hEven : Function.Even F)
    (hW : ContDiff ℝ shapeSmoothOrder W) (hWa : AnalyticOnNhd ℝ W (Icc 0 1))
    (hAnti : StrictAnti W) (hD : ∀ x, deriv W x < 0)
    (hW0 : W 0=1) (hW1 : W 1= -a) (hFa : a < F a)
    (hSquare : EqOn F (fun x => W (x^2)) (Ioo (-R) R))
    {K : Set ℝ} (hOne : 1∈K) (hScale : MapsTo (fun x => -a*x) K K) (hDyn : MapsTo F K K)
    (ell : (ℝ→ℝ)→ₗ[ℝ] ℝ) (hSupport : K⊆normalTestSupport ell)
    (hEq : ∀ f g, EqOn f g (Icc (-a) 1) → ell f=ell g)
    (hTang : ∀ ψ, TangencyRightBranch F ψ a →
      ∀ v b, PositiveOddDirection F ψ (Icc (-a) 1) v b → ell v=ell b)
    (r : ℕ) {B : ℝ} (hB : 0 ≤ B) (hEll : JetBoundedNormal ell r (Icc (-a) 1) B)
    {d : ℝ} (hd : d≠0) :
    ∃ ψ U : ℝ→ℝ, SquarePushforwardChart F ψ W U (-a) 1 ∧ TangencyRightBranch F ψ a ∧
      ∃ (p : ℝ[X]) (b : ℝ→ℝ), PositiveOddDirection F ψ (Icc (-a) 1) (fun x => p.eval x) b ∧
        AnalyticOnNhd ℝ b (Icc (-a) 1) ∧ ell ((fun x => p.eval x)-b)=0 ∧
        0 < d*ell (velocityBracket (fun x => p.eval x) b) := by
  obtain ⟨ψ,U,C,G⟩ := regular_square_chart_and_right_branch ha ha₁ hR hF hEven hW hWa
    hAnti hD hW0 hW1 hSquare
  exact ⟨ψ,U,C,G,G.exists_signed_analytic_tangency C hFa hOne hScale hDyn ell hSupport hEq
    (hTang ψ G) r hB hEll hd⟩

#print axioms contDiffAt_invFun_of_deriv_ne
#print axioms regular_square_chart_and_right_branch
#print axioms exists_signed_analytic_tangency_of_regular_square_form

end
end FeigenbaumTangency
