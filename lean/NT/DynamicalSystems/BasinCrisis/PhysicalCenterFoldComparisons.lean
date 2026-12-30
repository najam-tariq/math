import NT.DynamicalSystems.BasinCrisis.PhysicalCenterFoldJets
import NT.DynamicalSystems.BasinCrisis.PrecriticalBasinBrackets

namespace BasinCrisis

open Set Function
noncomputable section

/-- The real normalized centre map has the same quadratic curvature
and parameter response as the literal reference, up to the stated jet
error. The radius is chosen from the radial term alone. -/
theorem physical_center_fold_comparisons :
    ∃ r : ℝ, 0< r ∧ r≤ 1 ∧
      ∀ (T : PhysicalSheetInput→PhysicalSheetInput) (_hT : ContDiff ℝ 2 T)
        (k : ℕ) (δ ε η ν μc μ e : ℝ),
        0≤ e → e< ε →
        (∀ θ, physicalCenterHeight T ν μc θ 0=0) →
        (∀ θ, deriv (physicalCenterHeight T ν μc θ) 0=1) →
        (∀ θ w, |w|≤ r → ‖iteratedFDeriv ℝ 2 (T-physicalSheetMap (physicalReferenceFamily k δ ε η))
          (physicalCenterInput μc ν θ w)‖≤ e) →
        (∀ θ w u, |w|≤ r → u∈Icc (min μ μc) (max μ μc) →
          let p := physicalCenterInput u ν θ w
          ‖fderiv ℝ T p-fderiv ℝ (physicalSheetMap (physicalReferenceFamily k δ ε η)) p‖≤ e) →
        let G := physicalCenterHeight T ν
        let m := ε-e
        let M := ε+e
        let C := 3*ε+e
        (μ≤ μc → ∀ θ w, |w|≤ r →
          m*(μc-μ)-(C/2)*w^2≤ G μ θ w-w ∧ G μ θ w-w≤ M*(μc-μ)-(m/2)*w^2) ∧
        (μc≤ μ → ∀ θ w, |w|≤ r →
          -M*(μ-μc)-(C/2)*w^2≤ G μ θ w-w ∧ G μ θ w-w≤-m*(μ-μc)-(m/2)*w^2) := by
  obtain ⟨r,hr,hr₁,hRad⟩ := radial_uniform_second_near_zero
  refine ⟨r,hr,hr₁,?_⟩
  intro T hT k δ ε η ν μc μ e he heε hzero htan h2 h1
  dsimp only
  let G := physicalCenterHeight T ν
  have hε : 0< ε := he.trans_lt heε
  have hs (θ : ℝ) : ContDiff ℝ 2 (G μc θ) := by
    have hP : ContDiff ℝ 2 (physicalCenterInput μc ν θ) := by unfold physicalCenterInput; fun_prop
    exact barrierPhysicalHeightRead.contDiff.comp (hT.comp hP)
  have hcurv (θ w : ℝ) (hw : |w|≤ r) :
      -(3*ε+e)≤ deriv (deriv (G μc θ)) w ∧ deriv (deriv (G μc θ)) w≤-(ε-e) := by
    have hh := physicalCenterHeight_curvature_reference_error k δ ε η μc ν θ w hT (h2 θ w hw)
    change |deriv (deriv (G μc θ)) w+ε*deriv (deriv radial) w|≤ e at hh
    have hR := hRad w hw
    have hlo := mul_le_mul_of_nonneg_left hR.1 hε.le
    have hhi := mul_le_mul_of_nonneg_left hR.2 hε.le
    exact ⟨by linarith only [(abs_le.mp hh).1,hhi],by linarith only [(abs_le.mp hh).2,hlo]⟩
  have hPar (θ w u : ℝ) (hw : |w|≤ r) (hu : u∈Icc (min μ μc) (max μ μc)) :
      DifferentiableAt ℝ (fun z => G z θ w) u ∧
        (-(ε+e)≤ deriv (fun z => G z θ w) u ∧ deriv (fun z => G z θ w) u≤-(ε-e)) := by
    have hTd := hT.differentiable (by norm_num)
    have hh := physicalCenterHeight_parameter_reference_error k δ ε η u ν θ w
      (hTd _) (h1 θ w u hw hu)
    change |deriv (fun z => G z θ w) u+ε|≤ e at hh
    exact ⟨(physicalCenterHeight_parameter_hasDerivAt u ν θ w (hTd _)).differentiableAt,
      by linarith only [(abs_le.mp hh).1],by linarith only [(abs_le.mp hh).2]⟩
  constructor
  · intro h
    apply concave_height_drift_before h hr.le hs hzero htan hcurv
    intro θ w u hw hu
    exact hPar θ w u hw (by rwa [min_eq_left h,max_eq_right h])
  · intro h
    apply concave_height_drift_after h hr.le hs hzero htan hcurv
    intro θ w u hw hu
    exact hPar θ w u hw (by rwa [min_eq_right h,max_eq_left h])

/-- An actual postcritical centre step leaves the local strip
downward. Its phase update can depend on height. -/
theorem postcritical_center_local_descent
    {Θ : Type*} (F : Θ×ℝ→Θ×ℝ) {d m c r : ℝ}
    (hd : 0< d) (hm : 0< m) (hc : 0≤ c)
    (hDrift : ∀ θ w, |w|≤ r → (F (θ,w)).2-w≤-m*d-(c/2)*w^2)
    (θ : Θ) (w : ℝ) (hw : w∈Ioc (-r) r) :
    ∃ n : ℕ, (∀ i≤n, ((F^[i]) (θ,w)).2∈Ioc (-r) r) ∧ ((F^[n+1]) (θ,w)).2≤-r := by
  let p (n : ℕ) := (F^[n]) (θ,w)
  let z (n : ℕ) := (p n).2
  have hstep (n : ℕ) : p (n+1)=F (p n) := Function.iterate_succ_apply' _ _ _
  have hz (n : ℕ) (hn : z n∈Ioc (-r) r) : z (n+1)≤ z n-m*d := by
    have h := hDrift (p n).1 (z n) (abs_le.mpr ⟨hn.1.le,hn.2⟩)
    have he : z (n+1)=(F ((p n).1,z n)).2 := by unfold z; rw [hstep]
    rw [he]
    have hp : 0≤(c/2)*(z n)^2 := mul_nonneg (by positivity) (sq_nonneg _)
    linarith only [h,hp]
  exact downward_drift_first_crossing z (mul_pos hm hd) hw hz

#print axioms physical_center_fold_comparisons
#print axioms postcritical_center_local_descent

end
end BasinCrisis
