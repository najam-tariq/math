import NT.MetricGeometry.SparseBranches.BranchLimitDimension

open Set Filter
open scoped Topology ENNReal
namespace SparseBranching
noncomputable section

theorem no_forward_line_approximation {p : TowerLimit} {m : ℕ→ℕ}
    (hm : Tendsto m atTop atTop) :
    ¬ ∀ᶠ k in atTop, ∃ f : TowerLimit → ℝ,
      ∀ x∈Metric.ball p (5*radius ((m k)^2)), ∀ y∈Metric.ball p (5*radius ((m k)^2)),
        |dist (f x) (f y)-dist x y/radius ((m k)^2)|≤(1/10:ℝ) := by
  intro h
  obtain ⟨k,hk⟩ := (h.and ((tendsto_atTop.1 hm) 1)).exists
  obtain ⟨⟨f,hf⟩,hpos⟩ := hk
  let n := (m k)^2-1
  have hn : n+1=(m k)^2 := by
    unfold n
    have hp : 0<(m k)^2 := by positivity
    omega
  have hbranch : IsBranchStep n := ⟨m k,hpos,hn.symm⟩
  apply no_line_approximation_at_branch n hbranch p
  rw [hn]
  refine ⟨f,?_⟩
  intro x hx y hy
  have hr := radius_pos ((m k)^2)
  have hsub : Metric.closedBall p (4*radius ((m k)^2)) ⊆
      Metric.ball p (5*radius ((m k)^2)) :=
    Metric.closedBall_subset_ball (by linarith only [hr])
  exact hf x (hsub hx) y (hsub hy)

theorem noSquareApprox_line {p : TowerLimit} {o : ℝ} {m : ℕ→ℕ}
    (hm : Tendsto m atTop atTop) (h : HasSquareBallApproximations p o m) : False := by
  apply no_forward_line_approximation (p:=p) hm
  filter_upwards [h 4 (1/10) (by norm_num)] with k hk
  obtain ⟨f,hf,_⟩ := hk
  exact ⟨f,hf⟩

lemma isometryEquiv_real_of_finrank_one (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (h : Module.finrank ℝ E=1) :
    Nonempty (E ≃ᵢ ℝ) := by
  by_cases hE : Subsingleton E
  · have hzero : Module.finrank ℝ E=0 := Module.finrank_zero_iff.mpr hE
    omega
  · letI : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    obtain ⟨v,hv⟩ := exists_ne (0:E)
    have hnv := norm_pos_iff.mpr hv
    let f (x : ℝ) : E := (x/‖v‖) • v
    have hi : Isometry f := by
      apply Isometry.of_dist_eq
      intro x y
      change dist ((x/‖v‖) • v) ((y/‖v‖) • v)=dist x y
      rw [dist_eq_norm,← sub_smul,← sub_div,norm_smul,Real.norm_eq_abs,Real.dist_eq,abs_div,abs_of_pos hnv]
      field_simp
    have hsu : Function.Surjective f := by
      intro x
      obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' (K:=ℝ) v hv).mp h x
      refine ⟨a*‖v‖,?_⟩
      dsimp only [f]
      rwa [mul_div_cancel_right₀ _ hnv.ne']
    let e : ℝ ≃ E := Equiv.ofBijective f ⟨hi.injective,hsu⟩
    exact ⟨(⟨e,hi⟩ : ℝ ≃ᵢ E).symm⟩

/-- No space isometric to a finite-dimensional real normed space
has the stated metric approximation properties on a cofinal
square subsequence. This is independent of the tangent's measure. -/
theorem noSquareApprox_finite_normed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {p : TowerLimit} {o : E} {m : ℕ→ℕ}
    (hm : Tendsto m atTop atTop) (h : HasSquareBallApproximations p o m) : False := by
  have hdim := squareApprox_dimH_at_most_one hm h
  rw [Real.dimH_univ_eq_finrank] at hdim
  have hd : Module.finrank ℝ E≤1 := by exact_mod_cast hdim
  by_cases hzero : Module.finrank ℝ E=0
  · haveI : Subsingleton E := Module.finrank_zero_iff.mp hzero
    apply no_forward_line_approximation (p:=p) hm
    filter_upwards [h 4 (1/10) (by norm_num)] with k hk
    obtain ⟨f,hf,_⟩ := hk
    refine ⟨fun _ => 0,?_⟩
    intro x hx y hy
    have he := hf x hx y hy
    rw [Subsingleton.elim (f x) (f y),dist_self] at he
    simpa only [dist_self] using he
  · have hone : Module.finrank ℝ E=1 := by omega
    obtain ⟨e⟩ := isometryEquiv_real_of_finrank_one E hone
    exact noSquareApprox_line hm (squareApprox_isometry h e)

#print axioms noSquareApprox_line
#print axioms noSquareApprox_finite_normed

end
end SparseBranching
