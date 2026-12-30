/- Frozen reference for family 013. Keep separate from the candidate import graph. -/
import NT.RandomGraphs.Analyticity.Divergence

namespace BJR
open Set Filter
open scoped Topology
noncomputable section

/-- The normalized expectation from iid types and the probability
min (c * kernel s t / n) 1 for each unordered pair. The zero-size value is unused. -/
def edgeRatio (c : ℝ) (n : ℕ) : ℝ :=
  (((n:ℝ)-1)/(2*n))*truncatedKernelIntegral c n

theorem edgeRatio_tendsto {c : ℝ} (hc : 0≤c) :
    Tendsto (edgeRatio c) atTop (𝓝 ((1/2) *
      (∑' p : TypeIndex × TypeIndex, mass p.1 * (c * kernel p.1 p.2 * mass p.2)))) := by
  have hI : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (𝓝 (0:ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hF : Tendsto (fun n : ℕ => (1/2:ℝ)*(1-(n:ℝ)⁻¹)) atTop (𝓝 (1/2:ℝ)) := by
    have hT := (tendsto_const_nhds (x := (1/2:ℝ))).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub hI)
    simpa using hT
  have hA : Tendsto (fun n : ℕ => (((n:ℝ)-1)/(2*n))) atTop (𝓝 (1/2:ℝ)) := by
    apply hF.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn0 : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
    field_simp [hn0]
  exact hA.mul (truncatedKernelIntegral_tendsto hc)

/-- The first nonnegative parameter at which the survival mass can be positive. -/
def survivalThreshold : ℝ := sInf {c : ℝ | 0≤c ∧ 0<rho c}

theorem survivalThreshold_le : survivalThreshold ≤ 3/4 := by
  apply csInf_le
  · exact ⟨0,fun _ h => h.1⟩
  · exact ⟨by norm_num,rho_three_quarters_pos⟩

theorem analytic_assertion_false :
    ¬ ∀ c : ℝ, 0≤c → c≠survivalThreshold → AnalyticAt ℝ rho c := by
  intro h
  have hne : (1:ℝ) ≠ survivalThreshold := by linarith [survivalThreshold_le]
  exact rho_not_analytic (h 1 (by norm_num) hne)

/-- The exact countable witness for the author-copy analyticity assertion.
The threshold separation uses positivity at 3/4 and the original paper's
Theorem 3.1 identification of the supercritical regime. -/
theorem author_copy_counterexample :
    (∀ s, 0 < mass s) ∧ (∑' s, mass s) = 1 ∧
    (∀ s t, 0 ≤ kernel s t ∧ kernel s t = kernel t s) ∧
    (∀ A : Set TypeIndex, A.Nonempty → Aᶜ.Nonempty →
      ∃ s∈A, ∃ t∉A, 0 < kernel s t) ∧
    (∀ s, (∑' t, kernel s t*mass t)≤9) ∧
    (∀ c : ℝ, 0≤c → Tendsto (edgeRatio c) atTop (𝓝 ((1/2) *
      (∑' p : TypeIndex × TypeIndex, mass p.1 * (c * kernel p.1 p.2 * mass p.2))))) ∧
    (¬ ∃ C : ℝ, ∀ s, (∑' t, (kernel s t)^2*mass t)≤C) ∧
    (0 < rho (3/4)) ∧ survivalThreshold ≤ 3/4 ∧
    (¬ AnalyticAt ℝ rho 1) ∧
    (∀ M : ℝ, ∃ ε>0, ∀ h : ℝ, 0<h → h<ε → M<centered rho h) :=
  ⟨mass_pos,mass_sum,fun s t => ⟨kernel_nonneg s t,kernel_symmetric s t⟩,irreducible,
    row_sum_bdd,fun _ => edgeRatio_tendsto,square_row_unbounded,rho_three_quarters_pos,
    survivalThreshold_le,rho_not_analytic,centered_diverges⟩

#print axioms edgeRatio_tendsto
#print axioms analytic_assertion_false
#print axioms author_copy_counterexample
end
end BJR
