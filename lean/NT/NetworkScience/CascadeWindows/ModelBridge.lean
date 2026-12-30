import NT.NetworkScience.CascadeWindows.Exact

open Filter
open scoped Topology

namespace Watts

/-- The degree-binomial mass for a vertex with n possible neighbors and
edge probability z/(n+1), as in the (n+1)-vertex uniform random graph. -/
noncomputable def degreeBinomialMass (z : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ)*(z/((n : ℝ)+1))^k*(1-z/((n : ℝ)+1))^(n-k)

theorem degree_mean_limit (z : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)*(z/((n : ℝ)+1))) atTop (𝓝 z) := by
  have hshift : Tendsto (fun n : ℕ => (1 : ℝ)/((n : ℝ)+1)) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ => (1 : ℝ)/(n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h := hr.comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun n : ℕ => (1 : ℝ)/((n+1 : ℕ) : ℝ)) atTop (𝓝 0) at h
    simpa only [Nat.cast_add,Nat.cast_one] using h
  have hconst : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) := tendsto_const_nhds
  have hzero : Tendsto (fun n : ℕ => (1 : ℝ)/((n : ℝ)+1)*z) atTop (𝓝 0) := by
    simpa only [zero_mul] using hshift.mul hconst
  have h₁ := hconst.sub hzero
  have he : (fun n : ℕ => (n : ℝ)*(z/((n : ℝ)+1))) =
      fun n : ℕ => z - (1/((n : ℝ)+1))*z := by
    funext n
    have hn : 0 < (n : ℝ)+1 := by positivity
    field_simp [hn.ne']
    ring
  rw [he]
  simpa using h₁

theorem degree_binomial_limit (z : ℝ) (k : ℕ) :
    Tendsto (fun n => degreeBinomialMass z n k) atTop (𝓝 (mass z k)) := by
  simpa only [degreeBinomialMass,mass,mul_div_assoc] using
    (ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop k (degree_mean_limit z))

open scoped Int

/-- Lelarge activates a vertex when the number of active neighbors
strictly exceeds this integer count. -/
noncomputable def strictThreshold (d : ℕ) (φ : ℝ) : ℤ :=
  ⌈(d : ℝ)*φ⌉ - 1

theorem strictThreshold_zero {d : ℕ} (hd : 0 < d) {φ : ℝ} (hφ : 0 < φ) :
    strictThreshold d φ = 0 ↔ φ ≤ cut d := by
  have hpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hceil : 0 < ⌈(d : ℝ)*φ⌉ := Int.ceil_pos.mpr (mul_pos hpos hφ)
  unfold strictThreshold cut
  rw [show (⌈(d : ℝ)*φ⌉ - 1 = 0) ↔ ⌈(d : ℝ)*φ⌉ ≤ (1 : ℤ) by omega,
    Int.ceil_le, Int.cast_one, le_div_iff₀ hpos, mul_comm]

/-- The strict activation comparison reproduces the fractional threshold
rule for every neighbor count, not just the one-neighbor special case. -/
theorem strictThreshold_activation {d : ℕ} (hd : 0 < d) (φ : ℝ) (a : ℕ) :
    strictThreshold d φ < (a : ℤ) ↔ φ ≤ (a : ℝ)/(d : ℝ) := by
  have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold strictThreshold
  rw [show (⌈(d : ℝ)*φ⌉ - 1 < (a : ℤ)) ↔ ⌈(d : ℝ)*φ⌉ ≤ (a : ℤ) by omega,
    Int.ceil_le, Int.cast_natCast,le_div_iff₀ hp,mul_comm]

open MeasureTheory Set

/-- Under a fractional threshold density, the mass of thresholds whose
strict integer count is zero is precisely Watts's vulnerability. -/
theorem strictThreshold_vulnerability (L : Law) {d : ℕ} (hd : 0 < d) :
    (∫ φ in {φ : ℝ | φ ∈ Ioc 0 1 ∧ strictThreshold d φ = 0}, L.density φ) =
      vulnerability L d := by
  rw [vulnerability,intervalIntegral.integral_of_le (cut_pos hd).le]
  have hb : cut d ≤ 1 := by
    simpa [cut] using cut_antitone (show 1 ≤ d by omega) (by decide)
  have he : {φ : ℝ | φ ∈ Ioc 0 1 ∧ strictThreshold d φ = 0} = Ioc 0 (cut d) := by
    ext φ
    constructor
    · intro h
      exact ⟨h.1.1,(strictThreshold_zero hd h.1.1).mp h.2⟩
    · intro h
      exact ⟨⟨h.1,h.2.trans hb⟩,(strictThreshold_zero hd h.1).mpr h.2⟩
  rw [he]

#print axioms degree_binomial_limit
#print axioms strictThreshold_activation

end Watts
