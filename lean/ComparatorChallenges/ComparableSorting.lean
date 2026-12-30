/- Frozen reference for family 065. Keep separate from the candidate import graph. -/
import NT.Combinatorics.ComparableSorting.AsymptoticMean
import NT.Combinatorics.ComparableSorting.BalancedBounds
import NT.Combinatorics.ComparableSorting.Relabel

namespace ComparableSorting

open Filter
open scoped Topology BigOperators

noncomputable section

/-- The source's admissible extension counts at density 1/k.
Multiplying the comparable-pair cap by k avoids any rounding. -/
def MinimumCandidate (n k e : ℕ) : Prop :=
  ∃ P : PartialOrder (Fin n), letI := P
    k*comparableCount (Fin n)≤n.choose 2 ∧ e=extensionCount (Fin n)

theorem minimumCandidate_nonempty (n k : ℕ) : ∃ e, MinimumCandidate n k e := by
  letI := discretePartialOrder (Fin n)
  refine ⟨extensionCount (Fin n),discretePartialOrder (Fin n),?_,rfl⟩
  rw [discrete_comparableCount (Fin n),mul_zero]
  exact Nat.zero_le _

/-- The function f⁻(n,1/k) of the original paper. -/
def minimumExtensions (n k : ℕ) : ℕ := by
  classical
  exact Nat.find (minimumCandidate_nonempty n k)

theorem minimumExtensions_valid (n k : ℕ) : MinimumCandidate n k (minimumExtensions n k) := by
  classical
  exact Nat.find_spec (minimumCandidate_nonempty n k)

theorem minimumExtensions_le_candidate {n k e : ℕ} (h : MinimumCandidate n k e) :
    minimumExtensions n k≤e := by
  classical
  exact Nat.find_min' (minimumCandidate_nonempty n k) h

theorem minimumExtensions_pos (n k : ℕ) : 0<minimumExtensions n k := by
  obtain ⟨P,_,he⟩ := minimumExtensions_valid n k
  letI := P
  rw [he]
  exact extensionCount_pos (A:=Fin n)

theorem minimumExtensions_upper (n k : ℕ) (hk : 0<k) (hkn : k≤n) :
    minimumExtensions n k≤k^n := by
  let s := balancedLength n k
  let C := Chains s
  let e : C ≃ Fin n := (Fintype.equivFin C).trans (finCongr (balancedTotal n k hk))
  let P : PartialOrder (Fin n) := PartialOrder.lift e.symm e.symm.injective
  letI : PartialOrder (Fin n) := P
  let P_C : PartialOrder C := inferInstanceAs (PartialOrder (Chains s))
  let eo : @OrderIso C (Fin n) P_C.toLE P.toLE :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        change e.symm (e x) ≤ e.symm (e y) ↔ x≤y
        simp }
  have hvalid : MinimumCandidate n k (extensionCount C) := by
    refine ⟨inferInstance,?_,extensionCount_orderIso eo⟩
    rw [← comparableCount_orderIso eo]
    exact comparableCount_balanced_budget n k hk hkn
  have hh := chains_extension_count_le_pow s
  rw [Fintype.card_fin,balancedTotal n k hk] at hh
  exact (minimumExtensions_le_candidate hvalid).trans hh

theorem log_lower_pivot {A : Type*} [Fintype A] [DecidableEq A] [PartialOrder A]
    (k : ℕ) (hk : 0<k) (hn : 0<Fintype.card A)
    (hc : k*comparableCount A≤(Fintype.card A).choose 2) :
    logFactorialMean (Fintype.card A)-
      logFactorialMean (asymptoticPivot k (Fintype.card A)) ≤
        Real.log (extensionCount A:ℝ)/(Fintype.card A:ℝ) := by
  let n := Fintype.card A
  let q := asymptoticPivot k n
  have hq : 0<q := by dsimp [q,asymptoticPivot]; positivity
  have hb : 2*(k*comparableCount A)≤n*(n-1) := by
    refine (Nat.mul_le_mul_left 2 hc).trans ?_
    rw [Nat.choose_two_right,mul_comm 2]
    exact Nat.div_mul_le_self _ _
  have he := Nat.div_add_mod n k
  have hmod := Nat.mod_lt n hk
  have hq' : k+(n-1)≤k*q := by
    unfold q asymptoticPivot
    rw [Nat.mul_add]
    omega
  have hsum : n+2*comparableCount A≤n*q := by
    apply le_of_mul_le_mul_left ?_ hk
    calc
      _ = n*k+2*(k*comparableCount A) := by ring
      _ ≤ n*k+n*(n-1) := Nat.add_le_add_left hb _
      _ = n*(k+(n-1)) := by ring
      _ ≤ n*(k*q) := Nat.mul_le_mul_left n hq'
      _ = _ := by ring
  have hsum' : (n:ℝ)+2*comparableCount A ≤ (n:ℝ)*(q:ℝ) := by exact_mod_cast hsum
  have h₁ := log_factorial_le_log_extensions_plus_neighborMeans (A:=A)
  have h₂ := neighborMeans_support (A:=A) q hq
  change (∑ i : A, logFactorialMean (comparisonNeighbors i).card) ≤
      (n:ℝ)*logFactorialMean q+((n:ℝ)+2*comparableCount A-(n:ℝ)*q)*factorialSlope q at h₂
  have h₃ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsum') (factorialSlope_nonneg hq)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  change logFactorialMean n-logFactorialMean q ≤ Real.log (extensionCount A:ℝ)/(n:ℝ)
  apply (le_div_iff₀ hn').mpr
  have hE : (logFactorialMean n-logFactorialMean q)*(n:ℝ) =
      Real.log (n.factorial:ℝ)-(n:ℝ)*logFactorialMean q := by
    unfold logFactorialMean
    field_simp
  rw [hE]
  linarith only [h₁,h₂,h₃]

theorem minimumExtensions_log_lower (n k : ℕ) (hn : 0<n) (hk : 0<k) :
    logFactorialMean n-logFactorialMean (asymptoticPivot k n)≤
      Real.log (minimumExtensions n k:ℝ)/(n:ℝ) := by
  obtain ⟨P,hc,he⟩ := minimumExtensions_valid n k
  letI := P
  have h := log_lower_pivot (A:=Fin n) k hk (by simpa using hn) (by simpa using hc)
  simpa only [Fintype.card_fin,← he] using h

/-- Part (a) of the source conjecture, in logarithmic form. -/
theorem conjecture13_log_limit (k : ℕ) (hk : 2≤k) :
    Tendsto (fun n : ℕ => Real.log (minimumExtensions n k:ℝ)/(n:ℝ))
      atTop (𝓝 (Real.log (k:ℝ))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (mean_difference_pivot_tendsto k (by omega)) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact minimumExtensions_log_lower n k hn (by omega)
  · filter_upwards [eventually_ge_atTop k] with n hkn
    have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    apply (div_le_iff₀ hn).mpr
    have hp : 0<(minimumExtensions n k:ℝ) := by exact_mod_cast minimumExtensions_pos n k
    have hh := Real.log_le_log hp (show (minimumExtensions n k:ℝ)≤(k:ℝ)^n by
      exact_mod_cast minimumExtensions_upper n k (by omega) hkn)
    rw [Real.log_pow] at hh
    simpa [mul_comm] using hh

/-- McDiarmid–Penman–Iliopoulos Conjecture 13(a) in its printed form:
the nth root of f⁻(n,1/k) approaches k. Part (b) is
`conjecture13_balanced`. -/
theorem conjecture13_root_limit (k : ℕ) (hk : 2≤k) :
    Tendsto (fun n : ℕ => (minimumExtensions n k:ℝ)^((1:ℝ)/(n:ℝ)))
      atTop (𝓝 (k:ℝ)) := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have h := Real.continuous_exp.continuousAt.tendsto.comp (conjecture13_log_limit k hk)
  rw [Real.exp_log hk'] at h
  apply h.congr'
  filter_upwards [] with n
  have hh : 0<(minimumExtensions n k:ℝ) := by exact_mod_cast minimumExtensions_pos n k
  rw [Real.rpow_def_of_pos hh]
  simp [div_eq_mul_inv,mul_comm]

/-- Both parts of McDiarmid–Penman–Iliopoulos Conjecture 13, using
the source minimum on labeled n-element posets and the source
balanced chain cap. -/
theorem mcdiarmid_penman_iliopoulos_conjecture13 :
    (∀ k : ℕ, 2≤k → Tendsto (fun n : ℕ => (minimumExtensions n k:ℝ)^((1:ℝ)/(n:ℝ)))
      atTop (𝓝 (k:ℝ))) ∧
    (∀ (n k : ℕ) (P : PartialOrder (Fin n)), letI := P
      2≤k → k≤n →
      comparableCount (Fin n)≤comparableCount (Chains (balancedLength n k)) →
      extensionCount (Chains (balancedLength n k))≤extensionCount (Fin n)) := by
  refine ⟨conjecture13_root_limit,?_⟩
  intro n k P hk hkn hcomp
  letI := P
  apply balanced_lengths_minimize (A:=Fin n) (balancedLength n k) (n/k)
  · exact Nat.div_pos hkn (by omega)
  · exact balancedLength_either _ _
  · exact (Fintype.card_fin n).trans (balancedTotal n k (by omega)).symm
  · exact hcomp

#print axioms mcdiarmid_penman_iliopoulos_conjecture13
#print axioms minimumExtensions_valid
#print axioms conjecture13_root_limit

end
end ComparableSorting
