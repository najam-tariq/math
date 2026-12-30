import Mathlib

open Polynomial Filter Topology

namespace FiskComposition

/-- The first Laguerre expression at zero, expressed purely in coefficients. -/
def lowLaguerre (p : ℝ[X]) : ℝ := p.coeff 1 ^ 2 - 2 * p.coeff 0 * p.coeff 2

theorem lowLaguerre_mul (p q : ℝ[X]) :
    lowLaguerre (p * q) =
      p.coeff 0 ^ 2 * lowLaguerre q + q.coeff 0 ^ 2 * lowLaguerre p := by
  unfold lowLaguerre
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  ring

theorem lowLaguerre_nonneg_of_splits {p : ℝ[X]} (hp : p.Splits) :
    0 ≤ lowLaguerre p := by
  induction hp using Submonoid.closure_induction with
  | mem p h =>
      rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        norm_num [lowLaguerre, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X]
  | one => simp [lowLaguerre, coeff_one]
  | mul p q _ _ hp hq =>
      rw [lowLaguerre_mul]
      exact add_nonneg (mul_nonneg (sq_nonneg _) hq) (mul_nonneg (sq_nonneg _) hp)

/-- A coefficientwise limit of split real polynomials satisfies the same
inequality. This does not need the fixed-degree condition of Fisk's closure. -/
theorem lowLaguerre_nonneg_of_limit {p : ℝ[X]} {u : ℕ → ℝ[X]}
    (hs : ∀ j, (u j).Splits)
    (hc : ∀ k, Tendsto (fun j => (u j).coeff k) atTop (𝓝 (p.coeff k))) :
    0 ≤ lowLaguerre p := by
  have ht : Tendsto (fun j => lowLaguerre (u j)) atTop (𝓝 (lowLaguerre p)) :=
    ((hc 1).pow 2).sub ((tendsto_const_nhds.mul (hc 0)).mul (hc 2))
  exact ge_of_tendsto' ht (fun j => lowLaguerre_nonneg_of_splits (hs j))

/-- For a common finite degree bound, real pointwise convergence already
implies coefficient convergence. Interpolation also recovers the limit
polynomial, without presupposing a degree bound on it. -/
theorem coeff_tendsto_of_bounded_degree {N : ℕ} {p : ℝ[X]} {u : ℕ → ℝ[X]}
    (hdeg : ∀ j, (u j).natDegree ≤ N)
    (hval : ∀ x : ℝ, Tendsto (fun j => (u j).eval x) atTop (𝓝 (p.eval x))) :
    ∀ k, Tendsto (fun j => (u j).coeff k) atTop (𝓝 (p.coeff k)) := by
  classical
  let s := Finset.range (N+1)
  let node : ℕ → ℝ := fun i => i
  have hinj : Set.InjOn node (s : Set ℕ) := (Nat.cast_injective (R:=ℝ)).injOn
  have hrepr (j : ℕ) : u j = Lagrange.interpolate s node (fun i => (u j).eval (node i)) := by
    apply Lagrange.eq_interpolate hinj
    have hz : (u j).degree ≤ (N : WithBot ℕ) := degree_le_of_natDegree_le (hdeg j)
    have hs : (N : WithBot ℕ) < s.card := by
      rw [show s.card = N+1 by simp [s]]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N)
    exact hz.trans_lt hs
  let q := Lagrange.interpolate s node (fun i => p.eval (node i))
  have heval (r : ℕ → ℝ) (x : ℝ) :
      (Lagrange.interpolate s node r).eval x =
        ∑ i ∈ s, r i * (Lagrange.basis s node i).eval x := by
    simp [Lagrange.interpolate_apply, eval_finset_sum, eval_mul]
  have heq : p = q := by
    apply Polynomial.funext
    intro x
    have hfun : (fun j => (u j).eval x) =
        (fun j => ∑ i ∈ s, (u j).eval (node i) * (Lagrange.basis s node i).eval x) := by
      funext j
      nth_rewrite 1 [hrepr j]
      rw [heval]
    have ht : Tendsto (fun j => (u j).eval x) atTop (𝓝 (q.eval x)) := by
      rw [hfun]
      change Tendsto _ _ (𝓝 ((Lagrange.interpolate s node (fun i => p.eval (node i))).eval x))
      rw [heval]
      exact tendsto_finset_sum s (fun i _ => (hval (node i)).mul tendsto_const_nhds)
    exact tendsto_nhds_unique (hval x) ht
  intro k
  have hcoeff (r : ℕ → ℝ) :
      (Lagrange.interpolate s node r).coeff k =
        ∑ i ∈ s, r i * (Lagrange.basis s node i).coeff k := by
    simp [Lagrange.interpolate_apply, finset_sum_coeff, coeff_C_mul]
  have hfun : (fun j => (u j).coeff k) =
      (fun j => ∑ i ∈ s, (u j).eval (node i) * (Lagrange.basis s node i).coeff k) := by
    funext j
    nth_rewrite 1 [hrepr j]
    rw [hcoeff]
  have hp' : p.coeff k = ∑ i ∈ s, p.eval (node i) * (Lagrange.basis s node i).coeff k := by
    nth_rewrite 1 [heq]
    exact hcoeff _
  rw [hfun, hp']
  exact tendsto_finset_sum s (fun i _ => (hval (node i)).mul tendsto_const_nhds)

/-- The centered quadratic coefficient of the witness. -/
noncomputable def centeredCoefficient : ℝ[X] := C (320519 / 48) + C 1200 * X^2

theorem centeredCoefficient_not_limit :
    ¬ ∃ u : ℕ → ℝ[X], (∀ j, (u j).Splits) ∧
      (∀ k, Tendsto (fun j => (u j).coeff k) atTop (𝓝 (centeredCoefficient.coeff k))) := by
  rintro ⟨u, hs, hc⟩
  have h := lowLaguerre_nonneg_of_limit hs hc
  norm_num [lowLaguerre, centeredCoefficient, coeff_add, coeff_C, coeff_C_mul_X_pow] at h

#print axioms coeff_tendsto_of_bounded_degree
#print axioms lowLaguerre_nonneg_of_limit
#print axioms centeredCoefficient_not_limit

end FiskComposition
