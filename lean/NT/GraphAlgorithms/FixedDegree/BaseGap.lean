import NT.GraphAlgorithms.FixedDegree.Subdivision

open Finset
open scoped BigOperators

namespace FixedDegree

variable {V E : Type*} [Fintype V] [Fintype E]

noncomputable def Network.adjacencyForm (G : Network V E) (g : V → ℝ) : ℝ :=
  2 * ∑ e, g (G.head e) * g (G.tail e)

theorem Network.cubic_energy_eq (G : Network V E) (hc : G.Cubic) (g : V → ℝ) :
    G.baseEnergy g = 3 * sqNorm g - G.adjacencyForm g := by
  have he (e : E) : (g (G.head e)-g (G.tail e))^2 =
      (g (G.tail e)^2+g (G.head e)^2) - 2*(g (G.head e)*g (G.tail e)) := by ring
  simp only [Network.baseEnergy,Network.adjacencyForm,he,sum_sub_distrib,← mul_sum,sqNorm]
  rw [hc (fun i => g i^2)]

theorem ramanujan_gap_rational :
    (171 / 1000 : ℝ) < 3 - 2 * Real.sqrt 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h₀ := Real.sqrt_nonneg (2 : ℝ)
  by_contra! h
  have h₁ : (2829/2000 : ℝ) ≤ Real.sqrt 2 := by linarith
  have hsq := mul_le_mul h₁ h₁ (by norm_num) h₀
  nlinarith only [hs,hsq]

theorem Network.baseGap_of_adjacency (G : Network V E) (hc : G.Cubic)
    (h : ∀ g : V → ℝ, (∑ v, g v) = 0 →
      G.adjacencyForm g ≤ (2*Real.sqrt 2)*sqNorm g) : G.BaseGap := by
  intro g hg
  rw [G.cubic_energy_eq hc]
  have hn : 0 ≤ sqNorm g := sum_nonneg fun _ _ => sq_nonneg _
  have hgap := mul_le_mul_of_nonneg_right ramanujan_gap_rational.le hn
  change (171/1000 : ℝ)*sqNorm g ≤ (3 * sqNorm g)-G.adjacencyForm g
  linarith [h g hg]

#print axioms Network.baseGap_of_adjacency

end FixedDegree
