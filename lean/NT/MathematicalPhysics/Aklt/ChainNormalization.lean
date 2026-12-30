import NT.MathematicalPhysics.Aklt.ChainIntegral
import Mathlib.MeasureTheory.Integral.Pi

open Finset Set MeasureTheory
open scoped BigOperators ENNReal

namespace AKLT

variable (z : ℕ) [NeZero z]

noncomputable def blockMass : ℝ := (blockRaw z univ).toReal

theorem blockMass_pos : 0 < blockMass z :=
  ENNReal.toReal_pos (blockRaw_mass_pos z).ne' (blockRaw_mass_finite z)

noncomputable def normalizedBlockWeight (x : BlockConfig z) : ℝ := blockWeight z x/blockMass z

theorem normalizedBlockWeight_nonneg (x : BlockConfig z) : 0≤normalizedBlockWeight z x :=
  div_nonneg (blockWeight_nonneg z x) (blockMass_pos z).le

theorem normalizedBlockWeight_bound (x : BlockConfig z) :
    normalizedBlockWeight z x ≤ (2:ℝ)^(internalEdges z).card/blockMass z :=
  div_le_div_of_nonneg_right (blockWeight_bound z x) (blockMass_pos z).le

theorem continuous_normalizedBlockWeight : Continuous (normalizedBlockWeight z) :=
  (blockWeight_continuous z).div_const _

theorem blockMeasure_eq_density :
    blockMeasure z = (blockBase z).withDensity (fun t => ENNReal.ofReal (normalizedBlockWeight z t)) := by
  rw [blockMeasure,blockRaw,← withDensity_smul _
    (blockWeight_continuous z).measurable.ennreal_ofReal]
  congr 1
  funext t
  rw [normalizedBlockWeight]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [ENNReal.ofReal_div_of_pos (blockMass_pos z),
    blockMass,ENNReal.ofReal_toReal (blockRaw_mass_finite z),div_eq_mul_inv,mul_comm]
  rfl

noncomputable def rawChainMeasure (r : ℕ) : Measure (Fin r → BlockConfig z) :=
  Measure.pi (fun _ : Fin r => blockBase z)

theorem chainMeasure_eq_density (r : ℕ) :
    chainMeasure z r = (rawChainMeasure z r).withDensity
      (fun t => ENNReal.ofReal (∏ k : Fin r, normalizedBlockWeight z (t k))) := by
  classical
  unfold chainMeasure
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS),rawChainMeasure,Measure.restrict_pi_pi]
  let ν (i : Fin r) := (blockBase z).restrict (S i)
  let C := (2:ℝ)^(internalEdges z).card/blockMass z
  have hi : Integrable (fun t : Fin r → BlockConfig z =>
      ∏ k, normalizedBlockWeight z (t k)) (Measure.pi ν) := by
    apply Integrable.of_bound
      (continuous_finset_prod _ (fun k _ =>
        (continuous_normalizedBlockWeight z).comp (continuous_apply k))).measurable.aestronglyMeasurable
      (C^r)
    exact ae_of_all _ (fun t => by
      change ‖∏ k : Fin r, normalizedBlockWeight z (t k)‖ ≤ C^r
      rw [Real.norm_of_nonneg (prod_nonneg (fun k _ => normalizedBlockWeight_nonneg z (t k)))]
      simpa only [prod_const,card_univ,Fintype.card_fin] using prod_le_prod (s:=(univ : Finset (Fin r)))
        (g:=fun _ => C) (fun k _ => normalizedBlockWeight_nonneg z (t k))
        (fun k _ => normalizedBlockWeight_bound z (t k)))
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun t => prod_nonneg (fun k _ => normalizedBlockWeight_nonneg z (t k)))]
  have hprod :
      (∫ t : Fin r → BlockConfig z, (∏ k, normalizedBlockWeight z (t k)) ∂Measure.pi ν) =
        ∏ k : Fin r, ∫ b, normalizedBlockWeight z b ∂ν k :=
    integral_fintype_prod_eq_prod (μ:=ν) (fun _ => normalizedBlockWeight z)
  rw [hprod,ENNReal.ofReal_prod_of_nonneg
    (fun k _ => integral_nonneg (normalizedBlockWeight_nonneg z))]
  apply prod_congr rfl
  intro k _
  rw [blockMeasure_eq_density,withDensity_apply _ (hS k)]
  have hk : Integrable (normalizedBlockWeight z) (ν k) := by
    apply Integrable.of_bound (continuous_normalizedBlockWeight z).measurable.aestronglyMeasurable C
    exact ae_of_all _ fun b => by
      rw [Real.norm_of_nonneg (normalizedBlockWeight_nonneg z b)]
      exact normalizedBlockWeight_bound z b
  exact ofReal_integral_eq_lintegral_ofReal hk (ae_of_all _ (normalizedBlockWeight_nonneg z))

noncomputable def chainRawFactor (r : ℕ) (u v : Sphere) (t : Fin r → BlockConfig z) : ℝ :=
  (∏ k, blockWeight z (t k))*chainBonds z u v r t

/-- Changing from the product of uniform-site blocks to the
normalized transfer blocks contributes exactly one positive
block mass for each block. -/
theorem chainRawFactor_integral (r : ℕ) (u v : Sphere) :
    (∫ t, chainRawFactor z r u v t ∂rawChainMeasure z r) =
      blockMass z^r*(1+(actualPortLaw z).coeff^r*dot (direction u) (direction v)) := by
  rw [← explicit_chain_weight]
  let f (t : Fin r → BlockConfig z) :=
    ENNReal.ofReal (∏ k : Fin r, normalizedBlockWeight z (t k))
  have hf : Measurable f := (continuous_finset_prod _ (fun k _ =>
    (continuous_normalizedBlockWeight z).comp (continuous_apply k))).measurable.ennreal_ofReal
  have h := integral_withDensity_eq_integral_toReal_smul (μ:=rawChainMeasure z r) hf
    (ae_of_all _ fun x => (ENNReal.ofReal_lt_top : f x < ∞)) (chainBonds z u v r)
  have hInt : (∫ t, chainBonds z u v r t ∂chainMeasure z r) =
      ∫ t, chainRawFactor z r u v t / blockMass z^r ∂rawChainMeasure z r := by
    rw [chainMeasure_eq_density]
    change (∫ t, chainBonds z u v r t ∂(rawChainMeasure z r).withDensity f) = _
    rw [h]
    apply integral_congr_ae
    refine ae_of_all _ (fun t => ?_)
    dsimp only [f]
    rw [ENNReal.toReal_ofReal (prod_nonneg (fun k _ => normalizedBlockWeight_nonneg z (t k))),
      smul_eq_mul]
    simp only [normalizedBlockWeight,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
      chainRawFactor,div_mul_eq_mul_div]
  rw [hInt]
  have hcancel : blockMass z^r ≠ 0 := (pow_pos (blockMass_pos z) _).ne'
  simp_rw [div_eq_mul_inv,integral_mul_const]
  field_simp

#print axioms chainMeasure_eq_density
#print axioms chainRawFactor_integral

end AKLT
