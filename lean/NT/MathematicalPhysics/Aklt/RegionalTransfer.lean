import NT.MathematicalPhysics.Aklt.ChainTemplateFactors

open Finset Set MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace AKLT.CoarseRegion

open FiniteTensor

variable {d : ℕ}

def curryChain (r : ℕ) (b : ChainDirections d r) (k : Layer r)
    (p : BlockSite (2*d+2)) : Sphere := b (k,p.1,p.2)

/-- Group the literal interior directions by blocks without changing
any of the independent uniform sphere factors. -/
theorem curryChain_preserving (r : ℕ) :
    MeasurePreserving (curryChain (d:=d) r)
      (sphereProduct (ChainSlots d r)) (rawChainMeasure (2*d+2) (r+1)) := by
  classical
  have hm : Measurable (curryChain (d:=d) r) :=
    measurable_pi_lambda _ (fun k => measurable_pi_lambda _ (fun p => measurable_pi_apply (k,p.1,p.2)))
  refine ⟨hm,?_⟩
  let C : Set (Set (BlockConfig (2*d+2))) :=
    Set.pi univ '' Set.pi univ (fun _ : BlockSite (2*d+2) => {s : Set Sphere | MeasurableSet s})
  change (sphereProduct (ChainSlots d r)).map (curryChain r) =
    Measure.pi (fun _ : Layer r => blockBase (2*d+2))
  refine (Measure.pi_eq_generateFrom (C:=fun _ => C)
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi (fun _ : BlockSite (2*d+2) =>
      sphereUniform.toFiniteSpanningSetsIn)) ?_).symm
  intro S hS
  choose T hT he using hS
  have hmeas (k : Layer r) (p : BlockSite (2*d+2)) : MeasurableSet (T k p) := hT k p (mem_univ _)
  have hS' (k : Layer r) : MeasurableSet (S k) := by
    rw [←he k]
    exact MeasurableSet.univ_pi (hmeas k)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS')]
  have hpre : curryChain (d:=d) r ⁻¹' (Set.univ.pi S) =
      Set.univ.pi (fun p : ChainSlots d r => T p.1 (p.2.1,p.2.2)) := by
    ext b
    simp only [Set.mem_preimage,←he,Set.mem_pi,Set.mem_univ,true_implies,curryChain]
    exact ⟨fun h p => h p.1 (p.2.1,p.2.2),fun h k p => h (k,p.1,p.2)⟩
  rw [hpre]
  simp only [←he,sphereProduct,blockBase,Measure.pi_pi,Fintype.prod_prod_type]

theorem staggerBlockConfig_preserving (U : Finset (Base d)) (r : ℕ) (c : Eligible U) :
    MeasurePreserving (staggerBlockConfig U r c)
      (sphereProduct (ChainSlots d r)) (rawChainMeasure (2*d+2) (r+1)) := by
  have hi (k : Layer r) : MeasurePreserving
      (fun b : BlockConfig (2*d+2) => fun p =>
        signSphere (regionSign U r (templateInRegion U c (Sum.inr (k,p.1,p.2)))) (b p))
      (blockBase (2*d+2)) (blockBase (2*d+2)) :=
    measurePreserving_pi _ _ (fun p => signSphere_preserving _)
  exact (measurePreserving_pi _ _ hi).comp (curryChain_preserving r)

noncomputable def chainPrefactor (d r : ℕ) : ℝ :=
  (1/2:ℝ)^(Fintype.card (ChainEdgeCode d r))*blockMass (2*d+2)^(r+1)

theorem chainPrefactor_pos (d r : ℕ) : 0 < chainPrefactor d r :=
  mul_pos (pow_pos (by norm_num) _) (pow_pos (blockMass_pos _) _)

/-- Evaluate the actual measured chain in the hub marginal. The
prefactor is independent of both hub spins and includes every
physical half-factor and the normalization of every block. -/
theorem integratedChain_transfer (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (c : Eligible U) :
    integratedChain U r h c = chainPrefactor d r*
      (1+(actualPortLaw (2*d+2)).coeff^(r+1)*
        dot (direction (staggerHubs U r h (leftHub U c)))
          (direction (staggerHubs U r h (rightHub U c)))) := by
  let u := staggerHubs U r h (leftHub U c)
  let v := staggerHubs U r h (rightHub U c)
  let q := (1/2:ℝ)^(Fintype.card (ChainEdgeCode d r))
  calc
    _ = ∫ b : ChainDirections d r,
        q*chainRawFactor (2*d+2) (r+1) u v (staggerBlockConfig U r c b)
        ∂sphereProduct (ChainSlots d r) := by
      unfold integratedChain
      exact integral_congr_ae (ae_of_all _ (chainAt_eq_rawFactor U r h c))
    _ = q*∫ b : ChainDirections d r,
        chainRawFactor (2*d+2) (r+1) u v (staggerBlockConfig U r c b)
        ∂sphereProduct (ChainSlots d r) := integral_const_mul _ _
    _ = q*∫ b, chainRawFactor (2*d+2) (r+1) u v b ∂rawChainMeasure (2*d+2) (r+1) := by
      congr 1
      have hpres := staggerBlockConfig_preserving U r c
      have hf : Continuous (chainRawFactor (2*d+2) (r+1) u v) := by
        unfold chainRawFactor
        apply Continuous.mul
        · exact continuous_finset_prod _ (fun k _ =>
            (blockWeight_continuous (2*d+2)).comp (continuous_apply k))
        · exact (continuous_chainBonds (2*d+2) (r+1)).comp
            ((continuous_const : Continuous (fun _ : Fin (r+1) → BlockConfig (2*d+2) => (u,v))).prodMk
              continuous_id)
      have hm := integral_map_of_stronglyMeasurable
        (μ:=sphereProduct (ChainSlots d r)) hpres.measurable hf.stronglyMeasurable
      rw [hpres.map_eq] at hm
      exact hm.symm
    _ = _ := by rw [chainRawFactor_integral,←mul_assoc]; rfl

#print axioms curryChain_preserving
#print axioms staggerBlockConfig_preserving
#print axioms integratedChain_transfer

end AKLT.CoarseRegion
