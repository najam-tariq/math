import NT.MathematicalPhysics.Aklt.BlockLaw
import Mathlib.MeasureTheory.Integral.Prod

namespace AKLT

open MeasureTheory Filter
open scoped BigOperators

variable (z : ℕ) [NeZero z]

theorem continuous_bond : Continuous (fun p : Sphere × Sphere => bond p.1 p.2) := by
  unfold bond dot
  apply continuous_const.add
  apply continuous_finset_sum
  intro i _
  exact ((continuous_direction i).comp continuous_fst).mul
    ((continuous_direction i).comp continuous_snd)

/-- Literal product of the edge factors connecting the ports along
one coarse bond. Internal bonds are already in each block measure. -/
noncomputable def chainBonds (u v : Sphere) : (r : ℕ) → (Fin r → BlockConfig z) → ℝ
  | 0, _ => bond u v
  | r+1, t =>
    chainBonds u (t (Fin.last r) (false,0)) r (fun i => t i.castSucc) *
      bond (t (Fin.last r) (true,0)) v

theorem chainBonds_bounds (r : ℕ) (u v : Sphere) (t : Fin r → BlockConfig z) :
    0≤chainBonds z u v r t ∧ chainBonds z u v r t≤(2:ℝ)^(r+1) := by
  induction r generalizing v with
  | zero => exact ⟨bond_nonneg _ _,by simpa [chainBonds] using bond_le_two u v⟩
  | succ r ih =>
    have h := ih (t (Fin.last r) (false,0)) (fun i => t i.castSucc)
    exact ⟨mul_nonneg h.1 (bond_nonneg _ _),
      (mul_le_mul h.2 (bond_le_two _ _) (bond_nonneg _ _) (by positivity)).trans_eq
        ((pow_succ (2:ℝ) (r+1)).symm)⟩

theorem continuous_chainBonds (r : ℕ) :
    Continuous (fun p : (Sphere×Sphere) × (Fin r → BlockConfig z) =>
      chainBonds z p.1.1 p.1.2 r p.2) := by
  induction r with
  | zero => exact continuous_bond.comp continuous_fst
  | succ r ih =>
    have hL : Continuous (fun p : (Sphere×Sphere) × (Fin (r+1) → BlockConfig z) =>
        p.2 (Fin.last r) (false,0)) :=
      (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)
    have hR : Continuous (fun p : (Sphere×Sphere) × (Fin (r+1) → BlockConfig z) =>
        p.2 (Fin.last r) (true,0)) :=
      (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)
    have hpre : Continuous (fun p : (Sphere×Sphere) × (Fin (r+1) → BlockConfig z) =>
        fun i : Fin r => p.2 i.castSucc) :=
      continuous_pi fun i => (continuous_apply _).comp continuous_snd
    exact (ih.comp (((continuous_fst.comp continuous_fst).prodMk hL).prodMk hpre)).mul
      (continuous_bond.comp (hR.prodMk (continuous_snd.comp continuous_fst)))

noncomputable def chainMeasure (r : ℕ) : Measure (Fin r → BlockConfig z) :=
  Measure.pi (fun _ : Fin r => blockMeasure z)

instance chainMeasure_probability (r : ℕ) : IsProbabilityMeasure (chainMeasure z r) := by
  unfold chainMeasure
  infer_instance

/-- Fubini identifies the literal finite product integral of the chain
with the recursively integrated kernel. -/
theorem chain_product_integral (r : ℕ) (u v : Sphere) :
    (∫ t, chainBonds z u v r t ∂chainMeasure z r) =
      (actualPortLaw z).chainKernel (direction u) r (direction v) := by
  induction r generalizing v with
  | zero => simp [chainBonds,PortLaw.chainKernel,bond]
  | succ r ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => BlockConfig z) (Fin.last r)
    let F : BlockConfig z × (Fin r → BlockConfig z) → ℝ := fun p =>
      chainBonds z u (p.1 (false,0)) r p.2 * bond (p.1 (true,0)) v
    have he : MeasurePreserving e (chainMeasure z (r+1)) ((blockMeasure z).prod (chainMeasure z r)) :=
      measurePreserving_piFinSuccAbove _ (Fin.last r)
    have hF : Continuous F := by
      apply Continuous.mul
      · have hL : Continuous (fun p : BlockConfig z × (Fin r → BlockConfig z) =>
            p.1 (false,0)) := (continuous_apply _).comp continuous_fst
        exact (continuous_chainBonds z r).comp
          ((continuous_const.prodMk hL).prodMk continuous_snd)
      · have hR : Continuous (fun p : BlockConfig z × (Fin r → BlockConfig z) =>
            p.1 (true,0)) := (continuous_apply _).comp continuous_fst
        exact continuous_bond.comp (hR.prodMk continuous_const)
    have hFint : Integrable F ((blockMeasure z).prod (chainMeasure z r)) := by
      refine Integrable.of_bound hF.measurable.aestronglyMeasurable (2^(r+2)) ?_
      exact Eventually.of_forall (fun p => by
        have h := chainBonds_bounds z r u (p.1 (false,0)) p.2
        change ‖chainBonds z u (p.1 (false,0)) r p.2 * bond (p.1 (true,0)) v‖ ≤ _
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h.1 (bond_nonneg _ _))]
        exact (mul_le_mul h.2 (bond_le_two _ _) (bond_nonneg _ _) (by positivity)).trans_eq
          ((pow_succ (2:ℝ) (r+1)).symm))
    calc
      _ = ∫ t, F (e t) ∂chainMeasure z (r+1) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by
          have hinit : (fun i : Fin r => t i.castSucc) = Fin.init t := rfl
          simp [chainBonds,F,e,MeasurableEquiv.piFinSuccAbove,hinit]
      _ = ∫ p, F p ∂(blockMeasure z).prod (chainMeasure z r) := he.integral_comp' F
      _ = ∫ a, ∫ b, F (a,b) ∂chainMeasure z r ∂blockMeasure z := integral_prod F hFint
      _ = _ := by
        rw [PortLaw.chainKernel]
        apply integral_congr_ae
        exact Eventually.of_forall fun a => by
          dsimp [F]
          rw [integral_mul_const,ih]
          rfl

theorem explicit_chain_weight (r : ℕ) (u v : Sphere) :
    (∫ t, chainBonds z u v r t ∂chainMeasure z r) =
      1+(actualPortLaw z).coeff^r*dot (direction u) (direction v) := by
  rw [chain_product_integral]
  exact (actual_chain z r u v).1

#print axioms explicit_chain_weight

end AKLT
