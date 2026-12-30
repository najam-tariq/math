module

public import Bridge.Projective
public import Witness.QuadModel
public import CFSG.ClassicalGroups.Orthogonal.Matrix

public section
namespace HS.Classified
open CFSG.Open Matrix HS.AlmostSimple.Quadratic
open scoped commutatorElement
open CFSG.ClassicalGroups.Orthogonal (toLinEquiv toLinEquiv_apply)

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {ι K E : Type} [Field K] [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module K E]

variable (b : (ι → K) ≃ₗ[K] E) (L : QuadraticForm K E) (Q : (ι → K) → K)
    (hb : ∀ v, L (b v) = Q v)

def inBasis := (toLinEquiv ι K).trans b.autCongr

theorem move_inBasis (g : GL ι K) (v : ι → K) :
    inBasis b g (b v) = b ((g : Matrix ι ι K) *ᵥ v) := by
  rw [inBasis,MulEquiv.trans_apply,LinearEquiv.autCongr_apply_apply,b.symm_apply_apply,toLinEquiv_apply]

include hb in
theorem orth_inBasis :
    (CFSG.MatrixModel.isometryCore Q).map (inBasis b).toMonoidHom = orth L := by
  have he : CFSG.MatrixModel.isometryCore Q = (orth L).comap (inBasis b).toMonoidHom := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      intro g hg v
      obtain ⟨u,rfl⟩ := b.surjective v
      change L (inBasis b g (b u)) = L (b u)
      rw [move_inBasis,hb,hb]
      exact hg u
    · intro g hg
      apply Subgroup.subset_closure
      intro v
      have h : L (inBasis b g (b v)) = L (b v) := hg (b v)
      rwa [move_inBasis,hb,hb] at h
  rw [he]
  exact Subgroup.map_comap_eq_self_of_surjective (inBasis b).surjective _

include hb in
def omegaEquiv : StatedOmega Q ≃* commutator (orth L) :=
  let u := (commutator (orth L)).equivMapOfInjective (orth L).subtype (orth L).subtype_injective
  ((inBasis b).subgroupMap (StatedOmega Q)).trans
    ((MulEquiv.subgroupCongr (by
      change (⁅CFSG.MatrixModel.isometryCore Q, CFSG.MatrixModel.isometryCore Q⁆).map
        (inBasis b).toMonoidHom = _
      rw [Subgroup.map_commutator,orth_inBasis b L Q hb,map_commutator_eq,Subgroup.range_subtype])).trans u.symm)

include hb in
theorem orth_link {S : Type} [Group S] [IsSimpleGroup S] (hn : ∃ a b : S, ¬Commute a b)
    (e : S ≃* StatedProj (StatedOmega Q)) :
    Nonempty (S ≃* project (orth L)) :=
  stated_proj hn e (omegaEquiv b L Q hb)

#print axioms orth_inBasis
#print axioms omegaEquiv
#print axioms orth_link
end
end HS.Classified
