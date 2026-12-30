import Mathlib.RepresentationTheory.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Prod

namespace PermutationPolytope

open scoped BigOperators

noncomputable section

variable {G : Type*} [Monoid G] [Fintype G]
variable {V W X Y : Type*}
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- The source's augmented affine relations, with coefficients of total
sum zero. Stating the relation by applying the operators to vectors
avoids a choice of basis. -/
def affineRelation (ρ : Representation ℝ G V) (a : G → ℝ) : Prop :=
  (∑ g, a g)=0 ∧ ∀ v : V, (∑ g, a g • ρ g v)=0

def IsAffineQuotient (ρ : Representation ℝ G V) (σ : Representation ℝ G W) : Prop :=
  ∀ a, affineRelation ρ a → affineRelation σ a

/-- Definition 2.1 with auxiliary finite-dimensional real representations
on coordinate spaces. An intertwining linear equivalence need not
preserve the summands individually. -/
def StablyEquivalent (ρ : Representation ℝ G V) (σ : Representation ℝ G W) : Prop :=
  ∃ (d e : ℕ) (r : Representation ℝ G (Fin d → ℝ)) (s : Representation ℝ G (Fin e → ℝ)),
    IsAffineQuotient ρ r ∧ IsAffineQuotient σ s ∧
    ∃ L : (V × (Fin d → ℝ)) ≃ₗ[ℝ] (W × (Fin e → ℝ)),
      ∀ (g : G) (p : V × (Fin d → ℝ)),
        L (ρ g p.1,r g p.2)=(σ g (L p).1,s g (L p).2)

private theorem fst_sum (f : G → V×W) : (∑ g, f g).1=∑ g, (f g).1 :=
  map_sum (LinearMap.fst ℝ V W) _ _

private theorem snd_sum (f : G → V×W) : (∑ g, f g).2=∑ g, (f g).2 :=
  map_sum (LinearMap.snd ℝ V W) _ _

private theorem relation_pair (ρ : Representation ℝ G V) (τ : Representation ℝ G X)
    {a : G → ℝ} (hρ : affineRelation ρ a) (hτ : affineRelation τ a) (p : V×X) :
    (∑ g, a g • (ρ g p.1,τ g p.2))=0 := by
  apply Prod.ext
  · simpa only [fst_sum,Prod.smul_fst,Prod.fst_zero] using hρ.2 p.1
  · simpa only [snd_sum,Prod.smul_snd,Prod.snd_zero] using hτ.2 p.2

private theorem intertwined_sum (ρ : Representation ℝ G V) (τ : Representation ℝ G X)
    (σ : Representation ℝ G W) (υ : Representation ℝ G Y)
    (L : (V×X) ≃ₗ[ℝ] (W×Y))
    (h : ∀ g (p : V×X), L (ρ g p.1,τ g p.2)=(σ g (L p).1,υ g (L p).2))
    (a : G → ℝ) (p : V×X) :
    L (∑ g, a g • (ρ g p.1,τ g p.2)) =
      ∑ g, a g • (σ g (L p).1,υ g (L p).2) := by
  simp only [map_sum,map_smul,h]

/-- Stable equivalence in the source forces equality of the actual
augmented real relation spaces. -/
theorem stable_affineRelation {ρ : Representation ℝ G V} {σ : Representation ℝ G W}
    (h : StablyEquivalent ρ σ) (a : G → ℝ) :
    affineRelation ρ a ↔ affineRelation σ a := by
  obtain ⟨d,e,r,s,hr,hs,L,hL⟩ := h
  constructor
  · intro ha
    refine ⟨ha.1,?_⟩
    intro w
    let p := L.symm (w,0)
    have he := intertwined_sum ρ r σ s L hL a p
    rw [relation_pair ρ r ha (hr a ha) p,map_zero] at he
    have hf := congrArg Prod.fst he.symm
    simpa only [p,L.apply_symm_apply,fst_sum,Prod.smul_fst,Prod.fst_zero] using hf
  · intro ha
    refine ⟨ha.1,?_⟩
    intro v
    let p : V × (Fin d → ℝ) := (v,0)
    have he := intertwined_sum ρ r σ s L hL a p
    rw [relation_pair σ s ha (hs a ha) (L p)] at he
    have h0 : (∑ g, a g • (ρ g p.1,r g p.2))=0 := L.injective (he.trans L.map_zero.symm)
    have hf := congrArg Prod.fst h0
    simpa only [p,fst_sum,Prod.smul_fst,Prod.fst_zero] using hf

#print axioms stable_affineRelation

end
end PermutationPolytope
