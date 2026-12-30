module

public import Bridge.Projective
public import Witness.UnitCanonical

public section
namespace HS.Classified
open CFSG.Open Matrix HS.AlmostSimple.Hermitian
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [Finite K] {q n : ℕ}

section
variable [StarRing K]

def unitGL (n : ℕ) (K : Type) [Field K] [StarRing K] : SU K n →* GL (Fin n) K where
  toFun x := Matrix.SpecialLinearGroup.toGL ⟨x.val, x.property.2⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

omit [Finite K] in
theorem unitGL_injective : Function.Injective (unitGL n K) := by
  intro x y h
  exact Subtype.ext (congrArg Units.val h)

omit [Finite K] in
theorem unitGL_range (hc : ∀ x : K, star x = x^q) : (unitGL n K).range = StatedSU n q K := by
  have hstar (x : Matrix (Fin n) (Fin n) K) : star x = (x.map (· ^ q))ᵀ := by
    ext i j
    exact hc _
  unfold StatedSU
  apply le_antisymm
  · rintro x ⟨g,rfl⟩
    apply Subgroup.subset_closure
    refine ⟨g.property.2,?_⟩
    have h := Matrix.mem_unitaryGroup_iff'.mp g.property.1
    rw [hstar] at h
    exact h
  · apply (Subgroup.closure_le _).mpr
    rintro x ⟨hdet,h⟩
    refine ⟨⟨x.val, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_,hdet⟩⟩,Units.ext rfl⟩
    exact Matrix.mem_unitaryGroup_iff'.mpr (by rw [hstar]; exact h)
end

theorem su {S : Type} [Group S] [IsSimpleGroup S] (hn : ∃ a b : S, ¬Commute a b)
    (hk : Nat.card K=q^2) (e : S ≃* StatedProj (StatedSU n q K)) :
    letI := quadraticStar hk
    Nonempty (S ≃* PSU K n) := by
  letI := quadraticStar hk
  have hu : (unitGL n K).range = StatedSU n q K := unitGL_range (fun _ => rfl)
  let u : SU K n ≃* StatedSU n q K :=
    (MonoidHom.ofInjective unitGL_injective).trans (MulEquiv.subgroupCongr hu)
  exact stated_proj hn e u.symm

#print axioms unitGL_range
#print axioms su
end HS.Classified
