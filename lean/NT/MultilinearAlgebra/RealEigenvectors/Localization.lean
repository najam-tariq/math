import NT.MultilinearAlgebra.RealEigenvectors.Fermat

open Set

namespace Qi

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The local uniqueness argument required after interpolating the gradient
at the archived critical points. A derivative that is uniformly close
to an invertible linear model makes the gradient injective on the patch.
Only a lower bound on the linear model is needed. -/
theorem injective_on_convex_of_derivative_close {s : Set E} (hs : Convex ℝ s)
    {g : E → F} {dg : E → E →L[ℝ] F} (A : E →L[ℝ] F)
    {ε σ : ℝ} (hε : ε < σ)
    (hA : ∀ u : E, σ * ‖u‖ ≤ ‖A u‖)
    (hg : ∀ x ∈ s, HasFDerivWithinAt g (dg x) s x)
    (hb : ∀ x ∈ s, ‖dg x-A‖ ≤ ε) : Set.InjOn g s := by
  intro x hx y hy he
  let error (u : E) := g u-A u
  have hdiff (u : E) (hu : u∈s) : HasFDerivWithinAt error (dg u-A) s u :=
    (hg u hu).sub A.hasFDerivAt.hasFDerivWithinAt
  have hm := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hb hx hy
  have he' : error y-error x = -A (y-x) := by
    dsimp [error]
    rw [map_sub,he]
    abel
  rw [he',norm_neg] at hm
  have hle := (hA (y-x)).trans hm
  by_contra hxy
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hε hpos)) hle

/-- If every small patch contains its imposed zero and there are no zeros
away from the patches, the imposed zeros are the complete zero set. The
second premise uses the lower gradient bound off the critical neighborhoods. -/
theorem zeros_from_localization {ι : Type*} {g reference : E → F}
    (center : ι → E) (patch : ι → Set E)
    (hc : ∀ i, center i ∈ patch i) (hz : ∀ i, g (center i)=0)
    (hi : ∀ i, Set.InjOn g (patch i))
    (hout : ∀ x, (∀ i, x ∉ patch i) → ‖g x-reference x‖ < ‖reference x‖) :
    ∀ x, g x=0 ↔ ∃ i, x=center i := by
  intro x
  constructor
  · intro hx
    by_cases h : ∃ i, x∈patch i
    · obtain ⟨i,hi'⟩ := h
      exact ⟨i,hi i hi' (hc i) (hx.trans (hz i).symm)⟩
    · have hn := hout x (fun i hi' => h ⟨i,hi'⟩)
      rw [hx,zero_sub,norm_neg] at hn
      exact (lt_irrefl _ hn).elim
  · rintro ⟨i,rfl⟩
    exact hz i

end

#print axioms injective_on_convex_of_derivative_close
#print axioms zeros_from_localization

end Qi
