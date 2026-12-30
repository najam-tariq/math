module

public import Witness.AlternatingConjugation
public import Witness.AlternatingGeneratorFrame

@[expose] public section

namespace HS.AlmostSimple

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- In degree at least seven every automorphism of the alternating
group is conjugation by a permutation of its letters. The images of
the anchored generators determine the new anchored pair and the
images of all remaining letters. -/
theorem alternating_conjNormal_surjective (hn : 7 ≤ Fintype.card α) :
    Function.Surjective (MulAut.conjNormal : Perm α →* MulAut (alternatingGroup α)) := by
  classical
  intro e
  haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,b,hab⟩ := exists_pair_ne α
  obtain ⟨a',b',hab',hframe⟩ := alternating_generator_frame hn e hab
  let J := RemainingLetters a b
  let f (i : J) : Perm α := e (anchoredTriple hab i)
  let c (i : J) : α := f i b'
  have hcyc (i : J) : (f i).IsThreeCycle :=
    alternating_automorphism_preserves_three_cycles hn e _
      (triple_isThreeCycle hab (remaining_distinct i).1 (remaining_distinct i).2)
  have hpa (i : J) : a' ∈ (f i).support := by
    rw [mem_support]
    exact (hframe i).trans_ne hab'.symm
  have hca (i : J) : c i ≠ a' := by
    have h := (hcyc i).nodup_iff_mem_support.mpr (hpa i)
    change [a', f i a', f i (f i a')].Nodup at h
    rw [show f i a' = b' from hframe i] at h
    have hh : (a' ≠ b' ∧ a' ≠ c i) ∧ b' ≠ c i := by simpa [c] using h
    exact hh.1.2.symm
  have hcb (i : J) : c i ≠ b' := by
    intro h
    exact hab' ((f i).injective ((hframe i).trans h.symm))
  have himage (i : J) : f i = triple a' b' (c i) := by
    have h := (hcyc i).eq_swap_mul_swap_iff_mem_support.mpr (hpa i)
    change f i = triple a' (f i a') (f i (f i a')) at h
    rwa [show f i a' = b' from hframe i] at h
  have hc : Function.Injective c := by
    intro i j h
    have he : f i = f j := by rw [himage i, himage j, h]
    have ht : anchoredTriple hab i = anchoredTriple hab j := e.injective (Subtype.ext he)
    have hh := congrArg (fun u : alternatingGroup α => (u : Perm α) b) ht
    change triple a b i.1 b = triple a b j.1 b at hh
    rw [triple_apply_middle (remaining_distinct i).1 (remaining_distinct i).2,
      triple_apply_middle (remaining_distinct j).1 (remaining_distinct j).2] at hh
    exact Subtype.ext hh
  let σ₀ (x : α) : α :=
    if hx : x = a then a'
    else if hy : x = b then b'
    else c ⟨x,Finset.mem_compl.mpr (by simp [hx,hy])⟩
  have hσa : σ₀ a = a' := by simp [σ₀]
  have hσb : σ₀ b = b' := by simp [σ₀,hab.symm]
  have hσc (i : J) : σ₀ i.1 = c i := by
    simp [σ₀,(remaining_distinct i).1.symm,(remaining_distinct i).2.symm]
  have hcase (x : α) : x = a ∨ x = b ∨ ∃ j : J, x = j.1 := by
    by_cases hxa : x = a
    · exact Or.inl hxa
    by_cases hxb : x = b
    · exact Or.inr (Or.inl hxb)
    exact Or.inr (Or.inr ⟨⟨x,Finset.mem_compl.mpr (by simp [hxa,hxb])⟩,rfl⟩)
  have hσ : Function.Injective σ₀ := by
    intro x y h
    rcases hcase x with hx | hx | ⟨i,hx⟩ <;> rcases hcase y with hy | hy | ⟨j,hy⟩
    · exact hx.trans hy.symm
    · rw [hx,hy,hσa,hσb] at h
      exact (hab' h).elim
    · rw [hx,hy,hσa,hσc] at h
      exact (hca j h.symm).elim
    · rw [hx,hy,hσb,hσa] at h
      exact (hab' h.symm).elim
    · exact hx.trans hy.symm
    · rw [hx,hy,hσb,hσc] at h
      exact (hcb j h.symm).elim
    · rw [hx,hy,hσc,hσa] at h
      exact (hca i h).elim
    · rw [hx,hy,hσc,hσb] at h
      exact (hcb i h).elim
    · rw [hx,hy,hσc,hσc] at h
      exact hx.trans ((congrArg Subtype.val (hc h)).trans hy.symm)
  let σ : Perm α := Equiv.ofBijective σ₀ ⟨hσ,Finite.surjective_of_injective hσ⟩
  let E := (MulAut.conjNormal : Perm α →* MulAut (alternatingGroup α)) σ
  let H := MonoidHom.eqLocus E.toMonoidHom e.toMonoidHom
  have he (i : J) : E (anchoredTriple hab i) = e (anchoredTriple hab i) := by
    apply Subtype.ext
    change σ * triple a b i.1 * σ⁻¹ = f i
    rw [triple_conjugation,
      show σ a = a' from hσa, show σ b = b' from hσb, show σ i.1 = c i from hσc i,
      himage]
  have htop : H = ⊤ := by
    apply alternating_fixed_pair_generates hab H
    intro z haz hbz
    let i : J := ⟨z,Finset.mem_compl.mpr (by simp [haz.symm,hbz.symm])⟩
    exact he i
  refine ⟨σ,?_⟩
  apply MulEquiv.ext
  intro x
  have hx : x ∈ H := htop.symm ▸ Subgroup.mem_top x
  exact hx

noncomputable def symmetricAlternatingAutEquiv (hn : 7 ≤ Fintype.card α) :
    Perm α ≃* MulAut (alternatingGroup α) :=
  MulEquiv.ofBijective MulAut.conjNormal
    ⟨alternating_symmetric_conjugation_injective (by omega), alternating_conjNormal_surjective hn⟩

theorem alternating_outer_order_two (hn : 7 ≤ Fintype.card α) :
    Nat.card (OuterAut (alternatingGroup α)) = 2 := by
  let S := alternatingGroup α
  haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hAut : Nat.card (MulAut S) = Nat.card (Perm α) :=
    (Nat.card_congr (symmetricAlternatingAutEquiv hn).toEquiv).symm
  have hinj : Function.Injective (MulAut.conj : S →* MulAut S) := by
    intro x y he
    have h : (MulAut.conjNormal : Perm α →* MulAut S) x =
        (MulAut.conjNormal : Perm α →* MulAut S) y := by
      rwa [conjNormal_on_socle S x, conjNormal_on_socle S y]
    exact Subtype.ext (alternating_symmetric_conjugation_injective (by omega) h)
  have hInner : Nat.card (innerAut S) = Nat.card S :=
    (Nat.card_congr (Equiv.ofInjective (MulAut.conj : S →* MulAut S) hinj)).symm
  have he := Subgroup.card_eq_card_quotient_mul_card_subgroup (innerAut S)
  change Nat.card (MulAut S) = Nat.card (OuterAut S) * Nat.card (innerAut S) at he
  rw [hAut,hInner,← two_mul_nat_card_alternatingGroup] at he
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos he.symm

#print axioms alternating_conjNormal_surjective
#print axioms alternating_outer_order_two

end HS.AlmostSimple
