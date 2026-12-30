import NT.DynamicalSystems.BasinCrisis.SupportedRecurrentExpansion

namespace BasinCrisis

open Set Function MeasureTheory
noncomputable section

/-- Differentiating the exact lift equation removes its constant
output translation, including at noninteger points of the lift. -/
theorem ExactPhysicalDeck.fderiv_periodic
    {F : LiftState→LiftState} {degree : ℤ} (hD : ExactPhysicalDeck F degree)
    (hF : Differentiable ℝ F) (j k : ℤ) (p : LiftState) :
    fderiv ℝ F (p+deckTranslation j k)=fderiv ℝ F p := by
  let u := deckTranslation j k
  let v := deckTranslation (degree*j) k
  let f (x : LiftState) := x+u
  have hf : HasFDerivAt f (ContinuousLinearMap.id ℝ LiftState) p :=
    (hasFDerivAt_id p).add_const u
  have hC := (hF (f p)).hasFDerivAt.comp p hf
  have hR := (hF p).hasFDerivAt.add_const v
  have hEq : F ∘ f = fun x => F x+v := funext (hD j k)
  rw [hEq] at hC
  have hh := hC.unique hR
  simpa only [ContinuousLinearMap.comp_id] using hh

/-- A continuous deck-periodic function on a bounded height band
has one norm bound on all its horizontal and angular lifts. -/
theorem continuous_deck_periodic_bound {E : Type*} [NormedAddCommGroup E]
    {f : LiftState→E} (hf : Continuous f)
    (hDeck : ∀ j k : ℤ, ∀ p, f (p+deckTranslation j k)=f p)
    (a b : ℝ) :
    ∃ C : ℝ, 1≤C ∧ ∀ p : LiftState, p.2.2∈Icc a b → ‖f p‖≤C := by
  let S : Set LiftState := Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc a b)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 1,le_max_right _ _,fun p hp => ?_⟩
  let q : LiftState := (Int.fract p.1,Int.fract p.2.1,p.2.2)
  have hq : q∈S :=
    ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,
      ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,hp⟩⟩
  have he : q+deckTranslation ⌊p.1⌋ ⌊p.2.1⌋=p := by
    ext
    · exact Int.fract_add_floor _
    · exact Int.fract_add_floor _
    · exact add_zero _
  rw [←he,hDeck]
  exact (hB q hq).trans (le_max_left _ _)

/-- Bounds on the derivative of the inverse physical chart, evaluated
on the whole shifted lifted band, follow from the degree-one deck
laws of the two actual coordinate maps. -/
theorem inverse_coordinate_derivative_bound
    {A B : LiftState→LiftState} (hA : Continuous A) (hB : ContDiff ℝ 2 B)
    (hAD : ExactPhysicalDeck A 1) (hBD : ExactPhysicalDeck B 1) (a b : ℝ) :
    ∃ C : ℝ, 1≤C ∧ ∀ p : LiftState, p.2.2∈Icc a b → ‖fderiv ℝ B (A p)‖≤C := by
  have hBc : Continuous (fderiv ℝ B) := hB.continuous_fderiv (by norm_num)
  refine continuous_deck_periodic_bound (hBc.comp hA) (fun j k p => ?_) a b
  change fderiv ℝ B (A (p+deckTranslation j k))=fderiv ℝ B (A p)
  rw [hAD j k p,one_mul]
  exact hBD.fderiv_periodic (hB.differentiable (by norm_num)) j k (A p)

/-- Expansion through the actual lifted coordinate change.
The bound is for a single initial physical tangent, evaluated under
the derivative of every iterate of the original unnormalized map. -/
theorem iterate_tangent_expansion_through_coordinates
    {F G A B : LiftState→LiftState} {S : Set LiftState} {p v : LiftState} {Λ C : ℝ}
    (_hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (hA : Differentiable ℝ A)
    (hB : Differentiable ℝ B) (hLeft : LeftInverse B A) (hConj : Semiconj A F G)
    (hInv : MapsTo F S S) (hp : p∈S)
    (hBound : ∀ q∈S, ‖fderiv ℝ B (A q)‖≤C)
    (hExp : ∀ n : ℕ, Λ^n≤‖fderiv ℝ (F^[n]) p v‖) :
    ∀ n : ℕ, Λ^n≤C*‖fderiv ℝ (G^[n]) (A p) (fderiv ℝ A p v)‖ := by
  intro n
  have he : B ∘ (G^[n]) ∘ A = F^[n] := by
    funext q
    change B ((G^[n]) (A q))=(F^[n]) q
    rw [←hConj.iterate_right n q,hLeft]
  have hDer := fderiv_comp p (hB ((G^[n]) (A p))) (((hG.iterate n).comp hA) p)
  rw [he, fderiv_comp p ((hG.iterate n) (A p)) (hA p)] at hDer
  have hV := congrArg (fun f : LiftState →L[ℝ] LiftState => f v) hDer
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply] at hV
  rw [←hConj.iterate_right n p] at hV
  have he := hExp n
  rw [hV] at he
  let q := (fderiv ℝ (G^[n]) (A p)) ((fderiv ℝ A p) v)
  exact he.trans (((fderiv ℝ B (A ((F^[n]) p))).le_opNorm q).trans
    (mul_le_mul_of_nonneg_right (hBound _ (hInv.iterate n hp)) (norm_nonneg _)))

#print axioms ExactPhysicalDeck.fderiv_periodic
#print axioms inverse_coordinate_derivative_bound
#print axioms iterate_tangent_expansion_through_coordinates

end
end BasinCrisis
