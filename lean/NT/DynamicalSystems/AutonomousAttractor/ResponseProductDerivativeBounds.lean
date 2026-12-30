import NT.DynamicalSystems.AutonomousAttractor.ResponseProductSmoothAction

namespace AutonomousStrange.BaseProjective

open Filter Function Set
open scoped Topology
noncomputable section

open ResponseTriangular

theorem fderiv_translation_invariant {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E→F} (hf : Differentiable ℝ f) (a : E) (b : F)
    (he : ∀ x, f (x+a)=f x+b) (x : E) :
    fderiv ℝ f (x+a)=fderiv ℝ f x := by
  have h₁ := (hf (x+a)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)
  rw [ContinuousLinearMap.comp_id] at h₁
  have h₂ := (hf x).hasFDerivAt.add_const b
  have hEq : (fun y => f y+b) = (fun y => f (y+a)) := funext fun y => (he y).symm
  rw [hEq] at h₂
  exact h₁.unique h₂

theorem phaseCoordinates_deck (Q : ℕ→ℕ) (c : ℝ) {B : ℝ} (hB : 0≤B)
    (hPulse : ∀ s, sectionPulse s≤B) (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹)
    (w : VT) (d : V) (hd : SectionDeck d) :
    phaseCoordinates Q c hB hPulse hR (w+(d,(0:ℝ))) =
      phaseCoordinates Q c hB hPulse hR w+(d,(0:ℝ)) := by
  have hr : cosineRoof Q c (w.1.1.2+d.1.2)=cosineRoof Q c w.1.1.2 := by
    rw [← circleRoof_coe,circle_add_deck w.1.1.2 hd.phi,circleRoof_coe]
  have he : passageTimeHomeomorph hB hPulse (hR (w.1.1.2+d.1.2)) =
      passageTimeHomeomorph hB hPulse (hR w.1.1.2) := by
    ext t
    change passageTime (cosineRoof Q c (w.1.1.2+d.1.2)) t=passageTime (cosineRoof Q c w.1.1.2) t
    rw [hr]
  apply Prod.ext
  · rfl
  · change (passageTimeHomeomorph hB hPulse (hR (w.1.1.2+d.1.2))).symm (w.2+0)=
      (passageTimeHomeomorph hB hPulse (hR w.1.1.2)).symm w.2+0
    rw [he,add_zero,add_zero]

theorem signedRoofToProduct_deck (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (w : VT) (d : V) (hd : SectionDeck d) :
    signedRoofToProduct p β i Q c hB hPulse hR (w+(d,(0:ℝ))) =
      signedRoofToProduct p β i Q c hB hPulse hR w+((0:ℝ),d) := by
  unfold signedRoofToProduct
  rw [phaseCoordinates_deck Q c hB hPulse hR w d hd]
  change passageLift p β i ((phaseCoordinates Q c hB hPulse hR w).2+0,w.1+d) = _
  exact passageLift_deck p β i ((phaseCoordinates Q c hB hPulse hR w).2,w.1) d hd

def reducedAngleDeck (v : V) : V :=
  ((-(⌊v.1.1⌋:ℝ),-(⌊v.1.2⌋:ℝ)),(-(⌊v.2.1⌋:ℝ),0))

theorem reducedAngleDeck_isDeck (v : V) : SectionDeck (reducedAngleDeck v) := by
  constructor
  · simp only [reducedAngleDeck,AddCircle.coe_neg,BaseSine.coe_int_circle,neg_zero]
  · simp only [reducedAngleDeck,AddCircle.coe_neg,BaseSine.coe_int_circle,neg_zero]
  · simp only [reducedAngleDeck,AddCircle.coe_neg,BaseSine.coe_int_circle,neg_zero]
  · rfl

def compactSignedBox (U : ℝ) : Set VT :=
  (((Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (-U) U)) ×ˢ Icc (0:ℝ) (3/2))

theorem compactSignedBox_isCompact (U : ℝ) : IsCompact (compactSignedBox U) :=
  ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc

theorem signedBox_mem_after_reduction (w : VT) (U : ℝ) (hU : |w.1.2.2|≤U)
    (hs : w.2∈Icc (0:ℝ) (3/2)) : w+(reducedAngleDeck w.1,(0:ℝ)) ∈ compactSignedBox U := by
  have hF (x : ℝ) : x + -(⌊x⌋:ℝ)∈Icc (0:ℝ) 1 := by
    change Int.fract x∈Icc (0:ℝ) 1
    exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  refine ⟨⟨⟨hF _,hF _⟩,⟨hF _,?_⟩⟩,?_⟩
  · exact (by simpa only [reducedAngleDeck,Prod.snd_add,Prod.fst_add,add_zero] using (abs_le.mp hU))
  · simpa only [Prod.snd_add,add_zero] using hs

/-- The derivative of the suspension-to-product lift is bounded when
response and signed height are bounded, uniformly over all real angle
representatives. -/
theorem signedRoofToProduct_uniform_deriv_bound (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (U : ℝ) :
    ∃ K : ℝ, 1≤K ∧ ∀ w : VT, |w.1.2.2|≤U → w.2∈Icc (0:ℝ) (3/2) →
      ‖fderiv ℝ (signedRoofToProduct p β i Q c hB hPulse hR) w‖≤K := by
  let A := signedRoofToProduct p β i Q c hB hPulse hR
  have hA : ContDiff ℝ chartSmoothOrder A := signedRoofToProduct_contDiff p β i hQ c hB hPulse hR
  have hC : Continuous (fun w => ‖fderiv ℝ A w‖) := (hA.continuous_fderiv (by simp [chartSmoothOrder])).norm
  obtain ⟨C,hC⟩ := (compactSignedBox_isCompact U).bddAbove_image hC.continuousOn
  refine ⟨max 1 C,le_max_left _ _,fun w hu hs => ?_⟩
  let d := reducedAngleDeck w.1
  have ht : fderiv ℝ A (w+(d,(0:ℝ)))=fderiv ℝ A w :=
    fderiv_translation_invariant (hA.differentiable (by simp [chartSmoothOrder])) _ _
      (signedRoofToProduct_deck p β i Q c hB hPulse hR · d (reducedAngleDeck_isDeck w.1)) w
  rw [← ht]
  exact (hC ⟨w+(d,0),signedBox_mem_after_reduction w U hu hs,rfl⟩).trans (le_max_right _ _)

theorem sectionOrbit_response_bounded (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (v : V) (n : ℕ) :
    |(sectionOrbit p β i v n).2.2|≤|v.2.2|+(1-responseChoiceRho i)⁻¹ := by
  let ρ := responseChoiceRho i
  let U := |v.2.2|+(1-ρ)⁻¹
  have hρ₀ : 0≤ρ := (responseChoiceRho_pos i).le
  have hρ₁ : ρ<1 := responseChoiceRho_lt_one i
  have hsub : 0<1-ρ := sub_pos.mpr hρ₁
  have hInv : (1-ρ)⁻¹≤U := le_add_of_nonneg_left (abs_nonneg _)
  have hStep : ρ*U+1≤U := by
    have he := mul_le_mul_of_nonneg_left hInv hsub.le
    rw [mul_inv_cancel₀ hsub.ne'] at he
    nlinarith only [he]
  induction n with
  | zero => exact le_add_of_nonneg_right (inv_nonneg.mpr hsub.le)
  | succ n ih =>
    let q := sectionOrbit p β i v n
    have hF : |forceLift i (q.1.1,q.2.1)|≤1 :=
      responseChoiceOn_bound i Prod.fst Prod.snd
        ((q.1.1:UnitAddCircle),(q.2.1:UnitAddCircle))
    change |ρ*q.2.2+forceLift i (q.1.1,q.2.1)|≤U
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hρ₀]
    exact (add_le_add (mul_le_mul_of_nonneg_left ih hρ₀) hF).trans hStep

#print axioms signedRoofToProduct_deck
#print axioms signedRoofToProduct_uniform_deriv_bound
#print axioms sectionOrbit_response_bounded

end
end AutonomousStrange.BaseProjective
