import NT.DynamicalSystems.BasinCrisis.FullPlaqueCut

namespace BasinCrisis

open Set Function MeasureTheory
open scoped ENNReal

noncomputable section

/-- The exact pushed probability is the sum of the complete
pieces weighted by their *input* lengths, plus the original
probability on the two end fragments. This holds for any
measurable record of the orbit, including its full finite past. -/
theorem pushforward_complete_piece_decomposition_on {X : Type*} [MeasurableSpace X]
    (f : ℝ→ℝ) (hf : Differentiable ℝ f) {R : ℝ} (hR : 1≤R)
    (hD : ∀ t, R≤deriv f t) (W : SeedInterval) (hWide : 2≤f W.right-f W.left)
    (record : ℝ→X) (hRecord : Measurable record) :
    ∃ a b : ℝ, ∃ inv : ℝ→ℝ,
      W.left≤a ∧ a<b ∧ b≤W.right ∧ f a=(⌈f W.left⌉:ℤ) ∧ f b=(⌊f W.right⌋:ℤ) ∧
      (∀ t, f (inv t)=t) ∧
      ∃ p : ↥(completePlaqueIndices f W : Set ℤ) → ProbabilityMeasure ℝ,
      (∀ j, (p j : Measure ℝ)=
        (ENNReal.ofReal (inv ((j.val:ℝ)+1)-inv (j.val:ℝ)))⁻¹ •
          (volume : Measure ℝ).restrict (Ioc (inv (j.val:ℝ)) (inv ((j.val:ℝ)+1)))) ∧
      (((volume : Measure ℝ).restrict (Ioc W.left W.right)).map record =
        Measure.sum (fun j : (completePlaqueIndices f W : Set ℤ) =>
          ENNReal.ofReal (inv ((j.val:ℝ)+1)-inv (j.val:ℝ)) • ((p j : Measure ℝ).map record)) +
          ((volume : Measure ℝ).restrict (Ioc W.left W.right \ Ioc a b)).map record) ∧
      (((volume : Measure ℝ).restrict (Ioc W.left W.right \ Ioc a b)).map record) univ ≤ ENNReal.ofReal (2/R) := by
  obtain ⟨a,b,inv,ha,hab,hb,hA,hB,hInv,hEach,hSplit,hDis,hRemainder⟩ :=
    complete_plaque_cut_on f hf hR hD W hWide
  let J := (completePlaqueIndices f W : Set ℤ)
  let P (j : ℤ) := Ioc (inv (j:ℝ)) (inv ((j:ℝ)+1))
  let w (j : ℤ) := ENNReal.ofReal (inv ((j:ℝ)+1)-inv (j:ℝ))
  have hW (j : J) : w j≠0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hEach j j.property).2.1)).ne'
  have hW' (j : J) : w j≠∞ := ENNReal.ofReal_ne_top
  let p (j : J) : ProbabilityMeasure ℝ :=
    ⟨(w j)⁻¹ • (volume : Measure ℝ).restrict (P j),⟨by
      rw [Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul]
      rw [show volume (P j) = w j from Real.volume_Ioc]
      exact ENNReal.inv_mul_cancel (hW j) (hW' j)⟩⟩
  have hEq (j : J) : (p j : Measure ℝ).map record =
    (w j)⁻¹ • (((volume : Measure ℝ).restrict (P j)).map record) :=
      Measure.map_smul _ _ _
  have hM : (volume : Measure ℝ).restrict (Ioc a b) =
      Measure.sum fun j : J => (volume : Measure ℝ).restrict (P j) := by
    rw [hSplit]
    exact Measure.restrict_biUnion_finset hDis (fun _ => measurableSet_Ioc)
  refine ⟨a,b,inv,ha,hab,hb,hA,hB,hInv,p,fun _ => rfl,?_,?_⟩
  · have hInc : Ioc a b⊆Ioc W.left W.right :=
      fun _ hx => ⟨ha.trans_lt hx.1,hx.2.trans hb⟩
    have hD := Measure.restrict_inter_add_diff (μ:=(volume : Measure ℝ)) (Ioc W.left W.right)
      (measurableSet_Ioc (a:=a) (b:=b))
    rw [inter_eq_right.mpr hInc] at hD
    rw [←hD,Measure.map_add _ _ hRecord,hM,Measure.map_sum hRecord.aemeasurable]
    congr 1
    congr 1
    funext j
    rw [hEq,smul_smul,ENNReal.mul_inv_cancel (hW j) (hW' j),one_smul]
  · rw [Measure.map_apply hRecord MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hRemainder

theorem pushforward_complete_piece_decomposition {X : Type*} [MeasurableSpace X]
    (f : ℝ→ℝ) (hf : Differentiable ℝ f) {R : ℝ} (hR : 1≤R)
    (hD : ∀ t, R≤deriv f t) (hWide : 2≤f 1-f 0)
    (record : ℝ→X) (hRecord : Measurable record) :
    ∃ a b : ℝ, ∃ inv : ℝ→ℝ,
      0≤a ∧ a<b ∧ b≤1 ∧ (∀ t, f (inv t)=t) ∧
      ∃ p : ↥(completePlaqueIndices f : Set ℤ) → ProbabilityMeasure ℝ,
      (∀ j, (p j : Measure ℝ)=
        (ENNReal.ofReal (inv ((j.val:ℝ)+1)-inv (j.val:ℝ)))⁻¹ •
          (volume : Measure ℝ).restrict (Ioc (inv (j.val:ℝ)) (inv ((j.val:ℝ)+1)))) ∧
      (((volume : Measure ℝ).restrict (Ioc 0 1)).map record =
        Measure.sum (fun j : (completePlaqueIndices f : Set ℤ) =>
          ENNReal.ofReal (inv ((j.val:ℝ)+1)-inv (j.val:ℝ)) • ((p j : Measure ℝ).map record)) +
          ((volume : Measure ℝ).restrict (Ioc 0 1 \ Ioc a b)).map record) ∧
      (((volume : Measure ℝ).restrict (Ioc 0 1 \ Ioc a b)).map record) univ ≤ ENNReal.ofReal (2/R) := by
  obtain ⟨a,b,inv,ha,hab,hb,_,_,hInv,hRest⟩ :=
    pushforward_complete_piece_decomposition_on f hf hR hD SeedInterval.unit hWide record hRecord
  exact ⟨a,b,inv,ha,hab,hb,hInv,hRest⟩

#print axioms pushforward_complete_piece_decomposition_on
#print axioms pushforward_complete_piece_decomposition

end
end BasinCrisis
