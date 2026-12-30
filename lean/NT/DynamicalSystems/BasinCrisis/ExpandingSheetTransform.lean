import NT.DynamicalSystems.BasinCrisis.ExpandingSheetRoot

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology BoundedContinuousFunction NNReal BasinCrisis

noncomputable section

private theorem bounded_small_sheets_closed {Z : Type*} [MetricSpace Z] (a w τ : ℝ) :
    IsClosed {g : Z→ᵇ ℝ | SmallSheet g a w τ} := by
  have hA (z : Z) : IsClosed {g : Z→ᵇ ℝ | |g z-a| ≤ w} :=
    isClosed_le ((continuous_eval_const z).sub continuous_const).abs continuous_const
  have hB (z z' : Z) : IsClosed {g : Z→ᵇ ℝ | |g z-g z'| ≤ τ*dist z z'} :=
    isClosed_le ((continuous_eval_const z).sub (continuous_eval_const z')).abs continuous_const
  rw [show {g : Z→ᵇ ℝ | SmallSheet g a w τ} =
    (⋂ z : Z, {g : Z→ᵇ ℝ | |g z-a| ≤ w}) ∩
      ⋂ z : Z, ⋂ z' : Z, {g : Z→ᵇ ℝ | |g z-g z'| ≤ τ*dist z z'} by
    ext g
    simp only [SmallSheet,mem_setOf_eq,mem_inter_iff,mem_iInter]]
  exact (isClosed_iInter hA).inter (isClosed_iInter fun z => isClosed_iInter (hB z))

set_option maxHeartbeats 1600000 in
/-- The inverse graph transform fixes a small Lipschitz
sheet over the whole center domain. Horizontal expansion
dominates both center and horizontal feedback. -/
theorem ExpandingSheetBounds.invariant_sheet {Z : Type*} [MetricSpace Z]
    {X : ℝ→Z→ℝ} {Y : ℝ→Z→Z} {Λ A B a w τ k e : ℝ}
    (h : ExpandingSheetBounds X Y Λ A B) (hB : 0 ≤ B)
    (hRoom : 8*(B+1) ≤ Λ) (hA : A ≤ τ) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (hW : 0<w) (he : e ≤ w) (hAt : ∀ z, |X a z-k-a| ≤ e) :
    ∃ g : Z→ᵇ ℝ, SmallSheet g a w τ ∧
      (∀ z, |g z-a| ≤ (e+w)/(Λ-τ*B)) ∧
      ∀ z, sheetResidual X Y k g z (g z)=0 := by
  let P := Λ-τ*B
  have hpB : B+1 ≤ P := by
    have hh := mul_le_mul_of_nonneg_right hτ' hB
    dsimp [P]
    linarith only [hh,hB,hRoom]
  have hp₂ : 2<P := by
    have hh := mul_le_mul_of_nonneg_right hτ' hB
    dsimp [P]
    linarith only [hh,hB,hRoom]
  have hp : 0<P := by linarith only [hp₂]
  have hMargin : e+w<P*w := by
    have hh := mul_lt_mul_of_pos_right hp₂ hW
    linarith only [hh,he]
  have hSlope : (A+τ*B)/P ≤ τ := by
    apply (div_le_iff₀ hp).mpr
    have hh := mul_le_mul_of_nonneg_left hpB hτ
    linarith only [hh,hA]
  let G := {g : Z→ᵇ ℝ | SmallSheet g a w τ}
  have hG : IsClosed G := bounded_small_sheets_closed a w τ
  have hMake (g : G) : ∃ q : Z→ᵇ ℝ, q∈G ∧
      (∀ z, |q z-a| ≤ (e+w)/P) ∧ ∀ z, sheetResidual X Y k g.val z (q z)=0 := by
    obtain ⟨q,hq,hRoot,hLip⟩ := h.inverse_sheet hB g.property hτ hW hp hMargin hAt
    have hL : LipschitzWith (Real.toNNReal τ) q := LipschitzWith.of_dist_le_mul fun z z' => by
      rw [Real.dist_eq,Real.coe_toNNReal _ hτ]
      exact (hLip z z').trans (mul_le_mul_of_nonneg_right hSlope dist_nonneg)
    have hQ (z : Z) : |q z-a| ≤ w := (hq z).trans ((div_le_iff₀ hp).mpr (by
      rw [mul_comm]; exact hMargin.le))
    have hBnd (z : Z) : ‖q z‖ ≤ w+|a| := by
      rw [Real.norm_eq_abs,show q z=(q z-a)+a by ring]
      exact (abs_add_le _ _).trans (add_le_add (hQ z) le_rfl)
    let bq : Z→ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup q hL.continuous (w+|a|) hBnd
    exact ⟨bq,⟨hQ,fun z z' => (hLip z z').trans (mul_le_mul_of_nonneg_right hSlope dist_nonneg)⟩,hq,hRoot⟩
  choose q hq hClose hRoot using hMake
  let T (g : G) : G := ⟨q g,hq g⟩
  have hK : ContractingWith (1/2:ℝ≥0) T := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun g g' => ?_⟩
    change dist (q g) (q g') ≤ ((1/2:ℝ≥0):ℝ)*dist g.val g'.val
    apply (BoundedContinuousFunction.dist_le (by positivity)).2
    intro z
    rw [Real.dist_eq]
    have hs (z : Z) : |g.val z-g'.val z| ≤ dist g.val g'.val := by
      simpa only [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist z
        (f:=g.val) (g:=g'.val)
    have hh := h.inverse_sheet_sup g.property hτ hp (hRoot g) (hRoot g') hs z
    apply hh.trans
    have hP' : 1/P ≤ (1/2:ℝ) := by
      apply (div_le_iff₀ hp).mpr
      linarith only [hp₂]
    have ht := mul_le_mul_of_nonneg_right hP' (dist_nonneg (x:=g.val) (y:=g'.val))
    change dist g.val g'.val/P ≤ (1/2:ℝ)*dist g.val g'.val
    simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one] using ht
  letI : CompleteSpace G := hG.isComplete.completeSpace_coe
  let g₀ : G := ⟨BoundedContinuousFunction.const _ a,by
    refine ⟨fun z => ?_,fun z z' => ?_⟩
    · change |a-a| ≤ w
      simpa only [sub_self,abs_zero] using hW.le
    · change |a-a| ≤ τ*dist z z'
      simpa only [sub_self,abs_zero] using mul_nonneg hτ dist_nonneg⟩
  obtain ⟨g,hg,_⟩ := hK.exists_fixedPoint g₀ (edist_ne_top _ _)
  have heq : q g=g.val := congrArg Subtype.val hg
  refine ⟨g.val,g.property,?_,?_⟩
  · rw [←heq]
    exact hClose g
  · intro z
    exact (congrArg (fun f : Z→ᵇ ℝ => sheetResidual X Y k g.val z (f z)) heq).symm.trans (hRoot g z)

#print axioms ExpandingSheetBounds.invariant_sheet

end
end BasinCrisis
