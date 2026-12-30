import NT.DynamicalSystems.BasinCrisis.SmoothExpandingSheetRoot
import NT.DynamicalSystems.BasinCrisis.InvariantSheetBoundedOrbit

namespace BasinCrisis

open Set Filter Function
open scoped Topology BoundedContinuousFunction

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The exact inverse roots form smooth iterates. They converge to
the same contracting Lipschitz fixed sheet, with a geometric bound
on successive differences. No smoothness of the fixed sheet has
been assumed for this comparison. -/
theorem ExpandingSheetBounds.smooth_transform_orbit
    {X : ℝ→E→ℝ} {Y : ℝ→E→E} {Λ A B a w τ k e : ℝ}
    (h : ExpandingSheetBounds X Y Λ A B) (hA₀ : 0 ≤ A) (hB : 0 ≤ B)
    (hRoom : 8*(B+1) ≤ Λ) (hA : A ≤ τ) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (hW : 0 < w) (he : e ≤ w) (hAt : ∀ z, |X a z-k-a| ≤ e)
    {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hX : ContDiff ℝ n (fun p : E×ℝ => X p.2 p.1))
    (hY : ContDiff ℝ n (fun p : E×ℝ => Y p.2 p.1)) :
    ∃ (f : ℕ→E→ℝ) (g : E→ᵇ ℝ),
      f 0 = Function.const E a ∧ (∀ i, ContDiff ℝ n (f i) ∧ SmallSheet (f i) a w τ) ∧
      (∀ i z, sheetResidual X Y k (f i) z (f (i+1) z)=0) ∧
      SmallSheet g a w τ ∧ (∀ z, sheetResidual X Y k g z (g z)=0) ∧
      (∀ i z, |f i z-g z| ≤ w*(1/2:ℝ)^i) ∧
      (∀ i z, |f (i+1) z-f i z| ≤ (3/2)*w*(1/2:ℝ)^i) ∧
      ∀ z, Tendsto (fun i => f i z) atTop (𝓝 (g z)) := by
  let P := Λ-τ*B
  have hc := mul_le_mul_of_nonneg_right hτ' hB
  have hP : 0 < P := by dsimp [P]; linarith
  have hP₂ : 2 < P := by dsimp [P]; linarith
  have hpB : B+1 ≤ P := by dsimp [P]; linarith
  have hMargin : e+w < P*w := by linarith [mul_lt_mul_of_pos_right hP₂ hW]
  have hSlope : (A+τ*B)/P ≤ τ := (div_le_iff₀ hP).2 (by
    linarith [mul_le_mul_of_nonneg_left hpB hτ])
  let C := {g : E→ℝ // ContDiff ℝ n g ∧ SmallSheet g a w τ}
  have make (v : C) :
      ∃ q : C, ∀ z, sheetResidual X Y k v.val z (q.val z)=0 := by
    obtain ⟨q,hqd,hClose,hEq,hLip,_⟩ :=
      h.smooth_inverse_sheet hA₀ hB v.property.2 hτ hW hP hMargin hAt hn hX hY v.property.1
    have hClose' (z : E) : |q z-a| ≤ w := (hClose z).trans ((div_le_iff₀ hP).2 (by
      rw [mul_comm]; exact hMargin.le))
    have hLip' (z z' : E) : |q z-q z'| ≤ τ*dist z z' :=
      (hLip z z').trans (mul_le_mul_of_nonneg_right hSlope dist_nonneg)
    exact ⟨⟨q,hqd,hClose',hLip'⟩,hEq⟩
  let T (v : C) : C := Classical.choose (make v)
  have hT (v : C) (z : E) : sheetResidual X Y k v.val z ((T v).val z)=0 :=
    Classical.choose_spec (make v) z
  let z₀ : C := ⟨Function.const E a,contDiff_const,
    ⟨fun z => by simp [hW.le],fun z z' => by simpa using mul_nonneg hτ (dist_nonneg (x:=z) (y:=z'))⟩⟩
  let f (i : ℕ) (z : E) : ℝ := (T^[i]) z₀ |>.val z
  have hEq (i : ℕ) (z : E) : sheetResidual X Y k (f i) z (f (i+1) z)=0 := by
    simp only [f,Function.iterate_succ_apply']
    exact hT _ _
  obtain ⟨g,hg,_,hRoot⟩ := h.invariant_sheet hB hRoom hA hτ hτ' hW he hAt
  have hhalf : 1/P ≤ (1/2:ℝ) := (div_le_iff₀ hP).2 (by linarith)
  have hDist : ∀ i z, |f i z-g z| ≤ w*(1/2:ℝ)^i := by
    intro i
    induction i with
    | zero =>
      intro z
      change |a-g z| ≤ w*(1/2:ℝ)^0
      rw [pow_zero,mul_one,abs_sub_comm]
      exact hg.1 z
    | succ i ih =>
      intro z
      have hh := h.inverse_sheet_sup (k:=k) ((T^[i]) z₀).property.2 hτ hP (hEq i) hRoot ih z
      apply hh.trans
      calc
        _ = (1/P)*(w*(1/2:ℝ)^i) := by ring
        _ ≤ (1/2)*(w*(1/2:ℝ)^i) := mul_le_mul_of_nonneg_right hhalf (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have hStep (i : ℕ) (z : E) : |f (i+1) z-f i z| ≤ (3/2)*w*(1/2:ℝ)^i := by
    rw [show f (i+1) z-f i z=(f (i+1) z-g z)-(f i z-g z) by ring]
    exact ((abs_sub _ _).trans (add_le_add (hDist (i+1) z) (hDist i z))).trans_eq (by rw [pow_succ]; ring)
  refine ⟨f,g,rfl,(fun i => ((T^[i]) z₀).property),hEq,hg,hRoot,hDist,hStep,?_⟩
  intro z
  apply tendsto_iff_dist_tendsto_zero.2
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun i => hDist i z)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul w)

#print axioms ExpandingSheetBounds.smooth_transform_orbit

end
end BasinCrisis
