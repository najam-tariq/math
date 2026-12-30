import NT.DynamicalSystems.BasinCrisis.NearbyFiniteQuarterEntry

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology BoundedContinuousFunction NNReal BasinCrisis

noncomputable section

/-- A horizontal lift and its true forward center point. The
inequalities are global in horizontal lift coordinates. -/
structure ExpandingSheetBounds {Z : Type*} [MetricSpace Z]
    (X : ℝ→Z→ℝ) (Y : ℝ→Z→Z) (Λ A B : ℝ) : Prop where
  x_mono : ∀ z x y, x ≤ y → Λ*(y-x) ≤ X y z-X x z
  x_center : ∀ x z w, |X x z-X x w| ≤ A*dist z w
  y_horiz : ∀ x y z, dist (Y x z) (Y y z) ≤ B*|x-y|
  y_center : ∀ x z w, dist (Y x z) (Y x w) ≤ B*dist z w
  x_continuous_horiz : ∀ z, Continuous (fun x => X x z)

def SmallSheet {Z : Type*} [MetricSpace Z] (g : Z→ℝ) (a w τ : ℝ) : Prop :=
  (∀ z, |g z-a| ≤ w) ∧ ∀ z z', |g z-g z'| ≤ τ*dist z z'

def sheetResidual {Z : Type*} (X : ℝ→Z→ℝ) (Y : ℝ→Z→Z) (k : ℝ)
    (g : Z→ℝ) (z : Z) (x : ℝ) : ℝ :=
  X x z-k-g (Y x z)

theorem ExpandingSheetBounds.residual_mono {Z : Type*} [MetricSpace Z]
    {X : ℝ→Z→ℝ} {Y : ℝ→Z→Z} {Λ A B a w τ k : ℝ}
    (h : ExpandingSheetBounds X Y Λ A B) {g : Z→ℝ} (hg : SmallSheet g a w τ)
    (hτ : 0 ≤ τ) (z : Z) {x y : ℝ} (hxy : x ≤ y) :
    (Λ-τ*B)*(y-x) ≤ sheetResidual X Y k g z y-sheetResidual X Y k g z x := by
  have hY := h.y_horiz y x z
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hY
  have hs := (le_abs_self _).trans ((hg.2 (Y y z) (Y x z)).trans (mul_le_mul_of_nonneg_left hY hτ))
  unfold sheetResidual
  linarith only [h.x_mono z x y hxy,hs]

theorem ExpandingSheetBounds.residual_dist_lower {Z : Type*} [MetricSpace Z]
    {X : ℝ→Z→ℝ} {Y : ℝ→Z→Z} {Λ A B a w τ k : ℝ}
    (h : ExpandingSheetBounds X Y Λ A B) {g : Z→ℝ} (hg : SmallSheet g a w τ)
    (hτ : 0 ≤ τ) (z : Z) (x y : ℝ) :
    (Λ-τ*B)*|x-y| ≤ |sheetResidual X Y k g z x-sheetResidual X Y k g z y| := by
  rcases le_total x y with hxy|hyx
  · rw [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr hxy),abs_sub_comm]
    exact (h.residual_mono (k:=k) hg hτ z hxy).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact (h.residual_mono (k:=k) hg hτ z hyx).trans (le_abs_self _)

theorem ExpandingSheetBounds.residual_center_dist {Z : Type*} [MetricSpace Z]
    {X : ℝ→Z→ℝ} {Y : ℝ→Z→Z} {Λ A B a w τ k : ℝ}
    (h : ExpandingSheetBounds X Y Λ A B) {g : Z→ℝ} (hg : SmallSheet g a w τ)
    (hτ : 0 ≤ τ) (x : ℝ) (z z' : Z) :
    |sheetResidual X Y k g z x-sheetResidual X Y k g z' x| ≤ (A+τ*B)*dist z z' := by
  rw [show sheetResidual X Y k g z x-sheetResidual X Y k g z' x=
    (X x z-X x z')-(g (Y x z)-g (Y x z')) by unfold sheetResidual; ring]
  exact (abs_sub _ _).trans ((add_le_add (h.x_center x z z')
    ((hg.2 _ _).trans (mul_le_mul_of_nonneg_left (h.y_center x z z') hτ))).trans_eq (by ring))

theorem ExpandingSheetBounds.residual_continuous {Z : Type*} [MetricSpace Z]
    {X : ℝ→Z→ℝ} {Y : ℝ→Z→Z} {Λ A B a w τ k : ℝ}
    (h : ExpandingSheetBounds X Y Λ A B) (hB : 0 ≤ B) {g : Z→ℝ} (hg : SmallSheet g a w τ)
    (hτ : 0 ≤ τ) (z : Z) : Continuous (sheetResidual X Y k g z) := by
  have hY : LipschitzWith (Real.toNNReal B) (fun x => Y x z) :=
    LipschitzWith.of_dist_le_mul (fun x y => by
      simpa only [Real.coe_toNNReal _ hB,Real.dist_eq] using h.y_horiz x y z)
  have hG : LipschitzWith (Real.toNNReal τ) g :=
    LipschitzWith.of_dist_le_mul (fun x y => by
      simpa only [Real.coe_toNNReal _ hτ,Real.dist_eq] using hg.2 x y)
  exact ((h.x_continuous_horiz z).sub continuous_const).sub (hG.continuous.comp hY.continuous)

set_option maxHeartbeats 1400000 in
/-- Inverting the horizontal equation produces one root near
the reference branch center. The inverse graph has an
explicit Lipschitz bound in the center coordinates. -/
theorem ExpandingSheetBounds.inverse_sheet {Z : Type*} [MetricSpace Z]
    {X : ℝ→Z→ℝ} {Y : ℝ→Z→Z} {Λ A B a b w τ k e : ℝ}
    (h : ExpandingSheetBounds X Y Λ A B) (hB : 0 ≤ B)
    {g : Z→ℝ} (hg : SmallSheet g a w τ)
    (hτ : 0 ≤ τ) (hW : 0<w) (hP : 0<Λ-τ*B)
    (hMargin : e+w < (Λ-τ*B)*w)
    (hAt : ∀ z, |X b z-k-a| ≤ e) :
    ∃ q : Z→ℝ,
      (∀ z, |q z-b| ≤ (e+w)/(Λ-τ*B)) ∧
      (∀ z, sheetResidual X Y k g z (q z)=0) ∧
      (∀ z z', |q z-q z'| ≤ ((A+τ*B)/(Λ-τ*B))*dist z z') := by
  let f (z : Z) := sheetResidual X Y k g z
  have hAt' (z : Z) : |f z b| ≤ e+w := by
    change |X b z-k-g (Y b z)| ≤ _
    rw [show X b z-k-g (Y b z)=(X b z-k-a)-(g (Y b z)-a) by ring]
    exact (abs_sub _ _).trans (add_le_add (hAt z) (hg.1 _))
  have hExists (z : Z) : ∃ x∈Icc (b-w) (b+w), f z x=0 := by
    have hL := h.residual_mono (k:=k) hg hτ z (show b-w ≤ b by linarith only [hW])
    have hR := h.residual_mono (k:=k) hg hτ z (show b ≤ b+w by linarith only [hW])
    have hMid := abs_le.mp (hAt' z)
    change -(e+w) ≤ sheetResidual X Y k g z b ∧ sheetResidual X Y k g z b ≤ e+w at hMid
    have hSign₁ : f z (b-w) ≤ 0 := by
      change sheetResidual X Y k g z (b-w) ≤ 0
      rw [sub_sub_cancel] at hL
      linarith only [hL,hMid.2,hMargin]
    have hSign₂ : 0 ≤ f z (b+w) := by
      change 0 ≤ sheetResidual X Y k g z (b+w)
      rw [add_sub_cancel_left] at hR
      linarith only [hR,hMid.1,hMargin]
    exact intermediate_value_Icc (by linarith only [hW])
      (h.residual_continuous (k:=k) hB hg hτ z).continuousOn ⟨hSign₁,hSign₂⟩
  choose q _ hq using hExists
  have hq' (z : Z) : sheetResidual X Y k g z (q z)=0 := hq z
  refine ⟨q,fun z => ?_,hq',fun z z' => ?_⟩
  · have hh := h.residual_dist_lower (k:=k) hg hτ z (q z) b
    rw [hq',zero_sub,abs_neg] at hh
    exact (le_div_iff₀ hP).mpr (by rw [mul_comm]; exact hh.trans (hAt' z))
  · have hh := h.residual_dist_lower (k:=k) hg hτ z (q z) (q z')
    rw [hq',zero_sub,abs_neg] at hh
    have hC := h.residual_center_dist (k:=k) hg hτ (q z') z z'
    rw [hq',sub_zero] at hC
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hP).mpr (by rw [mul_comm]; exact hh.trans hC)

theorem ExpandingSheetBounds.inverse_sheet_sup {Z : Type*} [MetricSpace Z]
    {X : ℝ→Z→ℝ} {Y : ℝ→Z→Z} {Λ A B a w τ k : ℝ}
    (h : ExpandingSheetBounds X Y Λ A B) {g g' : Z→ℝ} (hg : SmallSheet g a w τ)
    (hτ : 0 ≤ τ) (hP : 0<Λ-τ*B)
    {q q' : Z→ℝ} (hq : ∀ z, sheetResidual X Y k g z (q z)=0)
    (hq' : ∀ z, sheetResidual X Y k g' z (q' z)=0)
    {s : ℝ} (hs : ∀ z, |g z-g' z| ≤ s) :
    ∀ z, |q z-q' z| ≤ s/(Λ-τ*B) := by
  intro z
  have hh := h.residual_dist_lower (k:=k) hg hτ z (q z) (q' z)
  have hE : sheetResidual X Y k g z (q' z)=g' (Y (q' z) z)-g (Y (q' z) z) := by
    have h := hq' z
    unfold sheetResidual at h ⊢
    linarith only [h]
  rw [hq,hE,zero_sub,abs_neg] at hh
  exact (le_div_iff₀ hP).mpr (by rw [mul_comm]; exact hh.trans (by simpa only [abs_sub_comm] using hs (Y (q' z) z)))

#print axioms ExpandingSheetBounds.residual_mono
#print axioms ExpandingSheetBounds.inverse_sheet
#print axioms ExpandingSheetBounds.inverse_sheet_sup

end
end BasinCrisis
