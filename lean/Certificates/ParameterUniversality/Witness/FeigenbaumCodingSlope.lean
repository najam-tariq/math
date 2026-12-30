import Witness.FeigenbaumCantorFromEquation

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- The old branch has exactly one positive fixed point,
between the anchor and its image. Repulsion at that point
is a separate inequality. -/
theorem TangencyRightBranch.existsUnique_old_right_fixedPoint
    {F ψ : ℝ → ℝ} {a : ℝ} (R : TangencyRightBranch F ψ a) (hFa : a < F a) :
    ∃! q : ℝ, q∈Ioo 0 1 ∧ F q=q ∧ q∈Ioo a (F a) := by
  let g := fun x => F x-x
  have h0 : g 1 < 0 := by dsimp [g]; linarith only [R.right_endpoint,R.scale_pos]
  have ha : 0 < g a := sub_pos.mpr hFa
  have hG : Continuous g := R.smoothF.continuous.sub continuous_id
  obtain ⟨q,hq,hq0⟩ := intermediate_value_Icc' R.scale_lt_one.le hG.continuousOn
    (show (0:ℝ)∈Icc (g 1) (g a) from ⟨h0.le,ha.le⟩)
  have hqa : a < q := lt_of_le_of_ne hq.1 (fun h => ha.ne' (h ▸ hq0))
  have hq1 : q < 1 := lt_of_le_of_ne hq.2 (fun h => h0.ne (h ▸ hq0))
  have hFq : F q=q := sub_eq_zero.mp hq0
  have hqOld : q∈Icc (0:ℝ) 1 := ⟨R.scale_pos.le.trans hq.1,hq.2⟩
  have haOld : a∈Icc (0:ℝ) 1 := ⟨R.scale_pos.le,R.scale_lt_one.le⟩
  have hMid : q < F a := hFq ▸ R.decreasing haOld hqOld hqa
  refine ⟨q,⟨⟨R.scale_pos.trans hqa,hq1⟩,hFq,⟨hqa,hMid⟩⟩,fun p hp => ?_⟩
  have hpOld : p∈Icc (0:ℝ) 1 := Ioo_subset_Icc_self hp.1
  rcases lt_trichotomy p q with h|h|h
  · have hh := R.decreasing hpOld hqOld h
    rw [hp.2.1,hFq] at hh
    exact (not_lt_of_ge h.le hh).elim
  · exact h
  · have hh := R.decreasing hqOld hpOld h
    rw [hp.2.1,hFq] at hh
    exact (not_lt_of_ge h.le hh).elim

/-- A directly checkable lower bound on the magnitude of the
old derivative on the positive coding band gives a contraction
bound for the exact selected inverse coding branch. -/
theorem TangencyRightBranch.coding_contraction_of_branch_slope
    {F ψ W U : ℝ → ℝ} {a B : ℝ}
    (R : TangencyRightBranch F ψ a) (C : SquarePushforwardChart F ψ W U (-a) 1)
    (hFa : a < F a) (hFixed : ∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x)
    (hB : a<B) (hslope : ∀ z∈Icc (F a) 1, B ≤ -deriv F z) :
    0≤a/B ∧ a/B<1 ∧ ∀ x∈Icc (-a) 1, ∀ y∈Icc (-a) 1,
      dist (feigenbaumCodingBranch F a x) (feigenbaumCodingBranch F a y) ≤ (a/B)*dist x y := by
  let I := Icc (-a) 1
  let S := fun x : ℝ => -a*x
  let V := ψ ∘ S
  let J := Icc (F a) 1
  have ha := R.scale_pos
  have hpB := ha.trans hB
  obtain ⟨hSa,hVa,hFU,_⟩ := R.symbolic_branches_of_fixed_equation C hFa hFixed
  have hS : MapsTo S I I := hSa.mono_right (scale_branch_maps ha R.scale_lt_one).2
  have hVcanonical (x : ℝ) (hx : x∈I) : feigenbaumCodingBranch F a x=V x := by
    have h := R.inverse_data (S x) (hS hx)
    have hVx : F (V x)=S x := h.2
    change invFunOn F (Icc 0 1) (S x)=V x
    rw [←hVx]
    exact R.decreasing.injOn.leftInvOn_invFunOn h.1
  have hFD : Differentiable ℝ F := R.smoothF.differentiable (by simp [shapeSmoothOrder])
  have hsub (u v : ℝ) (hu : u∈J) (hv : v∈J) (h : u≤v) :
      B*(v-u) ≤ F u-F v := by
    have hh := (convex_Icc (F a) 1).mul_sub_le_image_sub_of_le_deriv
      hFD.continuous.neg.continuousOn hFD.neg.differentiableOn
      (C:=B) (fun z hz => by change B ≤ deriv (-F) z; rw [deriv.neg]; exact hslope z (interior_subset hz)) u hu v hv h
    linarith only [hh]
  have hDist (u v : ℝ) (hu : u∈J) (hv : v∈J) :
      B*dist u v ≤ dist (F u) (F v) := by
    wlog h : u≤v generalizing u v
    · exact (by simpa only [dist_comm] using this v u hv hu (le_of_not_ge h))
    have hh := hsub u v hu hv h
    have hFle : 0≤ F u-F v := (mul_nonneg hpB.le (sub_nonneg.mpr h)).trans hh
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg hFle]
    convert hh using 1; ring
  refine ⟨div_nonneg ha.le hpB.le,(div_lt_one hpB).mpr hB,?_⟩
  intro x hx y hy
  have h := hDist (V x) (V y) (hVa hx) (hVa hy)
  have hFx : F (V x)=S x := hFU hx
  have hFy : F (V y)=S y := hFU hy
  have hSdist : dist (S x) (S y)=a*dist x y := by
    rw [Real.dist_eq,show S x-S y=(-a)*(x-y) by dsimp [S]; ring,
      abs_mul,abs_neg,abs_of_pos ha,←Real.dist_eq]
  rw [hFx,hFy,hSdist] at h
  rw [hVcanonical x hx,hVcanonical y hy,div_mul_eq_mul_div,le_div_iff₀ hpB,mul_comm]
  exact h

/-- On the compact coding band a strict pointwise slope
bound yields a single contraction constant below one. -/
theorem TangencyRightBranch.exists_coding_contraction_of_slope
    {F ψ W U : ℝ → ℝ} {a : ℝ}
    (R : TangencyRightBranch F ψ a) (C : SquarePushforwardChart F ψ W U (-a) 1)
    (hFa : a < F a) (hFixed : ∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x)
    (hslope : ∀ z∈Icc (F a) 1, a < -deriv F z) :
    ∃ κ : ℝ, 0≤κ ∧ κ<1 ∧ ∀ x∈Icc (-a) 1, ∀ y∈Icc (-a) 1,
      dist (feigenbaumCodingBranch F a x) (feigenbaumCodingBranch F a y) ≤ κ*dist x y := by
  have h1 : F a ≤ 1 := (C.old_mapsTo (show a∈Icc (-1:ℝ) 1 from
    ⟨by linarith only [R.scale_pos],R.scale_lt_one.le⟩)).2
  have hFD : Continuous (fun x => -deriv F x) :=
    (contDiff_infty_iff_deriv.mp R.smoothF).2.continuous.neg
  obtain ⟨q,hq,hMin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (F a) 1).Nonempty from ⟨_,left_mem_Icc.mpr h1⟩) hFD.continuousOn
  exact ⟨a/(-deriv F q),R.coding_contraction_of_branch_slope C hFa hFixed
    (hslope q hq) (fun x hx => hMin hx)⟩

#print axioms TangencyRightBranch.existsUnique_old_right_fixedPoint
#print axioms TangencyRightBranch.coding_contraction_of_branch_slope
#print axioms TangencyRightBranch.exists_coding_contraction_of_slope

end
end FeigenbaumTangency
