import NT.DynamicalSystems.BasinCrisis.NewtonDirectionAssemblyRotation
import NT.DynamicalSystems.BasinCrisis.NewtonCohomologyRotationBounds

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Compare normalized solutions whose right-hand sides were produced
on a larger strip than the already realized solutions. -/
theorem newton_cohomology_rotation_from_large_data {H R t s α β γ τ N A : ℝ}
    (hs : 0 < s) (hst : s < t) (htR : t < R) (hRH : R ≤ H) (hgap : t-s ≤ 1)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) {n : ℕ} (hn : τ ≤ n)
    {u v : NewtonAnalytic R} {f g : NewtonAnalytic H}
    (hmu : newtonMean (hs.trans (hst.trans htR)) u = 0)
    (hmv : newtonMean (hs.trans (hst.trans htR)) v = 0)
    (hu : newtonCohomology R α u = newtonRestrict hRH f)
    (hv : newtonCohomology R β v = newtonRestrict hRH g)
    (hA : ‖(f-g).val‖ ≤ A) (hN : ‖v.val‖ ≤ N) :
    ‖(newtonRestrict (hst.trans htR).le (u-v)).val‖ ≤ newtonGapCost t s n γ*
      (A+(N/((R-t)/2))*|α-β|) := by
  have hgap₀ := (half_pos (sub_pos.mpr htR)).le
  have ha : ‖(newtonRestrict hRH f-newtonRestrict hRH g).val‖ ≤ A := by
    rw [← map_sub]
    exact (newtonRestrict_val_norm_le hRH _).trans hA
  have hg : 0 ≤ newtonGapCost t s n γ := by
    unfold newtonGapCost newtonCohomologyLossConstant
    have hδ := sub_pos.mpr hst
    positivity
  exact (newton_cohomology_rotation_variation hs hst htR hgap hγ hα hn hmu hmv hu hv).trans
    (mul_le_mul_of_nonneg_left (add_le_add ha (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hN hgap₀) (abs_nonneg _))) hg)

/-- The actual height scalar in the fourth row. These widths allow
the particular and free direction to remain on the direction strip. -/
def newtonHeightScalar {T H : ℝ} (hH : 0 < H)
    (J : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (g : NewtonAnalytic H) (p0 pq : NewtonDirections (NewtonAnalytic T)) : ℂ :=
  newtonMean hH (g-J p0)/newtonMean hH (J pq)

/-- The solved fourth row itself determines the scalar in the actual
correction, because the mean of its cohomology term vanishes. -/
theorem newton_height_scalar_of_solved_row {T H R α : ℝ}
    (hR : 0 < R) (hRH : R ≤ H)
    (J : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (g : NewtonAnalytic H) (p0 pq : NewtonDirections (NewtonAnalytic T)) (u : NewtonAnalytic R) (a : ℂ)
    (hp : newtonMean (hR.trans_le hRH) (J pq) ≠ 0)
    (hu : newtonCohomology R α u+newtonRestrict hRH (J (p0+a • pq)) = newtonRestrict hRH g) :
    a = newtonHeightScalar (hR.trans_le hRH) J g p0 pq := by
  have hzero : newtonMean hR (newtonCohomology R α u) = 0 :=
    stripMean_cohomology (α:=α) hR u.property.2
  have he := congrArg (fun z => newtonMean hR z) hu
  simp only [map_add,hzero,zero_add,newtonRestrict_mean hRH hR (hR.trans_le hRH),
    map_smul,smul_eq_mul] at he
  unfold newtonHeightScalar
  rw [eq_div_iff hp,map_sub]
  linear_combination he

set_option maxHeartbeats 950000 in
/-- The actual last mean division, the assembled physical-coordinate
correction, and the normalized scale solve. The responses in the
numerator and denominator are the images of the same top directions
used to assemble the correction. -/
theorem newton_finish_rotation_variation
    {T H R t s α β γ τ b A B C N K D P M : ℝ}
    (hs : 0 < s) (hst : s < t) (htR : t < R) (hRH : R ≤ H) (hgap : t-s ≤ 1)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) {n : ℕ} (hn : τ ≤ n) (hb : 0 < b)
    (J L : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (g f : NewtonAnalytic H) (p0 pq q0 qq : NewtonDirections (NewtonAnalytic T))
    (u v : NewtonAnalytic R) (ap cp : ℂ)
    (hPivot : b ≤ ‖newtonMean ((hs.trans (hst.trans htR)).trans_le hRH) (J pq)‖)
    (hPivot' : b ≤ ‖newtonMean ((hs.trans (hst.trans htR)).trans_le hRH) (L qq)‖)
    (hg : ‖(g-f).val‖ ≤ A) (hJ0 : ‖(J p0-L q0).val‖ ≤ B) (hJq : ‖(J pq-L qq).val‖ ≤ C)
    (hN : ‖(f-L q0).val‖ ≤ N) (hK : newtonDirectionSize pq ≤ K)
    (hD : newtonDirectionSize (pq-qq) ≤ D) (hP : newtonDirectionSize (p0-q0) ≤ P)
    (hU : ‖(J pq).val‖ ≤ M)
    (hmu : newtonMean (hs.trans (hst.trans htR)) u = 0)
    (hmv : newtonMean (hs.trans (hst.trans htR)) v = 0)
    (hu : newtonCohomology R α u+newtonRestrict hRH (J (p0+ap • pq)) = newtonRestrict hRH g)
    (hv : newtonCohomology R β v+newtonRestrict hRH (L (q0+cp • qq)) = newtonRestrict hRH f) :
    let Q := (A+B)/b+N*C/b^2
    ‖ap-cp‖ ≤ Q ∧
      newtonDirectionSize (p0+ap • pq-(q0+cp • qq)) ≤ P+K*Q+D*(N/b) ∧
      ‖(newtonRestrict (hst.trans htR).le (u-v)).val‖ ≤ newtonGapCost t s n γ*
        ((A+B+M*Q+C*(N/b))+(‖v.val‖/((R-t)/2))*|α-β|) := by
  have ha := newton_height_scalar_of_solved_row (hs.trans (hst.trans htR)) hRH J g p0 pq u ap
    (norm_pos_iff.mp (hb.trans_le hPivot)) hu
  have hc := newton_height_scalar_of_solved_row (hs.trans (hst.trans htR)) hRH L f q0 qq v cp
    (norm_pos_iff.mp (hb.trans_le hPivot')) hv
  subst ap
  subst cp
  let hH := (hs.trans (hst.trans htR)).trans_le hRH
  let a := newtonHeightScalar hH J g p0 pq
  let c := newtonHeightScalar hH L f q0 qq
  let Q := (A+B)/b+N*C/b^2
  let r := newtonRestrict hRH
  have hpart : ‖(g-J p0-(f-L q0)).val‖ ≤ A+B := by
    rw [show g-J p0-(f-L q0) = (g-f)-(J p0-L q0) by abel]
    exact (norm_sub_le _ _).trans (add_le_add hg hJ0)
  have hq : ‖a-c‖ ≤ Q :=
    newtonMean_quotient_comparison hH hb _ _ _ _ hPivot hPivot' hpart hN hJq
  have hc : ‖c‖ ≤ N/b := by
    change ‖newtonMean hH (f-L q0)/newtonMean hH (L qq)‖ ≤ _
    rw [norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hb hPivot').trans
      (div_le_div_of_nonneg_right ((newtonMean_norm_le _ _).trans hN) hb.le)
  have hδ := newton_affine_row_sub_difference hU hJq hc hq hpart
  have hu' : newtonCohomology R α u = r (g-J p0-a • J pq) := by
    change newtonCohomology R α u+r (J (p0+a • pq)) = r g at hu
    rw [map_add,map_smul,map_add,map_smul] at hu
    rw [map_sub,map_sub,map_smul]
    apply eq_sub_of_add_eq
    apply eq_sub_of_add_eq
    convert hu using 1 <;> abel
  have hv' : newtonCohomology R β v = r (f-L q0-c • L qq) := by
    change newtonCohomology R β v+r (L (q0+c • qq)) = r f at hv
    rw [map_add,map_smul,map_add,map_smul] at hv
    rw [map_sub,map_sub,map_smul]
    apply eq_sub_of_add_eq
    apply eq_sub_of_add_eq
    convert hv using 1 <;> abel
  exact ⟨hq,newton_direction_affine_combination_rotation p0 q0 pq qq a c hK hD hc hq hP,
    newton_cohomology_rotation_from_large_data hs hst htR hRH hgap hγ hα hn hmu hmv hu' hv' hδ le_rfl⟩

#print axioms newton_cohomology_rotation_from_large_data
#print axioms newton_height_scalar_of_solved_row
#print axioms newton_finish_rotation_variation

end
end CoupledNewtonData
end BasinCrisis
