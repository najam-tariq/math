import NT.DynamicalSystems.BasinCrisis.NewtonScaleSolveRotation
import NT.DynamicalSystems.BasinCrisis.NewtonTopCohomologyTrace
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralHeightTransport

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

namespace NewtonTopCohomologyTrace

variable {V T α : ℝ} {B : CoupledNewtonData (NewtonAnalytic V)}
    {S : NewtonSlowReduction (NewtonAnalytic V)} {hT : 0 < T} {hTV : T ≤ V}

theorem particular_restrict (F : NewtonTopCohomologyTrace (α:=α) B S hT hTV) {s : ℝ} (h : s ≤ T) :
    newtonDirectionRestrict h F.particular =
      direction0 (mapSlow (newtonRestrict (h.trans hTV)) S)
        (mapTangent (newtonRestrict (h.trans hTV)) F.tangent)
        (newtonRestrict (h.trans hTV) F.y0) (newtonRestrict (h.trans hTV) F.yv)
        (newtonRestrict h F.t0) := by
  simp only [particular,direction0,newtonDirectionRestrict,mapSlow,mapTangent,
    map_add,map_smul,newtonRestrict_comp_apply]

theorem free_restrict (F : NewtonTopCohomologyTrace (α:=α) B S hT hTV) {s : ℝ} (h : s ≤ T) :
    newtonDirectionRestrict h F.free =
      directionq (mapSlow (newtonRestrict (h.trans hTV)) S)
        (mapTangent (newtonRestrict (h.trans hTV)) F.tangent)
        (newtonRestrict (h.trans hTV) F.yv) (newtonRestrict h F.tq) := by
  simp only [free,directionq,newtonDirectionRestrict,mapSlow,mapTangent,
    map_add,map_smul,map_one,newtonRestrict_comp_apply]

end NewtonTopCohomologyTrace

set_option maxHeartbeats 900000 in
/-- Assemble the actual particular and free responses on a common
inner width. The input differences are the two normalized slow
data and the two normalized tangent data, with each solved response
transported only after the angle comparison. -/
theorem newton_top_cohomology_assembly_rotation
    {V T t s α β γ τ A₀ Aᵥ B₀ Bq C₀ Cv Cm Fm : ℝ} {n : ℕ}
    (hs : 0 < s) (hst : s < t) (htT : t < T) (hTV : T ≤ V) (hgap : t-s ≤ 1)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n)
    {I J : CoupledNewtonData (NewtonAnalytic V)} {S Z : NewtonSlowReduction (NewtonAnalytic V)}
    (F : NewtonTopCohomologyTrace (α:=α) I S (hs.trans (hst.trans htT)) hTV)
    (G : NewtonTopCohomologyTrace (α:=β) J Z (hs.trans (hst.trans htT)) hTV)
    (hA₀ : ‖(S.slow0-Z.slow0).val‖ ≤ A₀) (hAᵥ : ‖(S.slowv-Z.slowv).val‖ ≤ Aᵥ)
    (hB₀ : ‖(F.tangent.tangent0-G.tangent.tangent0).val‖ ≤ B₀)
    (hBq : ‖(F.tangent.tangentq-G.tangent.tangentq).val‖ ≤ Bq)
    (hC₀ : ‖(S.fast0-Z.fast0).val‖ ≤ C₀) (hCv : ‖(S.fastv-Z.fastv).val‖ ≤ Cv)
    (hCm : ‖S.m0-Z.m0‖ ≤ Cm) (hFm : ‖S.mv-Z.mv‖ ≤ Fm) :
    let Λ := newtonGapCost t s n γ
    let L₀ := Λ*(A₀+(‖G.y0.val‖/((V-t)/2))*|α-β|)
    let Lv := Λ*(Aᵥ+(‖G.yv.val‖/((V-t)/2))*|α-β|)
    let M₀ := Λ*(B₀+(‖G.t0.val‖/((T-t)/2))*|α-β|)
    let Mq := Λ*(Bq+(‖G.tq.val‖/((T-t)/2))*|α-β|)
    let K := max 1 (max ‖S.fastv.val‖ (max ‖F.yv.val‖ ‖S.mv‖))
    let D := max Cv (max Lv Fm)
    let E₀ := max C₀ (max Cm (max L₀ M₀))
    newtonDirectionSize (newtonDirectionRestrict (hst.trans htT).le (F.particular-G.particular)) ≤
      E₀+K*‖F.tangent.v0-G.tangent.v0‖+D*‖G.tangent.v0‖ ∧
    newtonDirectionSize (newtonDirectionRestrict (hst.trans htT).le (F.free-G.free)) ≤
      Mq+K*‖F.tangent.vq-G.tangent.vq‖+D*‖G.tangent.vq‖ := by
  let k := (hst.trans htT).le
  let r := newtonRestrict k
  let w := newtonRestrict (k.trans hTV)
  let Λ := newtonGapCost t s n γ
  let L₀ := Λ*(A₀+(‖G.y0.val‖/((V-t)/2))*|α-β|)
  let Lv := Λ*(Aᵥ+(‖G.yv.val‖/((V-t)/2))*|α-β|)
  let M₀ := Λ*(B₀+(‖G.t0.val‖/((T-t)/2))*|α-β|)
  let Mq := Λ*(Bq+(‖G.tq.val‖/((T-t)/2))*|α-β|)
  let K := max 1 (max ‖S.fastv.val‖ (max ‖F.yv.val‖ ‖S.mv‖))
  let D := max Cv (max Lv Fm)
  let E₀ := max C₀ (max Cm (max L₀ M₀))
  have hy0 : ‖(w F.y0-w G.y0).val‖ ≤ L₀ := by
    rw [← map_sub]
    exact newton_cohomology_rotation_from_large_data hs hst (htT.trans_le hTV) le_rfl hgap
      hγ hα hn F.y0Mean G.y0Mean F.y0Eq G.y0Eq hA₀ le_rfl
  have hyv : ‖(w F.yv-w G.yv).val‖ ≤ Lv := by
    rw [← map_sub]
    exact newton_cohomology_rotation_from_large_data hs hst (htT.trans_le hTV) le_rfl hgap
      hγ hα hn F.yvMean G.yvMean F.yvEq G.yvEq hAᵥ le_rfl
  have ht0 : ‖(r F.t0-r G.t0).val‖ ≤ M₀ := by
    rw [← map_sub]
    exact newton_cohomology_rotation_from_large_data hs hst htT hTV hgap
      hγ hα hn F.t0Mean G.t0Mean F.t0Eq G.t0Eq hB₀ le_rfl
  have htq : ‖(r F.tq-r G.tq).val‖ ≤ Mq := by
    rw [← map_sub]
    exact newton_cohomology_rotation_from_large_data hs hst htT hTV hgap
      hγ hα hn F.tqMean G.tqMean F.tqEq G.tqEq hBq le_rfl
  have hK : 1 ≤ K := le_max_left _ _
  have hKv : ‖(w S.fastv).val‖ ≤ K :=
    (newtonRestrict_val_norm_le _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hKy : ‖(w F.yv).val‖ ≤ K :=
    (newtonRestrict_val_norm_le _ _).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hKm : ‖S.mv‖ ≤ K :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hf {a b : NewtonAnalytic V} {C : ℝ} (hC : ‖(a-b).val‖ ≤ C) :
      ‖(w a-w b).val‖ ≤ C := by
    rw [← map_sub]
    exact (newtonRestrict_val_norm_le _ _).trans hC
  have hE₀ : 0 ≤ E₀ := ((norm_nonneg _).trans hC₀).trans (le_max_left _ _)
  have hMq : 0 ≤ Mq := (norm_nonneg _).trans htq
  have h := newton_top_directions_rotation (mapSlow w S) (mapSlow w Z)
    (mapTangent w F.tangent) (mapTangent w G.tangent)
    (w F.y0) (w F.yv) (w G.y0) (w G.yv) (r F.t0) (r F.tq) (r G.t0) (r G.tq)
    hKv hKy hKm
    ((hf hCv).trans (show Cv ≤ D from le_max_left _ _))
    (hyv.trans (show Lv ≤ D from (le_max_left _ _).trans (le_max_right _ _)))
    (hFm.trans (show Fm ≤ D from (le_max_right _ _).trans (le_max_right _ _)))
    le_rfl le_rfl le_rfl le_rfl hE₀ hMq hK
    ((hf hC₀).trans (show C₀ ≤ E₀ from le_max_left _ _))
    (hy0.trans (show L₀ ≤ E₀ from ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
    (hCm.trans (show Cm ≤ E₀ from (le_max_left _ _).trans (le_max_right _ _)))
    (ht0.trans (show M₀ ≤ E₀ from ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
    htq
  simp only [newtonDirectionRestrict_difference,F.particular_restrict,G.particular_restrict,
    F.free_restrict,G.free_restrict]
  exact h

#print axioms newton_top_cohomology_assembly_rotation

end
end CoupledNewtonData
end BasinCrisis
