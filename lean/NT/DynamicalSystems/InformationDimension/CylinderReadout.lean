import NT.DynamicalSystems.InformationDimension.AnnularLaw
import NT.DynamicalSystems.InformationDimension.FiniteReadout

open Set Filter Real MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal

namespace FOY
noncomputable section

namespace Strips

variable (B : Strips)

def chartLaw : Measure (Address × ℝ) := B.param.addressLaw.prod phaseLaw

def cylinderLaw (A : Set Address) : Measure (Address × ℝ) :=
  (ProbabilityTheory.cond B.param.addressLaw A).prod phaseLaw

theorem cylinderLaw_eq_cond (A : Set Address) :
    B.cylinderLaw A = ProbabilityTheory.cond B.chartLaw (A ×ˢ (Set.univ : Set ℝ)) := by
  rw [cylinderLaw,ProbabilityTheory.cond,prod_smul_left,restrict_prod_eq_prod_univ,
    ProbabilityTheory.cond,chartLaw,prod_prod,measure_univ,mul_one]

theorem cylinderLaw_ae {A : Set Address} (hA : MeasurableSet A) :
    ∀ᵐ z ∂B.cylinderLaw A, z.1 ∈ A ∧ z.2 ∈ Ico (0:ℝ) 1 := by
  have hs : MeasurableSet {z : Address × ℝ | z.1 ∈ A ∧ z.2 ∈ Ico (0:ℝ) 1} :=
    (measurable_fst hA).inter (measurable_snd measurableSet_Ico)
  rw [cylinderLaw, ae_prod_iff_ae_ae hs]
  have h := ae_restrict_mem (μ := B.param.addressLaw) hA
  have hx : ∀ᵐ x ∂ProbabilityTheory.cond B.param.addressLaw A, x ∈ A := by
    apply ae_smul_measure
    exact h
  filter_upwards [hx] with x hx
  exact ae_phaseLaw.mono fun y hy => ⟨hx,hy⟩

/-- Real conditional cell bounds for a cylinder of positive Bernoulli mass.
The finite law is constructed from the actual conditional chart measure. -/
theorem actual_cylinder_cells {C : ℝ} (hC : 0<C) :
    ∃ K : ℕ, ∀ {ε : ℝ}, 0<ε → ε≤1 →
      ∀ {w : List Bool}, B.Stops (stoppedScale C ε) w →
      ∀ {A : Set Address}, MeasurableSet A → B.param.addressLaw A ≠ 0 →
      (∀ x ∈ A, prefixWord w.length x = w) →
      ∃ T : Finset (ℤ × ℤ), (∀ᵐ z ∂B.cylinderLaw A, B.label ε z ∈ T) ∧
        ∃ Q : CellLaw (↥(positiveCells (B.cylinderLaw A) (label := B.label ε) T))
          ε (3*sqrt 2) (2*K), ∀ j, Q.weight j = (B.cylinderLaw A).real (fiber (B.label ε) j) := by
  obtain ⟨K,hK⟩ := cells_meeting_cylinder B hC
  refine ⟨K,fun {ε} hε hε₁ {w} hw {A} hA hpos hprefix => ?_⟩
  letI : IsProbabilityMeasure (ProbabilityTheory.cond B.param.addressLaw A) :=
    cond_isProbabilityMeasure hpos
  letI : IsProbabilityMeasure (B.cylinderLaw A) :=
    inferInstanceAs (IsProbabilityMeasure ((ProbabilityTheory.cond B.param.addressLaw A).prod phaseLaw))
  obtain ⟨T,hT,hct⟩ := hK hε hε₁ hw
  have hTa : ∀ᵐ z ∂B.cylinderLaw A, B.label ε z ∈ T := by
    filter_upwards [B.cylinderLaw_ae hA] with z hz
    apply hT
    refine ⟨B.codedPoint z,?_,rfl⟩
    rw [← hprefix z.1 hz.1]
    exact B.codedPoint_mem_cylinder _ _ hz.2
  have hbound (j : ℤ × ℤ) : (B.cylinderLaw A).real (fiber (B.label ε) j) ≤ 3*sqrt 2*ε := by
    have h := B.label_mass_le (ProbabilityTheory.cond B.param.addressLaw A) hε j
    rw [measure_univ,mul_one] at h
    have hh := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh
  have hbound₀ : (1:ℝ) ≤ 3*sqrt 2 := by
    have hh : (1:ℝ) ≤ sqrt 2 := by norm_num
    linarith only [hh]
  exact ⟨T,hTa,finiteCellLaw (B.cylinderLaw A) (B.label_measurable ε) hε hbound₀ T hct hTa hbound,
    fun _ => rfl⟩

#print axioms Strips.cylinderLaw_eq_cond
#print axioms Strips.actual_cylinder_cells

end Strips
end
end FOY

namespace FOY
noncomputable section
namespace Strips

variable (B : Strips)

def addressCylinder (w : List Bool) : Set Address := {x | prefixWord w.length x = w}

theorem addressCylinder_measurable (w : List Bool) : MeasurableSet (addressCylinder w) := by
  let code (x : Address) : ℝ := if prefixWord w.length x = w then 1 else 0
  have hc : UsesPast w.length code := by
    intro x y h
    dsimp [code]
    rw [prefixWord_congr h]
  have he : addressCylinder w = code ⁻¹' {1} := by
    ext x
    by_cases hx : prefixWord w.length x = w <;>
      simp [addressCylinder,code,hx]
  exact he ▸ hc.measurable (MeasurableSet.singleton _)

theorem stopTime_of_addressCylinder {t : ℝ} {w : List Bool} (hw : B.Stops t w)
    {x : Address} (hx : x ∈ addressCylinder w) :
    B.param.stopTime t x = w.length := by
  have hxw : prefixWord w.length x = w := hx
  have hlo : t ≤ B.param.partialCost w.length x := by
    rw [← B.cost_prefixWord,hxw]
    exact hw.1
  have hhi := Nat.find_min' (B.param.exists_hit t x) hlo
  apply le_antisymm hhi
  by_contra! hb
  change B.param.stopTime t x < w.length at hb
  let n := B.param.stopTime t x
  let j := w.length - n
  have hj : 0 < j := by dsimp [j,n]; omega
  have he : w.length = n+j := by dsimp [j,n]; omega
  have hp : w = prefixWord n x ++ prefixWord j (tailAddress n x) := by
    calc
      w = prefixWord w.length x := hx.symm
      _ = _ := by rw [he,prefixWord_append]
  have hne : prefixWord j (tailAddress n x) ≠ [] := by
    intro h
    have hc := congrArg List.length h
    simp only [prefixWord_length,List.length_nil] at hc
    omega
  have hold := hw.2 _ _ hne hp
  rw [B.cost_prefixWord] at hold
  exact (not_lt_of_ge (B.param.hit_at t x)) hold

/-- If a cell meets a stopped cylinder in one sample, the whole cell
belongs to that same cylinder, up to phase endpoints of zero measure. -/
theorem chart_cell_inside_cylinder {C ε : ℝ} (hC : 0<C) (hε : 0<ε)
    (hGap : sqrt 2 ≤ B.gap*C) {w : List Bool} (hw : B.Stops (stoppedScale C ε) w)
    {u : Address × ℝ} (hU : u.1 ∈ addressCylinder w)
    (hu : u.2 ∈ Ico (0:ℝ) 1) :
    fiber (B.label ε) (B.label ε u) =ᵐ[B.chartLaw]
      ((addressCylinder w ×ˢ (Set.univ : Set ℝ)) ∩ fiber (B.label ε) (B.label ε u) :
        Set (Address × ℝ)) := by
  have hphase : ∀ᵐ z ∂B.chartLaw, z.2 ∈ Ico (0:ℝ) 1 :=
    (measurePreserving_snd (μ := B.param.addressLaw) (ν := phaseLaw)).quasiMeasurePreserving.ae
      ae_phaseLaw
  filter_upwards [hphase] with z hz
  apply propext
  change z ∈ fiber (B.label ε) (B.label ε u) ↔
    z ∈ (addressCylinder w ×ˢ (Set.univ : Set ℝ)) ∩ fiber (B.label ε) (B.label ε u)
  constructor
  · intro hl
    have hp := B.label_eq_imp_same_stopped_prefix hC hε hGap hz hu
      (show B.label ε z = B.label ε u from hl)
    have hUW : prefixWord w.length u.1 = w := hU
    rw [B.stopTime_of_addressCylinder hw hU,hUW] at hp
    have hx : (prefixWord (B.param.stopTime (stoppedScale C ε) z.1) z.1).length = w.length :=
      congrArg List.length hp
    rw [prefixWord_length] at hx
    rw [hx] at hp
    exact ⟨⟨hp,Set.mem_univ _⟩,hl⟩
  · exact And.right

theorem full_cell_mass_factor {C ε : ℝ} (hC : 0<C) (hε : 0<ε)
    (hGap : sqrt 2 ≤ B.gap*C) {w : List Bool} (hw : B.Stops (stoppedScale C ε) w)
    (hpos : B.param.addressLaw (addressCylinder w) ≠ 0)
    {u : Address × ℝ} (hU : u.1 ∈ addressCylinder w) (hu : u.2 ∈ Ico (0:ℝ) 1) :
    B.chartLaw.real (fiber (B.label ε) (B.label ε u)) =
      B.param.addressLaw.real (addressCylinder w) *
        (B.cylinderLaw (addressCylinder w)).real (fiber (B.label ε) (B.label ε u)) := by
  let A := addressCylinder w
  let T : Set (Address × ℝ) := A ×ˢ univ
  have hm : MeasurableSet T := (addressCylinder_measurable w).prod MeasurableSet.univ
  let D := fiber (B.label ε) (B.label ε u)
  have he : B.chartLaw D = B.chartLaw (T ∩ D) :=
    measure_congr (B.chart_cell_inside_cylinder hC hε hGap hw hU hu)
  have hT : B.chartLaw T = B.param.addressLaw A := by
    change (B.param.addressLaw.prod phaseLaw) (A ×ˢ (Set.univ : Set ℝ)) = _
    rw [prod_prod,measure_univ,mul_one]
  change (B.chartLaw D).toReal = (B.param.addressLaw A).toReal*(B.cylinderLaw A D).toReal
  rw [B.cylinderLaw_eq_cond,cond_apply hm,hT,← he,ENNReal.toReal_mul,ENNReal.toReal_inv]
  have hr : (B.param.addressLaw A).toReal ≠ 0 :=
    (ENNReal.toReal_pos hpos (measure_ne_top _ _)).ne'
  rw [← mul_assoc,mul_inv_cancel₀ hr,one_mul]

#print axioms Strips.full_cell_mass_factor

end Strips
end
end FOY
