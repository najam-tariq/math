import NT.DynamicalSystems.InformationDimension.Nondegenerate
import NT.DynamicalSystems.InformationDimension.StoppingCylinders

open Set Real Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace FOY
noncomputable section

/-- The five actual geometric coordinates: cutting fraction, two widths,
and the two radial offsets. All measures here use these coordinates. -/
abbrev BakerSpace := ((ℝ × ℝ) × ℝ) × (ℝ × ℝ)

def cutting (x : BakerSpace) : ℝ := x.1.1.1
def width₀ (x : BakerSpace) : ℝ := x.1.1.2
def width₁ (x : BakerSpace) : ℝ := x.1.2
def offset₀ (x : BakerSpace) : ℝ := x.2.1
def offset₁ (x : BakerSpace) : ℝ := x.2.2

@[fun_prop] theorem cutting_continuous : Continuous cutting := by
  change Continuous (fun x : BakerSpace => x.1.1.1)
  fun_prop

@[fun_prop] theorem width₀_continuous : Continuous width₀ := by
  change Continuous (fun x : BakerSpace => x.1.1.2)
  fun_prop

@[fun_prop] theorem width₁_continuous : Continuous width₁ := by
  change Continuous (fun x : BakerSpace => x.1.2)
  fun_prop

@[fun_prop] theorem offset₀_continuous : Continuous offset₀ := by
  change Continuous (fun x : BakerSpace => x.2.1)
  fun_prop

@[fun_prop] theorem offset₁_continuous : Continuous offset₁ := by
  change Continuous (fun x : BakerSpace => x.2.2)
  fun_prop

def shapeDomain : Set BakerSpace :=
  cutting ⁻¹' Ioo (0:ℝ) 1 ∩ (width₀ ⁻¹' Ioo 0 1 ∩ width₁ ⁻¹' Ioo 0 1)

def placements : Set BakerSpace :=
  ({x | 0<offset₀ x} ∩ {x | offset₀ x + width₀ x < 1}) ∩
  (({x | 0<offset₁ x} ∩ {x | offset₁ x + width₁ x < 1}) ∩
  ({x | offset₀ x + width₀ x < offset₁ x} ∪ {x | offset₁ x + width₁ x < offset₀ x}))

def bakerDomain : Set BakerSpace := shapeDomain ∩ placements

theorem shapeDomain_open : IsOpen shapeDomain := by
  unfold shapeDomain
  refine (isOpen_Ioo.preimage ?_).inter ((isOpen_Ioo.preimage ?_).inter (isOpen_Ioo.preimage ?_))
  all_goals fun_prop

theorem placements_open : IsOpen placements := by
  unfold placements
  apply IsOpen.inter (IsOpen.inter _ _) (IsOpen.inter (IsOpen.inter _ _) (IsOpen.union _ _))
  all_goals apply isOpen_lt <;> fun_prop

theorem bakerDomain_open : IsOpen bakerDomain := shapeDomain_open.inter placements_open

def excludedWidth (m : ℕ) (q : ℝ × ℝ): ℝ :=
  if m=0 then q.2 else if m=1 then
    exp (log q.2 - firstExcluded q.1 (-log q.2))
  else exp (log q.2 - secondExcluded q.1 (-log q.2))

def badShapes : Set ((ℝ × ℝ) × ℝ) :=
  ⋃ m : Fin 3, {x | x.2 = excludedWidth m x.1}

def badBakerParams : Set BakerSpace := Prod.fst ⁻¹' badShapes

def goodBakerParams : Set BakerSpace := bakerDomain \ badBakerParams

theorem excludedWidth_measurable (m : ℕ) : Measurable (excludedWidth m) := by
  unfold excludedWidth firstExcluded secondExcluded
  split_ifs <;> fun_prop

theorem badShapes_measurable : MeasurableSet badShapes := by
  apply MeasurableSet.iUnion
  intro m
  exact measurableSet_eq_fun measurable_snd ((excludedWidth_measurable m).comp measurable_fst)

theorem badShapes_null :
    ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) badShapes = 0 := by
  apply (measure_prod_null badShapes_measurable).mpr
  apply ae_of_all
  intro x
  change volume (Prod.mk x ⁻¹' badShapes) = 0
  have he : Prod.mk x ⁻¹' badShapes = ⋃ m : Fin 3, {excludedWidth m x} := by
    ext y
    simp [badShapes]
  rw [he]
  exact measure_iUnion_null (fun m => measure_singleton (excludedWidth m x))

theorem badBakerParams_null : volume badBakerParams = 0 := by
  have he : badBakerParams = badShapes ×ˢ (Set.univ : Set (ℝ × ℝ)) := by
    ext x; simp [badBakerParams]
  rw [he]
  change (((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)).prod
    (volume : Measure (ℝ × ℝ))) (badShapes ×ˢ univ) = 0
  rw [prod_prod,badShapes_null,zero_mul]

theorem excludedWidth_continuousAt (m : ℕ) {x : BakerSpace}
    (hx : x ∈ shapeDomain) : ContinuousAt (fun y : BakerSpace => excludedWidth m y.1.1) x := by
  have hw : ContinuousAt width₀ x := by unfold width₀; fun_prop
  have hp : ContinuousAt cutting x := by unfold cutting; fun_prop
  have hlog := hw.log hx.2.1.1.ne'
  have hp0 : 0 < cutting x := hx.1.1
  have hp1 : cutting x < 1 := hx.1.2
  have hq0 : 0 < 1-cutting x := sub_pos.mpr hp1
  have hq1 : 1-cutting x < 1 := by linarith only [hp0]
  have hlp := hp.log hp0.ne'
  have hlq := ((continuousAt_const (y := (1:ℝ))).sub hp).log hq0.ne'
  by_cases hm : m=0
  · simpa [excludedWidth,hm,width₀] using hw
  by_cases hn : m=1
  · have hden : -log (1-cutting x) ≠ 0 := neg_ne_zero.mpr (log_neg hq0 hq1).ne
    have hh := Real.continuous_exp.continuousAt.comp
      (hlog.sub ((hlog.neg.mul (hlp.neg.sub hlq.neg)).div hlq.neg hden))
    simpa [excludedWidth,hm,hn,firstExcluded,width₀,cutting] using hh
  · have hden : cutting x*(2-cutting x) ≠ 0 :=
      (mul_pos hp0 (by linarith only [hp1])).ne'
    have ht := (continuousAt_const (y := (2:ℝ))).sub hp
    have ha := (((continuousAt_const (y := (2:ℝ))).mul hp).sub
      (continuousAt_const (y := (1:ℝ)))).neg
    have hh := Real.continuous_exp.continuousAt.comp
      (hlog.sub ((ha.mul hlog.neg).div (hp.mul ht) hden))
    simpa [excludedWidth,hm,hn,secondExcluded,width₀,cutting] using hh

theorem goodBakerParams_open : IsOpen goodBakerParams := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hw : ContinuousAt width₁ x := by unfold width₁; fun_prop
  have hh (m : Fin 3) : width₁ x ≠ excludedWidth m x.1.1 :=
    fun hm => hx.2 (Set.mem_iUnion.mpr ⟨m,hm⟩)
  have h : ∀ᶠ y in 𝓝 x, ∀ m : Fin 3, width₁ y ≠ excludedWidth m y.1.1 :=
    Filter.eventually_all.mpr (fun m => (hw.ne_iff_eventually_ne
      (excludedWidth_continuousAt m hx.1.1)).mp (hh m))
  filter_upwards [bakerDomain_open.mem_nhds hx.1,h] with y hyD hy
  exact ⟨hyD, fun hb => by
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp (show y.1 ∈ badShapes from hb)
    exact hy m hm⟩

theorem bakerDomain_ae_good : ∀ᵐ x ∂(volume : Measure BakerSpace),
    x ∈ bakerDomain → x ∈ goodBakerParams := by
  exact (measure_eq_zero_iff_ae_notMem.mp badBakerParams_null).mono
    (fun _ hx hxD => ⟨hxD,hx⟩)

theorem bakerDomain_subset_closure_good : bakerDomain ⊆ closure goodBakerParams := by
  intro x hx
  refine mem_closure_iff.mpr (fun U hU hxU => ?_)
  by_contra h
  have hm : U ∩ bakerDomain ⊆ badBakerParams := by
    intro y hy
    by_contra hny
    exact h ⟨y,hy.1,hy.2,hny⟩
  have hp := (hU.inter bakerDomain_open).measure_pos (volume : Measure BakerSpace) ⟨x,hxU,hx⟩
  exact hp.ne' (measure_mono_null hm badBakerParams_null)

/-- Produce the costs from the actual widths; nondegeneracy follows by
ruling out each explicit excluded width in the original coordinates. -/
def costsOf (x : BakerSpace) (hx : x ∈ bakerDomain) : Params where
  p := cutting x
  a₀ := -log (width₀ x)
  a₁ := -log (width₁ x)
  p_pos := hx.1.1.1
  p_lt_one := hx.1.1.2
  a₀_pos := neg_pos.mpr (log_neg hx.1.2.1.1 hx.1.2.1.2)
  a₁_pos := neg_pos.mpr (log_neg hx.1.2.2.1 hx.1.2.2.2)

theorem goodBakerParams_nondegenerate {x : BakerSpace} (hx : x ∈ goodBakerParams) :
    (costsOf x hx.1).d ≠ 0 ∧ (costsOf x hx.1).K ≠ 0 ∧ (costsOf x hx.1).cubic ≠ 0 := by
  let P := costsOf x hx.1
  have hx0 : 0 < width₀ x := hx.1.1.2.1.1
  have hx1 : 0 < width₁ x := hx.1.1.2.2.1
  have hf : ∀ m : Fin 3, width₁ x ≠ excludedWidth m x.1.1 := by
    intro m hm
    exact hx.2 (Set.mem_iUnion.mpr ⟨m,hm⟩)
  have hD (t : ℝ) (ht : P.d = t) : width₁ x = exp (log (width₀ x)-t) := by
    have he : log (width₁ x) = log (width₀ x)-t := by
      change -log (width₁ x) - -log (width₀ x) = t at ht
      linarith only [ht]
    rw [← he,exp_log hx1]
  refine ⟨fun hz => hf 0 ?_,fun hK => hf 1 ?_,fun hΓ => hf 2 ?_⟩
  · have he := hD 0 hz
    simp [excludedWidth,← show width₀ x=x.1.1.2 from rfl,he,exp_log hx0]
  · exact hD _ ((first_eq P).mp hK)
  · exact hD _ ((second_eq P).mp hΓ)

#print axioms badBakerParams_null
#print axioms goodBakerParams_open
#print axioms bakerDomain_subset_closure_good
#print axioms goodBakerParams_nondegenerate

end
end FOY
