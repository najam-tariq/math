import NT.DynamicalSystems.BasinCrisis.CoupledEscapeCone
import NT.DynamicalSystems.BasinCrisis.Postcritical

namespace BasinCrisis

open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section

local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩

/-- Height band in the physical coordinates. -/
def physicalWindow (bottom top : ℝ) : Set State :=
  {p | p.2.2∈Icc bottom top}

def belowHeight (c : ℝ) : Set State := {p | p.2.2<c}

/-- The finite centre-sheet drift yields a single open escape
tube over the expanding coordinate. The other two coordinates
are not projected out of the map. Compactness of the full
physical band gives a tube uniform in angle and height. -/
theorem open_escape_tube_of_inward_sheet (F : State→State) (hF : Continuous F)
    (bottom top cutoff d : ℝ) (hd : 0<d)
    (hIn : MapsTo F (physicalWindow bottom top) (physicalWindow bottom top))
    (hSheet : ∀ x∈physicalWindow bottom top, x.1=0 → (F x).1=0)
    (hDown : ∀ x∈physicalWindow bottom top, x.1=0 → cutoff≤x.2.2 →
      (F x).2.2≤x.2.2-d) :
    ∃ (N : ℕ) (U : Set Circle), IsOpen U ∧ 0∈U ∧
      ∀ x∈physicalWindow bottom top, x.1∈U → ∃ k≤N, (F^[k]) x∈belowHeight cutoff := by
  obtain ⟨N,hN⟩ := sufficient_steps hd (top-cutoff)
  let W := physicalWindow bottom top
  let low := belowHeight cutoff
  let E : Set State := ⋃ k : Fin (N+1), (F^[k.val]) ⁻¹' low
  have hLow : IsOpen low := isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
  have hE : IsOpen E := isOpen_iUnion fun k => hLow.preimage (hF.iterate k.val)
  have hSheetGoal (x : State) (hx : x∈W) (hx₀ : x.1=0) : x∈E := by
    by_contra hno
    let a (j : ℕ) := ((F^[j]) x).2.2
    have hB (j : ℕ) : (F^[j]) x∈W := (hIn.iterate j) hx
    have hX (j : ℕ) : ((F^[j]) x).1=0 := by
      induction j with
      | zero => exact hx₀
      | succ j ih => rw [iterate_succ_apply']; exact hSheet _ (hB j) ih
    have hHigh (j : ℕ) (hj : j≤N) : cutoff≤a j := by
      by_contra! hh
      exact hno (mem_iUnion.mpr ⟨⟨j,by omega⟩,hh⟩)
    have hDrop (j : ℕ) (hj : j<N) : a (j+1)≤a j-d := by
      change ((F^[j+1]) x).2.2≤((F^[j]) x).2.2-d
      rw [iterate_succ_apply']
      exact hDown _ (hB j) (hX j) (hHigh j hj.le)
    have hDrift := finite_drift d hDrop
    change a N≤x.2.2-(N:ℝ)*d at hDrift
    have hTop : x.2.2≤top := hx.2
    linarith only [hDrift,hHigh N le_rfl,hTop,hN]
  have hW : IsCompact W := by
    have hEq : W=(univ : Set Circle) ×ˢ ((univ : Set Circle) ×ˢ Icc bottom top) := by
      ext x
      simp [W,physicalWindow]
    rw [hEq]
    exact isCompact_univ.prod (isCompact_univ.prod isCompact_Icc)
  let bad := Prod.fst '' (W \ E)
  have hBad : IsClosed bad :=
    ((hW.diff hE).image continuous_fst).isClosed
  have h0 : (0:Circle)∉bad := by
    rintro ⟨x,hx,hx₀⟩
    exact hx.2 (hSheetGoal x hx.1 hx₀)
  refine ⟨N,badᶜ,hBad.isOpen_compl,h0,?_⟩
  intro x hx hx'
  have he : x∈E := by
    by_contra h
    exact hx' ⟨x,⟨hx,h⟩,rfl⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp he
  exact ⟨k.val,by omega,hk⟩

abbrev LiftState := ℝ×(ℝ×ℝ)

def liftProjection (x : LiftState) : State :=
  ((x.1:Circle),(x.2.1:Circle),x.2.2)

private theorem integer_translate_in_open_tube {U : Set Circle} (hU : IsOpen U) (h0 : 0∈U) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ≤1/2 ∧
      ∀ j : ℤ, ∀ x∈Ioo (j:ℝ) ((j:ℝ)+ρ), (x:Circle)∈U := by
  let q : ℝ→Circle := (↑)
  have hO : IsOpen (q ⁻¹' U) := hU.preimage (AddCircle.continuous_mk' (p := 1))
  have hO₀ : (0:ℝ)∈q ⁻¹' U := by simpa only [mem_preimage,q,AddCircle.coe_zero] using h0
  obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hO₀)
  let ρ := min (r/2) (1/2)
  refine ⟨ρ,lt_min (half_pos hr) (by norm_num),min_le_right _ _,?_⟩
  intro j x hx
  have hd : x-(j:ℝ)∈Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (sub_pos.mpr hx.1)]
    have hρ : ρ≤r/2 := min_le_left _ _
    linarith only [hx.2,hρ,hr]
  have h := hSub hd
  change (((x-(j:ℝ)):ℝ):Circle)∈U at h
  have hj : (((j:ℤ):ℝ):Circle)=0 := by
    apply (AddCircle.coe_eq_zero_iff _).2
    exact ⟨j,by simp [zsmul_eq_mul]⟩
  rwa [AddCircle.coe_sub,hj,sub_zero] at h

set_option maxHeartbeats 650000 in
/-- Full-feedback postcritical escape on each initial horizontal
fiber. The hypotheses are the actual inward band, centre-sheet
drift, and explicit derivative inequalities for a coupled lift.
No skew-product or measure assumption on its expanding output
is involved. -/
theorem coupled_postcritical_ae_horizontal
    (F : State→State) (hF : Continuous F) (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L)
    (hLift : Semiconj liftProjection L F) (bottom top cutoff d : ℝ) (hd : 0<d)
    (hIn : MapsTo F (physicalWindow bottom top) (physicalWindow bottom top))
    (hLow : MapsTo F (physicalWindow bottom top ∩ belowHeight cutoff) (physicalWindow bottom top ∩ belowHeight cutoff))
    (hSheet : ∀ x∈physicalWindow bottom top, x.1=0 → (F x).1=0)
    (hDown : ∀ x∈physicalWindow bottom top, x.1=0 → cutoff≤x.2.2 →
      (F x).2.2≤x.2.2-d)
    {Λ A B H : ℝ}
    (hCone : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow bottom top) Λ A B H)
    (θ : Circle) (z : ℝ) (hz : z∈Icc bottom top) :
    ∀ᵐ x ∂(volume : Measure Circle), ∃ N : ℕ, ∀ n≥N,
      (F^[n]) (x,θ,z)∈belowHeight cutoff := by
  obtain ⟨N,U,hU,h0,hTube⟩ := open_escape_tube_of_inward_sheet F hF bottom top cutoff d hd hIn hSheet hDown
  obtain ⟨ρ,hρ,hρ₁,hρU⟩ := integer_translate_in_open_tube hU h0
  obtain ⟨θ',_,hθ'⟩ := AddCircle.eq_coe_Ico θ
  let w := (θ',z)
  let g (n : ℕ) (t : ℝ) := (((L^[n]) (t,w))).1
  have hProj (n : ℕ) (t : ℝ) :
      liftProjection ((L^[n]) (t,w))=(F^[n]) ((t:Circle),θ,z) := by
    rw [hLift.iterate_right n]
    change (F^[n]) ((t:Circle),(θ':Circle),z)=(F^[n]) ((t:Circle),θ,z)
    rw [hθ']
  have hTraj (n : ℕ) (t : ℝ) : (L^[n]) (t,w)∈liftProjection ⁻¹' physicalWindow bottom top := by
    change liftProjection ((L^[n]) (t,w))∈physicalWindow bottom top
    rw [hProj]
    exact (hIn.iterate n) hz
  obtain ⟨J,D,hD,hG₀,hG,hStep,hExp,hDist⟩ := lifted_horizontal_jacobian L hL hCone w hTraj
  let Survivor : Set Circle := {x | ∀ n : ℕ, (F^[n]) (x,θ,z)∉belowHeight cutoff}
  have hSurvivor : MeasurableSet Survivor := by
    have hS : Survivor=⋂ n : ℕ, ((fun x : Circle => (F^[n]) (x,θ,z)) ⁻¹' belowHeight cutoff)ᶜ := by
      ext x
      simp [Survivor]
    rw [hS]
    exact MeasurableSet.iInter fun n =>
      ((isOpen_lt (continuous_snd.comp continuous_snd) continuous_const).preimage
        ((hF.iterate n).comp (continuous_id.prodMk continuous_const))).measurableSet.compl
  let q : ℝ→Circle := (↑)
  let S := q ⁻¹' Survivor
  have hS : MeasurableSet S := hSurvivor.preimage (AddCircle.continuous_mk' (p := 1)).measurable
  have hEscape (n : ℕ) (_ : n≥0) (j : ℤ) (t : ℝ)
      (ht : g n t∈Ioo (j:ℝ) ((j:ℝ)+ρ)) : t∉S := by
    intro htS
    have hPhys := (hIn.iterate n) (show ((t:Circle),θ,z)∈physicalWindow bottom top from hz)
    have hHere : ((F^[n]) ((t:Circle),θ,z)).1∈U := by
      have hh : ((g n t:ℝ):Circle)∈U := hρU j (g n t) ht
      exact (congrArg Prod.fst (hProj n t)) ▸ hh
    obtain ⟨k,_,hk⟩ := hTube _ hPhys hHere
    apply htS (k+n)
    rwa [iterate_add_apply]
  have hNull : volume S=0 := survivor_measure_zero_of_horizontal_jacobian S hS g J
    hCone.expander hD hρ hρ₁ hG₀ hG hStep hExp hDist 0 hEscape
  have hNullC : volume Survivor=0 := by
    rw [AddCircle.add_projection_respects_measure (T := (1:ℝ)) 0 hSurvivor]
    exact measure_mono_null inter_subset_left hNull
  have hAE : ∀ᵐ x ∂(volume : Measure Circle), x∉Survivor := ae_iff.2 (by simpa using hNullC)
  filter_upwards [hAE] with x hx
  change ¬(∀ n : ℕ, (F^[n]) (x,θ,z)∉belowHeight cutoff) at hx
  push_neg at hx
  obtain ⟨n,hn⟩ := hx
  refine ⟨n,fun j hj => ?_⟩
  have he := ((hLow.iterate (j-n)) ⟨(hIn.iterate n) (show (x,θ,z)∈physicalWindow bottom top from hz),hn⟩).2
  rwa [←iterate_add_apply,Nat.sub_add_cancel hj] at he

/-- Fubini gives ambient almost-sure escape on the full physical
band from the horizontal coupled result. The survivor set is a
measurable countable intersection; no conditional densities are
assumed for a measure on a chaotic component. -/
theorem coupled_postcritical_ae_on_band
    (F : State→State) (hF : Continuous F) (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L)
    (hLift : Semiconj liftProjection L F) (bottom top cutoff d : ℝ) (hd : 0<d)
    (hIn : MapsTo F (physicalWindow bottom top) (physicalWindow bottom top))
    (hLow : MapsTo F (physicalWindow bottom top ∩ belowHeight cutoff) (physicalWindow bottom top ∩ belowHeight cutoff))
    (hSheet : ∀ x∈physicalWindow bottom top, x.1=0 → (F x).1=0)
    (hDown : ∀ x∈physicalWindow bottom top, x.1=0 → cutoff≤x.2.2 →
      (F x).2.2≤x.2.2-d)
    {Λ A B H : ℝ}
    (hCone : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow bottom top) Λ A B H) :
    ∀ᵐ x ∂((volume : Measure State).restrict (physicalWindow bottom top)),
      ∃ N : ℕ, ∀ n≥N, (F^[n]) x∈belowHeight cutoff := by
  let μ : Measure Circle := volume
  let ν : Measure (Circle×ℝ) := volume
  let W := physicalWindow bottom top
  let S : Set State := W∩⋂ n : ℕ, ((F^[n]) ⁻¹' belowHeight cutoff)ᶜ
  have hW : MeasurableSet W := measurableSet_Icc.preimage (measurable_snd.comp measurable_snd)
  have hOpen : IsOpen (belowHeight cutoff) := isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
  have hS : MeasurableSet S := hW.inter
    (MeasurableSet.iInter (fun n => (hOpen.preimage (hF.iterate n)).measurableSet.compl))
  let V : Set ((Circle×ℝ)×Circle) := Prod.swap ⁻¹' S
  have hV : MeasurableSet V := hS.preimage measurable_swap
  have hVolV : ν.prod μ V=0 := by
    apply Measure.measure_prod_null_of_ae_null hV
    filter_upwards with z
    change μ (Prod.mk z ⁻¹' V)=0
    by_cases hz : z.2∈Icc bottom top
    · have hAE := coupled_postcritical_ae_horizontal F hF L hL hLift bottom top cutoff d hd
        hIn hLow hSheet hDown hCone z.1 z.2 hz
      have ha : ∀ᵐ x ∂μ, x∉Prod.mk z ⁻¹' V := by
        filter_upwards [hAE] with x hx hBad
        obtain ⟨N,hN⟩ := hx
        have hs : (x,z)∈S := hBad
        exact (mem_iInter.mp hs.2 N) (hN N le_rfl)
      simpa only [not_not] using ae_iff.1 ha
    · apply measure_mono_null (t := ∅) _ measure_empty
      intro x hx
      have hs : (x,z)∈S := hx
      exact (hz hs.1).elim
  have hVolS : (volume : Measure State) S=0 := by
    have hEq := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).measure_preimage hS.nullMeasurableSet
    exact hEq.symm.trans hVolV
  apply (ae_restrict_iff' hW).2
  filter_upwards [show ∀ᵐ x ∂(volume : Measure State), x∉S from ae_iff.2 (by simpa using hVolS)]
    with x hx hPhys
  have hHit : ∃ n : ℕ, (F^[n]) x∈belowHeight cutoff := by
    by_contra! hn
    exact hx ⟨hPhys,mem_iInter.2 hn⟩
  obtain ⟨n,hn⟩ := hHit
  refine ⟨n,fun j hj => ?_⟩
  have he := ((hLow.iterate (j-n)) ⟨(hIn.iterate n) hPhys,hn⟩).2
  rwa [←iterate_add_apply,Nat.sub_add_cancel hj] at he

#print axioms open_escape_tube_of_inward_sheet
#print axioms coupled_postcritical_ae_horizontal
#print axioms coupled_postcritical_ae_on_band

end
end BasinCrisis
