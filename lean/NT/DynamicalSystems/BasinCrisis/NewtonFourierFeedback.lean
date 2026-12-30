import NT.DynamicalSystems.BasinCrisis.NewtonFourierCoefficientNeighborhood
import NT.DynamicalSystems.BasinCrisis.ExactPhysicalQuotient

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Function Metric Real
open scoped Topology
noncomputable section

/-- Independent modes for the directed cycle angle to fast, height
to angle, and fast to height. The five input frequencies are ordered
as angle, fast, height, and the two passive parameters. -/
def physicalFeedbackModes : Fin 3 → NewtonFourierMode :=
  ![⟨![1,0,0,0,0],false,(0,1,0)⟩,
    ⟨![0,0,1,0,0],false,(1,0,0)⟩,
    ⟨![0,1,0,0,0],false,(0,0,1)⟩]

theorem FourierCoefficientLift_feedback_eq (k : ℕ) (δ ε η : ℝ)
    (c : Fin 3 → ℝ) (p : PhysicalSheetInput) :
    FourierCoefficientLift k δ ε η physicalFeedbackModes c p=
      physicalReferenceFamily k δ ε η p+
        (c 0*Real.sin (2*π*p.1.1.1), c 1*Real.sin (2*π*p.1.1.2),
          c 2*Real.sin (2*π*p.2)) := by
  rw [FourierCoefficientLift_eq]
  simp [physicalFourierPerturbation,Fin.sum_univ_three,NewtonFourierMode.physical,
    modeRealArgument,modeRealCoordinate,physicalFeedbackModes,Fin.sum_univ_five,
    Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul,mul_assoc]

/-- With passive parameters fixed arbitrarily, each dynamical
coordinate feeds into the next one in a directed cycle. The three
pairs deliberately change only a single input coordinate. -/
def PhysicalFeedbackCycle (L : PhysicalSheetInput→LiftState) : Prop :=
  ∀ μ ν : ℝ,
    (L (((1/4,0),(μ,ν)),0)).1 ≠ (L (((-1/4,0),(μ,ν)),0)).1 ∧
    (L (((0,1/4),(μ,ν)),0)).2.1 ≠ (L (((0,-1/4),(μ,ν)),0)).2.1 ∧
    (L (((0,0),(μ,ν)),1/4)).2.2 ≠ (L (((0,0),(μ,ν)),-1/4)).2.2

theorem FourierCoefficientLift_feedback_differences (k : ℕ) (δ ε η : ℝ)
    (c : Fin 3 → ℝ) (μ ν : ℝ) :
    let L := FourierCoefficientLift k δ ε η physicalFeedbackModes c
    (L (((1/4,0),(μ,ν)),0)).1-(L (((-1/4,0),(μ,ν)),0)).1=2*c 0 ∧
    (L (((0,1/4),(μ,ν)),0)).2.1-(L (((0,-1/4),(μ,ν)),0)).2.1=2*c 1 ∧
    (L (((0,0),(μ,ν)),1/4)).2.2-(L (((0,0),(μ,ν)),-1/4)).2.2=2*c 2 := by
  dsimp only
  simp only [FourierCoefficientLift_feedback_eq,Prod.fst_add,Prod.snd_add]
  have h₁ : 2*π*(1/4:ℝ)=π/2 := by ring
  have h₂ : 2*π*(-1/4:ℝ)=-(π/2) := by ring
  have hCos : Real.cos (-(π/2))=Real.cos (π/2) := Real.cos_neg _
  have hSin : Real.sin (-(π/2))= -1 := by rw [Real.sin_neg,Real.sin_pi_div_two]
  simp only [h₁,h₂,hSin,Real.sin_pi_div_two,mul_one,mul_neg]
  refine ⟨?_,?_,?_⟩
  · simp only [physicalReferenceFamily,mul_zero,zero_add]
    ring
  · change (referenceCenterLift δ ν ε η μ (0,0,1/4)).1+c 1-
      ((referenceCenterLift δ ν ε η μ (0,0,-1/4)).1+-(c 1))=2*c 1
    have hh : (referenceCenterLift δ ν ε η μ (0,0,1/4)).1=
        (referenceCenterLift δ ν ε η μ (0,0,-1/4)).1 := rfl
    rw [hh]
    ring
  · change (referenceCenterLift δ ν ε η μ (1/4,0,0)).2+c 2-
      ((referenceCenterLift δ ν ε η μ (-1/4,0,0)).2+-(c 2))=2*c 2
    have hh : (referenceCenterLift δ ν ε η μ (1/4,0,0)).2=
        (referenceCenterLift δ ν ε η μ (-1/4,0,0)).2 := by
      simp only [referenceCenterLift,h₁,h₂,hCos]
    rw [hh]
    ring

theorem FourierCoefficientLift_feedback_cycle (k : ℕ) (δ ε η : ℝ)
    {c : Fin 3 → ℝ} (hc : ∀ i, c i≠0) :
    PhysicalFeedbackCycle (FourierCoefficientLift k δ ε η physicalFeedbackModes c) := by
  intro μ ν
  obtain ⟨h₀,h₁,h₂⟩ := FourierCoefficientLift_feedback_differences k δ ε η c μ ν
  exact ⟨fun h => hc 0 (by linarith only [h,h₀]),fun h => hc 1 (by linarith only [h,h₁]),
    fun h => hc 2 (by linarith only [h,h₂])⟩

/-- A coefficient neighborhood of zero contains a nonempty open
set of coefficients for which all three feedback links are present. -/
theorem open_feedback_coefficient_subset {U : Set (Fin 3 → ℝ)}
    (hU : IsOpen U) (h0 : 0∈U) :
    ∃ V : Set (Fin 3 → ℝ), IsOpen V ∧ V.Nonempty ∧ V⊆U ∧ ∀ c∈V, ∀ i, c i≠0 := by
  let V := U∩⋂ i : Fin 3, {c : Fin 3 → ℝ | c i≠0}
  have hOpen : IsOpen V := hU.inter (isOpen_iInter_of_finite
    (fun i => isOpen_ne_fun (continuous_apply i) continuous_const))
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hU (0 : Fin 3 → ℝ) h0
  let c : Fin 3→ℝ := fun _ => r/2
  have hc : c∈U := by
    apply hBall
    rw [Metric.mem_ball, dist_zero_right]
    change ‖fun _ : Fin 3 => r/2‖<r
    exact ((pi_norm_const_le (ι:=Fin 3) (r/2)).trans_eq (Real.norm_of_nonneg (half_pos hr).le)).trans_lt
      (half_lt_self hr)
  exact ⟨V,hOpen,⟨c,hc,mem_iInter.mpr (fun _ => (half_pos hr).ne')⟩,inter_subset_left,
    fun c hc i => mem_iInter.mp hc.2 i⟩

/-- A directed feedback cycle also on the physical quotient, with
the passive pair held fixed. In particular the differences in
the two circle coordinates are not just deck displacements. -/
def QuotientFeedbackCycle (F : State→State) : Prop :=
  (F (0,((1/4:ℝ):Circle),0)).1≠(F (0,((-1/4:ℝ):Circle),0)).1 ∧
  (F (0,0,1/4)).2.1≠(F (0,0,-1/4)).2.1 ∧
  (F (((1/4:ℝ):Circle),0,0)).2.2≠(F (((-1/4:ℝ):Circle),0,0)).2.2

/-- Freeze the original physical map at its actual parameter pair. -/
def frozenFeedbackLift (L : PhysicalSheetInput→LiftState) (μ ν : ℝ) : LiftState→LiftState :=
  barrierFixedMap (μ,ν) (physicalSheetMap L)

theorem frozenFeedbackLift_apply (L : PhysicalSheetInput→LiftState)
    (μ ν : ℝ) (p : LiftState) :
    frozenFeedbackLift L μ ν p=L (((p.2.1,p.2.2),(μ,ν)),p.1) := rfl

theorem frozenFeedbackLift_exact_deck
    {L : PhysicalSheetInput→LiftState} {m : ℤ}
    (hX : ∀ p, L (p+(0,1))=L p+((m:ℝ),0,0))
    (hΘ : ∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0))
    (μ ν : ℝ) : ExactPhysicalDeck (frozenFeedbackLift L μ ν) m := by
  apply exactPhysicalDeck_of_unit_shifts
  · rintro ⟨x,θ,z⟩
    simpa only [frozenFeedbackLift_apply,Prod.mk_add_mk,add_zero] using
      hX (((θ,z),(μ,ν)),x)
  · rintro ⟨x,θ,z⟩
    simpa only [frozenFeedbackLift_apply,physicalSheetPhaseDeck,Prod.mk_add_mk,add_zero] using
      hΘ (((θ,z),(μ,ν)),x)

private theorem circle_ne_of_short_positive_difference {a b : ℝ}
    (h₀ : 0<a-b) (h₁ : a-b≤1/2) : (a:Circle)≠b := by
  intro h
  have hh : ‖((a-b:ℝ):Circle)‖=|a-b| :=
    (AddCircle.norm_coe_eq_abs_iff (p:=1) one_ne_zero).2
      (by simpa only [abs_one,abs_of_pos h₀] using h₁)
  rw [AddCircle.coe_sub,h,sub_self,norm_zero,abs_of_pos h₀] at hh
  exact h₀.ne' hh.symm

theorem FourierCoefficientLift_quotient_feedback (k : ℕ) (δ ε η : ℝ)
    {c : Fin 3→ℝ} (hc : ∀ i, c i∈Ioo 0 (1/4:ℝ))
    (μ ν : ℝ) :
    QuotientFeedbackCycle
      (quotientPhysicalLift (frozenFeedbackLift (FourierCoefficientLift k δ ε η physicalFeedbackModes c) μ ν)) := by
  let L := FourierCoefficientLift k δ ε η physicalFeedbackModes c
  let T := frozenFeedbackLift L μ ν
  have hX (p : PhysicalSheetInput) : L (p+(0,1))=L p+((((4*(k:ℤ)+1):ℤ):ℝ),0,0) := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one] using
      (FourierCoefficientLift_decks k δ ε η physicalFeedbackModes c).2 p
  have hDeck := frozenFeedbackLift_exact_deck hX
    (FourierCoefficientLift_decks k δ ε η physicalFeedbackModes c).1 μ ν
  obtain ⟨h₀,h₁,h₂⟩ := FourierCoefficientLift_feedback_differences k δ ε η c μ ν
  have hneq₀ : ((T (0,1/4,0)).1:Circle)≠(T (0,-1/4,0)).1 :=
    circle_ne_of_short_positive_difference
      (by rw [show (T (0,1/4,0)).1-(T (0,-1/4,0)).1=2*c 0 from h₀]; positivity [(hc 0).1])
      (by rw [show (T (0,1/4,0)).1-(T (0,-1/4,0)).1=2*c 0 from h₀]; linarith only [(hc 0).2])
  have hneq₁ : ((T (0,0,1/4)).2.1:Circle)≠(T (0,0,-1/4)).2.1 :=
    circle_ne_of_short_positive_difference
      (by rw [show (T (0,0,1/4)).2.1-(T (0,0,-1/4)).2.1=2*c 1 from h₁]; positivity [(hc 1).1])
      (by rw [show (T (0,0,1/4)).2.1-(T (0,0,-1/4)).2.1=2*c 1 from h₁]; linarith only [(hc 1).2])
  have hneq₂ : (T (1/4,0,0)).2.2≠(T (-1/4,0,0)).2.2 := by
    intro h
    change (T (1/4,0,0)).2.2-(T (-1/4,0,0)).2.2=2*c 2 at h₂
    linarith only [h,h₂,(hc 2).1]
  have hproj (p : LiftState) : quotientPhysicalLift T (liftProjection p)=liftProjection (T p) :=
    (quotientPhysicalLift_semiconj hDeck p).symm
  change QuotientFeedbackCycle (quotientPhysicalLift T)
  refine ⟨?_,?_,?_⟩
  · have e₁ : liftProjection (0,1/4,0)=(0,((1/4:ℝ):Circle),0) := by simp [liftProjection]
    have e₂ : liftProjection (0,-1/4,0)=(0,((-1/4:ℝ):Circle),0) := by simp [liftProjection]
    rw [←e₁,←e₂,hproj,hproj]
    exact hneq₀
  · have e₁ : liftProjection (0,0,1/4)=(0,0,1/4) := by simp [liftProjection]
    have e₂ : liftProjection (0,0,-1/4)=(0,0,-1/4) := by simp [liftProjection]
    rw [←e₁,←e₂,hproj,hproj]
    exact hneq₁
  · have e₁ : liftProjection (1/4,0,0)=(((1/4:ℝ):Circle),0,0) := by simp [liftProjection]
    have e₂ : liftProjection (-1/4,0,0)=(((-1/4:ℝ):Circle),0,0) := by simp [liftProjection]
    rw [←e₁,←e₂,hproj,hproj]
    exact hneq₂

/-- The feedback coefficients can be taken strictly between zero
and one quarter inside every open neighborhood of zero. -/
theorem open_small_feedback_coefficient_subset {U : Set (Fin 3 → ℝ)}
    (hU : IsOpen U) (h0 : 0∈U) :
    ∃ V : Set (Fin 3 → ℝ), IsOpen V ∧ V.Nonempty ∧ V⊆U ∧
      ∀ c∈V, ∀ i, c i∈Ioo 0 (1/4:ℝ) := by
  let V := U∩⋂ i : Fin 3, (fun c : Fin 3 → ℝ => c i) ⁻¹' Ioo 0 (1/4:ℝ)
  have hOpen : IsOpen V := hU.inter (isOpen_iInter_of_finite
    (fun i => isOpen_Ioo.preimage (continuous_apply i)))
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hU (0 : Fin 3 → ℝ) h0
  let d := min (r/2) (1/8)
  have hd : 0<d := lt_min (half_pos hr) (by norm_num)
  let c : Fin 3→ℝ := fun _ => d
  have hc : c∈U := by
    apply hBall
    rw [Metric.mem_ball,dist_zero_right]
    change ‖fun _ : Fin 3 => d‖<r
    exact ((pi_norm_const_le (ι:=Fin 3) d).trans_eq (Real.norm_of_nonneg hd.le)).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hr))
  exact ⟨V,hOpen,⟨c,hc,mem_iInter.mpr (fun _ => ⟨hd,(min_le_right _ _).trans_lt (by norm_num)⟩)⟩,
    inter_subset_left,fun c hc i => mem_iInter.mp hc.2 i⟩


/-- Agreement on just the indicated dynamical coordinates. -/
def agreesOnPhysicalCoordinates (I : Set (Fin 3)) (p q : State) : Prop :=
  (0∈I → p.1=q.1) ∧ (1∈I → p.2.1=q.2.1) ∧ (2∈I → p.2.2=q.2.2)

def autonomousPhysicalCoordinates (F : State→State) (I : Set (Fin 3)) : Prop :=
  ∀ p q, agreesOnPhysicalCoordinates I p q → agreesOnPhysicalCoordinates I (F p) (F q)

theorem QuotientFeedbackCycle.no_proper_autonomous_coordinates
    {F : State→State} (h : QuotientFeedbackCycle F) {I : Set (Fin 3)} (hI : I.Nonempty)
    (hProper : I≠univ) : ¬autonomousPhysicalCoordinates F I := by
  intro hAut
  have h01 (h0 : (0:Fin 3)∈I) : (1:Fin 3)∈I := by
    by_contra h1
    exact h.1 ((hAut (0,((1/4:ℝ):Circle),0) (0,((-1/4:ℝ):Circle),0)
      ⟨fun _ => rfl,fun h => False.elim (h1 h),fun _ => rfl⟩).1 h0)
  have h12 (h1 : (1:Fin 3)∈I) : (2:Fin 3)∈I := by
    by_contra h2
    exact h.2.1 ((hAut (0,0,1/4) (0,0,-1/4)
      ⟨fun _ => rfl,fun _ => rfl,fun h => False.elim (h2 h)⟩).2.1 h1)
  have h20 (h2 : (2:Fin 3)∈I) : (0:Fin 3)∈I := by
    by_contra h0
    exact h.2.2 ((hAut (((1/4:ℝ):Circle),0,0) (((-1/4:ℝ):Circle),0,0)
      ⟨fun h => False.elim (h0 h),fun _ => rfl,fun _ => rfl⟩).2.2 h2)
  obtain ⟨i,hi⟩ := hI
  have h0 : (0:Fin 3)∈I := by
    fin_cases i
    · exact hi
    · exact h20 (h12 hi)
    · exact h20 hi
  apply hProper
  exact eq_univ_of_forall (fun i => by
    fin_cases i
    · exact h0
    · exact h01 h0
    · exact h12 (h01 h0))

#print axioms FourierCoefficientLift_feedback_cycle
#print axioms open_feedback_coefficient_subset
#print axioms FourierCoefficientLift_quotient_feedback
#print axioms open_small_feedback_coefficient_subset
#print axioms QuotientFeedbackCycle.no_proper_autonomous_coordinates

end
end CoupledNewtonData
end BasinCrisis
