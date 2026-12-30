import NT.DynamicalSystems.BasinCrisis.NewtonGaugeReferenceAmbient

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function Filter
open scoped Topology ComplexConjugate
noncomputable section

/-- Chosen once, before the physical perturbation. The same
analytic coordinates and inverse act on the perturbed and
unperturbed lifts. -/
structure NewtonGaugeCoordinates (m δ : ℝ) where
  source : Set NewtonParameterizedState
  inverse : NewtonParameterizedState→NewtonParameterizedState
  open_source : IsOpen source
  open_image : IsOpen (complexReferenceGauge m δ '' source)
  phase_analytic : AnalyticOnNhd ℂ (complexReferenceGauge m δ) source
  inverse_analytic : AnalyticOnNhd ℂ inverse (complexReferenceGauge m δ '' source)
  left_inv : LeftInvOn inverse (complexReferenceGauge m δ) source
  right_inv : RightInvOn inverse (complexReferenceGauge m δ) (complexReferenceGauge m δ '' source)
  source_deck_iff : ∀ p, p+newtonAmbientDeck∈source ↔ p∈source
  source_star : ∀ p∈source, star p∈source

private theorem newtonGaugeDeck_star : star newtonAmbientDeck=newtonAmbientDeck := by
  simp [newtonAmbientDeck,newtonTangentUnit,Prod.star_def]

theorem referenceGauge_common_coordinates {m : ℝ} (hm : 1 < m) (δ W : ℝ)
    {S : Set ℝ} (hS : IsCompact S) :
    ∃ C : NewtonGaugeCoordinates m δ, ∀ ν∈S, ∀ θ∈fourierStrip W, ∀ z μ : ℂ,
      (((θ,0,z),μ,(ν:ℂ)):NewtonParameterizedState)∈C.source := by
  obtain ⟨r,hr,V,hV,hIncl,hU,hTG,hImage,J,hJ,hL,hR⟩ :=
    complexReferenceGauge_uniform_analytic_inverse hm δ W hS
  let T := complexReferenceGauge m δ
  let U := referenceGaugeTube W r V
  let U' := U ∩ star ⁻¹' U
  let B := T '' U'
  have hUi : ∀ p : NewtonParameterizedState, p+newtonAmbientDeck∈U ↔ p∈U := by
    intro p
    change (p.1.1+1∈fourierStrip W ∧ ‖p.1.2.1+0‖<r ∧ p.2.2+0∈V) ↔
      p.1.1∈fourierStrip W ∧ ‖p.1.2.1‖<r ∧ p.2.2∈V
    simp [fourierStrip]
  have hUd : ∀ p : NewtonParameterizedState, p+newtonAmbientDeck∈U' ↔ p∈U' := by
    intro p
    change (p+newtonAmbientDeck∈U ∧ star (p+newtonAmbientDeck)∈U) ↔ p∈U ∧ star p∈U
    simp only [star_add,newtonGaugeDeck_star,hUi]
  have hTB : B⊆T '' U := image_mono inter_subset_left
  have hB : B=(T '' U) ∩ J ⁻¹' U' := by
    ext y
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,hp.1,rfl⟩,by change J (T p)∈U'; rwa [hL hp.1]⟩
    · intro h
      exact ⟨J y,h.2,hR h.1⟩
  have hU' : IsOpen U' := hU.inter (hU.preimage continuous_star)
  have hBopen : IsOpen B := by rw [hB]; exact hJ.continuousOn.isOpen_inter_preimage hImage hU'
  refine ⟨⟨U',J,hU',hBopen,hTG.mono inter_subset_left,hJ.mono hTB,
    (fun p hp => hL hp.1),(fun y hy => hR (hTB hy)),hUd,?_⟩,?_⟩
  · intro p hp
    exact ⟨hp.2,by simpa only [mem_preimage,star_star] using hp.1⟩
  · intro ν hν θ hθ z μ
    have hνV := hIncl (mem_image_of_mem _ hν)
    refine ⟨⟨hθ,by simpa only [norm_zero] using hr,hνV⟩,?_⟩
    change star (((θ,0,z),μ,(ν:ℂ)):NewtonParameterizedState)∈U
    refine ⟨?_,?_,?_⟩
    · change |(star θ).im| < W
      simpa using hθ
    · simpa only [Prod.star_def,star_zero,norm_zero] using hr
    · simpa only [Prod.star_def,Complex.star_def,Complex.conj_ofReal] using hνV

namespace NewtonGaugeCoordinates

variable {m δ : ℝ} (C : NewtonGaugeCoordinates m δ)

theorem inverse_mem_source {q : NewtonParameterizedState}
    (hq : q∈complexReferenceGauge m δ '' C.source) : C.inverse q∈C.source := by
  obtain ⟨p,hp,rfl⟩ := hq
  rwa [C.left_inv hp]

theorem gauge_image_deck_iff (q : NewtonParameterizedState) :
    q+newtonAmbientDeck∈complexReferenceGauge m δ '' C.source ↔
      q∈complexReferenceGauge m δ '' C.source := by
  constructor
  · rintro ⟨p,hp,he⟩
    have hD : (p-newtonAmbientDeck)+newtonAmbientDeck=p := sub_add_cancel _ _
    refine ⟨p-newtonAmbientDeck,(C.source_deck_iff _).mp (hD.symm ▸ hp),?_⟩
    have he' := complexReferenceGauge_deck m δ (p-newtonAmbientDeck)
    rw [hD,he] at he'
    exact (add_right_cancel he').symm
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p+newtonAmbientDeck,(C.source_deck_iff _).mpr hp,complexReferenceGauge_deck m δ p⟩

theorem gauge_image_star {q : NewtonParameterizedState}
    (hq : q∈complexReferenceGauge m δ '' C.source) :
    star q∈complexReferenceGauge m δ '' C.source := by
  obtain ⟨p,hp,rfl⟩ := hq
  exact ⟨star p,C.source_star p hp,complexReferenceGauge_star m δ p⟩

theorem inverse_deck {q : NewtonParameterizedState}
    (hq : q∈complexReferenceGauge m δ '' C.source) :
    C.inverse (q+newtonAmbientDeck)=C.inverse q+newtonAmbientDeck := by
  obtain ⟨p,hp,rfl⟩ := hq
  rw [←complexReferenceGauge_deck,C.left_inv ((C.source_deck_iff p).mpr hp),C.left_inv hp]

theorem inverse_star {q : NewtonParameterizedState}
    (hq : q∈complexReferenceGauge m δ '' C.source) :
    C.inverse (star q)=star (C.inverse q) := by
  obtain ⟨p,hp,rfl⟩ := hq
  rw [←complexReferenceGauge_star,C.left_inv (C.source_star _ hp),C.left_inv hp]

end NewtonGaugeCoordinates

/-- Temporarily adjoin the two unchanged physical parameters
when composing with the shear coordinates. -/
def _root_.BasinCrisis.NewtonDeckAmbient.passiveLift (A : NewtonDeckAmbient) (p : NewtonParameterizedState) :
    NewtonParameterizedState := (A.G p,p.2)

theorem _root_.BasinCrisis.NewtonDeckAmbient.passiveLift_analytic (A : NewtonDeckAmbient) :
    AnalyticOnNhd ℂ A.passiveLift A.tube := by
  intro p hp
  exact (A.analytic p hp).prod ((ContinuousLinearMap.snd ℂ NewtonFrameVec (ℂ × ℂ)).analyticAt p)

theorem _root_.BasinCrisis.NewtonDeckAmbient.passiveLift_deck (A : NewtonDeckAmbient)
    {p : NewtonParameterizedState} (hp : p∈A.tube) :
    A.passiveLift (p+newtonAmbientDeck)=A.passiveLift p+newtonAmbientDeck := by
  unfold NewtonDeckAmbient.passiveLift
  rw [A.deckValue p hp]
  rfl

theorem _root_.BasinCrisis.NewtonDeckAmbient.passiveLift_star {A : NewtonDeckAmbient} (hA : NewtonAmbientReal A)
    {p : NewtonParameterizedState} (hp : p∈A.tube) :
    A.passiveLift (star p)=star (A.passiveLift p) := by
  change (A.G (star p),star p.2)=_
  rw [hA.value p hp]
  rfl

namespace NewtonGaugeCoordinates

variable {m δ : ℝ} (C : NewtonGaugeCoordinates m δ)

def transportTube (A : NewtonDeckAmbient) : Set NewtonParameterizedState :=
  {p | p∈C.source ∧ complexReferenceGauge m δ p∈A.tube ∧
    A.passiveLift (complexReferenceGauge m δ p)∈complexReferenceGauge m δ '' C.source}

private theorem transportTube_open (A : NewtonDeckAmbient) : IsOpen (C.transportTube A) := by
  let T := complexReferenceGauge m δ
  let U := C.source ∩ T ⁻¹' A.tube
  have hU : IsOpen U := C.phase_analytic.continuousOn.isOpen_inter_preimage C.open_source A.openTube
  have hK : ContinuousOn (A.passiveLift ∘ T) U :=
    (A.passiveLift_analytic.continuousOn).comp (C.phase_analytic.continuousOn.mono inter_subset_left)
      inter_subset_right
  have he : C.transportTube A=U ∩ (A.passiveLift ∘ T) ⁻¹' (T '' C.source) := by
    ext p
    exact and_assoc.symm
  rw [he]
  exact hK.isOpen_inter_preimage hU C.open_image

/-- Conjugate the actual perturbed lift, keeping only points
where the same chosen analytic inverse can be applied. -/
def transport (A : NewtonDeckAmbient) : NewtonDeckAmbient where
  G p := (C.inverse (A.passiveLift (complexReferenceGauge m δ p))).1
  tube := C.transportTube A
  openTube := C.transportTube_open A
  analytic p hp := by
    let T := complexReferenceGauge m δ
    let P := A.passiveLift ∘ T
    let Q := C.inverse ∘ P
    have hP : AnalyticAt ℂ P p :=
      (A.passiveLift_analytic _ hp.2.1).comp (C.phase_analytic p hp.1)
    have hN : AnalyticAt ℂ Q p :=
      (C.inverse_analytic (P p) hp.2.2).comp (f:=P) hP
    exact ((ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ)).analyticAt
      (Q p)).comp (f:=Q) hN
  deckTube := by
    intro p hp
    refine ⟨(C.source_deck_iff _).mpr hp.1,?_,?_⟩
    · change complexReferenceGauge m δ (p+newtonAmbientDeck)∈A.tube
      rw [complexReferenceGauge_deck]
      exact A.deckTube hp.2.1
    · change A.passiveLift (complexReferenceGauge m δ (p+newtonAmbientDeck))∈
        complexReferenceGauge m δ '' C.source
      rw [complexReferenceGauge_deck,A.passiveLift_deck hp.2.1]
      exact (C.gauge_image_deck_iff _).mpr hp.2.2
  deckValue p hp := by
    have hp' : p∈C.transportTube A := hp
    change (C.inverse (A.passiveLift (complexReferenceGauge m δ (p+newtonAmbientDeck)))).1=_
    rw [complexReferenceGauge_deck,A.passiveLift_deck hp'.2.1,C.inverse_deck hp'.2.2]
    rfl

theorem transport_real {A : NewtonDeckAmbient} (hA : NewtonAmbientReal A) :
    NewtonAmbientReal (C.transport A) := by
  constructor
  · intro p hp
    have hp' : p∈C.transportTube A := hp
    refine ⟨C.source_star _ hp'.1,?_,?_⟩
    · change complexReferenceGauge m δ (star p)∈A.tube
      rw [complexReferenceGauge_star]
      exact hA.tube _ hp'.2.1
    · change A.passiveLift (complexReferenceGauge m δ (star p))∈complexReferenceGauge m δ '' C.source
      rw [complexReferenceGauge_star,NewtonDeckAmbient.passiveLift_star hA hp'.2.1]
      exact C.gauge_image_star hp'.2.2
  · intro p hp
    have hp' : p∈C.transportTube A := hp
    change (C.inverse (A.passiveLift (complexReferenceGauge m δ (star p)))).1=_
    rw [complexReferenceGauge_star,NewtonDeckAmbient.passiveLift_star hA hp'.2.1,C.inverse_star hp'.2.2]
    rfl

theorem transport_conjugacy (A : NewtonDeckAmbient) {p : NewtonParameterizedState}
    (hp : p∈(C.transport A).tube) :
    complexReferenceGauge m δ ((C.transport A).G p,p.2)=
      A.passiveLift (complexReferenceGauge m δ p) := by
  have hp' : p∈C.transportTube A := hp
  let T := complexReferenceGauge m δ
  let u := C.inverse (A.passiveLift (T p))
  let f (q : NewtonParameterizedState) :=
    referenceGaugeSlope m δ q.2.2 q.1.1*gaugeFastProfile q.1.2.1
  have hT₂ (q) : (T q).2=q.2 := by
    change (phaseOnlyShift f q).2=q.2
    rw [phaseOnlyShift_apply]
  have hV : T u=A.passiveLift (T p) := C.right_inv hp'.2.2
  have hU : u.2=p.2 := by
    rw [←hT₂ u,hV]
    exact hT₂ p
  change T (u.1,p.2)=_
  rw [←hU]
  exact hV

theorem transport_passiveLift_mem_source (A : NewtonDeckAmbient) {p : NewtonParameterizedState}
    (hp : p∈(C.transport A).tube) : (C.transport A).passiveLift p∈C.source := by
  have hp' : p∈C.transportTube A := hp
  let T := complexReferenceGauge m δ
  let u := C.inverse (A.passiveLift (T p))
  let f (q : NewtonParameterizedState) :=
    referenceGaugeSlope m δ q.2.2 q.1.1*gaugeFastProfile q.1.2.1
  have hT₂ (q) : (T q).2=q.2 := by
    change (phaseOnlyShift f q).2=q.2
    rw [phaseOnlyShift_apply]
  have hV : T u=A.passiveLift (T p) := C.right_inv hp'.2.2
  have hU : u.2=p.2 := by
    rw [←hT₂ u,hV]
    exact hT₂ p
  change (u.1,p.2)∈C.source
  rw [←hU]
  exact C.inverse_mem_source hp'.2.2

theorem transport_deck_iff {A : NewtonDeckAmbient}
    (hA : ∀ p, p+newtonAmbientDeck∈A.tube ↔ p∈A.tube) (p : NewtonParameterizedState) :
    p+newtonAmbientDeck∈(C.transport A).tube ↔ p∈(C.transport A).tube := by
  constructor
  · intro hp
    have h : p+newtonAmbientDeck∈C.transportTube A := hp
    have hT : complexReferenceGauge m δ p∈A.tube := by
      have hh := h.2.1
      change complexReferenceGauge m δ (p+newtonAmbientDeck)∈A.tube at hh
      rwa [complexReferenceGauge_deck,hA] at hh
    refine ⟨(C.source_deck_iff _).mp h.1,hT,?_⟩
    have hh := h.2.2
    change A.passiveLift (complexReferenceGauge m δ (p+newtonAmbientDeck))∈
      complexReferenceGauge m δ '' C.source at hh
    rwa [complexReferenceGauge_deck,A.passiveLift_deck hT,C.gauge_image_deck_iff] at hh
  · intro hp
    exact (C.transport A).deckTube hp

end NewtonGaugeCoordinates

#print axioms referenceGauge_common_coordinates
#print axioms NewtonGaugeCoordinates.transport_real
#print axioms NewtonGaugeCoordinates.transport_conjugacy
#print axioms NewtonGaugeCoordinates.transport_deck_iff

end
end CoupledNewtonData
end BasinCrisis
