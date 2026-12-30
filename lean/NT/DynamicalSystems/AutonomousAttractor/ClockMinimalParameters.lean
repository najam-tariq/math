import NT.DynamicalSystems.AutonomousAttractor.ClockRotationMeasure
import Mathlib.Topology.Maps.Proper.Basic

namespace AutonomousStrange

open Function Set TopologicalSpace MeasureTheory
open scoped Topology

section
variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [CompactSpace X] [SecondCountableTopology X]

/-- For a continuous parameter family on a compact second-countable space,
the parameters at which every forward orbit is dense form a Borel set. -/
theorem measurableSet_denseForwardParameters [MeasurableSpace P] [BorelSpace P]
    (F : P → X → X) (hF : Continuous (uncurry F)) :
    MeasurableSet {p | ∀ x, DenseRange (fun n : ℕ => (F p)^[n] x)} := by
  obtain ⟨B,hBc,hBempty,hB⟩ := exists_countable_basis X
  letI : Countable B := hBc
  let good (U : B) : Set P := {p | ∀ x, ∃ n : ℕ, (F p)^[n] x ∈ U.1}
  have hc (n : ℕ) : Continuous (fun z : P×X => (F z.1)^[n] z.2) := by
    induction n with
    | zero => exact continuous_snd
    | succ n ih =>
      simpa only [iterate_succ_apply'] using hF.comp (continuous_fst.prodMk ih)
  have hg (U : B) : IsOpen (good U) := by
    let W : Set (P×X) := ⋃ n : ℕ, (fun z : P×X => (F z.1)^[n] z.2) ⁻¹' U.1
    have hW : IsOpen W :=
      isOpen_iUnion (fun n => (hB.isOpen U.2).preimage (hc n))
    have he : good U = (Prod.fst '' Wᶜ)ᶜ := by
      ext p
      change (∀ x, ∃ n : ℕ, (F p)^[n] x ∈ U.1) ↔ p ∉ Prod.fst '' Wᶜ
      constructor
      · intro h ⟨⟨p',x⟩,hx,hp⟩
        change p'=p at hp
        subst p'
        obtain ⟨n,hn⟩ := h x
        exact hx (mem_iUnion.mpr ⟨n,hn⟩)
      · intro h x
        by_contra hh
        exact h ⟨(p,x),fun hx => hh (mem_iUnion.mp hx),rfl⟩
    rw [he]
    exact (isClosedMap_fst_of_compactSpace _ hW.isClosed_compl).isOpen_compl
  have he : {p | ∀ x, DenseRange (fun n : ℕ => (F p)^[n] x)} = ⋂ U : B, good U := by
    ext p
    rw [mem_iInter]
    change (∀ x, DenseRange (fun n : ℕ => (F p)^[n] x)) ↔
      ∀ U : B, ∀ x, ∃ n : ℕ, (F p)^[n] x ∈ U.1
    constructor
    · intro h U x
      obtain ⟨z,hz,⟨n,rfl⟩⟩ := hB.dense_iff.mp (h x) U.1 U.2
        (nonempty_iff_ne_empty.mpr (fun hu => hBempty (hu ▸ U.2)))
      exact ⟨n,hz⟩
    · intro h x
      apply hB.dense_iff.mpr
      intro U hU _
      obtain ⟨n,hn⟩ := h ⟨U,hU⟩ x
      exact ⟨_,hn,n,rfl⟩
  rw [he]
  exact MeasurableSet.iInter fun U => (hg U).measurableSet

end

/-- The manuscript's parameter selection, once countability of the exceptional
rotations is known for the particular return family. The selected clock works
for almost every parameter of the supplied (possibly restricted) measure. -/
theorem select_clock_for_denseForward {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace P] [BorelSpace P]
    [SecondCountableTopology P]
    (μ : Measure P) [SFinite μ] (initial : ℕ)
    (F : (P×ℝ) → X → X) (hF : Continuous (uncurry F))
    (hCount : ∀ᵐ p ∂μ, {β | ¬ ∀ x, DenseRange (fun n : ℕ => (F (p,β))^[n] x)}.Countable) :
    ∃ d : ClockDenominators, d.q 0 = initial+2 ∧ Irrational d.beta ∧
      ∀ᵐ p ∂μ, ∀ x, DenseRange (fun n : ℕ => (F (p,d.beta))^[n] x) := by
  let bad : Set (P×ℝ) := {p | ¬ ∀ x, DenseRange (fun n : ℕ => (F p)^[n] x)}
  have hbad : MeasurableSet bad := (measurableSet_denseForwardParameters F hF).compl
  obtain ⟨d,hq,hirr,hgood⟩ := ClockConvergents.select_clock μ initial hbad hCount
  refine ⟨d,hq,hirr,hgood.mono fun p hp => ?_⟩
  exact not_not.mp hp

#print axioms measurableSet_denseForwardParameters
#print axioms select_clock_for_denseForward

end AutonomousStrange
