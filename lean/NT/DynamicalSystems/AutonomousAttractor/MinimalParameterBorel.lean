import NT.DynamicalSystems.AutonomousAttractor.ForwardLimit
import Mathlib.Topology.Maps.Proper.Basic

namespace AutonomousStrange

open Function Set MeasureTheory TopologicalSpace
open scoped Topology

/-- Parameter-dependent iterates are jointly continuous. -/
theorem continuous_parameterized_iterate {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (F : P→X→X) (hF : Continuous (uncurry F)) (n : ℕ) :
    Continuous (fun q : P×X => ((F q.1)^[n]) q.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact hF.comp (continuous_fst.prodMk ih)

/-- If each orbit hits an open target, this property persists on an open
set of parameters. The complement is the projection of a closed set
along the compact state factor. -/
theorem isOpen_parameters_every_orbit_hits {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [CompactSpace X] (F : P→X→X) (hF : Continuous (uncurry F)) {U : Set X} (hU : IsOpen U) :
    IsOpen {p : P | ∀ x, ∃ n : ℕ, ((F p)^[n]) x∈U} := by
  let W : Set (P×X) := ⋃ n : ℕ, (fun q : P×X => ((F q.1)^[n]) q.2) ⁻¹' U
  have hW : IsOpen W :=
    isOpen_iUnion (fun n => hU.preimage (continuous_parameterized_iterate F hF n))
  have he : {p : P | ∀ x, ∃ n : ℕ, ((F p)^[n]) x∈U} = (Prod.fst '' Wᶜ)ᶜ := by
    ext p
    constructor
    · rintro hp ⟨⟨p',x⟩,hx,he⟩
      change p'=p at he
      subst p'
      obtain ⟨n,hn⟩ := hp x
      exact hx (mem_iUnion.mpr ⟨n,hn⟩)
    · intro hp x
      by_contra! hx
      apply hp
      refine ⟨(p,x),?_,rfl⟩
      rintro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact hx n hn
  rw [he]
  exact (isClosedMap_fst_of_compactSpace Wᶜ hW.isClosed_compl).isOpen_compl

/-- Forward minimality of a jointly continuous family on a compact
metric space is a Borel condition on the external parameter. -/
theorem measurableSet_parameters_forwardMinimal {P X : Type*}
    [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
    [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    (F : P→X→X) (hF : Continuous (uncurry F)) :
    MeasurableSet {p | ForwardMinimal (F p)} := by
  let S := {U : Set X | U∈countableBasis X ∧ U.Nonempty}
  have hc : S.Countable := (countable_countableBasis X).mono (fun _ h => h.1)
  letI : Countable S := hc.to_subtype
  have he : {p | ForwardMinimal (F p)}=
      ⋂ U : S, {p | ∀ x, ∃ n : ℕ, ((F p)^[n]) x∈(U : Set X)} := by
    ext p
    constructor
    · intro hp
      apply mem_iInter.2
      intro U x
      obtain ⟨y,hy,⟨n,rfl⟩⟩ := dense_iff_inter_open.1 (hp x) U
        (isOpen_of_mem_countableBasis U.2.1) U.2.2
      exact ⟨n,hy⟩
    · intro hp x
      apply dense_iff_inter_open.2
      intro V hV hne
      obtain ⟨y,hy⟩ := hne
      obtain ⟨U,hU,hyU,hUV⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hy hV
      obtain ⟨n,hn⟩ := (mem_iInter.1 hp ⟨U,hU,⟨y,hyU⟩⟩) x
      exact ⟨_,hUV hn,n,rfl⟩
  rw [he]
  exact MeasurableSet.iInter (fun U => (isOpen_parameters_every_orbit_hits F hF
    (isOpen_of_mem_countableBasis U.2.1)).measurableSet)

#print axioms measurableSet_parameters_forwardMinimal

end AutonomousStrange
