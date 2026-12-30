import NT.DynamicalSystems.BasinCrisis.ReferenceEscape

namespace BasinCrisis

open Set Function Filter
open scoped Topology
noncomputable section

variable {X : Type*} [TopologicalSpace X]

theorem enters_open_of_open {F : X→X} (hF : Continuous F) {U : Set X} (hU : IsOpen U) :
    IsOpen (Enters F U) := by
  have e : Enters F U=⋃ n : ℕ, (F^[n]) ⁻¹' U := by
    ext p
    rw [mem_iUnion]
    rfl
  rw [e]
  exact isOpen_iUnion fun n => hU.preimage (hF.iterate n)

omit [TopologicalSpace X] in
theorem enters_eq_of_strict_inward {F : X→X} {B U : Set X}
    (hUB : U⊆B) (hIn : MapsTo F B U) : Enters F B=Enters F U := by
  ext p
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n+1,?_⟩
    rw [iterate_succ_apply']
    exact hIn hn
  · rintro ⟨n,hn⟩
    exact ⟨n,hUB hn⟩

/-- A connected vertical bracket from an open low basin to an
open high basin contains a point of the high basin frontier.
Neither uniqueness of the separating point nor a global
description of that frontier is needed. -/
theorem frontier_on_basin_bracket (γ : ℝ→X) {a b : ℝ}
    (hab : a≤b) (hγ : ContinuousOn γ (Icc a b))
    {H L : Set X} (hH : IsOpen H) (hL : IsOpen L) (hD : Disjoint H L)
    (ha : γ a∈L) (hb : γ b∈H) :
    ∃ t∈Icc a b, γ t∈frontier H := by
  classical
  let S := γ '' (Icc a b)
  have hs : IsPreconnected S := isPreconnected_Icc.image γ hγ
  have hsub : closure H⊆Lᶜ :=
    closure_minimal (fun p hp hL' => disjoint_left.mp hD hp hL') hL.isClosed_compl
  have haS : γ a∈S := ⟨a,⟨le_rfl,hab⟩,rfl⟩
  have hbS : γ b∈S := ⟨b,⟨hab,le_rfl⟩,rfl⟩
  by_contra! hno
  have hn (p : X) (hp : p∈S) : p∉frontier H := by
    obtain ⟨t,ht,rfl⟩ := hp
    exact hno t ht
  have hcover : S⊆H∪(closure H)ᶜ := by
    intro p hp
    by_cases hh : p∈closure H
    · left
      by_contra h
      exact hn p hp ⟨hh,by rwa [hH.interior_eq]⟩
    · exact Or.inr hh
  have hdis : Disjoint H (closure H)ᶜ :=
    disjoint_left.mpr fun _ hp hpc => hpc (subset_closure hp)
  rcases hs.subset_or_subset hH isClosed_closure.isOpen_compl hdis hcover with h|h
  · exact disjoint_left.mp hD (h haS) ha
  · exact h hbS (subset_closure hb)

theorem enters_membership_gives_frontier_of_tendsto_low {F : X→X} {B L : Set X}
    (hdis : Disjoint B L) (hB : MapsTo F B B) (hL : MapsTo F L L)
    {p : X} (hp : p∈Enters F B) {γ : ℕ→X}
    (hγ : Tendsto γ atTop (𝓝 p)) (hγL : ∀ n, γ n∈Enters F L) :
    p∈frontier (Enters F B) := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hp,mem_closure_of_tendsto hγ (Eventually.of_forall fun n => ?_)⟩
  exact fun hn => disjoint_left.mp (enters_disjoint hdis hB hL) hn (hγL n)

#print axioms frontier_on_basin_bracket
#print axioms enters_membership_gives_frontier_of_tendsto_low

end
end BasinCrisis
