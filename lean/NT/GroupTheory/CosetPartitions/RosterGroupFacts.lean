import NT.GroupTheory.CosetPartitions.PrivateCoordinates

namespace HS.PrivateCoordinates

open HS.Fibres

variable {I A T : Type*} {P X : I → Type*} [DecidableEq I]
  [Group A] [∀ i, Group (P i)] [MulAction A T] [∀ i, MulAction (P i) (X i)]

/-- The core of all the restricted stabilizers is trivial, by
faithfulness in each natural coordinate action. -/
theorem roster_common_core_bot [Nonempty I]
    [FaithfulSMul A T] [∀ i, FaithfulSMul (P i) (X i)]
    [MulAction.IsPretransitive A T] [∀ i, MulAction.IsPretransitive (P i) (X i)]
    (t₀ : T) (x₀ : ∀ i, X i) :
    (⨅ i, (roster (A := A) (P := P) t₀ x₀ i).normalCore) = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  have fixed (i : I) (h : RosterGroup A P) :
      h⁻¹*g*h ∈ roster t₀ x₀ i := by
    let D := roster (A := A) (P := P) t₀ x₀ i
    have hg' : g ∈ D.normalCore := Subgroup.mem_iInf.mp hg i
    have hc := (inferInstance : D.normalCore.Normal).conj_mem g hg' h⁻¹
    rw [inv_inv] at hc
    exact D.normalCore_le hc
  rw [Subgroup.mem_bot]
  apply Prod.ext
  · apply eq_of_smul_eq_smul (α := T)
    intro z
    obtain ⟨u, hu⟩ := MulAction.exists_smul_eq A t₀ z
    obtain ⟨i⟩ := ‹Nonempty I›
    have h := (roster_mem t₀ x₀ i _).1 (fixed i (u,1))
    have h' : ((u⁻¹ * g.1) * u) • t₀ = t₀ := h.1
    rw [mul_smul, mul_smul, inv_smul_eq_iff, hu] at h'
    change g.1 • z = (1 : A) • z
    simpa only [one_smul] using h'
  · funext i
    apply eq_of_smul_eq_smul (α := X i)
    intro z
    obtain ⟨u, hu⟩ := MulAction.exists_smul_eq (P i) (x₀ i) z
    have h := (roster_mem t₀ x₀ i _).1 (fixed i (1,Pi.mulSingle i u))
    have h' : (((Pi.mulSingle i u i)⁻¹ * g.2 i) * Pi.mulSingle i u i) • x₀ i = x₀ i := h.2
    rw [Pi.mulSingle_eq_same, mul_smul, mul_smul, inv_smul_eq_iff, hu] at h'
    change g.2 i • z = (1 : P i) • z
    simpa only [Pi.one_apply, one_smul] using h'

omit [DecidableEq I] in
theorem roster_group_perfect [Finite I] [Group.IsPerfect A] [∀ i, Group.IsPerfect (P i)] :
    Group.IsPerfect (RosterGroup A P) := by
  have hP : commutator (∀ i, P i) = ⊤ := by
    calc
      _ = ⁅Subgroup.pi Set.univ (fun i => (⊤ : Subgroup (P i))),
        Subgroup.pi Set.univ (fun i => (⊤ : Subgroup (P i)))⁆ := by
          simp only [Subgroup.pi_top, commutator_def]
      _ = Subgroup.pi Set.univ (fun i => commutator (P i)) :=
        Subgroup.commutator_pi_pi_of_finite _ _
      _ = _ := by simp only [Group.IsPerfect.commutator_eq_top, Subgroup.pi_top]
  constructor
  calc
    _ = ⁅(⊤ : Subgroup A).prod (⊤ : Subgroup (∀ i, P i)),
      (⊤ : Subgroup A).prod (⊤ : Subgroup (∀ i, P i))⁆ := by
        simp only [Subgroup.top_prod_top, commutator_def]
    _ = (commutator A).prod (commutator (∀ i, P i)) :=
      Subgroup.commutator_prod_prod _ _ _ _
    _ = _ := by rw [Group.IsPerfect.commutator_eq_top (G := A), hP, Subgroup.top_prod_top]

#print axioms roster_common_core_bot
#print axioms roster_group_perfect

end HS.PrivateCoordinates
