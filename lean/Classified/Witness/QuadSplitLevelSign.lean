module

public import Witness.QuadSplitIndexFinal
public import Witness.QuadSplitSign
public import Witness.QuadSplitOrbitSep

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement Pointwise
open QuadraticMap

namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]

/-- Sign of multiplication by a unit on the field agrees with its sign on the
unit group. -/
theorem sign_units_mulLeft_field {K : Type} [Field K] [Fintype K] [DecidableEq K] (u : Kˣ) :
    Equiv.Perm.sign (Units.mulLeft u : Equiv.Perm K) =
      Equiv.Perm.sign (Equiv.mulLeft u : Equiv.Perm Kˣ) := by
  let f : Equiv.Perm K := Units.mulLeft u
  have h₁ : ∀ x : K, (f x ≠ 0) ↔ (x ≠ 0) := by
    intro x
    change (u : K) * x ≠ 0 ↔ x ≠ 0
    constructor
    · intro h hx
      apply h
      rw [hx, mul_zero]
    · intro hx h
      apply hx
      exact (mul_eq_zero.mp h).resolve_left (Units.ne_zero u)
  have h₂ : ∀ x : K, f x ≠ x → x ≠ 0 := by
    intro x hx h0
    apply hx
    change (u : K) * x = x
    rw [h0, mul_zero]
  have hsub := Equiv.Perm.sign_subtypePerm f h₁ h₂
  let e : Kˣ ≃ {x : K // x ≠ 0} :=
    { toFun := fun t => ⟨(t : K), Units.ne_zero t⟩
      invFun := fun x => Units.mk0 (x : K) x.2
      left_inv := fun t => Units.ext rfl
      right_inv := fun x => Subtype.ext (by simp) }
  have hconj : ∀ t : Kˣ,
      e ((Equiv.mulLeft u : Equiv.Perm Kˣ) t) =
        (Equiv.Perm.subtypePerm f h₁) (e t) := by
    intro t
    apply Subtype.ext
    change ((u * t : Kˣ) : K) = (u : K) * (t : K)
    simp
  have hs := Equiv.Perm.sign_eq_sign_of_equiv (Equiv.mulLeft u : Equiv.Perm Kˣ)
    (Equiv.Perm.subtypePerm f h₁) e hconj
  exact hsub.symm.trans hs.symm

/-- In odd characteristic the finite field has odd cardinality. -/
theorem odd_card_field_of_two_ne_zero (h2 : (2 : K) ≠ 0) : Odd (Nat.card K) := by
  obtain ⟨p, f, hp, he, hf⟩ := exists_prime_pow_card K
  have hp2 : p ≠ 2 := ne_two_of_two_ne_zero hp he hf h2
  have hpodd : Odd p := (hp.eq_two_or_odd').resolve_left hp2
  rw [he]
  exact hpodd.pow

private theorem card_E_eq_one (hfin : Module.finrank K E = 0) : Nat.card E = 1 := by
  haveI : Module.Finite K E := Module.Finite.of_finite
  haveI : Subsingleton E := (Module.finrank_zero_iff (R := K) (M := E)).mp hfin
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨0⟩⟩

private theorem card_space_three (hfin : Module.finrank K E = 0) :
    Nat.card (Space K E 3) = Nat.card K ^ 6 := by
  have hE := card_E_eq_one (K := K) hfin
  unfold Space Coords
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin, hE]
  ring

private theorem odd_card_space_three (hfin : Module.finrank K E = 0)
    (h2 : (2 : K) ≠ 0) : Odd (Nat.card (Space K E 3)) := by
  rw [card_space_three hfin]
  exact (odd_card_field_of_two_ne_zero (K := K) h2).pow

/-- A unit which is not a square exists in odd characteristic. -/
theorem exists_nonsquare_unit (h2 : (2 : K) ≠ 0) : ∃ c : Kˣ, c ∉ squaresSub K := by
  classical
  have hidx : (squaresSub K).index = 2 := squaresSub_index_eq_two_of_odd K h2
  have hne : squaresSub K ≠ ⊤ := by
    intro h
    rw [h, Subgroup.index_top] at hidx
    norm_num at hidx
  by_contra h
  push Not at h
  exact hne (eq_top_iff.mpr fun x _ => h x)

section LevelSign

variable [Fintype K] [Fintype E] [DecidableEq K] [DecidableEq E]

/-- Residual space of the plane model. -/
private abbrev PZ := Space K E 3

/-- The level set of the plane quadratic form where it equals one. -/
private abbrev PS (Q : QuadraticForm K E) :=
  { v : PlaneSpace K (PZ (K := K) (E := E)) // plane (form Q 3) v = 1 }

/-- The level set of the residual quadratic form `form Q 3` where it equals one. -/
private abbrev PT (Q : QuadraticForm K E) :=
  { z : PZ (K := K) (E := E) // form Q 3 z = 1 }

local instance instPSDecEq (Q : QuadraticForm K E) : DecidableEq (PS Q) :=
  Classical.decEq _

local instance instPTDecEq (Q : QuadraticForm K E) : DecidableEq (PT Q) :=
  Classical.decEq _

/-- The permutation of the plane-model level set induced by an orthogonal map. -/
private def planeLevelPerm (Q : QuadraticForm K E)
    (g : orth (plane (form Q 3))) : Equiv.Perm (PS Q) where
  toFun v := ⟨g.val v.1, by rw [g.property v.1, v.2]⟩
  invFun v := ⟨g.val.symm v.1, by
    have h := g.property (g.val.symm v.1)
    rw [g.val.apply_symm_apply] at h
    rw [← h]
    exact v.2⟩
  left_inv v := by
    apply Subtype.ext
    dsimp only
    exact g.val.symm_apply_apply v.1
  right_inv v := by
    apply Subtype.ext
    dsimp only
    exact g.val.apply_symm_apply v.1

private theorem planeLevelPerm_one (Q : QuadraticForm K E) :
    planeLevelPerm Q (1 : orth (plane (form Q 3))) = 1 := by
  apply Equiv.ext
  intro v
  apply Subtype.ext
  rfl

private theorem planeLevelPerm_mul (Q : QuadraticForm K E) (g h : orth (plane (form Q 3))) :
    planeLevelPerm Q (g * h) = planeLevelPerm Q g * planeLevelPerm Q h := by
  apply Equiv.ext
  intro v
  apply Subtype.ext
  exact act_mul (plane (form Q 3)) g h v.1

/-- The sign of the permutation induced on the plane-model level set is a
homomorphism from the orthogonal group to `ℤˣ`. -/
private def planeLevelSignHom (Q : QuadraticForm K E) :
    orth (plane (form Q 3)) →* ℤˣ where
  toFun g := Equiv.Perm.sign (planeLevelPerm Q g)
  map_one' := by
    rw [planeLevelPerm_one Q]
    exact Equiv.Perm.sign_one
  map_mul' g h := by
    rw [planeLevelPerm_mul Q g h, Equiv.Perm.sign_mul]

private theorem planeLevelSignHom_eq_one_of_mem_omega (Q : QuadraticForm K E)
    {g : orth (plane (form Q 3))} (hg : g ∈ Omega (plane (form Q 3))) :
    planeLevelSignHom Q g = 1 := by
  have hker : Omega (plane (form Q 3)) ≤ (planeLevelSignHom Q).ker := by
    change ⁅(⊤ : Subgroup (orth (plane (form Q 3)))), ⊤⁆ ≤ _
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  exact MonoidHom.mem_ker.mp (hker hg)

private theorem even_card_levelT (Q : QuadraticForm K E) (hfin : Module.finrank K E = 0)
    (h2 : (2 : K) ≠ 0) : Even (Fintype.card (PT Q)) := by
  let f : PT Q → PT Q := fun z => ⟨-z.1, by
    have hneg : form Q 3 (-z.1) = form Q 3 z.1 := (form Q 3).map_neg z.1
    rw [hneg]
    exact z.2⟩
  refine even_card_of_involution_no_fixed f ?_ ?_
  · intro z
    apply Subtype.ext
    change -(-z.1) = z.1
    exact neg_neg z.1
  · intro z hz
    have hneg : -z.1 = z.1 := congrArg Subtype.val hz
    have hsum : z.1 + z.1 = 0 := by
      calc z.1 + z.1 = -z.1 + z.1 := by rw [hneg]
        _ = 0 := neg_add_cancel _
    have h2z : (2 : K) • z.1 = 0 := by
      rw [two_smul]
      exact hsum
    have hz0 : z.1 = 0 := by
      rcases smul_eq_zero.mp h2z with h | h
      · exact absurd h h2
      · exact h
    have hcontra : (1 : K) = 0 := by
      have h := z.2
      rw [hz0] at h
      simpa using h.symm
    exact one_ne_zero hcontra

/-- The explicit equivalence splitting the plane-model level set into its
nonvanishing and vanishing first-coordinate parts. -/
private def levelEquiv (Q : QuadraticForm K E) :
    PS Q ≃ (Kˣ × PZ (K := K) (E := E)) ⊕ (PT Q × K) where
  toFun v :=
    if hv : v.1.1 ≠ 0 then
      Sum.inl (Units.mk0 v.1.1 hv, v.1.2.2)
    else
      Sum.inr (⟨v.1.2.2, by
        have hv0 : v.1.1 = 0 := not_not.mp hv
        have hq := v.2
        rw [plane_eval] at hq
        rw [hv0, zero_mul, zero_add] at hq
        exact hq⟩, v.1.2.1)
  invFun s :=
    match s with
    | Sum.inl (t, z) =>
        ⟨((t : K), (((1 - form Q 3 z) * ((t : K)⁻¹), z))), by
          rw [plane_eval]
          change (t : K) * ((1 - form Q 3 z) * (t : K)⁻¹) + form Q 3 z = 1
          have ht : (t : K) ≠ 0 := Units.ne_zero t
          have h1 : (t : K) * ((1 - form Q 3 z) * (t : K)⁻¹) = 1 - form Q 3 z := by
            rw [← mul_assoc, mul_comm (t : K) (1 - form Q 3 z), mul_assoc,
              mul_inv_cancel₀ ht, mul_one]
          rw [h1, sub_add_cancel]⟩
    | Sum.inr (zt, b) =>
        ⟨((0 : K), (b, zt.1)), by
          rw [plane_eval]
          change (0 : K) * b + form Q 3 zt.1 = 1
          rw [zero_mul, zero_add]
          exact zt.2⟩
  left_inv v := by
    by_cases hv : v.1.1 ≠ 0
    · simp only [dif_pos hv]
      apply Subtype.ext
      apply Prod.ext
      · change (Units.mk0 v.1.1 hv : K) = v.1.1
        rfl
      · apply Prod.ext
        · have hq := v.2
          rw [plane_eval] at hq
          have h1 : v.1.1 * v.1.2.1 = 1 - form Q 3 v.1.2.2 := by
            rw [eq_sub_iff_add_eq]
            exact hq
          calc (1 - form Q 3 v.1.2.2) * v.1.1⁻¹
              = (v.1.1 * v.1.2.1) * v.1.1⁻¹ := by rw [h1]
            _ = v.1.2.1 * (v.1.1 * v.1.1⁻¹) := by ring
            _ = v.1.2.1 := by rw [mul_inv_cancel₀ hv, mul_one]
        · rfl
    · have hv0 : v.1.1 = 0 := not_not.mp hv
      simp only [dif_neg hv]
      apply Subtype.ext
      apply Prod.ext
      · change (0 : K) = v.1.1
        exact hv0.symm
      · apply Prod.ext
        · rfl
        · rfl
  right_inv s := by
    rcases s with ⟨t, z⟩ | ⟨zt, b⟩
    · have ht : (t : K) ≠ 0 := Units.ne_zero t
      simp only [dif_pos ht]
      congr 1
      apply Prod.ext
      · apply Units.ext
        rfl
      · rfl
    · have h0 : ¬ ((0 : K) ≠ 0) := by simp
      simp only [dif_neg h0]

private theorem levelEquiv_apply_pos (Q : QuadraticForm K E) (v : PS Q)
    (hv : v.1.1 ≠ 0) :
    levelEquiv Q v = Sum.inl (Units.mk0 v.1.1 hv, v.1.2.2) := by
  simp only [levelEquiv, Equiv.coe_fn_mk, dif_pos hv]

private theorem levelEquiv_apply_neg (Q : QuadraticForm K E) (v : PS Q)
    (hv : ¬ v.1.1 ≠ 0) :
    ∃ (hz : form Q 3 v.1.2.2 = 1),
      levelEquiv Q v = Sum.inr (⟨v.1.2.2, hz⟩, v.1.2.1) := by
  have hv0 : v.1.1 = 0 := not_not.mp hv
  have hz : form Q 3 v.1.2.2 = 1 := by
    have hq := v.2
    rw [plane_eval] at hq
    rw [hv0, zero_mul, zero_add] at hq
    exact hq
  refine ⟨hz, ?_⟩
  simp only [levelEquiv, Equiv.coe_fn_mk, dif_neg hv]

private theorem levelEquiv_symm_inl (Q : QuadraticForm K E) (t : Kˣ)
    (z : PZ (K := K) (E := E)) :
    (levelEquiv Q).symm (Sum.inl (t, z)) =
      ⟨((t : K), (((1 - form Q 3 z) * ((t : K)⁻¹), z))), by
          rw [plane_eval]
          change (t : K) * ((1 - form Q 3 z) * (t : K)⁻¹) + form Q 3 z = 1
          have ht : (t : K) ≠ 0 := Units.ne_zero t
          have h1 : (t : K) * ((1 - form Q 3 z) * (t : K)⁻¹) = 1 - form Q 3 z := by
            rw [← mul_assoc, mul_comm (t : K) (1 - form Q 3 z), mul_assoc,
              mul_inv_cancel₀ ht, mul_one]
          rw [h1, sub_add_cancel]⟩ := by
  simp only [levelEquiv, Equiv.coe_fn_symm_mk]

private theorem levelEquiv_symm_inr (Q : QuadraticForm K E) (zt : PT Q) (b : K) :
    (levelEquiv Q).symm (Sum.inr (zt, b)) =
      ⟨((0 : K), (b, zt.1)), by
          rw [plane_eval]
          change (0 : K) * b + form Q 3 zt.1 = 1
          rw [zero_mul, zero_add]
          exact zt.2⟩ := by
  simp only [levelEquiv, Equiv.coe_fn_symm_mk]

private theorem planeLevelSignHom_planeScalOrth (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (h2 : (2 : K) ≠ 0)
    (c : Kˣ) (hc : c ∉ squaresSub K) :
    planeLevelSignHom Q (planeScalOrth (form Q 3) c) = -1 := by
  classical
  haveI : Module.Finite K E := Module.Finite.of_finite
  haveI : Subsingleton E := (Module.finrank_zero_iff (R := K) (M := E)).mp hfin
  let Z := PZ (K := K) (E := E)
  let T := PT Q
  let S := PS Q
  let q8 := plane (form Q 3)
  let h : orth q8 := planeScalOrth (form Q 3) c
  have hact : ∀ v : PlaneSpace K Z,
      h.val v = ((c : K) * v.1, ((c⁻¹ : Kˣ) : K) * v.2.1, v.2.2) := by
    intro v
    exact planeScalOrth_apply (form Q 3) c v
  let σA : Equiv.Perm (Kˣ × Z) :=
    Equiv.prodCongrLeft (fun _ : Z => (Equiv.mulLeft c : Equiv.Perm Kˣ))
  let σB : Equiv.Perm (T × K) :=
    Equiv.prodCongrRight (fun _ : T => (Units.mulLeft (c⁻¹) : Equiv.Perm K))
  let σ : Equiv.Perm ((Kˣ × Z) ⊕ (T × K)) := Equiv.sumCongr σA σB
  have hconj : ∀ v : S, levelEquiv Q (planeLevelPerm Q h v) = σ (levelEquiv Q v) := by
    intro v
    by_cases hv : v.1.1 ≠ 0
    · have hv' : (h.val v.1).1 ≠ 0 := by
        have := congrArg Prod.fst (hact v.1)
        change (h.val v.1).1 = (c : K) * v.1.1 at this
        rw [this]
        exact mul_ne_zero (Units.ne_zero c) hv
      rw [levelEquiv_apply_pos Q v hv, levelEquiv_apply_pos Q (planeLevelPerm Q h v) hv']
      change Sum.inl (Units.mk0 (h.val v.1).1 hv', (h.val v.1).2.2) =
        Equiv.sumCongr σA σB (Sum.inl (Units.mk0 v.1.1 hv, v.1.2.2))
      rw [Equiv.sumCongr_apply]
      simp only [Sum.map_inl]
      congr 1
      apply Prod.ext
      · apply Units.ext
        change (h.val v.1).1 = ((c * Units.mk0 v.1.1 hv : Kˣ) : K)
        have := congrArg Prod.fst (hact v.1)
        change (h.val v.1).1 = (c : K) * v.1.1 at this
        rw [this]
        rfl
      · change (h.val v.1).2.2 = v.1.2.2
        have := congrArg (fun w : PlaneSpace K Z => w.2.2) (hact v.1)
        exact this
    · have hv0 : v.1.1 = 0 := not_not.mp hv
      have hv' : ¬ (h.val v.1).1 ≠ 0 := by
        have := congrArg Prod.fst (hact v.1)
        change (h.val v.1).1 = (c : K) * v.1.1 at this
        rw [this, hv0, mul_zero]
        simp
      obtain ⟨hz, heq⟩ := levelEquiv_apply_neg Q v hv
      obtain ⟨hz', heq'⟩ := levelEquiv_apply_neg Q (planeLevelPerm Q h v) hv'
      rw [heq, heq']
      change Sum.inr (⟨(h.val v.1).2.2, hz'⟩, (h.val v.1).2.1) =
        Equiv.sumCongr σA σB (Sum.inr (⟨v.1.2.2, hz⟩, v.1.2.1))
      rw [Equiv.sumCongr_apply]
      simp only [Sum.map_inr]
      congr 1
  have hsign_e := Equiv.Perm.sign_eq_sign_of_equiv (planeLevelPerm Q h) σ (levelEquiv Q) hconj
  have hZodd : Odd (Fintype.card Z) := by
    rw [← Nat.card_eq_fintype_card]
    exact odd_card_space_three (K := K) (E := E) hfin h2
  have hTeven : Even (Fintype.card T) := even_card_levelT Q hfin h2
  have hc_inv : c⁻¹ ∉ squaresSub K := fun hcinv => hc ((squaresSub K).inv_mem hcinv)
  have hsignc : Equiv.Perm.sign (Equiv.mulLeft c : Equiv.Perm Kˣ) = -1 :=
    sign_mulLeft_eq_neg_one_of_nonsquare h2 c hc
  have hsignci : Equiv.Perm.sign (Units.mulLeft (c⁻¹) : Equiv.Perm K) = -1 := by
    rw [sign_units_mulLeft_field (K := K) (c⁻¹)]
    exact sign_mulLeft_eq_neg_one_of_nonsquare h2 c⁻¹ hc_inv
  have hA : Equiv.Perm.sign σA = -1 := by
    dsimp only [σA]
    rw [Equiv.Perm.sign_prodCongrLeft]
    simp_rw [hsignc]
    rw [Finset.prod_const, Finset.card_univ]
    exact hZodd.neg_one_pow
  have hB : Equiv.Perm.sign σB = 1 := by
    dsimp only [σB]
    rw [Equiv.Perm.sign_prodCongrRight]
    simp_rw [hsignci]
    rw [Finset.prod_const, Finset.card_univ]
    exact hTeven.neg_one_pow
  dsimp only [planeLevelSignHom]
  change Equiv.Perm.sign (planeLevelPerm Q h) = -1
  rw [hsign_e]
  have hsum : Equiv.Perm.sign σ = Equiv.Perm.sign σA * Equiv.Perm.sign σB := by
    dsimp only [σ]
    exact Equiv.Perm.sign_sumCongr σA σB
  rw [hsum, hA, hB]
  simp

/-- Nonsquare scaling in the plane model lies outside the derived orthogonal group. -/
theorem planeScalOrth_not_mem_omega_of_nonsquare_aux (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (h2 : (2 : K) ≠ 0)
    (c : Kˣ) (hc : c ∉ squaresSub K) :
    planeScalOrth (form Q 3) c ∉ Omega (plane (form Q 3)) := by
  intro hmem
  have h1 := planeLevelSignHom_eq_one_of_mem_omega Q hmem
  have h2s := planeLevelSignHom_planeScalOrth Q hfin h2 c hc
  rw [h1] at h2s
  have hv := congrArg (fun u : ℤˣ => (u : ℤ)) h2s
  norm_num at hv

end LevelSign

theorem planeScalOrth_not_mem_omega_of_nonsquare_finite (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (h2 : (2 : K) ≠ 0)
    (c : Kˣ) (hc : c ∉ squaresSub K) :
    planeScalOrth (form Q 3) c ∉ Omega (plane (form Q 3)) := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  letI : Fintype E := Fintype.ofFinite E
  exact planeScalOrth_not_mem_omega_of_nonsquare_aux Q hfin h2 c hc

#print axioms sign_units_mulLeft_field
#print axioms odd_card_field_of_two_ne_zero
#print axioms exists_nonsquare_unit
#print axioms planeScalOrth_not_mem_omega_of_nonsquare_finite

end
end HS.AlmostSimple.Quadratic
