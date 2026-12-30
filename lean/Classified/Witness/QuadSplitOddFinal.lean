module

public import Witness.QuadSplitIndexOdd
public import Witness.QuadSplitIndexFinal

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
variable (Q : QuadraticForm K E)

/-- In odd characteristic the orbit of the point-translation conjugacy class
in the plane model has at most three points. -/
theorem orbit_ncard_le_three_of_odd
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0) (h2ne : (2 : K) ≠ 0) :
    (MulAction.orbit (MulAut (AxisGroup (form Q 3))) (x0Class Q)).ncard ≤ 3 := by
  classical
  let q := plane (form Q 3)
  obtain ⟨W0, W1, hW0tot, hW0d, hW1tot, hW1d, hsep⟩ :=
    exists_separated_plane_of_odd (Q := Q) ha hfin h2ne
  let O := MulAction.orbit (MulAut (AxisGroup (form Q 3))) (x0Class Q)
  let f : Set (Subgroup (AxisGroup (form Q 3))) → Option Bool := fun C =>
    if hC : C ∈ O then orbitBit Q ha hfin W0 C hC else none
  have hf_inj : Set.InjOn f O := by
    intro C hC C' hC' heq
    have heq' : orbitBit Q ha hfin W0 C hC = orbitBit Q ha hfin W0 C' hC' := by
      simpa [f, hC, hC'] using heq
    cases hCopt : orbitBit Q ha hfin W0 C hC with
    | none =>
        have hC'none : orbitBit Q ha hfin W0 C' hC' = none := by
          rw [← heq']; exact hCopt
        have hxC : C = x0Class Q := (orbitBit_eq_none_iff Q ha hfin W0 C hC).mp hCopt
        have hxC' : C' = x0Class Q :=
          (orbitBit_eq_none_iff Q ha hfin W0 C' hC').mp hC'none
        rw [hxC, hxC']
    | some b =>
        have hC'some : orbitBit Q ha hfin W0 C' hC' = some b := by
          rw [← heq']; exact hCopt
        obtain ⟨P, W, hPp, hWd, hWtot, hWfix, hPfix, hCeq, hbit⟩ :=
          orbitBit_eq_some_data Q ha hfin W0 C hC hCopt
        obtain ⟨P', W', hP'p, hW'd, hW'tot, hW'fix, hP'fix, hC'eq, hbit'⟩ :=
          orbitBit_eq_some_data Q ha hfin W0 C' hC' hC'some
        have hWclass : W' ∈ orbitSet q W := by
          by_cases hb : b = true
          · have hW0 : W ∈ orbitSet q W0 := hbit.mp hb
            have hW0' : W' ∈ orbitSet q W0 := hbit'.mp hb
            exact orbitSet_trans q (orbitSet_symm q hW0) hW0'
          · have hbfalse : b = false := by cases b <;> simp [hb]
            have hW0 : W ∉ orbitSet q W0 := by
              intro hmem
              have : b = true := hbit.mpr hmem
              rw [hbfalse] at this
              simp at this
            have hW0' : W' ∉ orbitSet q W0 := by
              intro hmem
              have : b = true := hbit'.mpr hmem
              rw [hbfalse] at this
              simp at this
            have hW1 : W ∈ orbitSet q W1 := by
              rcases plane_orbit_cover_odd (Q := Q) ha hfin h2ne hW0tot hW0d hW1tot hW1d
                hsep hWtot hWd with h | h
              · exact absurd h hW0
              · exact h
            have hW1' : W' ∈ orbitSet q W1 := by
              rcases plane_orbit_cover_odd (Q := Q) ha hfin h2ne hW0tot hW0d hW1tot hW1d
                hsep hW'tot hW'd with h | h
              · exact absurd h hW0'
              · exact h
            exact orbitSet_trans q (orbitSet_symm q hW1) hW1'
        have hconj := (pointwiseStabilizer_orbit_iff (Q := Q) P P' hPp hP'p hPfix hP'fix
          hWfix hW'fix).mpr hWclass
        obtain ⟨a, haeq⟩ := hconj
        have hmem : P'.map (bar q) ∈ conjClass (P.map (bar q)) :=
          ⟨a, haeq.symm⟩
        have hcc : conjClass (P'.map (bar q)) = conjClass (P.map (bar q)) :=
          conjClass_eq_iff.mpr hmem
        rw [hCeq, hC'eq, hcc]
  have hfin := Set.ncard_le_ncard_of_injOn (s := O) (t := (Set.univ : Set (Option Bool)))
    f (fun _ _ => Set.mem_univ _) hf_inj
  have h3 : (Set.univ : Set (Option Bool)).ncard = 3 := by
    rw [Set.ncard_univ]
    rw [Nat.card_eq_fintype_card]
    decide
  rw [h3] at hfin
  exact hfin

/-- In odd characteristic the index of the similitudes image in the outer
automorphism group in the split eight-dimensional case divides three. -/
theorem simOuter_index_dvd_three_of_odd
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0) (h2ne : (2 : K) ≠ 0) :
    (simOuter Q 4).index ∣ 3 := by
  classical
  let x0 := x0Class Q
  let O := MulAction.orbit (MulAut (AxisGroup (form Q 3))) x0
  have hidxeq : (simOuter Q 4).index = O.ncard :=
    simOuter_index_eq_orbit_plane_ncard (Q := Q) ha
  have hle : O.ncard ≤ 3 := orbit_ncard_le_three_of_odd (Q := Q) ha hfin h2ne
  obtain ⟨W0, W1, hW0tot, hW0d, hW1tot, hW1d, hsep⟩ :=
    exists_separated_plane_of_odd (Q := Q) ha hfin h2ne
  have hne : O.ncard ≠ 2 := by
    intro hcard
    exact orbit_not_two_of_separated (Q := Q) ha hfin hW0tot hW0d hW1tot hW1d hsep hcard
  have hmemO : x0 ∈ O := ⟨1, one_smul _ x0⟩
  have hpos : 0 < O.ncard := by
    haveI : Nonempty { z : Set (Subgroup (AxisGroup (form Q 3))) // z ∈ O } :=
      ⟨⟨x0, hmemO⟩⟩
    have h := Nat.card_pos (α := { z : Set (Subgroup (AxisGroup (form Q 3))) // z ∈ O })
    rwa [Nat.card_coe_set_eq] at h
  have hcases : O.ncard = 1 ∨ O.ncard = 3 := by omega
  rw [hidxeq]
  rcases hcases with h | h <;> rw [h] <;> norm_num

/-- In the split eight-dimensional case the similitudes image in the outer
automorphism group has index dividing three, in every characteristic. -/
theorem simOuter_index_dvd_three_split
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0) :
    (simOuter Q 4).index ∣ 3 := by
  by_cases h2 : (2 : K) = 0
  · exact simOuter_index_dvd_three_of_char_two (Q := Q) ha hfin h2
  · exact simOuter_index_dvd_three_of_odd (Q := Q) ha hfin h2

/-- The quadratic extension theorem with the split eight-dimensional index
hypothesis discharged: no formalization input remains beyond the group and
field data and the centralizer condition. -/
theorem quadratic_extension_split_closed {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : ℕ}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (hd : 3 ≤ d)
    (e : N ≃* POmega Q d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1) :
    CosetIndexRepetition G := by
  refine quadratic_extension_all_of_split_index N Q h hs hl hc hd e hC ?_
  intro hd4 hf0
  subst hd4
  exact simOuter_index_dvd_three_split (Q := Q) h hf0

/-- The quadratic extension theorem without any split-eight or residual-row
hypothesis: the split eight-dimensional branch reduces to `quadratic_extension_split_closed`
and every other case to `quadratic_extension_no_split`. -/
theorem quadratic_extension_complete {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : ℕ}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (hd : 3 ≤ d)
    (e : N ≃* POmega Q d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1) :
    CosetIndexRepetition G := by
  by_cases ht : d = 4 ∧ Module.finrank K E = 0
  · exact quadratic_extension_split_closed N Q h hs hl hc hd e hC
  · exact quadratic_extension_no_split N Q h hs hl hc hd ht e hC

private theorem four_dvd_pow_four_sub_one_split {a : ℕ} (ha : Odd a) : 4 ∣ a ^ 4 - 1 := by
  have hle : 1 ≤ a ^ 4 := by
    obtain ⟨t, rfl⟩ := ha
    have : 1 ≤ 2 * t + 1 := by omega
    exact Nat.one_le_pow 4 _ this
  have hcast : ((a ^ 4 - 1 : ℕ) : ZMod 4) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
    obtain ⟨t, rfl⟩ := ha
    have h := (by decide : ∀ x : ZMod 4, (2 * x + 1) ^ 4 = 1) (t : ZMod 4)
    simpa using sub_eq_zero.mpr h
  exact (ZMod.natCast_eq_zero_iff (a ^ 4 - 1) 4).mp hcast

/-- In the split eight-dimensional model the outer automorphism group is
solvable, in every characteristic. -/
theorem outer_solvable_split_eight (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0) :
    Group.IsSolvable (OuterAut (POmega Q 4)) :=
  isSolvable_outer_of_index_three (Q := Q) (simOuter_index_dvd_three_split (Q := Q) ha hfin)

/-- In the split eight-dimensional model the order of the outer automorphism
group divides six times the gcd of four with `q^4 - 1` times the field
automorphism count, in every characteristic. -/
theorem outer_card_dvd_split_eight (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0) :
    Nat.card (OuterAut (POmega Q 4)) ∣
      6 * Nat.gcd 4 (Nat.card K ^ 4 - 1) * Nat.card (K ≃+* K) := by
  have hidx3 : (simOuter Q 4).index ∣ 3 := simOuter_index_dvd_three_split (Q := Q) ha hfin
  have hcardmul : (simOuter Q 4).index * Nat.card (simOuter Q 4) =
      Nat.card (OuterAut (POmega Q 4)) := (simOuter Q 4).index_mul_card
  rw [← hcardmul]
  by_cases h2zero : (2 : K) = 0
  · have hcard := simOuter_card_dvd_of_split_char_two (Q := Q) ha hfin h2zero
    have hprod := Nat.mul_dvd_mul hidx3 hcard
    have hpowpos : 0 < Nat.card K ^ 4 - 1 := by
      have hq1 : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
      have h2le : 2 ≤ Nat.card K := hq1
      have hpow : 2 ^ 4 ≤ Nat.card K ^ 4 := Nat.pow_le_pow_left h2le 4
      norm_num at hpow
      omega
    have hgpos : 0 < Nat.gcd 4 (Nat.card K ^ 4 - 1) := by
      rw [Nat.gcd_comm]
      exact Nat.gcd_pos_of_pos_left 4 hpowpos
    have hdvd : 3 * (2 * Nat.card (K ≃+* K)) ∣
        6 * Nat.gcd 4 (Nat.card K ^ 4 - 1) * Nat.card (K ≃+* K) := by
      refine ⟨Nat.gcd 4 (Nat.card K ^ 4 - 1), ?_⟩
      ring
    exact hprod.trans hdvd
  · have hcard := simOuter_card_dvd_of_split_odd (Q := Q) ha hfin h2zero
    have hprod := Nat.mul_dvd_mul hidx3 hcard
    obtain ⟨p, f, hp, he, hf⟩ := exists_prime_pow_card K
    have hp2 : p ≠ 2 := ne_two_of_two_ne_zero hp he hf h2zero
    have hoddp : Odd p := (hp.eq_two_or_odd').resolve_left hp2
    have hoddK : Odd (Nat.card K) := by
      rw [he]
      exact hoddp.pow (n := f)
    have h4 : 4 ∣ Nat.card K ^ 4 - 1 := four_dvd_pow_four_sub_one_split hoddK
    have hgcd4 : Nat.gcd 4 (Nat.card K ^ 4 - 1) = 4 :=
      Nat.gcd_eq_left_iff_dvd.mpr h4
    rw [hgcd4]
    refine hprod.trans ?_
    refine ⟨1, ?_⟩
    ring

#print axioms orbit_ncard_le_three_of_odd
#print axioms simOuter_index_dvd_three_of_odd
#print axioms simOuter_index_dvd_three_split
#print axioms quadratic_extension_split_closed
#print axioms quadratic_extension_complete
#print axioms outer_solvable_split_eight
#print axioms outer_card_dvd_split_eight

end
end HS.AlmostSimple.Quadratic
