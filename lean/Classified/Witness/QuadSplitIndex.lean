module

public import Witness.QuadAssembly

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

section Finite
variable [Finite K] [Finite E]

def simOuter (Q : QuadraticForm K E) (d : ℕ) : Subgroup (OuterAut (POmega Q d)) :=
  ((QuotientGroup.mk' (innerAut (POmega Q d))).comp (simAutHom (form Q d))).range

theorem simOuter_card_dvd_of_odd {Q : QuadraticForm K E}
    {d : ℕ} (h2 : (2 : K) ≠ 0)
    (hidx : (Omega (form Q d)).index ∣ 4) :
    Nat.card (simOuter Q d) ∣ 8 * Nat.card (K ≃+* K) := by
  let ψ : SemiSim (form Q d) →* OuterAut (POmega Q d) :=
    (QuotientGroup.mk' (innerAut (POmega Q d))).comp (simAutHom (form Q d))
  let H : Subgroup (SemiSim (form Q d)) := omegaSub (form Q d) ⊔ scalarsSub (form Q d)
  let A : Subgroup (SemiSim (form Q d)) :=
    (orthSemiSimHom (form Q d)).range ⊔ scalarsSub (form Q d)
  have hHker : H ≤ ψ.ker := by
    apply sup_le
    · intro X hX
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk' (innerAut (POmega Q d)))
        (simAutHom (form Q d) X) = 1
      exact (QuotientGroup.eq_one_iff _).mpr (simAutHom_omegaSub_inner (form Q d) hX)
    · intro X hX
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk' (innerAut (POmega Q d)))
        (simAutHom (form Q d) X) = 1
      rw [simAutHom_scalarsSub hX, map_one]
  have hHleA : H ≤ A := sup_le
    (le_trans (omegaSub_le_isomSub (form Q d)) le_sup_left) le_sup_right
  have hrel : H.relIndex A ∣ (Omega (form Q d)).index :=
    omegaSupScalars_relIndex_dvd Q d
  have hA : A.index ∣ 2 * Nat.card (RingAut K) :=
    index_isom_scalars_dvd_of_odd (form Q d) h2
  have hHindex : H.index ∣ (Omega (form Q d)).index * (2 * Nat.card (RingAut K)) := by
    rw [← Subgroup.relIndex_mul_index hHleA]
    exact Nat.mul_dvd_mul hrel hA
  have houter_dvd : Nat.card (simOuter Q d) ∣ H.index := by
    change Nat.card ψ.range ∣ H.index
    rw [← Subgroup.index_ker ψ]
    exact Subgroup.index_dvd_of_le hHker
  have htarget : H.index ∣ 8 * Nat.card (K ≃+* K) := by
    refine hHindex.trans ?_
    have h1 : (Omega (form Q d)).index * (2 * Nat.card (RingAut K)) ∣
        4 * (2 * Nat.card (RingAut K)) :=
      Nat.mul_dvd_mul_right hidx (2 * Nat.card (RingAut K))
    have hRing : Nat.card (RingAut K) = Nat.card (K ≃+* K) := rfl
    rw [hRing] at h1
    have hEq : 4 * (2 * Nat.card (K ≃+* K)) = 8 * Nat.card (K ≃+* K) := by ring
    rwa [hEq] at h1
  exact houter_dvd.trans htarget

theorem simOuter_card_dvd_of_char_two {Q : QuadraticForm K E}
    {d : ℕ} (h2 : (2 : K) = 0)
    (hidx : (Omega (form Q d)).index ≤ 2) :
    Nat.card (simOuter Q d) ∣ 2 * Nat.card (K ≃+* K) := by
  let ψ : SemiSim (form Q d) →* OuterAut (POmega Q d) :=
    (QuotientGroup.mk' (innerAut (POmega Q d))).comp (simAutHom (form Q d))
  let H : Subgroup (SemiSim (form Q d)) := omegaSub (form Q d) ⊔ scalarsSub (form Q d)
  let A : Subgroup (SemiSim (form Q d)) :=
    (orthSemiSimHom (form Q d)).range ⊔ scalarsSub (form Q d)
  have hHker : H ≤ ψ.ker := by
    apply sup_le
    · intro X hX
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk' (innerAut (POmega Q d)))
        (simAutHom (form Q d) X) = 1
      exact (QuotientGroup.eq_one_iff _).mpr (simAutHom_omegaSub_inner (form Q d) hX)
    · intro X hX
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk' (innerAut (POmega Q d)))
        (simAutHom (form Q d) X) = 1
      rw [simAutHom_scalarsSub hX, map_one]
  have hHleA : H ≤ A := sup_le
    (le_trans (omegaSub_le_isomSub (form Q d)) le_sup_left) le_sup_right
  have hrelH : H.relIndex A ≤ 2 := by
    calc H.relIndex A
        ≤ (omegaSub (form Q d)).relIndex (orthSemiSimHom (form Q d)).range :=
          relIndex_sup_le _ _ _ (omegaSub_le_isomSub (form Q d))
            (fun t ht z hz => isomSub_commute_scalars (form Q d) ht hz)
      _ = (Omega (form Q d)).index := isomSub_relIndex (form Q d)
      _ ≤ 2 := hidx
  have hrelHdvd : H.relIndex A ∣ 2 := by
    have hpos : 0 < H.relIndex A := by
      haveI : Nonempty (A ⧸ H.subgroupOf A) := ⟨QuotientGroup.mk 1⟩
      exact Nat.card_pos
    have hcases : H.relIndex A = 1 ∨ H.relIndex A = 2 := by omega
    rcases hcases with h1 | h2v
    · rw [h1]; exact one_dvd 2
    · rw [h2v]
  have hAle : A ≤ (sigmaHom (form Q d)).ker :=
    sup_le (isomSub_le_lin (form Q d)) (scalars_le_lin (form Q d))
  have hrelA1 : A.relIndex (sigmaHom (form Q d)).ker = 1 := by
    have hle1 : A.relIndex (sigmaHom (form Q d)).ker ≤ 1 := by
      have hk := ker_shiftHom (form Q d)
      calc A.relIndex (sigmaHom (form Q d)).ker
          = (shiftHom (form Q d)).ker.index := by
            show (A.subgroupOf (sigmaHom (form Q d)).ker).index = _
            rw [← hk]
        _ = Nat.card (shiftHom (form Q d)).range := Subgroup.index_ker _
        _ ≤ Nat.card (Kˣ ⧸ squaresSub K) :=
            Nat.card_le_card_of_injective
              (fun x : (shiftHom (form Q d)).range => (x : Kˣ ⧸ squaresSub K))
              Subtype.val_injective
        _ = (squaresSub K).index := (Subgroup.index_eq_card (squaresSub K)).symm
        _ = 1 := squaresSub_index_eq_one_of_char_two K h2
    have hpos : 0 < A.relIndex (sigmaHom (form Q d)).ker := by
      haveI : Nonempty ((sigmaHom (form Q d)).ker ⧸ A.subgroupOf (sigmaHom (form Q d)).ker) :=
        ⟨QuotientGroup.mk 1⟩
      exact Nat.card_pos
    omega
  have hAindex : A.index ∣ Nat.card (K ≃+* K) := by
    have hAeq : A.index = Nat.card (sigmaHom (form Q d)).range := by
      calc A.index = A.relIndex (sigmaHom (form Q d)).ker *
            (sigmaHom (form Q d)).ker.index :=
            (Subgroup.relIndex_mul_index hAle).symm
        _ = Nat.card (sigmaHom (form Q d)).range := by
            rw [hrelA1, one_mul]
            exact Subgroup.index_ker _
    rw [hAeq]
    exact (sigmaHom (form Q d)).range.card_subgroup_dvd_card
  have hHindex : H.index ∣ 2 * Nat.card (K ≃+* K) := by
    have hmul : H.index = H.relIndex A * A.index :=
      (Subgroup.relIndex_mul_index hHleA).symm
    rw [hmul]
    exact Nat.mul_dvd_mul hrelHdvd hAindex
  have houter_dvd : Nat.card (simOuter Q d) ∣ H.index := by
    change Nat.card ψ.range ∣ H.index
    rw [← Subgroup.index_ker ψ]
    exact Subgroup.index_dvd_of_le hHker
  exact houter_dvd.trans hHindex

private theorem isSolvable_perm_fin_three : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  have hA : Group.IsSolvable (alternatingGroup (Fin 3)) := by
    have hcyc : IsCyclic (alternatingGroup (Fin 3)) := by
      apply isCyclic_of_prime_card (p := 3)
      rw [nat_card_alternatingGroup (α := Fin 3), Nat.card_fin]
      norm_num
    letI : CommGroup (alternatingGroup (Fin 3)) := hcyc.commGroup
    infer_instance
  refine Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 3)).subtype Equiv.Perm.sign ?_
  rw [Subgroup.range_subtype]
  exact le_of_eq (alternatingGroup_eq_sign_ker (α := Fin 3)).symm

private theorem isSolvable_perm_of_card_dvd_three (X : Type) [Finite X]
    (hX : Nat.card X ∣ 3) : Group.IsSolvable (Equiv.Perm X) := by
  letI : Fintype X := Fintype.ofFinite X
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hX with h1 | h3
  · haveI : Subsingleton X := (Nat.card_eq_one_iff_unique.mp h1).1
    haveI : Subsingleton (Equiv.Perm X) :=
      ⟨fun a b => Equiv.ext fun x => Subsingleton.elim _ _⟩
    infer_instance
  · have hcard : Fintype.card X = 3 := by
      rw [← Nat.card_eq_fintype_card]
      exact h3
    let e : X ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
    haveI : Group.IsSolvable (Equiv.Perm (Fin 3)) := isSolvable_perm_fin_three
    exact Group.isSolvable_of_isSolvable_injective (f := e.permCongrHom.toMonoidHom)
      e.permCongrHom.injective

omit [Finite E] in
private theorem isSolvable_simOuter (Q : QuadraticForm K E) (d : ℕ) :
    Group.IsSolvable (simOuter Q d) := by
  let ψ : SemiSim (form Q d) →* OuterAut (POmega Q d) :=
    (QuotientGroup.mk' (innerAut (POmega Q d))).comp (simAutHom (form Q d))
  refine ⟨3, ?_⟩
  have hmap := map_derivedSeries_eq (MonoidHom.rangeRestrict_surjective ψ) 3
  change Subgroup.derivedSeries ψ.range 3 = ⊥
  rw [← hmap]
  apply bot_unique
  rintro x ⟨a, ha, rfl⟩
  apply Subtype.ext
  change ψ a = 1
  have hω : a ∈ omegaSub (form Q d) := derived_three_le_omega (form Q d) ha
  have hin : simAutHom (form Q d) a ∈ innerAut (POmega Q d) :=
    simAutHom_omegaSub_inner (form Q d) hω
  exact (QuotientGroup.eq_one_iff (simAutHom (form Q d) a)).mpr hin

theorem isSolvable_outer_of_index_three {Q : QuadraticForm K E} {d : ℕ}
    (h : (simOuter Q d).index ∣ 3) : Group.IsSolvable (OuterAut (POmega Q d)) := by
  haveI : Finite (OuterAut (POmega Q d)) :=
    inferInstanceAs (Finite ((MulAut (POmega Q d)) ⧸ innerAut (POmega Q d)))
  let X := OuterAut (POmega Q d) ⧸ simOuter Q d
  have hXcard : Nat.card X ∣ 3 := by
    rw [show Nat.card X = (simOuter Q d).index from (Subgroup.index_eq_card _).symm]
    exact h
  haveI : Group.IsSolvable (Equiv.Perm X) := isSolvable_perm_of_card_dvd_three X hXcard
  haveI : Group.IsSolvable (simOuter Q d) := isSolvable_simOuter (Q := Q) (E := E) d
  have hker : (MulAction.toPermHom (OuterAut (POmega Q d)) X).ker ≤
      (simOuter Q d).subtype.range := by
    change (MulAction.toPermHom (OuterAut (POmega Q d))
      (OuterAut (POmega Q d) ⧸ simOuter Q d)).ker ≤ _
    rw [← Subgroup.normalCore_eq_ker, Subgroup.range_subtype]
    exact Subgroup.normalCore_le _
  exact Group.isSolvable_of_ker_le_range (simOuter Q d).subtype
    (MulAction.toPermHom (OuterAut (POmega Q d)) X) hker


private theorem four_dvd_pow_four_sub_one {a : ℕ} (ha : Odd a) : 4 ∣ a ^ 4 - 1 := by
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

/-- In odd characteristic the similitudes of a split eight-dimensional
model have similitudes image dividing eight times the field automorphism
count. -/
theorem simOuter_card_dvd_of_split_odd {Q : QuadraticForm K E}
    (h : Q.Anisotropic) (hE : Module.finrank K E = 0) (h2 : (2 : K) ≠ 0) :
    Nat.card (simOuter Q 4) ∣ 8 * Nat.card (K ≃+* K) := by
  have hidx : (Omega (form Q 4)).index ∣ 4 :=
    omega_index_form_dvd_four_of_odd (Q := Q) (s := 0) (d := 4) h hE (by omega)
      (by intro hh; omega) h2 (by omega)
  exact simOuter_card_dvd_of_odd (Q := Q) (d := 4) h2 hidx

/-- In characteristic two the similitudes of a split eight-dimensional
model have similitudes image dividing twice the field automorphism
count. -/
theorem simOuter_card_dvd_of_split_char_two {Q : QuadraticForm K E}
    (h : Q.Anisotropic) (hE : Module.finrank K E = 0) (h2 : (2 : K) = 0) :
    Nat.card (simOuter Q 4) ∣ 2 * Nat.card (K ≃+* K) := by
  have hidx : (Omega (form Q 4)).index ≤ 2 := by
    by_cases hK2 : Nat.card K = 2
    · exact omega_index_form_le_two_of_card_zero hK2 hE h (by decide)
    · have hb := omega_index_form_le (Q := Q) h (4 - 2)
      rw [show 4 - 2 + 2 = 4 by omega] at hb
      exact hb.trans (form_two_index_le_two_of_char_two (Q := Q) (s := 0) h hE
        (by omega) (by intro hh; omega) h2 (fun hh => hK2 hh.1))
  exact simOuter_card_dvd_of_char_two (Q := Q) (d := 4) h2 hidx

theorem quadratic_extension_all_of_split_index {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : ℕ}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (hd : 3 ≤ d)
    (e : N ≃* POmega Q d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)
    (hSplitIndex : d = 4 → Module.finrank K E = 0 →
      (simOuter Q d).index ∣ 3) :
    CosetIndexRepetition G := by
  have hsplitSolv : d = 4 → Module.finrank K E = 0 →
      Group.IsSolvable (OuterAut (POmega Q d)) := by
    intro hd4 hf0
    exact isSolvable_outer_of_index_three (hSplitIndex hd4 hf0)
  have hsplitDvd : d = 4 → Module.finrank K E = 0 →
      Nat.card (OuterAut (POmega Q d)) ∣
        6 * Nat.gcd 4 (Nat.card K ^ 4 - 1) * Nat.card (K ≃+* K) := by
    intro hd4 hf0
    subst hd4
    have hidx3 : (simOuter Q 4).index ∣ 3 := hSplitIndex rfl hf0
    have hcardmul : (simOuter Q 4).index * Nat.card (simOuter Q 4) =
        Nat.card (OuterAut (POmega Q 4)) := (simOuter Q 4).index_mul_card
    rw [← hcardmul]
    by_cases h2zero : (2 : K) = 0
    · have hcard := simOuter_card_dvd_of_split_char_two (Q := Q) h hf0 h2zero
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
    · have hcard := simOuter_card_dvd_of_split_odd (Q := Q) h hf0 h2zero
      have hprod := Nat.mul_dvd_mul hidx3 hcard
      obtain ⟨p, f, hp, he, hf⟩ := exists_prime_pow_card K
      have hp2 : p ≠ 2 := ne_two_of_two_ne_zero hp he hf h2zero
      have hoddp : Odd p := (hp.eq_two_or_odd').resolve_left hp2
      have hoddK : Odd (Nat.card K) := by
        rw [he]
        exact hoddp.pow (n := f)
      have h4 : 4 ∣ Nat.card K ^ 4 - 1 := four_dvd_pow_four_sub_one hoddK
      have hgcd4 : Nat.gcd 4 (Nat.card K ^ 4 - 1) = 4 :=
        Nat.gcd_eq_left_iff_dvd.mpr h4
      rw [hgcd4]
      refine hprod.trans ?_
      refine ⟨1, ?_⟩
      ring
  exact quadratic_extension_all_of_split N Q h hs hl hc hd e hC
    hsplitDvd hsplitSolv

#print axioms simOuter_card_dvd_of_odd
#print axioms simOuter_card_dvd_of_char_two
#print axioms isSolvable_outer_of_index_three
#print axioms simOuter_card_dvd_of_split_odd
#print axioms simOuter_card_dvd_of_split_char_two
#print axioms quadratic_extension_all_of_split_index
end Finite
end
end HS.AlmostSimple.Quadratic
