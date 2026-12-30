import NT.GroupTheory.CosetPartitions.AlternatingFactors
import NT.GroupTheory.CosetPartitions.TagBalance
import NT.GroupTheory.CosetPartitions.RosterGroupFacts

namespace HS.PrivateCoordinates

open HS.Fibres HS.AlternatingFactors
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev AltRosterGroup (d : I → ℕ) :=
  RosterGroup (alternatingGroup (Fin 5)) (fun i => alternatingGroup (Fin (d i)))

def alternatingRoster (d : I → ℕ) (hd : ∀ i, 5 ≤ d i) : I → Subgroup (AltRosterGroup d) :=
  roster (X := fun i => Fin (d i)) (0 : Fin 5) (fun i => ⟨0, by have := hd i; omega⟩)

omit [DecidableEq I] in
private theorem reciprocal_sum_of_packets
    (d : I → ℕ) (row : I → Fin 5)
    (hpacket : ∀ t, (∑ i, if row i = t then (d i : ℚ)⁻¹ else 0) = 1) :
    (∑ i, (↑(5 * d i) : ℚ)⁻¹) = 1 := by
  classical
  have hm : (∑ i, (d i : ℚ)⁻¹) = 5 := by
    calc
      _ = ∑ i, ∑ t : Fin 5, if row i = t then (d i : ℚ)⁻¹ else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single (row i)]
        · simp
        · intro t _ h; simp [Ne.symm h]
        · intro h; exact (h (Finset.mem_univ _)).elim
      _ = ∑ t : Fin 5, ∑ i, if row i = t then (d i : ℚ)⁻¹ else 0 := Finset.sum_comm
      _ = _ := by simp_rw [hpacket]; norm_num
  calc
    _ = (5 : ℚ)⁻¹ * (∑ i, (d i : ℚ)⁻¹) := by
      rw [Finset.mul_sum]
      simp [mul_comm]
    _ = _ := by rw [hm]; norm_num

set_option maxHeartbeats 2500000 in
/-- The literal alternating-product part of the quotient-test
nonconverse: the arithmetic packet and valuation supplies remain
explicit inputs. The placement is chosen once, before quantifying
over primes and quotients. The quotient threshold is expressed as a
witnessing index, equivalently at most the maximum listed valuation. -/
theorem alternating_product_from_packets
    (d : I → ℕ) (hd : ∀ i, 5 ≤ d i) (hinj : Function.Injective d)
    (hlabels : 5 < Nat.card I) (row : I → Fin 5)
    (hpacket : ∀ t, (∑ i, if row i = t then (d i : ℚ)⁻¹ else 0) = 1)
    (hsep : ∀ p : ℕ, p.Prime → (∃ j, p ∣ 5*d j) →
      ∀ i j, padicValNat p (5*d j) <
        padicValNat p (Nat.card (alternatingGroup (Fin (d i)))) ) :
    let H := alternatingRoster d hd
    Group.IsPerfect (AltRosterGroup d) ∧
    (∀ i, (H i).index = 5*d i) ∧ Function.Injective (fun i => (H i).index) ∧
    (⨅ i, (H i).normalCore) = ⊥ ∧
    (∀ i j, ∃ a b, Disjoint (cell (H i) a) (cell (H j) b)) ∧
    (∑ i, (↑((H i).index) : ℚ)⁻¹) = 1 ∧
    (∀ a : I → AltRosterGroup d, ¬ ∀ x : AltRosterGroup d, ∃! i, x ∈ cell (H i) (a i)) ∧
    ∃ a : I → AltRosterGroup d, (∀ i, (a i).1 • (0 : Fin 5) = row i) ∧
      ∀ (K : Subgroup (AltRosterGroup d)) [K.Normal] {p : ℕ}, p.Prime →
        (∃ j, p ∣ (H j).index) →
        (∃ j, padicValNat p (Nat.card (AltRosterGroup d ⧸ K)) ≤ padicValNat p ((H j).index)) →
        ∀ q : AltRosterGroup d ⧸ K,
          ∑ i, Nat.card (fibreCell (QuotientGroup.mk' K) (H i) (a i) q) =
            Nat.card (fibreCell (QuotientGroup.mk' K) ⊤ 1 q) := by
  classical
  let P (i : I) : Type := alternatingGroup (Fin (d i))
  let x₀ (i : I) : Fin (d i) := ⟨0, by have := hd i; omega⟩
  let t₀ : Fin 5 := 0
  let H := alternatingRoster d hd
  letI : Nonempty I := Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  letI : MulAction.IsPretransitive (alternatingGroup (Fin 5)) (Fin 5) :=
    alternating_pretransitive (by decide)
  letI (i : I) : MulAction.IsPretransitive (P i) (Fin (d i)) :=
    alternating_pretransitive (by simpa using (show 3 ≤ d i by have := hd i; omega))
  letI : Group.IsPerfect (alternatingGroup (Fin 5)) := alternating_perfect (by decide)
  letI (i : I) : Group.IsPerfect (P i) := alternating_perfect (by simpa using hd i)
  letI (i : I) : IsSimpleGroup (P i) := alternating_simple (by simpa using hd i)
  have horder (i : I) : (H i).index = 5*d i := by
    change (roster (A := alternatingGroup (Fin 5)) (P := P) t₀ x₀ i).index = _
    rw [roster_index]
    simp
  have hdistinct : Function.Injective (fun i => (H i).index) := by
    intro i j h
    apply hinj
    change (H i).index = (H j).index at h
    rw [horder, horder] at h
    omega
  have hcore : (⨅ i, (H i).normalCore) = ⊥ :=
    roster_common_core_bot (A := alternatingGroup (Fin 5)) (P := P) t₀ x₀
  have hpair (i j : I) :
      ∃ a b, Disjoint (cell (H i) a) (cell (H j) b) :=
    pairwise_separate_placements (A := alternatingGroup (Fin 5)) (P := P) t₀ x₀ i j
  have hrecip : (∑ i, (↑((H i).index) : ℚ)⁻¹) = 1 := by
    simp_rw [horder]
    exact reciprocal_sum_of_packets d row hpacket
  have hnoplacement (a : I → AltRosterGroup d) :
      ¬ ∀ x : AltRosterGroup d, ∃! i, x ∈ cell (H i) (a i) :=
    no_placement t₀ x₀ (by simpa using hlabels) a
  have hrows (t : Fin 5) : (∑ i, if row i = t then (Nat.card (Fin (d i)) : ℚ)⁻¹ else 0) = 1 := by
    simpa using hpacket t
  obtain ⟨a, ha, hbalanced⟩ := exact_tag_balance (A := alternatingGroup (Fin 5)) (P := P) t₀ x₀ row hrows
  refine ⟨roster_group_perfect, horder, hdistinct, hcore, hpair, hrecip, hnoplacement,
    a, ha, fun K _ p hp hdiv hq q => ?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, hj⟩ := hq
  obtain ⟨j', hj'⟩ := hdiv
  change p ∣ (H j').index at hj'
  rw [horder j'] at hj'
  change padicValNat p (Nat.card (AltRosterGroup d ⧸ K)) ≤ padicValNat p ((H j).index) at hj
  rw [horder j] at hj
  let ρ := QuotientGroup.mk' K
  have hsmall (i : I) : padicValNat p (Nat.card (AltRosterGroup d ⧸ K)) <
      padicValNat p (Nat.card (P i)) := hj.trans_lt (hsep p hp ⟨j',hj'⟩ i j)
  obtain ⟨φ, hρ⟩ := low_valuation_factors (P := P) ρ hsmall
  change (∑ i, Nat.card (fibreCell ρ (H i) (a i) q)) = Nat.card (fibreCell ρ ⊤ 1 q)
  rw [hρ]
  exact exact_counts_coarsen (tagMap (A := alternatingGroup (Fin 5)) (P := P)) φ H a hbalanced q

#print axioms alternating_product_from_packets

end HS.PrivateCoordinates
