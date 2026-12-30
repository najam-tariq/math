import NT.GroupTheory.CosetPartitions.ManuscriptPackets
import NT.GroupTheory.CosetPartitions.AlternatingRoster

namespace HS.Packets

open scoped BigOperators
open HS.Fibres HS.PrivateCoordinates

abbrev PacketLabel (out : Fin 5 → Finset ℕ) := Σ i : Fin 5, ↥(out i)

def packetDegree {out : Fin 5 → Finset ℕ} (i : PacketLabel out) : ℕ := i.2.1

def packetTag {out : Fin 5 → Finset ℕ} (i : PacketLabel out) : Fin 5 := i.1

theorem packet_degrees_injective {out : Fin 5 → Finset ℕ}
    (hd : Pairwise (fun i j => Disjoint (out i) (out j))) :
    Function.Injective (packetDegree (out := out)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change x.1 = y.1 at h
  have hij : i = j := by
    by_contra hn
    exact Finset.disjoint_left.mp (hd hn) (h ▸ x.2) y.2
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext h)

theorem packet_tag_reciprocals {out : Fin 5 → Finset ℕ} (h : ∀ i, packetMass (out i) = 1)
    (t : Fin 5) : (∑ i : PacketLabel out,
      if packetTag i = t then (packetDegree i : ℚ)⁻¹ else 0) = 1 := by
  classical
  rw [Fintype.sum_sigma, Finset.sum_eq_single t]
  · change (∑ x : out t, if t = t then (x.1 : ℚ)⁻¹ else 0) = 1
    simp only [eq_self, if_true]
    exact (Finset.sum_coe_sort (out t) (fun k : ℕ => (k : ℚ)⁻¹)).trans (h t)
  · intro i _ hi
    simp [packetTag, hi]
  · intro ht
    exact (ht (Finset.mem_univ _)).elim

theorem packet_label_card_gt_five {out : Fin 5 → Finset ℕ}
    (hm : ∀ i, packetMass (out i) = 1)
    (hlarge : ∀ i k, k ∈ out i → 6 ≤ k) :
    5 < Nat.card (PacketLabel out) := by
  have hcard : 5 < (out 0).card := by
    have hsum : packetMass (out 0) ≤ ((out 0).card : ℚ)*(6:ℚ)⁻¹ := by
      calc
        _ ≤ ∑ k ∈ out 0, (6:ℚ)⁻¹ := by
          apply Finset.sum_le_sum
          intro k hk
          exact inv_anti₀ (by norm_num) (by exact_mod_cast hlarge 0 k hk)
        _ = _ := by simp [nsmul_eq_mul]
    rw [hm 0] at hsum
    by_contra! h
    have hnat : ((out 0).card : ℚ) ≤ 5 := by exact_mod_cast h
    norm_num at hsum
    linarith only [hsum,hnat]
  apply hcard.trans_le
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun i : Fin 5 => Fintype.card (out i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  simpa only [Fintype.card_coe] using h

def ManuscriptQuotientNonconverse : Prop :=
    ∃ (out : Fin 5 → Finset ℕ) (hd : ∀ i : PacketLabel out, 5 ≤ packetDegree i),
    let I := PacketLabel out
    let d := packetDegree (out := out)
    let G := AltRosterGroup d
    let H := alternatingRoster d hd
    Group.IsPerfect G ∧ Function.Injective (fun i : I => (H i).index) ∧
    (⨅ i, (H i).normalCore) = ⊥ ∧
    (∀ i j, ∃ a b, Disjoint (cell (H i) a) (cell (H j) b)) ∧
    (∑ i, (↑((H i).index) : ℚ)⁻¹) = 1 ∧
      (∀ a : I → G, ¬ ∀ x : G, ∃! i, x ∈ cell (H i) (a i)) ∧
      ∃ a : I → G,
        ∀ (K : Subgroup G) [K.Normal] {p : ℕ}, p.Prime →
          (∃ j, p ∣ (H j).index) →
          (∃ j, padicValNat p (Nat.card (G ⧸ K)) ≤ padicValNat p ((H j).index)) →
          ∀ q : G ⧸ K,
            ∑ i, Nat.card (fibreCell (QuotientGroup.mk' K) (H i) (a i) q) =
              Nat.card (fibreCell (QuotientGroup.mk' K) ⊤ 1 q)

/-- Combine the manuscript construction with its literal
alternating-product quotient test, leaving the specified numeric
bounds as inputs. -/
theorem manuscript_quotient_nonconverse_from_two_bounds
    (hbits : manuscriptBits ≤ 3099628)
    (hmass : (272/100 : ℚ) < manuscriptTailBound) :
    ManuscriptQuotientNonconverse := by
  unfold ManuscriptQuotientNonconverse
  obtain ⟨out,hm,hdis,hdenom⟩ := manuscript_packets_from_two_bounds hbits hmass
  let d := packetDegree (out := out)
  have hd (i : PacketLabel out) : 5 ≤ d i := by
    have h := (hdenom i.1 i.2.1 i.2.2).1
    exact (by decide : 5 ≤ 16777216).trans h.le
  have hc := packet_label_card_gt_five hm (fun i k hk =>
    (by decide : 6 ≤ 16777216).trans (hdenom i k hk).1.le)
  have Hsep := HS.AlternatingFactors.manuscript_factor_valuation_separation d
    (fun i => (hdenom i.1 i.2.1 i.2.2).1)
    (fun i => (hdenom i.1 i.2.1 i.2.2).2.2.1)
    (fun i => (hdenom i.1 i.2.1 i.2.2).2.1)
    (fun i => (hdenom i.1 i.2.1 i.2.2).2.2.2)
  obtain ⟨hp,_,hi,hcore,hsep,hsum,hno,a,_,ha⟩ := alternating_product_from_packets d hd
    (packet_degrees_injective hdis) hc packetTag (packet_tag_reciprocals hm) Hsep
  exact ⟨out,hd,hp,hi,hcore,hsep,hsum,hno,a,@ha⟩

#print axioms manuscript_quotient_nonconverse_from_two_bounds

end HS.Packets
