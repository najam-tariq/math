import Mathlib

namespace HS.Fibres

open scoped BigOperators

variable {G Q : Type*} [Group G] [Group Q]

def cell (H : Subgroup G) (a : G) : Set G := {x | a⁻¹ * x ∈ H}

def fibreCell (π : G →* Q) (H : Subgroup G) (a : G) (q : Q) : Set G :=
  {x | π x = q ∧ x ∈ cell H a}

theorem fibreCell_nonempty (π : G →* Q) (H : Subgroup G) (a : G) (q : Q) :
    (fibreCell π H a q).Nonempty ↔ q ∈ cell (H.map π) (π a) := by
  constructor
  · rintro ⟨x, hx, hm⟩
    refine ⟨a⁻¹ * x, hm, ?_⟩
    rw [map_mul, map_inv, hx]
  · rintro ⟨h, hh, he⟩
    refine ⟨a * h, ?_, ?_⟩
    · change π (a * h) = q
      rw [map_mul, he]
      simp
    · change a⁻¹ * (a * h) ∈ H
      simpa

/-- A point on a nonempty coset fibre gives a bijection with
`H ∩ ker π`, by left multiplication on that fibre. -/
def fibreCellEquiv (π : G →* Q) (H : Subgroup G) (a : G) (q : Q)
    (b : fibreCell π H a q) : ↥(H ⊓ π.ker : Subgroup G) ≃ fibreCell π H a q where
  toFun k := ⟨b.1 * k.1, by
    have hb := b.2
    have hk := k.2
    change π b.1 = q ∧ a⁻¹ * b.1 ∈ H at hb
    change k.1 ∈ H ∧ π k.1 = 1 at hk
    change π (b.1 * k.1) = q ∧ a⁻¹ * (b.1 * k.1) ∈ H
    refine ⟨by rw [map_mul, hb.1, hk.2, mul_one], ?_⟩
    rw [← mul_assoc]
    exact H.mul_mem hb.2 hk.1⟩
  invFun x := ⟨b.1⁻¹ * x.1, by
    have hb := b.2
    have hx := x.2
    change π b.1 = q ∧ a⁻¹ * b.1 ∈ H at hb
    change π x.1 = q ∧ a⁻¹ * x.1 ∈ H at hx
    change b.1⁻¹ * x.1 ∈ H ∧ π (b.1⁻¹ * x.1) = 1
    refine ⟨?_, by rw [map_mul, map_inv, hb.1, hx.1, inv_mul_cancel]⟩
    simpa [mul_assoc] using H.mul_mem (H.inv_mem hb.2) hx.2⟩
  left_inv k := by ext; simp
  right_inv x := by ext; simp

noncomputable def indicator (S : Set G) (x : G) : ℕ := by
  classical
  exact if x ∈ S then 1 else 0

theorem fibreCell_card (π : G →* Q) (H : Subgroup G) (a : G) (q : Q) :
    Nat.card (fibreCell π H a q) =
      Nat.card (H ⊓ π.ker : Subgroup G) * indicator (cell (H.map π) (π a)) q := by
  classical
  by_cases hq : q ∈ cell (H.map π) (π a)
  · obtain ⟨x, hx⟩ := (fibreCell_nonempty π H a q).2 hq
    simpa [indicator, hq] using (Nat.card_congr (fibreCellEquiv π H a q ⟨x,hx⟩)).symm
  · haveI : IsEmpty (fibreCell π H a q) := ⟨fun x =>
      hq ((fibreCell_nonempty π H a q).1 ⟨x.1, x.2⟩)⟩
    simp [indicator, hq]

/-- Exact pointwise equality before reduction modulo any prime.
The disjoint union of the actual upstairs cell fibres is the full
fibre, via the unique label of each group element. -/
theorem exact_count {I : Type*} [Fintype I] [Finite G]
    (π : G →* Q) (surj : Function.Surjective π) (H : I → Subgroup G) (a : I → G)
    (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i)) (q : Q) :
    ∑ i, Nat.card (H i ⊓ π.ker : Subgroup G) * indicator (cell ((H i).map π) (π (a i))) q =
      Nat.card π.ker := by
  classical
  let e : (Σ i, fibreCell π (H i) (a i) q) ≃ fibreCell π ⊤ 1 q :=
    Equiv.ofBijective (fun x => ⟨x.2.1, x.2.2.1, by simp [cell]⟩) (by
      constructor
      · rintro ⟨i,x⟩ ⟨j,y⟩ h
        have he : x.1 = y.1 := congrArg Subtype.val h
        obtain ⟨k, _, hk⟩ := part x.1
        have hij := (hk i x.2.2).trans (hk j (he.symm ▸ y.2.2)).symm
        subst j
        exact congrArg (Sigma.mk i) (Subtype.ext he)
      · intro x
        obtain ⟨i, hi, _⟩ := part x.1
        exact ⟨⟨i, x.1, x.2.1, hi⟩, rfl⟩)
  letI (i : I) : Fintype (fibreCell π (H i) (a i) q) := Fintype.ofFinite _
  letI : Fintype (fibreCell π ⊤ 1 q) := Fintype.ofFinite _
  have hcard := Nat.card_congr e
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma] at hcard
  simp_rw [← fibreCell_card, Nat.card_eq_fintype_card]
  rw [hcard, ← Nat.card_eq_fintype_card, fibreCell_card]
  have htop : q ∈ cell ((⊤ : Subgroup G).map π) (π 1) := by
    obtain ⟨x, hx⟩ := surj q
    refine ⟨x, Subgroup.mem_top _, ?_⟩
    simpa using hx
  simp only [indicator, if_pos htop, mul_one, top_inf_eq]

theorem quotient_exact_count {I : Type*} [Fintype I] [Finite G]
    (K : Subgroup G) [K.Normal] (H : I → Subgroup G) (a : I → G)
    (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i)) (q : G ⧸ K) :
    ∑ i, Nat.card (H i ⊓ K : Subgroup G) *
      indicator (cell ((H i).map (QuotientGroup.mk' K)) (QuotientGroup.mk' K (a i))) q =
      Nat.card K := by
  simpa only [QuotientGroup.ker_mk'] using
    exact_count (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K) H a part q

#print axioms fibreCell_card
#print axioms quotient_exact_count

end HS.Fibres
