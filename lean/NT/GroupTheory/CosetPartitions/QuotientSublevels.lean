import NT.GroupTheory.CosetPartitions.MovingSupport

namespace HS.Fibres

open scoped BigOperators

variable {G Q I : Type*} [Group G] [Group Q] [Fintype I]

theorem subgroup_order_eq_fibre_times_image (π : G →* Q) (H : Subgroup G) :
    Nat.card H = Nat.card (H ⊓ π.ker : Subgroup G) * Nat.card (H.map π) := by
  let f := π.restrict H
  have hr : f.range = H.map π := by
    change (π.comp H.subtype).range = H.map π
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hk : Nat.card f.ker = Nat.card (H ⊓ π.ker : Subgroup G) := by
    change Nat.card (π.ker.subgroupOf H) = Nat.card (H ⊓ π.ker : Subgroup G)
    rw [← Subgroup.card_map_of_injective (K := π.ker.subgroupOf H) H.subtype_injective,
      Subgroup.subgroupOf_map_subtype, inf_comm]
  rw [← hr, ← hk, ← Subgroup.index_ker]
  exact f.ker.card_mul_index.symm

noncomputable def sublevelMovers (B : I → Subgroup Q) (c : I → ℕ) (p b : ℕ) (t : Q) :
    Finset I := by
  classical
  exact (movers B t).filter fun i => padicValNat p (c i) ≤ b

theorem mem_sublevelMovers {B : I → Subgroup Q} {c : I → ℕ} {p b : ℕ} {t : Q} {i : I} :
    i ∈ sublevelMovers B c p b t ↔ t ∉ B i ∧ padicValNat p (c i) ≤ b := by
  classical
  simp [sublevelMovers]

/-- With a prime-power kernel, every active sublevel has at least
three movers. The collision of two image orders would give equal
original subgroup indices, because their fibre orders are equal powers
of the same prime. -/
theorem p_kernel_sublevel_movers_ge_three [Finite G] [Finite Q]
    {p m b : ℕ} [hp : Fact p.Prime]
    (π : G →* Q) (surj : Function.Surjective π) (hK : Nat.card π.ker = p^m)
    (H : I → Subgroup G) (a : I → G)
    (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i))
    (distinct : Function.Injective fun i => (H i).index) (t : Q) :
    let B := fun i => (H i).map π
    let c := fun i => Nat.card (H i ⊓ π.ker : Subgroup G)
    (sublevelMovers B c p b t).Nonempty → 3 ≤ (sublevelMovers B c p b t).card := by
  classical
  dsimp only
  let B := fun i => (H i).map π
  let c := fun i => Nat.card (H i ⊓ π.ker : Subgroup G)
  intro hactive
  obtain ⟨k, hk⟩ := hactive
  have hkm := mem_sublevelMovers.mp hk
  let A := (movers B t).image fun i => padicValNat p (c i)
  have hkA : padicValNat p (c k) ∈ A :=
    Finset.mem_image.mpr ⟨k, (mem_movers _ _ _).2 hkm.1, rfl⟩
  let hnA : A.Nonempty := ⟨_, hkA⟩
  let w := A.min' hnA
  have hw : ∀ i ∈ movers B t, w ≤ padicValNat p (c i) := fun i hi =>
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have hw_b := (Finset.min'_le _ _ hkA).trans hkm.2
  let M := minimumMovers B t c p w
  have hnM : M.Nonempty := by
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (A.min'_mem hnA)
    exact ⟨j, mem_minimumMovers.mpr ⟨(mem_movers _ _ _).1 hj, he⟩⟩
  have hM : M ⊆ sublevelMovers B c p b t := by
    intro i hi
    obtain ⟨ht, he⟩ := mem_minimumMovers.mp hi
    exact mem_sublevelMovers.mpr ⟨ht, he.le.trans hw_b⟩
  apply le_trans _ (Finset.card_le_card hM)
  have hcount := exact_count π surj H a part
  have hcn (i : I) : c i ≠ 0 := Nat.card_pos.ne'
  have hcPow (i : I) : c i = p^(padicValNat p (c i)) := by
    have hd : c i ∣ p^m := hK ▸ Subgroup.card_dvd_of_le
      (inf_le_right : H i ⊓ π.ker ≤ π.ker)
    obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow hp.out).1 hd
    rw [hv, padicValNat.prime_pow]
  have hpos := Finset.card_pos.mpr hnM
  by_contra hlt
  have hs : M.card = 1 ∨ M.card = 2 := by omega
  rcases hs with hs | hs
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hs
    exact no_single_minimum_mover B (π ∘ a) c t hcount hw hcn i hi
  · obtain ⟨i, j, hne, he⟩ := Finset.card_eq_two.mp hs
    have him : i ∈ M := by simp [he]
    have hjm : j ∈ M := by simp [he]
    have hb := two_minimum_movers_equal_image_order B (π ∘ a) c t hcount hw hcn i j hne he
    have hc : c i = c j := by
      rw [hcPow i, hcPow j, (mem_minimumMovers.mp him).2, (mem_minimumMovers.mp hjm).2]
    have ho : Nat.card (H i) = Nat.card (H j) := by
      rw [subgroup_order_eq_fibre_times_image π (H i), subgroup_order_eq_fibre_times_image π (H j)]
      exact congrArg₂ (· * ·) hc hb
    apply hne (distinct _)
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H j))
    rw [← ho, (H i).card_mul_index, ho, (H j).card_mul_index]

/-- At each sublevel the natural coset code has minimum Hamming
distance at least three. The count is on the actual differing quotient
coordinates, not on the original translates. -/
theorem p_kernel_coset_code_distance [Finite G] [Finite Q]
    {p m b : ℕ} [Fact p.Prime]
    (π : G →* Q) (surj : Function.Surjective π) (hK : Nat.card π.ker = p^m)
    (H : I → Subgroup G) (a : I → G)
    (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i))
    (distinct : Function.Injective fun i => (H i).index) :
    let c := fun i => Nat.card (H i ⊓ π.ker : Subgroup G)
    let S := {i : I // padicValNat p (c i) ≤ b}
    let D : S → Subgroup Q := fun i => (H i.1).map π
    let word := Subgroup.quotientiInfEmbedding D
    ∀ x y : Q ⧸ (⨅ i, D i), x ≠ y →
      3 ≤ Nat.card {i : S // word x i ≠ word y i} := by
  classical
  dsimp only
  let c := fun i => Nat.card (H i ⊓ π.ker : Subgroup G)
  let S := {i : I // padicValNat p (c i) ≤ b}
  let D : S → Subgroup Q := fun i => (H i.1).map π
  let word := Subgroup.quotientiInfEmbedding D
  intro x y
  induction x using Quotient.inductionOn' with | _ x =>
    induction y using Quotient.inductionOn' with | _ y =>
      intro hne
      let t := x⁻¹*y
      let A := sublevelMovers (fun i => (H i).map π) c p b t
      have ht : t ∉ ⨅ i, D i := fun ht => hne (QuotientGroup.eq.mpr ht)
      have hnA : A.Nonempty := by
        have hmiss : ∃ i : S, t ∉ D i := by
          by_contra! hall
          exact ht (Subgroup.mem_iInf.mpr hall)
        obtain ⟨i, hi⟩ := hmiss
        exact ⟨i.1, mem_sublevelMovers.mpr ⟨hi, i.2⟩⟩
      have hA := p_kernel_sublevel_movers_ge_three π surj hK H a part distinct t hnA
      have he : {i : S // word (QuotientGroup.mk x) i ≠ word (QuotientGroup.mk y) i} ≃ A := {
        toFun := fun i => ⟨i.1.1, mem_sublevelMovers.mpr
          ⟨fun h => i.2 (QuotientGroup.eq.mpr h), i.1.2⟩⟩
        invFun := fun i => ⟨⟨i.1, (mem_sublevelMovers.mp i.2).2⟩, fun h =>
          (mem_sublevelMovers.mp i.2).1 (QuotientGroup.eq.mp h)⟩
        left_inv := fun i => Subtype.ext (Subtype.ext rfl)
        right_inv := fun i => Subtype.ext rfl
      }
      change 3 ≤ Nat.card {i : S // word (QuotientGroup.mk x) i ≠ word (QuotientGroup.mk y) i}
      rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_coe]
      exact hA

#print axioms p_kernel_sublevel_movers_ge_three
#print axioms p_kernel_coset_code_distance

end HS.Fibres
