import NT.GroupTheory.CosetPartitions.PacketRounding

namespace HS.Packets

open scoped BigOperators

/-- Stop at a least-cardinality packet which crosses the target.
Removing any one element leaves mass at most the target, so the
overshoot is no larger than a single element. -/
theorem one_packet (s : Finset ℕ) {b e : ℚ} (hb : 0 ≤ b) (hs : b < packetMass s)
    (hwt : ∀ k ∈ s, (k : ℚ)⁻¹ ≤ e) :
    ∃ t ⊆ s, b < packetMass t ∧ packetMass t ≤ b+e := by
  classical
  let C := s.powerset.filter fun t => b < packetMass t
  have hC : C.Nonempty := ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _,hs⟩⟩
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image C Finset.card hC
  obtain ⟨hsub,hm⟩ := Finset.mem_filter.mp ht
  have htₛ := Finset.mem_powerset.mp hsub
  have ht₀ : t.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    simp [he, packetMass, not_lt.mpr hb] at hm
  obtain ⟨k,hk⟩ := ht₀
  have herase : packetMass (t.erase k) ≤ b := by
    by_contra! h
    have he : t.erase k ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans htₛ),h⟩
    have hn := hmin (t.erase k) he
    rw [Finset.card_erase_of_mem hk] at hn
    have hp := Finset.card_pos.mpr ⟨k,hk⟩
    omega
  have hsplit : packetMass (t.erase k) + (k : ℚ)⁻¹ = packetMass t :=
    Finset.sum_erase_add t _ hk
  exact ⟨t,htₛ,hm,hsplit ▸ add_le_add herase (hwt k (htₛ hk))⟩

/-- Repeated threshold selection yields pairwise disjoint packets.
After each selection, subtract its exact weight from the unused mass. -/
theorem disjoint_packets (r : ℕ) (s : Finset ℕ) {b e : ℚ} (hb : 0 ≤ b) (he : 0 ≤ e)
    (hs : (r : ℚ)*(b+e) < packetMass s)
    (hwt : ∀ k ∈ s, (k : ℚ)⁻¹ ≤ e) :
    ∃ f : Fin r → Finset ℕ, (∀ i, f i ⊆ s) ∧
      (∀ i, b < packetMass (f i) ∧ packetMass (f i) ≤ b+e) ∧
      Pairwise (fun i j => Disjoint (f i) (f j)) := by
  induction r generalizing s with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ih =>
    have hbound : 0 ≤ (r : ℚ)*(b+e) := mul_nonneg (Nat.cast_nonneg _) (add_nonneg hb he)
    have hs₀ : b < packetMass s := by
      push_cast at hs
      linarith only [hs,hbound,he]
    obtain ⟨t,ht,ht₀,ht₁⟩ := one_packet s hb hs₀ hwt
    have hsum : packetMass (s \ t) + packetMass t = packetMass s :=
      Finset.sum_sdiff ht
    have hrest : (r : ℚ)*(b+e) < packetMass (s \ t) := by
      push_cast at hs
      linarith only [hs,hsum,ht₁]
    obtain ⟨f,hf,hm,hpair⟩ := ih (s \ t) hrest
      (fun k hk => hwt k (Finset.mem_sdiff.mp hk).1)
    have hdis (i : Fin r) : Disjoint t (f i) := Finset.disjoint_left.mpr
      (fun _ hk hk' => (Finset.mem_sdiff.mp (hf i hk')).2 hk)
    let F : Fin (r+1) → Finset ℕ := Fin.cases t f
    refine ⟨F, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ht (fun j => (hf j).trans Finset.sdiff_subset) i
    · intro i
      exact Fin.cases ⟨ht₀,ht₁⟩ hm i
    · intro i j
      revert j
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        exact Fin.cases (fun hn => (hn rfl).elim) (fun j _ => hdis j) j
      · intro j
        exact Fin.cases (fun _ => (hdis i).symm)
          (fun j hn => hpair (fun he => hn (congrArg Fin.succ he))) j

#print axioms one_packet
#print axioms disjoint_packets

end HS.Packets
