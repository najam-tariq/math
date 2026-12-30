import NT.GroupTheory.CosetPartitions.PrivateCoordinates

namespace HS.PrivateCoordinates

open HS.Fibres
open scoped BigOperators

variable {I A Q : Type*} {P : I → Type*} [DecidableEq I]
    [Group A] [Group Q] [∀ i, Group (P i)]

def privateEmbed (i : I) : P i →* RosterGroup A P :=
  (MonoidHom.inr A _).comp (MonoidHom.mulSingle P i)

/-- A homomorphism into a finite group of smaller p-valuation than
every simple private factor must factor through the tag. -/
theorem low_valuation_factors [Finite I] [Finite Q] [∀ i, Finite (P i)]
    [∀ i, IsSimpleGroup (P i)] {p : ℕ} [Fact p.Prime]
    (ρ : RosterGroup A P →* Q)
    (hsmall : ∀ i, padicValNat p (Nat.card Q) < padicValNat p (Nat.card (P i))) :
    ∃ φ : A →* Q, ρ = φ.comp (tagMap (A := A) (P := P)) := by
  have kill (i : I) (x : P i) : ρ (privateEmbed i x) = 1 := by
    let f := ρ.comp (privateEmbed i)
    rcases f.normal_ker.eq_bot_or_eq_top with hb | ht
    · have hc : Nat.card f.range = Nat.card (P i) := by
        rw [← Subgroup.index_ker, hb, Subgroup.index_bot]
      have hd := f.range.card_subgroup_dvd_card
      rw [hc] at hd
      exact (hsmall i).not_ge ((padicValNat_dvd_iff_le Nat.card_pos.ne').mp
        (pow_padicValNat_dvd.trans hd)) |>.elim
    · have hm : x ∈ f.ker := ht.symm ▸ Subgroup.mem_top _
      exact hm
  have hzero : ρ.comp (MonoidHom.inr A (∀ i, P i)) = 1 :=
    MonoidHom.pi_ext kill
  refine ⟨ρ.comp (MonoidHom.inl A (∀ i, P i)), ?_⟩
  ext g
  have h : ρ ((1,g.2) : RosterGroup A P) = 1 :=
    DFunLike.congr_fun hzero g.2
  change ρ g = ρ (g.1,1)
  calc
    _ = ρ ((g.1,1) * (1,g.2)) := by simp
    _ = _ := by rw [map_mul, h, mul_one]

section PushCounts

variable {G : Type*} [Group G]

/-- Count a coarse fibre as a disjoint sum over its finer fibres.
No assumption that the cells upstairs are a partition is used. -/
theorem count_composite_fibre [Finite G] [Finite A] (π : G →* A) (φ : A →* Q)
    (H : Subgroup G) (a : G) (q : Q) :
    let S := {u : A // φ u = q}
    let _ : Fintype S := Fintype.ofFinite S
    Nat.card (fibreCell (φ.comp π) H a q) =
      ∑ u : S, Nat.card (fibreCell π H a u.1) := by
  classical
  dsimp only
  let S := {u : A // φ u = q}
  letI : Fintype S := Fintype.ofFinite S
  let e : fibreCell (φ.comp π) H a q ≃ (Σ u : S, fibreCell π H a u.1) := {
    toFun := fun x => ⟨⟨π x.1,x.2.1⟩, ⟨x.1,rfl,x.2.2⟩⟩
    invFun := fun y => ⟨y.2.1, ((congrArg φ y.2.2.1).trans y.1.2), y.2.2.2⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨u,hu⟩, x, hxu, hx⟩
      dsimp at hxu
      subst u
      rfl
  }
  letI : Fintype (fibreCell (φ.comp π) H a q) := Fintype.ofFinite _
  letI (u : S) : Fintype (fibreCell π H a u.1) := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card,Fintype.card_sigma] using Nat.card_congr e

omit [DecidableEq I] in
/-- Exact counts on every fine quotient point remain exact after
coarsening, including for overlapping cells. -/
theorem exact_counts_coarsen [Finite G] [Finite A] [Fintype I] (π : G →* A)
    (φ : A →* Q)
    (H : I → Subgroup G) (a : I → G)
    (balanced : ∀ u, ∑ i, Nat.card (fibreCell π (H i) (a i) u) =
      Nat.card (fibreCell π ⊤ 1 u)) (q : Q) :
    ∑ i, Nat.card (fibreCell (φ.comp π) (H i) (a i) q) =
      Nat.card (fibreCell (φ.comp π) ⊤ 1 q) := by
  let S := {u : A // φ u = q}
  letI : Fintype S := Fintype.ofFinite S
  have hf (D : Subgroup G) (d : G) : Nat.card (fibreCell (φ.comp π) D d q) =
      ∑ u : S, Nat.card (fibreCell π D d u.1) := count_composite_fibre π φ D d q
  simp_rw [hf]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun u _ => balanced u.1)

end PushCounts

#print axioms low_valuation_factors
#print axioms exact_counts_coarsen

end HS.PrivateCoordinates
