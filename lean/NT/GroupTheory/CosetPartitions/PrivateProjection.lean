import NT.GroupTheory.CosetPartitions.AlternatingRoster

namespace HS.PrivateCoordinates

open HS.Fibres
open scoped BigOperators

variable {I A T : Type*} {P X : I → Type*} [DecidableEq I]
    [Group A] [∀ i, Group (P i)] [MulAction A T] [∀ i, MulAction (P i) (X i)]

def ontoPrivate (i : I) : RosterGroup A P →* P i :=
  (Pi.evalMonoidHom P i).comp (MonoidHom.snd _ _)

theorem ontoPrivate_surjective (i : I) :
    Function.Surjective (ontoPrivate (A := A) (P := P) i) := by
  intro x
  exact ⟨(1,Pi.mulSingle i x), Pi.mulSingle_eq_same i x⟩

theorem ontoPrivate_roster_same (t₀ : T) (x₀ : ∀ i, X i) (i : I) :
    (roster (A := A) t₀ x₀ i).map (ontoPrivate (P := P) i) =
      MulAction.stabilizer (P i) (x₀ i) := by
  ext u
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ((roster_mem t₀ x₀ i g).1 hg).2
  · intro hu
    refine ⟨(1,Pi.mulSingle i u), (roster_mem t₀ x₀ i _).2 ⟨one_smul _ _,?_⟩,
      Pi.mulSingle_eq_same i u⟩
    change u • x₀ i = x₀ i at hu
    simpa only [Pi.mulSingle_eq_same] using hu

theorem ontoPrivate_roster_other (t₀ : T) (x₀ : ∀ i, X i) {i j : I} (hne : i ≠ j) :
    (roster (A := A) t₀ x₀ j).map (ontoPrivate (P := P) i) = ⊤ := by
  apply eq_top_iff.mpr
  intro u _
  refine ⟨(1,Pi.mulSingle i u), (roster_mem t₀ x₀ j _).2 ⟨one_smul _ _,?_⟩,
    Pi.mulSingle_eq_same i u⟩
  simp [Pi.mulSingle_eq_of_ne hne.symm]

omit [DecidableEq I] in
theorem full_fibre_order {G Q : Type*} [Group G] [Group Q] (ρ : G →* Q)
    (hsurj : Function.Surjective ρ) (q : Q) :
    Nat.card (fibreCell ρ ⊤ 1 q) = Nat.card ρ.ker := by
  obtain ⟨x,rfl⟩ := hsurj q
  have hx : ρ x ∈ cell ((⊤ : Subgroup G).map ρ) (ρ 1) := by
    refine ⟨x,Subgroup.mem_top _,?_⟩
    simp
  rw [fibreCell_card, top_inf_eq]
  simp only [indicator, if_pos hx, mul_one]

section Orders

variable [Finite A] [Finite I] [∀ i, Finite (P i)]
  [MulAction.IsPretransitive A T] [∀ i, MulAction.IsPretransitive (P i) (X i)]

omit [Finite A] [Finite I] [∀ i, Finite (P i)] in
theorem private_projection_kernel_fibre_order (i : I) :
    Nat.card (RosterGroup A P) =
      Nat.card (ontoPrivate (A := A) (P := P) i).ker * Nat.card (P i) := by
  let ρ := ontoPrivate (A := A) (P := P) i
  have hmap : (⊤ : Subgroup (RosterGroup A P)).map ρ = ⊤ := by
    rw [← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr (ontoPrivate_surjective (A := A) (P := P) i)
  have h := subgroup_order_eq_fibre_times_image ρ ⊤
  simpa only [Subgroup.card_top, top_inf_eq, hmap] using h

omit [Finite A] [Finite I] in
/-- In the private projection, the selected label contributes precisely
one tag's share of a fibre when its private point condition holds. -/
theorem private_projection_selected_order (t₀ : T) (x₀ : ∀ i, X i) (i : I) :
    Nat.card (roster (A := A) t₀ x₀ i ⊓ (ontoPrivate (P := P) i).ker : Subgroup (RosterGroup A P)) *
      Nat.card T = Nat.card (ontoPrivate (A := A) (P := P) i).ker := by
  let ρ := ontoPrivate (A := A) (P := P) i
  let H := roster (A := A) (P := P) t₀ x₀ i
  let c := Nat.card (H ⊓ ρ.ker : Subgroup (RosterGroup A P))
  let B := MulAction.stabilizer (P i) (x₀ i)
  have hi : H.index = Nat.card T * Nat.card (X i) := roster_index (A := A) (P := P) t₀ x₀ i
  have hB : Nat.card B * Nat.card (X i) = Nat.card (P i) := by
    rw [← MulAction.index_stabilizer_of_transitive (P i) (x₀ i)]
    exact B.card_mul_index
  have hc : Nat.card H = c * Nat.card B := by
    rw [subgroup_order_eq_fibre_times_image ρ H]
    exact congrArg (c * ·) (congrArg (fun K : Subgroup (P i) => Nat.card K)
      (ontoPrivate_roster_same (A := A) (P := P) t₀ x₀ i))
  have hG := H.card_mul_index
  rw [hc,hi] at hG
  change c * Nat.card T = Nat.card ρ.ker
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := P i))
  calc
    _ = (c * Nat.card B) * (Nat.card T * Nat.card (X i)) := by rw [← hB]; ring
    _ = Nat.card (RosterGroup A P) := hG
    _ = _ := private_projection_kernel_fibre_order (A := A) (P := P) i

theorem private_projection_selected_density (t₀ : T)
    (x₀ : ∀ j, X j) (i : I) [DecidableEq (X i)] (a : RosterGroup A P) (q : P i) :
    Nat.card (fibreCell (ontoPrivate (A := A) i) (roster t₀ x₀ i) a q) * Nat.card T =
      if q • x₀ i = a.2 i • x₀ i then Nat.card (ontoPrivate (A := A) (P := P) i).ker else 0 := by
  classical
  have hcell :
      q ∈ cell ((roster (A := A) t₀ x₀ i).map (ontoPrivate (P := P) i)) (a.2 i) ↔
        q • x₀ i = a.2 i • x₀ i := by
    rw [ontoPrivate_roster_same]
    change ((a.2 i)⁻¹ * q) • x₀ i = x₀ i ↔ _
    simp only [mul_smul, inv_smul_eq_iff]
  rw [fibreCell_card]
  change (_ * indicator (cell ((roster (A := A) t₀ x₀ i).map (ontoPrivate (P := P) i)) (a.2 i))
    q)*Nat.card T = _
  by_cases h : q • x₀ i = a.2 i • x₀ i
  · simp only [indicator, if_pos (hcell.2 h), if_pos h, mul_one]
    exact private_projection_selected_order (A := A) (P := P) t₀ x₀ i
  · simp only [indicator, if_neg (fun hn => h (hcell.1 hn)), if_neg h, mul_zero, zero_mul]

end Orders

theorem private_projection_other_constant (t₀ : T) (x₀ : ∀ i, X i)
    {i j : I} (hne : i ≠ j) (a : RosterGroup A P) (q : P i) :
    Nat.card (fibreCell (ontoPrivate (A := A) i) (roster t₀ x₀ j) a q) =
      Nat.card (roster (A := A) t₀ x₀ j ⊓ (ontoPrivate (P := P) i).ker : Subgroup (RosterGroup A P)) := by
  classical
  rw [fibreCell_card, ontoPrivate_roster_other _ _ hne]
  have h : q ∈ cell (⊤ : Subgroup (P i)) (ontoPrivate (A := A) i a) := Subgroup.mem_top _
  simp only [indicator, if_pos h, mul_one]

/-- For each nontrivial private alphabet, projection to that private
factor detects failure: only the selected label changes, and its
positive contribution on the head disappears off the head. -/
theorem private_projection_detects_failure [Finite A] [Fintype I] [∀ j, Finite (P j)]
    (t₀ : T) (x₀ : ∀ j, X j) (i : I) [Nontrivial (X i)]
    [MulAction.IsPretransitive (P i) (X i)] (a : I → RosterGroup A P) :
    ∃ q : P i, (∑ j, Nat.card (fibreCell (ontoPrivate (A := A) i) (roster t₀ x₀ j) (a j) q)) ≠
      Nat.card (fibreCell (ontoPrivate (A := A) (P := P) i) ⊤ 1 q) := by
  classical
  let ρ := ontoPrivate (A := A) (P := P) i
  let H := roster (A := A) (P := P) t₀ x₀
  let q₀ : P i := ρ (a i)
  obtain ⟨y,hy⟩ := exists_ne (x₀ i)
  obtain ⟨u,hu⟩ := MulAction.exists_smul_eq (P i) (x₀ i) y
  let q₁ := q₀*u
  have hmap : (H i).map ρ = MulAction.stabilizer (P i) (x₀ i) := ontoPrivate_roster_same _ _ _
  have hin : q₀ ∈ cell ((H i).map ρ) (ρ (a i)) := by
    change (ρ (a i))⁻¹ * ρ (a i) ∈ (H i).map ρ
    simp
  have hout : q₁ ∉ cell ((H i).map ρ) (ρ (a i)) := by
    rw [hmap]
    change ¬ (q₀⁻¹*(q₀*u)) • x₀ i = x₀ i
    have he : q₀⁻¹*(q₀*u) = u := by simp
    rw [he,hu]
    exact hy
  have hf₀ : Nat.card (fibreCell ρ (H i) (a i) q₀) =
      Nat.card (H i ⊓ ρ.ker : Subgroup (RosterGroup A P)) := by
    rw [fibreCell_card]
    simp only [indicator, if_pos hin, mul_one]
  have hf₁ : Nat.card (fibreCell ρ (H i) (a i) q₁) = 0 := by
    rw [fibreCell_card]
    simp only [indicator, if_neg hout, mul_zero]
  have hconst : (∑ j ∈ Finset.univ.erase i, Nat.card (fibreCell ρ (H j) (a j) q₀)) =
      ∑ j ∈ Finset.univ.erase i, Nat.card (fibreCell ρ (H j) (a j) q₁) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (private_projection_other_constant t₀ x₀ (Finset.mem_erase.mp hj).1.symm (a j) q₀).trans
      (private_projection_other_constant t₀ x₀ (Finset.mem_erase.mp hj).1.symm (a j) q₁).symm
  by_contra! h
  have e₀ := h q₀
  have e₁ := h q₁
  rw [full_fibre_order ρ (ontoPrivate_surjective i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at e₀ e₁
  change (∑ j ∈ Finset.univ.erase i, Nat.card (fibreCell ρ (H j) (a j) q₀)) +
    Nat.card (fibreCell ρ (H i) (a i) q₀) = Nat.card ρ.ker at e₀
  change (∑ j ∈ Finset.univ.erase i, Nat.card (fibreCell ρ (H j) (a j) q₁)) +
    Nat.card (fibreCell ρ (H i) (a i) q₁) = Nat.card ρ.ker at e₁
  rw [hf₀,hconst] at e₀
  rw [hf₁] at e₁
  have hp : 0 < Nat.card (H i ⊓ ρ.ker : Subgroup (RosterGroup A P)) := Nat.card_pos
  omega

#print axioms private_projection_selected_density
#print axioms private_projection_detects_failure

end HS.PrivateCoordinates
