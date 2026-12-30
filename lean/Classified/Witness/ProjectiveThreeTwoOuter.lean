module

public import Witness.ProjectiveThreeTwoSimple
public import Witness.AlternatingSixOuter

@[expose] public section

open Matrix
open scoped MatrixGroups
namespace HS.AlmostSimple

private abbrev Mat := Matrix (Fin 3) (Fin 3) (ZMod 2)

private def sevenMatrices : Finset Mat :=
  Finset.univ.filter (fun m => m ^ 7 = 1 ∧ m ≠ 1)

private def fixedFirstMatrices : Finset Mat :=
  sevenMatrices.filter (fun m =>
    (threeTwoA.val * m)^4=1 ∧ (threeTwoA.val * m)^2≠1 ∧
      (threeTwoA.val^2*m)^3=1 ∧ threeTwoA.val^2*m≠1)

set_option maxHeartbeats 6000000 in
private theorem sevenMatrices_card : sevenMatrices.card = 48 := by decide +kernel

set_option maxHeartbeats 6000000 in
private theorem fixedFirstMatrices_card : fixedFirstMatrices.card = 7 := by decide +kernel

private theorem order_seven_mem {g : SLThreeTwo} (h : orderOf g = 7) :
    g.val ∈ sevenMatrices := by
  have hp : g ^ 7 = 1 := h ▸ pow_orderOf_eq_one g
  have hn : g ≠ 1 := by rintro rfl; simp at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Subtype.val hp,fun h => hn (Subtype.ext h)⟩

private theorem aut_eq_of_gen {f g : MulAut SLThreeTwo}
    (ha : f threeTwoA = g threeTwoA) (hc : f threeTwoC = g threeTwoC) : f = g := by
  let N := f.toMonoidHom.eqLocus g.toMonoidHom
  have hN : N = ⊤ := slThreeTwo_subgroup_eq_top N ha hc
  apply MulEquiv.ext
  intro x
  change x ∈ N
  rw [hN]
  exact Subgroup.mem_top x

private theorem orbit_a_card_le :
    Nat.card (MulAction.orbit (MulAut SLThreeTwo) threeTwoA) ≤ 48 := by
  let f (g : MulAction.orbit (MulAut SLThreeTwo) threeTwoA) : sevenMatrices := ⟨g.1.val,by
    obtain ⟨aut,he⟩ := g.2
    apply order_seven_mem
    change aut threeTwoA = g.1 at he
    rw [← he]
    exact (orderOf_injective aut.toMonoidHom aut.injective _).trans order_threeTwoA⟩
  have h := Nat.card_le_card_of_injective f (by
    intro x y hxy
    exact Subtype.ext (Subtype.ext (congrArg (fun p : sevenMatrices => p.val) hxy)))
  exact h.trans_eq (show Nat.card sevenMatrices = 48 by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,sevenMatrices_card])

private theorem fixed_a_matrix_mem (f : MulAut SLThreeTwo)
    (hfix : f threeTwoA = threeTwoA) : (f threeTwoC).val ∈ fixedFirstMatrices := by
  have h7 : orderOf (f threeTwoC) = 7 :=
    (orderOf_injective f.toMonoidHom f.injective _).trans order_threeTwoC
  have h4 : orderOf (threeTwoA * f threeTwoC) = 4 := by
    rw [← hfix, ← map_mul]
    exact (orderOf_injective f.toMonoidHom f.injective _).trans order_threeTwoA_mul_C
  have h3 : orderOf (threeTwoA^2 * f threeTwoC) = 3 := by
    rw [← hfix, ← map_pow, ← map_mul]
    exact (orderOf_injective f.toMonoidHom f.injective _).trans order_threeTwoA_sq_mul_C
  have hp4 : (threeTwoA * f threeTwoC)^4 = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [h4]
  have hp3 : (threeTwoA^2 * f threeTwoC)^3 = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [h3]
  have hn2 : (threeTwoA * f threeTwoC)^2 ≠ 1 := by
    intro h
    have hd := orderOf_dvd_iff_pow_eq_one.mpr h
    rw [h4] at hd
    exact (by decide : ¬ ((4:ℕ) ∣ 2)) hd
  have hn1 : threeTwoA^2 * f threeTwoC ≠ 1 := by
    intro h
    rw [h,orderOf_one] at h3
    omega
  exact Finset.mem_filter.mpr ⟨order_seven_mem h7,congrArg Subtype.val hp4,
    fun h => hn2 (Subtype.ext h),congrArg Subtype.val hp3,fun h => hn1 (Subtype.ext h)⟩

private theorem stabilizer_a_card_le :
    Nat.card (MulAction.stabilizer (MulAut SLThreeTwo) threeTwoA) ≤ 7 := by
  let f (g : MulAction.stabilizer (MulAut SLThreeTwo) threeTwoA) : fixedFirstMatrices :=
    ⟨(g.1 threeTwoC).val,fixed_a_matrix_mem g.1 g.2⟩
  have h := Nat.card_le_card_of_injective f (by
    intro x y hxy
    exact Subtype.ext (aut_eq_of_gen (show x.1 threeTwoA = y.1 threeTwoA from x.2.trans y.2.symm)
      (Subtype.ext (congrArg (fun p : fixedFirstMatrices => p.val) hxy))))
  exact h.trans_eq (show Nat.card fixedFirstMatrices = 7 by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,fixedFirstMatrices_card])

/-- Any automorphism is determined by the two certified generators.
There are at most 48 images of the first, and at most seven independent
choices for the second in its stabilizer. -/
theorem slThreeTwo_automorphism_card_le : Nat.card (MulAut SLThreeTwo) ≤ 336 := by
  rw [← Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (MulAut SLThreeTwo) threeTwoA),
    Nat.card_prod]
  exact Nat.mul_le_mul orbit_a_card_le stabilizer_a_card_le

private theorem slThreeTwo_inner_card : Nat.card (innerAut SLThreeTwo) = 168 := by
  have hInj : Function.Injective (MulAut.conj : SLThreeTwo →* MulAut SLThreeTwo) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro g hg
    have hg' : (MulAut.conj : SLThreeTwo →* MulAut SLThreeTwo) g = 1 := hg
    have hz : g ∈ Subgroup.center SLThreeTwo := by
      apply Subgroup.mem_center_iff.mpr
      intro h
      have he := congrArg (fun f : MulAut SLThreeTwo => f h) hg'
      change g * h * g⁻¹ = h at he
      simpa [mul_assoc] using (congrArg (· * g) he).symm
    rwa [slThreeTwo_center] at hz
  exact (Nat.card_congr (Equiv.ofInjective (MulAut.conj : SLThreeTwo →* MulAut SLThreeTwo) hInj)).symm.trans
    slThreeTwo_card

theorem pslThreeTwo_outer_card_dvd_two : Nat.card (OuterAut (PSL(3,ZMod 2))) ∣ 2 := by
  rw [Nat.card_congr (outerAutCongr pslThreeTwoEquivSL).toEquiv]
  have he := Subgroup.card_eq_card_quotient_mul_card_subgroup (innerAut SLThreeTwo)
  rw [slThreeTwo_inner_card] at he
  change _ = Nat.card (OuterAut SLThreeTwo) * 168 at he
  have h := slThreeTwo_automorphism_card_le
  rw [he] at h
  letI : Finite (MulAut SLThreeTwo) := Finite.of_injective
    (fun f : MulAut SLThreeTwo => (f : SLThreeTwo → SLThreeTwo)) DFunLike.coe_injective
  letI : Finite (OuterAut SLThreeTwo) := inferInstanceAs (Finite (MulAut SLThreeTwo ⧸ innerAut SLThreeTwo))
  have hp : 0 < Nat.card (OuterAut SLThreeTwo) := Nat.card_pos
  have h' : Nat.card (OuterAut SLThreeTwo) = 1 ∨ Nat.card (OuterAut SLThreeTwo) = 2 := by omega
  rcases h' with h' | h' <;> norm_num [h']

/-- All finite almost-simple extensions of the literal projective linear
socle PSL₃(2) satisfy the coset-index repetition conclusion. The trivial
centralizer is the almost-simple group hypothesis, not an order input. -/
theorem pslThreeTwo_almostSimple_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(3,ZMod 2))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G := by
  apply pslThreeTwo_extension_of_identification N e
  exact (quotient_card_dvd_outer N hC).trans ((Nat.card_congr (outerAutCongr e).toEquiv).symm ▸
    pslThreeTwo_outer_card_dvd_two)

#print axioms slThreeTwo_automorphism_card_le
#print axioms pslThreeTwo_outer_card_dvd_two
#print axioms pslThreeTwo_almostSimple_extension
end HS.AlmostSimple
