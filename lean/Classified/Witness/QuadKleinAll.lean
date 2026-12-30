module

public import Witness.QuadKleinCase
public import Witness.ProjectiveAll

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

/-- The order of the split eight-dimensional orthogonal group is twice the
order of the general linear group of the underlying four-space. -/
theorem total_split_identity (q : ℕ) (hq : 2 ≤ q) :
    (q - 1) * total q 0 3 = 2 * BinaryMass.linearSize q 4 := by
  simp [total, baseSize, volume, factor, BinaryMass.linearSize, Finset.prod_range_succ,
    Fin.prod_univ_four]
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hpow (k : ℕ) : 1 ≤ q^k := Nat.one_le_pow k q hq0
  have hle4 : q ≤ q^4 := by
    have h : q^1 ≤ q^4 := Nat.pow_le_pow_right hq0 (by decide : 1 ≤ 4)
    simpa using h
  have h2le4 : q^2 ≤ q^4 := Nat.pow_le_pow_right hq0 (by decide : 2 ≤ 4)
  have h3le4 : q^3 ≤ q^4 := Nat.pow_le_pow_right hq0 (by decide : 3 ≤ 4)
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [Nat.cast_sub hq1, Nat.cast_sub (hpow 2), Nat.cast_sub (hpow 3),
      Nat.cast_sub (hpow 4), Nat.cast_sub hle4, Nat.cast_sub h2le4, Nat.cast_sub h3le4]
  simp only [Nat.cast_pow]
  ring

/-- The Klein correspondence turns every simple orthogonal six-space into
the projective special linear group in four dimensions, so the abstract
order inequality needed by `psl_equiv_of_klein` holds in every finite
field. -/
theorem split_six_order (K : Type) [Field K] [Finite K] :
    total (Nat.card K) 0 3 < floorIndex (Nat.card K) 0 3 * Nat.card (PSL(4, K)) := by
  let q := Nat.card K
  have hq2 : 2 ≤ q := by
    have := Finite.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial K)
    omega
  have hid := total_split_identity q hq2
  have hcard := HS.AlmostSimple.FieldGeometry.psl_card (K := K) (n := 4)
  have hcard' : Nat.card (PSL(4, K)) * Nat.gcd 4 (q - 1) * (q - 1) =
      BinaryMass.linearSize q 4 := by
    simpa [q] using hcard
  have hg : Nat.gcd 4 (q - 1) < q^2 := by
    have hg4 : Nat.gcd 4 (q - 1) ≤ 4 :=
      Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 4 (q - 1))
    rcases (show q = 2 ∨ 3 ≤ q by omega) with hqeq | hq3
    · rw [hqeq] at hg4 ⊢; decide
    · have hq3' : 9 ≤ q^2 := by nlinarith
      omega
  have hqm : 0 < q - 1 := by omega
  have hpos : 0 < Nat.card (PSL(4, K)) := Nat.card_pos
  have hmain : (q - 1) * total q 0 3 < (q - 1) * (2 * q^2 * Nat.card (PSL(4, K))) := by
    rw [hid, ← hcard']
    have step := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hg hpos) hqm
    nlinarith only [step]
  have hfloor : floorIndex q 0 3 = 2 * q^2 := by
    simp [floorIndex]
  rw [hfloor]
  exact Nat.lt_of_mul_lt_mul_left hmain

/-- Every finite group with a self-centralizing normal subgroup isomorphic to
a split six-space orthogonal model has index repetition, for every finite
field. -/
theorem split_six_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {K : Type} [Field K] [Finite K]
    {E : Type} [AddCommGroup E] [Module K E] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N]
    (h : Q.Anisotropic) (hs : Module.finrank K E = 0)
    (e : N ≃* POmega Q 3)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1) :
    CosetIndexRepetition G := by
  have ePSL : N ≃* PSL(4, K) :=
    psl_equiv_of_klein Q h hs N e (split_six_order K)
  exact HS.AlmostSimple.FieldGeometry.all_projective_socle N ePSL (Or.inl (by decide)) hC

#print axioms total_split_identity
#print axioms split_six_order
#print axioms split_six_extension

end
end HS.AlmostSimple.Quadratic
