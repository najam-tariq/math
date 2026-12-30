module

public import Witness.QuadExtCheck
public import Witness.QuadOuter
public import Witness.QuadWide
public import Witness.SolvableQuotient

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

/-- Weighted extension for any residual row whose factors, depth and index
bounds have been kernel-checked. -/
theorem row_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : ℕ}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2:K) ≠ 0) (hd : 3 ≤ d)
    (e : N ≃* POmega Q d)
    (r : ExtRow) (hr : r ∈ extResidualRows)
    (hk : r.key = (d, Nat.card K, s))
    (hDiv : Nat.card (G ⧸ N) ∣ r.t)
    (hQ : CosetIndexRepetition (G ⧸ N)) :
    CosetIndexRepetition G := by
  have hi := residual_index Q h hs hl hc hd e
  have ho : Nat.card N ∣ total (Nat.card K) s d :=
    (Nat.card_congr e.toEquiv).dvd.trans (project_order_dvd Q h hs hl hc d)
  have hmass := ExtRow.apply (X := N) ho hi r (extResidualRows_valid r hr) hk
  exact HS.AlmostSimple.normal_extension N (Nat.pos_iff_ne_zero.mp (extResidualRows_tpos r hr))
    hDiv hQ hmass

/-- Convenience wrapper with the row data supplied existentially, as produced
by the coverage theorem. -/
theorem table_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : ℕ}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2:K) ≠ 0) (hd : 3 ≤ d)
    (e : N ≃* POmega Q d)
    (hRow : ∃ r ∈ extResidualRows,
      r.key = (d, Nat.card K, s) ∧ Nat.card (G ⧸ N) ∣ r.t)
    (hQ : CosetIndexRepetition (G ⧸ N)) :
    CosetIndexRepetition G := by
  obtain ⟨r, hr, hk, hDiv⟩ := hRow
  exact row_extension N Q h hs hl hc hd e r hr hk hDiv hQ

/-- Weighted extension with the quotient repetition premise discharged by the
proved solvability of the outer quotient outside split dimension eight. -/
theorem table_extension_solvable {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : ℕ}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2:K) ≠ 0) (hd : 3 ≤ d)
    (htri : ¬(d = 4 ∧ Module.finrank K E = 0))
    (e : N ≃* POmega Q d)
    (hRow : ∃ r ∈ extResidualRows,
      r.key = (d, Nat.card K, s) ∧ Nat.card (G ⧸ N) ∣ r.t)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1) :
    CosetIndexRepetition G := by
  haveI : Group.IsSolvable (G ⧸ N) :=
    extension_solvable Q d N e h hd htri hC
  exact table_extension N Q h hs hl hc hd e hRow (cosetIndexRepetition_of_solvable (G ⧸ N))

/-- The wide-field extension with the quotient solvability supplied by the
proved outer solvability theorem. -/
theorem wide_extension_solvable {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {d : ℕ}
    (e : N ≃* POmega Q d) (ha : Q.Anisotropic) (hd : 3 ≤ d)
    (he : Module.finrank K E ≤ 2)
    (htri : ¬(d = 4 ∧ Module.finrank K E = 0))
    (hm : 100 ≤ lengthBits (Nat.card K) d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)
    (ht : Nat.card (G ⧸ N) ≤ lengthBits (Nat.card K) d ^ 2) :
    CosetIndexRepetition G := by
  haveI : Group.IsSolvable (G ⧸ N) :=
    extension_solvable Q d N e ha hd htri hC
  exact wide_extension Q N e hd he hm ht

/-- Dimension at least 51 automatically has the wide-field bit length. -/
theorem high_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {d : ℕ}
    (e : N ≃* POmega Q d) (ha : Q.Anisotropic) (hd : 51 ≤ d)
    (he : Module.finrank K E ≤ 2)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)
    (ht : Nat.card (G ⧸ N) ≤ lengthBits (Nat.card K) d ^ 2) :
    CosetIndexRepetition G := by
  have hq : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hx : 2^99 ≤ limit (Nat.card K) d := by
    rw [limit, show (2:ℕ)^99 = 2*2^98 by rw [←pow_succ']]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hq 98).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have hm : 100 ≤ lengthBits (Nat.card K) d :=
    Nat.succ_le_succ ((Nat.le_log2 (by unfold limit; positivity)).mpr hx)
  exact wide_extension_solvable N Q e ha (by omega) he (by omega) hm hC ht

#print axioms row_extension
#print axioms table_extension
#print axioms table_extension_solvable
#print axioms wide_extension_solvable
#print axioms high_extension

end
end HS.AlmostSimple.Quadratic
