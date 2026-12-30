module

public import Witness.QuadExtend
public import Witness.QuadGapCheck

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

open FieldGeometry BinaryMass

theorem gapRows_tpos (r : ExtRow) (hr : r ∈ gapRows) : 0 < r.t := by
  have h : gapRows.all (fun r => decide (0 < r.t)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem quadRows_tpos (r : ExtRow) (hr : r ∈ quadRows) : 0 < r.t := by
  simp only [quadRows, List.mem_append] at hr
  rcases hr with h | h
  · exact extResidualRows_tpos r h
  · exact gapRows_tpos r h

theorem row_extension_quad {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : Nat}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2:K) ≠ 0) (hd : 3 ≤ d)
    (e : N ≃* POmega Q d)
    (r : ExtRow) (hr : r ∈ quadRows)
    (hk : r.key = (d, Nat.card K, s))
    (hDiv : Nat.card (G ⧸ N) ∣ r.t)
    (hQ : CosetIndexRepetition (G ⧸ N)) :
    CosetIndexRepetition G := by
  have hi := residual_index Q h hs hl hc hd e
  have ho : Nat.card N ∣ total (Nat.card K) s d :=
    (Nat.card_congr e.toEquiv).dvd.trans (project_order_dvd Q h hs hl hc d)
  have hmass := ExtRow.apply (X := N) ho hi r (quadRows_valid r hr) hk
  exact normal_extension N (Nat.pos_iff_ne_zero.mp (quadRows_tpos r hr))
    hDiv hQ hmass

theorem table_extension_quad {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : Nat}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2:K) ≠ 0) (hd : 3 ≤ d)
    (e : N ≃* POmega Q d)
    (hRow : ∃ r ∈ quadRows,
      r.key = (d, Nat.card K, s) ∧ Nat.card (G ⧸ N) ∣ r.t)
    (hQ : CosetIndexRepetition (G ⧸ N)) :
    CosetIndexRepetition G := by
  obtain ⟨r, hr, hk, hDiv⟩ := hRow
  exact row_extension_quad N Q h hs hl hc hd e r hr hk hDiv hQ

theorem table_extension_quad_solvable {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : Nat}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2:K) ≠ 0) (hd : 3 ≤ d)
    (htri : ¬(d = 4 ∧ Module.finrank K E = 0))
    (e : N ≃* POmega Q d)
    (hRow : ∃ r ∈ quadRows,
      r.key = (d, Nat.card K, s) ∧ Nat.card (G ⧸ N) ∣ r.t)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1) :
    CosetIndexRepetition G := by
  haveI : Group.IsSolvable (G ⧸ N) :=
    extension_solvable Q d N e h hd htri hC
  exact table_extension_quad N Q h hs hl hc hd e hRow
    (cosetIndexRepetition_of_solvable (G ⧸ N))

theorem middle_extension_solvable {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : Nat}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2:K) ≠ 0) (hd : 3 ≤ d) (hu : 2*d+s ≤ 102)
    (hx : d = 3 → s = 0 → False)
    (htri : ¬(d = 4 ∧ Module.finrank K E = 0))
    (e : N ≃* POmega Q d)
    (hq : wcutoff (2*d+s) ≤ Nat.card K)
    (hbound : quotientMassBound (Nat.card (G ⧸ N)) ≤ 8)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1) :
    CosetIndexRepetition G := by
  have hn : 7 ≤ 2*d+s := by
    by_contra hlt
    have hle : 2*d+s ≤ 6 := by omega
    exact hx (by omega) (by omega)
  haveI : Group.IsSolvable (G ⧸ N) := extension_solvable Q d N e h hd htri hC
  have hi := residual_index Q h hs hl hc hd e
  have ho : Nat.card N ∣ linearSize (Nat.card K) (2*d+s) := by
    have h0 := (Nat.card_congr e.toEquiv).dvd.trans (ambient_size Q d)
    have hnat : 2*d + Module.finrank K E = 2*d + s := by rw [hs]
    rw [hnat] at h0
    exact h0
  have hq1 : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hmass := mid_mass_weighted (X := N) (n := 2*d+s) (q := Nat.card K)
    (t := Nat.card (G ⧸ N)) hn hu hq1 hq ho hi hbound
  exact normal_extension N Nat.card_pos.ne' (dvd_refl _)
    (cosetIndexRepetition_of_solvable (G ⧸ N)) hmass

#print axioms row_extension_quad
#print axioms table_extension_quad
#print axioms table_extension_quad_solvable
#print axioms middle_extension_solvable

end
end HS.AlmostSimple.Quadratic
