module

public import Witness.QuadParabolicIndex

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

open QuadraticMap

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]

omit [Finite K] [Finite E] in
/-- A reflection is an involution in every characteristic. -/
theorem reflect_mul_self (Q : QuadraticForm K E) {v : E} (hv : Q v ≠ 0) :
    reflect Q hv * reflect Q hv = 1 := by
  apply ortho_ext Q
  intro x
  change (reflect Q hv).val ((reflect Q hv).val x) = x
  rw [reflect_apply, reflect_apply, polar_sub_right, polar_smul_right,
    smul_eq_mul]
  have hself : polar Q v v = (2 : K) * Q v := by
    rw [polar_self, two_smul, two_mul]
  rw [hself]
  have hc : (Q v)⁻¹ * (polar Q v x - (Q v)⁻¹ * polar Q v x * ((2 : K) * Q v)) =
      -((Q v)⁻¹ * polar Q v x) := by
    field_simp
    ring
  rw [hc]
  rw [neg_smul]
  abel

/-- Finite double counting for maps with fibres of cardinality at most `k`. -/
theorem card_le_mul_card_of_fibers_le {A B : Type} [Finite A] [Finite B] (f : A → B) (k : ℕ)
    (hf : ∀ b, Nat.card {a : A // f a = b} ≤ k) :
    Nat.card A ≤ k * Nat.card B := by
  classical
  haveI := Fintype.ofFinite A
  haveI := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hA : Fintype.card A = ∑ b : B, Fintype.card {a : A // f a = b} := by
    rw [← Fintype.card_sigma]
    exact (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm
  rw [hA]
  calc ∑ b : B, Fintype.card {a : A // f a = b}
      ≤ ∑ _b : B, k := by
        apply Finset.sum_le_sum
        intro b _
        have hb := hf b
        rwa [Nat.card_eq_fintype_card] at hb
    _ = k * Fintype.card B := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- In an anisotropic plane the derived orthogonal group has index at most
four. -/
theorem omega_index_aniso_plane_le_four {Q : QuadraticForm K E}
    (h : Q.Anisotropic) (hs : Nat.card E = Nat.card K ^ 2) :
    (Omega Q).index ≤ 4 := by
  classical
  have hk : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hE : 1 < Nat.card E := by rw [hs]; exact one_lt_pow₀ hk (by decide)
  haveI : Nontrivial E := Finite.one_lt_card_iff_nontrivial.mp hE
  obtain ⟨x, hx⟩ : ∃ x : E, x ≠ 0 := exists_ne 0
  have hQx : Q x ≠ 0 := fun e => hx (h x e)
  have hperpcard : Nat.card (perp Q x) = Nat.card K := perp_count Q h hs hx
  haveI : Nontrivial (perp Q x) := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    rw [hperpcard]; exact hk
  obtain ⟨w, hw0⟩ := exists_ne (0 : perp Q x)
  have hwne : w.val ≠ 0 := fun e => hw0 (Subtype.ext e)
  have hwx : polar Q x w.val = 0 := w.property
  have hwQ : Q w.val ≠ 0 := fun e => hwne (h _ e)
  let R : orth Q := reflect Q hwQ
  have hRx : R.val x = x := by
    change (reflect Q hwQ).val x = x
    rw [reflect_apply]
    have h1 : polar Q w.val x = 0 := by rw [polar_comm]; exact hwx
    rw [h1, mul_zero, zero_smul, sub_zero]
  have hRne : R ≠ 1 := by
    obtain ⟨z, hz⟩ := no_radical Q h hs hwne
    intro he
    have hh : R.val z = z := by rw [he]; rfl
    change (reflect Q hwQ).val z = z at hh
    rw [reflect_apply, sub_eq_self, smul_eq_zero] at hh
    rcases hh with h0 | h0
    · rcases mul_eq_zero.mp h0 with e | e
      · exact absurd e (inv_ne_zero hwQ)
      · exact hz e
    · exact hwne h0
  have hR2 : R * R = 1 := reflect_mul_self Q hwQ
  have hfix : ∀ z : E, R.val z = z ↔ ∃ a : K, a • x = z := by
    intro z
    change (reflect Q hwQ).val z = z ↔ _
    rw [reflect_apply, sub_eq_self, smul_eq_zero]
    constructor
    · rintro (h0 | h0)
      · have hp : polar Q w.val z = 0 := by
          rcases mul_eq_zero.mp h0 with e | e
          · exact absurd e (inv_ne_zero hwQ)
          · exact e
        have hvw : polar Q w.val x = 0 := by rw [polar_comm]; exact hwx
        obtain ⟨b, hb⟩ := perp_line Q h hs hwne hx hvw hp
        exact ⟨b, hb⟩
      · exact absurd h0 hwne
    · rintro ⟨a, rfl⟩
      left
      simp [polar_comm Q w.val x, hwx]
  let g : level Q x → orth Q := fun y =>
    if hy : y.val = x then 1
    else reflect Q (show Q (x - y.val) ≠ 0 from
      fun e => (fun hh : x = y.val => hy hh.symm) (sub_eq_zero.mp (h _ e)))
  have hgx : ∀ y : level Q x, (g y).val x = y.val := by
    intro y
    by_cases hy : y.val = x
    · simp [g, hy]
    · have hn : x ≠ y.val := fun hh => hy hh.symm
      have he : Q x = Q y.val := y.property.symm
      simp only [g, dif_neg hy]
      exact reflect_diff Q h he hn
  have hginv : ∀ y : level Q x, g y * g y = 1 := by
    intro y
    by_cases hy : y.val = x
    · simp [g, hy]
    · simp only [g, dif_neg hy]
      exact reflect_mul_self Q _
  let t : level Q x → Omega Q := fun y =>
    ⟨⁅g y, R⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
  have hfiber : ∀ b : Omega Q, Nat.card {y : level Q x // t y = b} ≤ 2 := by
    intro b
    by_cases hne : Nonempty {y : level Q x // t y = b}
    · obtain ⟨z, hz⟩ := hne
      have key : ∀ y : {y : level Q x // t y = b},
          y.val.val = z.val ∨ y.val.val = - z.val := by
        intro y
        have hc : ⁅g y.val, R⁆ = ⁅g z, R⁆ := by
          simpa [t] using congrArg Subtype.val (y.property.trans hz.symm)
        have hcomm : g y.val * R * (g y.val)⁻¹ * R⁻¹ =
            g z * R * (g z)⁻¹ * R⁻¹ := by
          rwa [commutatorElement_def, commutatorElement_def] at hc
        have hinvy : (g y.val)⁻¹ = g y.val :=
          inv_eq_of_mul_eq_one_right (hginv y.val)
        have hinvz : (g z)⁻¹ = g z :=
          inv_eq_of_mul_eq_one_right (hginv z)
        have hinvR : R⁻¹ = R := inv_eq_of_mul_eq_one_right hR2
        rw [hinvy, hinvz, hinvR] at hcomm
        have h2 : g y.val * R * g y.val = g z * R * g z := by
          have hh := congrArg (fun u : orth Q => u * R) hcomm
          simpa [mul_assoc, hR2] using hh
        have hfixR : (g z * g y.val) * R * ((g z * g y.val)⁻¹) = R := by
          rw [_root_.mul_inv_rev, hinvz, hinvy]
          calc
            (g z * g y.val) * R * (g y.val * g z)
                = g z * (g y.val * R * g y.val) * g z := by group
            _ = g z * (g z * R * g z) * g z := by rw [h2]
            _ = (g z * g z) * R * (g z * g z) := by group
            _ = R := by simp [hginv z]
        have hcommR : (g z * g y.val) * R = R * (g z * g y.val) := by
          calc
            (g z * g y.val) * R
                = ((g z * g y.val) * R * ((g z * g y.val)⁻¹)) *
                    (g z * g y.val) := by group
            _ = R * (g z * g y.val) := by rw [hfixR]
        have hfixed : R.val ((g z * g y.val).val x) =
            (g z * g y.val).val x := by
          have hh := congrArg (fun u : orth Q => u.val x) hcommR
          change (g z * g y.val).val (R.val x) =
            R.val ((g z * g y.val).val x) at hh
          rw [hRx] at hh
          exact hh.symm
        obtain ⟨a, ha⟩ := (hfix ((g z * g y.val).val x)).mp hfixed
        have hlin : (g z * g y.val).val x = (g z).val y.val.val := by
          change (g z).val ((g y.val).val x) = _
          rw [hgx y.val]
        have hax : a • x = (g z).val y.val.val := by rw [← hlin]; exact ha
        have hgzx : (g z).val x = z.val := hgx z
        have hstep := congrArg (fun u : E => (g z).val u) hax
        change (g z).val (a • x) = (g z).val ((g z).val y.val.val) at hstep
        rw [map_smul, hgzx] at hstep
        have hzz : (g z).val ((g z).val y.val.val) = y.val.val := by
          have hhz := congrArg (fun u : orth Q => u.val y.val.val) (hginv z)
          simpa using hhz
        rw [hzz] at hstep
        have hq : Q (a • x) = Q x := by
          rw [ha]
          exact (g z * g y.val).property x
        rw [QuadraticMap.map_smul, smul_eq_mul] at hq
        have ha2 : a ^ 2 = 1 := by
          rw [pow_two]
          apply mul_right_cancel₀ hQx
          simpa using hq
        rcases sq_eq_one_iff.mp ha2 with ha1 | ha1
        · left
          rw [ha1, one_smul] at hstep
          exact hstep.symm
        · right
          rw [ha1, neg_one_smul] at hstep
          exact hstep.symm
      have hinj : Function.Injective (fun y : {y : level Q x // t y = b} =>
          if y.val.val = z.val then (0 : Fin 2) else 1) := by
        intro y1 y2 he
        have k1 := key y1
        have k2 := key y2
        by_cases h1 : y1.val.val = z.val
        · have h2 : y2.val.val = z.val := by
            by_contra h2
            have e2 : (if y2.val.val = z.val then (0 : Fin 2) else 1) = 0 := by
              simpa [h1] using he.symm
            simp [h2] at e2
          exact Subtype.ext (Subtype.ext (h1.trans h2.symm))
        · have hy1 : y1.val.val = - z.val := by
            rcases k1 with h | h
            · exact absurd h h1
            · exact h
          have e1 : (if y2.val.val = z.val then (0 : Fin 2) else 1) = 1 := by
            simpa [h1] using he.symm
          have h2' : y2.val.val ≠ z.val := by
            intro e
            simp [e] at e1
          have hy2 : y2.val.val = - z.val := by
            rcases k2 with h | h
            · exact absurd h h2'
            · exact h
          exact Subtype.ext (Subtype.ext (hy1.trans hy2.symm))
      have hcard := Nat.card_le_card_of_injective
        (fun y : {y : level Q x // t y = b} =>
          if y.val.val = z.val then (0 : Fin 2) else 1) hinj
      simpa using hcard
    · haveI : IsEmpty {y : level Q x // t y = b} := not_nonempty_iff.mp hne
      have h0 : Nat.card {y : level Q x // t y = b} = 0 := Nat.card_of_isEmpty
      rw [h0]
      exact Nat.zero_le 2
  have hlevel := level_card Q h hs hx
  have hcount := card_le_mul_card_of_fibers_le t 2 hfiber
  have horth := binary_order Q h hs
  have hmul := (Omega Q).index_mul_card
  have hΩpos : 0 < Nat.card (Omega Q) := by
    haveI : Nonempty (Omega Q) := ⟨1⟩
    exact Nat.card_pos
  have hle : (Omega Q).index * Nat.card (Omega Q) ≤ 4 * Nat.card (Omega Q) := by
    rw [hmul, horth]
    calc 2 * (Nat.card K + 1) = 2 * Nat.card (level Q x) := by rw [hlevel]
      _ ≤ 2 * (2 * Nat.card (Omega Q)) := Nat.mul_le_mul_left 2 hcount
      _ = 4 * Nat.card (Omega Q) := by ring
  exact Nat.le_of_mul_le_mul_right hle hΩpos

/-- In characteristic two the anisotropic-plane fibres are singletons, so the
index is at most two. -/
theorem omega_index_aniso_plane_le_two_of_char_two {Q : QuadraticForm K E}
    (h : Q.Anisotropic) (hs : Nat.card E = Nat.card K ^ 2) (h2 : (2 : K) = 0) :
    (Omega Q).index ≤ 2 := by
  have hneg : (-1 : K) = 1 := by
    rw [neg_eq_iff_add_eq_zero]
    have htwo : (2 : K) = (1 : K) + 1 := by norm_num
    rw [← htwo]
    exact h2
  classical
  have hk : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hE : 1 < Nat.card E := by rw [hs]; exact one_lt_pow₀ hk (by decide)
  haveI : Nontrivial E := Finite.one_lt_card_iff_nontrivial.mp hE
  obtain ⟨x, hx⟩ : ∃ x : E, x ≠ 0 := exists_ne 0
  have hQx : Q x ≠ 0 := fun e => hx (h x e)
  have hperpcard : Nat.card (perp Q x) = Nat.card K := perp_count Q h hs hx
  haveI : Nontrivial (perp Q x) := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    rw [hperpcard]; exact hk
  obtain ⟨w, hw0⟩ := exists_ne (0 : perp Q x)
  have hwne : w.val ≠ 0 := fun e => hw0 (Subtype.ext e)
  have hwx : polar Q x w.val = 0 := w.property
  have hwQ : Q w.val ≠ 0 := fun e => hwne (h _ e)
  let R : orth Q := reflect Q hwQ
  have hRx : R.val x = x := by
    change (reflect Q hwQ).val x = x
    rw [reflect_apply]
    have h1 : polar Q w.val x = 0 := by rw [polar_comm]; exact hwx
    rw [h1, mul_zero, zero_smul, sub_zero]
  have hRne : R ≠ 1 := by
    obtain ⟨z, hz⟩ := no_radical Q h hs hwne
    intro he
    have hh : R.val z = z := by rw [he]; rfl
    change (reflect Q hwQ).val z = z at hh
    rw [reflect_apply, sub_eq_self, smul_eq_zero] at hh
    rcases hh with h0 | h0
    · rcases mul_eq_zero.mp h0 with e | e
      · exact absurd e (inv_ne_zero hwQ)
      · exact hz e
    · exact hwne h0
  have hR2 : R * R = 1 := reflect_mul_self Q hwQ
  have hfix : ∀ z : E, R.val z = z ↔ ∃ a : K, a • x = z := by
    intro z
    change (reflect Q hwQ).val z = z ↔ _
    rw [reflect_apply, sub_eq_self, smul_eq_zero]
    constructor
    · rintro (h0 | h0)
      · have hp : polar Q w.val z = 0 := by
          rcases mul_eq_zero.mp h0 with e | e
          · exact absurd e (inv_ne_zero hwQ)
          · exact e
        have hvw : polar Q w.val x = 0 := by rw [polar_comm]; exact hwx
        obtain ⟨b, hb⟩ := perp_line Q h hs hwne hx hvw hp
        exact ⟨b, hb⟩
      · exact absurd h0 hwne
    · rintro ⟨a, rfl⟩
      left
      simp [polar_comm Q w.val x, hwx]
  let g : level Q x → orth Q := fun y =>
    if hy : y.val = x then 1
    else reflect Q (show Q (x - y.val) ≠ 0 from
      fun e => (fun hh : x = y.val => hy hh.symm) (sub_eq_zero.mp (h _ e)))
  have hgx : ∀ y : level Q x, (g y).val x = y.val := by
    intro y
    by_cases hy : y.val = x
    · simp [g, hy]
    · have hn : x ≠ y.val := fun hh => hy hh.symm
      have he : Q x = Q y.val := y.property.symm
      simp only [g, dif_neg hy]
      exact reflect_diff Q h he hn
  have hginv : ∀ y : level Q x, g y * g y = 1 := by
    intro y
    by_cases hy : y.val = x
    · simp [g, hy]
    · simp only [g, dif_neg hy]
      exact reflect_mul_self Q _
  let t : level Q x → Omega Q := fun y =>
    ⟨⁅g y, R⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
  have hfiber : ∀ b : Omega Q, Nat.card {y : level Q x // t y = b} ≤ 1 := by
    intro b
    by_cases hne : Nonempty {y : level Q x // t y = b}
    · obtain ⟨z, hz⟩ := hne
      have key : ∀ y : {y : level Q x // t y = b},
          y.val.val = z.val ∨ y.val.val = - z.val := by
        intro y
        have hc : ⁅g y.val, R⁆ = ⁅g z, R⁆ := by
          simpa [t] using congrArg Subtype.val (y.property.trans hz.symm)
        have hcomm : g y.val * R * (g y.val)⁻¹ * R⁻¹ =
            g z * R * (g z)⁻¹ * R⁻¹ := by
          rwa [commutatorElement_def, commutatorElement_def] at hc
        have hinvy : (g y.val)⁻¹ = g y.val :=
          inv_eq_of_mul_eq_one_right (hginv y.val)
        have hinvz : (g z)⁻¹ = g z :=
          inv_eq_of_mul_eq_one_right (hginv z)
        have hinvR : R⁻¹ = R := inv_eq_of_mul_eq_one_right hR2
        rw [hinvy, hinvz, hinvR] at hcomm
        have h2 : g y.val * R * g y.val = g z * R * g z := by
          have hh := congrArg (fun u : orth Q => u * R) hcomm
          simpa [mul_assoc, hR2] using hh
        have hfixR : (g z * g y.val) * R * ((g z * g y.val)⁻¹) = R := by
          rw [_root_.mul_inv_rev, hinvz, hinvy]
          calc
            (g z * g y.val) * R * (g y.val * g z)
                = g z * (g y.val * R * g y.val) * g z := by group
            _ = g z * (g z * R * g z) * g z := by rw [h2]
            _ = (g z * g z) * R * (g z * g z) := by group
            _ = R := by simp [hginv z]
        have hcommR : (g z * g y.val) * R = R * (g z * g y.val) := by
          calc
            (g z * g y.val) * R
                = ((g z * g y.val) * R * ((g z * g y.val)⁻¹)) *
                    (g z * g y.val) := by group
            _ = R * (g z * g y.val) := by rw [hfixR]
        have hfixed : R.val ((g z * g y.val).val x) =
            (g z * g y.val).val x := by
          have hh := congrArg (fun u : orth Q => u.val x) hcommR
          change (g z * g y.val).val (R.val x) =
            R.val ((g z * g y.val).val x) at hh
          rw [hRx] at hh
          exact hh.symm
        obtain ⟨a, ha⟩ := (hfix ((g z * g y.val).val x)).mp hfixed
        have hlin : (g z * g y.val).val x = (g z).val y.val.val := by
          change (g z).val ((g y.val).val x) = _
          rw [hgx y.val]
        have hax : a • x = (g z).val y.val.val := by rw [← hlin]; exact ha
        have hgzx : (g z).val x = z.val := hgx z
        have hstep := congrArg (fun u : E => (g z).val u) hax
        change (g z).val (a • x) = (g z).val ((g z).val y.val.val) at hstep
        rw [map_smul, hgzx] at hstep
        have hzz : (g z).val ((g z).val y.val.val) = y.val.val := by
          have hhz := congrArg (fun u : orth Q => u.val y.val.val) (hginv z)
          simpa using hhz
        rw [hzz] at hstep
        have hq : Q (a • x) = Q x := by
          rw [ha]
          exact (g z * g y.val).property x
        rw [QuadraticMap.map_smul, smul_eq_mul] at hq
        have ha2 : a ^ 2 = 1 := by
          rw [pow_two]
          apply mul_right_cancel₀ hQx
          simpa using hq
        rcases sq_eq_one_iff.mp ha2 with ha1 | ha1
        · left
          rw [ha1, one_smul] at hstep
          exact hstep.symm
        · right
          rw [ha1, neg_one_smul] at hstep
          exact hstep.symm
      have hall : ∀ y : {y : level Q x // t y = b}, y.val.val = z.val := by
        intro y
        rcases key y with h | h
        · exact h
        · rw [h]
          rw [← neg_one_smul K z.val, hneg, one_smul]
      have hinj : Function.Injective (fun _ : {y : level Q x // t y = b} =>
          (0 : Fin 1)) := by
        intro y1 y2 _
        exact Subtype.ext (Subtype.ext ((hall y1).trans (hall y2).symm))
      have hcard := Nat.card_le_card_of_injective
        (fun _ : {y : level Q x // t y = b} => (0 : Fin 1)) hinj
      simpa using hcard
    · haveI : IsEmpty {y : level Q x // t y = b} := not_nonempty_iff.mp hne
      have h0 : Nat.card {y : level Q x // t y = b} = 0 := Nat.card_of_isEmpty
      rw [h0]
      exact Nat.zero_le 1
  have hlevel := level_card Q h hs hx
  have hcount := card_le_mul_card_of_fibers_le t 1 hfiber
  have horth := binary_order Q h hs
  have hmul := (Omega Q).index_mul_card
  have hΩpos : 0 < Nat.card (Omega Q) := by
    haveI : Nonempty (Omega Q) := ⟨1⟩
    exact Nat.card_pos
  have hle : (Omega Q).index * Nat.card (Omega Q) ≤ 2 * Nat.card (Omega Q) := by
    rw [hmul, horth]
    calc 2 * (Nat.card K + 1) = 2 * Nat.card (level Q x) := by rw [hlevel]
      _ ≤ 2 * (1 * Nat.card (Omega Q)) := Nat.mul_le_mul_left 2 hcount
      _ = 2 * Nat.card (Omega Q) := by ring
  exact Nat.le_of_mul_le_mul_right hle hΩpos


#print axioms reflect_mul_self
#print axioms card_le_mul_card_of_fibers_le
#print axioms omega_index_aniso_plane_le_four

#print axioms omega_index_aniso_plane_le_two_of_char_two

end
end HS.AlmostSimple.Quadratic
