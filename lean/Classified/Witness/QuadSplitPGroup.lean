module

public import Witness.QuadSplitCocycle

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
open QuadraticMap

namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]

/-- Two `p`-subgroups of the derived orthogonal group with the same image in
the projective quotient are equal. -/
theorem eq_of_map_bar_eq_of_pgroup {Eb : Type} [AddCommGroup Eb] [Module K Eb]
    [Finite Eb] (Qb : QuadraticForm K Eb) (h : TwoPairs Qb)
    (P P' : Subgroup (Omega (plane Qb)))
    (hP : IsPGroup (ringChar K) P) (hP' : IsPGroup (ringChar K) P')
    (he : P.map (bar (plane Qb)) = P'.map (bar (plane Qb))) : P = P' := by
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  apply le_antisymm
  · intro x hx
    have hmem : bar (plane Qb) x ∈ P'.map (bar (plane Qb)) := by
      rw [← he]
      exact Subgroup.mem_map_of_mem _ hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hmem
    have hz : x * y⁻¹ ∈ Subgroup.center (Omega (plane Qb)) := by
      apply central_div
      change bar (plane Qb) x = bar (plane Qb) y
      exact hyx.symm
    obtain ⟨n, hn⟩ := hP ⟨x, hx⟩
    obtain ⟨m, hm⟩ := hP' ⟨y, hy⟩
    have hxn : x ^ (ringChar K ^ n) = 1 := by
      have h' := congrArg Subtype.val hn
      simpa using h'
    have hym : y ^ (ringChar K ^ m) = 1 := by
      have h' := congrArg Subtype.val hm
      simpa using h'
    have hcomm : Commute (x * y⁻¹) y := by
      have h1 := Subgroup.mem_center_iff.mp hz y
      exact h1.symm
    have hxzy : x = (x * y⁻¹) * y := by group
    have hyN : y ^ (ringChar K ^ (n + m)) = 1 := by
      rw [show ringChar K ^ (n + m) = ringChar K ^ m * ringChar K ^ n by ring,
        pow_mul, hym, one_pow]
    have hxN : x ^ (ringChar K ^ (n + m)) = 1 := by
      rw [show ringChar K ^ (n + m) = ringChar K ^ n * ringChar K ^ m by ring,
        pow_mul, hxn, one_pow]
    have hzN : (x * y⁻¹) ^ (ringChar K ^ (n + m)) = 1 := by
      have hmul : ((x * y⁻¹) * y) ^ (ringChar K ^ (n + m)) =
          (x * y⁻¹) ^ (ringChar K ^ (n + m)) * y ^ (ringChar K ^ (n + m)) :=
        hcomm.mul_pow (ringChar K ^ (n + m))
      have h2 : ((x * y⁻¹) * y) ^ (ringChar K ^ (n + m)) = 1 := by
        rw [← hxzy]
        exact hxN
      rw [hyN, mul_one] at hmul
      rw [← hmul]
      exact h2
    have hz1 : x * y⁻¹ = 1 :=
      center_primary Qb h (ringChar K) hz (n := n + m) hzN
    have hxy : x = y := mul_inv_eq_one.mp hz1
    rw [hxy]
    exact hy
  · intro x hx
    have hmem : bar (plane Qb) x ∈ P.map (bar (plane Qb)) := by
      rw [he]
      exact Subgroup.mem_map_of_mem _ hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hmem
    have hz : x * y⁻¹ ∈ Subgroup.center (Omega (plane Qb)) := by
      apply central_div
      change bar (plane Qb) x = bar (plane Qb) y
      exact hyx.symm
    obtain ⟨n, hn⟩ := hP' ⟨x, hx⟩
    obtain ⟨m, hm⟩ := hP ⟨y, hy⟩
    have hxn : x ^ (ringChar K ^ n) = 1 := by
      have h' := congrArg Subtype.val hn
      simpa using h'
    have hym : y ^ (ringChar K ^ m) = 1 := by
      have h' := congrArg Subtype.val hm
      simpa using h'
    have hcomm : Commute (x * y⁻¹) y := by
      have h1 := Subgroup.mem_center_iff.mp hz y
      exact h1.symm
    have hxzy : x = (x * y⁻¹) * y := by group
    have hyN : y ^ (ringChar K ^ (n + m)) = 1 := by
      rw [show ringChar K ^ (n + m) = ringChar K ^ m * ringChar K ^ n by ring,
        pow_mul, hym, one_pow]
    have hxN : x ^ (ringChar K ^ (n + m)) = 1 := by
      rw [show ringChar K ^ (n + m) = ringChar K ^ n * ringChar K ^ m by ring,
        pow_mul, hxn, one_pow]
    have hzN : (x * y⁻¹) ^ (ringChar K ^ (n + m)) = 1 := by
      have hmul : ((x * y⁻¹) * y) ^ (ringChar K ^ (n + m)) =
          (x * y⁻¹) ^ (ringChar K ^ (n + m)) * y ^ (ringChar K ^ (n + m)) :=
        hcomm.mul_pow (ringChar K ^ (n + m))
      have h2 : ((x * y⁻¹) * y) ^ (ringChar K ^ (n + m)) = 1 := by
        rw [← hxzy]
        exact hxN
      rw [hyN, mul_one] at hmul
      rw [← hmul]
      exact h2
    have hz1 : x * y⁻¹ = 1 :=
      center_primary Qb h (ringChar K) hz (n := n + m) hzN
    have hxy : x = y := mul_inv_eq_one.mp hz1
    rw [hxy]
    exact hy

/-- The fixed space of the point-translation subgroup in the split
eight-dimensional paired model is the line spanned by `left`. -/
theorem fixedSpace_translation_eq_span_left (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) :
    ∀ v : PlaneSpace K (Space K E 3),
      v ∈ fixedSpace (plane (form Q 3))
          (translation (form Q 3) (twoPairs_form Q 1)).range ↔
        ∃ t : K, v = t • left K (Space K E 3) := by
  intro v
  have hE : Nat.card E = 1 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hfin, pow_zero]
  have hAni : Q.Anisotropic := by
    haveI : Subsingleton E := (Nat.card_eq_one_iff_unique.mp hE).1
    intro x hx
    exact Subsingleton.elim x 0
  have hndQ : Nondeg (form Q 3) :=
    form_nondeg (Q := Q) hAni hfin (by omega) (fun h1 => by omega) 3
  constructor
  · intro hv
    have hfix : ∀ x : Space K E 3, (push (form Q 3) x).val v = v := by
      intro x
      have hg : translation (form Q 3) (twoPairs_form Q 1) (Multiplicative.ofAdd x) ∈
          (translation (form Q 3) (twoPairs_form Q 1)).range :=
        ⟨Multiplicative.ofAdd x, rfl⟩
      have hx := hv _ hg
      change (push (form Q 3) x).val v = v at hx
      exact hx
    have hthird : ∀ x : Space K E 3, v.2.1 • x = 0 := by
      intro x
      have hx := congrArg (fun y : PlaneSpace K (Space K E 3) => y.2.2) (hfix x)
      rw [push_eval] at hx
      have hx' : v.2.2 + v.2.1 • x = v.2.2 + 0 := by simpa using hx
      exact add_left_cancel hx'
    obtain ⟨u, b0, w, z, hu, hb0, hub, huw, huz, hbw, hbz, hwz⟩ := twoPairs_form (Q := Q) 1
    have hu0 : u ≠ 0 := by
      intro e
      rw [e] at hub
      simp at hub
    have hb : v.2.1 = 0 := by
      have h1 := hthird u
      rcases smul_eq_zero.mp h1 with h2 | h2
      · exact h2
      · exact (hu0 h2).elim
    have hpol : ∀ x : Space K E 3, polar (form Q 3) x v.2.2 = 0 := by
      intro x
      have hx := congrArg (fun y : PlaneSpace K (Space K E 3) => y.1) (hfix x)
      rw [push_eval] at hx
      have h' : polar (form Q 3) x v.2.2 + form Q 3 x * v.2.1 = 0 := by
        have hc := congrArg (fun t : K => v.1 - t) hx
        simpa using hc
      simpa [hb] using h'
    have hz0 : v.2.2 = 0 := by
      by_contra hne
      obtain ⟨y, hy⟩ := hndQ v.2.2 hne
      exact hy (by rw [polar_comm]; exact hpol y)
    refine ⟨v.1, ?_⟩
    ext <;> simp [left, hb, hz0]
  · rintro ⟨t, rfl⟩
    intro g hg
    obtain ⟨x, rfl⟩ := hg
    change (push (form Q 3) x.toAdd).val (t • left K (Space K E 3)) =
      t • left K (Space K E 3)
    rw [push_eval]
    simp [left]

#print axioms eq_of_map_bar_eq_of_pgroup
#print axioms fixedSpace_translation_eq_span_left

end
end HS.AlmostSimple.Quadratic
