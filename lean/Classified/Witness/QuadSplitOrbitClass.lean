module

public import Witness.QuadSplitDichotomy
public import Witness.QuadSplitClasses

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
variable (Q : QuadraticForm K E)

/-- The projective quotient map is injective on a characteristic
`p`-subgroup of `Omega (plane (form Q 3))`. -/
theorem bar_inj_of_pgroup {P P' : Subgroup (Omega (plane (form Q 3)))}
    (hP : IsPGroup (ringChar K) P) (hP' : IsPGroup (ringChar K) P')
    (heq : P.map (bar (plane (form Q 3))) =
      P'.map (bar (plane (form Q 3)))) :
    P = P' := by
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  have hsame : ∀ (R S : Subgroup (Omega (plane (form Q 3)))),
      IsPGroup (ringChar K) R → IsPGroup (ringChar K) S →
      ∀ x ∈ R, ∀ y ∈ S,
      bar (plane (form Q 3)) x = bar (plane (form Q 3)) y → x = y := by
    intro R S hR hS x hx y hy hxy
    have hz : x * y⁻¹ ∈ Subgroup.center (Omega (plane (form Q 3))) :=
      central_div hxy
    obtain ⟨n, hn⟩ := hR ⟨x, hx⟩
    obtain ⟨m, hm⟩ := hS ⟨y, hy⟩
    have hxn : x ^ (ringChar K ^ n) = 1 := by
      have := congrArg Subtype.val hn
      simpa using this
    have hym : y ^ (ringChar K ^ m) = 1 := by
      have := congrArg Subtype.val hm
      simpa using this
    let k := max n m
    have hxk : x ^ (ringChar K ^ k) = 1 := by
      have hle : n ≤ k := le_max_left _ _
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
      rw [ht, pow_add, pow_mul, hxn]
      exact one_pow _
    have hyk : y ^ (ringChar K ^ k) = 1 := by
      have hle : m ≤ k := le_max_right _ _
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
      rw [ht, pow_add, pow_mul, hym]
      exact one_pow _
    have hxest : x = (x * y⁻¹) * y := by group
    have hcomm : Commute (x * y⁻¹) y :=
      (Subgroup.mem_center_iff.mp hz y).symm
    have hzpow : (x * y⁻¹) ^ (ringChar K ^ k) = 1 := by
      have h1 : x ^ (ringChar K ^ k) =
          ((x * y⁻¹) * y) ^ (ringChar K ^ k) := by
        conv_lhs => rw [hxest]
      rw [hcomm.mul_pow, hxk, hyk, mul_one] at h1
      exact h1.symm
    have hzone : x * y⁻¹ = 1 :=
      center_primary (Q := form Q 3) (twoPairs_form (Q := Q) 1) (ringChar K) hz hzpow
    have hxy' : x = y := by
      have := congrArg (fun z => z * y) hzone
      simpa [mul_assoc] using this
    exact hxy'
  apply le_antisymm
  · intro x hx
    have hm : bar (plane (form Q 3)) x ∈ P'.map (bar (plane (form Q 3))) := by
      rw [← heq]
      exact Subgroup.mem_map_of_mem _ hx
    obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.mp hm
    rw [hsame P P' hP hP' x hx y hy hxy.symm]
    exact hy
  · intro x hx
    have hm : bar (plane (form Q 3)) x ∈ P.map (bar (plane (form Q 3))) := by
      rw [heq]
      exact Subgroup.mem_map_of_mem _ hx
    obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.mp hm
    rw [hsame P' P hP' hP x hx y hy hxy.symm]
    exact hy

/-- Conjugation by an orthogonal map transports pointwise stabilizers to
pointwise stabilizers of the transported subspace. -/
theorem pointwiseStabilizer_map_conj {V : Type} [AddCommGroup V] [Module K V]
    (q : QuadraticForm K V) (g : orth q) (W : Submodule K V) :
    (pointwiseStabilizer q W).map (MulAut.conj g).toMonoidHom =
      pointwiseStabilizer q (W.map (g.val : V →ₗ[K] V)) := by
  apply Subgroup.ext
  intro h
  constructor
  · rintro ⟨u, hu, rfl⟩ w hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    change (MulAut.conj g u).val (g.val v) = g.val v
    rw [MulAut.conj_apply]
    have hcoeeq : ((g * u * g⁻¹ : orth q).val) (g.val v) = g.val (u.val v) := by
      rw [act_mul, act_mul]
      have hinv : (g⁻¹ : orth q).val = g.val.symm := rfl
      rw [hinv, LinearEquiv.symm_apply_apply]
    rw [hcoeeq]
    have huv : u.val v = v := hu v hv
    rw [huv]
  · intro hh
    refine ⟨g⁻¹ * h * g, ?_, ?_⟩
    · intro w hw
      change ((g⁻¹ * h * g : orth q).val) w = w
      have hcoeeq : ((g⁻¹ * h * g : orth q).val) w =
          g.val.symm (h.val (g.val w)) := by
        rw [act_mul, act_mul]
        have hinv : (g⁻¹ : orth q).val = g.val.symm := rfl
        rw [hinv]
      rw [hcoeeq]
      have hmem : g.val w ∈ W.map (g.val : V →ₗ[K] V) :=
        Submodule.mem_map_of_mem hw
      rw [hh (g.val w) hmem]
      exact LinearEquiv.symm_apply_apply g.val w
    · change (MulAut.conj g) (g⁻¹ * h * g) = h
      rw [MulAut.conj_apply]
      group

/-- In the split eight-dimensional paired model, projective conjugacy of the
images of two point-translation `p`-subgroups (equivalently of the images of
two pointwise stabilizers of maximal totally singular four-spaces) is
equivalent to membership of the spaces in the same `Omega`-orbit. -/
theorem pointwiseStabilizer_orbit_iff
    {W W' : Submodule K (PlaneSpace K (Space K E 3))}
    (P P' : Subgroup (Omega (plane (form Q 3))))
    (hPp : IsPGroup (ringChar K) P) (hP'p : IsPGroup (ringChar K) P')
    (hPfix : P.map (Omega (plane (form Q 3))).subtype =
      pointwiseStabilizer (plane (form Q 3)) W)
    (hP'fix : P'.map (Omega (plane (form Q 3))).subtype =
      pointwiseStabilizer (plane (form Q 3)) W')
    (hfixW : ∀ v, v ∈ W ↔
      v ∈ fixedSpace (plane (form Q 3)) P ∧ plane (form Q 3) v = 0)
    (hfixW' : ∀ v, v ∈ W' ↔
      v ∈ fixedSpace (plane (form Q 3)) P' ∧ plane (form Q 3) v = 0) :
    (∃ a : AxisGroup (form Q 3),
      (P.map (bar (plane (form Q 3)))).map
        (MulAut.conj a).toMonoidHom =
      P'.map (bar (plane (form Q 3)))) ↔
      W' ∈ orbitSet (plane (form Q 3)) W := by
  let q8 := plane (form Q 3)
  constructor
  · rintro ⟨a, hconj⟩
    obtain ⟨g0, hg0⟩ := QuotientGroup.mk'_surjective
      (Subgroup.center (Omega q8)) a
    rw [← hg0] at hconj
    have h1 : (P.map (MulAut.conj g0).toMonoidHom).map (bar q8) =
        P'.map (bar q8) := by
      rw [map_bar_conj q8 P g0]
      exact hconj
    have h2 : P.map (MulAut.conj g0).toMonoidHom = P' :=
      bar_inj_of_pgroup (Q := Q) (hPp.map _) hP'p h1
    have hfixP' : fixedSpace q8 P' =
        (fixedSpace q8 P).map ((g0.val.val : PlaneSpace K (Space K E 3) ≃ₗ[K]
          PlaneSpace K (Space K E 3)) : PlaneSpace K (Space K E 3) →ₗ[K]
            PlaneSpace K (Space K E 3)) := by
      rw [← h2]
      exact fixedSpace_conj_map q8 P g0
    refine ⟨g0, ?_⟩
    ext v
    constructor
    · intro hv
      have hv' := (hfixW' v).mp hv
      rw [hfixP'] at hv'
      obtain ⟨u, hu, huv⟩ := Submodule.mem_map.mp hv'.1
      have hmem' : u ∈ W := by
        apply (hfixW u).mpr
        refine ⟨hu, ?_⟩
        calc plane (form Q 3) u = plane (form Q 3) (g0.val.val u) :=
              (g0.val.property u).symm
          _ = plane (form Q 3) v :=
                congrArg (fun z : PlaneSpace K (Space K E 3) => plane (form Q 3) z) huv
          _ = 0 := hv'.2
      exact Submodule.mem_map.mpr ⟨u, hmem', huv⟩
    · intro hv
      rcases hv with ⟨u, hu, rfl⟩
      have hu' := (hfixW u).mp hu
      apply (hfixW' _).mpr
      constructor
      · rw [hfixP']
        exact Submodule.mem_map_of_mem hu'.1
      · calc plane (form Q 3) (g0.val.val u) = plane (form Q 3) u :=
            g0.val.property u
          _ = 0 := hu'.2
  · intro hmem
    obtain ⟨g, hg⟩ := hmem
    refine ⟨bar q8 g, ?_⟩
    rw [← map_bar_conj q8 P g]
    have hcomp : (Omega q8).subtype.comp (MulAut.conj g).toMonoidHom =
        (MulAut.conj (g.val : orth q8)).toMonoidHom.comp (Omega q8).subtype := by
      apply MonoidHom.ext
      intro x
      apply Subtype.ext
      rfl
    have hsub : (P.map (MulAut.conj g).toMonoidHom).map (Omega q8).subtype =
        P'.map (Omega q8).subtype := by
      calc (P.map (MulAut.conj g).toMonoidHom).map (Omega q8).subtype
          = P.map ((Omega q8).subtype.comp (MulAut.conj g).toMonoidHom) :=
            Subgroup.map_map _ _ _
        _ = P.map ((MulAut.conj (g.val : orth q8)).toMonoidHom.comp (Omega q8).subtype) := by
            rw [hcomp]
        _ = (P.map (Omega q8).subtype).map (MulAut.conj (g.val : orth q8)).toMonoidHom :=
            (Subgroup.map_map _ _ _).symm
        _ = (pointwiseStabilizer q8 W).map (MulAut.conj (g.val : orth q8)).toMonoidHom := by
            rw [hPfix]
        _ = pointwiseStabilizer q8 (W.map (g.val.val : PlaneSpace K (Space K E 3) →ₗ[K]
              PlaneSpace K (Space K E 3))) :=
            pointwiseStabilizer_map_conj q8 (g.val : orth q8) W
        _ = pointwiseStabilizer q8 W' := by rw [← hg]
        _ = P'.map (Omega q8).subtype := hP'fix.symm
    have hfinal : P.map (MulAut.conj g).toMonoidHom = P' := by
      apply Subgroup.ext
      intro x
      have hm1 : x ∈ P.map (MulAut.conj g).toMonoidHom ↔
          (Omega q8).subtype x ∈
            (P.map (MulAut.conj g).toMonoidHom).map (Omega q8).subtype :=
        (Subgroup.mem_map_iff_mem (f := (Omega q8).subtype)
          Subtype.val_injective (K := P.map (MulAut.conj g).toMonoidHom) (x := x)).symm
      have hm2 : x ∈ P' ↔
          (Omega q8).subtype x ∈ P'.map (Omega q8).subtype :=
        (Subgroup.mem_map_iff_mem (f := (Omega q8).subtype)
          Subtype.val_injective (K := P') (x := x)).symm
      rw [hm1, hm2, hsub]
    rw [hfinal]

#print axioms bar_inj_of_pgroup
#print axioms pointwiseStabilizer_map_conj
#print axioms pointwiseStabilizer_orbit_iff

end
end HS.AlmostSimple.Quadratic
