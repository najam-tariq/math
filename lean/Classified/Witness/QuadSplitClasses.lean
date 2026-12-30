module

public import Witness.QuadSplitPGroup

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

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

/-- Conjugation of a subgroup commutes with the projective quotient map. -/
theorem map_bar_conj (q : QuadraticForm K E)
    (P : Subgroup (Omega q)) (h : Omega q) :
    (P.map (MulAut.conj h).toMonoidHom).map (bar q) =
      (P.map (bar q)).map (MulAut.conj (bar q h)).toMonoidHom := by
  apply Subgroup.ext
  intro y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨bar q x, ⟨x, hx, rfl⟩, ?_⟩
    change bar q (h * x * h⁻¹) = bar q h * bar q x * (bar q h)⁻¹
    rw [map_mul, map_mul, map_inv]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨h * x * h⁻¹, ⟨x, hx, rfl⟩, ?_⟩
    change bar q h * bar q x * (bar q h)⁻¹ = bar q (h * x * h⁻¹)
    rw [map_mul, map_mul, map_inv]

/-- The fixed space of a subgroup conjugated by an element of the derived
orthogonal group is the image of the fixed space under that element. -/
theorem fixedSpace_conj_map (q : QuadraticForm K E)
    (P : Subgroup (Omega q)) (h : Omega q) :
    fixedSpace q (P.map (MulAut.conj h).toMonoidHom) =
      (fixedSpace q P).map ((h.val.val : E ≃ₗ[K] E) : E →ₗ[K] E) := by
  ext v
  constructor
  · intro hv
    refine ⟨h.val.val.symm v, ?_, h.val.val.apply_symm_apply v⟩
    intro p hp
    have hmem : h * p * h⁻¹ ∈ P.map (MulAut.conj h).toMonoidHom :=
      Subgroup.mem_map.mpr ⟨p, hp, rfl⟩
    have hfix := hv (h * p * h⁻¹) hmem
    change ((h * p * h⁻¹ : Omega q).val.val) v = v at hfix
    have hcoeeq : ((h * p * h⁻¹ : Omega q).val.val) v =
        h.val.val (p.val.val (h.val.val.symm v)) := by
      change ((h.val * p.val * h⁻¹.val : orth q).val) v = _
      rw [act_mul, act_mul]
      rfl
    rw [hcoeeq] at hfix
    apply h.val.val.injective
    rw [h.val.val.apply_symm_apply]
    exact hfix
  · rintro ⟨u, hu, rfl⟩
    intro g hg
    obtain ⟨p, hp, rfl⟩ := Subgroup.mem_map.mp hg
    change ((h * p * h⁻¹ : Omega q).val.val) (h.val.val u) = h.val.val u
    have hcoeeq : ((h * p * h⁻¹ : Omega q).val.val) (h.val.val u) =
        h.val.val (p.val.val u) := by
      change ((h.val * p.val * h⁻¹.val : orth q).val) (h.val.val u) = _
      rw [act_mul, act_mul]
      change h.val.val (p.val.val (h.val.val.symm (h.val.val u))) =
        h.val.val (p.val.val u)
      rw [h.val.val.symm_apply_apply]
    rw [hcoeeq, hu p hp]

/-- The fixed space of the point-translation subgroup in the split
eight-dimensional paired model is one-dimensional. -/
theorem fixedSpace_translation_finrank (Q : QuadraticForm K E)
    [Finite K] [Finite E] (hfin : Module.finrank K E = 0) :
    Module.finrank K (fixedSpace (plane (form Q 3))
      (translation (form Q 3) (twoPairs_form Q 1)).range) = 1 := by
  let q8 := plane (form Q 3)
  let T : Subgroup (Omega q8) := (translation (form Q 3) (twoPairs_form Q 1)).range
  have hTspan : fixedSpace q8 T =
      Submodule.span K {left K (Space K E 3)} := by
    ext v
    rw [show fixedSpace q8 T = fixedSpace (plane (form Q 3))
        (translation (form Q 3) (twoPairs_form Q 1)).range from rfl]
    rw [fixedSpace_translation_eq_span_left Q hfin v]
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, ht.symm⟩
  have hleft_ne : left K (Space K E 3) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : PlaneSpace K (Space K E 3) => z.1) h0
    simp [left] at h1
  rw [hTspan, finrank_span_singleton hleft_ne]

/-- In the split eight-dimensional paired model, the projective image of a
pointwise stabilizer of a maximal totally singular four-space is not
conjugate to the image of the point-translation subgroup. -/
theorem pointwiseStabilizer_bar_not_conj_pointGroup
    (Q : QuadraticForm K E) [Finite K] [Finite E]
    (hfin : Module.finrank K E = 0)
    {W : Submodule K (PlaneSpace K (Space K E 3))}
    (hWdim : Module.finrank K W = 4)
    (P : Subgroup (Omega (plane (form Q 3))))
    (hPp : IsPGroup (ringChar K) P)
    (hP : P.map (Omega (plane (form Q 3))).subtype =
      pointwiseStabilizer (plane (form Q 3)) W)
    (a : project (orth (plane (form Q 3)))) :
    (P.map (bar (plane (form Q 3)))).map (MulAut.conj a).toMonoidHom ≠
      (translation (form Q 3) (twoPairs_form Q 1)).range.map
        (bar (plane (form Q 3))) := by
  intro heq
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  let q8 := plane (form Q 3)
  let T : Subgroup (Omega q8) := (translation (form Q 3) (twoPairs_form Q 1)).range
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (Omega q8)) a
  have hbar := map_bar_conj q8 P g
  have heq' : (P.map (MulAut.conj g).toMonoidHom).map (bar q8) = T.map (bar q8) := by
    rw [hbar]
    simpa [T, q8] using heq
  have hPp' : IsPGroup (ringChar K) (P.map (MulAut.conj g).toMonoidHom) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    obtain ⟨n, hn⟩ := hPp ⟨x, hx⟩
    refine ⟨n, Subtype.ext ?_⟩
    have hx' : x ^ (ringChar K ^ n) = 1 := by
      simpa using congrArg Subtype.val hn
    change ((MulAut.conj g) x) ^ (ringChar K ^ n) = 1
    have h1 := congrArg (fun z : Omega q8 => (MulAut.conj g) z) hx'
    simpa [map_pow, map_one] using h1
  have hTp : IsPGroup (ringChar K) T := by
    rintro ⟨_, x, rfl⟩
    refine ⟨1, Subtype.ext ?_⟩
    rw [Subgroup.coe_pow, pow_one]
    change (translation (form Q 3) (twoPairs_form Q 1) x) ^ ringChar K = 1
    exact translation_pow (form Q 3) (twoPairs_form Q 1) (ringChar K) x
  have hPT : P.map (MulAut.conj g).toMonoidHom = T :=
    eq_of_map_bar_eq_of_pgroup (form Q 3) (twoPairs_form Q 1)
      (P.map (MulAut.conj g).toMonoidHom) T hPp' hTp heq'
  have hWP : W ≤ fixedSpace q8 P := by
    intro w hw p hp
    have hmem : (p : orth q8) ∈ pointwiseStabilizer q8 W := by
      rw [← hP]
      exact Subgroup.mem_map_of_mem (Omega q8).subtype hp
    exact hmem w hw
  have hWle : Module.finrank K W ≤ Module.finrank K (fixedSpace q8 P) :=
    Submodule.finrank_mono hWP
  have hP'fin : Module.finrank K (fixedSpace q8 (P.map (MulAut.conj g).toMonoidHom)) =
      Module.finrank K (fixedSpace q8 P) := by
    rw [fixedSpace_conj_map q8 P g]
    exact LinearEquiv.finrank_map_eq (g.val.val) (fixedSpace q8 P)
  have hTfin : Module.finrank K (fixedSpace q8 T) =
      Module.finrank K (fixedSpace q8 P) := by
    rw [← hPT]
    exact hP'fin
  have hT1 : Module.finrank K (fixedSpace q8 T) = 1 :=
    fixedSpace_translation_finrank Q hfin
  omega

#print axioms map_bar_conj
#print axioms fixedSpace_conj_map
#print axioms fixedSpace_translation_finrank
#print axioms pointwiseStabilizer_bar_not_conj_pointGroup

end
end HS.AlmostSimple.Quadratic
