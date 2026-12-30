module

public import Witness.QuadSixVector
public import Witness.QuadSingular
public import Witness.QuadIndex
public import Witness.QuadTravel
public import Witness.QuadInsert
public import Witness.QuadKleinPSL

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

open QuadraticMap

/-- Dimension of the paired quadratic model. -/
theorem space_finrank [Finite K] [Finite E] (d : ℕ) :
    Module.finrank K (Space K E d) = 2 * d + Module.finrank K E := by
  simp [Space, Coords, Module.finrank_prod, two_mul, add_assoc]

/-- Nondegeneracy of the paired quadratic form from an anisotropic residual
form of dimension at most two. -/
theorem form_nondeg [Finite K] [Finite E] {Q : QuadraticForm K E} {s : ℕ}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (d : ℕ) : Nondeg (form Q d) := by
  intro x hx
  by_contra hcon
  push Not at hcon
  have hx0 : x = 0 :=
    polar_nondegenerate_form d (Q := Q) (standard_nondeg Q h hs hl hc) x hcon
  exact hx hx0

section Generic

variable {V : Type} [AddCommGroup V] [Module K V] [Finite K] [Finite V]
variable (q : QuadraticForm K V)

/-- In a nondegenerate characteristic-two quadratic space of dimension at
least five, the derived orthogonal group is transitive on nonsingular
vectors. -/
theorem omega_nonsingular_transitive (hK : Nat.card K = 2) (hnd : Nondeg q)
    (hdim : 5 ≤ Module.finrank K V) {x y : V} (hx : q x ≠ 0) (hy : q y ≠ 0) :
    ∃ g : Omega q, g.val.val x = y := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨1, rfl⟩
  by_cases hp0 : polar q x y = 0
  · obtain ⟨z, hz, hzx, hzy⟩ := exists_nonsingular_paired q hK hnd hdim hx hy
    have hzy' : polar q z y = 1 := by rw [polar_comm]; exact hzy
    have hm1 : reflect q hx * reflect q hz ∈ Omega q :=
      reflect_mul_mem_commutator q hK hx hz hzx
    have hm2 : reflect q hz * reflect q hy ∈ Omega q :=
      reflect_mul_mem_commutator q hK hz hy hzy'
    refine ⟨⟨(reflect q hz * reflect q hy) * (reflect q hx * reflect q hz), ?_⟩, ?_⟩
    · exact (Omega q).mul_mem hm2 hm1
    · change ((reflect q hz * reflect q hy : orth q).val
        (((reflect q hx * reflect q hz : orth q).val) x)) = y
      rw [reflect_mul_apply_self q hK hx hz hzx,
        reflect_mul_apply_self q hK hz hy hzy']
  · have hp1 : polar q x y = 1 := eq_one_of_ne_zero' hK hp0
    refine ⟨⟨reflect q hx * reflect q hy, ?_⟩, ?_⟩
    · exact reflect_mul_mem_commutator q hK hx hy hp1
    · change ((reflect q hx * reflect q hy : orth q).val) x = y
      exact reflect_mul_apply_self q hK hx hy hp1

end Generic

/-- Nonsingular transitivity for the paired quadratic models. -/
theorem omega_nonsingular_transitive_form [Finite K] [Finite E]
    {Q : QuadraticForm K E} {s d : ℕ}
    (hK : Nat.card K = 2) (h : Q.Anisotropic) (hs : Module.finrank K E = s)
    (hl : s ≤ 2) (hc : s = 1 → (2 : K) ≠ 0) (hdim : 5 ≤ 2 * d + s)
    {x y : Space K E d} (hx : form Q d x ≠ 0) (hy : form Q d y ≠ 0) :
    ∃ g : Omega (form Q d), g.val.val x = y := by
  have hnd : Nondeg (form Q d) := form_nondeg (Q := Q) h hs hl hc d
  have hfr : 5 ≤ Module.finrank K (Space K E d) := by
    rw [space_finrank, hs]
    exact hdim
  exact omega_nonsingular_transitive (form Q d) hK hnd hfr hx hy


/-- The orbit of a nonsingular vector in a nondegenerate characteristic-two
space of dimension at least five is the full nonsingular set, so its
cardinality is the ambient cardinality minus the null cone. -/
theorem omega_nonsingular_ncard [Finite K] [Finite E] {Q : QuadraticForm K E} {s d : ℕ}
    (hK : Nat.card K = 2) (h : Q.Anisotropic) (hs : Module.finrank K E = s)
    (hl : s ≤ 2) (hc : s = 1 → (2 : K) ≠ 0) (hdim : 5 ≤ 2 * d + s)
    {x : Space K E d} (hx : form Q d x ≠ 0) :
    ( { y : Space K E d | ∃ g : Omega (form Q d), g.val.val x = y } ).ncard =
      Nat.card (Space K E d) - Nat.card (Null (form Q d)) := by
  have hset : { y : Space K E d | ∃ g : Omega (form Q d), g.val.val x = y }
      = { y : Space K E d | form Q d y ≠ 0 } := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      change form Q d (g.val.val x) ≠ 0
      have hg : form Q d (g.val.val x) = form Q d x := g.val.property x
      rw [hg]
      exact hx
    · intro hy
      obtain ⟨g, hg⟩ := omega_nonsingular_transitive_form (Q := Q) hK h hs hl hc hdim hx hy
      exact ⟨g, hg⟩
  rw [hset]
  have hcomp : { y : Space K E d | form Q d y ≠ 0 }
      = ({ y : Space K E d | form Q d y = 0 })ᶜ := by
    ext y
    simp
  rw [hcomp, Set.ncard_compl]
  congr 1

/-- In the binary split six-dimensional model, the derived orthogonal group
has a nonsingular orbit of cardinality 28. -/
theorem nonsingular_ncard_plus [Finite K] [Finite E] {Q : QuadraticForm K E}
    (hK : Nat.card K = 2) (h : Q.Anisotropic) (hs : Module.finrank K E = 0)
    {x : Space K E 3} (hx : form Q 3 x ≠ 0) :
    ( { y : Space K E 3 | ∃ g : Omega (form Q 3), g.val.val x = y } ).ncard = 28 := by
  rw [omega_nonsingular_ncard (Q := Q) hK h hs (by omega) (fun h1 => by omega) (by omega) hx]
  have hE : Nat.card E = 1 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hs]
    simp
  have hspace : Nat.card (Space K E 3) = 64 := by
    rw [space_card, hK, hE]
    norm_num
  have hnull : Nat.card (Null (form Q 3)) = 36 := by
    rw [null_number Q h 2, hK, hE]
    norm_num
  rw [hspace, hnull]

/-- In the binary minus six-dimensional model, the derived orthogonal group
has a nonsingular orbit of cardinality 36. -/
theorem nonsingular_ncard_minus [Finite K] [Finite E] {Q : QuadraticForm K E}
    (hK : Nat.card K = 2) (h : Q.Anisotropic) (hs : Module.finrank K E = 2)
    {x : Space K E 2} (hx : form Q 2 x ≠ 0) :
    ( { y : Space K E 2 | ∃ g : Omega (form Q 2), g.val.val x = y } ).ncard = 36 := by
  rw [omega_nonsingular_ncard (Q := Q) hK h hs (by omega) (fun h1 => by omega) (by omega) hx]
  have hE : Nat.card E = 4 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hK, hs]
    norm_num
  have hspace : Nat.card (Space K E 2) = 64 := by
    rw [space_card, hK, hE]
    norm_num
  have hnull : Nat.card (Null (form Q 2)) = 28 := by
    rw [null_number Q h 1, hK, hE]
    norm_num
  rw [hspace, hnull]


/-- A nonzero singular vector in every positive-dimensional paired model. -/
theorem exists_singular_form [Finite K] [Finite E] (Q : QuadraticForm K E) (d : ℕ) :
    Nonempty (Singular (form Q (d + 1))) := by
  refine ⟨⟨insertPair K E d (left K (Space K E d)), ?_, ?_⟩⟩
  · rw [insert_eval Q (left K (Space K E d))]
    exact left_zero (Q := form Q d)
  · intro hzero
    have hleft : left K (Space K E d) = 0 := by
      have h0 : insertPair K E d (left K (Space K E d)) = insertPair K E d 0 := by
        rw [hzero, map_zero]
      exact (insertPair K E d).injective h0
    exact one_ne_zero (α := K) (congrArg Prod.fst hleft)

/-- The derived orthogonal group is transitive on nonzero singular vectors
of a paired model in positive dimension. -/
theorem omega_singular_transitive_form [Finite K] [Finite E]
    {Q : QuadraticForm K E} (h : Q.Anisotropic) (d : ℕ) (hd : 1 ≤ d)
    {x y : Space K E (d + 1)}
    (hx : form Q (d + 1) x = 0) (hx0 : x ≠ 0)
    (hy : form Q (d + 1) y = 0) (hy0 : y ≠ 0) :
    ∃ g : Omega (form Q (d + 1)), g.val.val x = y := by
  let e := insertPair K E d
  let hr : Regular (form Q d) := form_regular Q (fun z hz _ => h z hz) d
  have hs : Nonempty (Singular (form Q d)) := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    exact exists_singular_form Q m
  have hx' : plane (form Q d) (e.symm x) = 0 := by
    rw [← insert_eval Q (e.symm x), e.apply_symm_apply]
    exact hx
  have hx'0 : e.symm x ≠ 0 := by
    intro hh
    exact hx0 (by rw [← e.apply_symm_apply x, hh, map_zero])
  have hy' : plane (form Q d) (e.symm y) = 0 := by
    rw [← insert_eval Q (e.symm y), e.apply_symm_apply]
    exact hy
  have hy'0 : e.symm y ≠ 0 := by
    intro hh
    exact hy0 (by rw [← e.apply_symm_apply y, hh, map_zero])
  obtain ⟨k, hk⟩ := derived_transitive (form Q d) hr hs hx' hx'0 hy' hy'0
  have hform : ∀ z : PlaneSpace K (Space K E d),
      form Q (d + 1) (e z) = plane (form Q d) z := fun z => insert_eval Q z
  let oe : orth (plane (form Q d)) ≃* orth (form Q (d + 1)) :=
    orthCongr e (plane (form Q d)) (form Q (d + 1)) hform
  refine ⟨commutatorCongr oe k, ?_⟩
  change e (k.val.val (e.symm x)) = y
  rw [hk, e.apply_symm_apply]

/-- The orbit of a nonzero singular vector under the derived orthogonal group
is the full singular set. -/
theorem omega_singular_ncard [Finite K] [Finite E] {Q : QuadraticForm K E}
    (h : Q.Anisotropic) (d : ℕ) (hd : 1 ≤ d) {x : Space K E (d + 1)}
    (hx : form Q (d + 1) x = 0) (hx0 : x ≠ 0) :
    ( { y : Space K E (d + 1) | ∃ g : Omega (form Q (d + 1)), g.val.val x = y } ).ncard =
      Nat.card (Singular (form Q (d + 1))) := by
  have hset : { y : Space K E (d + 1) | ∃ g : Omega (form Q (d + 1)), g.val.val x = y }
      = { y : Space K E (d + 1) | form Q (d + 1) y = 0 ∧ y ≠ 0 } := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      constructor
      · rw [show form Q (d + 1) (g.val.val x) = form Q (d + 1) x from g.val.property x]
        exact hx
      · intro h0
        exact hx0 (g.val.val.map_eq_zero_iff.mp h0)
    · rintro ⟨hy, hy0⟩
      exact omega_singular_transitive_form h d hd hx hx0 hy hy0
  rw [hset, ← Nat.card_coe_set_eq]
  change Nat.card {y : Space K E (d + 1) // form Q (d + 1) y = 0 ∧ y ≠ 0} =
    Nat.card (Singular (form Q (d + 1)))
  rfl

/-- In the binary split six-dimensional model the singular orbit has
cardinality 35. -/
theorem singular_ncard_plus [Finite K] [Finite E] {Q : QuadraticForm K E}
    (hK : Nat.card K = 2) (h : Q.Anisotropic) (hs : Module.finrank K E = 0)
    {x : Space K E 3} (hx : form Q 3 x = 0) (hx0 : x ≠ 0) :
    ( { y : Space K E 3 | ∃ g : Omega (form Q 3), g.val.val x = y } ).ncard = 35 := by
  rw [omega_singular_ncard (Q := Q) h 2 (by omega) hx hx0]
  have hE : Nat.card E = 1 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hs]
    simp
  have hnull : Nat.card (Null (form Q 3)) = 36 := by
    rw [null_number Q h 2, hK, hE]
    norm_num
  have hsing : Nat.card (Singular (form Q 3)) + 1 = 36 := by
    simpa [hnull] using singular_card (form Q 3)
  have hval : Nat.card (Singular (form Q 3)) = 35 := by omega
  exact hval

/-- In the binary minus six-dimensional model the singular orbit has
cardinality 27. -/
theorem singular_ncard_minus [Finite K] [Finite E] {Q : QuadraticForm K E}
    (hK : Nat.card K = 2) (h : Q.Anisotropic) (hs : Module.finrank K E = 2)
    {x : Space K E 2} (hx : form Q 2 x = 0) (hx0 : x ≠ 0) :
    ( { y : Space K E 2 | ∃ g : Omega (form Q 2), g.val.val x = y } ).ncard = 27 := by
  rw [omega_singular_ncard (Q := Q) h 1 (by omega) hx hx0]
  have hE : Nat.card E = 4 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := E), hK, hs]
    norm_num
  have hnull : Nat.card (Null (form Q 2)) = 28 := by
    rw [null_number Q h 1, hK, hE]
    norm_num
  have hsing : Nat.card (Singular (form Q 2)) + 1 = 28 := by
    simpa [hnull] using singular_card (form Q 2)
  have hval : Nat.card (Singular (form Q 2)) = 27 := by omega
  exact hval


section Hyperplanes

variable {V : Type} [AddCommGroup V] [Module K V] [Finite K] [Finite V]
variable (q : QuadraticForm K V)

/-- Orthogonal complement with respect to the polar form. -/
def perpSub (W : Submodule K V) : Submodule K V := (polarForm q).orthogonal W

omit [Finite K] [Finite V] in
theorem mem_perp_iff (x : V) (W : Submodule K V) :
    x ∈ perpSub q W ↔ ∀ y ∈ W, polar q x y = 0 := by
  rw [perpSub, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h y hy
    have hy' := h y hy
    
    change polar q y x = 0 at hy'
    rw [polar_comm]
    exact hy'
  · intro h y hy
    
    change polar q y x = 0
    rw [polar_comm]
    exact h y hy

omit [Finite K] [Finite V] in
theorem perpSub_map (g : orth q) (W : Submodule K V) :
    perpSub q (W.map (g.val : V →ₗ[K] V)) =
      (perpSub q W).map (g.val : V →ₗ[K] V) := by
  ext x
  constructor
  · intro hx
    have hgx : g.val (((g⁻¹).val) x) = x := by
      change g.val (g.val.symm x) = x
      exact g.val.apply_symm_apply x
    refine ⟨((g⁻¹).val) x, ?_, ?_⟩
    · exact (mem_perp_iff q (((g⁻¹).val) x) W).mpr (by
        intro y hy
        calc polar q (((g⁻¹).val) x) y
            = polar q (g.val (((g⁻¹).val) x)) ((g.val : V →ₗ[K] V) y) :=
                (preserve q g (((g⁻¹).val) x) y).symm
          _ = polar q x ((g.val : V →ₗ[K] V) y) := by rw [hgx]
          _ = 0 := (mem_perp_iff q x (W.map (g.val : V →ₗ[K] V))).mp hx
                ((g.val : V →ₗ[K] V) y) (Submodule.mem_map_of_mem hy))
    · exact hgx
  · rintro ⟨w, hw, hxw⟩
    rw [mem_perp_iff]
    intro z hz
    rw [Submodule.mem_map] at hz
    obtain ⟨y, hy, hyz⟩ := hz
    rw [← hxw, ← hyz]
    exact (preserve q g w y).trans ((mem_perp_iff q w W).mp hw y hy)

theorem perpSub_perp (hnd : Nondeg q) (W : Submodule K V) :
    perpSub q (perpSub q W) = W := by
  exact LinearMap.BilinForm.orthogonal_orthogonal
    (polarForm_nondegenerate q hnd) (polarForm_isRefl q) W

/-- The line spanned by a single vector. -/
def spanLine (v : V) : Submodule K V := Submodule.span K {v}

omit [Finite K] [Finite V] in
theorem spanLine_map (g : orth q) (v : V) :
    (spanLine (K := K) v).map (g.val : V →ₗ[K] V) = spanLine (K := K) (g.val v) := by
  rw [spanLine, spanLine, Submodule.map_span, Set.image_singleton]
  rfl

omit [Finite V] in
omit [Finite V] in
theorem spanLine_eq_iff (hK : Nat.card K = 2) {v w : V} (hv : v ≠ 0) :
    spanLine (K := K) v = spanLine (K := K) w ↔ v = w := by
  constructor
  · intro h
    have hmem : v ∈ spanLine (K := K) w := h ▸ Submodule.mem_span_singleton_self v
    rw [spanLine, Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have ha0 : a ≠ 0 := by
      intro h0
      apply hv
      rw [← ha, h0, zero_smul]
    have ha1 : a = 1 := eq_one_of_ne_zero' hK ha0
    rw [ha1, one_smul] at ha
    exact ha.symm
  · intro h
    rw [h]

/-- For a hyperplane and a nonzero vector in its orthogonal complement, the
orthogonal complement of the line spanned by that vector is the hyperplane. -/
theorem perpSub_spanLine_eq_of_hyperplane (hnd : Nondeg q)
    (H : Submodule K V) (hH : Module.finrank K H + 1 = Module.finrank K V)
    (v : V) (hv : v ≠ 0) (hvH : v ∈ perpSub q H) :
    perpSub q (spanLine (K := K) v) = H := by
  haveI : Module.Finite K V := Module.Finite.of_finite
  have hPline : perpSub q H = spanLine (K := K) v := by
    have hrankH : Module.finrank K (perpSub q H) = 1 := by
      have h := LinearMap.BilinForm.finrank_orthogonal (polarForm_nondegenerate q hnd) H
      rw [perpSub, h]
      omega
    have hle : spanLine (K := K) v ≤ perpSub q H := by
      rw [spanLine]
      exact Submodule.span_le.mpr (by simpa using hvH)
    have hrankL : Module.finrank K (spanLine (K := K) v) = 1 :=
      finrank_span_singleton hv
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hrankL, hrankH])).symm
  rw [← hPline]
  exact perpSub_perp q hnd H

/-- Hyperplane orbits under the derived orthogonal group have the same
cardinality as the corresponding nonzero-vector orbits. -/
theorem hyperplane_orbit_ncard (hK : Nat.card K = 2) (hnd : Nondeg q)
    (H : Submodule K V) (hH : Module.finrank K H + 1 = Module.finrank K V)
    (v : V) (hv : v ≠ 0) (hvH : v ∈ perpSub q H) :
    ( { W : Submodule K V | ∃ g : Omega q, W = H.map (g.val.val : V →ₗ[K] V) } ).ncard =
    ( { y : V | ∃ g : Omega q, g.val.val v = y } ).ncard := by
  have hHperp : H = perpSub q (spanLine (K := K) v) :=
    (perpSub_spanLine_eq_of_hyperplane q hnd H hH v hv hvH).symm
  let s : Set V := { y : V | ∃ g : Omega q, g.val.val v = y }
  let t : Set (Submodule K V) :=
    { W | ∃ g : Omega q, W = H.map (g.val.val : V →ₗ[K] V) }
  change t.ncard = s.ncard
  symm
  refine Set.ncard_congr (s := s) (t := t)
    (fun y _ => perpSub q (spanLine (K := K) y)) ?_ ?_ ?_
  · rintro y ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    calc perpSub q (spanLine (K := K) (g.val.val v))
        = perpSub q ((spanLine (K := K) v).map (g.val.val : V →ₗ[K] V)) := by
            rw [spanLine_map q g.val v]
      _ = (perpSub q (spanLine (K := K) v)).map (g.val.val : V →ₗ[K] V) :=
            perpSub_map q g.val (spanLine (K := K) v)
      _ = H.map (g.val.val : V →ₗ[K] V) := by rw [← hHperp]
  · intro y1 y2 hy1 hy2 heq
    have hnz1 : y1 ≠ 0 := by
      obtain ⟨g, rfl⟩ := hy1
      intro h0
      exact hv (g.val.val.injective (h0.trans (map_zero _).symm))
    have hnz2 : y2 ≠ 0 := by
      obtain ⟨g, rfl⟩ := hy2
      intro h0
      exact hv (g.val.val.injective (h0.trans (map_zero _).symm))
    have hp := congrArg (perpSub q) heq
    rw [perpSub_perp q hnd, perpSub_perp q hnd] at hp
    exact (spanLine_eq_iff hK hnz1).mp hp
  · rintro W ⟨g, rfl⟩
    refine ⟨g.val.val v, ⟨g, rfl⟩, ?_⟩
    calc perpSub q (spanLine (K := K) (g.val.val v))
        = perpSub q ((spanLine (K := K) v).map (g.val.val : V →ₗ[K] V)) := by
            rw [spanLine_map q g.val v]
      _ = (perpSub q (spanLine (K := K) v)).map (g.val.val : V →ₗ[K] V) :=
            perpSub_map q g.val (spanLine (K := K) v)
      _ = H.map (g.val.val : V →ₗ[K] V) := by rw [← hHperp]

end Hyperplanes


section SixHyperplanes

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]

/-- In the binary split six-dimensional model every hyperplane orbit under the
derived orthogonal group has cardinality at least 28, hence contributes at
least 51 after multiplying by `2^6 / 2^5 = 2`. -/
theorem hyperplane_orbit_ncard_ge_plus {Q : QuadraticForm K E}
    (hK : Nat.card K = 2) (h : Q.Anisotropic) (hs : Module.finrank K E = 0)
    (H : Submodule K (Space K E 3))
    (hH : Module.finrank K H + 1 = Module.finrank K (Space K E 3)) :
    51 ≤ ( { W : Submodule K (Space K E 3) |
      ∃ g : Omega (form Q 3), W = H.map (g.val.val : Space K E 3 →ₗ[K] Space K E 3) } ).ncard * 2 := by
  have hnd : Nondeg (form Q 3) :=
    form_nondeg (Q := Q) h hs (by omega) (fun h1 => by omega) 3
  have hspace : Module.finrank K (Space K E 3) = 6 := by
    rw [space_finrank, hs]
  have hrankH : Module.finrank K H = 5 := by omega
  have hrankperp : Module.finrank K (perpSub (form Q 3) H) = 1 := by
    rw [perpSub, LinearMap.BilinForm.finrank_orthogonal
      (polarForm_nondegenerate (form Q 3) hnd) H, hspace, hrankH]
  obtain ⟨v, hvH, hv⟩ : ∃ v ∈ perpSub (form Q 3) H, v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    haveI : Subsingleton (perpSub (form Q 3) H) :=
      ⟨fun a b => Subtype.ext ((hcon a.val a.property).trans (hcon b.val b.property).symm)⟩
    have hzero : Module.finrank K (perpSub (form Q 3) H) = 0 :=
      (Module.finrank_zero_iff (R := K) (M := perpSub (form Q 3) H)).mpr inferInstance
    omega
  have hcard := hyperplane_orbit_ncard (q := form Q 3) hK hnd H hH v hv hvH
  rw [hcard]
  by_cases hsing : form Q 3 v = 0
  · have h35 := singular_ncard_plus (Q := Q) hK h hs hsing hv
    omega
  · have h28 := nonsingular_ncard_plus (Q := Q) hK h hs hsing
    omega

/-- In the binary minus six-dimensional model every hyperplane orbit under the
derived orthogonal group has cardinality at least 27, hence contributes at
least 37 after multiplying by `2^6 / 2^5 = 2`. -/
theorem hyperplane_orbit_ncard_ge_minus {Q : QuadraticForm K E}
    (hK : Nat.card K = 2) (h : Q.Anisotropic) (hs : Module.finrank K E = 2)
    (H : Submodule K (Space K E 2))
    (hH : Module.finrank K H + 1 = Module.finrank K (Space K E 2)) :
    37 ≤ ( { W : Submodule K (Space K E 2) |
      ∃ g : Omega (form Q 2), W = H.map (g.val.val : Space K E 2 →ₗ[K] Space K E 2) } ).ncard * 2 := by
  have hnd : Nondeg (form Q 2) :=
    form_nondeg (Q := Q) h hs (by omega) (fun h1 => by omega) 2
  have hspace : Module.finrank K (Space K E 2) = 6 := by
    rw [space_finrank, hs]
  have hrankH : Module.finrank K H = 5 := by omega
  have hrankperp : Module.finrank K (perpSub (form Q 2) H) = 1 := by
    rw [perpSub, LinearMap.BilinForm.finrank_orthogonal
      (polarForm_nondegenerate (form Q 2) hnd) H, hspace, hrankH]
  obtain ⟨v, hvH, hv⟩ : ∃ v ∈ perpSub (form Q 2) H, v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    haveI : Subsingleton (perpSub (form Q 2) H) :=
      ⟨fun a b => Subtype.ext ((hcon a.val a.property).trans (hcon b.val b.property).symm)⟩
    have hzero : Module.finrank K (perpSub (form Q 2) H) = 0 :=
      (Module.finrank_zero_iff (R := K) (M := perpSub (form Q 2) H)).mpr inferInstance
    omega
  have hcard := hyperplane_orbit_ncard (q := form Q 2) hK hnd H hH v hv hvH
  rw [hcard]
  by_cases hsing : form Q 2 v = 0
  · have h27 := singular_ncard_minus (Q := Q) hK h hs hsing hv
    omega
  · have h36 := nonsingular_ncard_minus (Q := Q) hK h hs hsing
    omega

end SixHyperplanes


section LineOrbits

variable {V : Type} [AddCommGroup V] [Module K V] [Finite K] [Finite V]
variable (q : QuadraticForm K V)

omit [Finite V] in
/-- Line orbits under the derived orthogonal group have the same cardinality
as nonzero-vector orbits. -/
theorem line_orbit_ncard (hK : Nat.card K = 2) {v : V} (hv : v ≠ 0) :
    ( { W : Submodule K V | ∃ g : Omega q,
        W = (spanLine (K := K) v).map (g.val.val : V →ₗ[K] V) } ).ncard =
      ( { y : V | ∃ g : Omega q, g.val.val v = y } ).ncard := by
  let s : Set V := { y : V | ∃ g : Omega q, g.val.val v = y }
  let t : Set (Submodule K V) :=
    { W | ∃ g : Omega q, W = (spanLine (K := K) v).map (g.val.val : V →ₗ[K] V) }
  change t.ncard = s.ncard
  symm
  refine Set.ncard_congr (s := s) (t := t) (fun y _ => spanLine (K := K) y) ?_ ?_ ?_
  · rintro y ⟨g, rfl⟩
    exact ⟨g, by rw [spanLine_map q g.val v]⟩
  · intro y1 y2 hy1 hy2 heq
    have h1 : y1 ≠ 0 := by
      obtain ⟨g, rfl⟩ := hy1
      intro h0
      exact hv (g.val.val.injective (h0.trans (map_zero _).symm))
    exact (spanLine_eq_iff hK h1).mp heq
  · rintro W ⟨g, rfl⟩
    refine ⟨g.val.val v, ⟨g, rfl⟩, ?_⟩
    rw [spanLine_map q g.val v]

/-- Orthogonal complement has complementary dimension. -/
theorem finrank_perpSub (hnd : Nondeg q) (W : Submodule K V) :
    Module.finrank K (perpSub q W) + Module.finrank K W = Module.finrank K V := by
  haveI : Module.Finite K V := Module.Finite.of_finite
  have h := LinearMap.BilinForm.finrank_orthogonal (polarForm_nondegenerate q hnd) W
  rw [perpSub, h]
  exact Nat.sub_add_cancel (Submodule.finrank_le W)

/-- Orthogonal complement induces a bijection between subspace orbits of
complementary dimensions. -/
theorem perpSub_orbit_ncard (hnd : Nondeg q) (W : Submodule K V) :
    ( { W' : Submodule K V | ∃ g : Omega q,
        W' = W.map (g.val.val : V →ₗ[K] V) } ).ncard =
      ( { W' : Submodule K V | ∃ g : Omega q,
          W' = (perpSub q W).map (g.val.val : V →ₗ[K] V) } ).ncard := by
  let t1 : Set (Submodule K V) :=
    { W' | ∃ g : Omega q, W' = W.map (g.val.val : V →ₗ[K] V) }
  let t2 : Set (Submodule K V) :=
    { W' | ∃ g : Omega q, W' = (perpSub q W).map (g.val.val : V →ₗ[K] V) }
  change t1.ncard = t2.ncard
  refine Set.ncard_congr (s := t1) (t := t2) (fun W' _ => perpSub q W') ?_ ?_ ?_
  · rintro W' ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    show perpSub q (W.map (g.val.val : V →ₗ[K] V)) =
      (perpSub q W).map (g.val.val : V →ₗ[K] V)
    exact perpSub_map q g.val W
  · intro W1 _ W2 _ heq
    have h := congrArg (perpSub q) heq
    rw [perpSub_perp q hnd, perpSub_perp q hnd] at h
    exact h
  · rintro W' ⟨g, rfl⟩
    refine ⟨W.map (g.val.val : V →ₗ[K] V), ⟨g, rfl⟩, ?_⟩
    show perpSub q (W.map (g.val.val : V →ₗ[K] V)) =
      (perpSub q W).map (g.val.val : V →ₗ[K] V)
    exact perpSub_map q g.val W

end LineOrbits


section Incidence

variable {V : Type} [AddCommGroup V] [Module K V] [Finite K] [Finite V]
variable (q : QuadraticForm K V)

/-- The orbit of a subspace under the derived orthogonal group. -/
def orbitSet (W : Submodule K V) : Set (Submodule K V) :=
  { W' | ∃ g : Omega q, W' = W.map (g.val.val : V →ₗ[K] V) }

/-- The number of nonzero singular vectors in a subspace. -/
def singCount (W : Submodule K V) : ℕ :=
  Nat.card { x : W // q (x : V) = 0 ∧ (x : V) ≠ 0 }

/-- The number of nonsingular vectors in a subspace. -/
def nonCount (W : Submodule K V) : ℕ :=
  Nat.card { x : W // q (x : V) ≠ 0 }

omit [Finite K] in
/-- A subspace splits into its zero vector, nonzero singular vectors and
nonzero nonsingular vectors. -/
theorem singCount_add_nonCount (W : Submodule K V) :
    singCount q W + nonCount q W + 1 = Nat.card W := by
  have hS : singCount q W = ({x : W | q (x : V) = 0 ∧ (x : V) ≠ 0} : Set W).ncard := by
    rw [singCount]
    exact Nat.card_coe_set_eq {x : W | q (x : V) = 0 ∧ (x : V) ≠ 0}
  have hN : nonCount q W = ({x : W | q (x : V) ≠ 0} : Set W).ncard := by
    rw [nonCount]
    exact Nat.card_coe_set_eq {x : W | q (x : V) ≠ 0}
  let Z : Set W := {x : W | (x : V) = 0}
  have hZ : Z.ncard = 1 := by
    have hset : Z = ({0} : Set W) := by
      ext x
      simp only [Z, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro h; exact Subtype.ext h
      · intro h; rw [h]; rfl
    rw [hset, Set.ncard_singleton]
  have hdisj : Disjoint ({x : W | q (x : V) = 0 ∧ (x : V) ≠ 0} : Set W)
      {x : W | q (x : V) ≠ 0} := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hx' hx.1
  have hunion : Zᶜ = ({x : W | q (x : V) = 0 ∧ (x : V) ≠ 0} : Set W) ∪
      {x : W | q (x : V) ≠ 0} := by
    ext x
    simp only [Z, Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hx
      by_cases hq : q (x : V) = 0
      · exact Or.inl ⟨hq, hx⟩
      · exact Or.inr hq
    · rintro (⟨hq, hx⟩ | hq)
      · exact hx
      · intro hx0
        exact hq (by rw [hx0]; simp)
  have hc := Set.ncard_compl (s := Z)
  rw [hZ] at hc
  have hu := Set.ncard_union_eq hdisj
  have hpos : 0 < Nat.card W := by
    haveI : Nonempty W := ⟨0⟩
    exact Nat.card_pos
  rw [hS, hN]
  rw [← hu, ← hunion, hc]
  omega

omit [Finite K] in
/-- Incidence equality: the product of a vector orbit with the number of
subspace images containing a fixed vector equals the product of the number
of subspace images with the number of orbit vectors inside the subspace. -/
theorem orbit_count_eq
    (P : V → Prop) (hP : ∀ g : orth q, ∀ x : V, P (g.val x) ↔ P x)
    (w : V) (hw : P w)
    (htrans : ∀ x : V, P x → ∃ g : Omega q, g.val.val w = x)
    (W : Submodule K V) :
    ( { y : V | ∃ g : Omega q, g.val.val w = y } ).ncard *
      Nat.card { W' : { W' : Submodule K V // W' ∈ orbitSet q W } //
        w ∈ (W'.val : Submodule K V) } =
      (orbitSet q W).ncard * Nat.card { x : W // P (x : V) } := by
  classical
  have hinv : ∀ g : Omega q, (g⁻¹).val.val = (g.val.val).symm := by
    intro g
    rfl
  let A := { W' : Submodule K V // W' ∈ orbitSet q W }
  let B := { x : V // ∃ g : Omega q, g.val.val w = x }
  let S := { x : W // P (x : V) }
  let ga : A → Omega q := fun a => Classical.choose a.property
  have hga : ∀ a : A, (a.val : Submodule K V) = W.map ((ga a).val.val : V →ₗ[K] V) :=
    fun a => Classical.choose_spec a.property
  have hPB : ∀ x : B, P x.val := by
    rintro ⟨x, g0, rfl⟩
    exact (hP g0.val w).mpr hw
  let I := { p : B × A // (p.1.val : V) ∈ (p.2.val : Submodule K V) }
  let e1 : I ≃ A × S := {
    toFun := fun p =>
      let a : A := p.1.2
      have hmem : (p.1.1.val : V) ∈ W.map ((ga a).val.val : V →ₗ[K] V) := by
        rw [← hga a]; exact p.2
      let y : W := ⟨((ga a)⁻¹).val.val p.1.1.val, by
        rw [hinv (ga a)]
        obtain ⟨y', hy'W, hy'⟩ := Submodule.mem_map.mp hmem
        rw [← hy']
        change ((ga a).val.val).symm ((ga a).val.val y') ∈ W
        rw [LinearEquiv.symm_apply_apply]
        exact hy'W⟩
      (a, ⟨y, by
        have h := (hP ((ga a)⁻¹).val p.1.1.val).mpr (hPB p.1.1)
        rwa [hinv (ga a)] at h⟩)
    invFun := fun s =>
      let a := s.1
      have hPx : P ((ga a).val.val s.2.1.val) :=
        (hP (ga a).val s.2.1.val).mpr s.2.2
      have hxB : ∃ g : Omega q, g.val.val w = (ga a).val.val s.2.1.val :=
        htrans _ hPx
      ⟨(⟨(ga a).val.val s.2.1.val, hxB⟩, a), by
        change (ga a).val.val s.2.1.val ∈ (a.val : Submodule K V)
        rw [hga a]
        exact Submodule.mem_map_of_mem s.2.1.2⟩
    left_inv := by
      rintro ⟨⟨⟨x, hx⟩, a⟩, hmem⟩
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        show (ga a).val.val (((ga a)⁻¹).val.val x) = x
        rw [hinv (ga a)]
        exact LinearEquiv.apply_symm_apply (ga a).val.val x
      · rfl
    right_inv := by
      rintro ⟨a, ⟨y, hy⟩⟩
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        apply Subtype.ext
        show ((ga a)⁻¹).val.val ((ga a).val.val y) = (y : V)
        rw [hinv (ga a)]
        exact LinearEquiv.symm_apply_apply (ga a).val.val (y : V) }
  have hI1 : Nat.card I = Nat.card A * Nat.card S := by
    rw [Nat.card_congr e1, Nat.card_prod]
  letI : Fintype B := Fintype.ofFinite B
  let F : B → Type := fun x => { a : A // (x.val : V) ∈ (a.val : Submodule K V) }
  let eI : I ≃ Σ x : B, F x := {
    toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
    invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
    left_inv := fun p => rfl
    right_inv := fun s => rfl }
  let w0 : B := ⟨w, ⟨1, rfl⟩⟩
  have hF : ∀ x : B, Nat.card (F x) = Nat.card (F w0) := by
    intro x
    obtain ⟨h, hh⟩ := x.property
    have h1 : ((h.val.val : V →ₗ[K] V).comp ((h⁻¹).val.val : V →ₗ[K] V)) = LinearMap.id := by
      ext z
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [hinv h]
      exact LinearEquiv.apply_symm_apply (h.val.val) z
    have h2 : (((h⁻¹).val.val : V →ₗ[K] V).comp (h.val.val : V →ₗ[K] V)) = LinearMap.id := by
      ext z
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [hinv h]
      exact LinearEquiv.symm_apply_apply (h.val.val) z
    have hm1 : ∀ k : Omega q, (h⁻¹ * k).val.val =
        ((h⁻¹).val.val : V →ₗ[K] V).comp (k.val.val : V →ₗ[K] V) := by
      intro k; ext z; simp
    have hm2 : ∀ k : Omega q, (h * k).val.val =
        (h.val.val : V →ₗ[K] V).comp (k.val.val : V →ₗ[K] V) := by
      intro k; ext z; simp
    have map_comp' : ∀ (f g : V →ₗ[K] V) (U : Submodule K V),
        (U.map f).map g = U.map (g.comp f) := by
      intro f g U
      ext z
      simp only [Submodule.mem_map, LinearMap.comp_apply]
      constructor
      · rintro ⟨y, ⟨x0, hx0, rfl⟩, rfl⟩
        exact ⟨x0, hx0, rfl⟩
      · rintro ⟨x0, hx0, rfl⟩
        exact ⟨f x0, ⟨x0, hx0, rfl⟩, rfl⟩
    refine Nat.card_congr ?_
    refine {
      toFun := fun c =>
        let a := c.1
        let a' : A := ⟨(a.val).map ((h⁻¹).val.val : V →ₗ[K] V),
          ⟨h⁻¹ * ga a, by
            rw [hga a, hm1 (ga a)]
            exact map_comp' (ga a).val.val ((h⁻¹).val.val : V →ₗ[K] V) W⟩⟩
        ⟨a', by
          change (w : V) ∈ (a.val).map ((h⁻¹).val.val : V →ₗ[K] V)
          rw [Submodule.mem_map]
          refine ⟨x.val, c.2, ?_⟩
          show (h⁻¹).val.val x.val = w
          rw [hinv h, ← hh, LinearEquiv.symm_apply_apply]⟩
      invFun := fun c =>
        let a := c.1
        let a' : A := ⟨(a.val).map (h.val.val : V →ₗ[K] V),
          ⟨h * ga a, by
            rw [hga a, hm2 (ga a)]
            exact map_comp' (ga a).val.val (h.val.val : V →ₗ[K] V) W⟩⟩
        ⟨a', by
          change (x.val : V) ∈ (a.val).map (h.val.val : V →ₗ[K] V)
          rw [Submodule.mem_map]
          exact ⟨w, c.2, hh⟩⟩
      left_inv := by
        intro c
        apply Subtype.ext
        apply Subtype.ext
        show ((c.1.val).map ((h⁻¹).val.val : V →ₗ[K] V)).map (h.val.val : V →ₗ[K] V) =
          c.1.val
        rw [map_comp' ((h⁻¹).val.val : V →ₗ[K] V) (h.val.val : V →ₗ[K] V) c.1.val]
        rw [h1, Submodule.map_id]
      right_inv := by
        intro c
        apply Subtype.ext
        apply Subtype.ext
        show ((c.1.val).map (h.val.val : V →ₗ[K] V)).map ((h⁻¹).val.val : V →ₗ[K] V) =
          c.1.val
        rw [map_comp' (h.val.val : V →ₗ[K] V) ((h⁻¹).val.val : V →ₗ[K] V) c.1.val]
        rw [h2, Submodule.map_id] }
  have hcardσ : Nat.card I = ∑ x : B, Nat.card (F x) := by
    rw [Nat.card_congr eI]
    exact Nat.card_sigma
  have hsum : (∑ x : B, Nat.card (F x)) = Nat.card B * Nat.card (F w0) := by
    rw [Finset.sum_congr rfl (fun x _ => hF x)]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rw [smul_eq_mul]
  have hfinal : Nat.card B * Nat.card (F w0) = Nat.card A * Nat.card S := by
    rw [← hsum, ← hcardσ, hI1]
  have hB : Nat.card B = ( { y : V | ∃ g : Omega q, g.val.val w = y } ).ncard :=
    Nat.card_coe_set_eq { y : V | ∃ g : Omega q, g.val.val w = y }
  have hA : Nat.card A = (orbitSet q W).ncard := Nat.card_coe_set_eq _
  rw [hB, hA] at hfinal
  exact hfinal

omit [Finite K] in
/-- Incidence divisibility: the cardinality of a vector orbit divides the
product of the number of images of a subspace and the number of vectors of
the orbit inside the subspace. -/
theorem orbit_dvd_of_count
    (P : V → Prop) (hP : ∀ g : orth q, ∀ x : V, P (g.val x) ↔ P x)
    (w : V) (hw : P w)
    (htrans : ∀ x : V, P x → ∃ g : Omega q, g.val.val w = x)
    (W : Submodule K V) :
    ( { y : V | ∃ g : Omega q, g.val.val w = y } ).ncard ∣
      (orbitSet q W).ncard * Nat.card { x : W // P (x : V) } :=
  ⟨_, (orbit_count_eq q P hP w hw htrans W).symm⟩

end Incidence

section DivSix

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]

/-- Singular incidence divisibility in the binary split six-space. -/
theorem plus_sing_dvd {Q : QuadraticForm K E} (hK : Nat.card K = 2) (h : Q.Anisotropic)
    (hs : Module.finrank K E = 0) {w : Space K E 3} (hw : form Q 3 w = 0) (hw0 : w ≠ 0)
    (W : Submodule K (Space K E 3)) :
    35 ∣ (orbitSet (form Q 3) W).ncard * singCount (form Q 3) W := by
  have htrans : ∀ x : Space K E 3, (form Q 3 x = 0 ∧ x ≠ 0) →
      ∃ g : Omega (form Q 3), g.val.val w = x := by
    rintro x ⟨hx, hx0⟩
    exact omega_singular_transitive_form (Q := Q) h 2 (by omega) hw hw0 hx hx0
  have hP : ∀ g : orth (form Q 3), ∀ x : Space K E 3,
      (form Q 3 (g.val x) = 0 ∧ g.val x ≠ 0) ↔ (form Q 3 x = 0 ∧ x ≠ 0) := by
    intro g x
    have hq : form Q 3 (g.val x) = form Q 3 x := g.property x
    have hne : g.val x ≠ 0 ↔ x ≠ 0 := by
      constructor
      · intro h0 hx0; exact h0 (by rw [hx0, map_zero])
      · intro hx0 h0; exact hx0 (g.val.map_eq_zero_iff.mp h0)
    rw [hq, hne]
  have hd := orbit_dvd_of_count (form Q 3) (fun x => form Q 3 x = 0 ∧ x ≠ 0) hP w
    ⟨hw, hw0⟩ htrans W
  have h35 := singular_ncard_plus (Q := Q) hK h hs hw hw0
  rwa [h35] at hd

/-- Nonsingular incidence divisibility in the binary split six-space. -/
theorem plus_non_dvd {Q : QuadraticForm K E} (hK : Nat.card K = 2) (h : Q.Anisotropic)
    (hs : Module.finrank K E = 0) {w : Space K E 3} (hw : form Q 3 w ≠ 0)
    (W : Submodule K (Space K E 3)) :
    28 ∣ (orbitSet (form Q 3) W).ncard * nonCount (form Q 3) W := by
  have htrans : ∀ x : Space K E 3, form Q 3 x ≠ 0 →
      ∃ g : Omega (form Q 3), g.val.val w = x := by
    intro x hx
    exact omega_nonsingular_transitive_form (Q := Q) (s := 0) hK h hs (by omega)
      (fun h1 => by omega) (by omega) hw hx
  have hP : ∀ g : orth (form Q 3), ∀ x : Space K E 3,
      form Q 3 (g.val x) ≠ 0 ↔ form Q 3 x ≠ 0 := by
    intro g x
    have hq : form Q 3 (g.val x) = form Q 3 x := g.property x
    rw [hq]
  have hd := orbit_dvd_of_count (form Q 3) (fun x => form Q 3 x ≠ 0) hP w hw htrans W
  have h28 := nonsingular_ncard_plus (Q := Q) hK h hs hw
  rwa [h28] at hd

/-- Singular incidence divisibility in the binary minus six-space. -/
theorem minus_sing_dvd {Q : QuadraticForm K E} (hK : Nat.card K = 2) (h : Q.Anisotropic)
    (hs : Module.finrank K E = 2) {w : Space K E 2} (hw : form Q 2 w = 0) (hw0 : w ≠ 0)
    (W : Submodule K (Space K E 2)) :
    27 ∣ (orbitSet (form Q 2) W).ncard * singCount (form Q 2) W := by
  have htrans : ∀ x : Space K E 2, (form Q 2 x = 0 ∧ x ≠ 0) →
      ∃ g : Omega (form Q 2), g.val.val w = x := by
    rintro x ⟨hx, hx0⟩
    exact omega_singular_transitive_form (Q := Q) h 1 (by omega) hw hw0 hx hx0
  have hP : ∀ g : orth (form Q 2), ∀ x : Space K E 2,
      (form Q 2 (g.val x) = 0 ∧ g.val x ≠ 0) ↔ (form Q 2 x = 0 ∧ x ≠ 0) := by
    intro g x
    have hq : form Q 2 (g.val x) = form Q 2 x := g.property x
    have hne : g.val x ≠ 0 ↔ x ≠ 0 := by
      constructor
      · intro h0 hx0; exact h0 (by rw [hx0, map_zero])
      · intro hx0 h0; exact hx0 (g.val.map_eq_zero_iff.mp h0)
    rw [hq, hne]
  have hd := orbit_dvd_of_count (form Q 2) (fun x => form Q 2 x = 0 ∧ x ≠ 0) hP w
    ⟨hw, hw0⟩ htrans W
  have h27 := singular_ncard_minus (Q := Q) hK h hs hw hw0
  rwa [h27] at hd

/-- Nonsingular incidence divisibility in the binary minus six-space. -/
theorem minus_non_dvd {Q : QuadraticForm K E} (hK : Nat.card K = 2) (h : Q.Anisotropic)
    (hs : Module.finrank K E = 2) {w : Space K E 2} (hw : form Q 2 w ≠ 0)
    (W : Submodule K (Space K E 2)) :
    36 ∣ (orbitSet (form Q 2) W).ncard * nonCount (form Q 2) W := by
  have htrans : ∀ x : Space K E 2, form Q 2 x ≠ 0 →
      ∃ g : Omega (form Q 2), g.val.val w = x := by
    intro x hx
    exact omega_nonsingular_transitive_form (Q := Q) (s := 2) hK h hs (by omega)
      (fun h1 => by omega) (by omega) hw hx
  have hP : ∀ g : orth (form Q 2), ∀ x : Space K E 2,
      form Q 2 (g.val x) ≠ 0 ↔ form Q 2 x ≠ 0 := by
    intro g x
    have hq : form Q 2 (g.val x) = form Q 2 x := g.property x
    rw [hq]
  have hd := orbit_dvd_of_count (form Q 2) (fun x => form Q 2 x ≠ 0) hP w hw htrans W
  have h36 := nonsingular_ncard_minus (Q := Q) hK h hs hw
  rwa [h36] at hd

end DivSix

section DimensionThree

variable {V : Type} [AddCommGroup V] [Module K V] [Finite K] [Finite V]
variable (q : QuadraticForm K V)

/-- Every three-dimensional subspace over the two-element field contains a
nonzero singular vector. -/
theorem exists_singular_finrank_three (hK : Nat.card K = 2) (W : Submodule K V)
    (hdim : Module.finrank K W = 3) :
    ∃ x : W, (x : V) ≠ 0 ∧ q (x : V) = 0 := by
  by_contra hcon
  push Not at hcon
  have hq1 : ∀ x : W, (x : V) ≠ 0 → q (x : V) = 1 :=
    fun x hx => eq_one_of_ne_zero' hK (hcon x hx)
  have hB : ∀ x y : W, (x : V) ≠ 0 → (y : V) ≠ 0 → x ≠ y →
      polar q (x : V) (y : V) = 1 := by
    intro x y hx hy hxy
    have hxy' : (x + y : W) ≠ 0 := by
      intro h0
      apply hxy
      have h1 : x = -y := add_eq_zero_iff_eq_neg.mp h0
      have hnegK : (-1 : K) = 1 := neg_eq_self' hK 1
      have h2 : (-y : W) = y := by
        calc (-y : W) = (-1 : K) • y := by rw [neg_one_smul]
          _ = (1 : K) • y := by rw [hnegK]
          _ = y := by rw [one_smul]
      rw [h2] at h1
      exact h1
    have hxyV : ((x + y : W) : V) ≠ 0 := by
      intro h0
      exact hxy' (Subtype.ext h0)
    have hz := hq1 (x + y) hxyV
    have hxv := hq1 x hx
    have hyv := hq1 y hy
    have hmap : q ((x + y : W) : V) =
        q (x : V) + q (y : V) + polar q (x : V) (y : V) := by
      have hh := QuadraticMap.map_add q (x : V) (y : V)
      simpa using hh
    have hp : polar q (x : V) (y : V) =
        q ((x + y : W) : V) - q (x : V) - q (y : V) := by
      rw [hmap]; ring
    rw [hp, hz, hxv, hyv]
    rw [sub_self, zero_sub, neg_eq_self' hK]
  let b := Module.finBasis K W
  let i0 : Fin (Module.finrank K W) := ⟨0, by omega⟩
  let x : W := b i0
  have hxw : x ≠ 0 := b.ne_zero i0
  have hx0 : (x : V) ≠ 0 := fun h0 => hxw (Subtype.ext h0)
  let φ : W →ₗ[K] K := {
    toFun := fun y => polar q (x : V) (y : V)
    map_add' := by
      intro a c
      have h : (((a + c : W) : V)) = (a : V) + (c : V) := rfl
      rw [h, polar_add_right]
    map_smul' := by
      intro c a
      have h : (((c • a : W) : V)) = c • (a : V) := rfl
      rw [h, polar_smul_right, RingHom.id_apply] }
  have hxker : x ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker]
    show polar q (x : V) (x : V) = 0
    rw [polar_self]
    rw [two_nsmul, add_self_eq_zero' hK]
  have hker : LinearMap.ker φ = Submodule.span K {x} := by
    apply le_antisymm
    · intro y hy
      rw [LinearMap.mem_ker] at hy
      change polar q (x : V) (y : V) = 0 at hy
      by_cases hy0 : y = 0
      · rw [hy0]; exact Submodule.zero_mem _
      by_cases hyx : y = x
      · rw [hyx]; exact Submodule.mem_span_singleton_self x
      exfalso
      have hyV : (y : V) ≠ 0 := by
        intro h0; exact hy0 (Subtype.ext h0)
      have hxy : x ≠ y := fun h => hyx h.symm
      have hb := hB x y hx0 hyV hxy
      rw [hb] at hy
      exact one_ne_zero hy
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hxker
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  have hrk : Module.finrank K (LinearMap.ker φ) = 1 := by
    rw [hker]
    exact finrank_span_singleton hxw
  have hrang : Module.finrank K (LinearMap.range φ) ≤ 1 := by
    calc Module.finrank K (LinearMap.range φ) ≤ Module.finrank K K := Submodule.finrank_le _
      _ = 1 := Module.finrank_self K
  rw [hrk, hdim] at hrank
  omega

end DimensionThree






section OrbitArithmetic

variable {V : Type} [AddCommGroup V] [Module K V] [Finite K] [Finite V]
variable (q : QuadraticForm K V)

omit [Finite K] in
/-- Cardinality of a submodule over a finite field. -/
theorem natCard_subspace (W : Submodule K V) :
    Nat.card W = Nat.card K ^ Module.finrank K W :=
  Module.natCard_eq_pow_finrank (K := K) (V := W)

theorem natCard_subspace_two (hK : Nat.card K = 2) (W : Submodule K V) :
    Nat.card W = 2 ^ Module.finrank K W := by
  rw [natCard_subspace, hK]

/-- The orbit of a subspace contains the subspace itself. -/
theorem orbitSet_mem_self (W : Submodule K V) : W ∈ orbitSet q W := by
  refine ⟨1, ?_⟩
  have hid : ((1 : Omega q).val.val : V →ₗ[K] V) = LinearMap.id := by
    ext x
    rfl
  change W = W.map ((1 : Omega q).val.val : V →ₗ[K] V)
  rw [hid, Submodule.map_id]

/-- The orbit of a subspace is nonempty. -/
theorem orbitSet_ncard_pos (W : Submodule K V) : 0 < (orbitSet q W).ncard := by
  haveI : Nonempty { W' : Submodule K V // W' ∈ orbitSet q W } :=
    ⟨⟨W, orbitSet_mem_self q W⟩⟩
  have h := Nat.card_pos (α := { W' : Submodule K V // W' ∈ orbitSet q W })
  have h' : Nat.card { W' : Submodule K V // W' ∈ orbitSet q W } =
      (orbitSet q W).ncard := Nat.card_coe_set_eq _
  omega

/-- Arithmetic: nonzero binary split planes have orbit at least 28. -/
theorem dim2_orbit_ge_plus {n s t : ℕ} (hn : 1 ≤ n) (h35 : 35 ∣ n * s)
    (h28 : 28 ∣ n * t) (hst : s + t = 3) : 28 ≤ n := by
  by_contra hcon
  have hnu : n ≤ 27 := by omega
  have hsu : s ≤ 3 := by omega
  have htu : t ≤ 3 := by omega
  interval_cases n <;> interval_cases s
  all_goals
    first
    | (obtain ⟨k, hk⟩ := h35; omega)
    | (obtain ⟨k, hk⟩ := h28; interval_cases t <;> omega)

/-- Arithmetic: nonzero binary minus planes have orbit at least 9. -/
theorem dim2_orbit_ge_minus {n s t : ℕ} (hn : 1 ≤ n) (h27 : 27 ∣ n * s)
    (h36 : 36 ∣ n * t) (hst : s + t = 3) : 9 ≤ n := by
  by_contra hcon
  have hnu : n ≤ 8 := by omega
  have hsu : s ≤ 3 := by omega
  have htu : t ≤ 3 := by omega
  interval_cases n <;> interval_cases s
  all_goals
    first
    | (obtain ⟨k, hk⟩ := h27; omega)
    | (obtain ⟨k, hk⟩ := h36; interval_cases t <;> omega)

/-- Arithmetic: nonzero binary minus three-spaces have orbit at least 9. -/
theorem dim3_orbit_ge_minus {n s t : ℕ} (hn : 1 ≤ n) (h27 : 27 ∣ n * s)
    (hst : s + t = 7) (hs : 1 ≤ s) : 9 ≤ n := by
  by_contra hcon
  have hnu : n ≤ 8 := by omega
  have hsu : s ≤ 7 := by omega
  interval_cases n <;> interval_cases s
  all_goals (obtain ⟨k, hk⟩ := h27; omega)

/-- Arithmetic: in the binary split space a three-space with at most six
nonzero singular vectors has orbit at least 7. -/
theorem dim3_orbit_ge_plus_of_lt_seven {n s : ℕ} (hn : 1 ≤ n)
    (h35 : 35 ∣ n * s) (hs : 1 ≤ s) (hs7 : s ≤ 6) : 7 ≤ n := by
  by_contra hcon
  have hnu : n ≤ 6 := by omega
  interval_cases n <;> interval_cases s
  all_goals (obtain ⟨k, hk⟩ := h35; omega)

end OrbitArithmetic


section SubspaceCounts

variable {V : Type} [AddCommGroup V] [Module K V] [Finite K] [Finite V]
variable (q : QuadraticForm K V)

theorem sing_add_non_dim_two (hK : Nat.card K = 2) (W : Submodule K V)
    (hd : Module.finrank K W = 2) :
    singCount q W + nonCount q W = 3 := by
  have h := singCount_add_nonCount q W
  rw [natCard_subspace_two hK W, hd] at h
  norm_num at h
  omega

theorem sing_add_non_dim_three (hK : Nat.card K = 2) (W : Submodule K V)
    (hd : Module.finrank K W = 3) :
    singCount q W + nonCount q W = 7 := by
  have h := singCount_add_nonCount q W
  rw [natCard_subspace_two hK W, hd] at h
  norm_num at h
  omega

theorem exists_singular_of_singCount_pos {W : Submodule K V}
    (hs : 0 < singCount q W) :
    ∃ w : W, (w : V) ≠ 0 ∧ q (w : V) = 0 := by
  have hne : Nat.card { x : W // q (x : V) = 0 ∧ (x : V) ≠ 0 } ≠ 0 := by
    rw [singCount] at hs
    omega
  haveI : Nonempty { x : W // q (x : V) = 0 ∧ (x : V) ≠ 0 } :=
    (Nat.card_ne_zero.mp hne).1
  obtain ⟨w, hq, hw0⟩ := ‹Nonempty { x : W // q (x : V) = 0 ∧ (x : V) ≠ 0 }›
  exact ⟨w, hw0, hq⟩

theorem exists_nonsingular_of_nonCount_pos {W : Submodule K V}
    (ht : 0 < nonCount q W) :
    ∃ w : W, q (w : V) ≠ 0 := by
  have hne : Nat.card { x : W // q (x : V) ≠ 0 } ≠ 0 := by
    rw [nonCount] at ht
    omega
  haveI : Nonempty { x : W // q (x : V) ≠ 0 } :=
    (Nat.card_ne_zero.mp hne).1
  obtain ⟨w, hq⟩ := ‹Nonempty { x : W // q (x : V) ≠ 0 }›
  exact ⟨w, hq⟩

theorem singCount_pos_of_exists {W : Submodule K V} {w : W}
    (hw0 : (w : V) ≠ 0) (hwq : q (w : V) = 0) : 0 < singCount q W := by
  haveI : Nonempty { x : W // q (x : V) = 0 ∧ (x : V) ≠ 0 } :=
    ⟨⟨w, hwq, hw0⟩⟩
  exact Nat.card_pos

end SubspaceCounts

section DimTwoOrbits

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]

/-- In the binary split six-space every two-dimensional subspace has orbit
cardinality at least 28. -/
theorem dim2_orbit_ge_plus_six {Q : QuadraticForm K E} (hK : Nat.card K = 2)
    (h : Q.Anisotropic) (hs : Module.finrank K E = 0)
    (W : Submodule K (Space K E 3)) (hd : Module.finrank K W = 2) :
    28 ≤ (orbitSet (form Q 3) W).ncard := by
  set q := form Q 3 with hq
  have hsum := sing_add_non_dim_two (q := q) hK W hd
  have hpos := orbitSet_ncard_pos q W
  have h35 : 35 ∣ (orbitSet q W).ncard * singCount q W := by
    by_cases hs0 : singCount q W = 0
    · rw [hs0, mul_zero]; exact dvd_zero 35
    · obtain ⟨w, hw0, hwq⟩ :=
        exists_singular_of_singCount_pos (q := q) (Nat.pos_of_ne_zero hs0)
      exact plus_sing_dvd (Q := Q) hK h hs hwq hw0 W
  have h28 : 28 ∣ (orbitSet q W).ncard * nonCount q W := by
    by_cases ht0 : nonCount q W = 0
    · rw [ht0, mul_zero]; exact dvd_zero 28
    · obtain ⟨w, hwq⟩ :=
        exists_nonsingular_of_nonCount_pos (q := q) (Nat.pos_of_ne_zero ht0)
      exact plus_non_dvd (Q := Q) hK h hs hwq W
  have hn : 1 ≤ (orbitSet q W).ncard := by have := hpos; omega
  exact dim2_orbit_ge_plus hn h35 h28 hsum

/-- In the binary minus six-space every two-dimensional subspace has orbit
cardinality at least 9. -/
theorem dim2_orbit_ge_minus_six {Q : QuadraticForm K E} (hK : Nat.card K = 2)
    (h : Q.Anisotropic) (hs : Module.finrank K E = 2)
    (W : Submodule K (Space K E 2)) (hd : Module.finrank K W = 2) :
    9 ≤ (orbitSet (form Q 2) W).ncard := by
  set q := form Q 2 with hq
  have hsum := sing_add_non_dim_two (q := q) hK W hd
  have hpos := orbitSet_ncard_pos q W
  have h27 : 27 ∣ (orbitSet q W).ncard * singCount q W := by
    by_cases hs0 : singCount q W = 0
    · rw [hs0, mul_zero]; exact dvd_zero 27
    · obtain ⟨w, hw0, hwq⟩ :=
        exists_singular_of_singCount_pos (q := q) (Nat.pos_of_ne_zero hs0)
      exact minus_sing_dvd (Q := Q) hK h hs hwq hw0 W
  have h36 : 36 ∣ (orbitSet q W).ncard * nonCount q W := by
    by_cases ht0 : nonCount q W = 0
    · rw [ht0, mul_zero]; exact dvd_zero 36
    · obtain ⟨w, hwq⟩ :=
        exists_nonsingular_of_nonCount_pos (q := q) (Nat.pos_of_ne_zero ht0)
      exact minus_non_dvd (Q := Q) hK h hs hwq W
  have hn : 1 ≤ (orbitSet q W).ncard := by have := hpos; omega
  exact dim2_orbit_ge_minus hn h27 h36 hsum

/-- In the binary minus six-space every three-dimensional subspace has orbit
cardinality at least 9. -/
theorem dim3_orbit_ge_minus_six {Q : QuadraticForm K E} (hK : Nat.card K = 2)
    (h : Q.Anisotropic) (hs : Module.finrank K E = 2)
    (W : Submodule K (Space K E 2)) (hd : Module.finrank K W = 3) :
    9 ≤ (orbitSet (form Q 2) W).ncard := by
  set q := form Q 2 with hq
  have hsum := sing_add_non_dim_three (q := q) hK W hd
  have hpos := orbitSet_ncard_pos q W
  obtain ⟨x, hx0, hxq⟩ := exists_singular_finrank_three (q := q) hK W hd
  have hspos : 0 < singCount q W := singCount_pos_of_exists (q := q) hx0 hxq
  have h27 : 27 ∣ (orbitSet q W).ncard * singCount q W :=
    minus_sing_dvd (Q := Q) hK h hs hxq hx0 W
  have hn : 1 ≤ (orbitSet q W).ncard := by have := hpos; omega
  have hst : singCount q W + nonCount q W = 7 := hsum
  have hs1 : 1 ≤ singCount q W := by omega
  exact dim3_orbit_ge_minus hn h27 hst hs1

end DimTwoOrbits


section ThreeGeometry

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Finite K] [Finite V]
variable (q : QuadraticForm K V)

theorem alt_three_radical (hK : Nat.card K = 2)
    {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
    (hdim : Module.finrank K W = 3)
    (β : W →ₗ[K] Module.Dual K W) (halt : ∀ x, β x x = 0) :
    ∃ x : W, x ≠ 0 ∧ β x = 0 := by
  classical
  let b : Module.Basis (Fin 3) K W := Module.finBasisOfFinrankEq K W hdim
  let M : Matrix (Fin 3) (Fin 3) K := Matrix.of (fun i j => β (b i) (b j))
  have hdiag : ∀ i, M i i = 0 := fun i => halt (b i)
  have hsym : ∀ i j, M i j = M j i := by
    intro i j
    have h := halt (b i + b j)
    have hexp : β (b i + b j) (b i + b j) = M i j + M j i := by
      rw [map_add]
      simp only [LinearMap.add_apply, map_add]
      rw [halt (b i), halt (b j)]
      simp only [zero_add, add_zero]
      exact add_comm _ _
    have hzero : M i j + M j i = 0 := by rw [← hexp]; exact h
    have hzero' : M j i + M i j = 0 := by rw [add_comm]; exact hzero
    have hneg : M j i = - M i j := eq_neg_of_add_eq_zero_left hzero'
    rw [hneg, neg_eq_self' hK]
  have hdet : M.det = 0 := by
    rw [Matrix.det_fin_three]
    simp only [hdiag, zero_mul, mul_zero, sub_zero]
    rw [hsym 2 0, hsym 1 0, hsym 2 1]
    ring_nf
    rw [two_eq_zero hK, mul_zero]
  obtain ⟨v, hvne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let w : W := ∑ i, v i • b i
  have hwne : w ≠ 0 := by
    intro hw0
    apply hvne
    funext i
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) v hw0 i
  refine ⟨w, hwne, ?_⟩
  apply b.ext
  intro i
  change (β w) (b i) = (0 : K)
  have hsum : (β w) (b i) = ∑ j, v j * M i j := by
    calc (β w) (b i) = β (∑ j, v j • b j) (b i) := rfl
      _ = ∑ j, v j * β (b j) (b i) := by
          rw [map_sum]
          simp [LinearMap.sum_apply, map_smul, smul_eq_mul]
      _ = ∑ j, v j * M i j := by
          apply Finset.sum_congr rfl
          intro j _
          change v j * M j i = v j * M i j
          rw [hsym j i]
  rw [hsum]
  have hhv : (M.mulVec v) i = 0 := by
    have h0 := congrFun hv i
    simpa using h0
  rw [Matrix.mulVec, dotProduct] at hhv
  rw [← hhv]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem perpSub_eq_self_of_total (hnd : Nondeg q) (W : Submodule K V)
    (hW : ∀ x ∈ W, q x = 0)
    (hdim : 2 * Module.finrank K W = Module.finrank K V) :
    perpSub q W = W := by
  have hle : W ≤ perpSub q W := by
    intro x hx
    rw [mem_perp_iff]
    intro y hy
    have h1 := QuadraticMap.map_add q x y
    rw [hW x hx, hW y hy, zero_add, zero_add] at h1
    rw [hW (x + y) (W.add_mem hx hy)] at h1
    exact h1.symm
  have hfin : Module.finrank K (perpSub q W) = Module.finrank K W := by
    have h := LinearMap.BilinForm.finrank_orthogonal (polarForm_nondegenerate q hnd) W
    rw [perpSub, h]
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin.symm).symm

theorem no_three_disjoint_total_singular (hK : Nat.card K = 2) (hnd : Nondeg q)
    (hV : Module.finrank K V = 6)
    (A B C : Submodule K V)
    (hA : ∀ x ∈ A, q x = 0) (hB : ∀ x ∈ B, q x = 0) (hC : ∀ x ∈ C, q x = 0)
    (hdA : Module.finrank K A = 3) (hdB : Module.finrank K B = 3)
    (hdC : Module.finrank K C = 3)
    (hAB : A ⊓ B = ⊥) (hAC : A ⊓ C = ⊥) (hBC : B ⊓ C = ⊥) : False := by
  classical
  have hAperp : perpSub q A = A :=
    perpSub_eq_self_of_total q hnd A hA (by omega)
  have hBperp : perpSub q B = B :=
    perpSub_eq_self_of_total q hnd B hB (by omega)
  have hsupAB : A ⊔ B = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [hAB, finrank_bot, add_zero, hdA, hdB] at h
    omega
  have hcompl : IsCompl A B :=
    isCompl_iff.mpr ⟨disjoint_iff.mpr hAB, codisjoint_iff.mpr hsupAB⟩
  let e : V ≃ₗ[K] A × B := (Submodule.prodEquivOfIsCompl A B hcompl).symm
  let f : C →ₗ[K] A := (LinearMap.fst K A B).comp (e.toLinearMap.comp C.subtype)
  have hker : LinearMap.ker f = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    change (e c.val).1 = 0 at hc
    have hpair : e c.val = (0, (e c.val).2) := Prod.ext hc rfl
    have hcval : c.val = e.symm (0, (e c.val).2) := by
      conv_lhs => rw [← e.symm_apply_apply c.val]
      rw [hpair]
    have hmem : c.val ∈ B := by
      rw [hcval]
      change (Submodule.prodEquivOfIsCompl A B hcompl (0, (e c.val).2) : V) ∈ B
      rw [Submodule.coe_prodEquivOfIsCompl']
      simp only [Submodule.coe_zero, zero_add]
      exact (e c.val).2.property
    have hmemC : c.val ∈ C := c.property
    have hbot : c.val ∈ (⊥ : Submodule K V) := by
      rw [← hBC]
      exact Submodule.mem_inf.mpr ⟨hmem, hmemC⟩
    exact Subtype.ext (by simpa using hbot)
  have hfinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker
  have hfsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdC, hdA])).mp hfinj
  let fC : C ≃ₗ[K] A := LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩
  let ψ : A →ₗ[K] B :=
    (LinearMap.snd K A B).comp (e.toLinearMap.comp (C.subtype.comp fC.symm.toLinearMap))
  have hgraph : ∀ a : A,
      ((fC.symm a : C) : V) = (a : V) + ((ψ a : B) : V) := by
    intro a
    have hpair : e ((fC.symm a : C) : V) = (a, ψ a) := by
      apply Prod.ext
      · show (e ((fC.symm a : C) : V)).1 = a
        exact fC.apply_symm_apply a
      · rfl
    calc ((fC.symm a : C) : V)
        = e.symm (e ((fC.symm a : C) : V)) := (e.symm_apply_apply _).symm
      _ = e.symm (a, ψ a) := by rw [hpair]
      _ = (a : V) + ((ψ a : B) : V) := by
          change (Submodule.prodEquivOfIsCompl A B hcompl (a, ψ a) : V) = _
          rw [Submodule.coe_prodEquivOfIsCompl']
  have hpsi_polar : ∀ a : A, polar q (a : V) ((ψ a : B) : V) = 0 := by
    intro a
    have hq0 : q ((fC.symm a : C) : V) = 0 := hC _ (fC.symm a).property
    rw [hgraph a] at hq0
    have hqa : q (a : V) = 0 := hA _ a.property
    have hqb : q ((ψ a : B) : V) = 0 := hB _ (ψ a).property
    have hmap := QuadraticMap.map_add q (a : V) ((ψ a : B) : V)
    rw [hqa, hqb, zero_add, zero_add] at hmap
    rw [hmap] at hq0
    exact hq0
  let β : A →ₗ[K] Module.Dual K A :=
  { toFun := fun a =>
    { toFun := fun b => polar q (a : V) ((ψ b : B) : V)
      map_add' := by
        intro b1 b2
        have hsum : ((ψ (b1 + b2) : B) : V) =
            ((ψ b1 : B) : V) + ((ψ b2 : B) : V) := by
          rw [map_add]
          rfl
        rw [hsum, polar_add_right]
      map_smul' := by
        intro c b
        have hsm : ((ψ (c • b) : B) : V) = c • ((ψ b : B) : V) := by
          rw [map_smul]
          rfl
        rw [hsm, polar_smul_right, RingHom.id_apply] }
    map_add' := by
      intro a1 a2
      ext b
      change polar q ((a1 + a2 : A) : V) ((ψ b : B) : V) =
        polar q (a1 : V) ((ψ b : B) : V) + polar q (a2 : V) ((ψ b : B) : V)
      have hsum : (((a1 + a2 : A) : V)) = (a1 : V) + (a2 : V) := rfl
      rw [hsum, polar_add_left]
    map_smul' := by
      intro c a
      ext b
      change polar q ((c • a : A) : V) ((ψ b : B) : V) =
        c • polar q (a : V) ((ψ b : B) : V)
      have hsm : (((c • a : A) : V)) = c • (a : V) := rfl
      rw [hsm, polar_smul_left] }
  have haltβ : ∀ a : A, β a a = 0 := by
    intro a
    exact hpsi_polar a
  obtain ⟨x, hxne, hβx⟩ := alt_three_radical hK hdA β haltβ
  have hψinj : Function.Injective ψ := by
    intro a b hab
    have hdiff : ψ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hc := hgraph (a - b)
    rw [hdiff] at hc
    have hmemC' : ((fC.symm (a - b) : C) : V) ∈ C :=
      (fC.symm (a - b)).property
    rw [hc] at hmemC'
    have hmemC : ((a - b : A) : V) ∈ C := by simpa using hmemC'
    have hmemA : ((a - b : A) : V) ∈ A := (a - b).property
    have hbot : ((a - b : A) : V) ∈ (⊥ : Submodule K V) := by
      rw [← hAC]
      exact Submodule.mem_inf.mpr ⟨hmemA, hmemC⟩
    have hzero : ((a - b : A) : V) = 0 := by simpa using hbot
    exact sub_eq_zero.mp (Subtype.ext hzero)
  have hψsurj : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdB, hdA])).mp hψinj
  have hxperpB : (x : V) ∈ perpSub q B := by
    rw [mem_perp_iff]
    intro y hy
    obtain ⟨b, hb⟩ := hψsurj ⟨y, hy⟩
    have h := congrArg (fun g : Module.Dual K A => g b) hβx
    simp only [LinearMap.zero_apply] at h
    have h' : polar q (x : V) ((ψ b : B) : V) = 0 := h
    rw [hb] at h'
    exact h'
  have hxB : (x : V) ∈ B := by rwa [hBperp] at hxperpB
  have hxbot : (x : V) ∈ (⊥ : Submodule K V) := by
    rw [← hAB]
    exact Submodule.mem_inf.mpr ⟨x.property, hxB⟩
  exact hxne (Subtype.ext (by simpa using hxbot))


end ThreeGeometry


section OrbitPreservation

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Finite K] [Finite V]
variable (q : QuadraticForm K V)

theorem orbitSet_finrank {W W' : Submodule K V} (hW' : W' ∈ orbitSet q W) :
    Module.finrank K W' = Module.finrank K W := by
  obtain ⟨g, rfl⟩ := hW'
  exact LinearEquiv.finrank_map_eq (g.val.val) W

theorem orbitSet_total_singular {W W' : Submodule K V}
    (hW : ∀ x ∈ W, q x = 0) (hW' : W' ∈ orbitSet q W) :
    ∀ x ∈ W', q x = 0 := by
  obtain ⟨g, rfl⟩ := hW'
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  have hq : q ((g.val.val : V →ₗ[K] V) y) = q y :=
    g.val.property y
  rw [hq]
  exact hW y hy

theorem orbitSet_map_mem {W W1 : Submodule K V}
    (h1 : W1 ∈ orbitSet q W) (g : Omega q) :
    W1.map (g.val.val : V →ₗ[K] V) ∈ orbitSet q W := by
  obtain ⟨k, rfl⟩ := h1
  refine ⟨g * k, ?_⟩
  have hcomp : (((g * k : Omega q).val.val : V →ₗ[K] V)) =
      (g.val.val : V →ₗ[K] V).comp (k.val.val : V →ₗ[K] V) := by
    ext x
    rfl
  rw [hcomp]
  exact (Submodule.map_comp (k.val.val : V →ₗ[K] V) (g.val.val : V →ₗ[K] V) W).symm

theorem orbitSet_map_inv_mem {W W1 : Submodule K V}
    (h1 : W1 ∈ orbitSet q W) (g : Omega q) :
    W1.map ((g⁻¹).val.val : V →ₗ[K] V) ∈ orbitSet q W :=
  orbitSet_map_mem q h1 g⁻¹

theorem orbitSet_map_cancel (g : Omega q) (W : Submodule K V) :
    (W.map ((g⁻¹).val.val : V →ₗ[K] V)).map (g.val.val : V →ₗ[K] V) = W := by
  rw [← Submodule.map_comp]
  have hid : (g.val.val : V →ₗ[K] V).comp ((g⁻¹).val.val : V →ₗ[K] V) =
      LinearMap.id := by
    ext x
    exact LinearEquiv.apply_symm_apply (g.val.val) x
  rw [hid, Submodule.map_id]

end OrbitPreservation

theorem exists_three_of_ncard_eq_five {α : Type} {s : Set α} (h : s.ncard = 5) :
    ∃ a b c, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, t4, hat4, hins4, ht4⟩ :=
    Set.eq_insert_of_ncard_eq_succ (s := s) (n := 4) (by omega)
  obtain ⟨b, t3, hbt3, hins3, ht3⟩ :=
    Set.eq_insert_of_ncard_eq_succ (s := t4) (n := 3) (by omega)
  obtain ⟨c, t2, hct2, hins2, ht2⟩ :=
    Set.eq_insert_of_ncard_eq_succ (s := t3) (n := 2) (by omega)
  have hb4 : b ∈ t4 := by rw [← hins3]; exact Set.mem_insert b t3
  have hc3 : c ∈ t3 := by rw [← hins2]; exact Set.mem_insert c t2
  have hc4 : c ∈ t4 := by rw [← hins3]; exact Set.mem_insert_of_mem b hc3
  refine ⟨a, b, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hins4]; exact Set.mem_insert a t4
  · rw [← hins4]; exact Set.mem_insert_of_mem a hb4
  · rw [← hins4]; exact Set.mem_insert_of_mem a hc4
  · intro hab; apply hat4; rw [hab]; exact hb4
  · intro hac; apply hat4; rw [hac]; exact hc4
  · intro hbc; apply hbt3; rw [hbc]; exact hc3

section DimThreePlus

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]

/-- In the binary split six-space every three-dimensional subspace has orbit
cardinality at least 7. -/
theorem dim3_orbit_ge_plus_six {Q : QuadraticForm K E} (hK : Nat.card K = 2)
    (h : Q.Anisotropic) (hs : Module.finrank K E = 0)
    (W : Submodule K (Space K E 3)) (hd : Module.finrank K W = 3) :
    7 ≤ (orbitSet (form Q 3) W).ncard := by
  set q := form Q 3 with hq
  have hnd : Nondeg q := form_nondeg (Q := Q) h hs (by omega) (fun h1 => by omega) 3
  have hV : Module.finrank K (Space K E 3) = 6 := by rw [space_finrank, hs]
  have hsum := sing_add_non_dim_three (q := q) hK W hd
  have hpos := orbitSet_ncard_pos q W
  obtain ⟨w0, hw0ne, hw0q⟩ := exists_singular_finrank_three (q := q) hK W hd
  have hspos : 0 < singCount q W := singCount_pos_of_exists (q := q) hw0ne hw0q
  have h35 : 35 ∣ (orbitSet q W).ncard * singCount q W :=
    plus_sing_dvd (Q := Q) hK h hs hw0q hw0ne W
  by_contra hcon
  by_cases hs6 : singCount q W ≤ 6
  · exact hcon (dim3_orbit_ge_plus_of_lt_seven (by omega) h35 (by omega) hs6)
  have hsing7 : singCount q W = 7 := by omega
  have hnon0 : nonCount q W = 0 := by omega
  have htot : ∀ x ∈ W, q x = 0 := by
    intro x hx
    by_contra hxq
    haveI : Nonempty { y : W // q (y : Space K E 3) ≠ 0 } := ⟨⟨⟨x, hx⟩, hxq⟩⟩
    have hposnc : 0 < nonCount q W := Nat.card_pos
    omega
  have h5 : 5 ∣ (orbitSet q W).ncard := by
    have h35' : 35 ∣ (orbitSet q W).ncard * 7 := by rw [← hsing7]; exact h35
    have h5m : 5 ∣ (orbitSet q W).ncard * 7 := (show 5 ∣ 35 by norm_num).trans h35'
    rcases (by decide : Nat.Prime 5).dvd_mul.mp h5m with hdiv | hdiv
    · exact hdiv
    · norm_num at hdiv
  have horb5 : (orbitSet q W).ncard = 5 := by
    obtain ⟨c, hc⟩ := h5
    have hc1 : c = 1 := by
      have hp := hpos
      have hc' := hcon
      omega
    rw [hc, hc1]
  let P : Space K E 3 → Prop := fun x => q x = 0 ∧ x ≠ 0
  have hP : ∀ g : orth q, ∀ x : Space K E 3, P (g.val x) ↔ P x := by
    intro g x
    change (q (g.val x) = 0 ∧ g.val x ≠ 0) ↔ (q x = 0 ∧ x ≠ 0)
    have hq' : q (g.val x) = q x := g.property x
    have hne : g.val x ≠ 0 ↔ x ≠ 0 := by
      constructor
      · intro h0 hx0; exact h0 (by rw [hx0, map_zero])
      · intro hx0 h0; exact hx0 (g.val.map_eq_zero_iff.mp h0)
    rw [hq', hne]
  have htrans : ∀ x : Space K E 3, P x →
      ∃ g : Omega q, g.val.val (w0 : Space K E 3) = x := by
    rintro x ⟨hxq, hx0⟩
    exact omega_singular_transitive_form (Q := Q) h 2 (by omega) hw0q hw0ne hxq hx0
  have hce := orbit_count_eq q P hP (w0 : Space K E 3) ⟨hw0q, hw0ne⟩ htrans W
  have hvec35 : ( { y : Space K E 3 |
      ∃ g : Omega q, g.val.val (w0 : Space K E 3) = y } ).ncard = 35 :=
    singular_ncard_plus (Q := Q) hK h hs hw0q hw0ne
  have hS : Nat.card { x : W // P (x : Space K E 3) } = 7 := by
    rw [← hsing7]
    rfl
  rw [hvec35, horb5, hS] at hce
  have hF1 : Nat.card { W' : { W' : Submodule K (Space K E 3) // W' ∈ orbitSet q W } //
      (w0 : Space K E 3) ∈ (W'.val : Submodule K (Space K E 3)) } = 1 := by
    omega
  have huniq0 : ∀ W' : Submodule K (Space K E 3), W' ∈ orbitSet q W →
      (w0 : Space K E 3) ∈ W' → W' = W := by
    intro W' hW' hmem
    let F := { W' : { W' : Submodule K (Space K E 3) // W' ∈ orbitSet q W } //
      (w0 : Space K E 3) ∈ (W'.val : Submodule K (Space K E 3)) }
    haveI : Subsingleton F := (Nat.card_eq_one_iff_unique.mp hF1).1
    have h1 : (⟨⟨W', hW'⟩, hmem⟩ : F) =
        (⟨⟨W, orbitSet_mem_self q W⟩, w0.property⟩ : F) := Subsingleton.elim _ _
    exact congrArg (fun a : F => (a.1.1 : Submodule K (Space K E 3))) h1
  have huniq : ∀ v : Space K E 3, q v = 0 → v ≠ 0 →
      ∀ W1 W2 : Submodule K (Space K E 3),
        W1 ∈ orbitSet q W → W2 ∈ orbitSet q W →
        v ∈ W1 → v ∈ W2 → W1 = W2 := by
    intro v hvq hv0 W1 W2 hW1 hW2 hv1 hv2
    obtain ⟨g, hg⟩ := omega_singular_transitive_form (Q := Q) h 2 (by omega)
      hw0q hw0ne hvq hv0
    have hginv : ∀ x : Space K E 3,
        ((g⁻¹).val.val : Space K E 3 →ₗ[K] Space K E 3) (g.val.val x) = x := by
      intro x
      exact LinearEquiv.symm_apply_apply (g.val.val) x
    have hmem1 : (w0 : Space K E 3) ∈
        W1.map ((g⁻¹).val.val : Space K E 3 →ₗ[K] Space K E 3) := by
      rw [Submodule.mem_map]
      refine ⟨v, hv1, ?_⟩
      rw [← hg]
      exact hginv (w0 : Space K E 3)
    have hW1' := orbitSet_map_inv_mem q hW1 g
    have heq1 : W1.map ((g⁻¹).val.val : Space K E 3 →ₗ[K] Space K E 3) = W :=
      huniq0 _ hW1' hmem1
    have hmap1 : W1 = W.map (g.val.val : Space K E 3 →ₗ[K] Space K E 3) := by
      have hcong := congrArg (fun U : Submodule K (Space K E 3) =>
        U.map (g.val.val : Space K E 3 →ₗ[K] Space K E 3)) heq1
      change (W1.map ((g⁻¹).val.val : Space K E 3 →ₗ[K] Space K E 3)).map
        (g.val.val : Space K E 3 →ₗ[K] Space K E 3) =
        W.map (g.val.val : Space K E 3 →ₗ[K] Space K E 3) at hcong
      rw [orbitSet_map_cancel q g W1] at hcong
      exact hcong
    have hmem2 : (w0 : Space K E 3) ∈
        W2.map ((g⁻¹).val.val : Space K E 3 →ₗ[K] Space K E 3) := by
      rw [Submodule.mem_map]
      refine ⟨v, hv2, ?_⟩
      rw [← hg]
      exact hginv (w0 : Space K E 3)
    have hW2' := orbitSet_map_inv_mem q hW2 g
    have heq2 : W2.map ((g⁻¹).val.val : Space K E 3 →ₗ[K] Space K E 3) = W :=
      huniq0 _ hW2' hmem2
    have hmap2 : W2 = W.map (g.val.val : Space K E 3 →ₗ[K] Space K E 3) := by
      have hcong := congrArg (fun U : Submodule K (Space K E 3) =>
        U.map (g.val.val : Space K E 3 →ₗ[K] Space K E 3)) heq2
      change (W2.map ((g⁻¹).val.val : Space K E 3 →ₗ[K] Space K E 3)).map
        (g.val.val : Space K E 3 →ₗ[K] Space K E 3) =
        W.map (g.val.val : Space K E 3 →ₗ[K] Space K E 3) at hcong
      rw [orbitSet_map_cancel q g W2] at hcong
      exact hcong
    exact hmap1.trans hmap2.symm
  obtain ⟨W1, W2, W3, hW1, hW2, hW3, h12, h13, h23⟩ :=
    exists_three_of_ncard_eq_five (s := orbitSet q W) horb5
  have htot1 : ∀ x ∈ W1, q x = 0 := orbitSet_total_singular q htot hW1
  have htot2 : ∀ x ∈ W2, q x = 0 := orbitSet_total_singular q htot hW2
  have htot3 : ∀ x ∈ W3, q x = 0 := orbitSet_total_singular q htot hW3
  have hd1 : Module.finrank K W1 = 3 := by
    rw [orbitSet_finrank (q := q) hW1, hd]
  have hd2 : Module.finrank K W2 = 3 := by
    rw [orbitSet_finrank (q := q) hW2, hd]
  have hd3 : Module.finrank K W3 = 3 := by
    rw [orbitSet_finrank (q := q) hW3, hd]
  have hinf : ∀ X Y : Submodule K (Space K E 3), X ∈ orbitSet q W →
      Y ∈ orbitSet q W → X ≠ Y → X ⊓ Y = ⊥ := by
    intro X Y hX hY hne
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    · exfalso
      exact hne (huniq x (orbitSet_total_singular q htot hX x hx.1) hx0 X Y hX hY hx.1 hx.2)
  exact no_three_disjoint_total_singular q hK hnd hV W1 W2 W3 htot1 htot2 htot3
    hd1 hd2 hd3 (hinf W1 W2 hW1 hW2 h12) (hinf W1 W3 hW1 hW3 h13)
    (hinf W2 W3 hW2 hW3 h23)

end DimThreePlus


section PolarSolvers

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Finite K] [Finite V]
variable (q : QuadraticForm K V)

theorem polar_self_zero_all (hK : Nat.card K = 2) (x : V) : polar q x x = 0 := by
  rw [polar_self, two_nsmul, add_self_eq_zero' hK]

theorem exists_polar_values (hnd : Nondeg q)
    {v : Fin 3 → V} (hl : LinearIndependent K v) (c : Fin 3 → K) :
    ∃ t : V, ∀ i, polar q t (v i) = c i := by
  classical
  let Φ : V →ₗ[K] (Fin 3 → K) :=
    { toFun := fun t i => polar q t (v i)
      map_add' := by
        intro x y
        funext i
        change polar q (x + y) (v i) = polar q x (v i) + polar q y (v i)
        rw [polar_add_left]
      map_smul' := by
        intro a x
        funext i
        change polar q (a • x) (v i) = a * polar q x (v i)
        rw [polar_smul_left, smul_eq_mul] }
  by_contra hcon
  have htop : ¬ LinearMap.range Φ = ⊤ := by
    intro htop
    have hc : c ∈ LinearMap.range Φ := by rw [htop]; exact Submodule.mem_top
    obtain ⟨t, ht⟩ := hc
    exact hcon ⟨t, fun i => congrFun ht i⟩
  have hlt : LinearMap.range Φ < ⊤ := lt_of_le_of_ne le_top htop
  obtain ⟨f, hfne, hle⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range Φ) hlt
  let coeff : Fin 3 → K := fun i => f (fun j => if i = j then (1 : K) else 0)
  let w : V := ∑ i, coeff i • v i
  have hfΦ : ∀ t : V, f (Φ t) = polar q t w := by
    intro t
    rw [LinearMap.pi_apply_eq_sum_univ]
    change (∑ i, polar q t (v i) • f (fun j => if i = j then (1 : K) else 0)) =
      polar q t w
    have hsum1 : (∑ i, polar q t (v i) • f (fun j => if i = j then (1 : K) else 0)) =
        ∑ i, coeff i * polar q t (v i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_eq_mul, mul_comm]
    rw [hsum1]
    have hsum2 : polar q t w = ∑ i, coeff i * polar q t (v i) := by
      change (polarForm q t) w = _
      rw [show w = ∑ i, coeff i • v i from rfl, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, polarForm_apply, smul_eq_mul]
    rw [hsum2]
  have hw_zero : w = 0 := by
    by_contra hwne
    obtain ⟨z, hz⟩ := hnd w hwne
    have hz0 : f (Φ z) = 0 := by
      have hk := hle (LinearMap.mem_range_self Φ z)
      exact LinearMap.mem_ker.mp hk
    have hz1 : f (Φ z) = polar q z w := hfΦ z
    have hz2 : polar q w z = 0 := by
      rw [polar_comm]
      rw [← hz1]
      exact hz0
    exact hz hz2
  apply hfne
  apply LinearMap.ext
  intro y
  rw [LinearMap.pi_apply_eq_sum_univ]
  rw [LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi := (Fintype.linearIndependent_iff.mp hl) coeff hw_zero i
  have hbi : f (fun j => if i = j then (1 : K) else 0) = 0 := hi
  rw [hbi, smul_zero]

theorem exists_axis_t (hK : Nat.card K = 2) (hnd : Nondeg q)
    (hV : Module.finrank K V = 6)
    {p a b : V}
    (hp : q p = 0) (ha : q a = 0) (hb : q b = 0)
    (hpa : polar q p a = 0) (hpb : polar q p b = 0)
    (hab : polar q a b = 1) (hp0 : p ≠ 0) :
    ∃ t : V, q t ≠ 0 ∧ polar q t p = 0 ∧ polar q t b = 0 ∧ polar q t a = 1 := by
  classical
  have hBp : polar q b p = 0 := by rw [polar_comm]; exact hpb
  have hAp : polar q a p = 0 := by rw [polar_comm]; exact hpa
  have hBA : polar q b a = 1 := by rw [polar_comm]; exact hab
  let vv : Fin 3 → V := fun i => if i = 0 then p else if i = 1 then b else a
  have hvv0 : vv 0 = p := by simp [vv]
  have hvv1 : vv 1 = b := by simp [vv]
  have hvv2 : vv 2 = a := by simp [vv]
  have hlin : LinearIndependent K vv := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [hvv0, hvv1, hvv2] at hg
    have hpola := congrArg (fun x : V => polar q x a) hg
    change polar q (g 0 • p + g 1 • b + g 2 • a) a = polar q (0 : V) a at hpola
    rw [polar_zero_left] at hpola
    have hexp1 : polar q (g 0 • p + g 1 • b + g 2 • a) a = g 1 := by
      simp [polar_add_left, polar_smul_left, hpa, hBA, polar_self_zero_all q hK, smul_eq_mul]
    rw [hexp1] at hpola
    have hg1 : g 1 = 0 := hpola
    have hg' : g 0 • p + g 2 • a = 0 := by
      rw [hg1] at hg
      simpa using hg
    have hpolb := congrArg (fun x : V => polar q x b) hg'
    change polar q (g 0 • p + g 2 • a) b = polar q (0 : V) b at hpolb
    rw [polar_zero_left] at hpolb
    have hexp2 : polar q (g 0 • p + g 2 • a) b = g 2 := by
      simp [polar_add_left, polar_smul_left, hpb, hab, polar_self_zero_all q hK, smul_eq_mul]
    rw [hexp2] at hpolb
    have hg2 : g 2 = 0 := hpolb
    have hg'' : g 0 • p = 0 := by
      rw [hg2] at hg'
      simpa using hg'
    have hg0 : g 0 = 0 := by
      rcases smul_eq_zero.mp hg'' with h0 | h0
      · exact h0
      · exact absurd h0 hp0
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  obtain ⟨t0, ht0⟩ := exists_polar_values q hnd hlin (c := fun i => if i = 2 then (1 : K) else 0)
  have ht0p : polar q t0 p = 0 := by
    have := ht0 0; rw [hvv0] at this; simpa using this
  have ht0b : polar q t0 b = 0 := by
    have := ht0 1; rw [hvv1] at this; simpa using this
  have ht0a : polar q t0 a = 1 := by
    have := ht0 2; rw [hvv2] at this; simpa using this
  by_contra hcon
  have hqzero : ∀ t : V, polar q t p = 0 → polar q t b = 0 →
      polar q t a = 1 → q t = 0 := by
    intro t hp' hb' ha'
    by_contra hqne
    exact hcon ⟨t, hqne, hp', hb', ha'⟩
  have hqt0 : q t0 = 0 := hqzero t0 ht0p ht0b ht0a
  let S : Submodule K V := Submodule.span K (Set.range vv)
  have hpS : p ∈ S := Submodule.subset_span ⟨0, hvv0⟩
  have hbS : b ∈ S := Submodule.subset_span ⟨1, hvv1⟩
  have haS : a ∈ S := Submodule.subset_span ⟨2, hvv2⟩
  have hfinS : Module.finrank K S = 3 := by
    rw [show S = Submodule.span K (Set.range vv) from rfl]
    rw [finrank_span_eq_card hlin]
    norm_num
  let W : Submodule K V := perpSub q S
  have hWfin : Module.finrank K W = 3 := by
    change Module.finrank K (perpSub q S) = 3
    have h := finrank_perpSub (q := q) hnd S
    rw [hfinS, hV] at h
    omega
  have hAadd : ∀ w ∈ W,
      polar q (t0 + w) p = 0 ∧ polar q (t0 + w) b = 0 ∧ polar q (t0 + w) a = 1 := by
    intro w hw
    have hwp : polar q w p = 0 := (mem_perp_iff q w S).mp hw p hpS
    have hwb : polar q w b = 0 := (mem_perp_iff q w S).mp hw b hbS
    have hwa : polar q w a = 0 := (mem_perp_iff q w S).mp hw a haS
    refine ⟨?_, ?_, ?_⟩
    · rw [polar_add_left, ht0p, hwp, add_zero]
    · rw [polar_add_left, ht0b, hwb, add_zero]
    · rw [polar_add_left, ht0a, hwa, add_zero]
  have hq_add : ∀ w ∈ W, q (t0 + w) = 0 := by
    intro w hw
    exact hqzero (t0 + w) (hAadd w hw).1 (hAadd w hw).2.1 (hAadd w hw).2.2
  have hWq : ∀ w ∈ W, q w = polar q t0 w := by
    intro w hw
    have h1 := hq_add w hw
    have h2 := QuadraticMap.map_add q t0 w
    rw [hqt0, zero_add] at h2
    have hsum : q w + polar q t0 w = 0 := by rw [← h2]; exact h1
    exact ((eq_neg_of_add_eq_zero_right hsum).trans (neg_eq_self' hK (q w))).symm
  have hWpol : ∀ w1 ∈ W, ∀ w2 ∈ W, polar q w1 w2 = 0 := by
    intro w1 hw1 w2 hw2
    have h1 := hWq w1 hw1
    have h2 := hWq w2 hw2
    have h12 := hWq (w1 + w2) (W.add_mem hw1 hw2)
    have hadd := QuadraticMap.map_add q w1 w2
    have hlin : polar q t0 (w1 + w2) = polar q t0 w1 + polar q t0 w2 := by
      rw [polar_add_right]
    rw [hadd, hlin] at h12
    rw [← h1, ← h2] at h12
    have h12' : (q w1 + q w2) + polar q w1 w2 = (q w1 + q w2) + 0 := by
      rw [add_zero]
      exact h12
    exact add_left_cancel h12'
  have hWle : W ≤ S := by
    intro w hw
    have hperp : w ∈ perpSub q W := by
      rw [mem_perp_iff]
      intro y hy
      exact hWpol w hw y hy
    rwa [perpSub_perp q hnd S] at hperp
  have hWS : W = S := Submodule.eq_of_le_of_finrank_eq hWle (by rw [hWfin, hfinS])
  have haW : a ∈ W := by rw [hWS]; exact haS
  have hbW : b ∈ W := by rw [hWS]; exact hbS
  have hz := hWpol a haW b hbW
  rw [hab] at hz
  exact one_ne_zero hz

theorem exists_omega_pa_to_pb (hK : Nat.card K = 2) (hnd : Nondeg q)
    (hV : Module.finrank K V = 6)
    {p a b : V}
    (hp : q p = 0) (ha : q a = 0) (hb : q b = 0)
    (hpa : polar q p a = 0) (hpb : polar q p b = 0)
    (hab : polar q a b = 1) (hp0 : p ≠ 0) :
    ∃ g : Omega q, g.val.val p = p ∧ g.val.val a = b := by
  obtain ⟨t, htq, htp, htb, hta⟩ :=
    exists_axis_t q hK hnd hV hp ha hb hpa hpb hab hp0
  have hnegb : -b = b := by
    calc -b = (-1 : K) • b := by rw [neg_one_smul]
      _ = (1 : K) • b := by rw [neg_eq_self' hK]
      _ = b := one_smul K b
  have hd_eq : a - b = a + b := by rw [sub_eq_add_neg, hnegb]
  have hq_d : q (a - b) = 1 := by
    rw [hd_eq, QuadraticMap.map_add q a b, ha, hb, zero_add, zero_add, hab]
  have hq_d_ne : q (a - b) ≠ 0 := by rw [hq_d]; exact one_ne_zero
  have hpol_td : polar q t (a - b) = 1 := by
    rw [hd_eq, polar_add_right, hta, htb, add_zero]
  let rd : orth q := reflect q hq_d_ne
  let rt : orth q := reflect q htq
  have hmem : rt * rd ∈ Omega q :=
    reflect_mul_mem_commutator q hK htq hq_d_ne hpol_td
  have hap : polar q a p = 0 := by rw [polar_comm]; exact hpa
  have hbp : polar q b p = 0 := by rw [polar_comm]; exact hpb
  have hrd_p : rd.val p = p := by
    change (reflect q hq_d_ne).val p = p
    rw [reflect_apply_two q hK hq_d_ne p]
    have hpd : polar q (a - b) p = 0 := by
      rw [hd_eq, polar_add_left, hap, hbp, add_zero]
    rw [hpd, zero_smul, add_zero]
  have hrt_p : rt.val p = p := by
    change (reflect q htq).val p = p
    rw [reflect_apply_two q hK htq p, htp, zero_smul, add_zero]
  have hrd_a : rd.val a = b := by
    change (reflect q hq_d_ne).val a = b
    rw [reflect_apply_two q hK hq_d_ne a]
    have hda : polar q (a - b) a = 1 := by
      rw [hd_eq, polar_add_left, polar_self_zero_all q hK a, zero_add, polar_comm]
      exact hab
    rw [hda, one_smul]
    calc a + (a - b) = a + (a + b) := by rw [hd_eq]
      _ = (a + a) + b := by abel
      _ = b := by rw [vec_add_self hK a, zero_add]
  have hrt_b : rt.val b = b := by
    change (reflect q htq).val b = b
    rw [reflect_apply_two q hK htq b, htb, zero_smul, add_zero]
  have hg_p : (rt * rd).val p = p := by
    change rt.val (rd.val p) = p
    rw [hrd_p, hrt_p]
  have hg_a : (rt * rd).val a = b := by
    change rt.val (rd.val a) = b
    rw [hrd_a, hrt_b]
  refine ⟨⟨rt * rd, hmem⟩, ?_, ?_⟩
  · change (rt * rd).val p = p
    exact hg_p
  · change (rt * rd).val a = b
    exact hg_a


end PolarSolvers

section MinusDimTwo

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Finite K] [Finite V]
variable (q : QuadraticForm K V)

/-- Over the two-element field, a vector orthogonal to one vector of a
totally singular plane cannot be orthogonal to the other: there is a
singular vector orthogonal to the first and paired with the second. -/
theorem exists_singular_off_plane (hK : Nat.card K = 2) (hnd : Nondeg q)
    (hV : Module.finrank K V = 6)
    {w u : V} (hw : w ≠ 0) (hwu : u ∉ spanLine (K := K) w)
    (hqw : q w = 0) (hqu : q u = 0) (hpwu : polar q w u = 0) :
    ∃ b : V, q b = 0 ∧ polar q w b = 0 ∧ polar q u b = 1 := by
  have hfin : ∀ v : V, v ≠ 0 →
      Module.finrank K (perpSub q (spanLine (K := K) v)) = 5 := by
    intro v hv
    have h := finrank_perpSub (q := q) hnd (spanLine (K := K) v)
    have h1 : Module.finrank K (spanLine (K := K) v) = 1 :=
      finrank_span_singleton hv
    rw [h1, hV] at h
    omega
  have hzex : ∃ z : V, polar q w z = 0 ∧ polar q u z = 1 := by
    by_contra hcon
    push Not at hcon
    have hsub : perpSub q (spanLine (K := K) w) ≤ perpSub q (spanLine (K := K) u) := by
      intro z hz
      rw [mem_perp_iff] at hz ⊢
      intro y hy
      have hzw : polar q z w = 0 := hz w (Submodule.mem_span_singleton_self w)
      have hwz : polar q w z = 0 := by rw [polar_comm]; exact hzw
      have hzu : polar q u z = 0 := by
        by_contra hne
        exact hcon z hwz (eq_one_of_ne_zero' hK hne)
      have hzu' : polar q z u = 0 := by rw [polar_comm]; exact hzu
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [polar_smul_right, hzu', smul_zero]
    have hu0 : u ≠ 0 := by
      intro h0
      exact hwu (by rw [h0]; exact Submodule.zero_mem _)
    have heq : perpSub q (spanLine (K := K) w) = perpSub q (spanLine (K := K) u) :=
      Submodule.eq_of_le_of_finrank_eq hsub (by rw [hfin w hw, hfin u hu0])
    have hspan : spanLine (K := K) w = spanLine (K := K) u := by
      have h := congrArg (perpSub q) heq
      rw [perpSub_perp q hnd, perpSub_perp q hnd] at h
      exact h
    exact hwu (by rw [hspan]; exact Submodule.mem_span_singleton_self u)
  obtain ⟨z, hzw, hzu⟩ := hzex
  by_cases hqz : q z = 0
  · exact ⟨z, hqz, hzw, hzu⟩
  · have hqz1 : q z = 1 := eq_one_of_ne_zero' hK hqz
    have hpzu : polar q z u = 1 := by rw [polar_comm]; exact hzu
    refine ⟨z + u, ?_, ?_, ?_⟩
    · have hma := QuadraticMap.map_add q z u
      rw [hqz1, hqu, hpzu] at hma
      rw [hma, add_zero]
      exact add_self_eq_zero' hK 1
    · rw [polar_add_right, hzw, hpwu, add_zero]
    · rw [polar_add_right, hzu, polar_self_zero_all q hK u, add_zero]

/-- Arithmetic: minus two-spaces have orbit at least 10, provided the totally
singular case has orbit at least 18. -/
theorem dim2_orbit_ge_ten {n s t : Nat} (hn : 1 ≤ n) (h27 : 27 ∣ n * s)
    (h36 : 36 ∣ n * t) (hst : s + t = 3) (h3 : s = 3 → 18 ≤ n) : 10 ≤ n := by
  by_cases hs3 : s = 3
  · exact le_trans (by decide : 10 ≤ 18) (h3 hs3)
  · by_contra hcon
    have hnu : n ≤ 9 := by omega
    have hsu : s ≤ 2 := by omega
    have htu : t ≤ 3 := by omega
    interval_cases n <;> interval_cases s
    all_goals
      first
      | (obtain ⟨k, hk⟩ := h27; omega)
      | (obtain ⟨k, hk⟩ := h36; interval_cases t <;> omega)

end MinusDimTwo


section SixProductBounds

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]

/-- In the binary minus six-space every two-dimensional subspace has orbit
cardinality at least 10. -/
theorem dim2_orbit_ge_ten_six {Q : QuadraticForm K E} (hK : Nat.card K = 2)
    (h : Q.Anisotropic) (hs : Module.finrank K E = 2)
    (W : Submodule K (Space K E 2)) (hd : Module.finrank K W = 2) :
    10 ≤ (orbitSet (form Q 2) W).ncard := by
  set q := form Q 2 with hq
  have hnd : Nondeg q := form_nondeg (Q := Q) h hs (by omega) (fun h1 => by omega) 2
  have hV : Module.finrank K (Space K E 2) = 6 := by
    rw [space_finrank, hs]
  have hsum := sing_add_non_dim_two (q := q) hK W hd
  have hpos := orbitSet_ncard_pos q W
  have hn : 1 ≤ (orbitSet q W).ncard := by have := hpos; omega
  have h27 : 27 ∣ (orbitSet q W).ncard * singCount q W := by
    by_cases hs0 : singCount q W = 0
    · rw [hs0, mul_zero]
      exact dvd_zero 27
    · obtain ⟨w, hw0, hwq⟩ :=
        exists_singular_of_singCount_pos (q := q) (Nat.pos_of_ne_zero hs0)
      exact minus_sing_dvd (Q := Q) hK h hs hwq hw0 W
  have h36 : 36 ∣ (orbitSet q W).ncard * nonCount q W := by
    by_cases ht0 : nonCount q W = 0
    · rw [ht0, mul_zero]
      exact dvd_zero 36
    · obtain ⟨w, hwq⟩ :=
        exists_nonsingular_of_nonCount_pos (q := q) (Nat.pos_of_ne_zero ht0)
      exact minus_non_dvd (Q := Q) hK h hs hwq W
  refine dim2_orbit_ge_ten hn h27 h36 hsum ?_
  intro hs3
  have htot : ∀ y ∈ W, q y = 0 := by
    intro y hy
    by_cases hyq : q y = 0
    · exact hyq
    · haveI : Nonempty { x : W // q (x : Space K E 2) ≠ 0 } := ⟨⟨⟨y, hy⟩, hyq⟩⟩
      have hpn : 0 < nonCount q W := Nat.card_pos
      have hs0 : nonCount q W = 0 := by omega
      omega
  have hWne : W ≠ ⊥ := by
    intro hbot
    have h0 := hd
    rw [hbot, finrank_bot] at h0
    omega
  obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hWne
  have hnotle : ¬ W ≤ spanLine (K := K) w := by
    intro hle
    have h1 : Module.finrank K W ≤ Module.finrank K (spanLine (K := K) w) :=
      Submodule.finrank_mono hle
    have hsp : Module.finrank K (spanLine (K := K) w) = 1 :=
      finrank_span_singleton hw0
    rw [hsp] at h1
    omega
  obtain ⟨u, huW, huspan⟩ := SetLike.not_le_iff_exists.mp hnotle
  have hqw : q w = 0 := htot w hwW
  have hqu : q u = 0 := htot u huW
  have hpwu : polar q w u = 0 := by
    have h0 := htot (w + u) (W.add_mem hwW huW)
    have hma := QuadraticMap.map_add q w u
    rw [hqw, hqu, zero_add, zero_add] at hma
    rw [hma] at h0
    exact h0
  obtain ⟨b, hbq, hbw, hbu⟩ :=
    exists_singular_off_plane q hK hnd hV hw0 huspan hqw hqu hpwu
  obtain ⟨g, hgw, hgu⟩ :=
    exists_omega_pa_to_pb q hK hnd hV hqw hqu hbq hpwu hbw hbu hw0
  let P : Space K E 2 → Prop := fun x => q x = 0 ∧ x ≠ 0
  have hP : ∀ g : orth q, ∀ x : Space K E 2, P (g.val x) ↔ P x := by
    intro g x
    change (q (g.val x) = 0 ∧ g.val x ≠ 0) ↔ (q x = 0 ∧ x ≠ 0)
    have hq' : q (g.val x) = q x := g.property x
    have hne : g.val x ≠ 0 ↔ x ≠ 0 := by
      constructor
      · intro h0 hx0
        exact h0 (by rw [hx0, map_zero])
      · intro hx0 h0
        exact hx0 (g.val.map_eq_zero_iff.mp h0)
    rw [hq', hne]
  have htrans : ∀ x : Space K E 2, P x →
      ∃ g : Omega q, g.val.val w = x := by
    rintro x ⟨hxq, hx0⟩
    exact omega_singular_transitive_form (Q := Q) h 1 (by omega) hqw hw0 hxq hx0
  have hce := orbit_count_eq q P hP w ⟨hqw, hw0⟩ htrans W
  have hvec27 : ( { y : Space K E 2 | ∃ g : Omega q, g.val.val w = y } ).ncard = 27 :=
    singular_ncard_minus (Q := Q) hK h hs hqw hw0
  have hS : Nat.card { x : W // P (x : Space K E 2) } = 3 := by
    rw [← hs3]
    rfl
  rw [hvec27, hS] at hce
  let W' : Submodule K (Space K E 2) := W.map (g.val.val : Space K E 2 →ₗ[K] Space K E 2)
  have hW'mem : W' ∈ orbitSet q W := ⟨g, rfl⟩
  have hwW' : w ∈ W' := by
    rw [Submodule.mem_map]
    exact ⟨w, hwW, hgw⟩
  have hbW' : b ∈ W' := by
    rw [Submodule.mem_map]
    exact ⟨u, huW, hgu⟩
  have hbW : b ∉ W := by
    intro hbW
    have h0 := htot (b + u) (W.add_mem hbW huW)
    have hma := QuadraticMap.map_add q b u
    rw [hbq, hqu, zero_add, zero_add] at hma
    rw [hma] at h0
    rw [polar_comm] at h0
    rw [h0] at hbu
    exact zero_ne_one hbu
  have hne : W' ≠ W := by
    intro heq
    rw [heq] at hbW'
    exact hbW hbW'
  let F := { W' : { W' : Submodule K (Space K E 2) // W' ∈ orbitSet q W } //
      w ∈ (W'.val : Submodule K (Space K E 2)) }
  let a0 : F := ⟨⟨W, orbitSet_mem_self q W⟩, hwW⟩
  let a1 : F := ⟨⟨W', hW'mem⟩, hwW'⟩
  have h01 : a0 ≠ a1 := by
    intro heq
    have hWW' : W = W' := congrArg (fun a : F => (a.1.1 : Submodule K (Space K E 2))) heq
    exact hne hWW'.symm
  have h2 : 2 ≤ Nat.card F := by
    have hset : ({a0, a1} : Set F).ncard = 2 := by
      rw [Set.ncard_eq_two]
      exact ⟨a0, a1, h01, rfl⟩
    have hle := Set.ncard_le_ncard (s := ({a0, a1} : Set F)) (t := Set.univ)
      (Set.subset_univ _)
    rw [hset, Set.ncard_univ] at hle
    exact hle
  change 27 * Nat.card F = (orbitSet q W).ncard * 3 at hce
  omega

/-- Product bound for the binary split six-space: every nonzero proper
subspace has orbit cardinality times `2^(6 - dim)` at least 51. -/
theorem plus_six_product_bound {Q : QuadraticForm K E} (hK : Nat.card K = 2)
    (h : Q.Anisotropic) (hs : Module.finrank K E = 0)
    (W : Submodule K (Space K E 3)) (hW0 : W ≠ ⊥) (hWt : W ≠ ⊤) :
    51 ≤ (orbitSet (form Q 3) W).ncard * 2 ^ (6 - Module.finrank K W) := by
  set q := form Q 3 with hq
  have hV : Module.finrank K (Space K E 3) = 6 := by
    rw [space_finrank, hs]
  have hnd : Nondeg q := form_nondeg (Q := Q) h hs (by omega) (fun h1 => by omega) 3
  set n := Module.finrank K W with hn
  have hn1 : 1 ≤ n := by
    by_contra hcon
    have hfr : Module.finrank K W = 0 := by omega
    haveI : Subsingleton W := (Module.finrank_zero_iff (R := K) (M := W)).mp hfr
    apply hW0
    rw [eq_bot_iff]
    intro x hx
    have hz : (⟨x, hx⟩ : W) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val hz
  have hn5 : n ≤ 5 := by
    have hlt : Module.finrank K W < Module.finrank K (Space K E 3) := Submodule.finrank_lt hWt
    omega
  interval_cases n
  · obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hW0
    have hspan : W = spanLine (K := K) v := by
      have hle : spanLine (K := K) v ≤ W := by
        change Submodule.span K ({v} : Set (Space K E 3)) ≤ W
        rw [Submodule.span_singleton_le_iff_mem]
        exact hvW
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      have hsp : Module.finrank K (spanLine (K := K) v) = 1 :=
        finrank_span_singleton hv0
      rw [hsp]
      omega
    have hcard := line_orbit_ncard (q := q) hK hv0
    rw [← hspan] at hcard
    have hset : (orbitSet q W).ncard = ( { W' : Submodule K (Space K E 3) |
        ∃ g : Omega q, W' = W.map (g.val.val : Space K E 3 →ₗ[K] Space K E 3) } ).ncard := rfl
    by_cases hsing : q v = 0
    · have h35 : ( { y : Space K E 3 | ∃ g : Omega q, g.val.val v = y } ).ncard = 35 :=
        singular_ncard_plus (Q := Q) hK h hs hsing hv0
      rw [hset, hcard, h35]
      norm_num
    · have h28 : ( { y : Space K E 3 | ∃ g : Omega q, g.val.val v = y } ).ncard = 28 :=
        nonsingular_ncard_plus (Q := Q) hK h hs hsing
      rw [hset, hcard, h28]
      norm_num
  · have h28 : 28 ≤ (orbitSet q W).ncard :=
      dim2_orbit_ge_plus_six (Q := Q) hK h hs W (by omega)
    have hp : 2 ^ (6 - 2) = 16 := by norm_num
    rw [hp]
    omega
  · have h7 : 7 ≤ (orbitSet q W).ncard :=
      dim3_orbit_ge_plus_six (Q := Q) hK h hs W (by omega)
    have hp : 2 ^ (6 - 3) = 8 := by norm_num
    rw [hp]
    omega
  · have hfr : Module.finrank K (perpSub q W) = 2 := by
      have hh := finrank_perpSub (q := q) hnd W
      omega
    have horb : (orbitSet q W).ncard = (orbitSet q (perpSub q W)).ncard :=
      perpSub_orbit_ncard q hnd W
    have h28 : 28 ≤ (orbitSet q (perpSub q W)).ncard :=
      dim2_orbit_ge_plus_six (Q := Q) hK h hs (perpSub q W) hfr
    rw [horb]
    have hp : 2 ^ (6 - 4) = 4 := by norm_num
    rw [hp]
    omega
  · have hh := hyperplane_orbit_ncard_ge_plus (Q := Q) hK h hs W (by omega)
    have hp : 2 ^ (6 - 5) = 2 := by norm_num
    rw [hp]
    exact hh

/-- Product bound for the binary minus six-space: every nonzero proper
subspace has orbit cardinality times `2^(6 - dim)` at least 37. -/
theorem minus_six_product_bound {Q : QuadraticForm K E} (hK : Nat.card K = 2)
    (h : Q.Anisotropic) (hs : Module.finrank K E = 2)
    (W : Submodule K (Space K E 2)) (hW0 : W ≠ ⊥) (hWt : W ≠ ⊤) :
    37 ≤ (orbitSet (form Q 2) W).ncard * 2 ^ (6 - Module.finrank K W) := by
  set q := form Q 2 with hq
  have hV : Module.finrank K (Space K E 2) = 6 := by
    rw [space_finrank, hs]
  have hnd : Nondeg q := form_nondeg (Q := Q) h hs (by omega) (fun h1 => by omega) 2
  set n := Module.finrank K W with hn
  have hn1 : 1 ≤ n := by
    by_contra hcon
    have hfr : Module.finrank K W = 0 := by omega
    haveI : Subsingleton W := (Module.finrank_zero_iff (R := K) (M := W)).mp hfr
    apply hW0
    rw [eq_bot_iff]
    intro x hx
    have hz : (⟨x, hx⟩ : W) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val hz
  have hn5 : n ≤ 5 := by
    have hlt : Module.finrank K W < Module.finrank K (Space K E 2) := Submodule.finrank_lt hWt
    omega
  interval_cases n
  · obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hW0
    have hspan : W = spanLine (K := K) v := by
      have hle : spanLine (K := K) v ≤ W := by
        change Submodule.span K ({v} : Set (Space K E 2)) ≤ W
        rw [Submodule.span_singleton_le_iff_mem]
        exact hvW
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      have hsp : Module.finrank K (spanLine (K := K) v) = 1 :=
        finrank_span_singleton hv0
      rw [hsp]
      omega
    have hcard := line_orbit_ncard (q := q) hK hv0
    rw [← hspan] at hcard
    have hset : (orbitSet q W).ncard = ( { W' : Submodule K (Space K E 2) |
        ∃ g : Omega q, W' = W.map (g.val.val : Space K E 2 →ₗ[K] Space K E 2) } ).ncard := rfl
    by_cases hsing : q v = 0
    · have h27 : ( { y : Space K E 2 | ∃ g : Omega q, g.val.val v = y } ).ncard = 27 :=
        singular_ncard_minus (Q := Q) hK h hs hsing hv0
      rw [hset, hcard, h27]
      norm_num
    · have h36 : ( { y : Space K E 2 | ∃ g : Omega q, g.val.val v = y } ).ncard = 36 :=
        nonsingular_ncard_minus (Q := Q) hK h hs hsing
      rw [hset, hcard, h36]
      norm_num
  · have h10 : 10 ≤ (orbitSet q W).ncard :=
      dim2_orbit_ge_ten_six (Q := Q) hK h hs W (by omega)
    have hp : 2 ^ (6 - 2) = 16 := by norm_num
    rw [hp]
    omega
  · have h9 : 9 ≤ (orbitSet q W).ncard :=
      dim3_orbit_ge_minus_six (Q := Q) hK h hs W (by omega)
    have hp : 2 ^ (6 - 3) = 8 := by norm_num
    rw [hp]
    omega
  · have hfr : Module.finrank K (perpSub q W) = 2 := by
      have hh := finrank_perpSub (q := q) hnd W
      omega
    have horb : (orbitSet q W).ncard = (orbitSet q (perpSub q W)).ncard :=
      perpSub_orbit_ncard q hnd W
    have h10 : 10 ≤ (orbitSet q (perpSub q W)).ncard :=
      dim2_orbit_ge_ten_six (Q := Q) hK h hs (perpSub q W) hfr
    rw [horb]
    have hp : 2 ^ (6 - 4) = 4 := by norm_num
    rw [hp]
    omega
  · have hh := hyperplane_orbit_ncard_ge_minus (Q := Q) hK h hs W (by omega)
    have hp : 2 ^ (6 - 5) = 2 := by norm_num
    rw [hp]
    exact hh

end SixProductBounds

#print axioms exists_singular_off_plane
#print axioms dim2_orbit_ge_ten
#print axioms dim2_orbit_ge_ten_six
#print axioms plus_six_product_bound
#print axioms minus_six_product_bound


#print axioms line_orbit_ncard
#print axioms finrank_perpSub
#print axioms perpSub_orbit_ncard
#print axioms orbitSet
#print axioms singCount
#print axioms nonCount
#print axioms singCount_add_nonCount
#print axioms orbit_count_eq
#print axioms orbit_dvd_of_count
#print axioms plus_sing_dvd
#print axioms plus_non_dvd
#print axioms minus_sing_dvd
#print axioms minus_non_dvd
#print axioms exists_singular_finrank_three
#print axioms natCard_subspace
#print axioms natCard_subspace_two
#print axioms orbitSet_mem_self
#print axioms orbitSet_ncard_pos
#print axioms dim2_orbit_ge_plus
#print axioms dim2_orbit_ge_minus
#print axioms dim3_orbit_ge_minus
#print axioms dim3_orbit_ge_plus_of_lt_seven
#print axioms sing_add_non_dim_two
#print axioms sing_add_non_dim_three
#print axioms exists_singular_of_singCount_pos
#print axioms exists_nonsingular_of_nonCount_pos
#print axioms singCount_pos_of_exists
#print axioms dim2_orbit_ge_plus_six
#print axioms dim2_orbit_ge_minus_six
#print axioms dim3_orbit_ge_minus_six
#print axioms alt_three_radical
#print axioms perpSub_eq_self_of_total
#print axioms no_three_disjoint_total_singular
#print axioms orbitSet_finrank
#print axioms orbitSet_total_singular
#print axioms orbitSet_map_mem
#print axioms orbitSet_map_inv_mem
#print axioms orbitSet_map_cancel
#print axioms exists_three_of_ncard_eq_five
#print axioms dim3_orbit_ge_plus_six
#print axioms polar_self_zero_all
#print axioms exists_polar_values
#print axioms exists_axis_t
#print axioms exists_omega_pa_to_pb
#print axioms perpSub
#print axioms mem_perp_iff
#print axioms perpSub_map
#print axioms spanLine
#print axioms spanLine_map
#print axioms spanLine_eq_iff
#print axioms perpSub_spanLine_eq_of_hyperplane
#print axioms hyperplane_orbit_ncard
#print axioms hyperplane_orbit_ncard_ge_plus
#print axioms hyperplane_orbit_ncard_ge_minus
#print axioms perpSub_perp
#print axioms space_finrank
#print axioms form_nondeg
#print axioms omega_nonsingular_transitive
#print axioms omega_nonsingular_transitive_form
#print axioms omega_nonsingular_ncard
#print axioms nonsingular_ncard_plus
#print axioms nonsingular_ncard_minus
#print axioms exists_singular_form
#print axioms omega_singular_transitive_form
#print axioms omega_singular_ncard
#print axioms singular_ncard_plus
#print axioms singular_ncard_minus

end
end HS.AlmostSimple.Quadratic
