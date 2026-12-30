module

public import Witness.QuadSplitEvenRank
public import Witness.QuadSplitOrbitSep

set_option backward.privateInPublic true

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

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E] [CharP K 2]

abbrev V4 (K E : Type) := Space K E 4

lemma space_finrank_eight (hfin : Module.finrank K E = 0) :
    Module.finrank K (V4 K E) = 8 := by
  rw [space_finrank, hfin]

lemma v_add_self_eq_zero {V : Type} [AddCommGroup V] [Module K V]
    (v : V) : v + v = 0 := by
  rw [← one_smul K v, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]

lemma v_add_eq_zero_iff {V : Type} [AddCommGroup V] [Module K V]
    (a b : V) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have hneg : -b = b := by
      rw [← neg_one_smul K b]
      have h1 : (-1 : K) = 1 := by simpa using CharTwo.neg_eq (R := K) 1
      rw [h1, one_smul]
    calc a = -b := eq_neg_of_add_eq_zero_left h
      _ = b := hneg
  · intro h
    rw [h]
    exact v_add_self_eq_zero (K := K) b

lemma perpSub_sup3_eq_triple (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (hnd : Nondeg (form Q 4))
    {U1 U2 U3 : Submodule K (V4 K E)}
    (hU1q : ∀ x ∈ U1, form Q 4 x = 0)
    (hU2q : ∀ x ∈ U2, form Q 4 x = 0)
    (hU3q : ∀ x ∈ U3, form Q 4 x = 0)
    (hU1d : Module.finrank K U1 = 4)
    (hU2d : Module.finrank K U2 = 4)
    (hU3d : Module.finrank K U3 = 4) :
    perpSub (form Q 4) (U1 ⊔ U2 ⊔ U3) = (U1 ⊓ U2) ⊓ U3 := by
  have hV := space_finrank_eight (K := K) (E := E) hfin
  have h1 : perpSub (form Q 4) U1 = U1 :=
    perpSub_eq_self_of_total (form Q 4) hnd U1 hU1q (by rw [hU1d, hV])
  have h2 : perpSub (form Q 4) U2 = U2 :=
    perpSub_eq_self_of_total (form Q 4) hnd U2 hU2q (by rw [hU2d, hV])
  have h3 : perpSub (form Q 4) U3 = U3 :=
    perpSub_eq_self_of_total (form Q 4) hnd U3 hU3q (by rw [hU3d, hV])
  ext x
  constructor
  · intro hx
    have hx1 : x ∈ perpSub (form Q 4) U1 := by
      rw [mem_perp_iff]
      intro y hy
      exact (mem_perp_iff (form Q 4) x (U1 ⊔ U2 ⊔ U3)).mp hx y
        (Submodule.mem_sup_left (Submodule.mem_sup_left hy))
    have hx2 : x ∈ perpSub (form Q 4) U2 := by
      rw [mem_perp_iff]
      intro y hy
      exact (mem_perp_iff (form Q 4) x (U1 ⊔ U2 ⊔ U3)).mp hx y
        (Submodule.mem_sup_left (Submodule.mem_sup_right hy))
    have hx3 : x ∈ perpSub (form Q 4) U3 := by
      rw [mem_perp_iff]
      intro y hy
      exact (mem_perp_iff (form Q 4) x (U1 ⊔ U2 ⊔ U3)).mp hx y
        (Submodule.mem_sup_right hy)
    rw [h1] at hx1
    rw [h2] at hx2
    rw [h3] at hx3
    exact ⟨⟨hx1, hx2⟩, hx3⟩
  · intro hx
    obtain ⟨hx12, hx3⟩ := hx
    obtain ⟨hx1, hx2⟩ := hx12
    rw [mem_perp_iff]
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Submodule.mem_sup.mp ha
    have hpa1 : polar (form Q 4) x a1 = 0 := by
      rw [← h1] at hx1
      exact (mem_perp_iff (form Q 4) x U1).mp hx1 a1 ha1
    have hpa2 : polar (form Q 4) x a2 = 0 := by
      rw [← h2] at hx2
      exact (mem_perp_iff (form Q 4) x U2).mp hx2 a2 ha2
    have hpb : polar (form Q 4) x b = 0 := by
      rw [← h3] at hx3
      exact (mem_perp_iff (form Q 4) x U3).mp hx3 b hb
    rw [polar_add_right, polar_add_right, hpa1, hpa2, hpb]
    simp

lemma perpSub_sup2_eq_inf (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (hnd : Nondeg (form Q 4))
    {U1 U2 : Submodule K (V4 K E)}
    (hU1q : ∀ x ∈ U1, form Q 4 x = 0)
    (hU2q : ∀ x ∈ U2, form Q 4 x = 0)
    (hU1d : Module.finrank K U1 = 4)
    (hU2d : Module.finrank K U2 = 4) :
    perpSub (form Q 4) (U1 ⊔ U2) = U1 ⊓ U2 := by
  have hV := space_finrank_eight (K := K) (E := E) hfin
  have h1 : perpSub (form Q 4) U1 = U1 :=
    perpSub_eq_self_of_total (form Q 4) hnd U1 hU1q (by rw [hU1d, hV])
  have h2 : perpSub (form Q 4) U2 = U2 :=
    perpSub_eq_self_of_total (form Q 4) hnd U2 hU2q (by rw [hU2d, hV])
  ext x
  constructor
  · intro hx
    have hx1 : x ∈ perpSub (form Q 4) U1 := by
      rw [mem_perp_iff]
      intro y hy
      exact (mem_perp_iff (form Q 4) x (U1 ⊔ U2)).mp hx y (Submodule.mem_sup_left hy)
    have hx2 : x ∈ perpSub (form Q 4) U2 := by
      rw [mem_perp_iff]
      intro y hy
      exact (mem_perp_iff (form Q 4) x (U1 ⊔ U2)).mp hx y (Submodule.mem_sup_right hy)
    rw [h1] at hx1
    rw [h2] at hx2
    exact ⟨hx1, hx2⟩
  · intro hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [mem_perp_iff]
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    have hpa : polar (form Q 4) x a = 0 := by
      rw [← h1] at hx1
      exact (mem_perp_iff (form Q 4) x U1).mp hx1 a ha
    have hpb : polar (form Q 4) x b = 0 := by
      rw [← h2] at hx2
      exact (mem_perp_iff (form Q 4) x U2).mp hx2 b hb
    rw [polar_add_right, hpa, hpb]
    simp

lemma finrank_sup3_add_triple (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (hnd : Nondeg (form Q 4))
    {U1 U2 U3 : Submodule K (V4 K E)}
    (hU1q : ∀ x ∈ U1, form Q 4 x = 0)
    (hU2q : ∀ x ∈ U2, form Q 4 x = 0)
    (hU3q : ∀ x ∈ U3, form Q 4 x = 0)
    (hU1d : Module.finrank K U1 = 4)
    (hU2d : Module.finrank K U2 = 4)
    (hU3d : Module.finrank K U3 = 4) :
    Module.finrank K (U1 ⊔ U2 ⊔ U3 : Submodule K (V4 K E)) +
      Module.finrank K ((U1 ⊓ U2) ⊓ U3 : Submodule K (V4 K E)) = 8 := by
  have hV := space_finrank_eight (K := K) (E := E) hfin
  have hperp := perpSub_sup3_eq_triple Q hfin hnd hU1q hU2q hU3q hU1d hU2d hU3d
  have horth := LinearMap.BilinForm.finrank_orthogonal
    (polarForm_nondegenerate (form Q 4) hnd) (U1 ⊔ U2 ⊔ U3)
  change Module.finrank K (perpSub (form Q 4) (U1 ⊔ U2 ⊔ U3)) =
    Module.finrank K (Space K E 4) -
      Module.finrank K (U1 ⊔ U2 ⊔ U3 : Submodule K (V4 K E)) at horth
  rw [hperp, hV] at horth
  have hle : Module.finrank K (U1 ⊔ U2 ⊔ U3 : Submodule K (V4 K E)) ≤ 8 := by
    rw [← hV]
    exact Submodule.finrank_le _
  rw [horth]
  exact Nat.add_sub_of_le hle

lemma finrank_sup2_add_inf (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (hnd : Nondeg (form Q 4))
    {U1 U2 : Submodule K (V4 K E)}
    (hU1q : ∀ x ∈ U1, form Q 4 x = 0)
    (hU2q : ∀ x ∈ U2, form Q 4 x = 0)
    (hU1d : Module.finrank K U1 = 4)
    (hU2d : Module.finrank K U2 = 4) :
    Module.finrank K (U1 ⊔ U2 : Submodule K (V4 K E)) +
      Module.finrank K (U1 ⊓ U2 : Submodule K (V4 K E)) = 8 := by
  have hV := space_finrank_eight (K := K) (E := E) hfin
  have hperp := perpSub_sup2_eq_inf Q hfin hnd hU1q hU2q hU1d hU2d
  have horth := LinearMap.BilinForm.finrank_orthogonal
    (polarForm_nondegenerate (form Q 4) hnd) (U1 ⊔ U2)
  change Module.finrank K (perpSub (form Q 4) (U1 ⊔ U2)) =
    Module.finrank K (Space K E 4) -
      Module.finrank K (U1 ⊔ U2 : Submodule K (V4 K E)) at horth
  rw [hperp, hV] at horth
  have hle : Module.finrank K (U1 ⊔ U2 : Submodule K (V4 K E)) ≤ 8 := by
    rw [← hV]
    exact Submodule.finrank_le _
  rw [horth]
  exact Nat.add_sub_of_le hle

def pairSum (U1 U2 : Submodule K (V4 K E)) : U1 × U2 →ₗ[K] V4 K E :=
  U1.subtype.comp (LinearMap.fst K U1 U2) + U2.subtype.comp (LinearMap.snd K U1 U2)

lemma pairSum_apply (U1 U2 : Submodule K (V4 K E)) (a : U1) (b : U2) :
    pairSum U1 U2 (a, b) = (a : V4 K E) + (b : V4 K E) := rfl

def tripleKernel (U1 U2 U3 : Submodule K (V4 K E)) :
    Submodule K (U1 × U2) :=
  LinearMap.ker (U3.mkQ.comp (pairSum U1 U2))

lemma finrank_tripleKernel (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (hnd : Nondeg (form Q 4))
    {U1 U2 U3 : Submodule K (V4 K E)}
    (hU1q : ∀ x ∈ U1, form Q 4 x = 0)
    (hU2q : ∀ x ∈ U2, form Q 4 x = 0)
    (hU3q : ∀ x ∈ U3, form Q 4 x = 0)
    (hU1d : Module.finrank K U1 = 4)
    (hU2d : Module.finrank K U2 = 4)
    (hU3d : Module.finrank K U3 = 4) :
    Module.finrank K (tripleKernel U1 U2 U3) =
      4 + Module.finrank K ((U1 ⊓ U2) ⊓ U3 : Submodule K (V4 K E)) := by
  haveI : Module.Finite K (V4 K E) := Module.Finite.of_finite
  let S : Submodule K (V4 K E) := U1 ⊔ U2
  let p : U1 × U2 →ₗ[K] (V4 K E) ⧸ U3 := U3.mkQ.comp (pairSum U1 U2)
  let g : S →ₗ[K] (V4 K E) ⧸ U3 := U3.mkQ.comp S.subtype
  have hrange_p : LinearMap.range p = S.map U3.mkQ := by
    apply le_antisymm
    · rintro z ⟨a, rfl⟩
      exact Submodule.mem_map.mpr ⟨(a.1 : V4 K E) + (a.2 : V4 K E),
        Submodule.mem_sup.mpr ⟨a.1, a.1.property, a.2, a.2.property, rfl⟩, rfl⟩
    · rintro z ⟨x, hx, rfl⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  have hrange_g : LinearMap.range g = S.map U3.mkQ := by
    apply le_antisymm
    · rintro z ⟨s, rfl⟩
      exact Submodule.mem_map.mpr ⟨(s : V4 K E), s.property, rfl⟩
    · rintro z ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hker_g_fin : Module.finrank K (LinearMap.ker g) =
      Module.finrank K (S ⊓ U3 : Submodule K (V4 K E)) := by
    have himg : (LinearMap.ker g).map S.subtype =
        (S ⊓ U3 : Submodule K (V4 K E)) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y.property, ?_⟩
        have hy0 : g y = 0 := by simpa using hy
        change Submodule.Quotient.mk (p := U3) (y : V4 K E) = 0 at hy0
        exact (Submodule.Quotient.mk_eq_zero (p := U3) (x := (y : V4 K E))).mp hy0
      · rintro ⟨hyS, hyU3⟩
        refine ⟨⟨x, hyS⟩, ?_, rfl⟩
        show g ⟨x, hyS⟩ = 0
        change Submodule.Quotient.mk (p := U3) x = 0
        exact (Submodule.Quotient.mk_eq_zero (p := U3) (x := x)).mpr hyU3
    rw [← himg, Submodule.finrank_map_subtype_eq]
  have hSfin := finrank_sup2_add_inf Q hfin hnd hU1q hU2q hU1d hU2d
  have hS3fin := finrank_sup3_add_triple Q hfin hnd hU1q hU2q hU3q hU1d hU2d hU3d
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq S U3
  have hrng := LinearMap.finrank_range_add_finrank_ker g
  have hrnp := LinearMap.finrank_range_add_finrank_ker p
  have hprod : Module.finrank K (U1 × U2) = 8 := by
    rw [Module.finrank_prod, hU1d, hU2d]
  have hrange_eq : Module.finrank K (LinearMap.range p) =
      Module.finrank K (LinearMap.range g) := by
    rw [hrange_p, hrange_g]
  have hSdef : Module.finrank K S = Module.finrank K (U1 ⊔ U2 : Submodule K (V4 K E)) := rfl
  have hsupS3 : S ⊔ U3 = (U1 ⊔ U2 ⊔ U3 : Submodule K (V4 K E)) := rfl
  rw [hSdef] at hrng
  rw [hSdef] at hmod
  rw [hrange_eq, hprod] at hrnp
  have hpker : LinearMap.ker p = tripleKernel U1 U2 U3 := rfl
  rw [hpker] at hrnp
  rw [hker_g_fin] at hrng
  rw [hsupS3] at hmod
  omega

lemma polar_zero_of_total {V : Type} [AddCommGroup V] [Module K V]
    (q : QuadraticForm K V) {U : Submodule K V} (hU : ∀ x ∈ U, q x = 0)
    {x y : V} (hx : x ∈ U) (hy : y ∈ U) : polar q x y = 0 := by
  have h := QuadraticMap.map_add q x y
  rw [hU x hx, hU y hy, zero_add, zero_add, hU (x + y) (U.add_mem hx hy)] at h
  simpa using h.symm

lemma perpSub_sup_eq_inf (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (hnd : Nondeg (form Q 4))
    (A B : Submodule K (V4 K E)) :
    perpSub (form Q 4) (A ⊔ B) = perpSub (form Q 4) A ⊓ perpSub (form Q 4) B := by
  ext x
  constructor
  · intro hx
    rw [mem_perp_iff] at hx
    constructor
    · exact (mem_perp_iff (form Q 4) x A).mpr (fun y hy =>
        hx y (Submodule.mem_sup_left hy))
    · exact (mem_perp_iff (form Q 4) x B).mpr (fun y hy =>
        hx y (Submodule.mem_sup_right hy))
  · intro hx
    obtain ⟨hx1, hx2⟩ := hx
    have hx1' : ∀ y ∈ A, polar (form Q 4) x y = 0 :=
      (mem_perp_iff (form Q 4) x A).mp hx1
    have hx2' : ∀ y ∈ B, polar (form Q 4) x y = 0 :=
      (mem_perp_iff (form Q 4) x B).mp hx2
    apply (mem_perp_iff (form Q 4) x (A ⊔ B)).mpr
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    rw [polar_add_right, hx1' a ha, hx2' b hb]
    simp

lemma perpSub_inf_eq_sup (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (hnd : Nondeg (form Q 4))
    (A B : Submodule K (V4 K E)) :
    perpSub (form Q 4) (A ⊓ B) = perpSub (form Q 4) A ⊔ perpSub (form Q 4) B := by
  have h1 : perpSub (form Q 4) (perpSub (form Q 4) A ⊔ perpSub (form Q 4) B) =
      A ⊓ B := by
    rw [perpSub_sup_eq_inf Q hfin hnd, perpSub_perp (form Q 4) hnd,
      perpSub_perp (form Q 4) hnd]
  have h := congrArg (perpSub (form Q 4)) h1
  rw [perpSub_perp (form Q 4) hnd] at h
  exact h.symm

/-- The alternating form on the triple kernel of three maximal totally singular
spaces in characteristic two. -/
def tripleBeta (Q : QuadraticForm K E) (U1 U2 U3 : Submodule K (V4 K E)) :
    LinearMap.BilinForm K (tripleKernel U1 U2 U3) :=
  LinearMap.mk₂ K
    (fun a b : tripleKernel U1 U2 U3 =>
      polar (form Q 4) (a.val.1.1 : V4 K E) (b.val.2.1 : V4 K E))
    (fun a b c => by
      change polar (form Q 4) ((a.val.1.1 : V4 K E) + (b.val.1.1 : V4 K E))
        (c.val.2.1 : V4 K E) = _
      rw [polar_add_left])
    (fun t a b => by
      change polar (form Q 4) (t • (a.val.1.1 : V4 K E)) (b.val.2.1 : V4 K E) = _
      rw [polar_smul_left])
    (fun a b c => by
      change polar (form Q 4) (a.val.1.1 : V4 K E)
        ((b.val.2.1 : V4 K E) + (c.val.2.1 : V4 K E)) = _
      rw [polar_add_right])
    (fun t a b => by
      change polar (form Q 4) (a.val.1.1 : V4 K E)
        (t • (b.val.2.1 : V4 K E)) = _
      rw [polar_smul_right])

lemma tripleBeta_apply (Q : QuadraticForm K E)
    (U1 U2 U3 : Submodule K (V4 K E)) (a b : tripleKernel U1 U2 U3) :
    tripleBeta Q U1 U2 U3 a b =
      polar (form Q 4) (a.val.1.1 : V4 K E) (b.val.2.1 : V4 K E) := rfl

lemma tripleBeta_alt (Q : QuadraticForm K E)
    (hnd : Nondeg (form Q 4))
    {U1 U2 U3 : Submodule K (V4 K E)}
    (hU1q : ∀ x ∈ U1, form Q 4 x = 0)
    (hU2q : ∀ x ∈ U2, form Q 4 x = 0)
    (hU3q : ∀ x ∈ U3, form Q 4 x = 0)
    (hU1d : Module.finrank K U1 = 4)
    (hU2d : Module.finrank K U2 = 4)
    (hU3d : Module.finrank K U3 = 4) :
    ∀ a : tripleKernel U1 U2 U3, tripleBeta Q U1 U2 U3 a a = 0 := by
  intro a
  rw [tripleBeta_apply]
  have hx : (a.val.1.1 : V4 K E) ∈ U1 := a.val.1.property
  have hy : (a.val.2.1 : V4 K E) ∈ U2 := a.val.2.property
  have hker : (U3.mkQ.comp (pairSum U1 U2)) a.val = 0 := a.property
  have hz : (a.val.1.1 : V4 K E) + (a.val.2.1 : V4 K E) ∈ U3 := by
    change Submodule.Quotient.mk (p := U3)
      ((a.val.1.1 : V4 K E) + (a.val.2.1 : V4 K E)) = 0 at hker
    exact (Submodule.Quotient.mk_eq_zero (p := U3)
      (x := (a.val.1.1 : V4 K E) + (a.val.2.1 : V4 K E))).mp hker
  have hsum := QuadraticMap.map_add (form Q 4) (a.val.1.1 : V4 K E) (a.val.2.1 : V4 K E)
  rw [hU1q _ hx, hU2q _ hy, hU3q _ hz, zero_add, zero_add] at hsum
  simpa using hsum.symm

abbrev collapseDomain (U1 U2 U3 : Submodule K (V4 K E)) : Type :=
  (((U1 ⊓ U3 : Submodule K (V4 K E)) × (U2 ⊓ U3 : Submodule K (V4 K E))) ×
    (U1 ⊓ U2 : Submodule K (V4 K E)))

def tripleMap (U1 U2 U3 : Submodule K (V4 K E)) :
    collapseDomain U1 U2 U3 →ₗ[K] tripleKernel U1 U2 U3 where
  toFun := fun p =>
    let p1 : (U1 ⊓ U3 : Submodule K (V4 K E)) := p.1.1
    let p2 : (U2 ⊓ U3 : Submodule K (V4 K E)) := p.1.2
    let w : (U1 ⊓ U2 : Submodule K (V4 K E)) := p.2
    ⟨(⟨(p1 : V4 K E) + (w : V4 K E),
        Submodule.add_mem U1 p1.property.1 w.property.1⟩,
      ⟨(p2 : V4 K E) + (w : V4 K E),
        Submodule.add_mem U2 p2.property.1 w.property.2⟩), by
      change Submodule.Quotient.mk (p := U3)
        (((p1 : V4 K E) + (w : V4 K E)) + ((p2 : V4 K E) + (w : V4 K E))) = 0
      have hww : (w : V4 K E) + (w : V4 K E) = 0 := by
        rw [← one_smul K (w : V4 K E), ← add_smul, CharTwo.add_self_eq_zero, zero_smul]
      have hsum : ((p1 : V4 K E) + (w : V4 K E)) + ((p2 : V4 K E) + (w : V4 K E)) =
          (p1 : V4 K E) + (p2 : V4 K E) := by
        calc ((p1 : V4 K E) + (w : V4 K E)) + ((p2 : V4 K E) + (w : V4 K E))
            = ((p1 : V4 K E) + (p2 : V4 K E)) + ((w : V4 K E) + (w : V4 K E)) := by abel
          _ = (p1 : V4 K E) + (p2 : V4 K E) := by rw [hww, add_zero]
      rw [hsum]
      exact (Submodule.Quotient.mk_eq_zero (p := U3)
        (x := (p1 : V4 K E) + (p2 : V4 K E))).mpr
        (U3.add_mem p1.property.2 p2.property.2)⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
      abel
    · apply Subtype.ext
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
      abel
  map_smul' := by
    intro t a
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      simp [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_add]
    · apply Subtype.ext
      simp [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_add]

lemma range_tripleMap_eq_ker (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (hnd : Nondeg (form Q 4))
    {U1 U2 U3 : Submodule K (V4 K E)}
    (hU1q : ∀ x ∈ U1, form Q 4 x = 0)
    (hU2q : ∀ x ∈ U2, form Q 4 x = 0)
    (hU3q : ∀ x ∈ U3, form Q 4 x = 0)
    (hU1d : Module.finrank K U1 = 4)
    (hU2d : Module.finrank K U2 = 4)
    (hU3d : Module.finrank K U3 = 4) :
    LinearMap.range (tripleMap U1 U2 U3) =
      LinearMap.ker (tripleBeta Q U1 U2 U3) := by
  classical
  apply le_antisymm
  · rintro b ⟨a, rfl⟩
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro z
    change tripleBeta Q U1 U2 U3 (tripleMap U1 U2 U3 a) z = 0
    rw [tripleBeta_apply]
    change polar (form Q 4)
      (((a.1.1 : V4 K E) + (a.2 : V4 K E))) ((z.val.2.1 : V4 K E)) = 0
    have hcx : (a.1.1 : V4 K E) ∈ U3 := a.1.1.property.2
    have hwx : (a.2 : V4 K E) ∈ U2 := a.2.property.2
    have hkx := z.property
    have hzU3 : (z.val.1.1 : V4 K E) + (z.val.2.1 : V4 K E) ∈ U3 := by
      change Submodule.Quotient.mk (p := U3)
        ((z.val.1.1 : V4 K E) + (z.val.2.1 : V4 K E)) = 0 at hkx
      exact (Submodule.Quotient.mk_eq_zero (p := U3)
        (x := (z.val.1.1 : V4 K E) + (z.val.2.1 : V4 K E))).mp hkx
    have hpc : polar (form Q 4) (a.1.1 : V4 K E) (z.val.2.1 : V4 K E) = 0 := by
      have hsum : polar (form Q 4) (a.1.1 : V4 K E)
          ((z.val.1.1 : V4 K E) + (z.val.2.1 : V4 K E)) = 0 :=
        polar_zero_of_total (form Q 4) hU3q hcx hzU3
      have hx1 : polar (form Q 4) (a.1.1 : V4 K E) (z.val.1.1 : V4 K E) = 0 :=
        polar_zero_of_total (form Q 4) hU1q a.1.1.property.1 z.val.1.property
      rw [polar_add_right, hx1, zero_add] at hsum
      exact hsum
    have hpw : polar (form Q 4) (a.2 : V4 K E) (z.val.2.1 : V4 K E) = 0 :=
      polar_zero_of_total (form Q 4) hU2q a.2.property.2 z.val.2.property
    rw [polar_add_left, hpc, hpw, add_zero]
  · intro b hb
    rw [LinearMap.mem_ker] at hb
    let x : V4 K E := (b.val.1.1 : V4 K E)
    let y : V4 K E := (b.val.2.1 : V4 K E)
    have hxU1 : x ∈ U1 := b.val.1.property
    have hyU2 : y ∈ U2 := b.val.2.property
    have hxyU3 : x + y ∈ U3 := by
      have hk := b.property
      change Submodule.Quotient.mk (p := U3) (x + y) = 0 at hk
      exact (Submodule.Quotient.mk_eq_zero (p := U3) (x := x + y)).mp hk
    have hrad : ∀ z : tripleKernel U1 U2 U3,
        polar (form Q 4) x (z.val.2.1 : V4 K E) = 0 := by
      intro z
      have hbz : tripleBeta Q U1 U2 U3 b z = 0 := by
        rw [hb]
        rfl
      rw [tripleBeta_apply] at hbz
      exact hbz
    let Y : Submodule K (V4 K E) := U2 ⊓ (U1 ⊔ U3)
    have hxorth : x ∈ perpSub (form Q 4) Y := by
      rw [mem_perp_iff]
      intro y' hy'
      obtain ⟨hy'U2, hy'sum⟩ := hy'
      obtain ⟨u1, hu1, u3, hu3, hy'eq⟩ := Submodule.mem_sup.mp hy'sum
      -- y' = u1 + u3 (or reverse); construct z
      let z1 : U1 := ⟨u1, hu1⟩
      let z2 : U2 := ⟨y', hy'U2⟩
      have hzmem : (U3.mkQ.comp (pairSum U1 U2)) (z1, z2) = 0 := by
        change Submodule.Quotient.mk (p := U3)
          ((z1 : V4 K E) + (z2 : V4 K E)) = 0
        have h11 : u1 + u1 = 0 := by
          rw [← one_smul K u1, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]
        rw [show (z1 : V4 K E) + (z2 : V4 K E) = u3 by
          change u1 + y' = u3
          calc u1 + y' = u1 + (u1 + u3) := by rw [← hy'eq]
            _ = (u1 + u1) + u3 := by abel
            _ = u3 := by rw [h11, zero_add]]
        exact (Submodule.Quotient.mk_eq_zero (p := U3) (x := u3)).mpr hu3
      let z : tripleKernel U1 U2 U3 := ⟨(z1, z2), hzmem⟩
      have hz := hrad z
      exact hz
    have hYperp : perpSub (form Q 4) Y =
        U2 ⊔ (U1 ⊓ U3 : Submodule K (V4 K E)) := by
      change perpSub (form Q 4) (U2 ⊓ (U1 ⊔ U3)) = _
      rw [perpSub_inf_eq_sup Q hfin hnd,
        perpSub_sup2_eq_inf Q hfin hnd hU1q hU3q hU1d hU3d]
      have hU2 : perpSub (form Q 4) U2 = U2 :=
        perpSub_eq_self_of_total (form Q 4) hnd U2 hU2q
          (by rw [hU2d, space_finrank_eight (K := K) (E := E) hfin])
      rw [hU2]
    rw [hYperp] at hxorth
    obtain ⟨u2, hu2, c, hc, hxeq⟩ := Submodule.mem_sup.mp hxorth
    have hcU1 : c ∈ U1 := hc.1
    have hcU3 : c ∈ U3 := hc.2
    have hu2U1 : u2 ∈ U1 := by
      have h : u2 = x - c := by
        rw [show x = u2 + c from hxeq.symm]
        abel
      rw [h]
      exact U1.sub_mem hxU1 hcU1
    let w : (U1 ⊓ U2 : Submodule K (V4 K E)) := ⟨u2, ⟨hu2U1, hu2⟩⟩
    have hy1U2 : y + u2 ∈ U2 := U2.add_mem hyU2 hu2
    have hy1U3 : y + u2 ∈ U3 := by
      have h : y + u2 = (x + y) + c := by
        have hcc : c + c = 0 := by
          rw [← one_smul K c, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]
        calc y + u2 = (y + u2) + 0 := by rw [add_zero]
          _ = (y + u2) + (c + c) := by rw [hcc]
          _ = ((u2 + c) + y) + c := by abel
          _ = (x + y) + c := by rw [hxeq]
      rw [h]
      exact U3.add_mem hxyU3 hcU3
    let y1 : (U2 ⊓ U3 : Submodule K (V4 K E)) := ⟨y + u2, ⟨hy1U2, hy1U3⟩⟩
    let cleft : (U1 ⊓ U3 : Submodule K (V4 K E)) := ⟨c, ⟨hcU1, hcU3⟩⟩
    let a : collapseDomain U1 U2 U3 := ((cleft, y1), w)
    refine ⟨a, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change c + u2 = x
      rw [show x = u2 + c from hxeq.symm]
      abel
    · apply Subtype.ext
      change (y + u2) + u2 = y
      have hu2u2 : u2 + u2 = 0 := by
        rw [← one_smul K u2, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]
      calc (y + u2) + u2 = y + (u2 + u2) := by abel
        _ = y := by rw [hu2u2, add_zero]

lemma finrank_ker_tripleMap (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (hnd : Nondeg (form Q 4))
    {U1 U2 U3 : Submodule K (V4 K E)}
    (hU1q : ∀ x ∈ U1, form Q 4 x = 0)
    (hU2q : ∀ x ∈ U2, form Q 4 x = 0)
    (hU3q : ∀ x ∈ U3, form Q 4 x = 0)
    (hU1d : Module.finrank K U1 = 4)
    (hU2d : Module.finrank K U2 = 4)
    (hU3d : Module.finrank K U3 = 4) :
    Module.finrank K (LinearMap.ker (tripleMap U1 U2 U3)) =
      Module.finrank K ((U1 ⊓ U2) ⊓ U3 : Submodule K (V4 K E)) := by
  classical
  let I : Submodule K (V4 K E) := (U1 ⊓ U2) ⊓ U3
  let toI : LinearMap.ker (tripleMap U1 U2 U3) →ₗ[K] I :=
  { toFun := fun a =>
      let c : (U1 ⊓ U3 : Submodule K (V4 K E)) := a.val.1.1
      let w : (U1 ⊓ U2 : Submodule K (V4 K E)) := a.val.2
      have hzero : tripleMap U1 U2 U3 a.val = 0 := a.property
      have hfirst : (c : V4 K E) + (w : V4 K E) = 0 := by
        have h := congrArg
          (fun z : tripleKernel U1 U2 U3 => (z.val.1.1 : V4 K E)) hzero
        change (c : V4 K E) + (w : V4 K E) =
          (((0 : tripleKernel U1 U2 U3).val.1.1 : V4 K E)) at h
        simpa using h
      have hcw : (c : V4 K E) = (w : V4 K E) := (v_add_eq_zero_iff (K := K) _ _).mp hfirst
      have hwU3 : (w : V4 K E) ∈ U3 := by
        rw [← hcw]
        exact c.property.2
      ⟨w, ⟨w.property, hwU3⟩⟩
    map_add' := by
      intro a b
      apply Subtype.ext
      rfl
    map_smul' := by
      intro t a
      apply Subtype.ext
      rfl }
  let fromI : I →ₗ[K] LinearMap.ker (tripleMap U1 U2 U3) :=
  { toFun := fun z =>
      let z1 : (U1 ⊓ U3 : Submodule K (V4 K E)) :=
        ⟨z.val, ⟨z.property.1.1, z.property.2⟩⟩
      let z2 : (U2 ⊓ U3 : Submodule K (V4 K E)) :=
        ⟨z.val, ⟨z.property.1.2, z.property.2⟩⟩
      let z3 : (U1 ⊓ U2 : Submodule K (V4 K E)) :=
        ⟨z.val, z.property.1⟩
      have hz : tripleMap U1 U2 U3 ((z1, z2), z3) = 0 := by
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          change (z.val : V4 K E) + (z.val : V4 K E) = 0
          exact v_add_self_eq_zero (K := K) z.val
        · apply Subtype.ext
          change (z.val : V4 K E) + (z.val : V4 K E) = 0
          exact v_add_self_eq_zero (K := K) z.val
      ⟨((z1, z2), z3), hz⟩
    map_add' := by
      intro a b
      apply Subtype.ext
      apply Prod.ext
      · apply Prod.ext
        · apply Subtype.ext
          rfl
        · apply Subtype.ext
          rfl
      · apply Subtype.ext
        rfl
    map_smul' := by
      intro t a
      apply Subtype.ext
      apply Prod.ext
      · apply Prod.ext
        · apply Subtype.ext
          rfl
        · apply Subtype.ext
          rfl
      · apply Subtype.ext
        rfl }
  let e : LinearMap.ker (tripleMap U1 U2 U3) ≃ₗ[K] I :=
  { toFun := toI
    map_add' := toI.map_add
    map_smul' := toI.map_smul
    invFun := fromI
    left_inv := by
      intro a
      let c : (U1 ⊓ U3 : Submodule K (V4 K E)) := a.val.1.1
      let y1 : (U2 ⊓ U3 : Submodule K (V4 K E)) := a.val.1.2
      let w : (U1 ⊓ U2 : Submodule K (V4 K E)) := a.val.2
      have hzero : tripleMap U1 U2 U3 a.val = 0 := a.property
      have hfirst : (c : V4 K E) + (w : V4 K E) = 0 := by
        have h := congrArg
          (fun z : tripleKernel U1 U2 U3 => (z.val.1.1 : V4 K E)) hzero
        change (c : V4 K E) + (w : V4 K E) =
          (((0 : tripleKernel U1 U2 U3).val.1.1 : V4 K E)) at h
        simpa using h
      have hcw : (c : V4 K E) = (w : V4 K E) :=
        (v_add_eq_zero_iff (K := K) _ _).mp hfirst
      have hsecond : (y1 : V4 K E) + (w : V4 K E) = 0 := by
        have h := congrArg
          (fun z : tripleKernel U1 U2 U3 => (z.val.2.1 : V4 K E)) hzero
        change (y1 : V4 K E) + (w : V4 K E) =
          (((0 : tripleKernel U1 U2 U3).val.2.1 : V4 K E)) at h
        simpa using h
      have hyw : (y1 : V4 K E) = (w : V4 K E) :=
        (v_add_eq_zero_iff (K := K) _ _).mp hsecond
      apply Subtype.ext
      apply Prod.ext
      · apply Prod.ext
        · apply Subtype.ext
          change (w : V4 K E) = (c : V4 K E)
          exact hcw.symm
        · apply Subtype.ext
          change (w : V4 K E) = (y1 : V4 K E)
          exact hyw.symm
      · apply Subtype.ext
        rfl
    right_inv := by
      intro z
      apply Subtype.ext
      rfl }
  exact e.finrank_eq


private lemma rn_apply {V W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K V :=
  LinearMap.finrank_range_add_finrank_ker f

/-- The triple-intersection parity in characteristic two. -/
theorem triple_parity_charTwo (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (hnd : Nondeg (form Q 4))
    {U1 U2 U3 : Submodule K (V4 K E)}
    (hU1q : ∀ x ∈ U1, form Q 4 x = 0)
    (hU2q : ∀ x ∈ U2, form Q 4 x = 0)
    (hU3q : ∀ x ∈ U3, form Q 4 x = 0)
    (hU1d : Module.finrank K U1 = 4)
    (hU2d : Module.finrank K U2 = 4)
    (hU3d : Module.finrank K U3 = 4) :
    Even (Module.finrank K (U1 ⊓ U2 : Submodule K (V4 K E)) +
      Module.finrank K (U2 ⊓ U3 : Submodule K (V4 K E)) +
      Module.finrank K (U3 ⊓ U1 : Submodule K (V4 K E))) := by
  classical
  haveI : Module.Finite K (V4 K E) := Module.Finite.of_finite
  haveI : FiniteDimensional K (tripleKernel U1 U2 U3) := Module.Finite.of_finite
  haveI : FiniteDimensional K (collapseDomain U1 U2 U3) := Module.Finite.of_finite
  let β : LinearMap.BilinForm K (tripleKernel U1 U2 U3) := tripleBeta Q U1 U2 U3
  have hβalt : ∀ a : tripleKernel U1 U2 U3, β a a = 0 :=
    tripleBeta_alt Q hnd hU1q hU2q hU3q hU1d hU2d hU3d
  obtain ⟨k, hk⟩ := finrank_range_even_of_alt (K := K) (U := tripleKernel U1 U2 U3) β hβalt
  have hD := finrank_tripleKernel Q hfin hnd hU1q hU2q hU3q hU1d hU2d hU3d
  have hkerMap := finrank_ker_tripleMap Q hfin hnd hU1q hU2q hU3q hU1d hU2d hU3d
  have hrangeMap := range_tripleMap_eq_ker Q hfin hnd hU1q hU2q hU3q hU1d hU2d hU3d
  have hrnβ : Module.finrank K (LinearMap.range β) +
      Module.finrank K (LinearMap.ker β) = Module.finrank K (tripleKernel U1 U2 U3) := by
    have h := rn_apply (V := tripleKernel U1 U2 U3)
      (W := tripleKernel U1 U2 U3 →ₗ[K] K) β
    exact h
  have hrnMap : Module.finrank K (LinearMap.range (tripleMap U1 U2 U3)) +
      Module.finrank K (LinearMap.ker (tripleMap U1 U2 U3)) =
        Module.finrank K (collapseDomain U1 U2 U3) := by
    have h := rn_apply (V := collapseDomain U1 U2 U3)
      (W := tripleKernel U1 U2 U3) (tripleMap U1 U2 U3)
    exact h
  have hdom : Module.finrank K (collapseDomain U1 U2 U3) =
      Module.finrank K (U1 ⊓ U3 : Submodule K (V4 K E)) +
        Module.finrank K (U2 ⊓ U3 : Submodule K (V4 K E)) +
        Module.finrank K (U1 ⊓ U2 : Submodule K (V4 K E)) := by
    rw [Module.finrank_prod, Module.finrank_prod]
  have hrangeMapβ : Module.finrank K (LinearMap.range (tripleMap U1 U2 U3)) =
      Module.finrank K (LinearMap.ker β) := by
    rw [hrangeMap]
  have hc : Module.finrank K (U1 ⊓ U3 : Submodule K (V4 K E)) =
      Module.finrank K (U3 ⊓ U1 : Submodule K (V4 K E)) := by
    rw [inf_comm]
  -- set variables
  set a := Module.finrank K (U1 ⊓ U2 : Submodule K (V4 K E))
  set b := Module.finrank K (U2 ⊓ U3 : Submodule K (V4 K E))
  set c := Module.finrank K (U1 ⊓ U3 : Submodule K (V4 K E))
  set t := Module.finrank K ((U1 ⊓ U2) ⊓ U3 : Submodule K (V4 K E))
  have hta : t ≤ a := by
    apply Submodule.finrank_mono
    exact inf_le_left
  have htb : t ≤ b := by
    apply Submodule.finrank_mono
    show ((U1 ⊓ U2) ⊓ U3 : Submodule K (V4 K E)) ≤ U2 ⊓ U3
    exact inf_le_inf_right U3 inf_le_right
  have htc : t ≤ c := by
    apply Submodule.finrank_mono
    show ((U1 ⊓ U2) ⊓ U3 : Submodule K (V4 K E)) ≤ U1 ⊓ U3
    exact inf_le_inf_right U3 inf_le_left
  rw [← hc]
  rw [hk] at hrnβ
  rw [hD] at hrnβ
  rw [← hrangeMapβ] at hrnβ
  rw [hdom] at hrnMap
  refine ⟨2 + t - k, ?_⟩
  omega


#print axioms finrank_tripleKernel
#print axioms tripleBeta_alt
#print axioms range_tripleMap_eq_ker
#print axioms finrank_ker_tripleMap
#print axioms triple_parity_charTwo

end
end HS.AlmostSimple.Quadratic
