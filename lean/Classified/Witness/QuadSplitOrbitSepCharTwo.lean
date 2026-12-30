module

public import Witness.QuadSplitTripleParity
public import Witness.QuadSplitOrbitSep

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

/-- The coordinate unit vector at the last position. -/
abbrev coordE3 : Coords K 4 := Pi.single (3 : Fin 4) (1 : K)

/-- Image of the standard maximal totally singular four-space under an
orthogonal transformation of the split eight-dimensional paired model. -/
def splitWImg (Q : QuadraticForm K E) (g : orth (form Q 4)) :
    Submodule K (Space K E 4) :=
  (splitW0 (K := K) (E := E)).map (g.val : Space K E 4 →ₗ[K] Space K E 4)

theorem splitWImg_total_singular (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (g : orth (form Q 4)) :
    ∀ x ∈ splitWImg Q g, form Q 4 x = 0 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  change form Q 4 (g.val y) = 0
  rw [g.property y]
  exact splitW0_total_singular (Q := Q) hfin y hy

theorem finrank_splitWImg (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (g : orth (form Q 4)) :
    Module.finrank K (splitWImg Q g) = 4 := by
  unfold splitWImg
  rw [LinearEquiv.finrank_map_eq]
  exact finrank_splitW0 hfin

theorem splitWImg_mul (Q : QuadraticForm K E) (g h : orth (form Q 4)) :
    splitWImg Q (g * h) =
      (splitWImg Q h).map (g.val : Space K E 4 →ₗ[K] Space K E 4) := by
  unfold splitWImg
  have hcomp : ((g * h).val : Space K E 4 →ₗ[K] Space K E 4) =
      (g.val : Space K E 4 →ₗ[K] Space K E 4).comp
        (h.val : Space K E 4 →ₗ[K] Space K E 4) := by
    apply LinearMap.ext
    intro x
    exact act_mul (form Q 4) g h x
  rw [hcomp]
  exact Submodule.map_comp (h.val : Space K E 4 →ₗ[K] Space K E 4)
    (g.val : Space K E 4 →ₗ[K] Space K E 4) (splitW0 (K := K) (E := E))

theorem finrank_inf_splitWImg_mul (Q : QuadraticForm K E) (g h : orth (form Q 4)) :
    Module.finrank K (splitWImg Q g ⊓ splitWImg Q (g * h) : Submodule K (Space K E 4)) =
      Module.finrank K (splitW0 (K := K) (E := E) ⊓ splitWImg Q h :
        Submodule K (Space K E 4)) := by
  have hsub : (splitWImg Q g ⊓ splitWImg Q (g * h) : Submodule K (Space K E 4)) =
      (splitW0 (K := K) (E := E) ⊓ splitWImg Q h : Submodule K (Space K E 4)).map
        (g.val : Space K E 4 →ₗ[K] Space K E 4) := by
    rw [splitWImg_mul]
    apply Submodule.ext
    intro x
    constructor
    · intro hx
      obtain ⟨hxa, hxb⟩ := Submodule.mem_inf.mp hx
      obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hxa
      obtain ⟨b, hb, hbeq⟩ := Submodule.mem_map.mp hxb
      have hba : b = a := g.val.injective hbeq
      rw [hba] at hb
      exact Submodule.mem_map.mpr ⟨a, Submodule.mem_inf.mpr ⟨ha, hb⟩, rfl⟩
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
      obtain ⟨ha1, ha2⟩ := Submodule.mem_inf.mp ha
      exact Submodule.mem_inf.mpr ⟨Submodule.mem_map.mpr ⟨a, ha1, rfl⟩,
        Submodule.mem_map.mpr ⟨a, ha2, rfl⟩⟩
  rw [hsub]
  rw [LinearEquiv.finrank_map_eq]

section CharTwo
variable [CharP K 2]

/-- Parity of the intersection dimension of the standard maximal totally
singular four-space with its image under an orthogonal transformation. -/
def splitParityFun (Q : QuadraticForm K E) (g : orth (form Q 4)) : ZMod 2 :=
  ((Module.finrank K (splitW0 (K := K) (E := E) ⊓ splitWImg Q g :
    Submodule K (Space K E 4)) : ℕ) : ZMod 2)

theorem zmod2_eq_add_of_add_eq_zero {a b c : ZMod 2} (h : a + b + c = 0) :
    c = a + b := by
  calc c = c + (a + b + c) := by rw [h, add_zero]
    _ = a + b + (c + c) := by ring
    _ = a + b := by rw [CharTwo.add_self_eq_zero, add_zero]

theorem splitParityFun_mul (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (ha : Q.Anisotropic)
    (g h : orth (form Q 4)) :
    splitParityFun Q (g * h) = splitParityFun Q g + splitParityFun Q h := by
  have hnd : Nondeg (form Q 4) :=
    form_nondeg (Q := Q) ha hfin (by omega) (fun hc => by omega) 4
  have hEven := triple_parity_charTwo Q hfin hnd
    (U1 := splitW0 (K := K) (E := E))
    (U2 := splitWImg Q g)
    (U3 := splitWImg Q (g * h))
    (splitW0_total_singular (Q := Q) hfin)
    (splitWImg_total_singular Q hfin g)
    (splitWImg_total_singular Q hfin (g * h))
    (finrank_splitW0 hfin)
    (finrank_splitWImg Q hfin g)
    (finrank_splitWImg Q hfin (g * h))
  obtain ⟨m, hm⟩ := hEven
  have hb := finrank_inf_splitWImg_mul Q g h
  have hc : Module.finrank K (splitWImg Q (g * h) ⊓ splitW0 (K := K) (E := E) :
      Submodule K (Space K E 4)) =
      Module.finrank K (splitW0 (K := K) (E := E) ⊓ splitWImg Q (g * h) :
        Submodule K (Space K E 4)) := by rw [inf_comm]
  have hzero : (((Module.finrank K (splitW0 (K := K) (E := E) ⊓ splitWImg Q g :
        Submodule K (Space K E 4)) +
      Module.finrank K (splitWImg Q g ⊓ splitWImg Q (g * h) :
        Submodule K (Space K E 4)) +
      Module.finrank K (splitWImg Q (g * h) ⊓ splitW0 (K := K) (E := E) :
        Submodule K (Space K E 4))) : ℕ) : ZMod 2) = 0 := by
    rw [hm]
    push_cast
    rw [CharTwo.add_self_eq_zero]
  have h0 : ((Module.finrank K (splitW0 (K := K) (E := E) ⊓ splitWImg Q g :
        Submodule K (Space K E 4)) : ℕ) : ZMod 2) +
      ((Module.finrank K (splitW0 (K := K) (E := E) ⊓ splitWImg Q h :
        Submodule K (Space K E 4)) : ℕ) : ZMod 2) +
      ((Module.finrank K (splitW0 (K := K) (E := E) ⊓ splitWImg Q (g * h) :
        Submodule K (Space K E 4)) : ℕ) : ZMod 2) = 0 := by
    have hz := hzero
    rw [Nat.cast_add, Nat.cast_add] at hz
    rw [hb, hc] at hz
    exact hz
  unfold splitParityFun
  exact zmod2_eq_add_of_add_eq_zero h0

theorem splitParityFun_one (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) :
    splitParityFun Q 1 = 0 := by
  unfold splitParityFun
  have h : splitWImg Q 1 = splitW0 (K := K) (E := E) := by
    unfold splitWImg
    have hid : ((1 : orth (form Q 4)).val : Space K E 4 →ₗ[K] Space K E 4) =
        LinearMap.id := by
      apply LinearMap.ext
      intro x
      rfl
    rw [hid, Submodule.map_id]
  rw [h, inf_idem, finrank_splitW0 hfin]
  decide

/-- The parity of the standard intersection dimension as a homomorphism
from the orthogonal group to the additive group `ZMod 2`. -/
def splitParityHom (Q : QuadraticForm K E) (hfin : Module.finrank K E = 0)
    (ha : Q.Anisotropic) : orth (form Q 4) →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (splitParityFun Q g)
  map_one' := by
    rw [splitParityFun_one Q hfin]
    rfl
  map_mul' g h := by
    rw [splitParityFun_mul Q hfin ha g h]
    rfl

theorem splitParityHom_eq_one_of_mem_omega (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (ha : Q.Anisotropic)
    {g : orth (form Q 4)} (hg : g ∈ Omega (form Q 4)) :
    splitParityHom Q hfin ha g = 1 := by
  have hker : Omega (form Q 4) ≤ (splitParityHom Q hfin ha).ker := by
    change ⁅(⊤ : Subgroup (orth (form Q 4))), ⊤⁆ ≤ (splitParityHom Q hfin ha).ker
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker]
    rw [map_commutatorElement]
    have hcomm : splitParityHom Q hfin ha a * splitParityHom Q hfin ha b =
        splitParityHom Q hfin ha b * splitParityHom Q hfin ha a := mul_comm _ _
    exact commutatorElement_eq_one_iff_mul_comm.mpr hcomm
  exact MonoidHom.mem_ker.mp (hker hg)

/-- A nonsingular vector of the split eight-dimensional paired model. -/
def reflectVec : Space K E 4 :=
  (coordE3 (K := K), (coordE3 (K := K), 0))

theorem form_reflectVec (Q : QuadraticForm K E) :
    form Q 4 (reflectVec (K := K) (E := E)) = 1 := by
  rw [form_apply]
  have hdot : (reflectVec (K := K) (E := E)).1 ⬝ᵥ
      (reflectVec (K := K) (E := E)).2.1 = 1 := by
    rw [dotProduct]
    simp [reflectVec, Pi.single_apply]
  rw [hdot]
  change 1 + Q (0 : E) = 1
  rw [map_zero Q, add_zero]

theorem reflectVec_ne_zero (Q : QuadraticForm K E) :
    form Q 4 (reflectVec (K := K) (E := E)) ≠ 0 := by
  rw [form_reflectVec]
  exact one_ne_zero

theorem reflect_apply_mem_splitW0 (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) {z : Space K E 4}
    (hz : z ∈ splitW0 (K := K) (E := E)) :
    ((reflect (form Q 4) (reflectVec_ne_zero Q)).val z) =
      z + (z.1 3) • reflectVec (K := K) (E := E) := by
  have hformv : form Q 4 (reflectVec (K := K) (E := E)) = 1 := form_reflectVec Q
  have hz2 : z.2.1 = 0 := hz
  rw [reflect_apply]
  have hpol : polar (form Q 4) (reflectVec (K := K) (E := E)) z = z.1 3 := by
    rw [pairing]
    have h1 : (reflectVec (K := K) (E := E)).1 ⬝ᵥ z.2.1 = 0 := by
      rw [hz2]
      simp
    have h2 : z.1 ⬝ᵥ (reflectVec (K := K) (E := E)).2.1 = z.1 3 := by
      rw [dotProduct]
      simp [reflectVec, Pi.single_apply]
    have h3 : polar Q (reflectVec (K := K) (E := E)).2.2 z.2.2 = 0 := by
      have hzero : (reflectVec (K := K) (E := E)).2.2 = 0 := rfl
      rw [hzero, polar_zero_left]
    rw [h1, h2, h3, zero_add, add_zero]
  rw [hformv, inv_one, one_mul, hpol, sub_eq_add_neg]
  have hneg : ∀ x : Space K E 4, -x = x := by
    intro x
    rw [← neg_one_smul K x]
    have h1 : (-1 : K) = 1 := by simpa using CharTwo.neg_eq (R := K) 1
    rw [h1, one_smul]
  rw [hneg]

theorem mem_splitWImg_reflect_iff (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) (w : Space K E 4) :
    w ∈ splitWImg Q (reflect (form Q 4) (reflectVec_ne_zero Q)) ↔
      w.1 3 = 0 ∧ w.2.1 = (w.2.1 3) • (coordE3 (K := K)) := by
  classical
  haveI : Module.Finite K E := Module.Finite.of_finite
  haveI : Subsingleton E := (Module.finrank_zero_iff (R := K) (M := E)).mp hfin
  constructor
  · intro hw
    obtain ⟨z, hz, hzw⟩ := Submodule.mem_map.mp hw
    have hz2 : z.2.1 = 0 := hz
    have hwz : w = z + (z.1 3) • reflectVec (K := K) (E := E) := by
      rw [← hzw]
      exact reflect_apply_mem_splitW0 Q hfin hz
    constructor
    · rw [hwz]
      show (z.1 + (z.1 3) • coordE3 (K := K)) 3 = 0
      rw [Pi.add_apply, Pi.smul_apply]
      have hc : coordE3 (K := K) 3 = 1 := by simp [coordE3]
      rw [hc, smul_eq_mul, mul_one]
      exact CharTwo.add_self_eq_zero _
    · have h21 : w.2.1 = (z.1 3) • (coordE3 (K := K)) := by
        rw [hwz]
        change z.2.1 + (z.1 3) • coordE3 (K := K) = (z.1 3) • coordE3 (K := K)
        rw [hz2, zero_add]
      have h213 : (z.1 3 • coordE3 (K := K)) 3 = z.1 3 := by
        rw [Pi.smul_apply]
        have hc : coordE3 (K := K) 3 = 1 := by simp [coordE3]
        rw [hc, smul_eq_mul, mul_one]
      rw [h21, h213]
  · rintro ⟨h13, h21⟩
    let lam : K := w.2.1 3
    let z : Space K E 4 :=
      (w.1 + lam • (coordE3 (K := K)), (0, 0))
    have hz : z ∈ splitW0 (K := K) (E := E) := by
      change z.2.1 = 0
      rfl
    refine Submodule.mem_map.mpr ⟨z, hz, ?_⟩
    have hzprop := reflect_apply_mem_splitW0 Q hfin hz
    have hz3 : z.1 3 = lam := by
      have h : z.1 3 = w.1 3 + lam * 1 := by
        simp [z, lam]
      rw [h, h13]
      simp
    change ((reflect (form Q 4) (reflectVec_ne_zero Q)).val z) = w
    rw [hzprop, hz3]
    apply Prod.ext
    · show z.1 + lam • (coordE3 (K := K)) = w.1
      show w.1 + lam • (coordE3 (K := K)) +
          lam • (coordE3 (K := K)) = w.1
      rw [add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]
    · apply Prod.ext
      · show (0 : Coords K 4) + lam • (coordE3 (K := K)) = w.2.1
        rw [zero_add, h21]
      · show (0 : E) + lam • (0 : E) = w.2.2
        rw [smul_zero, add_zero]
        exact Subsingleton.elim _ _

theorem inter_splitW0_splitWImg_reflect_eq_ker (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) :
    (splitW0 (K := K) (E := E) ⊓
        splitWImg Q (reflect (form Q 4) (reflectVec_ne_zero Q)) :
          Submodule K (Space K E 4)) =
      LinearMap.ker (LinearMap.prod
        ((LinearMap.fst K (Coords K 4) E).comp
          (LinearMap.snd K (Coords K 4) (Coords K 4 × E)))
        (((LinearMap.proj (R := K) (φ := fun _ : Fin 4 => K) (3 : Fin 4))).comp
          (LinearMap.fst K (Coords K 4) (Coords K 4 × E)))) := by
  classical
  haveI : Module.Finite K E := Module.Finite.of_finite
  haveI : Subsingleton E := (Module.finrank_zero_iff (R := K) (M := E)).mp hfin
  apply Submodule.ext
  intro w
  rw [Submodule.mem_inf, mem_splitW0, mem_splitWImg_reflect_iff Q hfin w]
  constructor
  · rintro ⟨hw2, hw13, _⟩
    rw [LinearMap.mem_ker]
    show ((w.2.1, w.1 3) : Coords K 4 × K) = (0, 0)
    exact Prod.ext hw2 hw13
  · intro hw
    rw [LinearMap.mem_ker] at hw
    have hsplit : ((w.2.1, w.1 3) : Coords K 4 × K) = (0, 0) := hw
    have h1 : w.2.1 = 0 := congrArg Prod.fst hsplit
    have h2 : w.1 3 = 0 := congrArg Prod.snd hsplit
    refine ⟨h1, h2, ?_⟩
    rw [h1]
    simp

theorem finrank_inter_splitW0_splitWImg_reflect (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) :
    Module.finrank K (splitW0 (K := K) (E := E) ⊓
      splitWImg Q (reflect (form Q 4) (reflectVec_ne_zero Q)) :
        Submodule K (Space K E 4)) = 3 := by
  let ψ : Space K E 4 →ₗ[K] Coords K 4 × K := LinearMap.prod
    ((LinearMap.fst K (Coords K 4) E).comp
      (LinearMap.snd K (Coords K 4) (Coords K 4 × E)))
    (((LinearMap.proj (R := K) (φ := fun _ : Fin 4 => K) (3 : Fin 4))).comp
      (LinearMap.fst K (Coords K 4) (Coords K 4 × E)))
  have hker : (splitW0 (K := K) (E := E) ⊓
      splitWImg Q (reflect (form Q 4) (reflectVec_ne_zero Q)) :
        Submodule K (Space K E 4)) = LinearMap.ker ψ :=
    inter_splitW0_splitWImg_reflect_eq_ker Q hfin
  rw [hker]
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨y, t⟩ := q
    refine ⟨(t • coordE3 (K := K), (y, 0)), ?_⟩
    show ((y, (t • coordE3 (K := K)) 3) : Coords K 4 × K) = (y, t)
    have hte : (t • coordE3 (K := K)) 3 = t := by
      rw [Pi.smul_apply]
      have hc : coordE3 (K := K) 3 = 1 := by simp [coordE3]
      rw [hc, smul_eq_mul, mul_one]
    rw [hte]
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
  have htarget : Module.finrank K (Coords K 4 × K) = 5 := by
    rw [Module.finrank_prod]
    have h4 : Module.finrank K (Coords K 4) = 4 := by simp [Coords]
    have h1 : Module.finrank K K = 1 := by simp
    omega
  have hspace : Module.finrank K (Space K E 4) = 8 := space_finrank_eight hfin
  omega

theorem splitParityFun_reflect (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) :
    splitParityFun Q (reflect (form Q 4) (reflectVec_ne_zero Q)) = 1 := by
  unfold splitParityFun
  rw [finrank_inter_splitW0_splitWImg_reflect Q hfin]
  decide

theorem exists_separated_max_total_singular_char_two (Q : QuadraticForm K E)
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0) :
    ∃ W W' : Submodule K (Space K E 4),
      (∀ x ∈ W, form Q 4 x = 0) ∧ Module.finrank K W = 4 ∧
      (∀ x ∈ W', form Q 4 x = 0) ∧ Module.finrank K W' = 4 ∧
      W' ∉ orbitSet (form Q 4) W := by
  let g0 : orth (form Q 4) := reflect (form Q 4) (reflectVec_ne_zero Q)
  refine ⟨splitW0 (K := K) (E := E), splitWImg Q g0,
    splitW0_total_singular (Q := Q) hfin, finrank_splitW0 hfin,
    splitWImg_total_singular Q hfin g0, finrank_splitWImg Q hfin g0, ?_⟩
  intro hmem
  obtain ⟨g, hg⟩ := hmem
  have himg : splitWImg Q g.val = splitWImg Q g0 := by
    rw [hg]
    rfl
  have hpar0 : splitParityFun Q g.val = 0 := by
    have h1 := splitParityHom_eq_one_of_mem_omega Q hfin ha
      (g := g.val) g.property
    have h2 := congrArg Multiplicative.toAdd h1
    simpa [splitParityHom] using h2
  have hpar1 : splitParityFun Q g.val = 1 := by
    have h := splitParityFun_reflect Q hfin
    unfold splitParityFun at h ⊢
    rw [himg]
    exact h
  rw [hpar0] at hpar1
  exact one_ne_zero hpar1.symm

end CharTwo

#print axioms splitParityFun_mul
#print axioms splitParityHom
#print axioms splitParityHom_eq_one_of_mem_omega
#print axioms splitParityFun_reflect
#print axioms exists_separated_max_total_singular_char_two

end
end HS.AlmostSimple.Quadratic
