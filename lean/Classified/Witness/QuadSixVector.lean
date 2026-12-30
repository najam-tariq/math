
module

public import Witness.QuadNearTravel
public import Witness.QuadResidualTravel
public import Witness.QuadFormClassify
public import Witness.QuadTwoField

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.whnf.reducibleClassField false
set_option backward.defeqAttrib.useBackward true
set_option backward.dsimp.useDefEqAttr false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

open QuadraticMap

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

/-- The polar form of `form Q d` is nondegenerate if that of `Q` is. -/
theorem polar_nondegenerate_form {Q : QuadraticForm K E} (d : ℕ)
    (h : ∀ v : E, v ≠ 0 → ∃ z : E, polar Q v z ≠ 0)
    (x : Space K E d) (hx : ∀ y : Space K E d, polar (form Q d) x y = 0) : x = 0 := by
  rcases x with ⟨a, b, e⟩
  have hpair := fun y : Space K E d => pairing Q (a, b, e) y
  have ha : a = 0 := by
    funext i
    have hh := hx (0, Pi.single i 1, 0)
    rw [pairing Q (a, b, e) (0, Pi.single i 1, 0)] at hh
    simpa [dotProduct_single] using hh
  have hb : b = 0 := by
    funext i
    have hh := hx (Pi.single i 1, 0, 0)
    rw [pairing Q (a, b, e) (Pi.single i 1, 0, 0)] at hh
    simpa [dotProduct_single] using hh
  have he : e = 0 := by
    by_contra hne
    obtain ⟨z, hz⟩ := h e hne
    have hh := hx (0, 0, z)
    rw [pairing Q (a, b, e) (0, 0, z)] at hh
    exact hz (by simpa using hh)
  subst ha
  subst hb
  subst he
  rfl


theorem vec_add_self [Finite K] (hK : Nat.card K = 2) (x : E) : x + x = 0 := by
  rw [show x + x = (1 : K) • x + (1 : K) • x by simp, ← add_smul,
    show (1 : K) + 1 = (2 : K) by norm_num, two_eq_zero hK, zero_smul]

/-- A commutator of two reflections with nontrivial pairing has the explicit
action computed in `reflect_pair_sq_apply`. -/
theorem commutator_reflect_apply {Q : QuadraticForm K E} [Finite K] (hK : Nat.card K = 2)
    {v z : E} (hv : Q v ≠ 0) (hz : Q z ≠ 0) (hp : polar Q v z = 1) (x : E) :
    ((⁅reflect Q hv, reflect Q hz⁆ : orth Q)).val x =
      x + (polar Q v x + polar Q z x) • z + polar Q v x • v := by
  let a : orth Q := reflect Q hv
  let b : orth Q := reflect Q hz
  have ha : a * a = 1 := reflect_sq Q hK hv
  have hb : b * b = 1 := reflect_sq Q hK hz
  have hai : a⁻¹ = a := by
    have h := congrArg (fun t : orth Q => a⁻¹ * t) ha
    simpa [mul_assoc] using h.symm
  have hbi : b⁻¹ = b := by
    have h := congrArg (fun t : orth Q => b⁻¹ * t) hb
    simpa [mul_assoc] using h.symm
  have hcomm : (⁅reflect Q hv, reflect Q hz⁆ : orth Q) = (a * b) * (a * b) := by
    change a * b * a⁻¹ * b⁻¹ = (a * b) * (a * b)
    rw [hai, hbi, ← mul_assoc (a * b) a b]
  rw [hcomm]
  exact reflect_pair_sq_apply Q hK hv hz hp x

/-- The reflection commutator moves a nonsingular vector to its sum with a
nonsingular vector with pairing one. -/
theorem commutator_reflect_move {Q : QuadraticForm K E} [Finite K] (hK : Nat.card K = 2)
    {v z : E} (hv : Q v ≠ 0) (hz : Q z ≠ 0) (hp : polar Q v z = 1) :
    ((⁅reflect Q hv, reflect Q hz⁆ : orth Q)).val v = v + z := by
  rw [commutator_reflect_apply hK hv hz hp v, polar_self_zero Q hK hv,
    polar_comm Q z v, hp]
  simp


section Polar

variable (Q : QuadraticForm K E)

/-- The polar form of `Q` presented as a bilinear form. -/
def polarForm : LinearMap.BilinForm K E := Q.polarBilin

theorem polarForm_apply (x y : E) : polarForm Q x y = polar Q x y := rfl

theorem polarForm_isRefl : (polarForm Q).IsRefl := by
  intro x y h
  rw [polarForm_apply] at h
  rw [polarForm_apply, polar_comm]
  exact h

theorem polarForm_nondegenerate [Finite K] [Finite E] (hnd : Nondeg Q) :
    (polarForm Q).Nondegenerate := by
  constructor
  · intro x hx
    by_contra hne
    obtain ⟨y, hy⟩ := hnd x hne
    exact hy (hx y)
  · intro y hy
    by_contra hne
    obtain ⟨x, hx⟩ := hnd y hne
    refine hx ?_
    rw [polar_comm]
    exact hy x

/-- A totally isotropic subspace of a nondegenerate quadratic space has
dimension at most half the ambient dimension. -/
theorem finrank_le_half_of_polar_zero [Finite K] [Finite E] (hnd : Nondeg Q)
    (W : Submodule K E) (hW : ∀ x ∈ W, ∀ y ∈ W, polar Q x y = 0) :
    2 * Module.finrank K W ≤ Module.finrank K E := by
  haveI : Module.Finite K E := Module.Finite.of_finite
  have hle : W ≤ (polarForm Q).orthogonal W := by
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    
    change polar Q y x = 0
    rw [polar_comm]
    exact hW x hx y hy
  have h1 := Submodule.finrank_mono hle
  have h2 := LinearMap.BilinForm.finrank_orthogonal (polarForm_nondegenerate Q hnd) W
  omega

/-- A product of two reflections with pairing one lies in the commutator
subgroup `Omega`. -/
theorem reflect_mul_mem_commutator [Finite K] (hK : Nat.card K = 2)
    {u v : E} (hu : Q u ≠ 0) (hv : Q v ≠ 0) (huv : polar Q u v = 1) :
    reflect Q hu * reflect Q hv ∈ commutator (orth Q) := by
  have ha : reflect Q hu * reflect Q hu = 1 := reflect_sq Q hK hu
  have hb : reflect Q hv * reflect Q hv = 1 := reflect_sq Q hK hv
  have hai : (reflect Q hu)⁻¹ = reflect Q hu := by
    have h := congrArg (fun t : orth Q => (reflect Q hu)⁻¹ * t) ha
    simpa [mul_assoc] using h.symm
  have hbi : (reflect Q hv)⁻¹ = reflect Q hv := by
    have h := congrArg (fun t : orth Q => (reflect Q hv)⁻¹ * t) hb
    simpa [mul_assoc] using h.symm
  have hcube : (reflect Q hu * reflect Q hv) *
      (reflect Q hu * reflect Q hv) * (reflect Q hu * reflect Q hv) = 1 :=
    reflect_pair_cube Q hK hu hv huv
  have hcomm : (⁅reflect Q hu, reflect Q hv⁆ : orth Q) =
      (reflect Q hu * reflect Q hv) * (reflect Q hu * reflect Q hv) := by
    change reflect Q hu * reflect Q hv * (reflect Q hu)⁻¹ * (reflect Q hv)⁻¹ =
      (reflect Q hu * reflect Q hv) * (reflect Q hu * reflect Q hv)
    rw [hai, hbi, ← mul_assoc (reflect Q hu * reflect Q hv) (reflect Q hu) (reflect Q hv)]
  have hmem : (reflect Q hu * reflect Q hv) * (reflect Q hu * reflect Q hv) ∈
      commutator (orth Q) := by
    have hye : (reflect Q hu * reflect Q hv) * (reflect Q hu * reflect Q hv) =
        (⁅reflect Q hu, reflect Q hv⁆ : orth Q) := hcomm.symm
    rw [hye]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hp4 : reflect Q hu * reflect Q hv =
      ((reflect Q hu * reflect Q hv) * (reflect Q hu * reflect Q hv)) *
      ((reflect Q hu * reflect Q hv) * (reflect Q hu * reflect Q hv)) := by
    calc (reflect Q hu * reflect Q hv)
        = 1 * (reflect Q hu * reflect Q hv) := (one_mul _).symm
      _ = ((reflect Q hu * reflect Q hv) * (reflect Q hu * reflect Q hv) *
            (reflect Q hu * reflect Q hv)) * (reflect Q hu * reflect Q hv) := by rw [hcube]
      _ = ((reflect Q hu * reflect Q hv) * (reflect Q hu * reflect Q hv)) *
            ((reflect Q hu * reflect Q hv) * (reflect Q hu * reflect Q hv)) := by
          rw [mul_assoc]
  rw [hp4]
  exact (commutator (orth Q)).mul_mem hmem hmem

/-- A product of two reflections with pairing one sends `u` to `v`. -/
theorem reflect_mul_apply_self [Finite K] (hK : Nat.card K = 2)
    {u v : E} (hu : Q u ≠ 0) (hv : Q v ≠ 0) (huv : polar Q u v = 1) :
    (reflect Q hu * reflect Q hv).val u = v := by
  have hvu : polar Q v u = 1 := by rw [polar_comm]; exact huv
  have huu : polar Q u u = 0 := polar_self_zero Q hK hu
  rw [act_mul, reflect_apply_two Q hK hv u, hvu, one_smul,
    reflect_apply_two Q hK hu (u + v), polar_add_right, huu, huv]
  simp only [zero_add, one_smul]
  have hzero : u + u = 0 := vec_add_self hK u
  calc u + v + u = v + (u + u) := by abel
    _ = v := by rw [hzero, add_zero]

/-- Given two nonsingular vectors there is a vector pairing one with both. -/
theorem exists_polar_pair_one [Finite K] (hK : Nat.card K = 2)
    (hnd : Nondeg Q) {u v : E} (hu : Q u ≠ 0) (hv : Q v ≠ 0) :
    ∃ x, polar Q u x = 1 ∧ polar Q v x = 1 := by
  have hu0 : u ≠ 0 := fun h => hu (by rw [h, map_zero])
  have hv0 : v ≠ 0 := fun h => hv (by rw [h, map_zero])
  obtain ⟨y, hy⟩ := hnd u hu0
  have hy1 : polar Q u y = 1 := eq_one_of_ne_zero' hK hy
  by_cases hvy : polar Q v y = 0
  · obtain ⟨z, hz⟩ := hnd v hv0
    have hz1 : polar Q v z = 1 := eq_one_of_ne_zero' hK hz
    by_cases huz : polar Q u z = 0
    · refine ⟨y + z, ?_, ?_⟩
      · rw [polar_add_right, hy1, huz, add_zero]
      · rw [polar_add_right, hvy, hz1, zero_add]
    · refine ⟨z, ?_, hz1⟩
      rw [eq_one_of_ne_zero' hK huz]
  · refine ⟨y, hy1, ?_⟩
    rw [eq_one_of_ne_zero' hK hvy]

/-- In dimension at least five two nonsingular vectors are paired with one by
some nonsingular vector. -/
theorem exists_nonsingular_paired [Finite K] [Finite E] (hK : Nat.card K = 2)
    (hnd : Nondeg Q) (hdim : 5 ≤ Module.finrank K E)
    {u v : E} (hu : Q u ≠ 0) (hv : Q v ≠ 0) :
    ∃ w, Q w ≠ 0 ∧ polar Q u w = 1 ∧ polar Q v w = 1 := by
  by_contra hcon
  have hcon' : ∀ w, polar Q u w = 1 → polar Q v w = 1 → Q w = 0 := by
    intro w h1 h2
    by_contra hq
    exact hcon ⟨w, hq, h1, h2⟩
  obtain ⟨x0, hx0u, hx0v⟩ := exists_polar_pair_one Q hK hnd hu hv
  have hx0 : Q x0 = 0 := hcon' x0 hx0u hx0v
  let f : E →ₗ[K] K := polarForm Q u
  let g : E →ₗ[K] K := polarForm Q v
  let psi : E →ₗ[K] K × K :=
    { toFun := fun x => (f x, g x)
      map_add' := by intro x y; simp [f, g]
      map_smul' := by intro c x; simp [f, g] }
  let H : Submodule K E := LinearMap.ker psi
  have hmemH : ∀ h, h ∈ H ↔ polar Q u h = 0 ∧ polar Q v h = 0 := by
    intro h
    constructor
    · intro hh
      have h0 := congrArg (fun z : K × K => z.1) (LinearMap.mem_ker.mp hh)
      have h1 := congrArg (fun z : K × K => z.2) (LinearMap.mem_ker.mp hh)
      exact ⟨h0,h1⟩
    · rintro ⟨h1, h2⟩
      rw [LinearMap.mem_ker]
      ext
      · exact h1
      · exact h2
  have hq : ∀ h ∈ H, Q h + polar Q x0 h = 0 := by
    intro h hh
    obtain ⟨hu_h, hv_h⟩ := (hmemH h).mp hh
    have h1 : polar Q u (x0 + h) = 1 := by
      rw [polar_add_right, hx0u, hu_h, add_zero]
    have h2 : polar Q v (x0 + h) = 1 := by
      rw [polar_add_right, hx0v, hv_h, add_zero]
    have h0 := hcon' (x0 + h) h1 h2
    rw [QuadraticMap.map_add Q x0 h, hx0, zero_add] at h0
    exact h0
  have hpol : ∀ h ∈ H, ∀ h' ∈ H, polar Q h h' = 0 := by
    intro h hh h' hh'
    have e1 := hq h hh
    have e2 := hq h' hh'
    have e3 := hq (h + h') (H.add_mem hh hh')
    have hadd : polar Q x0 (h + h') = polar Q x0 h + polar Q x0 h' := by
      simpa only [polarForm_apply] using map_add (polarForm Q x0) h h'
    have hQ := QuadraticMap.map_add Q h h'
    have hshape : (Q h + polar Q x0 h) + (Q h' + polar Q x0 h') + polar Q h h' = 0 := by
      rw [hQ, hadd] at e3
      linear_combination e3
    rw [e1, e2] at hshape
    simpa using hshape
  have hhalf := finrank_le_half_of_polar_zero Q hnd H hpol
  haveI : Module.Finite K E := Module.Finite.of_finite
  have hrn : Module.finrank K (LinearMap.range psi) + Module.finrank K H =
      Module.finrank K E := LinearMap.finrank_range_add_finrank_ker psi
  have hrange : Module.finrank K (LinearMap.range psi) ≤ 2 := by
    have hle := Submodule.finrank_mono (le_top : LinearMap.range psi ≤ ⊤)
    have htop : Module.finrank K (⊤ : Submodule K (K × K)) = 2 := by
      rw [finrank_top, Module.finrank_prod, Module.finrank_self]
    omega
  omega

end Polar

#print axioms polar_nondegenerate_form
#print axioms finrank_le_half_of_polar_zero
#print axioms reflect_mul_mem_commutator
#print axioms reflect_mul_apply_self
#print axioms exists_polar_pair_one
#print axioms exists_nonsingular_paired


end
end HS.AlmostSimple.Quadratic
