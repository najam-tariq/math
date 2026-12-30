module

public import Witness.QuadOrbitSix

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

open QuadraticMap

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (Q : QuadraticForm K E)

section PlaneElations

variable [Finite K] [Finite E]

/-- The linear map of the unipotent element attached to a vector of the
six-dimensional module, in the plane model `K x K x Space K E d`. -/
def gtLin (hK : Nat.card K = 2) (d : ℕ) (t : Space K E d) :
    PlaneSpace K (Space K E d) →ₗ[K] PlaneSpace K (Space K E d) where
  toFun v := (v.1 + v.2.1 * form Q d t + polar (form Q d) v.2.2 t, v.2.1,
    v.2.2 + v.2.1 • t)
  map_add' v w := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Prod.snd_add]
      rw [polar_add_left]
      ring
    · rfl
    · change v.2.2 + w.2.2 + (v.2.1 + w.2.1) • t =
        v.2.2 + v.2.1 • t + (w.2.2 + w.2.1 • t)
      rw [add_smul]
      abel
  map_smul' c v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
      have hp : polar (form Q d) (c • v.2.2) t =
          c * polar (form Q d) v.2.2 t := by
        rw [polar_smul_left, smul_eq_mul]
      rw [hp]
      ring
    · rfl
    · change c • v.2.2 + (c * v.2.1) • t = c • (v.2.2 + v.2.1 • t)
      rw [smul_add, smul_smul]

theorem gtLin_invol (hK : Nat.card K = 2) (d : ℕ) (t : Space K E d)
    (v : PlaneSpace K (Space K E d)) :
    gtLin Q hK d t (gtLin Q hK d t v) = v := by
  obtain ⟨c, m, x⟩ := v
  simp only [gtLin, LinearMap.coe_mk, AddHom.coe_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have hsm : polar (form Q d) (m • t) t = 0 := by
      rw [polar_smul_left, polar_self_zero_all (form Q d) hK t, smul_zero]
    rw [polar_add_left, hsm, add_zero]
    have hXX := add_self_eq_zero' hK (m * form Q d t + polar (form Q d) x t)
    have hre : c + m * form Q d t + polar (form Q d) x t +
        m * form Q d t + polar (form Q d) x t =
        c + ((m * form Q d t + polar (form Q d) x t) +
          (m * form Q d t + polar (form Q d) x t)) := by ring
    rw [hre, hXX, add_zero]
  · rfl
  · change x + m • t + m • t = x
    have h : m • t + m • t = 0 := by
      rw [← smul_add, vec_add_self hK t, smul_zero]
    rw [add_assoc, h, add_zero]

theorem gtLin_eval (hK : Nat.card K = 2) (d : ℕ) (t : Space K E d)
    (v : PlaneSpace K (Space K E d)) :
    plane (form Q d) (gtLin Q hK d t v) = plane (form Q d) v := by
  obtain ⟨c, m, x⟩ := v
  simp only [gtLin, LinearMap.coe_mk, AddHom.coe_mk, plane_eval]
  have hRadd : form Q d (x + m • t) =
      form Q d x + form Q d (m • t) + polar (form Q d) x (m • t) :=
    QuadraticMap.map_add (form Q d) x (m • t)
  have hRsmul : form Q d (m • t) = (m * m) • form Q d t :=
    QuadraticMap.map_smul (form Q d) m t
  rw [hRadd, hRsmul, polar_smul_right]
  simp only [smul_eq_mul]
  have h1 := add_self_eq_zero' hK (m * m * form Q d t + m * polar (form Q d) x t)
  have hre : (c + m * form Q d t + polar (form Q d) x t) * m +
      (form Q d x + m * m * form Q d t + m * polar (form Q d) x t) =
      c * m + form Q d x +
        ((m * m * form Q d t + m * polar (form Q d) x t) +
          (m * m * form Q d t + m * polar (form Q d) x t)) := by ring
  rw [hre, h1, add_zero]

def gto (hK : Nat.card K = 2) (d : ℕ) (t : Space K E d) :
    orth (plane (form Q d)) :=
  ⟨{ toFun := gtLin Q hK d t
     invFun := gtLin Q hK d t
     left_inv := gtLin_invol Q hK d t
     right_inv := gtLin_invol Q hK d t
     map_add' := (gtLin Q hK d t).map_add
     map_smul' := (gtLin Q hK d t).map_smul },
   fun v => gtLin_eval Q hK d t v⟩

@[simp] theorem gto_apply (hK : Nat.card K = 2) (d : ℕ) (t : Space K E d)
    (v : PlaneSpace K (Space K E d)) :
    (gto Q hK d t).val v = gtLin Q hK d t v := rfl

theorem gto_one (hK : Nat.card K = 2) (d : ℕ) :
    gto Q hK d 0 = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  obtain ⟨c, m, x⟩ := v
  change gtLin Q hK d 0 (c, m, x) = (c, m, x)
  simp only [gtLin, LinearMap.coe_mk, AddHom.coe_mk, map_zero, mul_zero,
    add_zero, smul_zero, polar_zero_right]

theorem gto_mul (hK : Nat.card K = 2) (d : ℕ) (t s : Space K E d) :
    gto Q hK d (t + s) = gto Q hK d t * gto Q hK d s := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  obtain ⟨c, m, x⟩ := v
  change gtLin Q hK d (t + s) (c, m, x) =
    gtLin Q hK d t (gtLin Q hK d s (c, m, x))
  simp only [gtLin, LinearMap.coe_mk, AddHom.coe_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have hRs : form Q d (t + s) = form Q d t + form Q d s + polar (form Q d) t s :=
      QuadraticMap.map_add (form Q d) t s
    have hB : polar (form Q d) (x + m • s) t =
        polar (form Q d) x t + m * polar (form Q d) s t := by
      rw [polar_add_left, polar_smul_left, smul_eq_mul]
    rw [hRs, hB, polar_comm (form Q d) s t, polar_add_right]
    ring
  · rfl
  · dsimp only
    change x + m • (t + s) = x + m • s + m • t
    rw [smul_add]
    abel


theorem finrank_ker_polar (hK : Nat.card K = 2) (d : ℕ)
    (hnd : Nondeg (form Q d)) (hfr : Module.finrank K (Space K E d) = 6)
    {t : Space K E d} (ht : t ≠ 0) :
    Module.finrank K (LinearMap.ker (polarForm (form Q d) t)) = 5 := by
  haveI : Module.Finite K (Space K E d) := Module.Finite.of_finite
  have h1 : (1 : K) ∈ LinearMap.range (polarForm (form Q d) t) := by
    obtain ⟨u, hu⟩ := hnd t ht
    refine ⟨u, ?_⟩
    show polar (form Q d) t u = 1
    exact eq_one_of_ne_zero' hK hu
  have hrne : Module.finrank K (LinearMap.range (polarForm (form Q d) t)) ≠ 0 := by
    intro h0
    haveI : Subsingleton (LinearMap.range (polarForm (form Q d) t)) :=
      (Module.finrank_zero_iff (R := K)
        (M := LinearMap.range (polarForm (form Q d) t))).mp h0
    have hone : (⟨1, h1⟩ : LinearMap.range (polarForm (form Q d) t)) = 0 :=
      Subsingleton.elim _ _
    have h' := congrArg (fun z : LinearMap.range (polarForm (form Q d) t) => (z : K)) hone
    simp at h'
  have hle : Module.finrank K (LinearMap.range (polarForm (form Q d) t)) ≤ 1 := by
    have h := Submodule.finrank_mono
      (le_top : LinearMap.range (polarForm (form Q d) t) ≤ ⊤)
    have htop : Module.finrank K (⊤ : Submodule K K) = 1 := by
      rw [finrank_top, Module.finrank_self]
    omega
  have hrk := LinearMap.finrank_range_add_finrank_ker (polarForm (form Q d) t)
  rw [hfr] at hrk
  omega

theorem exists_nonsing_paired_six (hK : Nat.card K = 2) (d : ℕ)
    (hnd : Nondeg (form Q d)) (hfr : Module.finrank K (Space K E d) = 6)
    {t : Space K E d} (ht : form Q d t ≠ 0) :
    ∃ s : Space K E d, form Q d s ≠ 0 ∧ polar (form Q d) t s = 1 := by
  by_contra hc
  have hcon : ∀ s : Space K E d, polar (form Q d) t s = 1 → form Q d s = 0 := by
    intro s hs
    by_contra hq
    exact hc ⟨s, hq, hs⟩
  have ht0 : t ≠ 0 := fun h => ht (by rw [h]; exact map_zero _)
  obtain ⟨u, hu⟩ := hnd t ht0
  have hu1 : polar (form Q d) t u = 1 := eq_one_of_ne_zero' hK hu
  have hqu : form Q d u = 0 := hcon u hu1
  let H := LinearMap.ker (polarForm (form Q d) t)
  have hHdim : Module.finrank K H = 5 :=
    finrank_ker_polar Q hK d hnd hfr ht0
  have hHmem : ∀ w, w ∈ H ↔ polar (form Q d) t w = 0 := by
    intro w
    exact Iff.rfl
  have hlin : ∀ w ∈ H, form Q d w = polar (form Q d) u w := by
    intro w hw
    have htw : polar (form Q d) t w = 0 := (hHmem w).mp hw
    have hts : polar (form Q d) t (u + w) = 1 := by
      rw [polar_add_right, hu1, htw, add_zero]
    have hqs : form Q d (u + w) = 0 := hcon (u + w) hts
    have hm := QuadraticMap.map_add (form Q d) u w
    rw [hqu, hqs] at hm
    simp only [zero_add] at hm
    have hsum : form Q d w + polar (form Q d) u w = 0 := hm.symm
    calc form Q d w
        = form Q d w + (polar (form Q d) u w + polar (form Q d) u w) := by
          rw [add_self_eq_zero' hK (polar (form Q d) u w), add_zero]
      _ = (form Q d w + polar (form Q d) u w) + polar (form Q d) u w := by abel
      _ = polar (form Q d) u w := by rw [hsum, zero_add]
  have hpol : ∀ w ∈ H, ∀ w' ∈ H, polar (form Q d) w w' = 0 := by
    intro w hw w' hw'
    have hm := QuadraticMap.map_add (form Q d) w w'
    have hww' : w + w' ∈ H := H.add_mem hw hw'
    rw [hlin w hw, hlin w' hw', hlin (w + w') hww'] at hm
    rw [polar_add_right, add_assoc] at hm
    have hbc : polar (form Q d) u w' =
        polar (form Q d) u w' + polar (form Q d) w w' := add_left_cancel hm
    have h2 : polar (form Q d) u w' + (0 : K) =
        polar (form Q d) u w' + polar (form Q d) w w' := by
      rw [add_zero]; exact hbc
    exact (add_left_cancel h2).symm
  have hbound := finrank_le_half_of_polar_zero (Q := form Q d) hnd H hpol
  rw [hHdim, hfr] at hbound
  omega

theorem exists_nonsing_orthogonal_six (hK : Nat.card K = 2) (d : ℕ)
    (hnd : Nondeg (form Q d)) (hfr : Module.finrank K (Space K E d) = 6)
    {t : Space K E d} (_htq : form Q d t = 0) (ht : t ≠ 0) :
    ∃ u : Space K E d, polar (form Q d) t u = 0 ∧ form Q d u ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let H := LinearMap.ker (polarForm (form Q d) t)
  have hHdim : Module.finrank K H = 5 :=
    finrank_ker_polar Q hK d hnd hfr ht
  have hHmem : ∀ w, w ∈ H ↔ polar (form Q d) t w = 0 := by
    intro w
    change (polarForm (form Q d) t) w = 0 ↔ polar (form Q d) t w = 0
    exact Iff.rfl
  have hHzero : ∀ w ∈ H, form Q d w = 0 := by
    intro w hw
    exact hcon w ((hHmem w).mp hw)
  have hpol : ∀ w ∈ H, ∀ w' ∈ H, polar (form Q d) w w' = 0 := by
    intro w hw w' hw'
    have hm := QuadraticMap.map_add (form Q d) w w'
    rw [hHzero w hw, hHzero w' hw', hHzero (w + w') (H.add_mem hw hw')] at hm
    simp only [zero_add] at hm
    exact hm.symm
  have hbound := finrank_le_half_of_polar_zero (Q := form Q d) hnd H hpol
  rw [hHdim, hfr] at hbound
  omega


#print axioms finrank_ker_polar
#print axioms exists_nonsing_paired_six
#print axioms exists_nonsing_orthogonal_six

#print axioms gtLin
#print axioms gtLin_invol
#print axioms gtLin_eval
#print axioms gto
#print axioms gto_one
#print axioms gto_mul

end PlaneElations

end
end HS.AlmostSimple.Quadratic
