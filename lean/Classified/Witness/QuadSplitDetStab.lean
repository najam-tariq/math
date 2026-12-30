module

public import Witness.QuadSplitOrbitClass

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

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Finite K] [Finite V]

/-- An orthogonal map that stabilizes a maximal totally singular subspace
has determinant one: its action on the subspace and on the dual quotient
are inverse to each other through the polar pairing. -/
theorem detOrthHom_eq_one_of_stabilizes_total
    (q : QuadraticForm K V) (hnd : Nondeg q) (W : Submodule K V)
    (hWtot : ∀ w ∈ W, q w = 0)
    (hdim : 2 * Module.finrank K W = Module.finrank K V)
    (g : orth q) (hg : W.map (g.val : V →ₗ[K] V) = W) :
    detOrthHom q g = 1 := by
  classical
  haveI : Module.Finite K V := Module.Finite.of_finite
  haveI : Module.Finite K W := Module.Finite.of_finite
  haveI : Module.Finite K (V ⧸ W) :=
    Module.Finite.of_surjective W.mkQ W.mkQ_surjective
  let f : V →ₗ[K] V := (g.val : V →ₗ[K] V)
  have he : W ≤ W.comap f := by
    intro w hw
    change f w ∈ W
    rw [← hg]
    exact Submodule.mem_map_of_mem hw
  have hWperp : perpSub q W = W :=
    perpSub_eq_self_of_total q hnd W hWtot hdim
  have hWpol : ∀ x ∈ W, ∀ y ∈ W, polar q x y = 0 := by
    intro x hx y hy
    have h1 := QuadraticMap.map_add q x y
    rw [hWtot x hx, hWtot y hy, zero_add, zero_add,
      hWtot (x + y) (W.add_mem hx hy)] at h1
    exact h1.symm
  -- the polar pairing functional ψ(v) on W
  let ψ : V →ₗ[K] Module.Dual K W :=
  { toFun := fun v =>
    { toFun := fun w => polar q (w : V) v
      map_add' := by
        intro a b
        have hab : ((a + b : W) : V) = (a : V) + (b : V) := rfl
        rw [hab]
        exact QuadraticMap.polar_add_left q (a : V) (b : V) v
      map_smul' := by
        intro a b
        have hab : ((a • b : W) : V) = a • (b : V) := rfl
        rw [hab]
        exact QuadraticMap.polar_smul_left q a (b : V) v }
    map_add' := by
      intro a b
      apply LinearMap.ext
      intro w
      change polar q (w : V) (a + b) = polar q (w : V) a + polar q (w : V) b
      exact QuadraticMap.polar_add_right q (w : V) a b
    map_smul' := by
      intro a b
      apply LinearMap.ext
      intro w
      change polar q (w : V) (a • b) = a • polar q (w : V) b
      rw [QuadraticMap.polar_smul_right] }
  have hker : W ≤ LinearMap.ker ψ := by
    intro w hw
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro x
    change polar q (x : V) w = 0
    exact hWpol (x : V) x.2 w hw
  let φ : (V ⧸ W) →ₗ[K] Module.Dual K W := W.liftQ ψ hker
  have hφapply : ∀ v : V, φ (Submodule.Quotient.mk v) = ψ v := by
    intro v
    rfl
  have hkerbot : LinearMap.ker φ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    revert hx
    refine Submodule.Quotient.induction_on (p := W) x ?_
    intro v hv
    rw [LinearMap.mem_ker, hφapply v] at hv
    have hvW : v ∈ W := by
      rw [← hWperp, mem_perp_iff]
      intro y hy
      have h0 : (ψ v) ⟨y, hy⟩ = 0 := by
        rw [hv]; rfl
      change polar q y v = 0 at h0
      rw [polar_comm]
      exact h0
    exact (Submodule.Quotient.mk_eq_zero (p := W) (x := v)).mpr hvW
  have hrange : LinearMap.range φ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [hkerbot] at h1
    simp only [finrank_bot, add_zero] at h1
    rw [h1, Subspace.dual_finrank_eq, Submodule.finrank_quotient]
    omega
  let φe : (V ⧸ W) ≃ₗ[K] Module.Dual K W :=
    LinearEquiv.ofBijective φ ⟨LinearMap.ker_eq_bot.mp hkerbot,
      LinearMap.range_eq_top.mp hrange⟩
  -- the restricted action on W
  let Ar : W →ₗ[K] W := f.restrict he
  have hsurjAr : Function.Surjective Ar := by
    intro w
    have hw : (w : V) ∈ W.map f := by
      rw [hg]
      exact w.2
    obtain ⟨u, hu, huv⟩ := Submodule.mem_map.mp hw
    exact ⟨⟨u, hu⟩, Subtype.ext huv⟩
  have hinjAr : Function.Injective Ar := by
    intro x y hxy
    apply Subtype.ext
    have hxyv : f (x : V) = f (y : V) := congrArg Subtype.val hxy
    exact g.val.injective hxyv
  let A : W ≃ₗ[K] W := LinearEquiv.ofBijective Ar ⟨hinjAr, hsurjAr⟩
  have hAapply : ∀ x : W, ((A x : W) : V) = f (x : V) := by
    intro x
    rfl
  have hAsymm : ∀ w : W, ((A.symm w : W) : V) = g.val.symm (w : V) := by
    intro w
    have h := congrArg Subtype.val (A.apply_symm_apply w)
    have h' : g.val ((A.symm w : W) : V) = (w : V) := by
      rw [← h]
      exact hAapply (A.symm w)
    calc ((A.symm w : W) : V)
        = g.val.symm (g.val ((A.symm w : W) : V)) :=
          (g.val.symm_apply_apply _).symm
      _ = g.val.symm (w : V) := by rw [h']
  let Qf : (V ⧸ W) →ₗ[K] (V ⧸ W) := W.mapQ W f he
  let ED : Module.Dual K W ≃ₗ[K] Module.Dual K W := LinearEquiv.dualMap A.symm
  let B : (V ⧸ W) ≃ₗ[K] (V ⧸ W) := φe.trans (ED.trans φe.symm)
  have hQB : Qf = (B : (V ⧸ W) →ₗ[K] (V ⧸ W)) := by
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on (p := W) x ?_
    intro v
    apply φe.injective
    have hBv : (B : (V ⧸ W) →ₗ[K] (V ⧸ W)) (Submodule.Quotient.mk v) =
        φe.symm (ED (φe (Submodule.Quotient.mk v))) := rfl
    rw [hBv, φe.apply_symm_apply]
    have hQfv : Qf (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk (f v) := by
      rfl
    rw [hQfv]
    have hφQ : φe (Submodule.Quotient.mk (f v)) = ψ (f v) := by
      change φ (Submodule.Quotient.mk (f v)) = ψ (f v)
      exact hφapply (f v)
    have hφv : φe (Submodule.Quotient.mk v) = ψ v := by
      change φ (Submodule.Quotient.mk v) = ψ v
      exact hφapply v
    rw [hφQ, hφv]
    apply LinearMap.ext
    intro w
    change polar q (w : V) (f v) = (ED (ψ v)) w
    have hED : (ED (ψ v)) w = (ψ v) (A.symm w) := by
      simp [ED, LinearEquiv.dualMap_apply]
    rw [hED]
    change polar q (w : V) (f v) = polar q ((A.symm w : W) : V) v
    rw [hAsymm w]
    have hpres := preserve q g (g.val.symm (w : V)) v
    have hgv : g.val (g.val.symm (w : V)) = (w : V) := g.val.apply_symm_apply (w : V)
    rw [hgv] at hpres
    exact hpres
  have hdetmul := LinearMap.det_eq_det_mul_det W f he
  have hrestrict : LinearMap.det (f.restrict he) = (LinearEquiv.det A : K) := by
    rw [LinearEquiv.coe_det A]
    congr 1
  have hEDlin : (ED : Module.Dual K W →ₗ[K] Module.Dual K W) =
      LinearMap.dualMap ((A.symm : W ≃ₗ[K] W) : W →ₗ[K] W) := by
    apply LinearMap.ext
    intro ξ
    apply LinearMap.ext
    intro w
    simp [ED, LinearEquiv.dualMap_apply, LinearMap.dualMap_apply]
  have hEDdet : LinearEquiv.det ED = LinearEquiv.det A.symm := by
    apply Units.ext
    rw [LinearEquiv.coe_det, LinearEquiv.coe_det, hEDlin, LinearMap.det_dualMap]
  have hBdet : LinearEquiv.det B = LinearEquiv.det ED := by
    have h := LinearEquiv.det_conj ED φe.symm
    exact h
  have hQdet : LinearMap.det Qf = ((LinearEquiv.det A : K))⁻¹ := by
    rw [hQB, ← LinearEquiv.coe_det B, hBdet, hEDdet, LinearEquiv.det_symm]
    simp [Units.val_inv_eq_inv_val]
  have hfdet : LinearMap.det f = 1 := by
    rw [hdetmul]
    change LinearMap.det (f.restrict he) * LinearMap.det Qf = 1
    rw [hrestrict, hQdet]
    exact mul_inv_cancel₀ (Units.ne_zero (LinearEquiv.det A))
  apply Units.ext
  change (LinearEquiv.det g.val : K) = ((1 : Kˣ) : K)
  rw [Units.val_one, LinearEquiv.coe_det]
  change LinearMap.det f = 1
  exact hfdet

#print axioms detOrthHom_eq_one_of_stabilizes_total

end
end HS.AlmostSimple.Quadratic
