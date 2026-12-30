import NT.MathematicalPhysics.Aklt.BoundaryFactor

open Complex MvPolynomial
open scoped ComplexConjugate BigOperators

namespace AKLT

/-- Normalized spinors with the same Bloch point differ by one common
unit phase. This includes the pole where the first component vanishes. -/
theorem spinor_eq_phase_of_bloch {x y : Spinor} (hx : x.mass = 1) (hy : y.mass = 1)
    (h : x.bloch = y.bloch) :
    ∃ t : ℂ, normSq t = 1 ∧ y.u = t*x.u ∧ y.v = t*x.v := by
  have h₁ := congrFun h 0
  have h₂ := congrFun h 1
  have h₃ := congrFun h 2
  change 2*(conj x.u*x.v).re = 2*(conj y.u*y.v).re at h₁
  change 2*(conj x.u*x.v).im = 2*(conj y.u*y.v).im at h₂
  change normSq x.u-normSq x.v = normSq y.u-normSq y.v at h₃
  have hprod : conj x.u*x.v = conj y.u*y.v :=
    Complex.ext (by linarith only [h₁]) (by linarith only [h₂])
  change normSq x.u+normSq x.v=1 at hx
  change normSq y.u+normSq y.v=1 at hy
  have hu : normSq x.u=normSq y.u := by linarith only [hx,hy,h₃]
  have hv : normSq x.v=normSq y.v := by linarith only [hx,hy,h₃]
  by_cases hz : x.u=0
  · have hzu : y.u=0 := normSq_eq_zero.mp (by simpa [hz] using hu.symm)
    have hV : normSq x.v=1 := by simpa [hz] using hx
    have hvne : x.v ≠ 0 := fun he => by simp [he] at hV
    exact ⟨y.v/x.v, by rw [normSq_div,←hv,hV,div_one],by simp [hz,hzu],
      (div_mul_cancel₀ _ hvne).symm⟩
  · let t := y.u/x.u
    have ht : normSq t=1 := by
      dsimp [t]
      rw [normSq_div,←hu,div_self (fun he => hz (normSq_eq_zero.mp he))]
    have htu : y.u=t*x.u := (div_mul_cancel₀ _ hz).symm
    have htv : x.v=conj t*y.v := by
      rw [htu,map_mul] at hprod
      have h' : conj x.u*x.v = conj x.u*(conj t*y.v) := by
        simpa only [mul_assoc,mul_left_comm] using hprod
      exact mul_left_cancel₀ (by simpa using hz) h'
    have ht1 : t*conj t=1 := by rw [Complex.mul_conj,ht,ofReal_one]
    refine ⟨t,ht,htu,?_⟩
    rw [htv,←mul_assoc,ht1,one_mul]

namespace ManySite

variable {V : Type*} [LinearOrder V]

/-- The squared evaluation of a fixed-site-degree form is invariant
under changing the phase of one spinor. -/
theorem spinorEval_normSq_update_phase (Q : SpinPoly V ℂ) (v : V) (d : ℕ)
    (hQ : IsWeightedHomogeneous (siteWeight v) Q d)
    (x : V → Spinor) (t : ℂ) (ht : normSq t=1) :
    normSq (spinorEval (Function.update x v ⟨t*(x v).u,t*(x v).v⟩) Q) =
      normSq (spinorEval x Q) := by
  have he (i : V×Bool) :
      spinorValue (Function.update x v ⟨t*(x v).u,t*(x v).v⟩) i =
        t^siteWeight v i * spinorValue x i := by
    rcases i with ⟨w,b⟩
    by_cases h : w=v
    · subst w
      cases b <;> simp [spinorValue,siteWeight]
    · simp [spinorValue,siteWeight,h]
  change normSq (eval₂Hom (RingHom.id ℂ)
    (spinorValue (Function.update x v ⟨t*(x v).u,t*(x v).v⟩)) Q) = _
  rw [show spinorValue (Function.update x v ⟨t*(x v).u,t*(x v).v⟩) =
    (fun i => t^siteWeight v i * spinorValue x i) from funext he]
  rw [weighted_eval_scale _ _ _ _ hQ,normSq_mul,map_pow,ht,one_pow,one_mul]
  rfl

/-- The squared quotient depends only on the physical Bloch directions
of the incompletely matched sites, not on any choices of normalized
spinor phases. The comparison is valid for an arbitrary finite
set of sites and arbitrary entangled boundary quotient. -/
theorem boundary_weight_depends_only_bloch [Fintype V] (E : Finset (Bond V)) (z : ℕ)
    (Q : SpinPoly V ℂ)
    (hQ : ∀ v, IsWeightedHomogeneous (siteWeight v) Q (z-internalDegree E v))
    (hBound : ∀ v, internalDegree E v=z → ∀ b : Bool, (v,b) ∉ Q.vars)
    (x y : V → Spinor) (hx : ∀ v, (x v).mass=1) (hy : ∀ v, (y v).mass=1)
    (hxy : ∀ v, internalDegree E v ≠ z → (x v).bloch=(y v).bloch) :
    normSq (spinorEval x Q)=normSq (spinorEval y Q) := by
  classical
  let patch (S : Finset V) (v : V) := if v∈S then y v else x v
  have hEq : ∀ S : Finset V, normSq (spinorEval (patch S) Q)=normSq (spinorEval x Q) := by
    intro S
    induction S using Finset.induction with
    | empty => simp [patch]
    | @insert v S hv ih =>
      have hpatch : patch (insert v S) = Function.update (patch S) v (y v) := by
        ext w
        by_cases he : w=v
        · subst w; simp [patch]
        · simp [patch,he]
      rw [hpatch,←ih]
      by_cases hvi : internalDegree E v=z
      · congr 1
        apply spinorEval_depends_only_boundary E z Q hBound
        intro w hw
        have hne : w≠v := fun he => hw (he ▸ hvi)
        rw [Function.update_of_ne hne]
      · obtain ⟨t,ht,hu,hv'⟩ := spinor_eq_phase_of_bloch (hx v) (hy v) (hxy v hvi)
        have he : y v = ⟨t*(patch S v).u,t*(patch S v).v⟩ := by
          change y v = ⟨t*(if v∈S then y v else x v).u,t*(if v∈S then y v else x v).v⟩
          rw [if_neg hv]
          cases hY : y v with
          | mk a b =>
            simp only [hY] at hu hv'
            exact congrArg₂ Spinor.mk hu hv'
        rw [he,spinorEval_normSq_update_phase Q v _ (hQ v) _ t ht]
  simpa [patch] using (hEq Finset.univ).symm

/-- A nonnegative function on boundary directions realizes the
squared quotient on every normalized spinor input. This factors
through directions before any choice of an integration measure. -/
theorem boundary_weight_factor_through_directions [Fintype V] (E : Finset (Bond V))
    (z : ℕ) (Q : SpinPoly V ℂ)
    (hQ : ∀ v, IsWeightedHomogeneous (siteWeight v) Q (z-internalDegree E v))
    (hBound : ∀ v, internalDegree E v=z → ∀ b : Bool, (v,b) ∉ Q.vars) :
    ∃ D : (V → Vec3) → ℝ, (∀ w, 0 ≤ D w) ∧
      (∀ x y, (∀ v, internalDegree E v≠z → x v=y v) → D x=D y) ∧
      (∀ x : V → Spinor, (∀ v, (x v).mass=1) →
        D (fun v => (x v).bloch) = normSq (spinorEval x Q)) := by
  classical
  let Realizes (w : V → Vec3) :=
    ∃ x : V → Spinor, (∀ v, (x v).mass=1) ∧
      (∀ v, internalDegree E v≠z → (x v).bloch=w v)
  let D (w : V → Vec3) : ℝ :=
    if h : Realizes w then normSq (spinorEval (Classical.choose h) Q) else 0
  have hvalue (w : V → Vec3) (x : V → Spinor)
      (hx : ∀ v, (x v).mass=1) (hw : ∀ v, internalDegree E v≠z → (x v).bloch=w v) :
      D w=normSq (spinorEval x Q) := by
    have he : Realizes w := ⟨x,hx,hw⟩
    change (if h : Realizes w then normSq (spinorEval (Classical.choose h) Q) else 0) = _
    rw [dif_pos he]
    exact boundary_weight_depends_only_bloch E z Q hQ hBound _ x
      (Classical.choose_spec he).1 hx
      (fun v hv => ((Classical.choose_spec he).2 v hv).trans (hw v hv).symm)
  refine ⟨D,?_,?_,fun x hx => hvalue _ x hx (fun _ _ => rfl)⟩
  · intro w
    unfold D
    split
    · exact normSq_nonneg _
    · exact le_rfl
  · intro u v huv
    by_cases hu : Realizes u
    · obtain ⟨x,hx,hu'⟩ := hu
      exact (hvalue u x hx hu').trans
        (hvalue v x hx (fun s hs => (hu' s hs).trans (huv s hs))).symm
    · have hv : ¬Realizes v := by
        rintro ⟨x,hx,hv⟩
        exact hu ⟨x,hx,fun s hs => (hv s hs).trans (huv s hs).symm⟩
      simp [D,hu,hv]

#print axioms spinor_eq_phase_of_bloch
#print axioms boundary_weight_depends_only_bloch
#print axioms boundary_weight_factor_through_directions

end ManySite
end AKLT
