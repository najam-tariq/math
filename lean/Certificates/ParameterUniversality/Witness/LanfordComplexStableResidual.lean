import Witness.LanfordComplexPairFredholm

namespace FeigenbaumTangency
open Set Function
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- At the exceptional scalar, add the projection onto the
expanding line to the residual. The resulting inverse
preserves the stable hyperplane and inverts its residual. -/
theorem inverse_on_normal_kernel_at_real_eigenvalue
    (A : X→L[ℝ] X) {lam : ℝ} {L : X→L[ℝ] ℝ} {v : X}
    (hv : L v=1) (hAv : A v=lam • v)
    (hLeft : ∀ x, L (A x)=lam*L x)
    (hLine : ∀ x, A x=lam • x ↔ x=(L x) • v)
    (hRange : ∀ y, L y=0 → ∃ x, lam • x-A x=y) :
    ∃ R : X→L[ℝ] X, ∀ x, L x=0 →
      L (R x)=0 ∧ R (lam • x-A x)=x ∧ lam • R x-A (R x)=x := by
  let P := (ContinuousLinearMap.toSpanSingleton ℝ v).comp L
  let T := lam • (1:X→L[ℝ] X)-A
  let G := T+P
  have hG (x : X) : G x=lam • x-A x+(L x) • v := rfl
  have hLG (x : X) : L (G x)=L x := by
    rw [hG,map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hLeft,hv,mul_one,sub_self,zero_add]
  have hZero (x : X) (hx : G x=0) : x=0 := by
    have hLx : L x=0 := by rw [←hLG x,hx,map_zero]
    have hTx : A x=lam • x := by
      rw [hG,hLx,zero_smul,add_zero] at hx
      exact (sub_eq_zero.mp hx).symm
    rw [(hLine x).mp hTx,hLx,zero_smul]
  have hInj : Function.Injective G := by
    intro x y he
    apply sub_eq_zero.mp
    apply hZero
    rw [map_sub,he,sub_self]
  have hOnto : Function.Surjective G := by
    intro y
    let y₀ := y-(L y) • v
    have hy₀ : L y₀=0 := by
      change L (y-(L y) • v)=0
      rw [map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self]
    obtain ⟨x,hx⟩ := hRange y₀ hy₀
    let c := L y-L x
    let z := x+c • v
    have hTz : lam • z-A z=y₀ := by
      change lam • (x+c • v)-A (x+c • v)=y₀
      rw [smul_add,map_add,map_smul,hAv,smul_comm c lam]
      have hh : lam • x+lam • c • v-(A x+lam • c • v)=lam • x-A x := by abel
      exact hh.trans hx
    have hLz : L z=L y := by
      change L (x+c • v)=L y
      rw [map_add,map_smul,hv,smul_eq_mul,mul_one]
      dsimp [c]
      ring
    refine ⟨z,?_⟩
    rw [hG,hTz,hLz]
    exact sub_add_cancel _ _
  obtain ⟨u,hu⟩ := ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hInj,hOnto⟩
  let R : X→L[ℝ] X := ↑u⁻¹
  have hRG : R*G=1 := by rw [←hu]; exact u.inv_mul
  have hGR : G*R=1 := by rw [←hu]; exact u.mul_inv
  have hLeftR (x : X) : R (G x)=x := congrArg (fun A : X→L[ℝ] X => A x) hRG
  have hRightR (x : X) : G (R x)=x := congrArg (fun A : X→L[ℝ] X => A x) hGR
  refine ⟨R,fun x hx => ?_⟩
  have hLR : L (R x)=0 := by rw [←hLG (R x),hRightR,hx]
  have hxL := hLeftR x
  have hxR := hRightR x
  rw [hG,hx,zero_smul,add_zero] at hxL
  rw [hG,hLR,zero_smul,add_zero] at hxR
  exact ⟨hLR,hxL,hxR⟩

/-- Both stable coordinates have a bounded inverse at
every complex scalar supplied by the full resolvent, and
also at the exceptional (real expanding) scalar. -/
theorem complex_pair_stable_inverse
    (A : X→L[ℝ] X) {lam : ℝ} {L : X→L[ℝ] ℝ} {v : X}
    (hv : L v=1) (hAv : A v=lam • v)
    (hLeft : ∀ x, L (A x)=lam*L x)
    (hLine : ∀ x, A x=lam • x ↔ x=(L x) • v)
    (hRange : ∀ y, L y=0 → ∃ x, lam • x-A x=y)
    (z : ℂ)
    (hOff : z≠(lam:ℂ) → ∃ R : X×X→L[ℝ] X×X,
      (∀ x, R (complexPairScale z x-realPairMap A x)=x) ∧
      (∀ x, complexPairScale z (R x)-realPairMap A (R x)=x) ∧
      (∀ w x, R (complexPairScale w x)=complexPairScale w (R x))) :
    ∃ R : X×X→L[ℝ] X×X,
      (∀ x, L x.1=0 → L x.2=0 →
        L (R x).1=0 ∧ L (R x).2=0 ∧
        R (complexPairScale z x-realPairMap A x)=x ∧
        complexPairScale z (R x)-realPairMap A (R x)=x) ∧
      (∀ w x, R (complexPairScale w x)=complexPairScale w (R x)) := by
  by_cases hz : z=(lam:ℂ)
  · subst z
    obtain ⟨S,hS⟩ := inverse_on_normal_kernel_at_real_eigenvalue A hv hAv hLeft hLine hRange
    refine ⟨realPairMap S,?_,realPairMap_commutes_scale S⟩
    intro x h₁ h₂
    obtain ⟨hL₁,hA₁,hB₁⟩ := hS x.1 h₁
    obtain ⟨hL₂,hA₂,hB₂⟩ := hS x.2 h₂
    refine ⟨hL₁,hL₂,?_,?_⟩
    · rw [complexPairScale_real,realPairMap_apply,realPairMap_apply]
      exact Prod.ext hA₁ hA₂
    · rw [complexPairScale_real,realPairMap_apply,realPairMap_apply]
      exact Prod.ext hB₁ hB₂
  · obtain ⟨R,hL,hR,hComm⟩ := hOff hz
    refine ⟨R,?_,hComm⟩
    intro x h₁ h₂
    let y := R x
    let E := realPairMap L
    have hx : E x=0 := by
      rw [realPairMap_apply,h₁,h₂]
      rfl
    have hA : E (realPairMap A y)=lam • E y := by
      change (L (A y.1),L (A y.2))=(lam*L y.1,lam*L y.2)
      rw [hLeft,hLeft]
    have h := congrArg E (hR x)
    change E (complexPairScale z y-realPairMap A y)=E x at h
    rw [map_sub,realPairMap_commutes_scale,hA,hx,←complexPairScale_sub_real] at h
    have hE : E y=0 := by
      have hh := congrArg (complexPairScale (z-(lam:ℂ))⁻¹) h
      rw [complexPairScale_inv_left (sub_ne_zero.mpr hz),map_zero] at hh
      exact hh
    exact ⟨congrArg Prod.fst hE,congrArg Prod.snd hE,hL x,hR x⟩

#print axioms inverse_on_normal_kernel_at_real_eigenvalue
#print axioms complex_pair_stable_inverse
end
end FeigenbaumTangency
