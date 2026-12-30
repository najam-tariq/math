import NT.MathematicalPhysics.Aklt.ManySiteSinglet

open Finset MvPolynomial
open scoped BigOperators

namespace AKLT.ManySite

/-- Scaling a weighted evaluation multiplies a homogeneous polynomial
by the corresponding power of the scale. The target can itself be
a polynomial ring, so the scale need not be invertible. -/
theorem weighted_eval_scale {A B σ : Type*} [CommSemiring A] [CommSemiring B]
    (c : A →+* B) (f : σ → B) (w : σ → ℕ) (t : B) {P : MvPolynomial σ A} {z : ℕ}
    (hP : IsWeightedHomogeneous w P z) :
    eval₂Hom c (fun i => t^(w i)*f i) P = t^z * eval₂Hom c f P := by
  classical
  nth_rewrite 1 2 [P.as_sum]
  simp only [map_sum,Finset.mul_sum,eval₂Hom_monomial]
  apply sum_congr rfl
  intro d hd
  rw [show d.prod (fun i n => (t ^ w i * f i)^n) =
      (t^(Finsupp.weight w d)) * d.prod (fun i n => f i^n) by
    unfold Finsupp.prod
    simp only [mul_pow,←pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      Finsupp.weight_apply,Finsupp.sum,Nat.nsmul_eq_mul,mul_comm (w _) (d _)]]
  rw [hP (mem_support_iff.mp hd)]
  ac_rfl

/-- Equal substitutions modulo a fixed ideal induce equal polynomial
evaluations modulo that ideal, with no restrictions on spectators. -/
theorem eval₂_sub_dvd {A B σ : Type*} [CommSemiring A] [CommRing B]
    (c : A →+* B) (f g : σ → B) (a : B) (h : ∀ i, a ∣ f i-g i)
    (P : MvPolynomial σ A) :
    a ∣ eval₂Hom c f P-eval₂Hom c g P := by
  let I : Ideal B := Ideal.span {a}
  let q := Ideal.Quotient.mk I
  have hh : q.comp (eval₂Hom c f) = q.comp (eval₂Hom c g) := by
    apply MvPolynomial.ringHom_ext
    · simp only [RingHom.comp_apply,eval₂Hom_C,implies_true]
    · intro i
      simpa only [RingHom.comp_apply,eval₂Hom_X'] using
        Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h i))
  have hP : q (eval₂Hom c f P) = q (eval₂Hom c g P) := DFunLike.congr_fun hh P
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hP)

variable {V K : Type*} [LinearOrder V] [Field K]

/-- Merge the two endpoint spinors and leave all spectator variables
literally unchanged. -/
def mergedVariable (e : Bond V) (i : V × Bool) : V × Bool :=
  if i.1=e.hi then (e.lo,i.2) else i

noncomputable def bondDiagonal (e : Bond V) : SpinPoly V K →+* SpinPoly V K :=
  eval₂Hom C (fun i => X (mergedVariable e i))

theorem bondDiagonal_singlet (e : Bond V) :
    bondDiagonal (K:=K) e (singlet e) = 0 := by
  simp [bondDiagonal,mergedVariable,singlet,e.ne,mul_comm]

/-- The other endpoint can be set to zero while the selected variable
is one, so the bond determinant cannot divide that variable. -/
theorem singlet_not_dvd_low_v (e : Bond V) :
    ¬ (singlet e : SpinPoly V K) ∣ X (e.lo,true) := by
  classical
  rintro ⟨Q,hQ⟩
  let f : V × Bool → K := fun i => if i=(e.lo,true) then 1 else 0
  have he := congrArg (eval f) hQ
  have hz : (1:K)=0 := by
    simp [singlet,f,e.ne.symm] at he
  exact one_ne_zero hz

/-- Exact many-variable diagonal kernel on a fixed-degree spin site.
The common right-end spinor is scaled in two ways; the substitutions
differ by exactly the singlet factor on one variable. Primality removes
the auxiliary scale, so no chart or denominator restriction remains. -/
theorem bondDiagonal_kernel_iff (e : Bond V) {ψ : SpinPoly V K} {z : ℕ}
    (hψ : IsWeightedHomogeneous (siteWeight e.hi) ψ z) :
    bondDiagonal e ψ = 0 ↔ singlet e ∣ ψ := by
  constructor
  · intro hz
    let f (i : V × Bool) : SpinPoly V K :=
      (X (e.hi,true))^(siteWeight e.hi i) * X (mergedVariable e i)
    let g (i : V × Bool) : SpinPoly V K :=
      (X (e.lo,true))^(siteWeight e.hi i) * X i
    have hfg (i : V × Bool) : singlet e ∣ f i-g i := by
      rcases i with ⟨v,b⟩
      by_cases hv : v=e.hi
      · subst v
        cases b
        · have he : f (e.hi,false)-g (e.hi,false) = singlet e := by
            simp [f,g,siteWeight,mergedVariable,singlet,mul_comm]
          exact he ▸ dvd_rfl
        · have he : f (e.hi,true)-g (e.hi,true) = 0 := by
            simp [f,g,siteWeight,mergedVariable,mul_comm]
          exact he ▸ dvd_zero _
      · simp [f,g,siteWeight,mergedVariable,hv]
    have hF : eval₂Hom C f ψ = 0 := by
      change eval₂Hom C (fun i => X (e.hi,true)^(siteWeight e.hi i) *
        X (mergedVariable e i)) ψ = 0
      rw [weighted_eval_scale C _ _ _ hψ]
      change X (e.hi,true)^z * bondDiagonal e ψ = 0
      rw [hz,mul_zero]
    have hG : eval₂Hom C g ψ = X (e.lo,true)^z * ψ := by
      change eval₂Hom C (fun i => X (e.lo,true)^(siteWeight e.hi i) * X i) ψ = _
      rw [weighted_eval_scale C _ _ _ hψ]
      change X (e.lo,true)^z * eval₂ C X ψ = _
      rw [eval₂_eta]
    have he := eval₂_sub_dvd C f g (singlet e) hfg ψ
    rw [hF,hG,zero_sub,dvd_neg] at he
    exact ((singlet_prime K e).dvd_mul.mp he).resolve_left
      (fun h => singlet_not_dvd_low_v e ((singlet_prime K e).dvd_of_dvd_pow h))
  · rintro ⟨Q,hQ⟩
    rw [hQ,map_mul,bondDiagonal_singlet,zero_mul]

/-- The entire finite system of bond diagonal conditions is equivalent
to factoring out the exact valence-bond product. The remaining form
has degree z minus internal degree at each site and contains no
variable of a fully matched site. -/
theorem common_diagonal_kernel {z : ℕ} (E : Finset (Bond V)) (ψ : SpinPoly V K)
    (hψ₀ : ψ ≠ 0) (hψ : ∀ v, IsWeightedHomogeneous (siteWeight v) ψ z) :
    (∀ e ∈ E, bondDiagonal e ψ = 0) ↔
      ∃ Q : SpinPoly V K, ψ = bondProduct K E * Q ∧
        (∀ v, internalDegree E v ≤ z ∧
          IsWeightedHomogeneous (siteWeight v) Q (z-internalDegree E v)) ∧
        (∀ v, internalDegree E v = z → ∀ b : Bool, (v,b) ∉ Q.vars) := by
  constructor
  · intro h
    exact valence_bond_factorization E z ψ hψ₀ hψ
      (fun e he => (bondDiagonal_kernel_iff e (hψ e.hi)).mp (h e he))
  · rintro ⟨Q,hQ,_,_⟩ e he
    exact (bondDiagonal_kernel_iff e (hψ e.hi)).mpr
      ((bondProduct_dvd_iff E ψ).mp ⟨Q,hQ⟩ e he)

/-- The same linear spinor change of basis at every site. In
particular this includes the simultaneous SU(2) action. -/
noncomputable def spinorChange (A : Matrix Bool Bool K) : SpinPoly V K →+* SpinPoly V K :=
  eval₂Hom C (fun i => ∑ b : Bool, C (A i.2 b)*X (i.1,b))

theorem bondDiagonal_equivariant (e : Bond V) (A : Matrix Bool Bool K) :
    (bondDiagonal e).comp (spinorChange A) = (spinorChange A).comp (bondDiagonal e) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [spinorChange,bondDiagonal]
  · intro i
    simp only [RingHom.comp_apply,spinorChange,bondDiagonal,eval₂Hom_X',map_sum,map_mul,eval₂Hom_C]
    apply sum_congr rfl
    intro b _
    rcases i with ⟨v,c⟩
    by_cases hv : v = e.hi <;> simp [mergedVariable,hv]

/-- Lift every basis form of the doubled spin to bidegree (z,z)
before the two endpoint spinors are identified. -/
theorem bondDiagonal_basis_lift (e : Bond V) (z k : ℕ) (hk : k ≤ 2*z) :
    ∃ P : SpinPoly V K,
      IsWeightedHomogeneous (siteWeight e.lo) P z ∧
      IsWeightedHomogeneous (siteWeight e.hi) P z ∧
      bondDiagonal e P = X (e.lo,false)^k * X (e.lo,true)^(2*z-k) := by
  let a := k-z
  let b := min k z
  have ha : a ≤ z := by dsimp [a]; omega
  have hb : b ≤ z := min_le_right _ _
  have hab : a+b=k := by dsimp [a,b]; omega
  let L : SpinPoly V K := X (e.lo,false)^a * X (e.lo,true)^(z-a)
  let H : SpinPoly V K := X (e.hi,false)^b * X (e.hi,true)^(z-b)
  refine ⟨L*H,?_,?_,?_⟩
  · have hl := ((isWeightedHomogeneous_X K (siteWeight e.lo) (e.lo,false)).pow a).mul
      ((isWeightedHomogeneous_X K (siteWeight e.lo) (e.lo,true)).pow (z-a))
    have hh := ((isWeightedHomogeneous_X K (siteWeight e.lo) (e.hi,false)).pow b).mul
      ((isWeightedHomogeneous_X K (siteWeight e.lo) (e.hi,true)).pow (z-b))
    simpa [L,H,siteWeight,e.ne.symm,nsmul_eq_mul,Nat.add_sub_of_le ha] using hl.mul hh
  · have hl := ((isWeightedHomogeneous_X K (siteWeight e.hi) (e.lo,false)).pow a).mul
      ((isWeightedHomogeneous_X K (siteWeight e.hi) (e.lo,true)).pow (z-a))
    have hh := ((isWeightedHomogeneous_X K (siteWeight e.hi) (e.hi,false)).pow b).mul
      ((isWeightedHomogeneous_X K (siteWeight e.hi) (e.hi,true)).pow (z-b))
    simpa [L,H,siteWeight,e.ne,nsmul_eq_mul,Nat.add_sub_of_le hb] using hl.mul hh
  · simp only [L,H,bondDiagonal,map_mul,map_pow,eval₂Hom_X',mergedVariable,e.ne,if_false,if_pos]
    calc
      _ = (X (e.lo,false)^(a+b) * X (e.lo,true)^(z-a+(z-b)) : SpinPoly V K) := by
        rw [pow_add,pow_add]
        ac_rfl
      _ = _ := by rw [hab,show z-a+(z-b)=2*z-k by omega]

#print axioms bondDiagonal_kernel_iff
#print axioms common_diagonal_kernel
#print axioms bondDiagonal_equivariant
#print axioms bondDiagonal_basis_lift

end AKLT.ManySite
