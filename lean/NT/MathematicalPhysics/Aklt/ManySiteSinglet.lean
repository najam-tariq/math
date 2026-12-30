import NT.MathematicalPhysics.Aklt.Singlet
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization

open Finset MvPolynomial
open scoped BigOperators

namespace AKLT
namespace ManySite

/-- Each spin site has two binary-form variables. -/
abbrev SpinPoly (V R : Type*) [CommSemiring R] := MvPolynomial (V × Bool) R

/-- Use the increasing orientation of each physical edge. There are
no loops and a finite edge set cannot count a physical edge twice. -/
@[ext]
structure Bond (V : Type*) [LT V] where
  lo : V
  hi : V
  ordered : lo < hi

theorem Bond.ne {V : Type*} [LinearOrder V] (e : Bond V) : e.lo ≠ e.hi := ne_of_lt e.ordered

variable {V : Type*} [LinearOrder V]
variable {R : Type*} [CommRing R]

noncomputable def singlet (e : Bond V) : SpinPoly V R :=
  X (e.lo,false)*X (e.hi,true) - X (e.lo,true)*X (e.hi,false)

private theorem var_not_dvd {σ : Type*} [Nontrivial R] {i j : σ} (hij : i ≠ j) :
    ¬ (X i : MvPolynomial σ R) ∣ X j := by
  classical
  rintro ⟨p,hp⟩
  let f : σ → R := fun k => if k=j then 1 else 0
  have hh := congrArg (MvPolynomial.eval f) hp
  have hc : (1:R) = 0 := by
    simpa only [map_mul,MvPolynomial.eval_X,f,if_pos rfl,if_neg hij,zero_mul] using hh
  exact one_ne_zero hc

/-- The oriented determinant is irreducible in the full polynomial
ring, including arbitrary spectator sites. -/
theorem singlet_irreducible [IsDomain R] (e : Bond V) :
    Irreducible (singlet e : SpinPoly V R) := by
  classical
  let i : V × Bool := (e.lo,false)
  let j : V × Bool := (e.hi,true)
  let k : V × Bool := (e.lo,true)
  let l : V × Bool := (e.hi,false)
  have hji : i ≠ j := by simp [i,j]
  have hki : i ≠ k := by simp [i,k]
  have hli : i ≠ l := by simpa [i,l] using e.ne
  have hjk : j ≠ k := by simpa [j,k] using e.ne.symm
  have hjl : j ≠ l := by simp [j,l]
  have hterm : i ∉ (-(X k*X l) : SpinPoly V R).vars := by
    intro h
    have h0 : i ∈ (X k*X l : SpinPoly V R).vars := by simpa only [vars_neg] using h
    have h' := vars_mul _ _ h0
    simp [vars_X,hki,hli] at h'
  have hrel : IsRelPrime (X j : SpinPoly V R) (X k*X l) :=
    (MvPolynomial.X_prime (i:=j)).irreducible.isRelPrime_iff_not_dvd.mpr
      (fun hh => ((MvPolynomial.X_prime (i:=j)).dvd_mul.mp hh).elim
        (var_not_dvd hjk) (var_not_dvd hjl))
  have h := MvPolynomial.irreducible_mul_X_add (X j : SpinPoly V R) (-(X k*X l)) i
    (X_ne_zero j) (by simpa [vars_X] using hji) hterm hrel.neg_right
  change Irreducible (X i*X j-X k*X l : SpinPoly V R)
  simpa only [mul_comm (X j : SpinPoly V R) (X i),sub_eq_add_neg] using h

theorem singlet_prime (K : Type*) [Field K] (e : Bond V) :
    Prime (singlet e : SpinPoly V K) :=
  (singlet_irreducible e).prime

/-- Evaluate on a basis spinor at each endpoint of the selected bond,
and zero elsewhere. Its own determinant is one, and any bond with an
endpoint outside the selected bond has determinant zero. -/
def bondTest (K : Type*) [Zero K] [One K] (f : Bond V) (i : V × Bool) : K :=
  if i=(f.lo,false) ∨ i=(f.hi,true) then 1 else 0

theorem eval_bondTest_self (f : Bond V) :
    eval (bondTest R f) (singlet f : SpinPoly V R) = 1 := by
  simp [singlet,bondTest,f.ne,f.ne.symm]

theorem eval_bondTest_zero (e f : Bond V)
    (h : (e.lo ≠ f.lo ∧ e.lo ≠ f.hi) ∨ (e.hi ≠ f.lo ∧ e.hi ≠ f.hi)) :
    eval (bondTest R f) (singlet e : SpinPoly V R) = 0 := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [singlet,bondTest,h₁,h₂]

theorem endpoints_determine (e f : Bond V)
    (hl : e.lo = f.lo ∨ e.lo = f.hi) (hh : e.hi = f.lo ∨ e.hi = f.hi) : e = f := by
  rcases hl with hl|hl <;> rcases hh with hh|hh
  · exact (e.ne (hl.trans hh.symm)).elim
  · exact Bond.ext hl hh
  · have h := e.ordered
    rw [hl,hh] at h
    exact (lt_asymm h f.ordered).elim
  · exact (e.ne (hl.trans hh.symm)).elim

/-- Distinct physical edges cannot contribute associate factors, even
when they meet at a vertex. -/
theorem singlet_not_dvd [Nontrivial R] {e f : Bond V} (h : e ≠ f) :
    ¬ (singlet e : SpinPoly V R) ∣ singlet f := by
  rintro ⟨q,hq⟩
  have he : (e.lo ≠ f.lo ∧ e.lo ≠ f.hi) ∨ (e.hi ≠ f.lo ∧ e.hi ≠ f.hi) := by
    contrapose! h
    exact endpoints_determine _ _ (by tauto) (by tauto)
  have hh := congrArg (eval (bondTest R f)) hq
  rw [map_mul,eval_bondTest_self,eval_bondTest_zero e f he,zero_mul] at hh
  exact one_ne_zero hh

noncomputable def bondProduct (K : Type*) [CommRing K] (E : Finset (Bond V)) :
    SpinPoly V K := ∏ e ∈ E, singlet e

theorem bondProduct_ne_zero (K : Type*) [Field K] (E : Finset (Bond V)) :
    bondProduct K E ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun e _ => (singlet_prime K e).ne_zero

/-- No compatibility condition between the separate divisibility
witnesses is needed: distinct bond primes divide simultaneously
exactly when their literal valence-bond product divides the state. -/
theorem bondProduct_dvd_iff {K : Type*} [Field K] (E : Finset (Bond V))
    (ψ : SpinPoly V K) :
    bondProduct K E ∣ ψ ↔ ∀ e ∈ E, singlet e ∣ ψ := by
  constructor
  · intro h e he
    exact (Finset.dvd_prod_of_mem _ he).trans h
  · intro h
    apply Finset.prod_dvd_of_isRelPrime ?_ h
    intro e _ f _ hef
    exact ((singlet_prime K e).irreducible.isRelPrime_iff_not_dvd).mpr (singlet_not_dvd hef)

/-- Degree at one spin site, grading by both binary variables there. -/
def siteWeight (v : V) (x : V × Bool) : ℕ :=
  if x.1 = v then 1 else 0

def incidence (e : Bond V) (v : V) : ℕ :=
  if v = e.lo ∨ v = e.hi then 1 else 0

def internalDegree (E : Finset (Bond V)) (v : V) : ℕ :=
  (E.filter (fun e => v = e.lo ∨ v = e.hi)).card

theorem internalDegree_eq_sum (E : Finset (Bond V)) (v : V) :
    internalDegree E v = ∑ e ∈ E, incidence e v := by
  rw [internalDegree,card_eq_sum_ones,sum_filter]
  rfl

theorem singlet_site_degree (K : Type*) [CommRing K] (e : Bond V) (v : V) :
    IsWeightedHomogeneous (siteWeight v) (singlet e : SpinPoly V K) (incidence e v) := by
  have h (b c : Bool) :
      siteWeight v (e.lo,b)+siteWeight v (e.hi,c) = incidence e v := by
    by_cases h₁ : v = e.lo
    · subst v
      simp [siteWeight,incidence,e.ne.symm]
    · by_cases h₂ : v = e.hi
      · subst v
        simp [siteWeight,incidence,e.ne]
      · simp [siteWeight,incidence,h₁,h₂,Ne.symm h₁,Ne.symm h₂]
  have hm (b c : Bool) :
      IsWeightedHomogeneous (siteWeight v)
        (X (e.lo,b) * X (e.hi,c) : SpinPoly V K) (incidence e v) :=
    h b c ▸ (isWeightedHomogeneous_X K (siteWeight v) (e.lo,b)).mul
      (isWeightedHomogeneous_X K (siteWeight v) (e.hi,c))
  unfold singlet
  exact (weightedHomogeneousSubmodule K (siteWeight v) (incidence e v)).sub_mem
    (hm false true) (hm true false)

theorem bondProduct_site_degree (K : Type*) [CommRing K] (E : Finset (Bond V)) (v : V) :
    IsWeightedHomogeneous (siteWeight v) (bondProduct K E) (internalDegree E v) := by
  rw [internalDegree_eq_sum,bondProduct]
  exact IsWeightedHomogeneous.prod E singlet (fun e => incidence e v)
    (fun e _ => singlet_site_degree K e v)

omit [LinearOrder V] in
/-- Multiplication by a nonzero homogeneous factor cannot cancel a
nonzero component of the other factor, since the latter has its
own distinct shifted grade. Work with the actual graded ring. -/
theorem subtract_site_degree_of_product {K : Type*} [Field K] {w : V × Bool → ℕ}
    {P Q : SpinPoly V K} {a z : ℕ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hp : IsWeightedHomogeneous w P a) (hpq : IsWeightedHomogeneous w (P*Q) z) :
    a ≤ z ∧ IsWeightedHomogeneous w Q (z-a) := by
  classical
  letI := weightedGradedAlgebra K w
  have hshift (j : ℕ) :
      weightedHomogeneousComponent w (a+j) (P*Q) =
        P*weightedHomogeneousComponent w j Q := by
    have h := DirectSum.coe_decompose_mul_add_of_left_mem
      (weightedHomogeneousSubmodule K w) (i:=a) (j:=j) (a:=P) (b:=Q) hp
    change (((weightedDecomposition K w).decompose' (P*Q) (a+j) : _) :
      SpinPoly V K) = P*((weightedDecomposition K w).decompose' Q j : SpinPoly V K) at h
    simpa only [weightedDecomposition.decompose'_apply] using h
  have hexp :
      ∀ d ∈ Q.support, a+Finsupp.weight w d = z := by
    intro d hd
    let j := Finsupp.weight w d
    have hne : weightedHomogeneousComponent w j Q ≠ 0 := by
      intro he
      have hz := congrArg (coeff d) he
      simp [coeff_weightedHomogeneousComponent,j] at hz
      exact (mem_support_iff.mp hd) hz
    by_contra hn
    have hs := hshift j
    rw [hpq.weightedHomogeneousComponent_ne (a+j) hn] at hs
    exact mul_ne_zero hP hne hs.symm
  obtain ⟨d,hd⟩ : Q.support.Nonempty := support_nonempty.mpr hQ
  have hde := hexp d hd
  exact ⟨by omega,fun d hd => by have h := hexp d (mem_support_iff.mpr hd); omega⟩

theorem siteDegree_zero_not_mem_vars {K : Type*} [Field K] {Q : SpinPoly V K} {v : V}
    (hQ : IsWeightedHomogeneous (siteWeight v) Q 0) (b : Bool) :
    (v,b) ∉ Q.vars := by
  classical
  intro hv
  obtain ⟨d,hd,hb⟩ := (mem_vars _).mp hv
  have h0 := hQ (mem_support_iff.mp hd)
  rw [Finsupp.weight_apply,Finsupp.sum] at h0
  have hle : d (v,b) ≤ ∑ i ∈ d.support, d i • siteWeight v i := by
    simpa [siteWeight] using
      (Finset.single_le_sum (f:=fun i => d i • siteWeight v i)
        (fun i _ => Nat.zero_le _) hb)
  exact Finsupp.mem_support_iff.mp hb (by omega)

/-- For the actual product over all internal edges, the quotient has
precisely the unused degree at each spin, and no variables at a fully
matched site. This is the algebraic boundary restriction underlying
the later coherent-state integral. -/
theorem valence_bond_factorization {K : Type*} [Field K] (E : Finset (Bond V))
    (z : ℕ) (ψ : SpinPoly V K) (hψ₀ : ψ ≠ 0)
    (hψ : ∀ v, IsWeightedHomogeneous (siteWeight v) ψ z)
    (hedge : ∀ e ∈ E, singlet e ∣ ψ) :
    ∃ Q : SpinPoly V K, ψ = bondProduct K E * Q ∧
      (∀ v, internalDegree E v ≤ z ∧
        IsWeightedHomogeneous (siteWeight v) Q (z-internalDegree E v)) ∧
      (∀ v, internalDegree E v = z → ∀ b : Bool, (v,b) ∉ Q.vars) := by
  obtain ⟨Q,hQ⟩ := (bondProduct_dvd_iff E ψ).mpr hedge
  have hQ₀ : Q ≠ 0 := fun he => hψ₀ (by simp [hQ,he])
  have hdegree (v : V) := subtract_site_degree_of_product (bondProduct_ne_zero K E) hQ₀
    (bondProduct_site_degree K E v) (hQ ▸ hψ v)
  refine ⟨Q,hQ,hdegree,?_⟩
  intro v hv b
  have he := (hdegree v).2
  rw [hv,Nat.sub_self] at he
  exact siteDegree_zero_not_mem_vars he b

#print axioms singlet_prime
#print axioms bondProduct_dvd_iff
#print axioms valence_bond_factorization

end ManySite
end AKLT
