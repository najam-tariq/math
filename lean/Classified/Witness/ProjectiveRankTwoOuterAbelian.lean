module

public import Witness.ProjectiveRankTwoTriples
public import Witness.SolvableQuotient
public import Witness.AlternatingSixOuter
public import Mathlib.FieldTheory.Finite.Extension

set_option backward.privateInPublic true

@[expose] public section

open scoped MatrixGroups

namespace HS.AlmostSimple.RankTwo

variable {K : Type*} [Field K] [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]

private theorem fieldAut_as_pow (p : ℕ) [Fact p.Prime] [CharP K p] (e : K ≃+* K) :
    ∃ i : ℕ, ∀ x : K, e x = x^(p^i) := by
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  let u : K ≃ₐ[ZMod p] K := { e with
    commutes' := by
      intro x
      obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
      rw [map_intCast (algebraMap (ZMod p) K)]
      exact map_intCast e k }
  obtain ⟨i,hi⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod p) p K u
  exact ⟨i,fun x => by have hx := hi x; rw [Nat.card_zmod] at hx; exact hx⟩

private theorem fieldAut_comm (p : ℕ) [Fact p.Prime] [CharP K p]
    (e f : K ≃+* K) (x : K) : e (f x) = f (e x) := by
  obtain ⟨i,hi⟩ := fieldAut_as_pow p e
  obtain ⟨j,hj⟩ := fieldAut_as_pow p f
  calc
    _ = (x^(p^j))^(p^i) := by rw [hi (f x),hj x]
    _ = (x^(p^i))^(p^j) := by rw [← pow_mul,← pow_mul,mul_comm]
    _ = _ := by rw [hj (e x),hi x]

/-- Field automorphisms act trivially on the square classes of a finite
field. In odd characteristic use their odd-power description. -/
private theorem fieldAut_preserves_square_class (p : ℕ) [Fact p.Prime] [CharP K p]
    (e : K ≃+* K) (a : Kˣ) : ∃ b : Kˣ, e (a:K) = ((b:K)^2)*(a:K) := by
  by_cases h2 : p = 2
  · have hz : (2:K) = 0 := (CharP.cast_eq_zero_iff K p 2).mpr (by rw [h2])
    have hn (x : K) : -x = x := by
      apply neg_eq_iff_add_eq_zero.mpr
      rw [← two_mul,hz,zero_mul]
    have hi : Function.Injective (fun x : K => x^2) := by
      intro x y h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
      · exact he
      · simpa [hn] using he
    obtain ⟨t,ht⟩ := Finite.surjective_of_injective hi (e (a:K)/(a:K))
    change t^2 = e (a:K)/(a:K) at ht
    have ht0 : t ≠ 0 := by
      intro h
      have ha := div_ne_zero ((map_ne_zero e).mpr a.ne_zero) a.ne_zero
      exact ha (by simpa [h] using ht.symm)
    exact ⟨Units.mk0 t ht0,by
      change e (a:K) = t^2*(a:K)
      rw [ht,div_mul_cancel₀ _ a.ne_zero]⟩
  · obtain ⟨i,hi⟩ := fieldAut_as_pow p e
    have hOdd : Odd p := (Fact.out : Nat.Prime p).eq_two_or_odd'.resolve_left h2
    obtain ⟨k,hk⟩ := hOdd.pow (n:=i)
    refine ⟨a^k,?_⟩
    change p^i = 2*k+1 at hk
    rw [hi,hk,pow_add,pow_one,Units.val_pow_eq_pow_val,← pow_mul,mul_comm k 2]

private theorem same_projective_automorphism (p : ℕ) [Fact p.Prime] [CharP K p]
    {u v : MulAut (PSL(2,K))}
    (hI : automorphismPerm (p:=p) u (infinity K) = automorphismPerm (p:=p) v (infinity K))
    (hA : ∀ x : K, automorphismPerm (p:=p) u (affine x) = automorphismPerm (p:=p) v (affine x)) :
    u = v := by
  apply automorphismPerm_injective (p:=p)
  apply Equiv.ext
  intro x
  rcases line_cases x with rfl | ⟨t,rfl⟩
  · exact hI
  · exact hA t

private theorem scaleLift_mul (p : ℕ) [Fact p.Prime] [CharP K p] (a b : Kˣ) :
    scaleLift (a*b) = scaleLift a * scaleLift b := by
  apply same_projective_automorphism p
  · simp only [automorphismPerm_mul (p:=p),Equiv.Perm.mul_apply,
      (pointPerm_scaleLift (p:=p) _).1]
  · intro x
    simp only [automorphismPerm_mul (p:=p),Equiv.Perm.mul_apply,
      (pointPerm_scaleLift (p:=p) _).2,Units.val_mul,mul_assoc]

private theorem squareScale_inner (p : ℕ) [Fact p.Prime] [CharP K p] (b : Kˣ) :
    scaleLift (b^2) = MulAut.conj (toProjective K (diagonal b)) := by
  apply same_projective_automorphism p
  · rw [(pointPerm_scaleLift (p:=p) _).1,pointPerm_inner (p:=p),projective_smul,act_diagonal_infinity]
  · intro x
    rw [(pointPerm_scaleLift (p:=p) _).2,pointPerm_inner (p:=p),projective_smul,act_diagonal_affine,
      Units.val_pow_eq_pow_val]

private theorem ringLifts_commute (p : ℕ) [Fact p.Prime] [CharP K p]
    (e f : K ≃+* K) : Commute (ringLift e) (ringLift f) := by
  apply same_projective_automorphism p
  · simp only [automorphismPerm_mul (p:=p),Equiv.Perm.mul_apply,
      (pointPerm_ringLift (p:=p) _).1]
  · intro x
    simp only [automorphismPerm_mul (p:=p),Equiv.Perm.mul_apply,(pointPerm_ringLift (p:=p) _).2]
    rw [fieldAut_comm p e f x]

private theorem ringLift_mul_scaleLift (p : ℕ) [Fact p.Prime] [CharP K p]
    (e : K ≃+* K) (a b : Kˣ) (hb : e (a:K) = ((b:K)^2)*(a:K)) :
    ringLift e * scaleLift a = scaleLift (b^2*a) * ringLift e := by
  apply same_projective_automorphism p
  · simp only [automorphismPerm_mul (p:=p),Equiv.Perm.mul_apply,
      (pointPerm_ringLift (p:=p) _).1,(pointPerm_scaleLift (p:=p) _).1]
  · intro x
    simp only [automorphismPerm_mul (p:=p),Equiv.Perm.mul_apply,(pointPerm_ringLift (p:=p) _).2,
      (pointPerm_scaleLift (p:=p) _).2,map_mul,hb,Units.val_mul,Units.val_pow_eq_pow_val]

private def outerProjection (K : Type*) [Field K] : MulAut (PSL(2,K)) →* OuterAut (PSL(2,K)) :=
  QuotientGroup.mk' (innerAut (PSL(2,K)))

omit [Finite K] in
private theorem outerProjection_inner (g : PSL(2,K)) :
    outerProjection K (MulAut.conj g) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨g,rfl⟩

/-- Rank-two outer automorphisms over finite fields commute. This uses
the actual decomposition into inner, scaling and field automorphisms,
not an inference of solvability from cardinality. -/
theorem pslTwo_outer_isMulCommutative (p : ℕ) [Fact p.Prime] [CharP K p] :
    IsMulCommutative (OuterAut (PSL(2,K))) := by
  let π := outerProjection K
  let s (a : Kˣ) := π (scaleLift a)
  let r (e : K ≃+* K) := π (ringLift e)
  have hdecomp (x : OuterAut (PSL(2,K))) : ∃ a e, x = s a * r e := by
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (innerAut (PSL(2,K))) x
    obtain ⟨g,a,e,hu⟩ := projective_aut_factorization p u
    refine ⟨a,e,?_⟩
    change π u = π (scaleLift a)*π (ringLift e)
    rw [hu,map_mul,map_mul,outerProjection_inner,one_mul]
  have hss (a b : Kˣ) : Commute (s a) (s b) := by
    show s a * s b = s b * s a
    unfold s
    rw [← map_mul,← map_mul,← scaleLift_mul p a b,← scaleLift_mul p b a,mul_comm a b]
  have hrr (e f : K ≃+* K) : Commute (r e) (r f) :=
    (ringLifts_commute p e f).map π
  have hsr (a : Kˣ) (e : K ≃+* K) : Commute (s a) (r e) := by
    obtain ⟨b,hb⟩ := fieldAut_preserves_square_class p e a
    symm
    show r e * s a = s a * r e
    unfold r s
    rw [← map_mul,ringLift_mul_scaleLift p e a b hb,
      scaleLift_mul p, squareScale_inner p,map_mul,map_mul,outerProjection_inner,one_mul]
  refine ⟨⟨fun x y => ?_⟩⟩
  obtain ⟨a,e,rfl⟩ := hdecomp x
  obtain ⟨b,f,rfl⟩ := hdecomp y
  exact ((hss a b).mul_right (hsr a f)).mul_left ((hsr b e).symm.mul_right (hrr e f))

/-- Consequently the quotient by an identified self-centralizing
rank-two socle satisfies the same coset-index repetition statement. -/
theorem pslTwo_socle_quotient_repetition
    {K : Type} [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) :
    CosetIndexRepetition (G ⧸ N) := by
  letI := pslTwo_outer_isMulCommutative (K:=K) p
  let o := outerAutCongr e
  letI : Group.IsSolvable (OuterAut N) := Group.isSolvable_of_isSolvable_injective (f:=o.toMonoidHom) o.injective
  letI := quotient_solvable_of_outer N hC
  exact cosetIndexRepetition_of_solvable (G ⧸ N)

#print axioms pslTwo_outer_isMulCommutative
#print axioms pslTwo_socle_quotient_repetition

end HS.AlmostSimple.RankTwo
