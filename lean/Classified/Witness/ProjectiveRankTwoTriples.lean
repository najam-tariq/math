module

public import Witness.ProjectiveRankTwoLift
public import Mathlib.Data.Fintype.CardEmbedding

set_option backward.privateInPublic true

@[expose] public section

open scoped MatrixGroups

namespace HS.AlmostSimple.RankTwo

variable {K : Type*} [Field K] [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]

abbrev OrderedProjectiveTriple (K : Type*) [Field K] := Fin 3 ↪ Line K

private def baseTriple : OrderedProjectiveTriple K where
  toFun := ![infinity K,affine (0:K),affine (1:K)]
  inj' := by
    have h01 : affine (0:K) ≠ affine 1 := affine_injective.ne zero_ne_one
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [h01,Ne.symm h01,affine_ne_infinity,Ne.symm (affine_ne_infinity (0:K)),
        Ne.symm (affine_ne_infinity (1:K))] at h ⊢

@[reducible] private noncomputable def tripleAction : MulAction (MulAut (PSL(2,K))) (OrderedProjectiveTriple K) where
  smul f t := t.trans (automorphismPerm (p:=p) f).toEmbedding
  one_smul t := by
    ext i
    change automorphismPerm (p:=p) (1 : MulAut (PSL(2,K))) (t i) = t i
    rw [automorphismPerm_one (K:=K) (p:=p)]
    rfl
  mul_smul f g t := by
    ext i
    change automorphismPerm (p:=p) (f*g) (t i) = automorphismPerm (p:=p) f (automorphismPerm (p:=p) g (t i))
    rw [automorphismPerm_mul (p:=p) f g]
    rfl

private noncomputable def tripleFix : Subgroup (MulAut (PSL(2,K))) :=
  letI := tripleAction (K:=K) (p:=p)
  MulAction.stabilizer (MulAut (PSL(2,K))) (baseTriple (K:=K))

private theorem tripleFix_iff (f : MulAut (PSL(2,K))) : f ∈ tripleFix (p:=p) ↔
    automorphismPerm (p:=p) f (infinity K) = infinity K ∧
    automorphismPerm (p:=p) f (affine (0:K)) = affine 0 ∧ automorphismPerm (p:=p) f (affine (1:K)) = affine 1 := by
  letI := tripleAction (K:=K) (p:=p)
  change f • baseTriple = baseTriple ↔ _
  refine ⟨fun h => ⟨?_,?_,?_⟩,fun ⟨hi,hz,ho⟩ => ?_⟩
  · exact congrArg (fun t : OrderedProjectiveTriple K => t 0) h
  · exact congrArg (fun t : OrderedProjectiveTriple K => t 1) h
  · exact congrArg (fun t : OrderedProjectiveTriple K => t 2) h
  · ext i
    fin_cases i
    · exact hi
    · exact hz
    · exact ho

private noncomputable def tripleFixEquivFieldAut : tripleFix (K:=K) (p:=p) ≃ (K ≃+* K) where
  toFun f :=
    let h := (tripleFix_iff (p:=p) f.val).mp f.property
    normalizedFieldEquiv (p:=p) f.val h.1 h.2.1 h.2.2
  invFun e := ⟨ringLift e,(tripleFix_iff (p:=p) (ringLift e)).mpr
    ⟨(pointPerm_ringLift (p:=p) e).1,
      by rw [(pointPerm_ringLift (p:=p) e).2, map_zero],
      by rw [(pointPerm_ringLift (p:=p) e).2, map_one]⟩⟩
  left_inv f := by
    obtain ⟨hi,hz,ho⟩ := (tripleFix_iff (p:=p) f.val).mp f.property
    apply Subtype.ext
    apply automorphismPerm_injective (p:=p)
    apply Equiv.ext
    intro x
    change automorphismPerm (p:=p) (ringLift (normalizedFieldEquiv f.val hi hz ho)) x = automorphismPerm (p:=p) f.val x
    rcases line_cases x with rfl | ⟨t,rfl⟩
    · rw [(pointPerm_ringLift (p:=p) _).1,hi]
    · rw [(pointPerm_ringLift (p:=p) _).2,normalizedFieldEquiv_spec]
  right_inv e := by
    apply RingEquiv.ext
    intro x
    apply affine_injective
    change affine (normalizedFieldEquiv (ringLift e) _ _ _ x) = affine (e x)
    rw [normalizedFieldEquiv_spec,(pointPerm_ringLift (p:=p) _).2]

private theorem triple_moves_by_inner_scale (t : OrderedProjectiveTriple K) :
    letI := tripleAction (K:=K) (p:=p)
    ∃ m : PSL(2,K), ∃ a : Kˣ, (MulAut.conj m * scaleLift a) • baseTriple = t := by
  letI := tripleAction (K:=K) (p:=p)
  obtain ⟨g,hgI,hg0⟩ := exists_move_pair (Ne.symm (affine_ne_infinity (0:K)))
    (t.injective.ne (by decide : (0:Fin 3) ≠ 1))
  let m := toProjective K g
  have hI : m • infinity K = t 0 := hgI
  have h0 : m • affine (0:K) = t 1 := hg0
  let z := m⁻¹ • t 2
  have hcancel : m • z = t 2 := smul_inv_smul _ _
  have hn : z ≠ infinity K := by
    intro h
    apply t.injective.ne (by decide : (0:Fin 3) ≠ 2)
    rwa [h,hI] at hcancel
  obtain ⟨a,ha⟩ := (line_cases z).resolve_left hn
  have ha0 : a ≠ 0 := by
    intro h
    apply t.injective.ne (by decide : (1:Fin 3) ≠ 2)
    rwa [ha,h,h0] at hcancel
  let A := Units.mk0 a ha0
  refine ⟨m,A,?_⟩
  ext i
  change automorphismPerm (p:=p) (MulAut.conj m * scaleLift A) (baseTriple i) = t i
  rw [automorphismPerm_mul (p:=p),Equiv.Perm.mul_apply,pointPerm_inner (p:=p)]
  fin_cases i
  · change m • automorphismPerm (p:=p) (scaleLift A) (infinity K) = t 0
    rwa [(pointPerm_scaleLift (p:=p) A).1]
  · change m • automorphismPerm (p:=p) (scaleLift A) (affine (0:K)) = t 1
    rwa [(pointPerm_scaleLift (p:=p) A).2,mul_zero]
  · change m • automorphismPerm (p:=p) (scaleLift A) (affine (1:K)) = t 2
    rw [(pointPerm_scaleLift (p:=p) A).2,mul_one]
    change m • affine a = t 2
    rwa [ha] at hcancel

private theorem triple_orbit_all (t : OrderedProjectiveTriple K) :
    letI := tripleAction (K:=K) (p:=p)
    t ∈ MulAction.orbit (MulAut (PSL(2,K))) baseTriple := by
  obtain ⟨m,a,h⟩ := triple_moves_by_inner_scale (p:=p) t
  exact ⟨MulAut.conj m * scaleLift a,h⟩

/-- Every actual projective group automorphism is a product of an inner
automorphism, a projective scaling, and an entrywise field lift. -/
theorem projective_aut_factorization (p : ℕ) [Fact p.Prime] [CharP K p]
    (u : MulAut (PSL(2,K))) :
    ∃ g : PSL(2,K), ∃ a : Kˣ, ∃ σ : K ≃+* K,
      u = MulAut.conj g * scaleLift a * ringLift σ := by
  letI := tripleAction (K:=K) (p:=p)
  let t := u • (baseTriple (K:=K))
  obtain ⟨m,a,h⟩ := triple_moves_by_inner_scale (p:=p) t
  let v := MulAut.conj m * scaleLift a
  have hv : v⁻¹*u ∈ tripleFix (K:=K) (p:=p) := by
    change (v⁻¹*u) • baseTriple = baseTriple
    rw [mul_smul,← show v • (baseTriple (K:=K)) = u • baseTriple from h,inv_smul_smul]
  let x : tripleFix (K:=K) (p:=p) := ⟨v⁻¹*u,hv⟩
  obtain ⟨σ,hσ⟩ := (tripleFixEquivFieldAut (K:=K) (p:=p)).symm.surjective x
  have he : ringLift σ = v⁻¹*u := congrArg Subtype.val hσ
  exact ⟨m,a,σ,by change u = v * ringLift σ; rw [he,mul_inv_cancel_left]⟩

/-- Counting ordered triples of projective points and their exact stabilizer
gives the order of the automorphism group over any finite field. -/
theorem pslTwo_aut_card (p : ℕ) [Fact p.Prime] [CharP K p] :
    Nat.card (MulAut (PSL(2,K))) =
      (Nat.card K * (Nat.card K ^ 2 - 1)) * Nat.card (K ≃+* K) := by
  classical
  letI := tripleAction (K:=K) (p:=p)
  let O := MulAction.orbit (MulAut (PSL(2,K))) (baseTriple (K:=K))
  let e : O ≃ OrderedProjectiveTriple K :=
    ⟨Subtype.val,fun t => ⟨t,triple_orbit_all (p:=p) t⟩,fun _ => rfl,fun _ => rfl⟩
  have hc := (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup
    (MulAut (PSL(2,K))) (baseTriple (K:=K)))).symm
  rw [Nat.card_prod] at hc
  change _ = Nat.card O * Nat.card (tripleFix (K:=K) (p:=p)) at hc
  rw [hc,Nat.card_congr e,Nat.card_congr (tripleFixEquivFieldAut (K:=K) (p:=p))]
  congr 1
  letI : Fintype (Line K) := Fintype.ofFinite _
  letI : Fintype (OrderedProjectiveTriple K) := Fintype.ofFinite _
  change Nat.card (Fin 3 ↪ Line K) = _
  rw [Nat.card_eq_fintype_card (α:=Fin 3 ↪ Line K),Fintype.card_embedding_eq,
    Fintype.card_fin,← Nat.card_eq_fintype_card,projectiveLine_card]
  let q := Nat.card K
  change (q+1).descFactorial 3 = q*(q^2-1)
  have hsub : q+1-2=q-1 := by omega
  have hmul : (q-1)*(q+1)=q^2-1 := by
    rw [Nat.sub_mul,one_mul,Nat.mul_add,mul_one,pow_two]
    omega
  rw [Nat.descFactorial_succ (q+1) 2,Nat.descFactorial_succ (q+1) 1,Nat.descFactorial_one,
    Nat.add_sub_cancel,hsub,← hmul]
  ac_rfl

#print axioms pslTwo_aut_card
#print axioms projective_aut_factorization

end HS.AlmostSimple.RankTwo
