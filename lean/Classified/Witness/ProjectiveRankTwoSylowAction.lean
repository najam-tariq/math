module

public import Witness.ProjectiveRankTwoSylow

set_option backward.privateInPublic true

@[expose] public section

open scoped MatrixGroups Pointwise

namespace HS.AlmostSimple.RankTwo

variable {K : Type*} [Field K]
variable [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]

private abbrev Aut := MulAut (PSL(2,K))
private abbrev Sylows := Sylow p (PSL(2,K))

omit [Finite K] in
private theorem conjugate_translation_mem {g : PSL(2,K)} (hg : g • infinity K = infinity K)
    {u : PSL(2,K)} (hu : u ∈ projectiveUpperRoot K) :
    g*u*g⁻¹ ∈ projectiveUpperRoot K := by
  obtain ⟨m,rfl⟩ := toProjective_surjective g
  obtain ⟨a,rfl⟩ := mem_projectiveUpperRoot.mp hu
  have hz := lower_entry_eq_zero_of_fix m hg
  have he := upperTriangular_mul_upper m hz a
  simp only [← map_mul,← map_inv]
  rw [he,mul_inv_cancel_right]
  exact mem_projectiveUpperRoot.mpr ⟨_,rfl⟩

private theorem smul_upperSylow_of_fix {g : PSL(2,K)} (hg : g • infinity K = infinity K) :
    g • projectiveUpperSylow (K:=K) p = projectiveUpperSylow p := by
  apply Sylow.smul_eq_iff_mem_normalizer.mpr
  change g ∈ Subgroup.normalizer (projectiveUpperRoot K : Set (PSL(2,K)))
  apply Subgroup.mem_normalizer_iff.mpr
  intro u
  refine ⟨conjugate_translation_mem hg,fun hu => ?_⟩
  have hi : g⁻¹ • infinity K = infinity K := by
    calc
      g⁻¹ • infinity K = g⁻¹ • (g • infinity K) := congrArg (g⁻¹ • ·) hg.symm
      _ = _ := inv_smul_smul _ _
  have h := conjugate_translation_mem hi hu
  simpa [_root_.mul_assoc] using h

omit [Finite K] [Fact (Nat.Prime p)] [CharP K p] in
private theorem fixed_by_conjugate_iff (P : Sylows (K:=K) (p:=p)) (g : PSL(2,K)) (x : Line K) :
    (∀ z ∈ g • P, z • x = x) ↔ ∀ z ∈ P, z • (g⁻¹ • x) = g⁻¹ • x := by
  constructor
  · intro hf u hu
    have hm : g*u*g⁻¹ ∈ g • P :=
      Subgroup.smul_mem_pointwise_smul u (MulAut.conj g) P.toSubgroup hu
    have h := hf _ hm
    simp only [mul_smul] at h
    simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) h
  · intro hf z hz
    change z ∈ P.toSubgroup.map (MulAut.conj g).toMonoidHom at hz
    obtain ⟨u,hu,rfl⟩ := hz
    change (g*u*g⁻¹) • x = x
    simp only [mul_smul]
    rw [hf u hu,smul_inv_smul]

theorem characteristicSylow_has_unique_fixed_point (P : Sylows (K:=K) (p:=p)) :
    ∃! x : Line K, ∀ g ∈ P, g • x = x := by
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq (PSL(2,K)) (projectiveUpperSylow p) P
  refine ⟨g • infinity K,?_,?_⟩
  · apply (fixed_by_conjugate_iff _ _ _).mpr
    rw [inv_smul_smul]
    exact (fixed_by_projectiveUpperRoot_iff (infinity K)).mpr rfl
  · intro x hx
    have h := (fixed_by_conjugate_iff _ _ _).mp hx
    have he := (fixed_by_projectiveUpperRoot_iff _).mp h
    simpa only [smul_inv_smul] using congrArg (g • ·) he

noncomputable def characteristicSylow_point (P : Sylows (K:=K) (p:=p)) : Line K :=
  (characteristicSylow_has_unique_fixed_point P).choose

private theorem characteristicSylow_point_fixed (P : Sylows (K:=K) (p:=p)) :
    ∀ g ∈ P, g • characteristicSylow_point P = characteristicSylow_point P :=
  (characteristicSylow_has_unique_fixed_point P).choose_spec.1

theorem characteristicSylow_point_base :
    characteristicSylow_point (projectiveUpperSylow (K:=K) p) = infinity K :=
  (fixed_by_projectiveUpperRoot_iff _).mp (characteristicSylow_point_fixed (projectiveUpperSylow (K:=K) p))

theorem characteristicSylow_point_smul (P : Sylows (K:=K) (p:=p)) (g : PSL(2,K)) :
    characteristicSylow_point (g • P) = g • characteristicSylow_point P := by
  symm
  apply (characteristicSylow_has_unique_fixed_point (g • P)).choose_spec.2
  apply (fixed_by_conjugate_iff _ _ _).mpr
  simpa only [inv_smul_smul] using characteristicSylow_point_fixed P

/-- The characteristic Sylow subgroups correspond equivariantly, by
their unique fixed lines, to the points of the literal projective line. -/
noncomputable def characteristicSylow_equiv_line : Sylows (K:=K) (p:=p) ≃ Line K := by
  let S := projectiveUpperSylow (K:=K) p
  refine Equiv.ofBijective characteristicSylow_point ⟨?_,?_⟩
  · intro P Q h
    obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq (PSL(2,K)) S P
    obtain ⟨f,rfl⟩ := MulAction.exists_smul_eq (PSL(2,K)) S Q
    change characteristicSylow_point (g • S) = characteristicSylow_point (f • S) at h
    rw [characteristicSylow_point_smul,characteristicSylow_point_smul,characteristicSylow_point_base] at h
    have he : (g⁻¹*f) • infinity K = infinity K := by
      rw [mul_smul,← h,inv_smul_smul]
    have hh := smul_upperSylow_of_fix (p:=p) he
    have hgoal := congrArg (g • ·) hh
    change g • ((g⁻¹*f) • S) = g • S at hgoal
    rw [← mul_smul,mul_inv_cancel_left] at hgoal
    exact hgoal.symm
  · intro x
    obtain ⟨g,hg⟩ := exists_move_infinity x
    refine ⟨toProjective K g • S,?_⟩
    change characteristicSylow_point (toProjective K g • S) = x
    rwa [characteristicSylow_point_smul,characteristicSylow_point_base,projective_smul]

theorem characteristicSylow_card :
    Nat.card (Sylows (K:=K) (p:=p)) = Nat.card K + 1 :=
  (Nat.card_congr characteristicSylow_equiv_line).trans (projectiveLine_card K)

omit [Finite K] [Fact (Nat.Prime p)] [CharP K p] in
private theorem aut_smul_conj (f : Aut (K:=K)) (g : PSL(2,K)) (P : Sylows (K:=K) (p:=p)) :
    f • (g • P) = f g • (f • P) := by
  apply Sylow.ext
  change (P.toSubgroup.map (MulAut.conj g).toMonoidHom).map f.toMonoidHom =
    (P.toSubgroup.map f.toMonoidHom).map (MulAut.conj (f g)).toMonoidHom
  rw [Subgroup.map_map,Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

/-- Transport the automorphism action on Sylow subgroups to the actual
projective line. -/
noncomputable def automorphismPerm (f : Aut (K:=K)) : Equiv.Perm (Line K) :=
  characteristicSylow_equiv_line.symm.trans
    ((MulAction.toPermHom (Aut (K:=K)) (Sylows (K:=K) (p:=p)) f).trans characteristicSylow_equiv_line)

theorem automorphismPerm_point (f : Aut (K:=K)) (P : Sylows (K:=K) (p:=p)) :
    automorphismPerm (p:=p) f (characteristicSylow_point P) = characteristicSylow_point (f • P) := by
  change characteristicSylow_equiv_line
    (f • (characteristicSylow_equiv_line (K:=K) (p:=p)).symm
      (characteristicSylow_equiv_line P)) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem automorphismPerm_smul (f : Aut (K:=K)) (g : PSL(2,K)) (x : Line K) :
    automorphismPerm (p:=p) f (g • x) = f g • automorphismPerm (p:=p) f x := by
  obtain ⟨P,rfl⟩ := (characteristicSylow_equiv_line (K:=K) (p:=p)).surjective x
  change automorphismPerm (p:=p) f (g • characteristicSylow_point P) =
    f g • automorphismPerm (p:=p) f (characteristicSylow_point P)
  rw [← characteristicSylow_point_smul P g,automorphismPerm_point,automorphismPerm_point,
    aut_smul_conj,characteristicSylow_point_smul]

theorem automorphismPerm_one : automorphismPerm (p:=p) (1 : Aut (K:=K)) = 1 := by
  apply Equiv.ext
  intro x
  obtain ⟨P,rfl⟩ := (characteristicSylow_equiv_line (K:=K) (p:=p)).surjective x
  change automorphismPerm (p:=p) (1 : Aut (K:=K)) (characteristicSylow_point P) =
    characteristicSylow_point P
  rw [automorphismPerm_point,one_smul]

theorem automorphismPerm_mul (f g : Aut (K:=K)) :
    automorphismPerm (p:=p) (f*g) = automorphismPerm (p:=p) f * automorphismPerm (p:=p) g := by
  apply Equiv.ext
  intro x
  obtain ⟨P,rfl⟩ := (characteristicSylow_equiv_line (K:=K) (p:=p)).surjective x
  change automorphismPerm (p:=p) (f*g) (characteristicSylow_point P) =
    automorphismPerm (p:=p) f (automorphismPerm (p:=p) g (characteristicSylow_point P))
  rw [automorphismPerm_point,automorphismPerm_point,automorphismPerm_point,mul_smul]

theorem automorphismPerm_injective : Function.Injective
    (automorphismPerm (K:=K) (p:=p)) := by
  intro f g h
  apply MulEquiv.ext
  intro u
  apply projectiveSpecialLinearAction_injective
  apply Equiv.ext
  intro x
  obtain ⟨y,rfl⟩ := (automorphismPerm (p:=p) f).surjective x
  change f u • automorphismPerm (p:=p) f y = g u • automorphismPerm (p:=p) f y
  rw [← automorphismPerm_smul,h,automorphismPerm_smul]

#print axioms characteristicSylow_equiv_line
#print axioms characteristicSylow_card
#print axioms automorphismPerm_injective

end HS.AlmostSimple.RankTwo
