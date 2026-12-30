module

public import Witness.ProjectiveRankTwoSylowAction
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Tactic.FieldSimp

set_option backward.privateInPublic true

@[expose] public section

open scoped MatrixGroups Pointwise

namespace HS.AlmostSimple.RankTwo

variable {K : Type*} [Field K]

noncomputable def affineChart : K ≃ {x : Line K // x ≠ infinity K} :=
  Equiv.ofBijective (fun t => ⟨affine t,affine_ne_infinity t⟩)
    ⟨fun _ _ h => affine_injective (congrArg Subtype.val h),by
      intro ⟨x,hx⟩
      obtain ⟨t,ht⟩ := (line_cases x).resolve_left hx
      exact ⟨t,Subtype.ext ht.symm⟩⟩

private def trans (a : K) : PSL(2,K) := toProjective K (upper a)

private theorem trans_smul (a b : K) : trans a • affine b = affine (a+b) :=
  act_upper_affine a b

variable [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]

noncomputable def normalizedCoordinate (f : MulAut (PSL(2,K)))
    (hI : automorphismPerm (p:=p) f (infinity K) = infinity K) : K ≃ K :=
  affineChart.trans (((automorphismPerm (p:=p) f).subtypeEquiv (fun x => by
    conv_rhs => rw [← hI]
    exact ((automorphismPerm (p:=p) f).injective.ne_iff).symm)).trans affineChart.symm)

theorem normalizedCoordinate_spec (f : MulAut (PSL(2,K)))
    (hI : automorphismPerm (p:=p) f (infinity K) = infinity K) (t : K) :
    affine (normalizedCoordinate f hI t) = automorphismPerm (p:=p) f (affine t) := by
  exact congrArg Subtype.val (affineChart.apply_symm_apply _)

private theorem aut_preserves_translations (f : MulAut (PSL(2,K)))
    (hI : automorphismPerm (p:=p) f (infinity K) = infinity K) {u : PSL(2,K)}
    (hu : u ∈ projectiveUpperRoot K) : f u ∈ projectiveUpperRoot K := by
  let S := projectiveUpperSylow (K:=K) p
  have hS : f • S = S := by
    apply (characteristicSylow_equiv_line (K:=K) (p:=p)).injective
    change characteristicSylow_point (f • S) = characteristicSylow_point S
    rw [← automorphismPerm_point,characteristicSylow_point_base,hI]
  have ht : f u ∈ f • S := Subgroup.smul_mem_pointwise_smul u f S.toSubgroup hu
  rw [hS] at ht
  exact ht

private theorem aut_translation_coordinate (f : MulAut (PSL(2,K)))
    (hI : automorphismPerm (p:=p) f (infinity K) = infinity K)
    (h0 : automorphismPerm (p:=p) f (affine (0:K)) = affine 0) (a : K) :
    f (trans a) = trans (normalizedCoordinate f hI a) := by
  have ht := aut_preserves_translations f hI (mem_projectiveUpperRoot.mpr ⟨a,rfl⟩)
  obtain ⟨b,hb⟩ := mem_projectiveUpperRoot.mp ht
  change trans b = f (trans a) at hb
  have h := automorphismPerm_smul f (trans a) (affine (0:K))
  change automorphismPerm (p:=p) f (trans a • affine (0:K)) =
    f (trans a) • automorphismPerm (p:=p) f (affine (0:K)) at h
  rw [trans_smul,add_zero,h0,← hb,trans_smul,add_zero,← normalizedCoordinate_spec f hI] at h
  rw [← hb,affine_injective h]

private theorem normalized_add (f : MulAut (PSL(2,K)))
    (hI : automorphismPerm (p:=p) f (infinity K) = infinity K)
    (h0 : automorphismPerm (p:=p) f (affine (0:K)) = affine 0) (x y : K) :
    normalizedCoordinate f hI (x+y) = normalizedCoordinate f hI x + normalizedCoordinate f hI y := by
  apply affine_injective
  rw [normalizedCoordinate_spec,← trans_smul,automorphismPerm_smul,
    aut_translation_coordinate f hI h0,← normalizedCoordinate_spec f hI,trans_smul]

private theorem normalized_mul_square (f : MulAut (PSL(2,K)))
    (hI : automorphismPerm (p:=p) f (infinity K) = infinity K)
    (h0 : automorphismPerm (p:=p) f (affine (0:K)) = affine 0)
    (h1 : automorphismPerm (p:=p) f (affine (1:K)) = affine 1) (a : Kˣ) (x : K) :
    normalizedCoordinate f hI ((a:K)^2*x) =
      normalizedCoordinate f hI ((a:K)^2) * normalizedCoordinate f hI x := by
  let d := toProjective K (diagonal a)
  obtain ⟨g,hg⟩ := toProjective_surjective (f d)
  have hfix (z : Line K) (hz : automorphismPerm (p:=p) f z = z) (hd : d • z = z) :
      act g z = z := by
    rw [← projective_smul,hg,← hz,← automorphismPerm_smul,hd]
  have hgI := hfix _ hI (act_diagonal_infinity a)
  have hg0 := hfix _ h0 (by
    change act (diagonal a) (affine (0:K)) = affine 0
    rw [act_diagonal_affine,mul_zero])
  obtain ⟨b,rfl⟩ := exists_diagonal_of_fix g hgI hg0
  have hcalc (y : K) :
      normalizedCoordinate f hI ((a:K)^2*y) = (b:K)^2 * normalizedCoordinate f hI y := by
    apply affine_injective
    rw [normalizedCoordinate_spec,← act_diagonal_affine,← projective_smul,
      automorphismPerm_smul,← hg,← normalizedCoordinate_spec f hI,projective_smul,act_diagonal_affine]
  have hnorm1 : normalizedCoordinate f hI 1 = 1 :=
    affine_injective ((normalizedCoordinate_spec f hI 1).trans h1)
  have hs := hcalc 1
  rw [mul_one,hnorm1,mul_one] at hs
  rw [hcalc,hs]

/-- A normalized affine coordinate map preserving multiplication by
squares preserves all products. In odd characteristic take a difference
of two squares; in characteristic two use finite squaring. -/
private theorem mul_of_mul_square (F : K ≃+ K)
    (hs : ∀ a x : K, F (a^2*x) = F (a^2) * F x) (a x : K) :
    F (a*x) = F a * F x := by
  by_cases h : (2:K) = 0
  · have hn (v : K) : -v = v := by
      apply neg_eq_iff_add_eq_zero.mpr
      rw [← two_mul,h,zero_mul]
    have hi : Function.Injective (fun y : K => y^2) := by
      intro u v h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
      · exact he
      · simpa [hn] using he
    obtain ⟨v,rfl⟩ := Finite.surjective_of_injective hi a
    exact hs _ _
  · let u := (a+1)/2
    let v := (a-1)/2
    have he : a = u^2-v^2 := by
      dsimp [u,v]
      field_simp; ring
    rw [he,sub_mul,map_sub,map_sub,hs,hs,sub_mul]

/-- The restriction to affine coordinates of a normalized projective
permutation induced by a group automorphism is a field automorphism. -/
noncomputable def normalizedFieldEquiv (f : MulAut (PSL(2,K)))
    (hI : automorphismPerm (p:=p) f (infinity K) = infinity K)
    (h0 : automorphismPerm (p:=p) f (affine (0:K)) = affine 0)
    (h1 : automorphismPerm (p:=p) f (affine (1:K)) = affine 1) : K ≃+* K := by
  let F : K ≃+ K := ⟨normalizedCoordinate f hI, normalized_add f hI h0⟩
  refine { F with map_mul' := fun a x => mul_of_mul_square F ?_ a x }
  intro b y
  by_cases hb : b = 0
  · simp [hb]
  exact normalized_mul_square f hI h0 h1 (Units.mk0 b hb) y

theorem normalizedFieldEquiv_spec (f : MulAut (PSL(2,K)))
    (hI : automorphismPerm (p:=p) f (infinity K) = infinity K)
    (h0 : automorphismPerm (p:=p) f (affine (0:K)) = affine 0)
    (h1 : automorphismPerm (p:=p) f (affine (1:K)) = affine 1) (t : K) :
    affine (normalizedFieldEquiv f hI h0 h1 t) = automorphismPerm (p:=p) f (affine t) :=
  normalizedCoordinate_spec f hI t

#print axioms normalizedFieldEquiv

end HS.AlmostSimple.RankTwo
