module

public import Witness.ProjectiveRankTwoSylowAction

set_option backward.privateInPublic true

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.whnf.reducibleClassField false
set_option backward.defeqAttrib.useBackward true
set_option backward.dsimp.useDefEqAttr false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open scoped MatrixGroups Pointwise

namespace HS.AlmostSimple.RankTwo

variable {K : Type*} [Field K]

private theorem swap_neg_mul_upper (a : K) :
    swapLines (-1 : Kˣ) * upper a = lower (-a) * swapLines (-1) := by
  apply Subtype.ext
  simp [swapLines,upper,lower,Matrix.SpecialLinearGroup.coe_mul]

variable [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- A proper subgroup containing the full projective translation group
fixes its point. Otherwise it contains the opposite translations and
hence the whole projective group. -/
theorem le_stabilizer_of_contains_translations (p : ℕ) [Fact p.Prime] [CharP K p]
    (H : Subgroup (PSL(2,K))) (hH : H ≠ ⊤) (hU : projectiveUpperRoot K ≤ H) :
    H ≤ MulAction.stabilizer (PSL(2,K)) (infinity K) := by
  let S := projectiveUpperSylow (K:=K) p
  let w := toProjective K (swapLines (-1))
  intro g hg
  change g • infinity K = infinity K
  by_contra hgI
  obtain ⟨a,ha⟩ := (line_cases (g • infinity K)).resolve_left hgI
  let m := toProjective K (upper (-a)) * g
  have hm : m ∈ H := H.mul_mem (hU (mem_projectiveUpperRoot.mpr ⟨-a,rfl⟩)) hg
  have hm0 : m • infinity K = affine (0:K) := by
    change (toProjective K (upper (-a)) * g) • infinity K = _
    rw [mul_smul,ha,projective_smul,act_upper_affine,neg_add_cancel]
  have hw0 : w • infinity K = affine (0:K) := act_swap_infinity
  have hSylow : m • S = w • S := by
    apply (characteristicSylow_equiv_line (K:=K) (p:=p)).injective
    change characteristicSylow_point (m • S) = characteristicSylow_point (w • S)
    rw [characteristicSylow_point_smul,characteristicSylow_point_smul,characteristicSylow_point_base,
      hm0,hw0]
  have hLo (x : K) : toProjective K (lower x) ∈ H := by
    let u := toProjective K (upper (-x))
    have hu : u ∈ S := mem_projectiveUpperRoot.mpr ⟨-x,rfl⟩
    have hcW : w*u*w⁻¹ ∈ w • S :=
      Subgroup.smul_mem_pointwise_smul u (MulAut.conj w) S.toSubgroup hu
    rw [← hSylow] at hcW
    change w*u*w⁻¹ ∈ S.toSubgroup.map (MulAut.conj m).toMonoidHom at hcW
    obtain ⟨v,hv,he⟩ := hcW
    have hcH : w*u*w⁻¹ ∈ H := by
      rw [← he]
      exact H.mul_mem (H.mul_mem hm (hU hv)) (H.inv_mem hm)
    change toProjective K (swapLines (-1))*toProjective K (upper (-x))*
      (toProjective K (swapLines (-1)))⁻¹ ∈ H at hcH
    rwa [← map_mul,← map_inv,← map_mul,swap_neg_mul_upper,mul_inv_cancel_right,neg_neg] at hcH
  let A := H.comap (toProjective K)
  have hTop : A = ⊤ := eq_top_of_upper_lower A
    (fun x => hU (mem_projectiveUpperRoot.mpr ⟨x,rfl⟩)) hLo
  apply hH
  apply top_unique
  intro x _
  obtain ⟨u,rfl⟩ := toProjective_surjective x
  exact (show u ∈ A from hTop ▸ Subgroup.mem_top _)

private theorem projective_index_stabilizer :
    (MulAction.stabilizer (PSL(2,K)) (infinity K)).index = Nat.card K + 1 := by
  have ho : MulAction.orbit (PSL(2,K)) (infinity K) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨g,hg⟩ := exists_move_infinity x
    exact ⟨toProjective K g,hg⟩
  rw [MulAction.index_stabilizer,ho,Set.ncard_univ,projectiveLine_card]

/-- If the characteristic does not divide a proper subgroup index,
the index is at least the number of projective points. -/
theorem index_ge_projective_line_of_coprime (H : Subgroup (PSL(2,K))) (hH : H ≠ ⊤)
    (hIndex : ¬ p ∣ H.index) : Nat.card K + 1 ≤ H.index := by
  let P₀ : Sylow p H := Sylow.nonempty.some
  let Q := P₀.toSubgroup.map H.subtype
  have hn : ¬p ∣ Q.index := by
    rw [Subgroup.index_map_subtype]
    exact (Fact.out : Nat.Prime p).not_dvd_mul P₀.not_dvd_index hIndex
  let P : Sylow p (PSL(2,K)) := (P₀.isPGroup'.map H.subtype).toSylow hn
  let S := projectiveUpperSylow (K:=K) p
  obtain ⟨y,hy⟩ := MulAction.exists_smul_eq (PSL(2,K)) S P
  let H' := H.map (MulAut.conj y⁻¹).toMonoidHom
  have hi : H'.index = H.index := Subgroup.index_map_equiv H (MulAut.conj y⁻¹)
  have hH' : H' ≠ ⊤ := by
    intro h
    exact hH (Subgroup.index_eq_one.mp (hi.symm.trans (Subgroup.index_eq_one.mpr h)))
  have hU : projectiveUpperRoot K ≤ H' := by
    intro u hu
    change u ∈ S at hu
    have hp : y*u*y⁻¹ ∈ P := by
      rw [← hy]
      exact Subgroup.smul_mem_pointwise_smul u (MulAut.conj y) S.toSubgroup hu
    have hmem : y*u*y⁻¹ ∈ H := Subgroup.map_subtype_le P₀.toSubgroup hp
    exact ⟨y*u*y⁻¹,hmem,by simp [mul_assoc]⟩
  have hd := Subgroup.index_dvd_of_le (le_stabilizer_of_contains_translations p H' hH' hU)
  rw [projective_index_stabilizer,hi] at hd
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hd

#print axioms le_stabilizer_of_contains_translations
#print axioms index_ge_projective_line_of_coprime

end HS.AlmostSimple.RankTwo
