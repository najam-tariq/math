module

public import Witness.ProjectiveRankTwoLine
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.RankTwo

variable {K : Type*} [Field K]

private theorem normal_transitive (N : Subgroup (SL(2,K))) [N.Normal]
    {g : SL(2,K)} (hg : g ∈ N) {p : Line K} (hp : act g p ≠ p) (q : Line K) :
    ∃ h : SL(2,K), h ∈ N ∧ act h (infinity K) = q := by
  by_cases hq : q = infinity K
  · exact ⟨1,N.one_mem,(act_one _).trans hq.symm⟩
  obtain ⟨f,hf,hfq⟩ := exists_move_pair (p:=p) (q:=act g p) (x:=infinity K) (y:=q) (Ne.symm hp) (Ne.symm hq)
  refine ⟨f*g*f⁻¹,‹N.Normal›.conj_mem g hg f,?_⟩
  rw [act_mul,act_mul,← hf,← act_mul f⁻¹ f,inv_mul_cancel,act_one,hfq]

private theorem sup_upperRoot_eq_top (N : Subgroup (SL(2,K))) [N.Normal]
    (htrans : ∀ q, ∃ g : SL(2,K), g ∈ N ∧ act g (infinity K) = q) :
    N ⊔ upperRoot K = ⊤ := by
  let M := N ⊔ upperRoot K
  have hu (x : K) : upper x ∈ M := Subgroup.mem_sup_right ⟨x,rfl⟩
  have hconj (g : SL(2,K)) (x : K) : g * upper x * g⁻¹ ∈ M := by
    obtain ⟨n,hn,hng⟩ := htrans (act g (infinity K))
    let b := n⁻¹*g
    have hb : act b (infinity K) = infinity K := by
      change act (n⁻¹*g) (infinity K) = infinity K
      rw [act_mul,← hng,← act_mul n⁻¹ n,inv_mul_cancel,act_one]
    have he : g = n*b := by simp [b]
    have ht := upperTriangular_mul_upper b (lower_entry_eq_zero_of_fix b hb) x
    have hb' : b * upper x * b⁻¹ = upper (b 0 0 ^ 2*x) := by
      rw [ht,mul_inv_cancel_right]
    rw [he,_root_.mul_inv_rev]
    have h' : n*b * upper x * (b⁻¹*n⁻¹) = n * (b*upper x*b⁻¹) * n⁻¹ := by
      simp only [mul_assoc]
    rw [h',hb']
    exact M.mul_mem (M.mul_mem (Subgroup.mem_sup_left hn) (hu _))
      (M.inv_mem (Subgroup.mem_sup_left hn))
  apply eq_top_of_upper_lower M hu
  intro x
  have h := hconj (swapLines 1) (-x)
  rwa [swapLines_mul_upper,mul_inv_cancel_right,neg_neg] at h

/-- Every proper normal subgroup of the literal special linear group is
central, provided at least one unit has square different from one. -/
theorem normal_le_center_or_eq_top (a : Kˣ) (ha : (a:K)^2 ≠ 1)
    (N : Subgroup (SL(2,K))) [N.Normal] :
    N ≤ Subgroup.center (SL(2,K)) ∨ N = ⊤ := by
  by_cases h : ∀ g ∈ N, ∀ p : Line K, act g p = p
  · left
    intro g hg
    rw [← specialLinearProjective_ker]
    change specialLinearProjective g = 1
    exact Equiv.ext (h g hg)
  · right
    push Not at h
    obtain ⟨g,hg,p,hp⟩ := h
    have ht := sup_upperRoot_eq_top N (normal_transitive N hg hp)
    letI := upperRoot_commutative (K:=K)
    have hC := Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top ht
    rw [commutator_eq_top_of_square_ne_one a ha] at hC
    exact top_unique hC

private theorem projective_nontrivial : Nontrivial (PSL(2,K)) := by
  let π := QuotientGroup.mk' (Subgroup.center (SL(2,K)))
  refine ⟨⟨π (upper (1:K)),1,?_⟩⟩
  intro h
  have h' : upper (1:K) ∈ π.ker := h
  rw [QuotientGroup.ker_mk',← specialLinearProjective_ker] at h'
  have he := congrArg (fun f : Equiv.Perm (Line K) => f (affine 0)) h'
  change act (upper (1:K)) (affine 0) = affine 0 at he
  rw [act_upper_affine,add_zero] at he
  exact one_ne_zero (affine_injective he)

/-- Simplicity of the actual projective special linear group. The proof
uses the faithful projective action, elementary generators and the
commutator calculation, rather than a classification theorem. -/
theorem pslTwo_isSimpleGroup_of_square_ne_one (a : Kˣ) (ha : (a:K)^2 ≠ 1) :
    IsSimpleGroup (PSL(2,K)) := by
  letI := projective_nontrivial (K:=K)
  refine {eq_bot_or_eq_top_of_normal := ?_}
  intro H hH
  let π := QuotientGroup.mk' (Subgroup.center (SL(2,K)))
  let N := H.comap π
  letI : N.Normal := hH.comap π
  rcases normal_le_center_or_eq_top a ha N with hN | hN
  · left
    apply bot_unique
    intro g hg
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ g
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr (hN hg))
  · right
    apply top_unique
    intro g _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ g
    exact (show x ∈ N by rw [hN]; exact Subgroup.mem_top _)

theorem exists_unit_square_ne_one_of_card_gt_three [Finite K] (hK : 3 < Nat.card K) :
    ∃ a : Kˣ, (a:K)^2 ≠ 1 := by
  classical
  letI := Fintype.ofFinite K
  by_contra! h
  have hS : (Finset.univ : Finset K) ⊆ {0,1,-1} := by
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    have he : x^2 = 1 := h (Units.mk0 x hx)
    rcases sq_eq_one_iff.mp he with rfl | rfl <;> simp
  have hin := Finset.card_le_card hS
  rw [Finset.card_univ,← Nat.card_eq_fintype_card] at hin
  have h₁ := Finset.card_insert_le (a := (0:K)) (s := ({1,-1}:Finset K))
  have h₂ := Finset.card_insert_le (a := (1:K)) (s := ({-1}:Finset K))
  rw [Finset.card_singleton] at h₂
  omega

theorem pslTwo_isSimpleGroup_of_card_gt_three [Finite K] (hK : 3 < Nat.card K) :
    IsSimpleGroup (PSL(2,K)) := by
  obtain ⟨a,ha⟩ := exists_unit_square_ne_one_of_card_gt_three hK
  exact pslTwo_isSimpleGroup_of_square_ne_one a ha

#print axioms normal_le_center_or_eq_top
#print axioms pslTwo_isSimpleGroup_of_square_ne_one
#print axioms pslTwo_isSimpleGroup_of_card_gt_three

end HS.AlmostSimple.RankTwo
