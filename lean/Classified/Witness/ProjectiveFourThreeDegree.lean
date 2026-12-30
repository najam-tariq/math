module

public import Witness.ProjectiveFourThreeBlockAction
public import Witness.ProjectiveFourThreeBlockOrbits
public import Witness.ProjectiveFourThreeOneColor
public import Witness.FiniteFieldOrbitCount

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple.ProjectiveFourThreeBlock

noncomputable section

private def traceForm (M : Small) : Module.Dual K Small where
  toFun X := (M*X).trace
  map_add' X Y := by rw [Matrix.mul_add,Matrix.trace_add]
  map_smul' c X := by simp [Matrix.trace_smul]

private theorem traceForm_single (M : Small) (i j : Fin 2) (c : K) :
    traceForm M (Matrix.single i j c) = M j i*c := by
  change (M*Matrix.single i j c).trace=_
  rw [Matrix.trace_mul_single,op_smul_eq_mul]

private theorem traceForm_injective : Function.Injective traceForm := by
  intro M N h
  ext i j
  have he := congrArg (fun f : Module.Dual K Small => f (Matrix.single j i 1)) h
  simpa only [traceForm_single,mul_one] using he

private theorem traceForm_surjective : Function.Surjective traceForm := by
  intro f
  let M : Small := Matrix.of fun i j => f (Matrix.single j i 1)
  refine ⟨M,?_⟩
  ext X
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [traceForm_single]
  have hs : Matrix.single i j (X i j) = (X i j) • Matrix.single i j (1:K) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [hs,map_smul]
  change f (Matrix.single i j 1)*X i j = X i j*f (Matrix.single i j 1)
  exact mul_comm _ _

variable {α : Type} [MulAction (PSL(4,K)) α]

local instance blockAddAction : AddAction Small α where
  vadd X a := projectiveUnipotent (Multiplicative.ofAdd X) • a
  zero_vadd a := by
    change projectiveUnipotent 1 • a = a
    rw [map_one,one_smul]
  add_vadd X Y a := by
    change projectiveUnipotent (Multiplicative.ofAdd X * Multiplicative.ofAdd Y) • a = _
    rw [map_mul,SemigroupAction.mul_smul]
    rfl

private theorem action_val (X : Small) (p : α) :
    X +ᵥ p = projectiveUnipotent (Multiplicative.ofAdd X) • p := rfl

private theorem exists_visible [FaithfulSMul (PSL(4,K)) α] :
    ∃ f : Module.Dual K Small, f ∈ FiniteFieldOrbitCount.visibleDual (q:=3) (V:=Small) (α:=α) := by
  let X : Small := 1
  have hne : projectiveUnipotent (Multiplicative.ofAdd X) ≠ 1 := by
    intro h
    have h1 := projectiveUnipotent_injective (h.trans (map_one projectiveUnipotent).symm)
    exact (one_ne_zero : (1:Small)≠0) (show X=0 from h1)
  obtain ⟨p,hp⟩ : ∃ p : α, X+ᵥp≠p := by
    by_contra! hs
    have hfix : ∀ p : α, projectiveUnipotent (Multiplicative.ofAdd X) • p = (1:PSL(4,K)) • p := by
      intro p
      simpa only [one_smul,← action_val] using hs p
    exact hne (FaithfulSMul.eq_of_smul_eq_smul hfix)
  let W := FiniteFieldOrbitCount.stabilizerSpace (q:=3) (V:=Small) p
  have hW : X∉W := hp
  obtain ⟨f,hf,hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hW inferInstance
  refine ⟨f,(fun h => hf (by rw [h]; rfl)),p,?_⟩
  apply (Submodule.mem_dualAnnihilator f).mpr
  intro Y hY
  have hm : f Y ∈ W.map f := ⟨Y,hY,rfl⟩
  rw [hmap] at hm
  exact hm

private theorem visible_of_reach {M : Small}
    (hM : traceForm M ∈ FiniteFieldOrbitCount.visibleDual (q:=3) (V:=Small) (α:=α))
    (Y : Small) (hY : Y ∈ ProjectiveFourThree.reach M) :
    traceForm Y ∈ FiniteFieldOrbitCount.visibleDual (q:=3) (V:=Small) (α:=α) := by
  obtain ⟨a,b,rfl⟩ := hY
  obtain ⟨hne,p,hp⟩ := hM
  let R := projectiveDiagonal b a⁻¹
  have norm (X : Small) :
      projectiveUnipotent (Multiplicative.ofAdd (b.val*X*a.val)) =
        MulAut.conj R (projectiveUnipotent (Multiplicative.ofAdd X)) := by
    simpa only [R,inv_inv] using (projective_conj_unipotent b a⁻¹ X).symm
  have mulTrace (X : Small) : traceForm (a.val*M*b.val) X = traceForm M (b.val*X*a.val) := by
    change (a.val*M*b.val*X).trace=(M*(b.val*X*a.val)).trace
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm a.val (M*(b.val*X)),Matrix.mul_assoc,Matrix.mul_assoc]
  have hinv (X : Small) :
      b.val * ((b⁻¹).val*X*(a⁻¹).val) * a.val = X := by
    have hb : b.val*(b⁻¹).val=(1:Small) := by
      change (b*b⁻¹).val=(1 : SL(2,K)).val
      rw [mul_inv_cancel]
    have ha : (a⁻¹).val*a.val=(1:Small) := by
      change (a⁻¹*a).val=(1 : SL(2,K)).val
      rw [inv_mul_cancel]
    rw [← Matrix.mul_assoc b.val ((b⁻¹).val*X) (a⁻¹).val,
      ← Matrix.mul_assoc b.val (b⁻¹).val X, hb, Matrix.one_mul,
      Matrix.mul_assoc, ha, Matrix.mul_one]
  refine ⟨?_,R⁻¹ • p,?_⟩
  · intro h
    apply hne
    ext X
    have ht := congrArg (fun f : Module.Dual K Small => f ((b⁻¹).val*X*(a⁻¹).val)) h
    simpa only [mulTrace,hinv,LinearMap.zero_apply] using ht
  · apply (Submodule.mem_dualAnnihilator _).mpr
    intro X hx
    rw [mulTrace]
    apply (Submodule.mem_dualAnnihilator _).mp hp
    change projectiveUnipotent (Multiplicative.ofAdd (b.val*X*a.val)) • p = p
    change projectiveUnipotent (Multiplicative.ofAdd X) • (R⁻¹ • p) = R⁻¹ • p at hx
    rw [norm,MulAut.conj_apply,SemigroupAction.mul_smul,SemigroupAction.mul_smul,hx,← SemigroupAction.mul_smul,mul_inv_cancel,one_smul]

private theorem traceForm_zero : traceForm 0=0 := by
  ext X
  change ((0:Small)*X).trace=0
  simp

private def traceLinear : Small →ₗ[K] Module.Dual K Small where
  toFun := traceForm
  map_add' M N := by
    ext X
    change ((M+N)*X).trace=(M*X).trace+(N*X).trace
    rw [Matrix.add_mul,Matrix.trace_add]
  map_smul' c M := by
    ext X
    change ((c • M)*X).trace=c • (M*X).trace
    simp [Matrix.trace_smul]

private def traceEquiv : Small ≃ₗ[K] Module.Dual K Small :=
  LinearEquiv.ofBijective traceLinear ⟨traceForm_injective,traceForm_surjective⟩

private abbrev Seen (α : Type) [MulAction (PSL(4,K)) α] :=
  FiniteFieldOrbitCount.visibleDual (q:=3) (V:=Small) (α:=α)

local instance : Finite (Module.Dual K Small) :=
  Finite.of_injective (fun z : Module.Dual K Small => (z : Small → K)) DFunLike.coe_injective

private theorem source_nonzero {M : Small} (hm : traceForm M ∈ Seen α) : M≠0 := by
  intro e
  exact hm.1 (e.symm ▸ traceForm_zero)

private theorem reach_visible (M : Small) (hm : traceForm M ∈ Seen α) :
    (ProjectiveFourThree.reach M).ncard ≤ (Seen α).ncard := by
  let f (X : ProjectiveFourThree.reach M) : Seen α :=
    ⟨traceForm X.val,visible_of_reach hm X.val X.property⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (traceForm_injective (congrArg (fun x : Seen α => x.val) h))
  have := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_coe_set_eq] using this

private theorem nonsing_seen [Finite α] [Nonempty α] (hl : Nat.card α < 33) {M : Small}
    (hm : traceForm M ∈ Seen α) : M.det≠0 := by
  intro h
  have hc := (ProjectiveFourThree.rank_one_orbit_card_lower (source_nonzero hm) h).trans
    (reach_visible M hm)
  have ht := FiniteFieldOrbitCount.visibleDual_ncard_lt (q:=3) (V:=Small) (α:=α)
  change (Seen α).ncard < Nat.card α at ht
  omega

private theorem two_colors_seen {M N : Small} (hm : traceForm M ∈ Seen α)
    (hn : traceForm N ∈ Seen α) (hmo : M.det≠0) (hno : N.det≠0)
    (hc : M.det≠N.det) : 48 ≤ (Seen α).ncard := by
  let S := {X : Small // X.det=M.det} ⊕ {X : Small // X.det=N.det}
  let mat : S → Small := Sum.elim Subtype.val Subtype.val
  let f (s : S) : Seen α :=
    ⟨traceForm (mat s),by
      cases s with
      | inl x => exact visible_of_reach hm x.val (ProjectiveFourThree.same_det_reach hmo x.property)
      | inr x => exact visible_of_reach hn x.val (ProjectiveFourThree.same_det_reach hno x.property)⟩
  have hi : Function.Injective f := by
    rintro (x|x) (y|y) he
    all_goals have h := traceForm_injective (congrArg (fun z : Seen α => z.val) he)
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hc (x.property.symm.trans ((congrArg Matrix.det h).trans y.property))).elim
    · exact (hc (y.property.symm.trans ((congrArg Matrix.det h).symm.trans x.property))).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have ht := Nat.card_le_card_of_injective f hi
  change Nat.card ({X : Small // X.det=M.det} ⊕ {X : Small // X.det=N.det}) ≤ _ at ht
  rw [Nat.card_sum,ProjectiveFourThree.det_color_card _ hmo,ProjectiveFourThree.det_color_card _ hno,
    Nat.card_coe_set_eq] at ht
  exact ht

private theorem one_color_seen [Finite α] [Nonempty α] (hl : Nat.card α < 33)
    {M N : Small} (hm : traceForm M ∈ Seen α) (hn : traceForm N ∈ Seen α) : M.det=N.det := by
  by_contra hc
  have h₁ := two_colors_seen hm hn (nonsing_seen hl hm) (nonsing_seen hl hn) hc
  have h₂ := FiniteFieldOrbitCount.visibleDual_ncard_lt (q:=3) (V:=Small) (α:=α)
  change (Seen α).ncard < Nat.card α at h₂
  omega

private theorem annihilator_small [Finite α] [Nonempty α] (hl : Nat.card α < 33)
    {M : Small} (hm : traceForm M ∈ Seen α) (a : α) :
    Nat.card (FiniteFieldOrbitCount.stabilizerSpace (q:=3) (V:=Small) a).dualAnnihilator ≤ 3 := by
  let A := (FiniteFieldOrbitCount.stabilizerSpace (q:=3) (V:=Small) a).dualAnnihilator
  let W := A.comap traceLinear
  have hW : Nat.card W ≤ 3 := by
    apply ProjectiveFourThree.one_color_card_le W M.det (nonsing_seen hl hm)
    intro X hx hne
    have hSeen : traceForm X ∈ Seen α := by
      refine ⟨?_,a,hx⟩
      intro hz
      exact hne (traceForm_injective (hz.trans traceForm_zero.symm))
    exact one_color_seen hl hSeen hm
  let e (f : A) : W := ⟨traceEquiv.symm f.val,by
    change traceEquiv (traceEquiv.symm f.val) ∈ A
    rw [LinearEquiv.apply_symm_apply]
    exact f.property⟩
  have hI : Function.Injective e := by
    intro u v h
    exact Subtype.ext (traceEquiv.symm.injective (congrArg (fun x : W => x.val) h))
  exact (Nat.card_le_card_of_injective e hI).trans hW

/-- Every faithful finite permutation action of the actual PSL₄(3) has
degree at least 33, using only the upper block and its dual orbits. -/
theorem faithful_degree_ge_thirtyThree [Finite α] [Nonempty α] [FaithfulSMul (PSL(4,K)) α] :
    33 ≤ Nat.card α := by
  by_contra! hl
  obtain ⟨f,hf⟩ := exists_visible (α:=α)
  obtain ⟨M,rfl⟩ := traceForm_surjective f
  have h₁ := (ProjectiveFourThree.determinant_orbit_card_lower (nonsing_seen hl hf)).trans
    (reach_visible M hf)
  have h₂ := FiniteFieldOrbitCount.visibleDual_weight_bound (q:=3)
    (V:=Small) (α:=α) (annihilator_small hl hf)
  change 3*(Seen α).ncard ≤ 2*Nat.card α at h₂
  omega

#print axioms faithful_degree_ge_thirtyThree
end
end HS.AlmostSimple.ProjectiveFourThreeBlock
