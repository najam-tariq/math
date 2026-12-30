module

public import Witness.BinarySixBlockAction
public import Witness.BinaryThreeMatrixOrbit
public import Witness.BinaryAbelianOrbitCount
public import Witness.BinaryProjectiveSimple
public import Witness.SimpleOrder168

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple.BinarySixBlock

noncomputable section

private def traceForm (M : Small) : Module.Dual K Small where
  toFun X := (M*X).trace
  map_add' X Y := by rw [Matrix.mul_add,Matrix.trace_add]
  map_smul' c X := by simp [Matrix.trace_smul]

private theorem traceForm_single (M : Small) (i j : Fin 3) (c : K) :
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

variable {α : Type} [MulAction (BinarySL 6) α]

local instance blockAddAction : AddAction Small α where
  vadd X a := unipotent (Multiplicative.ofAdd X) • a
  zero_vadd a := by
    change unipotent 1 • a = a
    rw [map_one,one_smul]
  add_vadd X Y a := by
    change unipotent (Multiplicative.ofAdd X * Multiplicative.ofAdd Y) • a = _
    rw [map_mul,SemigroupAction.mul_smul]
    rfl

private theorem action_val (X : Small) (p : α) :
    X +ᵥ p = unipotent (Multiplicative.ofAdd X) • p := rfl

private theorem exists_visible [FaithfulSMul (BinarySL 6) α] :
    ∃ f : Module.Dual K Small, f ∈ BinaryOrbitCount.visibleDual (V:=Small) (α:=α) := by
  let X : Small := 1
  have hne : unipotent (Multiplicative.ofAdd X) ≠ 1 := by
    intro h
    have h1 := unipotent_injective (h.trans (map_one unipotent).symm)
    exact (one_ne_zero : (1:Small)≠0) (show X=0 from h1)
  obtain ⟨p,hp⟩ : ∃ p : α, X+ᵥp≠p := by
    by_contra! hs
    have hfix : ∀ p : α, unipotent (Multiplicative.ofAdd X) • p = (1:BinarySL 6) • p := by
      intro p
      simpa only [one_smul,← action_val] using hs p
    exact hne (FaithfulSMul.eq_of_smul_eq_smul hfix)
  let W := BinaryOrbitCount.stabilizerSpace (V:=Small) p
  have hW : X∉W := hp
  obtain ⟨f,hf,hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hW inferInstance
  refine ⟨f,(fun h => hf (by rw [h]; rfl)),p,?_⟩
  apply (Submodule.mem_dualAnnihilator f).mpr
  intro Y hY
  have hm : f Y ∈ W.map f := ⟨Y,hY,rfl⟩
  rw [hmap] at hm
  exact hm

private theorem visible_of_reach {M : Small}
    (hM : traceForm M ∈ BinaryOrbitCount.visibleDual (V:=Small) (α:=α))
    (Y : Small) (hY : Y ∈ BinaryThreeMatrixOrbit.reach M) :
    traceForm Y ∈ BinaryOrbitCount.visibleDual (V:=Small) (α:=α) := by
  obtain ⟨a,b,rfl⟩ := hY
  obtain ⟨hne,p,hp⟩ := hM
  let R := blockDiagonal b a⁻¹
  have norm (X : Small) :
      unipotent (Multiplicative.ofAdd (b.val*X*a.val)) =
        MulAut.conj R (unipotent (Multiplicative.ofAdd X)) := by
    simpa only [R,inv_inv] using (block_conj_unipotent b a⁻¹ X).symm
  have mulTrace (X : Small) : traceForm (a.val*M*b.val) X = traceForm M (b.val*X*a.val) := by
    change (a.val*M*b.val*X).trace=(M*(b.val*X*a.val)).trace
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm a.val (M*(b.val*X)),Matrix.mul_assoc,Matrix.mul_assoc]
  have hinv (X : Small) :
      b.val * ((b⁻¹).val*X*(a⁻¹).val) * a.val = X := by
    rw [← Matrix.mul_assoc b.val ((b⁻¹).val*X) (a⁻¹).val,
      ← Matrix.mul_assoc b.val (b⁻¹).val X, BinaryRankOne.raw_mul_inv, Matrix.one_mul,
      Matrix.mul_assoc, BinaryRankOne.raw_inv_mul, Matrix.mul_one]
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
    change unipotent (Multiplicative.ofAdd (b.val*X*a.val)) • p = p
    change unipotent (Multiplicative.ofAdd X) • (R⁻¹ • p) = R⁻¹ • p at hx
    rw [norm,MulAut.conj_apply,SemigroupAction.mul_smul,SemigroupAction.mul_smul,hx,← SemigroupAction.mul_smul,mul_inv_cancel,one_smul]

/-- Any faithful permutation action of the literal determinant-one
group in dimension six has degree at least 50. -/
theorem faithful_degree_ge_fifty [Finite α] [Nonempty α] [FaithfulSMul (BinarySL 6) α] :
    50 ≤ Nat.card α := by
  obtain ⟨f,hf⟩ := exists_visible (α:=α)
  obtain ⟨M,rfl⟩ := traceForm_surjective f
  have hM : M≠0 := by
    intro h
    apply hf.1
    subst M
    ext X
    change ((0:Small)*X).trace=0
    simp
  let E (X : BinaryThreeMatrixOrbit.reach M) :
      BinaryOrbitCount.visibleDual (V:=Small) (α:=α) :=
    ⟨traceForm X.val,visible_of_reach hf X.val X.property⟩
  have hi : Function.Injective E := by
    intro X Y h
    exact Subtype.ext (traceForm_injective (congrArg Subtype.val h))
  letI : Finite (Module.Dual K Small) :=
    Finite.of_injective (fun z : Module.Dual K Small => (z : Small → K)) DFunLike.coe_injective
  have hlo := (BinaryThreeMatrixOrbit.reach_ncard_ge M hM).trans
    (Nat.card_le_card_of_injective E hi)
  rw [Nat.card_coe_set_eq] at hlo
  have hhi := BinaryOrbitCount.visibleDual_ncard_lt (V:=Small) (α:=α)
  omega

theorem binarySix_index_ge_fifty (H : Subgroup (BinarySL 6)) (hH : H ≠ ⊤) :
    50 ≤ H.index := by
  letI := BinaryRankOne.binary_sl_isSimple 3
  letI : FaithfulSMul (BinarySL 6) ((BinarySL 6) ⧸ H) :=
    ⟨fun h => cosetAction_injective_of_simple H hH (Equiv.ext h)⟩
  exact faithful_degree_ge_fifty (α:=BinarySL 6 ⧸ H)

#print axioms faithful_degree_ge_fifty
#print axioms binarySix_index_ge_fifty
end
end HS.AlmostSimple.BinarySixBlock
