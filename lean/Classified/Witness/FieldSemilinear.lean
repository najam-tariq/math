module

public import Witness.FieldCoefficients

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

def fieldSL (n : ℕ) (σ : K ≃+* K) : MulAut (SL(n,K)) where
  toFun := Matrix.SpecialLinearGroup.map σ.toRingHom
  invFun := Matrix.SpecialLinearGroup.map σ.symm.toRingHom
  left_inv g := by
    apply Subtype.ext
    ext i j
    exact σ.symm_apply_apply _
  right_inv g := by
    apply Subtype.ext
    ext i j
    exact σ.apply_symm_apply _
  map_mul' := map_mul _

def fieldAut (n : ℕ) (σ : K ≃+* K) : MulAut (PSL(n,K)) := descend (fieldSL n σ)

theorem field_gen (σ : K ≃+* K) (i j : Fin n) (h : i≠j) (a : K) :
    fieldAut n σ (gen i j h a) = gen i j h (σ a) := by
  apply congrArg (project n)
  apply Subtype.ext
  change (elementary i j h a).val.map σ = (elementary i j h (σ a)).val
  rw [elementary_raw,elementary_raw]
  ext r s
  simp [Matrix.transvection,Matrix.one_apply,Matrix.single,apply_ite σ]

theorem aut_ext [NeZero n] (f g : MulAut (PSL(n,K)))
    (h : ∀ i j (hij : i≠j) (a : K), f (gen i j hij a) = g (gen i j hij a)) : f=g := by
  let F := (f.toMonoidHom.comp (project n)).eqLocus (g.toMonoidHom.comp (project n))
  have ht : F=⊤ := eq_top_of_elementary F h
  ext x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(n,K))) x
  change x∈F
  rw [ht]
  exact Subgroup.mem_top _

def scale (d : Fin n → K) (hd : ∀ i, d i≠0) : Change K n :=
  ⟨diagonal d,diagonal (fun i => (d i)⁻¹),by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hd],by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hd]⟩

theorem scale_gen (d : Fin n → K) (hd : ∀ i, d i≠0) (i j : Fin n) (h : i≠j) (a : K) :
    basisAut K n (scale d hd) (gen i j h a) = gen i j h (d i*a*(d j)⁻¹) := by
  apply congrArg (project n)
  apply Subtype.ext
  change diagonal d * (elementary i j h a).val * diagonal (fun i => (d i)⁻¹) =
    (elementary i j h _).val
  rw [elementary_raw,elementary_raw]
  ext r s
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases e : r=s
  · subst s
    by_cases hr : i=r
    · subst r; simp [Matrix.transvection,Matrix.single,h.symm,hd]
    · simp [Matrix.transvection,Matrix.single,hr,hd]
  simp only [Matrix.transvection,Matrix.add_apply,Matrix.one_apply_ne e,zero_add,Matrix.single,Matrix.of_apply]
  split
  · rename_i hh
    rw [←hh.1,←hh.2]
  · simp

theorem component [Finite K] (hn : 3≤n) (f : MulAut (PSL(n,K))) (hp : Preserves f) :
    ∃ (g : Change K n) (σ : K ≃+* K), f=basisAut K n g * fieldAut n σ := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨c,hc⟩ := hp.coeff
  obtain ⟨d,σ,hd,he⟩ := hc.form hn
  refine ⟨scale d hd,σ,aut_ext _ _ ?_⟩
  intro i j h a
  rw [hc i j h a,he _ _ h,MulAut.mul_apply,field_gen,scale_gen]

def Semi (f : MulAut (PSL(n,K))) : Prop :=
  ∃ (g : Change K n) (σ : K ≃+* K), f=basisAut K n g * fieldAut n σ

theorem oriented_semi [Finite K] (hn : 3≤n) {f : MulAut (PSL(n,K))} {U W : Labels K n}
    (h : Labelling f U W) (ho : Oriented U W) : Semi f := by
  obtain ⟨g,hg⟩ := h.normalize hn ho
  obtain ⟨u,σ,hu⟩ := component hn _ hg
  refine ⟨g*u,σ,?_⟩
  rw [map_mul,mul_assoc,←hu,mul_inv_cancel_left]

theorem automorphism_cases [Finite K] (hn : 3≤n) (f : MulAut (PSL(n,K))) :
    Semi f ∨ Semi (f*graph K n) := by
  obtain ⟨u,v,h⟩ := label_exists hn f
  exact (h.orient_or_swap hn).imp (oriented_semi hn h) (oriented_semi hn h.swap)

#print axioms component
#print axioms automorphism_cases

end HS.AlmostSimple.FieldGeometry
