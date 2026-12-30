module

public import Witness.TernaryRankOneGroup
public import Witness.ProjectiveAction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

@[expose] public section

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace HS.AlmostSimple.TernaryRankOne

abbrev Points (n : ℕ) := ℙ K (V n)

variable {n : ℕ}

abbrev project (n : ℕ) : SL(n,K) →* PSL(n,K) :=
  QuotientGroup.mk' (Subgroup.center (SL(n,K)))

instance : MulAction (PSL(n,K)) (Points n) :=
  MulAction.compHom _ projectiveSpecialLinearAction

theorem faithful_projective (n : ℕ) : FaithfulSMul (PSL(n,K)) (Points n) := by
  constructor
  intro g h hEq
  exact projectiveSpecialLinearAction_injective (Equiv.ext hEq)

theorem project_smul_mk (g : SL(n,K)) (v : V n) (hv : v≠0) :
    project n g • Projectivization.mk K v hv =
      Projectivization.mk K (g.val *ᵥ v)
        ((SpecialLinearGroup.toLin' g).map_ne_zero_iff.mpr hv) := by
  change projectivePerm (SpecialLinearGroup.toLin' g) (Projectivization.mk K v hv) = _
  rw [projectivePerm_mk]
  rfl

private theorem functional_dot (f : Module.Dual K (V n)) :
    ∃ v : V n, ∀ x : V n, v ⬝ᵥ x = f x := by
  let b := Pi.basisFun K (Fin n)
  let v : V n := fun i => f (b i)
  refine ⟨v,fun x => ?_⟩
  have h := congrArg f (b.sum_repr x)
  simpa [v,b,dotProduct,map_sum,map_smul,smul_eq_mul,mul_comm] using h

private theorem functional_avoid (p x y : V n)
    (hx : x∉Submodule.span K ({p}:Set (V n)))
    (hy : y∉Submodule.span K ({p}:Set (V n))) :
    ∃ f : Module.Dual K (V n), f p=0 ∧ f x≠0 ∧ f y≠0 := by
  let W := Submodule.span K ({p}:Set (V n))
  obtain ⟨f,hf,hWf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  obtain ⟨g,hg,hWg⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
  have hf0 : f p=0 := by
    have he : f p ∈ W.map f := ⟨p,Submodule.subset_span (by simp),rfl⟩
    rw [hWf] at he
    exact he
  have hg0 : g p=0 := by
    have he : g p ∈ W.map g := ⟨p,Submodule.subset_span (by simp),rfl⟩
    rw [hWg] at he
    exact he
  by_cases hfy : f y=0
  · by_cases hgx : g x=0
    · refine ⟨f+g,?_,?_,?_⟩
      · change f p+g p=0
        rw [hf0,hg0,add_zero]
      · change f x+g x≠0
        rwa [hgx,add_zero]
      · change f y+g y≠0
        rwa [hfy,zero_add]
    · exact ⟨g,hg0,hgx,hg⟩
  · exact ⟨f,hf0,hf,hfy⟩

/-- A ternary transvection can fix a prescribed vector and carry another
into any line different from the prescribed line. -/
theorem move_line_fix_vector (p x y : V n)
    (hx : x∉Submodule.span K ({p}:Set (V n)))
    (hy : y∉Submodule.span K ({p}:Set (V n))) :
    ∃ g : SL(n,K), ∃ a : Kˣ, g.val *ᵥ p=p ∧ g.val *ᵥ x=(a:K) • y := by
  obtain ⟨f,hp,hfx,hfy⟩ := functional_avoid p x y hx hy
  let l := (f x)⁻¹ • f
  have hlp : l p=0 := by
    change (f x)⁻¹*f p=0
    rw [hp,mul_zero]
  have hlx : l x=1 := inv_mul_cancel₀ hfx
  have hly : l y≠0 := mul_ne_zero (inv_ne_zero hfx) hfy
  let a := Units.mk0 ((l y)⁻¹) (inv_ne_zero hly)
  let u := (a:K) • y-x
  have hlu : l u=0 := by
    change l ((a:K) • y-x)=0
    rw [map_sub,map_smul,smul_eq_mul,hlx]
    change (l y)⁻¹*l y-1=0
    rw [inv_mul_cancel₀ hly,sub_self]
  obtain ⟨v,hv⟩ := functional_dot l
  let g := element u v ((hv u).trans hlu)
  refine ⟨g,a,?_,?_⟩
  · rw [mulVec_element,hv,hlp,zero_smul,add_zero]
  · rw [mulVec_element,hv,hlx,one_smul]
    change x+((a:K) • y-x)=(a:K) • y
    abel

private theorem vector_not_span {p x : V n} {hp : p≠0} {hx : x≠0}
    (h : Projectivization.mk K x hx ≠ Projectivization.mk K p hp) :
    x∉Submodule.span K ({p}:Set (V n)) := by
  intro he
  exact h ((Projectivization.mk_eq_mk_iff' K x p hx hp).mpr (Submodule.mem_span_singleton.mp he))

theorem move_point_fix (p x y : Points n) (hx : x≠p) (hy : y≠p) :
    ∃ g : PSL(n,K), g•p=p ∧ g•x=y := by
  induction p using Projectivization.ind with
  | h p hp =>
    induction x using Projectivization.ind with
    | h x hX =>
      induction y using Projectivization.ind with
      | h y hY =>
        obtain ⟨g,a,hp',hx'⟩ := move_line_fix_vector p x y (vector_not_span hx) (vector_not_span hy)
        refine ⟨project n g,?_,?_⟩
        · rw [project_smul_mk]
          exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1,by rw [one_smul,hp']⟩
        · rw [project_smul_mk]
          exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a,hx'.symm⟩

theorem move_point (x y : Points n) : ∃ g : PSL(n,K), g•x=y := by
  induction x using Projectivization.ind with
  | h x hx =>
    induction y using Projectivization.ind with
    | h y hy =>
      have hx' : x∉Submodule.span K ({0}:Set (V n)) := by simpa using hx
      have hy' : y∉Submodule.span K ({0}:Set (V n)) := by simpa using hy
      obtain ⟨g,a,_,ha⟩ := move_line_fix_vector 0 x y hx' hy'
      refine ⟨project n g,?_⟩
      rw [project_smul_mk]
      exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a,ha.symm⟩

theorem projective_two_pretransitive (n : ℕ) :
    MulAction.IsMultiplyPretransitive (PSL(n,K)) (Points n) 2 := by
  apply MulAction.is_two_pretransitive_iff.mpr
  intro a b c d hab hcd
  obtain ⟨g,hg⟩ := move_point a c
  have hBC : g • b≠c := by
    rw [← hg]
    intro he
    exact hab ((MulAction.injective g he).symm)
  obtain ⟨t,ht,ht'⟩ := move_point_fix c (g • b) d hBC hcd.symm
  refine ⟨t*g,?_ ,?_⟩
  · rw [SemigroupAction.mul_smul,hg,ht]
  · rw [SemigroupAction.mul_smul,ht']

#print axioms projective_two_pretransitive
#print axioms faithful_projective
end HS.AlmostSimple.TernaryRankOne
