module

public import Witness.ProjectiveAction
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.Iwasawa

@[expose] public section

open Matrix
open scoped MatrixGroups Pointwise LinearAlgebra.Projectivization

namespace HS.AlmostSimple.FieldRankOne

variable {K : Type*} [Field K]

abbrev V (K : Type*) (n : ℕ) := Fin n → K
abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K

variable {n : ℕ}

def T (u v : V K n) : Mat K n := 1 + vecMulVec u v

private theorem vec_add (u x y : V K n) :
    vecMulVec u (x+y) = vecMulVec u x + vecMulVec u y := by
  ext i j
  simp [vecMulVec_apply,mul_add]

theorem T_mul (u v w : V K n) (h : v ⬝ᵥ u = 0) :
    T u v * T u w = T u (v+w) := by
  simp only [T,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,vecMulVec_mul_vecMulVec,
    h,zero_smul,vecMulVec_zero,add_zero,vec_add,add_assoc]

theorem det_rankOne (u v : V K n) : (T u v).det=1+v ⬝ᵥ u := by
  have h : replicateCol Unit u * replicateRow Unit v=vecMulVec u v := by
    ext i j
    simp [Matrix.mul_apply,Matrix.vecMulVec_apply]
  rw [T,←h,Matrix.det_one_add_replicateCol_mul_replicateRow]

def element (u v : V K n) (h : v ⬝ᵥ u = 0) : SL(n,K) :=
  ⟨T u v,by rw [det_rankOne,h,add_zero]⟩

theorem element_basis (i j : Fin n) (h : i≠j) (a : K) :
    (element (Pi.single i 1) (Pi.single j a) (by rw [dotProduct_single_one]; simp [h])).val =
      Matrix.transvection i j a := by
  change 1+vecMulVec (Pi.single i 1) (Pi.single j a)=1+single i j a
  congr 1
  ext r s
  by_cases hr : r=i <;> by_cases hs : s=j <;> simp [vecMulVec_apply,Matrix.single,hr,hs,Ne.symm]

theorem mulVec_element (u v x : V K n) (h : v ⬝ᵥ u = 0) :
    (element u v h).val *ᵥ x = x + (v ⬝ᵥ x) • u := by
  change (1+vecMulVec u v) *ᵥ x = _
  rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.vecMulVec_mulVec]
  congr 1
  ext i
  exact mul_comm _ _

def rootGroup (u : V K n) : Subgroup (SL(n,K)) where
  carrier := {g | ∃ v : V K n, v ⬝ᵥ u = 0 ∧ g.val = T u v}
  one_mem' := ⟨0,by simp,by simp [T]⟩
  mul_mem' := by
    rintro a b ⟨v,hv,ha⟩ ⟨w,hw,hb⟩
    refine ⟨v+w, by rw [add_dotProduct,hv,hw,add_zero],?_⟩
    change a.val*b.val = T u (v+w)
    rw [ha,hb,T_mul u v w hv]
  inv_mem' := by
    rintro a ⟨v,hv,ha⟩
    have hneg : (-v) ⬝ᵥ u=0 := by rw [neg_dotProduct,hv,neg_zero]
    let b := element u (-v) hneg
    have hB : a*b = 1 := by
      apply Subtype.ext
      change a.val*T u (-v)=(1:Mat K n)
      rw [ha,T_mul u v (-v) hv,add_neg_cancel]
      simp [T]
    have hi : a⁻¹=b := by calc
      _ = a⁻¹*(a*b) := by rw [hB,mul_one]
      _ = b := by simp
    exact ⟨-v,hneg,by rw [hi]; rfl⟩

theorem rootGroup_commute (u : V K n) {g h : SL(n,K)}
    (hg : g ∈ rootGroup u) (hh : h ∈ rootGroup u) : Commute g h := by
  obtain ⟨v,hv,hG⟩ := hg
  obtain ⟨w,hw,hH⟩ := hh
  apply Subtype.ext
  change g.val*h.val=h.val*g.val
  rw [hG,hH,T_mul u v w hv,T_mul u w v hw,add_comm]

theorem raw_inv_mul (g : SL(n,K)) : (g⁻¹).val*g.val=(1:Mat K n) := by
  change (g⁻¹*g).val=(1:SL(n,K)).val
  rw [inv_mul_cancel]

theorem raw_mul_inv (g : SL(n,K)) : g.val*(g⁻¹).val=(1:Mat K n) := by
  change (g*g⁻¹).val=(1:SL(n,K)).val
  rw [mul_inv_cancel]

theorem conj_root_mem (g : SL(n,K)) {h : SL(n,K)} {u : V K n} (hh : h ∈ rootGroup u) :
    MulAut.conj g h ∈ rootGroup (g.val *ᵥ u) := by
  obtain ⟨v,hv,he⟩ := hh
  refine ⟨v ᵥ* (g⁻¹).val,?_,?_⟩
  · rwa [Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,raw_inv_mul,Matrix.vecMul_one]
  · change g.val*h.val*(g⁻¹).val = _
    rw [he,T,T,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,raw_mul_inv,
      Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]

abbrev Points (K : Type*) [Field K] (n : ℕ) := ℙ K (V K n)

abbrev project (n : ℕ) : SL(n,K) →* PSL(n,K) :=
  QuotientGroup.mk' (Subgroup.center (SL(n,K)))

instance : MulAction (PSL(n,K)) (Points K n) :=
  MulAction.compHom _ projectiveSpecialLinearAction

theorem faithful_projective (n : ℕ) : FaithfulSMul (PSL(n,K)) (Points K n) := by
  constructor
  intro g h hEq
  exact projectiveSpecialLinearAction_injective (Equiv.ext hEq)

theorem project_smul_mk (g : SL(n,K)) (v : V K n) (hv : v≠0) :
    project (K:=K) n g • Projectivization.mk K v hv =
      Projectivization.mk K (g.val *ᵥ v)
        ((SpecialLinearGroup.toLin' g).map_ne_zero_iff.mpr hv) := by
  change projectivePerm (SpecialLinearGroup.toLin' g) (Projectivization.mk K v hv) = _
  rw [projectivePerm_mk]
  rfl

private theorem functional_dot (f : Module.Dual K (V K n)) :
    ∃ v : V K n, ∀ x : V K n, v ⬝ᵥ x = f x := by
  let b := Pi.basisFun K (Fin n)
  let v : V K n := fun i => f (b i)
  refine ⟨v,fun x => ?_⟩
  have h := congrArg f (b.sum_repr x)
  simpa [v,b,dotProduct,map_sum,map_smul,smul_eq_mul,mul_comm] using h

private theorem functional_avoid (p x y : V K n)
    (hx : x∉Submodule.span K ({p}:Set (V K n)))
    (hy : y∉Submodule.span K ({p}:Set (V K n))) :
    ∃ f : Module.Dual K (V K n), f p=0 ∧ f x≠0 ∧ f y≠0 := by
  let W := Submodule.span K ({p}:Set (V K n))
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

/-- A rank-one transvection can fix a prescribed vector and carry another
into any line different from the prescribed line. -/
theorem move_line_fix_vector (p x y : V K n)
    (hx : x∉Submodule.span K ({p}:Set (V K n)))
    (hy : y∉Submodule.span K ({p}:Set (V K n))) :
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

private theorem vector_not_span {p x : V K n} {hp : p≠0} {hx : x≠0}
    (h : Projectivization.mk K x hx ≠ Projectivization.mk K p hp) :
    x∉Submodule.span K ({p}:Set (V K n)) := by
  intro he
  exact h ((Projectivization.mk_eq_mk_iff' K x p hx hp).mpr (Submodule.mem_span_singleton.mp he))

theorem move_point_fix (p x y : Points K n) (hx : x≠p) (hy : y≠p) :
    ∃ g : PSL(n,K), g•p=p ∧ g•x=y := by
  induction p using Projectivization.ind with
  | h p hp =>
    induction x using Projectivization.ind with
    | h x hX =>
      induction y using Projectivization.ind with
      | h y hY =>
        obtain ⟨g,a,hp',hx'⟩ := move_line_fix_vector p x y (vector_not_span hx) (vector_not_span hy)
        refine ⟨project (K:=K) n g,?_,?_⟩
        · rw [project_smul_mk]
          exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1,by rw [one_smul,hp']⟩
        · rw [project_smul_mk]
          exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a,hx'.symm⟩

theorem move_point (x y : Points K n) : ∃ g : PSL(n,K), g•x=y := by
  induction x using Projectivization.ind with
  | h x hx =>
    induction y using Projectivization.ind with
    | h y hy =>
      have hx' : x∉Submodule.span K ({0}:Set (V K n)) := by simpa using hx
      have hy' : y∉Submodule.span K ({0}:Set (V K n)) := by simpa using hy
      obtain ⟨g,a,_,ha⟩ := move_line_fix_vector 0 x y hx' hy'
      refine ⟨project (K:=K) n g,?_⟩
      rw [project_smul_mk]
      exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a,ha.symm⟩

theorem projective_two_pretransitive (n : ℕ) :
    MulAction.IsMultiplyPretransitive (PSL(n,K)) (Points K n) 2 := by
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

#print axioms det_rankOne
#print axioms rootGroup_commute
#print axioms conj_root_mem
#print axioms projective_two_pretransitive
#print axioms faithful_projective
end HS.AlmostSimple.FieldRankOne
