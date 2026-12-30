module

public import Witness.FieldRootLines

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

def graphSL (K : Type) [Field K] (n : ℕ) : MulAut (SL(n,K)) where
  toFun g := g⁻¹.transpose
  invFun g := g.transpose⁻¹
  left_inv g := by
    change g⁻¹.transpose.transpose⁻¹=g
    rw [show g⁻¹.transpose.transpose=g⁻¹ from Subtype.ext (Matrix.transpose_transpose _),inv_inv]
  right_inv g := by
    change (g.transpose⁻¹)⁻¹.transpose=g
    rw [inv_inv]
    exact Subtype.ext (Matrix.transpose_transpose _)
  map_mul' g h := by
    rw [_root_.mul_inv_rev]
    exact Subtype.ext (Matrix.transpose_mul _ _)

def graph (K : Type) [Field K] (n : ℕ) : MulAut (PSL(n,K)) := descend (graphSL K n)

theorem el_add (i j : Fin n) (h : i≠j) (a b : K) :
    elementary i j h (a+b) = elementary i j h a * elementary i j h b := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul,elementary_raw,elementary_raw,elementary_raw,
    Matrix.transvection_mul_transvection_same _ _ h]

theorem gen_add (i j : Fin n) (h : i≠j) (a b : K) :
    gen i j h (a+b) = gen i j h a * gen i j h b := by
  rw [gen,el_add,map_mul]; rfl

theorem graph_gen (i j : Fin n) (h : i≠j) (a : K) :
    graph K n (gen i j h a)=gen j i h.symm (-a) := by
  have hi : (elementary i j h a)⁻¹=elementary i j h (-a) := by
    apply inv_eq_of_mul_eq_one_right
    rw [←el_add,add_neg_cancel]
    exact Subtype.ext ((elementary_raw i j h 0).trans (Matrix.transvection_zero i j))
  apply congrArg (project n)
  change (elementary i j h a)⁻¹.transpose=_
  rw [hi]
  apply Subtype.ext
  change (elementary i j h (-a)).valᵀ=_
  rw [elementary_raw,elementary_raw,Matrix.transvection,Matrix.transvection,
    Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_single]

theorem adjacent (i j k : Fin n) (hij : i≠j) (hik : i≠k) (hjk : j≠k) (a b : K) :
    gen i j hij a * gen j k hjk b=gen i k hik (a*b)*(gen j k hjk b*gen i j hij a) := by
  let X : Mat K n := single i j a
  let Y : Mat K n := single j k b
  let Z : Mat K n := single i k (a*b)
  have hXY : X*Y=Z := by simp [X,Y,Z,Matrix.single_mul_single_same]
  have hYX : Y*X=0 := by dsimp [Y,X]; rw [Matrix.single_mul_single_of_ne (h:=hik.symm)]
  have hZY : Z*Y=0 := by dsimp [Z,Y]; rw [Matrix.single_mul_single_of_ne (h:=hjk.symm)]
  have hZX : Z*X=0 := by dsimp [Z,X]; rw [Matrix.single_mul_single_of_ne (h:=hik.symm)]
  unfold gen
  rw [←map_mul,←map_mul,←map_mul]
  apply congrArg (project n)
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul,elementary_raw,Matrix.transvection]
  change (1+X)*(1+Y)=(1+Z)*((1+Y)*(1+X))
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,hXY,hYX,hZY,hZX,add_zero]
  abel


theorem adjacent_ne (i j k : Fin n) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    {a b : K} (ha : a≠0) (hb : b≠0) :
    ¬Commute (gen i j hij a) (gen j k hjk b) := by
  intro h
  have he := (adjacent i j k hij hik hjk a b).symm.trans h.eq
  exact gen_ne i k hik (mul_ne_zero ha hb) (mul_right_cancel (he.trans (one_mul _).symm))

theorem row_comm (i j k : Fin n) (hij : i≠j) (hik : i≠k) {a b : K}
    (ha : a≠0) (hb : b≠0) : Commute (gen i j hij a) (gen i k hik b) :=
  (gen_edge _ _ _ ha).comm_left (gen_edge _ _ _ hb) (Same.refl _)

theorem row_tiny [Finite K] (hn : 3≤n) (f : MulAut (PSL(n,K)))
    (i j k : Fin n) (hij : i≠j) (hik : i≠k) {a b : K}
    (ha : a≠0) (hb : b≠0) : Tiny (f (gen i j hij a) * f (gen i k hik b)) := by
  rw [←map_mul]
  by_cases hjk : j=k
  · subst k
    rw [←gen_add]
    by_cases he : a+b=0
    · rw [he,zero_gen,map_one]; exact tiny_one
    exact (gen_root hn f _ _ _ he).tiny
  let g := gen j k hjk (-b/a)
  have he := congrArg (fun x => x*g⁻¹) (adjacent i j k hij hik hjk a (-b/a))
  change gen i j hij a*g*g⁻¹=gen i k hik (a*(-b/a))*(g*gen i j hij a)*g⁻¹ at he
  rw [mul_inv_cancel_right,mul_div_cancel₀ _ ha,mul_assoc (gen i k hik (-b))] at he
  rw [(row_comm i j k hij hik ha hb).eq]
  have ht : gen i k hik b*gen i j hij a=MulAut.conj g (gen i j hij a) := by
    conv_lhs => rw [he,←mul_assoc,←gen_add,add_neg_cancel,zero_gen,one_mul]
    rfl
  rw [ht]
  exact (gen_root hn (f*MulAut.conj g) i j hij ha).tiny

#print axioms adjacent
#print axioms row_tiny

end HS.AlmostSimple.FieldGeometry
