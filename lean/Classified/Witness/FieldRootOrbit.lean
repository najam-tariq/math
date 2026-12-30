module

public import Witness.FieldCorner

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

def reindexAut (e : Equiv.Perm (Fin n)) : MulAut (SL(n,K)) where
  toFun g := ⟨g.val.submatrix e.symm e.symm,(det_submatrix_equiv_self _ _).trans g.prop⟩
  invFun g := ⟨g.val.submatrix e e,(det_submatrix_equiv_self _ _).trans g.prop⟩
  left_inv g := by apply Subtype.ext; ext i j; simp
  right_inv g := by apply Subtype.ext; ext i j; simp
  map_mul' g h := Subtype.ext (Matrix.submatrix_mul_equiv g.val h.val e.symm e.symm e.symm).symm


private theorem to_standard (hn : 3≤n) (a : K) (i j : Fin n) (h : i≠j) :
    ∃ g : MulAut (PSL(n,K)), g (gen (lo hn) (hi hn) (ends hn).ne a) = gen i j h a := by
  let r := Equiv.swap (lo hn) i
  have ha : r (lo hn)=i := Equiv.swap_apply_left _ _
  have he : i≠r (hi hn) := by rw [←ha]; exact r.injective.ne (ends hn).ne
  let b := Equiv.swap (r (hi hn)) j
  let e := r.trans b
  have hei : e (lo hn)=i := by
    change b (r (lo hn))=i
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne he h
  have hj : e (hi hn)=j := Equiv.swap_apply_left _ _
  refine ⟨descend (reindexAut e),?_⟩
  rw [gen,gen,descend_apply]
  apply congrArg (project n)
  apply Subtype.ext
  change (elementary _ _ _ a).val.submatrix e.symm e.symm = (elementary _ _ _ a).val
  rw [elementary_raw,elementary_raw,Matrix.transvection,Matrix.transvection]
  simp only [Matrix.submatrix_add,Pi.add_apply,Matrix.submatrix_one_equiv,
    Matrix.submatrix_single_equiv,Equiv.symm_symm,hei,hj]

private theorem scalar_move (hn : 3≤n) {a b : K} (ha : a≠0) (hb : b≠0) :
    IsConj (gen (lo hn) (hi hn) (ends hn).ne a) (gen (lo hn) (hi hn) (ends hn).ne b) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
  let r (c : K) : ShearRows K (m+2) :=
    Multiplicative.ofAdd (fun i => (Pi.single (hi hn) c : V K (m+3)) i.succ)
  have he (c : K) : projectShear K (m+2) (r c)=gen (lo hn) (hi hn) (ends hn).ne c := by
    have hr : FieldRankOne.row (r c)=Pi.single (hi hn) c := by
      funext i
      cases i using Fin.cases
      · change (0:K)=(Pi.single (hi hn) c : V K (m+3)) (lo hn)
        simp [(ends hn).ne]
      · rfl
    apply congrArg (project (m+3))
    apply Subtype.ext
    change T (Pi.single 0 1) (FieldRankOne.row (r c))=T (Pi.single (lo hn) 1) (Pi.single (hi hn) c)
    rw [hr]; rfl
  have hh (c : K) (hc : c≠0) : r c≠1 := by
    intro ht
    exact gen_ne _ _ (ends hn).ne hc (by rw [←he,ht,map_one])
  rw [←he,←he]
  exact isConj_iff.mpr (projectShear_conj _ _ (hh a ha) (hh b hb))

theorem gen_root [Finite K] (hn : 3≤n) (f : MulAut (PSL(n,K))) (i j : Fin n)
    (h : i≠j) {b : K} (hb : b≠0) : Root (f (gen i j h b)) := by
  obtain ⟨a,ha,hf⟩ := corner_orbit (K:=K) hn
  obtain ⟨u,hu⟩ := isConj_iff.mp (scalar_move hn ha hb)
  obtain ⟨g,hg⟩ := to_standard hn b i j h
  rw [←hg,←hu]
  exact hf (f*g*MulAut.conj u)

#print axioms gen_root

end HS.AlmostSimple.FieldGeometry
