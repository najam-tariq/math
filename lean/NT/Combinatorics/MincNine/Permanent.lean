import NT.Combinatorics.MincNine.Counter

set_option maxRecDepth 2048

namespace Minc
open Finset Function
open scoped BigOperators

theorem count_step (r : Row) (t : List Row) (m : ℕ) :
    count (r::t) m = ∑ j,
      if allowed m j then r.val j*count t (reserve m j) else 0 := by
  simp only [count,Row.val,add_mul,ite_mul,one_mul,zero_mul]
  rw [show (fun j=> if allowed m j then
      ((if r.a=j then count t (reserve m j) else 0)+
       (if r.b=j then count t (reserve m j) else 0))+
       (if r.c=j then count t (reserve m j) else 0) else 0) =
     (fun j=>
       (if r.a=j then (if allowed m j then count t (reserve m j) else 0) else 0)+
       (if r.b=j then (if allowed m j then count t (reserve m j) else 0) else 0)+
       (if r.c=j then (if allowed m j then count t (reserve m j) else 0) else 0)) by
        funext j; by_cases h : allowed m j <;> simp [h]]
  simp [Finset.sum_add_distrib]

private theorem reserve_iff (m : ℕ) (i j : I) :
    allowed (reserve m i) j ↔ allowed m j ∧ i≠j := by
  simp [allowed,reserve,Nat.testBit_or,Nat.testBit_two_pow,Fin.val_inj]

def valid {n : ℕ} (m : ℕ) (v : Fin n→I) : Prop :=
  Injective v ∧ ∀ i, allowed m (v i)

private theorem valid_cons {n : ℕ} (m : ℕ) (j : I) (v : Fin n→I) :
    valid m (Fin.cons j v) ↔ (allowed m j ∧ valid (reserve m j) v) := by
  constructor
  · rintro ⟨hinj,ha⟩
    refine ⟨ha 0,⟨fun a b hab=>?_,fun i => ?_⟩⟩
    · exact Fin.succ_inj.mp (hinj (a₁:=a.succ) (a₂:=b.succ) (by simpa using hab))
    · apply (reserve_iff m j (v i)).mpr
      refine ⟨ha i.succ,fun he=>?_⟩
      have hh : (Fin.cons j v : Fin (n+1)→I) 0  = (@Fin.cons n (fun _=>I) j v) i.succ := by simpa using he
      exact (Fin.succ_ne_zero i) (hinj hh).symm
  · rintro ⟨hj,hinj,ha⟩
    constructor
    · intro a b hab
      revert hab
      refine Fin.cases ?_ (fun a=> ?_) a
      · refine Fin.cases (fun _=>rfl) (fun b h=>?_) b
        exact ((reserve_iff m j (v b)).mp (ha b)).2 h |>.elim
      · refine Fin.cases (fun h=>?_) (fun b h=>congrArg Fin.succ (hinj h)) b
        exact ((reserve_iff m j (v a)).mp (ha a)).2 h.symm |>.elim
    · exact fun i=>Fin.cases hj (fun i=>(reserve_iff m j (v i)).mp (ha i) |>.1) i

noncomputable def matchingSum (rs : List Row) (m : ℕ) : ℕ := by
  classical
  exact ∑ v : Fin rs.length→I, if valid m v then ∏ i : Fin rs.length,(rs[i.val]'i.isLt).val (v i) else 0

theorem count_sound (rs : List Row) (m : ℕ) : count rs m=matchingSum rs m := by
  classical
  induction rs generalizing m with
  | nil =>
    have h (v : Fin ([] : List Row).length→I) : valid m v :=
      ⟨fun i=>i.elim0,fun i=>i.elim0⟩
    rw [count,matchingSum]
    simp only [h,if_true,Fin.prod_univ_zero]
    simp
  | cons r t ih =>
    rw [count_step]
    unfold matchingSum
    let e : (I×(Fin t.length→I)) ≃ (Fin (r::t).length→I) :=
      Fin.consEquiv (fun _ : Fin (t.length+1)=>I)
    let f (v : Fin (r::t).length→I) : ℕ :=
      if valid m v then ∏ i : Fin (r::t).length,((r::t)[i.val]'i.isLt).val (v i) else 0
    change _=∑ v,f v
    rw [← Equiv.sum_comp e f]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    have hterm (v : Fin t.length→I) :
        f (e (j,v)) = if allowed m j ∧ valid (reserve m j) v then
          r.val j*(∏ i : Fin t.length,(t[i.val]'i.isLt).val (v i)) else 0 := by
      let u : Fin (t.length+1)→I := @Fin.cons t.length (fun _=>I) j v
      change (if valid m u then
          ∏ i : Fin (t.length+1),((r::t)[i.val]'i.isLt).val (u i) else 0)=_
      have hu := valid_cons m j v
      change valid m u ↔ _ at hu
      rw [hu,Fin.prod_univ_succ]
      simp only [u,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,
        List.getElem_cons_zero,List.getElem_cons_succ]
    simp only [hterm]
    by_cases hj : allowed m j
    · simp only [hj,if_true,true_and,ih,matchingSum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> simp
    · simp [hj]

private noncomputable def injectiveEquiv : Equiv.Perm I ≃ {v : I→I // Injective v} where
  toFun p := ⟨p,p.injective⟩
  invFun p := Equiv.ofBijective p.val ⟨p.property,Finite.surjective_of_injective p.property⟩
  left_inv p := by ext i; rfl
  right_inv p := by apply Subtype.ext; rfl

theorem count_matrix (rs : I→Row) :
    count (List.ofFn rs) 0=(Matrix.of (fun i j=> (rs i).val j) : Mat).permanent := by
  rw [count_sound,← Matrix.permanent_transpose]
  classical
  unfold matchingSum Matrix.permanent
  let e : (I→I) ≃ (Fin (List.ofFn rs).length→I) :=
    Equiv.arrowCongr (finCongr (List.length_ofFn.symm)) (Equiv.refl I)
  rw [← Equiv.sum_comp e]
  simp only [valid,allowed,Nat.zero_testBit,Bool.not_false,Bool.coe_true,implies_true,and_true]
  have hinj (v : I→I) : Injective (e v) ↔ Injective v := by
    change Injective (v ∘ (finCongr _).symm) ↔ Injective v
    constructor
    · intro h a b hab
      let f : I ≃ Fin (List.ofFn rs).length := finCongr List.length_ofFn.symm
      apply f.injective
      apply h
      simpa [f,Function.comp_def] using hab
    · exact fun h=>h.comp (finCongr _).symm.injective
  simp only [hinj]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  rw [Finset.subtype_univ,← Equiv.sum_comp injectiveEquiv]
  apply Finset.sum_congr rfl
  intro p _
  apply Fintype.prod_equiv ((finCongr (List.length_ofFn.symm)) : I ≃ Fin (List.ofFn rs).length).symm
  intro i
  rw [List.getElem_ofFn]
  rfl

end Minc
