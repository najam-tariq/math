import NT.MathematicalPhysics.ExternalPotentials.GraphPolynomials

namespace KontsevichExternal.NatPolynomialCheck

/-- Linear merge of two sparse coefficient lists. Evaluation is correct
without a sortedness assumption; sorted inputs give the canonical list. -/
def mergeStep (t : Term) (p : Poly) (tailSum : Poly → Poly) : Poly → Poly
  | [] => t::p
  | u::q =>
    if t.1=u.1 then (t.1,t.2+u.2)::tailSum q
    else if lexLE t.1 u.1 then t::tailSum (u::q)
    else u::mergeStep t p tailSum q

def merge : Poly → Poly → Poly
  | [],q => q
  | t::p,q => mergeStep t p (merge p) q

def fastSum (ps : List Poly) : Poly := ps.foldr merge []

variable {R : Type*} [CommSemiring R]

theorem eval_mergeStep (x : ℕ → R) (t : Term) (p q : Poly) (tailSum : Poly → Poly)
    (h : ∀ r, eval x (tailSum r)=eval x p+eval x r) :
    eval x (mergeStep t p tailSum q)=evalTerm x t+eval x p+eval x q := by
  induction q with
  | nil => simp [mergeStep,eval]
  | cons u q ih =>
    rw [mergeStep]
    split
    · rename_i he
      change evalTerm x (t.1,t.2+u.2)+eval x (tailSum q)=
        evalTerm x t+eval x p+(evalTerm x u+eval x q)
      rw [h]
      simp only [evalTerm,he,Nat.cast_add,add_mul]
      abel
    · split
      · change evalTerm x t+eval x (tailSum (u::q))=_
        rw [h]
        ac_rfl
      · change evalTerm x u+eval x (mergeStep t p tailSum q)=
          evalTerm x t+eval x p+(evalTerm x u+eval x q)
        rw [ih]
        abel

theorem eval_merge (x : ℕ → R) (p q : Poly) : eval x (merge p q)=eval x p+eval x q := by
  induction p generalizing q with
  | nil => simp [merge,eval]
  | cons t p ih => exact eval_mergeStep x t p q (merge p) ih

theorem eval_fastSum (x : ℕ → R) (ps : List Poly) :
    eval x (fastSum ps)=(ps.map (eval x)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change eval x (merge p (fastSum ps))=eval x p+(ps.map (eval x)).sum
    rw [eval_merge,ih]

/-- Multiply by shifting each sparse list and merging the resulting
lists. For the homogeneous products here each shift preserves key order. -/
def fastMul (p q : Poly) : Poly := fastSum (p.map fun t => q.map (mulTerm t))

theorem eval_fastMul (x : ℕ → R) (p q : Poly) :
    eval x (fastMul p q)=eval x p*eval x q := by
  unfold fastMul
  rw [eval_fastSum,List.map_map]
  unfold eval
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def,List.map_map,eval_mulTerm,List.sum_map_mul_left]

def fastProd (ps : List Poly) : Poly := ps.foldr fastMul (constant 1)

theorem eval_fastProd (x : ℕ → R) (ps : List Poly) :
    eval x (fastProd ps)=(ps.map (eval x)).prod := by
  induction ps with
  | nil => simp [fastProd]
  | cons t ps ih =>
    change eval x (fastMul t (fastProd ps))=eval x t*(ps.map (eval x)).prod
    rw [eval_fastMul,ih]

#print axioms eval_fastSum
#print axioms eval_fastMul

end KontsevichExternal.NatPolynomialCheck
