import NT.MathematicalPhysics.ExternalPotentials.PairingGraphCodes

namespace KontsevichExternal

namespace NatPolynomialCheck

/-- A monomial is a sorted list of its variable occurrences. A polynomial
stores monomials and nonnegative coefficients; evaluation is over any
commutative semiring. -/
abbrev Term := List ℕ × ℕ
abbrev Poly := List Term

def lexLE : List ℕ → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | a::l,b::r => if a=b then lexLE l r else decide (a<b)

def insertTerm (t : Term) : Poly → Poly
  | [] => [t]
  | u::p =>
    if t.1=u.1 then (t.1,t.2+u.2)::p
    else if lexLE t.1 u.1 then t::u::p else u::insertTerm t p

def add (p q : Poly) : Poly := p.foldr insertTerm q

def mulTerm (t u : Term) : Term := (sortGraphEdges (t.1++u.1),t.2*u.2)

def mul (p q : Poly) : Poly := p.foldr (fun t r => add (q.map (mulTerm t)) r) []

variable {R : Type*} [CommSemiring R]

def evalTerm (x : ℕ → R) (t : Term) : R := (t.2:R)*(t.1.map x).prod
def eval (x : ℕ → R) (p : Poly) : R := (p.map (evalTerm x)).sum

theorem eval_insert (x : ℕ → R) (t : Term) (p : Poly) :
    eval x (insertTerm t p)=evalTerm x t+eval x p := by
  induction p with
  | nil => simp [insertTerm,eval]
  | cons u p ih =>
    rw [insertTerm]
    split
    · rename_i h
      simp [eval,evalTerm,h,add_mul,add_assoc]
    · split
      · simp [eval]
      · change evalTerm x u + eval x (insertTerm t p)=
          evalTerm x t+(evalTerm x u+eval x p)
        rw [ih]
        exact add_left_comm _ _ _

theorem eval_add (x : ℕ → R) (p q : Poly) :
    eval x (add p q)=eval x p+eval x q := by
  induction p with
  | nil => simp [add,eval]
  | cons t p ih =>
    change eval x (insertTerm t (add p q))=evalTerm x t+eval x p+eval x q
    rw [eval_insert,ih,add_assoc]

theorem eval_mulTerm (x : ℕ → R) (t u : Term) :
    evalTerm x (mulTerm t u)=evalTerm x t*evalTerm x u := by
  have hp := (sortGraphEdges_perm (t.1++u.1)).map x
  simp only [evalTerm,mulTerm,Nat.cast_mul,hp.prod_eq,List.map_append,List.prod_append]
  ac_rfl

theorem eval_mul (x : ℕ → R) (p q : Poly) :
    eval x (mul p q)=eval x p*eval x q := by
  induction p with
  | nil => simp [mul,eval]
  | cons t p ih =>
    change eval x (add (q.map (mulTerm t)) (mul p q))=(evalTerm x t+eval x p)*eval x q
    rw [eval_add,ih,add_mul]
    congr 1
    unfold eval
    simp only [List.map_map,Function.comp_def,eval_mulTerm,List.sum_map_mul_left]

#print axioms eval_mul

end NatPolynomialCheck
end KontsevichExternal
