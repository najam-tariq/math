import Witness.LanfordForwardBallArithmetic

namespace FeigenbaumTangency.LanfordGrid

namespace Fast

/-- Addition by a single traversal of the two coefficient rows. -/
def add : Row → Row → Row
  | [], b => b
  | a, [] => a
  | a::p, b::q => (a+b)::add p q

theorem length_add (p q : Row) : (add p q).length=max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp [add,ih,Nat.succ_max_succ]

theorem getD_add (p q : Row) (n : ℕ) :
    (add p q).getD n 0=p.getD n 0+q.getD n 0 := by
  induction p generalizing q n with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q =>
      cases n with
      | zero => rfl
      | succ n => simp only [add,List.getD_cons_succ,ih]

/-- Recursive convolution in ascending order. A zero coefficient only
shifts the recursively computed row, with no extra multiplication. -/
def mul : Row → Row → Row
  | [], q => List.replicate q.length 0
  | a::p, q =>
    if a=0 then 0::mul p q
    else add (q.map (a*·)) (0::mul p q)

theorem length_mul (p q : Row) : (mul p q).length=p.length+q.length := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    simp only [mul]
    split
    · simp [ih]; omega
    · simp only [length_add,List.length_map,List.length_cons,ih]
      omega

theorem conv_nil_left (q : Row) (n : ℕ) : conv [] q n=0 := by simp [conv]

theorem conv_cons_zero (a : ℤ) (p q : Row) : conv (a::p) q 0=a*q.getD 0 0 := by
  simp [conv]

theorem conv_cons_succ (a : ℤ) (p q : Row) (n : ℕ) :
    conv (a::p) q (n+1)=a*q.getD (n+1) 0+conv p q n := by
  unfold conv
  rw [List.range_succ_eq_map]
  simp only [List.map_cons,List.map_map,List.getD_cons_zero,List.sum_cons,Nat.sub_zero]
  apply congrArg (a*q.getD (n+1) 0+·)
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  change (a::p).getD (j+1) 0*q.getD (n+1-(j+1)) 0=_
  rw [List.getD_cons_succ,Nat.add_sub_add_right]

theorem getD_mul (p q : Row) (n : ℕ) : (mul p q).getD n 0=conv p q n := by
  induction p generalizing n with
  | nil =>
    rw [mul,conv_nil_left]
    simp
  | cons a p ih =>
    cases n with
    | zero =>
      rw [conv_cons_zero,mul]
      split
      · rename_i h
        simp [h]
      · rw [getD_add,List.getD_cons_zero,add_zero]
        simpa only [mul_zero] using (List.getD_map (n:=0) q (0:ℤ) (a*·))
    | succ n =>
      rw [conv_cons_succ,mul]
      split
      · rename_i h
        simpa only [h,zero_mul,zero_add,List.getD_cons_succ] using ih n
      · rw [getD_add,List.getD_cons_succ,ih]
        have h := List.getD_map (n:=n+1) q (0:ℤ) (a*·)
        simpa only [mul_zero] using congrArg (·+conv p q n) h

theorem mul_eq (p q : Row) : mul p q=mulRaw p q := by
  apply List.ext_getElem
  · simp [mulRaw,length_mul]
  · intro n hp hq
    rw [←List.getD_eq_getElem _ 0 hp,←List.getD_eq_getElem _ 0 hq,getD_mul,getD_mulRaw]

end Fast

def Ball.mulFast (n : ℕ) (a b : Ball) : Ball :=
  let raw := Fast.mul b.center a.center
  let q := round n unit raw
  ⟨q,quotientUpper (distanceNumerator raw q unit+
    mass b.center*a.radius+b.radius*mass a.center+b.radius*a.radius) unit⟩

theorem Ball.mulFast_eq (n : ℕ) (a b : Ball) : a.mulFast n b=b.mul n a := by
  simp only [Ball.mulFast,Ball.mul,Fast.mul_eq]

theorem Ball.mulFast_sound (n : ℕ) {a b : Ball} {u v : WienerCoeffs}
    (ha : a.Encloses u) (hb : b.Encloses v) :
    (a.mulFast n b).Encloses (wienerMul u v) := by
  rw [Ball.mulFast_eq,wienerMul_comm]
  exact Ball.mul_sound n hb ha

def Ball.hornerFast (n : ℕ) (x : Ball) : Row → Ball
  | [] => Ball.exact []
  | a::p => (Ball.exact [a]).add ((hornerFast n x p).mulFast n x)

def Ball.hornerFastFrom (n : ℕ) (x : Ball) : Row → Ball → Ball
  | [], y => y
  | a::p, y => (Ball.exact [a]).add ((hornerFastFrom n x p y).mulFast n x)

theorem Ball.hornerFast_append (n : ℕ) (x : Ball) (p q : Row) :
    x.hornerFast n (p++q)=x.hornerFastFrom n p (x.hornerFast n q) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [List.cons_append,hornerFast,hornerFastFrom,ih]

theorem Ball.hornerFast_sound (n : ℕ) {x : Ball} {v : WienerCoeffs}
    (hx : x.Encloses v) (hv : ‖v‖≤1) (p : Row) :
    (x.hornerFast n p).Encloses (wienerComp (coeffs p unit) v) := by
  induction p with
  | nil => simpa only [hornerFast,coeffs_nil,wienerComp_zero_outer] using exact_sound []
  | cons a p ih =>
      rw [wienerComp_coeffs_cons a p v hv,hornerFast,←abs_const a]
      exact add_sound (exact_sound [a]) (mulFast_sound n ih hx)

#print axioms Fast.mul_eq
#print axioms Ball.mulFast_sound
#print axioms Ball.hornerFast_sound

end FeigenbaumTangency.LanfordGrid
