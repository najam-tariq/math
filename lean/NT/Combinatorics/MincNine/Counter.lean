import NT.Combinatorics.MincNine.Model

namespace Minc

def allowed (m : ℕ) (j : I) : Bool := !m.testBit j.val
def reserve (m : ℕ) (j : I) : ℕ := m ||| 2^j.val

def count : List Row→ℕ→ℕ
  | [],_ => 1
  | r::t,m =>
      (if allowed m r.a then count t (reserve m r.a) else 0)+
      (if allowed m r.b then count t (reserve m r.b) else 0)+
      (if allowed m r.c then count t (reserve m r.c) else 0)

end Minc
