import Witness.LanfordFastGrid
import Witness.LanfordForwardTube

namespace FeigenbaumTangency.LanfordGrid

theorem mulRaw_comm (p q : Row) : mulRaw p q=mulRaw q p := by
  have h : coeffs (mulRaw p q) (1*1)=coeffs (mulRaw q p) (1*1) := by
    rw [coeffs_mulRaw,coeffs_mulRaw,wienerMul_comm]
  apply List.ext_getElem
  · simp [mulRaw,add_comm]
  · intro n hp hq
    have hh := congrArg (fun v : WienerCoeffs => v n) h
    simp only [coeffs_apply] at hh
    norm_num at hh
    have h₀ : (mulRaw p q).getD n 0=(mulRaw q p).getD n 0 := by exact_mod_cast hh
    rw [List.getD_eq_getElem _ 0 hp,List.getD_eq_getElem _ 0 hq] at h₀
    exact h₀

theorem Ball.mul_comm (n : ℕ) (a b : Ball) : a.mul n b=b.mul n a := by
  unfold Ball.mul
  rw [mulRaw_comm a.center b.center]
  let raw := mulRaw b.center a.center
  let q := round n unit raw
  let E := distanceNumerator raw q unit
  change (⟨q,quotientUpper (E+mass a.center*b.radius+a.radius*mass b.center+a.radius*b.radius) unit⟩:Ball)=
    ⟨q,quotientUpper (E+mass b.center*a.radius+b.radius*mass a.center+b.radius*a.radius) unit⟩
  rw [show E+mass a.center*b.radius+a.radius*mass b.center+a.radius*b.radius=
    E+mass b.center*a.radius+b.radius*mass a.center+b.radius*a.radius by ring]

/-- The faster grid operations are equal as rounded balls, not merely
new enclosures for the same operator. -/
theorem Ball.mul_eq_fast (n : ℕ) (a b : Ball) : a.mul n b=a.mulFast n b := by
  rw [Ball.mulFast_eq,Ball.mul_comm]

theorem Ball.hornerFast_eq (n : ℕ) (x : Ball) (p : Row) :
    x.hornerFast n p=x.horner n p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [Ball.hornerFast,Ball.horner,Ball.mulFast_eq,ih]
    rw [Ball.mul_comm n x (x.horner n p)]

#print axioms Ball.mul_eq_fast
#print axioms Ball.hornerFast_eq

end FeigenbaumTangency.LanfordGrid
