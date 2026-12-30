module

public import Witness.QuadSingular

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap


def factor (q R i : ℕ) := (q^(i+1)-1)*(q^i*R+1)*(q^(2*i)*R)
def volume (q R d : ℕ) := ∏ i ∈ Finset.range d, factor q R i

variable [Finite K] [Finite E]

theorem full_order (h : Q.Anisotropic) (d : ℕ) :
    Nat.card (orth (form Q d)) =
      Nat.card (orth Q)*volume (Nat.card K) (Nat.card E) d := by
  induction d with
  | zero =>
    rw [←Nat.card_congr (changeOrth Q _ emptyBlock (empty_eval Q)).toEquiv]
    simp [volume]
  | succ d ih =>
    have hr : Regular Q := fun x hx _ => h x hx
    have hh := singular_card (plane (form Q d))
    rw [change_null _ _ (insertPair K E d) (insert_eval Q),null_number Q h] at hh
    rw [←Nat.card_congr (changeOrth _ _ (insertPair K E d) (insert_eval Q)).toEquiv,
      plane_size _ (form_regular Q hr d),Nat.add_right_cancel hh,space_card,ih]
    unfold volume
    rw [Finset.prod_range_succ]
    unfold factor
    ring

theorem divides_order (h : Q.Anisotropic) (d : ℕ) :
    Nat.card (POmega Q d) ∣ Nat.card (orth Q)*volume (Nat.card K) (Nat.card E) d := by
  rw [←full_order Q h]
  exact (Subgroup.center (commutator (orth (form Q d)))).card_quotient_dvd_card.trans
    (commutator (orth (form Q d))).card_subgroup_dvd_card

#print axioms full_order
#print axioms divides_order

end
end HS.AlmostSimple.Quadratic
