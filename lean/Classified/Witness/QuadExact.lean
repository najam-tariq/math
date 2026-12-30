module

public import Witness.QuadBase

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap


def baseSize (q s : ℕ) := if s=0 then 1 else if s=1 then 2 else 2*(q+1)
def total (q s d : ℕ) := baseSize q s*volume q (q^s) d

variable {s : ℕ} [Finite K] [Finite E]

theorem base_size (h : Q.Anisotropic) (hs : Module.finrank K E=s)
    (hl : s≤2) (hc : s=1 → (2:K)≠0) :
    Nat.card (orth Q)=baseSize (Nat.card K) s := by
  have he : Nat.card E=Nat.card K^s := by rw [Module.natCard_eq_pow_finrank (K:=K),hs]
  interval_cases s
  · haveI : Subsingleton E := (Nat.card_eq_one_iff_unique.mp (by simpa using he)).1
    haveI : Subsingleton (orth Q) := ⟨fun g k => ortho_ext Q fun _ => Subsingleton.elim _ _⟩
    exact Nat.card_unique
  · exact unary_order Q h (by rwa [pow_one] at he) (hc rfl)
  exact binary_order Q h he

theorem exact_order (h : Q.Anisotropic) (hs : Module.finrank K E=s)
    (hl : s≤2) (hc : s=1 → (2:K)≠0) (d : ℕ) :
    Nat.card (orth (form Q d))=total (Nat.card K) s d := by
  rw [full_order Q h,base_size Q h hs hl hc,Module.natCard_eq_pow_finrank (K:=K) (V:=E),hs,total]

theorem project_order_dvd (h : Q.Anisotropic) (hs : Module.finrank K E=s)
    (hl : s≤2) (hc : s=1 → (2:K)≠0) (d : ℕ) :
    Nat.card (POmega Q d) ∣ total (Nat.card K) s d := by
  have he := divides_order Q h d
  rwa [base_size Q h hs hl hc,Module.natCard_eq_pow_finrank (K:=K) (V:=E),hs] at he

#print axioms exact_order
#print axioms project_order_dvd

end
end HS.AlmostSimple.Quadratic
