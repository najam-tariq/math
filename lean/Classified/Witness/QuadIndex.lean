module

public import Witness.QuadResidual

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


def floorIndex (q s d : ℕ) := 2*q^(2*d+s-4)

variable [Finite K] [Finite E] {s : ℕ}

theorem standard_nondeg (h : Q.Anisotropic) (hs : Module.finrank K E=s)
    (hl : s≤2) (hc : s=1 → (2:K)≠0) : Nondeg Q := by
  intro x hx
  by_cases ht : (2:K)=0
  · have he : Nat.card E=Nat.card K^s := by rw [Module.natCard_eq_pow_finrank (K:=K),hs]
    have hs2 : s=2 := by
      haveI : Nontrivial E := ⟨x,0,hx⟩
      have h1 : 1<Nat.card E := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
      have h0 : s≠0 := by intro e; rw [he,e,pow_zero] at h1; omega
      have := mt hc (not_not.mpr ht)
      omega
    exact no_radical Q h (hs2 ▸ he) hx
  refine ⟨x,?_⟩
  rw [polar_self,two_smul,←two_mul]
  exact mul_ne_zero ht (fun e => hx (h x e))

theorem residual_degree (h : Nondeg Q) (hs : Module.finrank K E=s) (hd : 3≤d)
    (X : Type) [Finite X] [MulAction (POmega Q d) X] [FaithfulSMul (POmega Q d) X] :
    floorIndex (Nat.card K) s d ≤ Nat.card X := by
  obtain ⟨k,rfl⟩ : ∃ k, d=k+2 := ⟨d-2,by omega⟩
  letI : NeZero k := ⟨by omega⟩
  have he := frame_degree (form Q (k+2)) (fullFrame Q h k) X
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_fin,Module.natCard_eq_pow_finrank (K:=K) (V:=E),
    hs,←pow_add,←pow_add] at he
  rw [floorIndex,show 2*(k+2)+s-4=k+k+s by omega]
  exact he

theorem residual_index {X : Type} [Group X] [IsSimpleGroup X]
    (h : Q.Anisotropic) (hs : Module.finrank K E=s) (hl : s≤2)
    (hc : s=1 → (2:K)≠0) (hd : 3≤d) (e : X ≃* POmega Q d)
    (H : Subgroup X) (hH : H≠⊤) : floorIndex (Nat.card K) s d ≤ H.index :=
  transfer_index e (residual_degree Q (standard_nondeg Q h hs hl hc) hs hd) H hH

#print axioms residual_index

end
end HS.AlmostSimple.Quadratic
