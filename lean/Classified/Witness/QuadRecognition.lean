module

public import Witness.QuadAlign
public import Mathlib.Algebra.CharP.CharAndCard

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable [Finite E] [Finite K]

def Recognizes (h : TwoPairs Q) : Prop :=
  ∀ F : MulAut (project (orth (plane Q))),
    ∃ a, ((pointGroup Q h).map F.toMonoidHom).map (MulAut.conj a).toMonoidHom=pointGroup Q h

theorem recognize_line {s : ℕ} (h : TwoPairs Q) (ht : TransNull Q)
    (ho : TransNull (plane Q)) (hd : ringChar K ∣ Nat.card (Null Q))
    (hr : ImageRanks Q h d s) (he : ¬(d=4 ∧ s=0)) : Recognizes Q h := by
  intro F
  obtain ⟨P,hm,hp,W,hw,hr'⟩ := hr F
  have hw1 := hr'.resolve_right (fun t => he ⟨t.1,t.2.1⟩)
  obtain ⟨k,hk⟩ := align_left Q ho P W hw hw1
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  let G := F.trans (MulAut.conj (bar _ k))
  refine ⟨bar _ k,?_⟩
  rw [Subgroup.map_map]
  apply line_image Q h ht hd G _ (hp.map _) hk
  rw [move_bar,hm,Subgroup.map_map]
  rfl

theorem paired_recognition (ha : Q.Anisotropic) (d : ℕ)
    (he : ¬(d+3=4 ∧ Module.finrank K E=0)) :
    Recognizes (form Q (d+2)) (twoPairs_form Q d) := by
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  have hk : ringChar K ∣ Nat.card K := by
    letI := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card]
    exact (prime_dvd_char_iff_dvd_card _).mp dvd_rfl
  refine recognize_line _ _ (residual_trans Q ha d)
    (plane_trans _ (form_regular Q (fun x hx _ => ha x hx) _) (form_nonempty Q _)) ?_
    (paired_ranks Q ha d) he
  rw [null_rec]
  exact dvd_add (dvd_mul_of_dvd_left hk _) (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (hk.trans (dvd_pow_self _ (by omega))) _) _)

#print axioms paired_recognition

end
end HS.AlmostSimple.Quadratic
