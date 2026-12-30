module

public import Witness.ProjectiveRankTwoLine
public import Witness.ProjectiveTwoCenter
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Sylow

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups Pointwise

namespace HS.AlmostSimple.RankTwo

variable {K : Type*} [Field K]

def toProjective (K : Type*) [Field K] : SL(2,K) →* PSL(2,K) :=
  QuotientGroup.mk' (Subgroup.center (SL(2,K)))

instance projectiveLineMulAction : MulAction (PSL(2,K)) (Line K) :=
  MulAction.compHom _ projectiveSpecialLinearAction

theorem projective_smul (g : SL(2,K)) (x : Line K) :
    toProjective K g • x = act g x := rfl

theorem toProjective_surjective : Function.Surjective (toProjective K) :=
  QuotientGroup.mk'_surjective _

/-- The actual translation subgroup in the projective quotient. -/
def projectiveUpperRoot (K : Type*) [Field K] : Subgroup (PSL(2,K)) :=
  (upperRoot K).map (toProjective K)

theorem mem_projectiveUpperRoot {g : PSL(2,K)} :
    g ∈ projectiveUpperRoot K ↔ ∃ a : K, toProjective K (upper a) = g := by
  constructor
  · rintro ⟨g,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨upper a,⟨a,rfl⟩,rfl⟩

theorem translation_injective : Function.Injective (fun a : K => toProjective K (upper a)) := by
  intro a b h
  have he := congrArg (fun g : PSL(2,K) => g • affine (0:K)) h
  apply affine_injective
  simpa only [projective_smul,act_upper_affine,add_zero] using he

theorem projectiveUpperRoot_card :
    Nat.card (projectiveUpperRoot K) = Nat.card K := by
  let f (a : K) : projectiveUpperRoot K :=
    ⟨toProjective K (upper a),mem_projectiveUpperRoot.mpr ⟨a,rfl⟩⟩
  have hi : Function.Injective f := fun _ _ h => translation_injective (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro g
    obtain ⟨a,ha⟩ := mem_projectiveUpperRoot.mp g.property
    exact ⟨a,Subtype.ext ha⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

/-- All translations fix the base line. No other line is fixed by the
whole translation subgroup, since translation by one moves every affine point. -/
theorem fixed_by_projectiveUpperRoot_iff (x : Line K) :
    (∀ g ∈ projectiveUpperRoot K, g • x = x) ↔ x = infinity K := by
  constructor
  · intro h
    rcases line_cases x with hx | ⟨a,rfl⟩
    · exact hx
    · have hh := h (toProjective K (upper 1)) (mem_projectiveUpperRoot.mpr ⟨1,rfl⟩)
      rw [projective_smul,act_upper_affine] at hh
      exact (one_ne_zero (add_right_cancel ((affine_injective hh).trans (zero_add a).symm))).elim
  · rintro rfl g hg
    obtain ⟨a,rfl⟩ := mem_projectiveUpperRoot.mp hg
    exact act_upper_infinity a

theorem projectiveUpperRoot_index_dvd [Finite K] :
    (projectiveUpperRoot K).index ∣ Nat.card K ^ 2 - 1 := by
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL(2,K)))
  rw [specialLinearTwo_card] at hc
  change _ = Nat.card (PSL(2,K)) * Nat.card (Subgroup.center (SL(2,K))) at hc
  have hi := (projectiveUpperRoot K).card_mul_index
  rw [projectiveUpperRoot_card] at hi
  rw [← hi,mul_assoc] at hc
  exact ⟨_,Nat.eq_of_mul_eq_mul_left Nat.card_pos hc⟩

private theorem field_order_pow [Finite K] (p : ℕ) [CharP K p] :
    ∃ e : ℕ+, Nat.card K = p ^ (e:ℕ) := by
  letI := Fintype.ofFinite K
  obtain ⟨e,_,he⟩ := FiniteField.card K p
  exact ⟨e,by rw [Nat.card_eq_fintype_card,he]⟩

private theorem projectiveUpperRoot_isPGroup [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    IsPGroup p (projectiveUpperRoot K) := by
  obtain ⟨e,he⟩ := field_order_pow (K:=K) p
  exact IsPGroup.of_card (n:=(e:ℕ)) ((projectiveUpperRoot_card (K:=K)).trans he)

private theorem characteristic_not_dvd_index [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ¬ p ∣ (projectiveUpperRoot K).index := by
  obtain ⟨e,he⟩ := field_order_pow (K:=K) p
  intro hd
  have hdiv := hd.trans (projectiveUpperRoot_index_dvd (K:=K))
  have hq : p ∣ Nat.card K := by rw [he]; exact dvd_pow_self p e.ne_zero
  have hq2 : p ∣ (Nat.card K)^2 := hq.trans (dvd_pow_self _ (by decide))
  have hh := Nat.dvd_sub hq2 hdiv
  have hpos : 0 < Nat.card K ^ 2 := pow_pos Nat.card_pos _
  have hEq : Nat.card K ^ 2 - (Nat.card K ^ 2 - 1) = 1 := by omega
  exact (Fact.out : Nat.Prime p).not_dvd_one (hEq ▸ hh)

/-- The translations realize a Sylow subgroup in the characteristic of
the chosen finite field. Both the order and the index follow from the
literal groups without a maximal-subgroup table. -/
def projectiveUpperSylow [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    Sylow p (PSL(2,K)) :=
  (projectiveUpperRoot_isPGroup p).toSylow (characteristic_not_dvd_index p)

#print axioms projectiveUpperRoot_index_dvd
#print axioms projectiveUpperSylow

end HS.AlmostSimple.RankTwo
