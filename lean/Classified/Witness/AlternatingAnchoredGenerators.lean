module

public import Mathlib

@[expose] public section

namespace HS.AlmostSimple

open Equiv Equiv.Perm Subgroup

variable {α : Type*} [DecidableEq α]

def triple (a b c : α) : Perm α := swap a b * swap b c

theorem triple_isThreeCycle [Fintype α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (triple a b c).IsThreeCycle := by
  rw [← card_support_eq_three_iff]
  unfold triple
  rw [support_swap_mul_swap (by simp [hab,hac,hbc])]
  simp [hab,hac,hbc]

def altTriple [Fintype α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    alternatingGroup α := ⟨triple a b c, (triple_isThreeCycle hab hac hbc).mem_alternatingGroup⟩

theorem triple_apply_left {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    triple a b c a = b := by
  simp [triple, mul_apply, swap_apply_of_ne_of_ne hab hac]

theorem triple_apply_middle {a b c : α} (hac : a ≠ c) (hbc : b ≠ c) :
    triple a b c b = c := by
  simp [triple, mul_apply, swap_apply_of_ne_of_ne hac.symm hbc.symm]

theorem triple_apply_right (a b c : α) :
    triple a b c c = a := by simp [triple,mul_apply]

theorem triple_apply_other {a b c x : α} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    triple a b c x = x := by
  simp [triple, mul_apply, swap_apply_of_ne_of_ne hxb hxc, swap_apply_of_ne_of_ne hxa hxb]

theorem triple_rotate {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triple a b c = triple b c a := by
  ext x
  by_cases h₁ : x = a
  · subst x
    rw [triple_apply_left hab hac, triple_apply_right]
  by_cases h₂ : x = b
  · subst x
    rw [triple_apply_middle hac hbc, triple_apply_left hbc hab.symm]
  by_cases h₃ : x = c
  · subst x
    rw [triple_apply_right, triple_apply_middle hab.symm hac.symm]
  rw [triple_apply_other h₁ h₂ h₃, triple_apply_other h₂ h₃ h₁]

theorem triple_inv {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (triple a b c)⁻¹ = triple b a c := by
  calc
    _ = (triple b c a)⁻¹ := congrArg Inv.inv (triple_rotate hab hac hbc)
    _ = triple a c b := by
      change (swap b c * swap c a)⁻¹ = swap a c * swap c b
      rw [mul_inv_rev, swap_inv, swap_inv, swap_comm c a, swap_comm b c]
    _ = _ := (triple_rotate hac hab hbc.symm).trans (triple_rotate hbc.symm hac.symm hab.symm)

theorem triple_conjugation (g : Perm α) (a b c : α) :
    g * triple a b c * g⁻¹ = triple (g a) (g b) (g c) := by
  unfold triple
  rw [swap_apply_apply g a b, swap_apply_apply g b c]
  group

theorem triple_glue {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    triple a b c * triple a c d = triple b c d := by
  ext x
  by_cases h₁ : x = a
  · subst x
    simp only [mul_apply, triple_apply_left hac had, triple_apply_right,
      triple_apply_other hab hac had]
  by_cases h₂ : x = b
  · subst x
    simp only [mul_apply, triple_apply_other hab.symm hbc hbd, triple_apply_middle hac hbc,
      triple_apply_left hbc hbd]
  by_cases h₃ : x = c
  · subst x
    simp only [mul_apply, triple_apply_middle had hcd, triple_apply_other had.symm hbd.symm hcd.symm,
      triple_apply_middle hbd hcd]
  by_cases h₄ : x = d
  · subst x
    simp only [mul_apply, triple_apply_right, triple_apply_left hab hac]
  simp only [mul_apply, triple_apply_other h₁ h₃ h₄, triple_apply_other h₁ h₂ h₃,
    triple_apply_other h₂ h₃ h₄]

/-- The three-cycles sharing one fixed ordered pair generate the
whole alternating group. Conjugating them first gives the cycles
through the second letter, which then generate every three-cycle. -/
theorem alternating_fixed_pair_generates [Fintype α] {a b : α} (hab : a ≠ b)
    (H : Subgroup (alternatingGroup α))
    (h : ∀ (x : α) (hax : a ≠ x) (hbx : b ≠ x), altTriple hab hax hbx ∈ H) : H = ⊤ := by
  have hAnch (x y : α) (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y) :
      altTriple hbx hby hxy ∈ H := by
    by_cases hx : x = a
    · subst x
      have he : (altTriple hab hxy hby)⁻¹ = altTriple hbx hby hxy :=
        Subtype.ext (triple_inv hab hxy hby)
      rw [← he]
      exact H.inv_mem (h y hxy hby)
    by_cases hy : y = a
    · subst y
      have he : altTriple hab (Ne.symm hx) hbx = altTriple hbx hby hxy := by
        apply Subtype.ext
        exact triple_rotate hab (Ne.symm hx) hbx
      rw [← he]
      exact h x (Ne.symm hx) hbx
    have he : altTriple hab (Ne.symm hx) hbx * altTriple hab (Ne.symm hy) hby *
        (altTriple hab (Ne.symm hx) hbx)⁻¹ = altTriple hbx hby hxy := by
      apply Subtype.ext
      change triple a b x * triple a b y * (triple a b x)⁻¹ = triple b x y
      rw [triple_conjugation, triple_apply_left hab (Ne.symm hx), triple_apply_middle (Ne.symm hx) hbx,
        triple_apply_other hy hby.symm hxy.symm]
    rw [← he]
    exact H.mul_mem (H.mul_mem (h x (Ne.symm hx) hbx) (h y (Ne.symm hy) hby)) (H.inv_mem (h x (Ne.symm hx) hbx))
  have hAll (x y z : α) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
      altTriple hxy hxz hyz ∈ H := by
    by_cases hx : x = b
    · subst x
      exact hAnch y z hxy hxz hyz
    by_cases hy : y = b
    · subst y
      have he : altTriple hxy hxz hyz = altTriple hyz hxy.symm hxz.symm :=
        Subtype.ext (triple_rotate hxy hxz hyz)
      rw [he]
      exact hAnch z x hyz hxy.symm hxz.symm
    by_cases hz : z = b
    · subst z
      have he : altTriple hxy hxz hyz = altTriple hxz.symm hyz.symm hxy :=
        Subtype.ext (triple_rotate hxz.symm hyz.symm hxy).symm
      rw [he]
      exact hAnch x y hxz.symm hyz.symm hxy
    have he : altTriple (Ne.symm hx) (Ne.symm hy) hxy * altTriple (Ne.symm hy) (Ne.symm hz) hyz =
        altTriple hxy hxz hyz :=
      Subtype.ext (triple_glue (Ne.symm hx) (Ne.symm hy) (Ne.symm hz) hxy hxz hyz)
    rw [← he]
    exact H.mul_mem (hAnch x y (Ne.symm hx) (Ne.symm hy) hxy) (hAnch y z (Ne.symm hy) (Ne.symm hz) hyz)
  apply eq_top_iff.mpr
  rw [← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
  intro g hg
  change (g : Perm α).IsThreeCycle at hg
  have hpos : 0 < (g : Perm α).support.card := hg.card_support.symm ▸ (by decide : 0 < 3)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
  let y := (g : Perm α) x
  let z := (g : Perm α) y
  have hnodup : [x,y,z].Nodup := hg.nodup_iff_mem_support.mpr hx
  have hn : x ≠ y ∧ x ≠ z ∧ y ≠ z := by simpa [and_assoc] using hnodup
  obtain ⟨hxy,hxz,hyz⟩ := hn
  have he : g = altTriple hxy hxz hyz :=
    Subtype.ext (hg.eq_swap_mul_swap_iff_mem_support.mpr hx)
  rw [he]
  exact hAll x y z hxy hxz hyz

#print axioms alternating_fixed_pair_generates

end HS.AlmostSimple
