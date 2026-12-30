module

public import Witness.EvenSmall
public import Witness.EvenData
public import Witness.PolarLarge

set_option backward.privateInPublic true

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section


variable {X : Type} [Group X] [Finite X] [IsSimpleGroup X] {q f d : ℕ}

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

private theorem check_even : ∀ a : Fin 10, ∀ j : Fin 14,
    2≤a.val → 2≤j.val → 2^j.val < cutoff a.val →
    (a.val=2 → 4≤j.val) → (a.val,2,j.val)∈evenRows.map Row.key := by decide +kernel

theorem even_mass (ho : Nat.card X = size q d)
    (hi : ∀ H : Subgroup X, H≠⊤ → 4*(q^(2*d-2)+2) ≤ 3*H.index)
    (hd : 2≤d) (hq : q=2^f) (hfield : 4≤q) :
    kernelMass X * quotientMassBound (2*f) < 1 := by
  have hb : IndexBound X d q 1 := by
    intro H hH
    have := hi H hH
    omega
  by_cases h : 2^99 ≤ q^(2*d-2)
  · exact large_weight (by decide) (dvd_of_eq ho) hb hd Nat.prime_two (by omega) hq h
  rcases le_or_gt (cutoff d) q with hc|hc
  · exact mid_weight (by decide) (dvd_of_eq ho) hb hd Nat.prime_two (by omega) hq (by omega) hc
  have hdim : d<10 := by
    by_contra! ht
    have : cutoff d ≤ 4 := by unfold cutoff; split <;> omega
    omega
  have hf : 2≤f := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (by rw [←hq]; exact hfield)
  have htop : f<14 := by
    have : cutoff d ≤ 15000 := by unfold cutoff; split <;> norm_num
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (by rw [←hq]; omega)
  by_cases hm : d=2 ∧ f<4
  · obtain ⟨rfl,hm⟩ := hm
    subst q
    rcases show f=2 ∨ f=3 by omega with rfl|rfl
    · exact small_four (ho.trans (by decide +kernel)) (by intro H hH; have := hi H hH; norm_num at this; omega)
    · exact small_eight (ho.trans (by decide +kernel)) (by intro H hH; have := hi H hH; norm_num at this; omega)
  have hx : (d,2,f)∈evenRows.map Row.key :=
    check_even ⟨d,hdim⟩ ⟨f,htop⟩ hd hf (by change 2^f < cutoff d; rwa [←hq])
      (show d=2 → 4≤f by omega)
  obtain ⟨r,hr,hkey⟩ := List.mem_map.mp hx
  obtain ⟨ha,hl⟩ := evenRows_valid r hr
  apply r.apply_depth ha (dvd_of_eq ho) _ hq hkey
  simp only [Row.key,Prod.mk.injEq] at hkey
  rw [hkey.1,hkey.2.1,hkey.2.2,←hq] at hl
  exact fun H hH => hl.trans (by simpa using hb H hH)

#print axioms even_mass

end
end HS.AlmostSimple.Polar
