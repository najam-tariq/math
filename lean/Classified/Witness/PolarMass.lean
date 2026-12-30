module

public import Witness.PolarLarge
public import Witness.PolarOddDegree

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

open BinaryMass FieldGeometry
variable {q d p f : ℕ} {X : Type} [Group X] [Finite X]

theorem all_mass (ho : Nat.card X ∣ Polar.size q d) (hi : IndexBound X d q p)
    (hd : 2≤d) (hp : p.Prime) (hp3 : 3≤p) (hq : q=p^f) (hf : 0<f) :
    kernelMass X * quotientMassBound (2*f) < 1 := by
  have hfield : 3≤q := by rw [hq]; exact hp3.trans (Nat.le_self_pow hf.ne' _)
  by_cases h : 2^99 ≤ q^(2*d-2)
  · exact large ho hi hd hp hfield hq h
  rcases le_or_gt (cutoff d) q with hc|hc
  · exact mid ho hi hd hp hfield hq (by omega) hc
  by_cases he : d=2 ∧ f=1 ∧ 240≤p
  · obtain ⟨rfl,rfl,he⟩ := he
    rw [pow_one] at hq
    subst q
    have hw : (quotientMassBound (2*1):ℝ) ≤ (↑(6:ℕ):ℝ) := by
      exact_mod_cast cap_six ⟨1,by decide⟩
    apply from_estimate hi (by positivity) hw
    rw [show p^(2*2-2)*p=p^(4-1) by rw [←pow_succ]]
    exact envelope price32 (by decide) hp.one_lt (ho.trans (size_dvd_linear p 2))
      (by decide) ((by decide +kernel : Test 4 240 6 32 208).mono he)
  have ha := cover hd hp hp3 hq hf hc (by intro h1 h2; exact lt_of_not_ge (fun h3 => he ⟨h1,h2,h3⟩))
  obtain ⟨r,hr,hkey⟩ := List.mem_map.mp ha
  exact r.apply (residualRows_valid r hr) ho hi hq hkey

#print axioms all_mass

end
end HS.AlmostSimple.Polar
