module

public import Witness.SymplecticSimple
public import Witness.SymplecticLarge
public import Witness.SymplecticFinite

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

variable [Finite V] {d : ℕ}

theorem extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (e : N ≃* sp B) (hd : 3≤d) (hv : Nat.card V=2^(2*d))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  have ho := quotient_card_dvd_outer N hC
  rw [Nat.card_congr (outerAutCongr e).toEquiv,outer_one B hd hv] at ho
  have hm : kernelMass N < 1 := by
    letI := simple B hd hv
    have hi (H : Subgroup N) (hH : H≠⊤) : 2^(2*d) ≤ 4*H.index := by
      have he := H.index_map_equiv e
      have hp : H.map e.toMonoidHom ≠ ⊤ :=
        fun h => hH (Subgroup.index_eq_one.mp (he.symm.trans (Subgroup.index_eq_one.mpr h)))
      rw [←he,←hv]
      exact proper_index B (size_ge hd hv) _ hp
    have hc : Nat.card N ∣ bound d := by
      rw [Nat.card_congr e.toEquiv]; exact card_dvd B d hv
    rcases le_or_gt d 16 with h|h
    · exact finite_mass hd h hc hi
    · exact large_mass h hc hi
  apply normal_extension N (t:=1) (by decide) ho
    (cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k:=0) ho)
  rwa [show quotientMassBound 1=1 by decide +kernel,mul_one]

theorem repetition (hd : 3≤d) (hv : Nat.card V=2^(2*d)) : CosetIndexRepetition (sp B) := by
  apply extension B ⊤ Subgroup.topEquiv hd hv
  intro g hg
  apply Subgroup.mem_bot.mp
  rw [←center_eq_bot B]
  exact Subgroup.mem_center_iff.mpr (fun h => (hg ⟨h,Subgroup.mem_top _⟩).eq.symm)

#print axioms extension
#print axioms repetition

end
end HS.AlmostSimple.BinarySp
