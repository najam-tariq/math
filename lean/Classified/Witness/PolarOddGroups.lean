module

public import Witness.PolarCoordinates
public import Witness.PolarMass

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [Finite K] [Finite V] {G : Type} [Group G] [Finite G] {p d f : ℕ}

theorem quotient_mass [Fact p.Prime] [CharP K p] (hp : 3≤p)
    (hq : Nat.card K=p^f) (hf : 0<f) (hd : 2≤d) (hv : Nat.card V=Nat.card K^(2*d))
    (π : sp B →* G) (hπ : Function.Surjective π) :
    kernelMass G * quotientMassBound (2*f) < 1 := by
  have h2 : (2:K)≠0 := by
    intro hz
    have ht : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0<2) ht
    omega
  have ho := Subgroup.card_dvd_of_surjective hπ
  rw [card_sp B d hv] at ho
  refine all_mass ho ?_ hd Fact.out hp hq hf
  intro H hH
  have hi := H.index_comap_of_surjective hπ
  have hproper : H.comap π ≠ ⊤ :=
    fun he => hH (Subgroup.index_eq_one.mp (hi.symm.trans (Subgroup.index_eq_one.mpr he)))
  rw [←hi]
  exact proper_index B p h2 hd hv _ hproper

theorem quotient_repetition (h2 : (2:K)≠0) (hd : 2≤d) (hv : Nat.card V=Nat.card K^(2*d))
    (π : sp B →* G) (hπ : Function.Surjective π) : CosetIndexRepetition G := by
  letI := Fintype.ofFinite K
  obtain ⟨p,hc,j,hp,hq⟩ := FiniteField.card' K
  letI : CharP K p := hc
  letI : Fact p.Prime := ⟨hp⟩
  rw [←Nat.card_eq_fintype_card] at hq
  have hp3 : 3≤p := by
    by_contra! hn
    have he : p=2 := by have := hp.two_le; omega
    have hz := (CharP.cast_eq_zero_iff K p 2).mpr (by rw [he])
    exact h2 (by simpa using hz)
  let e : G ≃* (⊤ : Subgroup G) := Subgroup.topEquiv.symm
  have hm := quotient_mass B hp3 hq j.pos hd hv (e.toMonoidHom.comp π) (e.surjective.comp hπ)
  have hdiv : Nat.card (G ⧸ (⊤ : Subgroup G)) ∣ 2*(j:ℕ) := by
    change (⊤ : Subgroup G).index ∣ _
    rw [Subgroup.index_eq_one.mpr rfl]
    exact one_dvd _
  exact normal_extension ⊤ (Nat.mul_pos (by decide : 0<2) j.pos).ne' hdiv
    (cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k:=0)
      (by change (⊤ : Subgroup G).index ∣ _; rw [Subgroup.index_eq_one.mpr rfl]; exact one_dvd _)) hm

theorem odd_projective (h2 : (2:K)≠0) (hd : 2≤d) : CosetIndexRepetition (Projective K d) := by
  letI : Finite (Projective K d) := Finite.of_surjective _ (project_surj K d)
  exact quotient_repetition (standard K d) h2 hd (coords_card d) _ (project_surj K d)

theorem odd_matrix (h2 : (2:K)≠0) (hd : 2≤d) : CosetIndexRepetition (Sym K d) := by
  letI : Finite (Sym K d) := Finite.of_surjective _ (coordinates K d).surjective
  exact quotient_repetition (standard K d) h2 hd (coords_card d)
    (coordinates K d).toMonoidHom (coordinates K d).surjective

#print axioms quotient_mass
#print axioms quotient_repetition
#print axioms odd_projective
#print axioms odd_matrix

end
end HS.AlmostSimple.Polar
