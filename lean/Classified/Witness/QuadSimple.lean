module

public import Witness.QuadCheck

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap


variable [Finite K] [Finite E] {s : ℕ}

theorem remaining_mass {X : Type} [Group X] [Finite X] [IsSimpleGroup X]
    (h : Q.Anisotropic) (hs : Module.finrank K E=s) (hl : s≤2) (hc : s=1 → (2:K)≠0)
    (hd : 3≤d) (hu : d≤50) (e : X ≃* POmega Q d)
    (hex : d=3 → s=0 → Nat.card K≠2) : kernelMass X<1 := by
  have hi := residual_index Q h hs hl hc hd e
  rcases le_or_gt (cutoff (2*d+s)) (Nat.card K) with ht|ht
  · have hk : 1<Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    refine mid_mass (by omega : 6≤2*d+s) (by omega) hk ht ?_ hi
    rw [Nat.card_congr e.toEquiv,←hs]
    exact ambient_size Q d
  letI := Fintype.ofFinite K
  obtain ⟨p,hp,f,hpr,hf⟩ := FiniteField.card' K
  rw [←Nat.card_eq_fintype_card] at hf
  have ho : s=1 → p≠2 := by
    intro h1 he
    have hh := (CharP.cast_eq_zero_iff K p 2).mpr (by rw [he])
    exact hc h1 (by simpa using hh)
  obtain ⟨r,hr,hk⟩ := List.mem_map.mp (cover hd hl (by omega) hpr hf f.pos ht ho hex)
  exact Row.apply ((Nat.card_congr e.toEquiv).dvd.trans (project_order_dvd Q h hs hl hc d))
    hi r (residualRows_valid r hr) hk

theorem simple_repetition [IsSimpleGroup (POmega Q d)]
    (h : Q.Anisotropic) (hs : Module.finrank K E=s) (hl : s≤2)
    (hc : s=1 → (2:K)≠0) (hd : 3≤d) : CosetIndexRepetition (POmega Q d) := by
  rcases le_or_gt 51 d with hu|hu
  · exact high_simple Q hu (hs.trans_le hl)
  by_cases ht : d=3 ∧ s=0 ∧ Nat.card K=2
  · obtain ⟨rfl,rfl,hk⟩ := ht
    exact cosetIndexRepetition_of_mulEquiv (Eight.projectiveEquiv Q hk hs h).symm
      (alternating_and_symmetric_repetition_from_eight (by decide : 8≤8)).1
  let N : Subgroup (POmega Q d) := ⊤
  letI : IsSimpleGroup N := Subgroup.topEquiv.isSimpleGroup
  have hm := remaining_mass Q h hs hl hc hd (by omega : d≤50) (show N ≃* POmega Q d from Subgroup.topEquiv)
    (fun h1 h2 h3 => ht ⟨h1,h2,h3⟩)
  have ho : Nat.card (POmega Q d ⧸ N) ∣ 1 := (Subgroup.index_eq_one.mpr (show N=⊤ from rfl)).dvd
  apply normal_extension N (t:=1) (by decide) ho
    (cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k:=0) ho)
  rwa [show quotientMassBound 1=1 by decide +kernel,mul_one]

#print axioms remaining_mass
#print axioms simple_repetition

end
end HS.AlmostSimple.Quadratic
