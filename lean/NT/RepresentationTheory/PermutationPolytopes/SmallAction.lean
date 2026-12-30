import NT.RepresentationTheory.PermutationPolytopes.SmallSupport
import NT.RepresentationTheory.PermutationPolytopes.ProductCharacters
import NT.RepresentationTheory.PermutationPolytopes.OrbitFamilies

namespace PermutationPolytope

open scoped BigOperators

noncomputable section

/-- Identify the chosen binary and ternary coordinates with the actual
complex character group, not just with a set of labels. -/
def smallSelfDual : SmallDual ≃+ Dual SmallDual :=
  ((piZModDual (fun _ : Fin 4 => 2)).prodCongr
    (piZModDual (fun _ : Fin 2 => 3))).trans prodCharacterEquiv

def smallActualBlock (i : SmallIndex) : AddSubgroup (Dual SmallDual) :=
  (smallBlock i).map smallSelfDual.toAddMonoidHom

abbrev SmallAction := QuotientFamily smallActualBlock

theorem smallAction_degree : Fintype.card SmallAction=60 := by
  rw [family_degree,← smallMarked_degree_attained]
  apply Finset.sum_congr rfl
  intro i _
  exact (Nat.card_congr ((smallBlock i).equivMapOfInjective
    smallSelfDual.toAddMonoidHom smallSelfDual.injective).toEquiv).symm

theorem smallAction_support (v : SmallDual) :
    actionSupports (smallSelfDual v) SmallAction ↔ smallAllowed v := by
  rw [family_support,smallAllowed_iff_block]
  constructor
  · rintro ⟨i,w,hw,he⟩
    have hh := smallSelfDual.injective he
    exact ⟨i,hh ▸ hw⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,v,hi,rfl⟩

private theorem smallMark_nonzero : smallMark ((0,0):SmallIndex) ≠ 0 := by decide

private theorem smallAllowed_zero : smallAllowed (0:SmallDual) := by decide

theorem smallStable_degree_lower {Y : Type*} [Fintype Y] [DecidableEq Y]
    [AddAction SmallDual Y]
    (h : StablyEquivalent (actionRepresentation (G:=SmallDual) (Y:=SmallAction) ℝ)
      (actionRepresentation (G:=SmallDual) (Y:=Y) ℝ)) :
    60≤Fintype.card Y := by
  classical
  let T (i : OrbitIndex SmallDual Y) := pulledOrbitSupport smallSelfDual i
  have hY : Nonempty Y := by
    let v := smallMark ((0,0):SmallIndex)
    have hv : smallSelfDual v≠0 := fun hv =>
      smallMark_nonzero (smallSelfDual.injective (hv.trans smallSelfDual.map_zero.symm))
    have hm : smallAllowed v :=
      (smallAllowed_iff_block _).mpr ⟨(0,0),⟨1,smallBlockHom_one (0,0)⟩⟩
    obtain ⟨y,_⟩ := (stable_actionSupports h hv).mp ((smallAction_support _).mpr hm)
    exact ⟨y⟩
  have hT (v : SmallDual) : smallAllowed v ↔ ∃ j, v∈T j := by
    change smallAllowed v ↔ ∃ j, smallSelfDual v ∈ orbitSupport (Y:=Y) j
    rw [← actionSupports_iff_orbit]
    by_cases hv : v=0
    · subst v
      obtain ⟨y⟩ := hY
      exact ⟨fun _ => ⟨y,by simp⟩,fun _ => smallAllowed_zero⟩
    · have he : smallSelfDual v≠0 := fun hh =>
        hv (smallSelfDual.injective (hh.trans smallSelfDual.map_zero.symm))
      exact (smallAction_support v).symm.trans (stable_actionSupports h he)
  rw [degree_sum_orbitSupports (G:=SmallDual)]
  have hlo := smallMarked_orbit_degree T hT
  simpa only [T,pulledOrbitSupport_card] using hlo

#print axioms smallAction_degree
#print axioms smallStable_degree_lower

end
end PermutationPolytope
