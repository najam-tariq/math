import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthOrbitCertificate

namespace AutonomousStrange.BaseProjective

open Set Function SeparatedExcursions
open scoped BigOperators
noncomputable section

/-- A marked visit belongs to its highest applicable old region.
The finite maximum makes the marking rule independent of the number
of earlier regions. -/
def maximalPhaseMark {ι : Type*} [LT ι] (level : ι→Set UnitAddCircle)
    (a : ι) (θ : UnitAddCircle) : Prop :=
  θ∈level a ∧ ∀ c, a < c → θ∉level c

def orderedSeedMark {ι : Type*} [LT ι] (p : Parameter) (level : ι→Set UnitAddCircle)
    (z : Torus) (inv : Bool) (a : ι) (i : ℕ) : Prop :=
  maximalPhaseMark level a (markedPhase p z inv i)

theorem exists_maximalPhaseMark {ι : Type*} [LinearOrder ι] [Fintype ι]
    (level : ι→Set UnitAddCircle) {a : ι} {θ : UnitAddCircle} (hθ : θ∈level a) :
    ∃ c, maximalPhaseMark level c θ := by
  classical
  let S := Finset.univ.filter (fun j => θ∈level j)
  have hne : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hθ⟩⟩
  have hm := Finset.max'_mem S hne
  refine ⟨S.max' hne,(Finset.mem_filter.mp hm).2,?_⟩
  intro c hlt hc
  exact hlt.not_ge (Finset.le_max' S c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩))

/-- Finite-stage input stated for any ordered family of closed or
open marked regions. Its split can be cleared by either a mixed
window or a sufficiently long same-region gap. -/
structure TerminalSeedScheme (b : ℝ) (p : Parameter) {ι : Type*} [LinearOrder ι] [OrderBot ι]
    (level : ι→Set UnitAddCircle) (size horizon : ι→ℕ)
    (parent : Set UnitAddCircle) (split next : ℕ) : Prop where
  initial : level ⊥=firstCritical b p.2.2
  size_pos : ∀ a, 0 < size a
  size_le_split : ∀ a, size a ≤ split
  recoveryRoom : ∀ a, 2*size a ≤ horizon a
  sameLevel : ∀ a, ∀ k : ℕ, 0 < k → k ≤ horizon a →
    ∀ x∈level a, ∀ y∈level a, y≠x+(k:ℤ) • (p.1:UnitAddCircle)
  mixed : ∀ a c, c < a → ∃ ε>0, mixedSeedGap (level a) (level c) (p.1:UnitAddCircle) (size c) (size a) ε
  terminalIn : ∀ a, parent⊆level a
  terminalSeparated : ∀ k : ℕ, 0 < k → k ≤ next →
    ∀ x∈closure parent, ∀ y∈closure parent, y≠x+(k:ℤ) • (p.1:UnitAddCircle)
  initialWindow : ∀ a, ∃ ε>0, mixedSeedGap parent (level a) (p.1:UnitAddCircle) (size a) next ε
  splitWindow : ∀ a, (∃ ε>0, mixedSeedGap parent (level a) (p.1:UnitAddCircle) (size a) split ε) ∨
    2*split ≤ horizon a
  obstruction : ∀ a, ∀ z : Torus, maximalPhaseMark level a z.1 → z.1∉closure parent →
    ¬ ((((baseReturn p).symm^[size a-1]) z).2∈firstContracting b ∧
       (((baseReturn p)^[size a+1]) z).2∈firstExpanding b)

/-- The seed schedule retains the evidence needed for fiber widths,
suffix products, and strict split trapping. -/
structure TerminalSeedOrbit (b : ℝ) (p : Parameter) {ι : Type*} [LinearOrder ι] [Fintype ι]
    (level : ι→Set UnitAddCircle) (size horizon : ι→ℕ) (split next : ℕ)
    (z : Torus) (inv : Bool) : Prop where
  splitGood : itineraryGood b p z inv (next-split)
  terminalGood : itineraryGood b p z inv (thirdLegEnd next inv)
  clearGood : ∀ k ≤ thirdLegEnd next inv,
    ClearAt (orderedSeedMark p level z inv) (excursionRecovery size (itineraryOffset inv)) k →
    itineraryGood b p z inv k
  badCount : excursionBadCount (thirdLegEnd next inv) (itineraryGood b p z inv) ≤
    ∑ a, (thirdLegEnd next inv/(horizon a+1)+1)*excursionRecovery size (itineraryOffset inv) a
  terminalGap : ∀ a i, i < thirdLegEnd next inv → orderedSeedMark p level z inv a i →
    i+(horizon a+1) ≤ thirdLegEnd next inv
  splitClear : ClearAt (orderedSeedMark p level z inv)
    (excursionRecovery size (itineraryOffset inv)) (next-split)
  beforeRecovery : ∀ a i, orderedSeedMark p level z inv a i →
    i+excursionRecovery size (itineraryOffset inv) a ≤ thirdLegEnd next inv →
    ClearAt (orderedSeedMark p level z inv) (excursionRecovery size (itineraryOffset inv))
      (i+excursionRecovery size (itineraryOffset inv) a) →
    let v := collisionPoint p z inv i
    itineraryLead (size a) inv ≤ i ∧
    itineraryGood b p z inv (i-itineraryLead (size a) inv) ∧
    ¬ ((((baseReturn p).symm^[size a-1]) v).2∈firstContracting b ∧
       (((baseReturn p)^[size a+1]) v).2∈firstExpanding b)

/-- Terminal seed recovery is a single transition for any finite
number of old levels. No level-specific orbit induction is used. -/
theorem terminalSeed_orbit_of_scheme {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ : ℝ) (hb : 24 ≤ b)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ} {parent : Set UnitAddCircle}
    {split next : ℕ} (hsp : 0 < split) (hn : split < next) (z : Torus) (inv : Bool) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    TerminalSeedScheme b p level size horizon parent split next →
    itineraryGood b p z inv 0 → markedPhase p z inv (thirdLegEnd next inv)∈parent →
    TerminalSeedOrbit b p level size horizon split next z inv := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let t := thirdLegEnd next inv
  let mark := orderedSeedMark p level z inv
  let R := excursionRecovery size (itineraryOffset inv)
  let good := itineraryGood b p z inv
  intro hs hstart ht
  have hmark (a : ι) (i : ℕ) (hi : mark a i) : markedPhase p z inv i∈level a := hi.1
  have hNoMark (i : ℕ) (_ : i < t) (h : ∀ a, ¬mark a i) : markedPhase p z inv i∉firstCritical b τ := by
    intro hI
    have hzero : markedPhase p z inv i∈level ⊥ := hs.initial.symm ▸ hI
    obtain ⟨a,ha⟩ := exists_maximalPhaseMark level hzero
    exact h a ha
  have hNoEarlier (i : ℕ) (hi : i < t) : markedPhase p z inv i∉closure parent := by
    intro hiV
    have hgap := markedPhase_spaced p z inv (closure parent) next hs.terminalSeparated hi hiV (subset_closure ht)
    cases inv <;> simp only [t,thirdLegEnd,Bool.false_eq_true,if_false,if_true] at hgap <;> omega
  have hfirst (a : ι) (i : ℕ) (_ : i < t) (hi : mark a i) : itineraryLead (size a) inv ≤ i := by
    obtain ⟨ε,hε,hg⟩ := hs.initialWindow a
    exact itineraryLead_of_terminal_mixed p z inv (size a) next ε hε hg ht hi.1
  have hOb (a : ι) (i : ℕ) (hi : i < t) (ha : mark a i) :
      let v := collisionPoint p z inv i
      ¬ ((((baseReturn p).symm^[size a-1]) v).2∈firstContracting b ∧
         (((baseReturn p)^[size a+1]) v).2∈firstExpanding b) := by
    let v := collisionPoint p z inv i
    have hv := collisionPoint_phase p z inv i
    exact hs.obstruction a v (hv ▸ ha) (hv ▸ hNoEarlier i hi)
  obtain ⟨hgood,hcount,hbefore⟩ := ordered_itinerary_control b α τ hb z inv t level size horizon mark
    hs.initial hs.size_pos hs.recoveryRoom hs.sameLevel hs.mixed hmark hNoMark hfirst hOb hstart
  have hEnd (a : ι) (i : ℕ) (hi : i < t) (ha : mark a i) : i+(horizon a+1) ≤ t :=
    markedPhase_spaced p z inv (level a) (horizon a) (hs.sameLevel a) hi ha.1 (hs.terminalIn a ht)
  have hclearEnd : ClearAt mark R t := by
    intro a i hi ha
    have he := hEnd a i hi ha
    have hp := hs.size_pos a
    have hg := hs.recoveryRoom a
    change i+itineraryRecovery (size a) inv ≤ t
    cases inv <;> simp only [itineraryRecovery,Bool.false_eq_true,if_false,if_true] <;> omega
  have hsplit : next-split ≤ t := by
    cases inv <;> simp only [t,thirdLegEnd,Bool.false_eq_true,if_false,if_true] <;> omega
  have hclearSplit : ClearAt mark R (next-split) := by
    intro a i hi ha
    change i+itineraryRecovery (size a) inv ≤ next-split
    rcases hs.splitWindow a with ⟨ε,hε,hg⟩ | hgap
    · exact itinerary_split_clear_of_terminal_mixed p z inv (size a) split next hn ε hε hg ht ha.1 hi
    · have he := hEnd a i (hi.trans_le hsplit) ha
      have hsz := hs.size_le_split a
      cases inv <;>
        simp only [t,thirdLegEnd,itineraryRecovery,Bool.false_eq_true,if_false,if_true] at he ⊢ <;> omega
  refine ⟨hgood _ hsplit hclearSplit,hgood _ le_rfl hclearEnd,hgood,hcount,hEnd,hclearSplit,?_⟩
  intro a i hi ht' hclear
  have hit : i < t := by unfold excursionRecovery at ht'; omega
  exact ⟨hfirst a i hit hi,hgood _ (Nat.sub_le _ _ |>.trans hit.le) (hbefore a i hi ht' hclear),
    hOb a i hit hi⟩

#print axioms exists_maximalPhaseMark
#print axioms terminalSeed_orbit_of_scheme

end
end AutonomousStrange.BaseProjective
