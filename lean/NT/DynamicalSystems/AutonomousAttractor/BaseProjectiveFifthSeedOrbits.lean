import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthMixedSeparation
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTerminalSeedScheme

namespace AutonomousStrange.BaseProjective

open Set Function SeparatedExcursions
open scoped BigOperators
noncomputable section

def fifthLegSize (M m n q : ℕ) : Fin 4→ℕ := ![M,m,n,q]

def fifthLegHorizon (L H Q P : ℕ) : Fin 4→ℕ := ![L,H,Q,P]

def fifthLegRegion (b : ℝ) (p : Parameter) (M m n : ℕ) : Fin 4→Set UnitAddCircle :=
  ![firstCritical b p.2.2,closure (firstHigherCritical b p M),
    closure (secondHigherCritical b p M m),closure (thirdHigherCritical b p M m n)]

theorem mixedSeedGap.mono_left {A A' B : Set UnitAddCircle} {ω : UnitAddCircle}
    {h : ℕ} {m : ℤ} {ε : ℝ} (hsub : A'⊆A) (hg : mixedSeedGap A B ω h m ε) :
    mixedSeedGap A' B ω h m ε := by
  intro k hk x hx
  exact hg k hk x (hsub hx)

/-- The four concrete earlier regions satisfy the level-independent
seed transition. The older obstruction is used on each maximal mark. -/
theorem fifthTerminalSeed_scheme (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {M m n q r L H Q P : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (hP : 2*q ≤ P) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FourthOverlapOrbitControl b p M m n q L H Q →
    thirdRegionSelfSeparation b p M m n P →
    FifthMixedSeedSeparation b p M m n q r →
    (∀ k : ℕ, 0 < k → k ≤ r →
      ∀ x∈fourthHigherCritical b p M m n q, ∀ y∈fourthHigherCritical b p M m n q,
        10*secondBaseDiameter b q < dist y (x+(k:ℤ) • (α:UnitAddCircle))) →
    TerminalSeedScheme b p (fifthLegRegion b p M m n) (fifthLegSize M m n q)
      (fifthLegHorizon L H Q P) (fourthHigherCritical b p M m n q) q r := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let ω := (α:UnitAddCircle)
  let I₀ := firstCritical b τ
  let I₁ := firstHigherCritical b p M
  let I₂ := secondHigherCritical b p M m
  let I₃ := thirdHigherCritical b p M m n
  let I₄ := fourthHigherCritical b p M m n q
  let C := fifthLegRegion b p M m n
  let S := fifthLegSize M m n q
  let D := fifthLegHorizon L H Q P
  intro hc hsep hmix hself
  have hw₁ := firstHigherWidth_pos b hb₀ M
  have hw₂ := secondBaseDiameter_pos b hb₀ m
  have hw₃ := secondBaseDiameter_pos b hb₀ n
  have hw₄ := secondBaseDiameter_pos b hb₀ q
  have hbε : 0 < 1/(2*b) := by positivity
  have hS (a : Fin 4) : 0 < S a := by
    fin_cases a
    · exact hM
    · exact hM.trans hm
    · exact (hM.trans hm).trans hn
    · exact ((hM.trans hm).trans hn).trans hq
  have hSq (a : Fin 4) : S a ≤ q := by
    fin_cases a
    · exact (hm.trans (hn.trans hq)).le
    · exact (hn.trans hq).le
    · exact hq.le
    · exact le_rfl
  have hD (a : Fin 4) : 2*S a ≤ D a := by
    fin_cases a
    · change 2*M ≤ L
      omega
    · change 2*m ≤ H
      omega
    · change 2*n ≤ Q
      omega
    · exact hP
  have hNR (a : Fin 4) : ∀ k : ℕ, 0 < k → k ≤ D a →
      ∀ x∈C a, ∀ y∈C a, y≠x+(k:ℤ) • ω := by
    fin_cases a
    · exact hc.earlier.earlier.initialLong
    · exact noShortReturn_closure_of_separation I₁ ω _ (by positivity : 0 < 10*firstHigherWidth b M)
        H hc.separations.firstSelf
    · exact noShortReturn_closure_of_separation I₂ ω _ (by positivity : 0 < 10*secondBaseDiameter b m)
        Q hc.separations.secondSelf
    · exact noShortReturn_closure_of_separation I₃ ω _ (by positivity : 0 < 10*secondBaseDiameter b n)
        P hsep
  have hMix (a c : Fin 4) (hca : c < a) :
      ∃ ε>0, mixedSeedGap (C a) (C c) ω (S c) (S a) ε := by
    fin_cases a <;> fin_cases c <;> first | contradiction | skip
    · exact ⟨_,by positivity,mixedSeedGap.closure_left hbε hc.separations.secondMixed⟩
    · exact ⟨_,by positivity,mixedSeedGap.closure_left hbε hc.separations.thirdInitialMixed⟩
    · exact ⟨_,by positivity,mixedSeedGap.closure_both hw₁ hc.separations.thirdFirstMixed⟩
    · exact ⟨_,by positivity,mixedSeedGap.closure_left hbε hc.fourthMixed.initial⟩
    · exact ⟨_,by positivity,mixedSeedGap.closure_both hw₁ hc.fourthMixed.first⟩
    · exact ⟨_,by positivity,mixedSeedGap.closure_both hw₂ hc.fourthMixed.second⟩
  have h₃ : I₄⊆I₃ := fourthHigherCritical_subset_third b p M m n q
  have h₂ : I₄⊆I₂ := h₃.trans (thirdHigherCritical_subset_second b p M m n)
  have h₁ : I₄⊆I₁ := h₂.trans (secondHigherCritical_subset_first b p M m)
  have h₀ : I₄⊆I₀ := h₁.trans (firstHigherCritical_subset_initial b p M)
  have hTerm (a : Fin 4) : I₄⊆C a := by
    fin_cases a
    · exact h₀
    · exact h₁.trans subset_closure
    · exact h₂.trans subset_closure
    · exact h₃.trans subset_closure
  have hInit (a : Fin 4) : ∃ ε>0, mixedSeedGap I₄ (C a) ω (S a) r ε := by
    fin_cases a
    · exact ⟨_,hbε,hmix.initial⟩
    · exact ⟨_,by positivity,mixedSeedGap.closure_right hw₁ hmix.first⟩
    · exact ⟨_,by positivity,mixedSeedGap.closure_right hw₂ hmix.second⟩
    · exact ⟨_,by positivity,mixedSeedGap.closure_right hw₃ hmix.third⟩
  have hSplit (a : Fin 4) : (∃ ε>0, mixedSeedGap I₄ (C a) ω (S a) q ε) ∨ 2*q ≤ D a := by
    fin_cases a
    · exact Or.inl ⟨_,hbε,mixedSeedGap.mono_left h₃ hc.fourthMixed.initial⟩
    · exact Or.inl ⟨_,by positivity,mixedSeedGap.mono_left h₃ (mixedSeedGap.closure_right hw₁ hc.fourthMixed.first)⟩
    · exact Or.inl ⟨_,by positivity,mixedSeedGap.mono_left h₃ (mixedSeedGap.closure_right hw₂ hc.fourthMixed.second)⟩
    · exact Or.inr hP
  refine ⟨rfl,hS,hSq,hD,hNR,hMix,hTerm,
    noShortReturn_closure_of_separation I₄ ω _ (by positivity : 0 < 10*secondBaseDiameter b q)
      r hself,hInit,hSplit,?_⟩
  intro a z ha hz
  fin_cases a
  · exact firstCritical_excursion_obstruction b α τ hb hτ hM hc.earlier.earlier.initial z
      ha.1 (ha.2 1 (by decide))
  · exact firstHigherClosure_excursion_obstruction b α τ hb hτ hM hm (by omega) hc.earlier.earlier z
      ha.1 (ha.2 2 (by decide))
  · exact secondHigherClosure_excursion_obstruction b α τ hb hτ hM hm hn hL (by omega) hc.earlier z
      ha.1 (ha.2 3 (by decide))
  · exact thirdHigherClosure_excursion_obstruction b α τ hb hτ hM hm hn hq hL hH hQ hc z ha.1 hz

structure FifthOverlapOrbitControl (b : ℝ) (p : Parameter) (M m n q r L H Q P : ℕ) : Prop where
  earlier : FourthOverlapOrbitControl b p M m n q L H Q
  thirdSelf : thirdRegionSelfSeparation b p M m n P
  fifthMixed : FifthMixedSeedSeparation b p M m n q r
  scheme : TerminalSeedScheme b p (fifthLegRegion b p M m n) (fifthLegSize M m n q)
    (fifthLegHorizon L H Q P) (fourthHigherCritical b p M m n q) q r
  nested : fifthOverlap b p M m n q r ⊆ fourthOverlap b p M m n q
  leg : ∀ inv, ∀ z∈(if inv then criticalBackwardSeed b p (fourthHigherCritical b p M m n q) r
                              else criticalForwardSeed b p (fourthHigherCritical b p M m n q) r),
    TerminalSeedOrbit b p (fifthLegRegion b p M m n) (fifthLegSize M m n q)
      (fifthLegHorizon L H Q P) q r z inv

/-- Both actual fifth seed legs recover at their split and end,
and the whole fifth overlap lies in the actual fourth overlap. -/
theorem fifthOverlap_orbit_control (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {M m n q r L H Q P : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (hP : 2*q ≤ P) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FourthOverlapOrbitControl b p M m n q L H Q →
    thirdRegionSelfSeparation b p M m n P →
    FifthMixedSeedSeparation b p M m n q r →
    (∀ k : ℕ, 0 < k → k ≤ r →
      ∀ x∈fourthHigherCritical b p M m n q, ∀ y∈fourthHigherCritical b p M m n q,
        10*secondBaseDiameter b q < dist y (x+(k:ℤ) • (α:UnitAddCircle))) →
    FifthOverlapOrbitControl b p M m n q r L H Q P := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let C := fifthLegRegion b p M m n
  let S := fifthLegSize M m n q
  let D := fifthLegHorizon L H Q P
  let J := fourthHigherCritical b p M m n q
  intro hc hsep hmix hself
  have hs := fifthTerminalSeed_scheme b α τ hb hτ hM hm hn hq hL hH hQ hP hc hsep hmix hself
  have hq₀ : 0 < q := by omega
  have hF (z : Torus) (hz : z∈criticalForwardSeed b p J r) :
      TerminalSeedOrbit b p C S D q r z false :=
    terminalSeed_orbit_of_scheme b α τ hb hq₀ hr z false hs hz.2 hz.1
  have hB (z : Torus) (hz : z∈criticalBackwardSeed b p J r) :
      TerminalSeedOrbit b p C S D q r z true :=
    terminalSeed_orbit_of_scheme b α τ hb hq₀ hr z true hs hz.2 hz.1
  have hNested : fifthOverlap b p M m n q r⊆fourthOverlap b p M m n q :=
    criticalOverlap_subset_of_split_bands b p hq₀ hr.le
      (fourthHigherCritical_subset_third b p M m n q) (fun z hz => (hF z hz).splitGood)
      (fun z hz => (hB z hz).splitGood)
  refine ⟨hc,hsep,hmix,hs,hNested,?_⟩
  intro inv z hz
  cases inv
  · exact hF z hz
  · exact hB z hz

#print axioms fifthTerminalSeed_scheme
#print axioms fifthOverlap_orbit_control

end
end AutonomousStrange.BaseProjective
