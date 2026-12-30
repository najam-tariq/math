import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveMovingCriticalTransition
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTerminalHistoryAppend

namespace AutonomousStrange.BaseProjective

open Set
open scoped BigOperators
noncomputable section

/-- Restriction keeps the same moving pieces and real endpoint functions. -/
def MovingArcs.restrictCell {U V : Set ℝ} {W η speed : ℝ}
    (D : MovingArcs U W η speed) (hVU : V⊆U) : MovingArcs V W η speed where
  piece := D.piece
  left := D.left
  right := D.right
  endpoints := fun τ hτ => D.endpoints τ (hVU hτ)
  fundamental := fun τ hτ => D.fundamental τ (hVU hτ)
  width := fun τ hτ => D.width τ (hVU hτ)
  derivative := fun τ hτ => D.derivative τ (hVU hτ)
  ordered := fun τ hτ => D.ordered τ (hVU hτ)

def MovingCriticalData.restrictCell {b α : ℝ} {hb : 0 < b} {U V : Set ℝ}
    {region : ℝ→Set UnitAddCircle} {m : ℕ} {W : ℝ}
    (D : MovingCriticalData b α hb U region m W) (hVU : V⊆U) :
    MovingCriticalData b α hb V region m W where
  arcs := D.arcs.restrictCell hVU
  region_eq := fun τ hτ => D.region_eq τ (hVU hτ)
  open_region := fun τ hτ => D.open_region τ (hVU hτ)
  right_continuous := fun τ hτ => D.right_continuous τ (hVU hτ)
  velocity := fun τ hτ => D.velocity τ (hVU hτ)
  fundamental_lift := fun τ hτ => D.fundamental_lift τ (hVU hτ)
  phase_arc := fun τ hτ => D.phase_arc τ (hVU hτ)
  chart := fun τ hτ => D.chart τ (hVU hτ)
  roots := fun τ hτ => D.roots τ (hVU hτ)

/-- An already constructed moving terminal stage. Along with the
actual seed legs, keep the literal successor, its analytic data,
and the projection of the overlap seeded from the closed parent. -/
structure MovingTerminalHistory (b α : ℝ) (hb : 0 < b) (U : Set ℝ)
    {N : ℕ} [NeZero N]
    (level : ℝ→Fin N→Set UnitAddCircle) (size horizon : Fin N→ℕ)
    (previous parent current : ℝ→Set UnitAddCircle) (split next : ℕ) where
  stage : ∀ τ∈U, TerminalOverlapStage b (α,scaleAnisotropy b hb,τ)
    (level τ) size horizon (previous τ) (parent τ) split next
  motion : MovingCriticalData b α hb U current next (secondBaseDiameter b next)
  literal : ∀ τ∈U, current τ =
    interior (Prod.fst '' criticalOverlap b (α,scaleAnisotropy b hb,τ) (parent τ) next)
  projection : ∀ τ∈U, Prod.fst '' criticalOverlap b (α,scaleAnisotropy b hb,τ)
    (closure (parent τ)) next ⊆ closure (current τ)

theorem MovingTerminalHistory.current_subset {b α : ℝ} {hb : 0 < b} {U : Set ℝ}
    {N : ℕ} [NeZero N] {level : ℝ→Fin N→Set UnitAddCircle} {size horizon : Fin N→ℕ}
    {previous parent current : ℝ→Set UnitAddCircle} {split next : ℕ}
    (D : MovingTerminalHistory b α hb U level size horizon previous parent current split next)
    {τ : ℝ} (hτ : τ∈U) : current τ⊆parent τ := by
  rw [D.literal τ hτ]
  intro θ hθ
  obtain ⟨z,hz,rfl⟩ := interior_subset hθ
  exact criticalOverlap_phase_mem b (α,scaleAnisotropy b hb,τ) (parent τ) next hz

set_option maxRecDepth 4096 in
/-- Turn one retained parameter cell and its new selected return
into the next actual moving terminal stage. Separation input is
required on the whole cell, with a positive buffer on the open
self-separation regions so it also holds after taking closures. -/
theorem MovingTerminalHistory.advance {N : ℕ} [NeZero N]
    (b α : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b) {U V : Set ℝ} (hVU : V⊆U)
    (hV : IsOpen V) (hwin : V⊆initialTwistWindow)
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2)
    {level : ℝ→Fin N→Set UnitAddCircle} {size horizon : Fin N→ℕ}
    {previous parent current : ℝ→Set UnitAddCircle} {split next last H : ℕ}
    (hn : 0 < next) (hsn : split ≤ next) (hnl : next < last) (hH : 2*next ≤ H)
    (D : MovingTerminalHistory b α hb₀ U level size horizon previous parent current split next)
    (hParent : ∀ τ∈V, ∀ k : ℕ, 0 < k → k ≤ H →
      ∀ x∈parent τ, ∀ y∈parent τ,
        10*secondBaseDiameter b split < dist y (x+(k:ℤ) • (α:UnitAddCircle)))
    (hCurrent : ∀ τ∈V, ∀ k : ℕ, 0 < k → k ≤ last →
      ∀ x∈current τ, ∀ y∈current τ,
        10*secondBaseDiameter b next < dist y (x+(k:ℤ) • (α:UnitAddCircle)))
    (hWindow : ∀ τ∈V, ∀ a, ∃ ε>0, mixedSeedGap (current τ) (level τ a)
      (α:UnitAddCircle) (size a) last ε)
    (hTop : ∀ τ∈V, ∃ ε>0, mixedSeedGap (current τ) (closure (parent τ))
      (α:UnitAddCircle) next last ε)
    (hRatio : (∑ i, ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)) +
      ((next+2:ℕ):ℝ)/((H+1:ℕ):ℝ) ≤ 1/30)
    (hTail : 60*((∑ i, (size i+2))+(next+2)) ≤ last) :
    let levels (τ : ℝ) : Fin (N+1)→Set UnitAddCircle :=
      Fin.snoc (α := fun _ => Set UnitAddCircle) (level τ) (closure (parent τ))
    let sizes : Fin (N+1)→ℕ := Fin.snoc (α := fun _ => ℕ) size next
    let horizons : Fin (N+1)→ℕ := Fin.snoc (α := fun _ => ℕ) horizon H
    let child (τ : ℝ) := interior (Prod.fst '' criticalOverlap b
      (α,scaleAnisotropy b hb₀,τ) (current τ) last)
    Nonempty (MovingTerminalHistory b α hb₀ V levels sizes horizons parent current child next last) := by
  dsimp only
  let p (τ : ℝ) : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let levels (τ : ℝ) : Fin (N+1)→Set UnitAddCircle :=
    Fin.snoc (α := fun _ => Set UnitAddCircle) (level τ) (closure (parent τ))
  let sizes : Fin (N+1)→ℕ := Fin.snoc (α := fun _ => ℕ) size next
  let horizons : Fin (N+1)→ℕ := Fin.snoc (α := fun _ => ℕ) horizon H
  have hStage (τ : ℝ) (hτ : τ∈V) :
      TerminalOverlapStage b (p τ) (levels τ) sizes horizons (parent τ) (current τ) next last := by
    have hτU := hVU hτ
    have hsub := D.current_subset hτU
    have hP : 0 < 10*secondBaseDiameter b split :=
      mul_pos (by norm_num) (secondBaseDiameter_pos b hb₀ split)
    have hC : 0 < 10*secondBaseDiameter b next :=
      mul_pos (by norm_num) (secondBaseDiameter_pos b hb₀ next)
    apply terminalOverlapStage_of_scheme b α τ hb hn hnl hsub
    exact (D.stage τ hτU).scheme.append hn hsn hsub hH
      (noShortReturn_closure_of_separation _ _ _ hP H (hParent τ hτ))
      (noShortReturn_closure_of_separation _ _ _ hC last (hCurrent τ hτ))
      (hWindow τ hτ) (hTop τ hτ) (critical_excursion_obstruction b (p τ) _ _ next (D.projection τ hτU))
  have hMixed (τ : ℝ) (hτ : τ∈V) : ∃ h : ℕ, ∃ ε>0,
      mixedSeedGap (closure (current τ)) (firstCritical b τ) (α:UnitAddCircle) h next ε := by
    let S := (D.stage τ (hVU hτ)).scheme
    obtain ⟨ε,hε,h⟩ := S.initialWindow ⊥
    have heq : level τ ⊥ = firstCritical b τ := S.initial
    rw [heq] at h
    exact ⟨size ⊥,ε/2,by positivity,
      mixedSeedGap.mono_left (closure_mono (D.current_subset (hVU hτ))) (mixedSeedGap.closure_left hε h)⟩
  have hRatio' : (∑ i, ((sizes i+2:ℕ):ℝ)/((horizons i+1:ℕ):ℝ)) ≤ 1/30 := by
    rw [Fin.sum_univ_castSucc]
    simpa only [sizes,horizons,Fin.snoc_castSucc,Fin.snoc_last] using hRatio
  have hTail' : 60*(∑ i, (sizes i+2)) ≤ last := by
    rw [Fin.sum_univ_castSucc]
    simpa only [sizes,Fin.snoc_castSucc,Fin.snoc_last] using hTail
  obtain ⟨motion,_,proj⟩ := MovingCriticalData.child_step b α hb hb₀ hV hwin hErr
    hn hnl (D.motion.restrictCell hVU) hStage hMixed hRatio' hTail'
  exact ⟨⟨hStage,motion,fun _ _ => rfl,proj⟩⟩

#print axioms MovingTerminalHistory.current_subset
#print axioms MovingTerminalHistory.advance

end
end AutonomousStrange.BaseProjective
