import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveCleanBaseVisits

namespace AutonomousStrange.BaseProjective

open Set Function SeparatedExcursions
noncomputable section

/-- A forward recovery window contains the phases reached
one to s+1 steps after a visit to the marked region. -/
def forwardRecoveryWindow (I : Set UnitAddCircle) (ω : UnitAddCircle) (s : ℕ) :
    Set UnitAddCircle :=
  {θ | ∃ d : ℕ, 0 < d ∧ d ≤ s+1 ∧ θ-d • ω∈I}

theorem mem_twoSidedBaseWindow_of_shift {I : Set UnitAddCircle} {ω θ : UnitAddCircle}
    {s : ℕ} {d : ℤ} (hlo : -((s:ℤ)+1) ≤ d) (hhi : d ≤ (s:ℤ)+1) (h : θ+d • ω∈I) :
    θ∈twoSidedBaseWindow I ω s := by
  let j := (d+((s:ℤ)+1)).toNat
  have hnon : 0 ≤ d+((s:ℤ)+1) := by omega
  have hj : (j:ℤ)=d+((s:ℤ)+1) := Int.toNat_of_nonneg hnon
  have hj' : j<2*s+3 := by omega
  refine mem_iUnion.mpr ⟨(⟨j,hj'⟩ : Fin (2*s+3)),?_⟩
  change θ+((j:ℤ)-(s+1:ℕ)) • ω∈I
  rw [show (j:ℤ)-(s+1:ℕ)=d by omega]
  exact h

theorem forwardRecoveryWindow_subset_twoSided (I : Set UnitAddCircle) (ω : UnitAddCircle) (s : ℕ) :
    forwardRecoveryWindow I ω s⊆twoSidedBaseWindow I ω s := by
  rintro θ ⟨d,hd,hle,hθ⟩
  apply mem_twoSidedBaseWindow_of_shift (d := -((d:ℕ):ℤ)) (by omega) (by omega)
  simpa only [neg_zsmul,natCast_zsmul,←sub_eq_add_neg] using hθ

set_option maxHeartbeats 600000 in
/-- Ordered recovery for an arbitrary segment ending before a
visit to the next closed region. Avoiding only the future lead
times is enough, and the same argument counts bad times. -/
theorem TerminalSeedScheme.forward_control_of_clean_leads
    {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {parent : Set UnitAddCircle} {split next : ℕ} (z : Torus) (t : ℕ) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
    TerminalSeedScheme b p level size horizon parent split next →
    z.2∈firstContracting b →
    (∀ a i, i < size a-1 → phaseOrbit p z.1 i∉level a) →
    (∀ i < t, phaseOrbit p z.1 i∉closure parent) →
    (∀ k ≤ t, ClearAt (orderedSeedMark p level z false) (fun a => size a+1+1) k → forwardGood b p z k) ∧
    excursionBadCount t (forwardGood b p z) ≤ ∑ a, (t/(horizon a+1)+1)*(size a+1+1) := by
  dsimp only
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let mark := orderedSeedMark p level z false
  intro D hz hStart hNoTop
  have hMark (a : ι) (i : ℕ) (hi : mark a i) : phaseOrbit p z.1 i∈level a := hi.1
  have hNoMark (i : ℕ) (_ : i < t) (hi : ∀ a, ¬mark a i) :
      markedPhase p z false i∉firstCritical b τ := by
    intro hi'
    rw [←D.initial] at hi'
    obtain ⟨a,ha⟩ := exists_maximalPhaseMark level hi'
    exact hi a ha
  have hLead (a : ι) (i : ℕ) (_ : i < t) (hi : mark a i) : itineraryLead (size a) false ≤ i := by
    by_contra! hn
    change i < size a-1 at hn
    exact hStart a i hn (hMark a i hi)
  have hObs (a : ι) (i : ℕ) (ht : i < t) (hi : mark a i) :
      let w := collisionPoint p z false i
      ¬ ((((baseReturn p).symm^[size a-1]) w).2∈firstContracting b ∧
         (((baseReturn p)^[size a+1]) w).2∈firstExpanding b) := by
    dsimp only
    apply D.obstruction a (collisionPoint p z false i)
    · rw [collisionPoint_phase]
      exact hi
    · rw [collisionPoint_phase]
      exact hNoTop i ht
  have h := ordered_itinerary_control b α τ hb z false t level size horizon mark D.initial
    D.size_pos D.recoveryRoom D.sameLevel D.mixed (fun _ _ hi => hi.1) hNoMark hLead hObs hz
  exact ⟨h.1,h.2.1⟩

set_option maxHeartbeats 600000 in
/-- A contracting start that avoids the two-sided windows of the
finite history stays contracting at every clear time, as long as
the intervening orbit has not met the next higher closed region. -/
theorem TerminalSeedScheme.forward_good_of_clean_phases
    {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {parent : Set UnitAddCircle} {split next : ℕ} (z : Torus) (t : ℕ) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
    TerminalSeedScheme b p level size horizon parent split next →
    z.2∈firstContracting b →
    (∀ a, z.1∉twoSidedBaseWindow (level a) (α:UnitAddCircle) (size a)) →
    (∀ i < t, phaseOrbit p z.1 i∉closure parent) →
    ∀ k ≤ t, (∀ a, phaseOrbit p z.1 k∉forwardRecoveryWindow (level a) (α:UnitAddCircle) (size a)) →
      forwardGood b p z k := by
  dsimp only
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro D hz hStart hNoTop
  have hLead (a : ι) (i : ℕ) (hi : i < size a-1) :
      phaseOrbit p z.1 i∉level a := by
    intro h
    apply hStart a
    exact mem_twoSidedBaseWindow_of_shift (d := (i:ℤ)) (by omega) (by omega)
      (by simpa only [natCast_zsmul,phaseOrbit] using h)
  have hGood := (D.forward_control_of_clean_leads b α τ hb hb₀ z t hz hLead hNoTop).1
  intro k hk hClear
  apply hGood k hk
  intro a i hik hi
  change i+(size a+1+1) ≤ k
  by_contra! hn
  apply hClear a
  refine ⟨k-i,by omega,by omega,?_⟩
  have h := markedPhase_forward_shift p z k i
  have he : (i:ℤ)-(k:ℤ)=-((k-i:ℕ):ℤ) := by omega
  rw [he,neg_zsmul,natCast_zsmul,←sub_eq_add_neg] at h
  change phaseOrbit p z.1 i=phaseOrbit p z.1 k-(k-i) • (α:UnitAddCircle) at h
  exact h ▸ hi.1

set_option maxHeartbeats 700000 in
/-- When the elapsed segment buys the whole-tail budget, two
contracting starting fibers at the same clean lead phase contract
up to the first hit of the next closed region. -/
theorem TerminalSeedScheme.forward_dist_of_clean_leads
    {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {parent : Set UnitAddCircle} {split next : ℕ} (θ : UnitAddCircle) (t : ℕ)
    (hRatio : (∑ a, ((size a+2:ℕ):ℝ)/((horizon a+1:ℕ):ℝ)) ≤ 1/30)
    (hTail : 60*(∑ a,(size a+2)) ≤ t) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
    TerminalSeedScheme b p level size horizon parent split next →
    (∀ a i, i < size a-1 → phaseOrbit p θ i∉level a) →
    (∀ i < t, phaseOrbit p θ i∉closure parent) →
    ∀ x∈firstContracting b, ∀ y∈firstContracting b,
      dist (((baseReturn p)^[t]) (θ,x)).2 (((baseReturn p)^[t]) (θ,y)).2 ≤ (b⁻¹)^(t/2)/2 := by
  classical
  dsimp only
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro D hLead hNoTop x hx y hy
  let X (k : ℕ) := (((baseReturn p)^[k]) (θ,x)).2
  let Y (k : ℕ) := (((baseReturn p)^[k]) (θ,y)).2
  let g₁ := forwardGood b p (θ,x)
  let g₂ := forwardGood b p (θ,y)
  let d (k : ℕ) := fiberChord (X k) (Y k)
  let B := ∑ a, (t/(horizon a+1)+1)*(size a+2)
  have hb₁ : 1 ≤ b := by linarith
  have hCount (z : UnitAddCircle) (hz : z∈firstContracting b) :
      badSteps t (forwardGood b p (θ,z)) ≤ B := by
    have h := (D.forward_control_of_clean_leads b α τ hb hb₀ (θ,z) t hz hLead hNoTop).2
    have h' : excursionBadCount t (forwardGood b p (θ,z)) ≤ B := by
      simpa only [B,Nat.add_assoc] using h
    apply le_trans _ h'
    unfold badSteps badStepIndices excursionBadCount
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ t)))
  have hB : 10*badSteps t (fun k => g₁ k∧g₂ k) ≤ t := by
    have h := (badSteps_and_le t g₁ g₂).trans (Nat.add_le_add (hCount x hx) (hCount y hy))
    have h' : 10*(2*B) ≤ t := terminalStage_pair_budget size horizon t hRatio hTail
    omega
  have hGlob (i : ℕ) (_ : i<t) : d (i+1) ≤ b^4*d i := by
    dsimp only [d,X,Y]
    rw [baseReturn_succ_fiber,baseReturn_succ_fiber]
    exact scaledFiberForward_chord_global b α τ hb₀ hb₁ _ _ _
  have hGood (i : ℕ) (_ : i<t) (hi : g₁ i∧g₂ i) : d (i+1) ≤ b⁻¹*d i := by
    dsimp only [d,X,Y]
    rw [baseReturn_succ_fiber,baseReturn_succ_fiber]
    have h := firstFiber_forward_contracts_chord b hb₀ α τ (phaseOrbit p θ i) hi.1 hi.2
    have hi₁ : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb₁
    have hi₂ : (b⁻¹)^2 ≤ b⁻¹ := by
      rw [pow_two]
      exact (mul_le_mul_of_nonneg_left hi₁ (by positivity)).trans_eq (mul_one _)
    exact h.trans (mul_le_mul_of_nonneg_right hi₂ (fiberChord_nonneg _ _))
  have hD := excursion_product_half_power b hb₁ t _ d (fiberChord_nonneg _ _) hB hGood hGlob
  exact (fiber_dist_le_chord _ _).trans ((div_le_div_of_nonneg_right
    (hD.trans (mul_le_mul_of_nonneg_left (fiberChord_le_two (X 0) (Y 0)) (by positivity))) (by norm_num)).trans_eq
      (by ring))

/-- The mixed windows of a selected seed guarantee its forward
clearance with respect to every earlier recorded mark. -/
theorem TerminalSeedScheme.forward_seed_avoids_old_recovery
    {ι : Type*} [LinearOrder ι] [OrderBot ι] {b : ℝ} {p : Parameter}
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {parent : Set UnitAddCircle} {split next : ℕ}
    (D : TerminalSeedScheme b p level size horizon parent split next)
    (hn : 0 < next) {θ : UnitAddCircle} (hθ : θ∈parent) (a : ι) :
    backPhaseOrbit p θ (next-1)∉forwardRecoveryWindow (level a) (p.1:UnitAddCircle) (size a) := by
  rintro ⟨d,hd,hle,h⟩
  let ω := (p.1:UnitAddCircle)
  let y := backPhaseOrbit p θ (next-1)-d • ω
  obtain ⟨ε,hε,hgap⟩ := D.initialWindow a
  have hd' : (d:ℤ)∈Icc (1-(size a:ℤ)) ((size a:ℤ)+1) := by constructor <;> omega
  have hsep := (hgap (d:ℤ) hd' θ hθ y h).2
  have hy : y+(d:ℤ) • ω=backPhaseOrbit p θ (next-1) := by
    dsimp [y]
    rw [natCast_zsmul,sub_add_cancel]
  have he : backPhaseOrbit p θ (next-1)=θ+(1-(next:ℤ)) • ω := by
    unfold backPhaseOrbit
    rw [show 1-(next:ℤ)=-((next-1:ℕ):ℤ) by omega,neg_zsmul,natCast_zsmul,sub_eq_add_neg]
  rw [hy,he,dist_self] at hsep
  exact hε.not_gt hsep

#print axioms mem_twoSidedBaseWindow_of_shift
#print axioms TerminalSeedScheme.forward_control_of_clean_leads
#print axioms TerminalSeedScheme.forward_dist_of_clean_leads
#print axioms TerminalSeedScheme.forward_good_of_clean_phases
#print axioms TerminalSeedScheme.forward_seed_avoids_old_recovery

end
end AutonomousStrange.BaseProjective
