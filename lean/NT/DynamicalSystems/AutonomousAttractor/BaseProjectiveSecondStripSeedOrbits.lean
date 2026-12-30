import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondStripExcursions

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

/-- Finite self-separation of the actual first higher region. -/
def firstHigherSelfSeparation (b : ℝ) (p : Parameter) (M m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ m →
    ∀ x∈firstHigherCritical b p M, ∀ y∈firstHigherCritical b p M,
      10*firstHigherWidth b M < dist y (x+(n:ℤ) • (p.1:UnitAddCircle))

/-- The mixed separation on the phases of the two new seed strips. -/
def secondSeedMixedSeparation (b : ℝ) (p : Parameter) (M m : ℕ) : Prop :=
  ∀ k∈Icc (1-(M:ℤ)) ((M:ℤ)+1),
    ∀ x∈firstHigherCritical b p M, ∀ y∈firstCritical b p.2.2,
      1/(2*b) < dist (y+k • (p.1:UnitAddCircle)) (x+((m:ℤ)+1) • (p.1:UnitAddCircle)) ∧
      1/(2*b) < dist (y+k • (p.1:UnitAddCircle)) (x+(1-(m:ℤ)) • (p.1:UnitAddCircle))

theorem firstHigherWidth_pos (b : ℝ) (hb : 0 < b) (M : ℕ) : 0 < firstHigherWidth b M := by
  unfold firstHigherWidth
  positivity

private theorem not_of_forward_higher_closure (b : ℝ) (p : Parameter) (hb : 0 < b)
    {M m d : ℕ} (hsep : firstHigherSelfSeparation b p M m) (hd : 0 < d) (hdm : d ≤ m)
    {x y : UnitAddCircle} (hy : y∈firstHigherCritical b p M)
    (he : y=x+(d:ℤ) • (p.1:UnitAddCircle)) :
    x∉closure (firstHigherCritical b p M) := by
  intro hx
  let K := {s : UnitAddCircle | 10*firstHigherWidth b M ≤ dist y (s+(d:ℤ) • (p.1:UnitAddCircle))}
  have hK : IsClosed K :=
    isClosed_le continuous_const (continuous_const.dist (continuous_id.add continuous_const))
  have hsub : firstHigherCritical b p M ⊆ K := fun z hz => (hsep d hd hdm z hz y hy).le
  have hk : 10*firstHigherWidth b M ≤ dist y (x+(d:ℤ) • (p.1:UnitAddCircle)) :=
    closure_minimal hsub hK hx
  rw [← he,dist_self] at hk
  have hw := firstHigherWidth_pos b hb M
  linarith only [hk,hw]

private theorem not_of_backward_higher_closure (b : ℝ) (p : Parameter) (hb : 0 < b)
    {M m d : ℕ} (hsep : firstHigherSelfSeparation b p M m) (hd : 0 < d) (hdm : d ≤ m)
    {x y : UnitAddCircle} (hx : x∈firstHigherCritical b p M)
    (he : y=x+(d:ℤ) • (p.1:UnitAddCircle)) :
    y∉closure (firstHigherCritical b p M) := by
  intro hy
  let K := {s : UnitAddCircle | 10*firstHigherWidth b M ≤ dist s (x+(d:ℤ) • (p.1:UnitAddCircle))}
  have hK : IsClosed K := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hsub : firstHigherCritical b p M ⊆ K := fun z hz => (hsep d hd hdm x hx z hz).le
  have hk : 10*firstHigherWidth b M ≤ dist y (x+(d:ℤ) • (p.1:UnitAddCircle)) :=
    closure_minimal hsub hK hy
  rw [← he,dist_self] at hk
  have hw := firstHigherWidth_pos b hb M
  linarith only [hk,hw]

/-- Excursion bounds and final contracting times for the actual
forward seed at the second overlap. In particular all of its final
M good times are certified, not just the last one. -/
theorem secondForwardSeed_orbit_control (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M)
    (hm : M < m) (hL : 2*M ≤ L)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) L) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    firstHigherSelfSeparation b p M m → secondSeedMixedSeparation b p M m →
    ∀ z∈criticalForwardSeed b p (firstHigherCritical b p M) m,
      (∀ k∈Icc (m-M) (m-1), forwardGood b p z k) ∧
      excursionBadCount (m-1) (forwardGood b p z) ≤ ((m-1)/(L+1)+1)*(M+2) ∧
      ∀ k ≤ m-1, (∀ j < k, forwardMark b p z j → j+(M+2) ≤ k) → forwardGood b p z k := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let ω := (α:UnitAddCircle)
  intro hsep hmix z hz
  let q := phaseOrbit p z.1 (m-1)
  have hq : q∈firstHigherCritical b p M := hz.1
  have hq₀ : q∈firstCritical b τ := firstHigherCritical_subset_initial b p M hq
  have hbase (i : ℕ) (hi : i ≤ m-1) : q=phaseOrbit p z.1 i+((m-1-i:ℕ):ℤ) • ω := by
    change z.1+(m-1) • ω=(z.1+i • ω)+((m-1-i:ℕ):ℤ) • ω
    rw [natCast_zsmul,add_assoc,← add_nsmul,show i+(m-1-i)=m-1 by omega]
  have hfirst (i : ℕ) (hi : i < m-1) (hmark : forwardMark b p z i) : M-1 ≤ i := by
    by_contra! hsmall
    let y := phaseOrbit p z.1 i
    have hphase : y+(-(i:ℤ)) • ω=z.1 := by
      change (z.1+i • ω)+(-(i:ℤ)) • ω=z.1
      rw [neg_zsmul,natCast_zsmul,add_neg_cancel_right]
    have htarget : q+(1-(m:ℤ)) • ω=z.1 := by
      have he : 1-(m:ℤ)= -((m-1:ℕ):ℤ) := by omega
      change (z.1+(m-1) • ω)+(1-(m:ℤ)) • ω=z.1
      rw [he,neg_zsmul,natCast_zsmul,add_neg_cancel_right]
    have hmix' := (hmix (-(i:ℤ)) ⟨by omega,by omega⟩ q hq y hmark).2
    change 1/(2*b) < dist (y+(-(i:ℤ)) • ω) (q+(1-(m:ℤ)) • ω) at hmix'
    rw [hphase,htarget,dist_self] at hmix'
    exact hmix'.not_ge (by positivity)
  have hclosed (i : ℕ) (hi : i < m-1) :
      phaseOrbit p z.1 i∉closure (firstHigherCritical b p M) :=
    not_of_forward_higher_closure b p hb₀ hsep (by omega : 0 < m-1-i)
      (by omega) hq (hbase i hi.le)
  obtain ⟨hgood,hcnt⟩ := secondStrip_forward_excursion_control b α τ hb hτ hM hL hNR
    z (m-1) hz.2 hfirst hclosed
  refine ⟨?_,hcnt,hgood⟩
  intro k hk
  have hklo : m-M ≤ k := hk.1
  have hkhi : k ≤ m-1 := hk.2
  apply hgood k hkhi
  intro i hi hmark
  by_contra! hbad
  have hd : 0 < m-1-i := by omega
  have hdL : m-1-i ≤ L := by omega
  exact hNR (m-1-i) hd hdL _ hmark q hq₀ (hbase i (by omega))

/-- Inverse seed control for the actual second overlap, with the
inverse input phase convention. -/
theorem secondBackwardSeed_orbit_control (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M)
    (hm : M < m) (hL : 2*M ≤ L)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) L) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    firstHigherSelfSeparation b p M m → secondSeedMixedSeparation b p M m →
    ∀ z∈criticalBackwardSeed b p (firstHigherCritical b p M) m,
      (∀ k∈Icc (m-M) m, backwardGood b p z k) ∧
      excursionBadCount m (backwardGood b p z) ≤ (m/(L+1)+1)*(M+1) ∧
      ∀ k ≤ m, (∀ j < k, backwardMark b p z j → j+(M+1) ≤ k) → backwardGood b p z k := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let ω := (α:UnitAddCircle)
  intro hsep hmix z hz
  let q := backPhaseOrbit p z.1 (m+1)
  have hq : q∈firstHigherCritical b p M := hz.1
  have hq₀ : q∈firstCritical b τ := firstHigherCritical_subset_initial b p M hq
  have hbase (i : ℕ) (hi : i ≤ m) : backPhaseOrbit p z.1 (i+1)=q+((m-i:ℕ):ℤ) • ω := by
    change z.1-(i+1) • ω=(z.1-(m+1) • ω)+((m-i:ℕ):ℤ) • ω
    rw [natCast_zsmul,show (m+1) • ω=(i+1) • ω+(m-i) • ω by
      rw [← add_nsmul,show i+1+(m-i)=m+1 by omega]]
    abel
  have hfirst (i : ℕ) (hi : i < m) (hmark : backwardMark b p z i) : M ≤ i := by
    by_contra! hsmall
    let y := backPhaseOrbit p z.1 (i+1)
    have hphase : y+((i:ℤ)+1) • ω=z.1 := by
      change (z.1-(i+1) • ω)+((i:ℤ)+1) • ω=z.1
      rw [← Nat.cast_one (R := ℤ),← Nat.cast_add,natCast_zsmul,sub_add_cancel]
    have htarget : q+((m:ℤ)+1) • ω=z.1 := by
      change (z.1-(m+1) • ω)+((m:ℤ)+1) • ω=z.1
      rw [← Nat.cast_one (R := ℤ),← Nat.cast_add,natCast_zsmul,sub_add_cancel]
    have hmix' := (hmix ((i:ℤ)+1) ⟨by omega,by omega⟩ q hq y hmark).1
    change 1/(2*b) < dist (y+((i:ℤ)+1) • ω) (q+((m:ℤ)+1) • ω) at hmix'
    rw [hphase,htarget,dist_self] at hmix'
    exact hmix'.not_ge (by positivity)
  have hclosed (i : ℕ) (hi : i < m) :
      backPhaseOrbit p z.1 (i+1)∉closure (firstHigherCritical b p M) :=
    not_of_backward_higher_closure b p hb₀ hsep (by omega : 0 < m-i)
      (by omega) hq (hbase i hi.le)
  obtain ⟨hgood,hcnt⟩ := secondStrip_backward_excursion_control b α τ hb hτ hM hL hNR
    z m hz.2 hfirst hclosed
  refine ⟨?_,hcnt,hgood⟩
  intro k hk
  have hklo : m-M ≤ k := hk.1
  have hkhi : k ≤ m := hk.2
  apply hgood k hkhi
  intro i hi hmark
  by_contra! hbad
  have hd : 0 < m-i := by omega
  have hdL : m-i ≤ L := by omega
  exact hNR (m-i) hd hdL q hq₀ _ hmark (hbase i (by omega))

/-- The second overlap is contained in the first overlap itself,
not merely in its base projection. -/
theorem secondOverlap_subset_firstOverlap (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M)
    (hm : M < m) (hL : 2*M ≤ L)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) L) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    firstHigherSelfSeparation b p M m → secondSeedMixedSeparation b p M m →
    secondOverlap b p M m ⊆ firstOverlap b p M := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let F := baseReturn p
  intro hsep hmix z hz
  have hphase := criticalOverlap_phase_mem b p _ m hz
  have hphase₀ : z.1∈firstCritical b τ := firstHigherCritical_subset_initial b p M hphase
  obtain ⟨x,hx,hxz⟩ := hz.1
  obtain ⟨y,hy,hyz⟩ := hz.2
  let a := (F^[m-M]) x
  let c := (F.symm^[m-M]) y
  have hC : a.2∈firstContracting b :=
    (secondForwardSeed_orbit_control b α τ hb hτ hM hm hL hNR hsep hmix x hx).1
      (m-M) ⟨le_rfl,by omega⟩
  have hE : c.2∈firstExpanding b :=
    (secondBackwardSeed_orbit_control b α τ hb hτ hM hm hL hNR hsep hmix y hy).1
      (m-M) ⟨le_rfl,by omega⟩
  have ha : (F^[M-1]) a=z := by
    dsimp only [a]
    rw [← iterate_add_apply,show M-1+(m-M)=m-1 by omega]
    exact hxz
  have hc : (F.symm^[M+1]) c=z := by
    dsimp only [c]
    rw [← iterate_add_apply,show M+1+(m-M)=m+1 by omega]
    exact hyz
  have hFa : phaseOrbit p a.1 (M-1)=z.1 :=
    (baseReturn_first_iterate p a (M-1)).symm.trans (congrArg Prod.fst ha)
  have hBc : backPhaseOrbit p c.1 (M+1)=z.1 :=
    (baseReturn_symm_first_iterate p c (M+1)).symm.trans (congrArg Prod.fst hc)
  exact ⟨⟨a,⟨hFa.symm ▸ hphase₀,hC⟩,ha⟩,⟨c,⟨hBc.symm ▸ hphase₀,hE⟩,hc⟩⟩

/-- The actual strip-orbit conclusions that hold after selecting the
second return time. This certificate does not assume a crossing. -/
structure SecondOverlapOrbitControl (b : ℝ) (p : Parameter) (M m L : ℕ) : Prop where
  initial : initialNoShortReturn b p.2.2 (p.1:UnitAddCircle) M
  initialLong : initialNoShortReturn b p.2.2 (p.1:UnitAddCircle) L
  nested : secondOverlap b p M m ⊆ firstOverlap b p M
  forward : ∀ z∈criticalForwardSeed b p (firstHigherCritical b p M) m,
    (∀ k∈Icc (m-M) (m-1), forwardGood b p z k) ∧
    excursionBadCount (m-1) (forwardGood b p z) ≤ ((m-1)/(L+1)+1)*(M+2)
  backward : ∀ z∈criticalBackwardSeed b p (firstHigherCritical b p M) m,
    (∀ k∈Icc (m-M) m, backwardGood b p z k) ∧
    excursionBadCount m (backwardGood b p z) ≤ (m/(L+1)+1)*(M+1)
  forward_recovered : ∀ z∈criticalForwardSeed b p (firstHigherCritical b p M) m,
    ∀ k ≤ m-1, (∀ j < k, forwardMark b p z j → j+(M+2) ≤ k) → forwardGood b p z k
  backward_recovered : ∀ z∈criticalBackwardSeed b p (firstHigherCritical b p M) m,
    ∀ k ≤ m, (∀ j < k, backwardMark b p z j → j+(M+1) ≤ k) → backwardGood b p z k

theorem concrete_secondOverlap_orbit_control (σ : ℝ) (hσ : 0 < σ)
    (M L K : ℕ) (hM : 0 < M) (hL : 10*M+4 ≤ L) (hK : 0 < K) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m : ℕ) (V : Set ℝ), M < m ∧
        firstNextReturnHorizon b M/(4*K) ≤ m ∧
        IsOpen V ∧ 0 < MeasureTheory.volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V, SecondOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),τ) M m L := by
  obtain ⟨B,hB,h⟩ := concrete_two_scale_with_fixed_seeds σ hσ M L K hM hL hK
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,V,hm,_,hm',_,hVo,hVv,hVsub,hV⟩ := h b hb α hα
  refine ⟨hb',m,V,hm,hm',hVo,hVv,hVsub,?_⟩
  intro τ hτ
  have hwin : τ∈initialTwistWindow := Ioo_subset_Icc_self (hVsub hτ)
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  have hsep : firstHigherSelfSeparation b p M m := by
    intro n hn hn' x hx y hy
    have hm' : m ≤ 2*K*m := by
      conv_lhs => rw [← one_mul m]
      exact Nat.mul_le_mul_right _ (by omega)
    exact (hV τ hτ).2.1 n hn (hn'.trans hm') x hx y hy
  have hmix : secondSeedMixedSeparation b p M m := (hV τ hτ).2.2
  have hNR : initialNoShortReturn b τ (α:UnitAddCircle) L := by
    intro n hn hn' x hx y hy he
    have hdist := (hV τ hτ).1 n hn hn' x hx y hy
    rw [he,dist_self] at hdist
    exact hdist.not_ge (by positivity)
  have hL' : 2*M ≤ L := by omega
  have hF := secondForwardSeed_orbit_control b α τ hb' hwin hM hm hL' hNR hsep hmix
  have hB := secondBackwardSeed_orbit_control b α τ hb' hwin hM hm hL' hNR hsep hmix
  exact ⟨fun n hn hn' => hNR n hn (by omega),hNR,
    secondOverlap_subset_firstOverlap b α τ hb' hwin hM hm hL' hNR hsep hmix,
    fun z hz => ⟨(hF z hz).1,(hF z hz).2.1⟩,
    fun z hz => ⟨(hB z hz).1,(hB z hz).2.1⟩,
    fun z hz => (hF z hz).2.2,fun z hz => (hB z hz).2.2⟩

#print axioms firstHigherWidth_pos
#print axioms secondForwardSeed_orbit_control
#print axioms secondBackwardSeed_orbit_control
#print axioms secondOverlap_subset_firstOverlap
#print axioms concrete_secondOverlap_orbit_control

end
end AutonomousStrange.BaseProjective
