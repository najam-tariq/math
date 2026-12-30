import NT.NetworkScience.CascadeWindows.QueueExpectation
import NT.NetworkScience.CascadeWindows.QueueSeed
import NT.NetworkScience.CascadeWindows.CascadeMeasurability
import Mathlib.Algebra.Order.Floor.Semiring

open Finset Set SimpleGraph MeasureTheory ProbabilityTheory Filter unitInterval
open scoped ENNReal BigOperators unitInterval MeasureTheory Topology

namespace Watts.GraphQueue

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem queuePotential_zero_integral (L : Law) (p : I) (seed : V) (K : ℕ) (s : ℝ) :
    let μ := markedGraphMeasure V p L
    (∫⁻ ω, queuePotential seed K 0 s ω ∂μ) =
      μ (seedEmpty seed) + ENNReal.ofReal s * μ (seedEmpty seed)ᶜ := by
  classical
  let μ := markedGraphMeasure V p L
  let A := seedEmpty seed
  have hA : MeasurableSet A := seedEmpty_measurable seed
  have hNo (ω : Marked V) (hw : ω ∈ A) : queuePotential seed K 0 s ω = 1 := by
    have he : (initial ω.1 seed).queue.card = 0 :=
      card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ((mem_seedEmpty seed ω.1 ω.2).mp hw))
    change ENNReal.ofReal (s^(initial ω.1 seed).queue.card) = _
    rw [he,pow_zero,ENNReal.ofReal_one]
  have hYes (ω : Marked V) (hw : ω ∈ Aᶜ) : queuePotential seed K 0 s ω = ENNReal.ofReal s := by
    have hp : (initial ω.1 seed).queue.Nonempty := by
      by_contra hn
      exact hw ((mem_seedEmpty seed ω.1 ω.2).mpr hn)
    have h : (initial ω.1 seed).queue.card = 1 :=
      le_antisymm (initial_queue_card_le ω.1 seed) (card_pos.mpr hp)
    change ENNReal.ofReal (s^(initial ω.1 seed).queue.card) = _
    rw [h,pow_one]
  change (∫⁻ ω, queuePotential seed K 0 s ω ∂μ) = μ A + ENNReal.ofReal s * μ Aᶜ
  rw [← lintegral_add_compl _ hA,setLIntegral_congr_fun hA hNo,
    setLIntegral_congr_fun hA.compl hYes,setLIntegral_const,setLIntegral_const,one_mul]

/-- Starting the seed scan without a neighbor contributes exactly
one to the power. With one neighbor it contributes s. Thus the
unconditional estimate needs no extra conditioning on seed success. -/
theorem queueAlive_mass_ge (L : Law) (p : I) (seed : V) (K t : ℕ) {s : ℝ}
    (hs : 0 ≤ s)
    (h : (∫⁻ ω, queuePotential seed K t s ω ∂markedGraphMeasure V p L) ≤
          ∫⁻ ω, queuePotential seed K 0 s ω ∂markedGraphMeasure V p L) :
    (1-s)*(1-(markedGraphMeasure V p L (seedEmpty seed)).toReal) ≤
      (markedGraphMeasure V p L (queueAlive seed K t)).toReal := by
  let μ := markedGraphMeasure V p L
  let A := seedEmpty seed
  let B := queueAlive seed K t
  have he : μ Bᶜ ≤ μ A + ENNReal.ofReal s * μ Aᶜ :=
    (not_alive_mass_le_potential μ seed K t s).trans (h.trans_eq (queuePotential_zero_integral L p seed K s))
  have hfin : μ A + ENNReal.ofReal s * μ Aᶜ ≠ ∞ := by finiteness
  have hReal := ENNReal.toReal_mono hfin he
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_ofReal hs] at hReal
  have hA : (μ A).toReal + (μ Aᶜ).toReal = 1 := by
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one] using
      (measureReal_add_measureReal_compl (μ:=μ) (seedEmpty_measurable seed))
  have hB : (μ B).toReal + (μ Bᶜ).toReal = 1 := by
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one] using
      (measureReal_add_measureReal_compl (μ:=μ) (queueAlive_measurable seed K t))
  have heq : (μ Aᶜ).toReal = 1-(μ A).toReal := by linarith only [hA]
  rw [← heq]
  linarith only [hA,hB,hReal]

/-- One algebraic condition on the size of the blocked set suffices
for the finite horizon estimate, uniformly in every marked sample. -/
theorem queue_potential_le_of_pool_budget (L : Law) {z : ℝ} (hz : 0 < z)
    (n K M t : ℕ) (seed : Fin (n+1)) {s δ b α : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hα : α ≤ 1/2) (hδ : α*z < δ) (hb : α*z ≤ b)
    (hzn : z ≤ (n:ℝ)+1) (hM : 2*(M:ℝ) ≤ (n:ℝ)+1)
    (hBudget : 2+((K:ℝ)+1)*(t:ℝ) ≤ α*((n:ℝ)+1))
    (hDrift : ∀ (m r e : ℕ) (p : I), M ≤ m → |(m:ℝ)*(p:ℝ)-z| < δ →
      r ≤ e → (e:ℝ)*(p:ℝ) ≤ b → queueMultiplier L K m r e p s < s) :
    (∫⁻ ω, queuePotential seed K t s ω ∂markedGraphMeasure (Fin (n+1)) (erParam z n) L) ≤
      ∫⁻ ω, queuePotential seed K 0 s ω ∂markedGraphMeasure (Fin (n+1)) (erParam z n) L := by
  classical
  let p := erParam z n
  let N := (n:ℝ)+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hp : (p:ℝ) = z/N := erParam_value hz.le hzn
  let μ := markedGraphMeasure (Fin (n+1)) p L
  have iterateBound (k : ℕ) (hk : k ≤ t) :
      (∫⁻ ω, queuePotential seed K k s ω ∂μ) ≤ ∫⁻ ω, queuePotential seed K 0 s ω ∂μ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      refine (queuePotential_step_integral L p seed K k hs hs₁.le ?_).trans (ih (by omega))
      intro ω
      dsimp only
      intro hq
      let S := (observedHistory seed K k ω).state
      let C := S.poolEdges (S.queue.min' hq)
      let m := (C 0).card
      let r := (C 1).card
      let e := r+(C 2).card
      let a := S.blocked.card
      change queueMultiplier L K m r e p s ≤ s
      letI : DecidableRel ω.1.Adj := Classical.decRel _
      have hS : S.Valid ω.1 := visited_valid ω.1 ω.2 seed K k
      have ha₀ : (a:ℝ) ≤ 2+((K:ℝ)+1)*(k:ℝ) := by
        exact_mod_cast visited_blocked_bound ω.1 ω.2 seed K k
      have ha : (a:ℝ) ≤ α*N := by
        have hkt : (k:ℝ) ≤ t := by exact_mod_cast (show k ≤ t by omega)
        have he := mul_le_mul_of_nonneg_left hkt (show (0:ℝ) ≤ (K:ℝ)+1 by positivity)
        exact ha₀.trans ((add_le_add_right he (2:ℝ)).trans hBudget)
      have ham : a ≤ n+1 := by simpa [a] using card_le_univ S.blocked
      have hme : m = n+1-a := by simpa [m,C] using S.poolEdges_card_fresh (S.queue.min' hq)
      have hmR : (m:ℝ) = N-a := by rw [hme,Nat.cast_sub ham,Nat.cast_add,Nat.cast_one]
      have hamR : (a:ℝ) ≤ N/2 := ha.trans
        ((mul_le_mul_of_nonneg_right hα hN.le).trans_eq (by ring))
      have hM' : M ≤ m := by
        have hMreal : (M:ℝ) ≤ m := by rw [hmR]; linarith only [hM,hamR]
        exact_mod_cast hMreal
      have hsz : (a:ℝ)*(p:ℝ) ≤ α*z := by
        rw [hp]
        calc
          _ ≤ (α*N)*(z/N) := mul_le_mul_of_nonneg_right ha (div_nonneg hz.le hN.le)
          _ = _ := by field_simp
      have hgap : (m:ℝ)*(p:ℝ)-z = -(a:ℝ)*(p:ℝ) := by rw [hmR,hp]; field_simp; ring
      have hab : |(m:ℝ)*(p:ℝ)-z| < δ := by
        rw [hgap,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) p.property.1)]
        exact hsz.trans_lt hδ
      have hea : (e:ℝ) ≤ a := by
        exact_mod_cast S.poolEdges_card_blocked (S.queue.min' hq) hS.queued_blocked
      have hep : (e:ℝ)*(p:ℝ) ≤ b := ((mul_le_mul_of_nonneg_right hea p.property.1).trans hsz).trans hb
      exact (hDrift m r e p hM' hab (Nat.le_add_right _ _) hep).le
  exact iterateBound t le_rfl

end Watts.GraphQueue

namespace Watts

open GraphQueue

theorem seed_mixture_ge {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    [Countable S] [MeasurableSingletonClass S] (μ : Measure X) (root : PMF S)
    (E : S → Set X) (hm : ∀ x, MeasurableSet (E x)) {b : ℝ≥0∞}
    (h : ∀ x, b ≤ μ (E x)) :
    b ≤ (μ.prod root.toMeasure) {ω | ω.1 ∈ E ω.2} := by
  let F (s : S) := E s ×ˢ ({s} : Set S)
  have he : {ω : X×S | ω.1 ∈ E ω.2} = ⋃ s, F s := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion,F,mem_prod,mem_singleton_iff]
    exact ⟨fun h => ⟨ω.2,h,rfl⟩,by rintro ⟨s,hs,rfl⟩; exact hs⟩
  have hd : Pairwise (fun a b => Disjoint (F a) (F b)) := by
    intro a b hab
    refine Set.disjoint_left.mpr ?_
    rintro ω ⟨_,h₁⟩ ⟨_,h₂⟩
    exact hab (h₁.symm.trans h₂)
  rw [he,measure_iUnion hd (fun s => (hm s).prod (measurableSet_singleton s))]
  have he' : (∑' x, b*root x) = b := by rw [ENNReal.tsum_mul_left,root.tsum_coe,mul_one]
  rw [← he']
  apply ENNReal.tsum_le_tsum
  intro x
  change b*root x ≤ (μ.prod root.toMeasure) (E x ×ˢ ({x} : Set S))
  rw [Measure.prod_prod,root.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  exact mul_le_mul_left (h x) _

/-- Above the strict Watts response threshold, a single uniform seed
has a probability bounded away from zero of activating a fixed
positive fraction of the actual finite marked binomial graph. -/
theorem supercritical_single_seed_cascade (L : Law) {z : ℝ} (hz : 0 < z)
    (hr : 1 < response L z) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ᶠ n in atTop, c ≤ macroscopicProbability L z ε n := by
  classical
  obtain ⟨K,M,δ,s,b,hδ,hs,hs₁,hb,hd⟩ := queueMultiplier_lt_of_supercritical L hz.le hr
  let α : ℝ := min (1/2) (min δ b / (2*z))
  have hα : 0 < α := lt_min (by norm_num) (div_pos (lt_min hδ hb) (by positivity))
  have hα₁ : α ≤ 1/2 := min_le_left _ _
  have hαz : α*z ≤ min δ b/2 := by
    calc
      _ ≤ (min δ b / (2*z))*z := mul_le_mul_of_nonneg_right (min_le_right _ _) hz.le
      _ = _ := by field_simp
  have hαδ : α*z < δ := by linarith only [hαz,min_le_left δ b,hδ]
  have hαb : α*z ≤ b := by linarith only [hαz,min_le_right δ b,hb]
  let γ : ℝ := α/(2*((K:ℝ)+1))
  have hγ : 0 < γ := div_pos hα (by positivity)
  let ε : ℝ := γ/(2*((K:ℝ)+1))
  have hε : 0 < ε := div_pos hγ (by positivity)
  let c₀ : ℝ := (1-Real.exp (-z))/2
  have h₀ : 0 < c₀ := by
    have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz)
    dsimp [c₀]
    linarith only [h]
  let c := (1-s)*c₀
  have hc : 0 < c := mul_pos (sub_pos.mpr hs₁) h₀
  refine ⟨ε,c,hε,hc,?_⟩
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hSeed := (seedEmpty_limit hz.le L (fun n => (0:Fin (n+1)))).eventually
    (gt_mem_nhds (show Real.exp (-z) < 1-c₀ by dsimp [c₀] at *; linarith only [h₀]))
  filter_upwards [hN.eventually_ge_atTop z, hN.eventually_ge_atTop (2*(M:ℝ)),
    hN.eventually_ge_atTop (4/α), hN.eventually_ge_atTop (4/γ), hSeed] with n hzn hmn hnα hnγ hsEmpty
  let N := (n:ℝ)+1
  let t : ℕ := ⌊γ*N⌋₊
  let μ := markedGraphMeasure (Fin (n+1)) (erParam z n) L
  let E (seed : Fin (n+1)) := largeCascadeEvent seed (ε*N)
  have hN₀ : 0 ≤ N := by dsimp [N]; positivity
  have ht : (t:ℝ) ≤ γ*N := Nat.floor_le (mul_nonneg hγ.le hN₀)
  have ht' : γ*N < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have h4α : 4 ≤ α*N := by
    have h := (div_le_iff₀ hα).mp hnα
    linarith only [h]
  have h4γ : 4 ≤ γ*N := by
    have h := (div_le_iff₀ hγ).mp hnγ
    linarith only [h]
  have hBudget : 2+((K:ℝ)+1)*(t:ℝ) ≤ α*N := by
    have hm : ((K:ℝ)+1)*(t:ℝ) ≤ α*N/2 := by
      calc
        _ ≤ ((K:ℝ)+1)*(γ*N) := mul_le_mul_of_nonneg_left ht (by positivity)
        _ = _ := by dsimp [γ]; field_simp
    linarith only [hm,h4α]
  have hseed (seed : Fin (n+1)) : c ≤ (μ (E seed)).toReal := by
    have hpow := queue_potential_le_of_pool_budget L hz n K M t seed hs hs₁ hα₁ hαδ hαb
      hzn hmn hBudget hd
    have halive := queueAlive_mass_ge L (erParam z n) seed K t hs.le hpow
    have hSame : μ (seedEmpty seed) = μ (seedEmpty (0:Fin (n+1))) := by
      simp only [μ,seedEmpty_mass]
    have hStart : c₀ ≤ 1-(μ (seedEmpty seed)).toReal := by
      rw [hSame]
      change (μ (seedEmpty (0:Fin (n+1)))).toReal < 1-c₀ at hsEmpty
      linarith only [hsEmpty]
    have hSub : queueAlive seed K t ⊆ E seed := by
      intro ω hω
      letI : DecidableRel ω.1.Adj := Classical.decRel _
      have hWork := visited_queue_forces_cascade ω.1 ω.2 seed K t hω
      have hWorkR : (t:ℝ)+(K:ℝ) ≤ 1+(K:ℝ)*((finalActive ω.1 ω.2 seed).card:ℝ) := by
        exact_mod_cast hWork
      let a := ((finalActive ω.1 ω.2 seed).card:ℝ)
      have ha : 0 ≤ a := Nat.cast_nonneg _
      have htA : (t:ℝ) ≤ 1+((K:ℝ)+1)*a := by
        nlinarith only [hWorkR,ha,(show (0:ℝ) ≤ (K:ℝ) from Nat.cast_nonneg K)]
      have hprod : γ*N/2 ≤ ((K:ℝ)+1)*a := by linarith only [ht',htA,h4γ]
      change ε*N ≤ a
      have hK : 0 < (K:ℝ)+1 := by positivity
      calc
        _ = (γ*N/2)/((K:ℝ)+1) := by dsimp [ε]; field_simp [hK.ne']
        _ ≤ _ := (div_le_iff₀ hK).mpr (by linarith only [hprod])
    exact ((mul_le_mul_of_nonneg_left hStart (sub_nonneg.mpr hs₁.le)).trans halive).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSub))
  have hM : ENNReal.ofReal c ≤ (singleSeedLaw L z n)
      {ω | ω.1 ∈ E ω.2} := by
    apply seed_mixture_ge μ (PMF.uniformOfFintype (Fin (n+1))) E
      (fun seed => largeCascadeEvent_measurable seed (ε*N))
    intro seed
    exact (ENNReal.ofReal_le_ofReal (hseed seed)).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hR := ENNReal.toReal_mono (measure_ne_top _ _) hM
  rwa [ENNReal.toReal_ofReal hc.le] at hR

/-- Both strict finite-graph regimes used to interpret the formal
response equation, under the exact same marked graph and seed law. -/
theorem watts_finite_cascade_regimes : SingleSeedCascadeRegimes := by
  intro L z hz
  exact ⟨fun h ε hε => subcritical_single_seed_cascade L hz hε h,
    fun h => supercritical_single_seed_cascade L hz h⟩

#print axioms GraphQueue.queue_potential_le_of_pool_budget
#print axioms supercritical_single_seed_cascade
#print axioms watts_finite_cascade_regimes

end Watts
