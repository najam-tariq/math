import NT.RandomGraphs.Analyticity.AlongBranch

namespace BJR
open Set Filter
open scoped Topology ContDiff
noncomputable section

theorem valid_one : (1:ℝ)∈Ioo (3/4:ℝ) (5/4) := by norm_num

theorem centered_diverges (M : ℝ) :
    ∃ ε>0, ∀ h : ℝ, 0<h → h<ε → M<centered rho h := by
  have hS := local_second_continuous (hub_smooth valid_one)
  let K := |deriv hub 1|+|second hub 1|+1
  have hK : 0≤K := by unfold K; positivity
  let E := 307*K+72*K^2
  let L := 792+E
  have hSlope : ∀ᶠ t in 𝓝 (1:ℝ), |deriv hub t| < K := by
    apply hS.1.abs.eventually_lt continuousAt_const
    unfold K
    linarith only [abs_nonneg (second hub 1)]
  have hCurve : ∀ᶠ t in 𝓝 (1:ℝ), |second hub t| < K := by
    apply hS.2.abs.eventually_lt continuousAt_const
    unfold K
    linarith only [abs_nonneg (deriv hub 1)]
  obtain ⟨ε,hε,hN⟩ := event_interval (P := fun c =>
    c∈Ioo (3/4:ℝ) (5/4) ∧ |deriv hub c|≤K ∧ |second hub c|≤K) (by
      filter_upwards [Ioo_mem_nhds valid_one.1 valid_one.2,hSlope,hCurve] with c hc h1 h2
      exact ⟨hc,h1.le,h2.le⟩)
  obtain ⟨i,hi⟩ := mass_root_ratio_unbounded (8*(M+K/2+L/2))
  let T := second (leaves i) 1 - 1
  have hiLocal : ∀ᶠ c in 𝓝 (1:ℝ), T < second (leaves i) c := by
    apply ContinuousAt.eventually_lt continuousAt_const (local_second_continuous (leaves_smooth i valid_one)).2
    unfold T
    linarith
  obtain ⟨δ,hδ,hNi⟩ := event_interval (P := fun c =>
    c∈Ioo (3/4:ℝ) (5/4) ∧ T≤second (leaves i) c) (by
      filter_upwards [Ioo_mem_nhds valid_one.1 valid_one.2,hiLocal] with c hc ht
      exact ⟨hc,ht.le⟩)
  refine ⟨min ε δ,lt_min hε hδ,?_⟩
  intro h hh hsmall
  have he : h<ε := hsmall.trans_le (min_le_left _ _)
  have hd : h<δ := hsmall.trans_le (min_le_right _ _)
  have hL : 1-h∈Ioo (1-ε) (1+ε) := ⟨by linarith,by linarith⟩
  have hR : 1+h∈Ioo (1-ε) (1+ε) := ⟨by linarith,by linarith⟩
  have hLi : 1-h∈Ioo (1-δ) (1+δ) := ⟨by linarith,by linarith⟩
  have hRi : 1+h∈Ioo (1-δ) (1+δ) := ⟨by linarith,by linarith⟩
  have hvalidL := (hN _ hL).1
  have hvalidR := (hN _ hR).1
  have hB : -K≤centered hub h :=
    centered_lower (fun c hc => hub_smooth (hN c hc).1)
      (fun c hc => (abs_le.mp (hN c hc).2.2).1) hh.ne' hL hR
  have hUniform (j : ℕ) : -L ≤ centered (leaves j) h := by
    refine centered_lower (fun c hc => leaves_smooth j (hN c hc).1) ?_ hh.ne' hL hR
    intro c hc
    obtain ⟨hC,h1,h2⟩ := hN c hc
    have hU := leaves_second_control hC hK h1 h2 j
    have hV := rcc_lower (bridge_pos j) (bridge_small j) (params_domain hC)
    linarith only [hU,hV,show L = 792+(307*K+72*K^2) from rfl]
  have hiT : T ≤ centered (leaves i) h :=
    centered_lower (fun c hc => leaves_smooth i (hNi c hc).1)
      (fun c hc => (hNi c hc).2) hh.ne' hLi hRi
  have hiT' : 1/(8*Real.sqrt (bridge i)) ≤ T+L := by
    obtain ⟨_,h1,h2⟩ := hN 1 (by constructor <;> linarith)
    have h := leaves_second_control valid_one hK h1 h2 i
    have hRcc := rcc_at_one_lower (bridge_pos i) (bridge_small i) (params_domain valid_one).2
    change 1/(8*Real.sqrt (bridge i)) ≤ rcc (bridge i) (params 1) at hRcc
    linarith only [h,hRcc,show T = second (leaves i) 1-1 from rfl,
      show L = 792+(307*K+72*K^2) from rfl]
  have hsR := aggregate_summable hvalidR
  have hsL := aggregate_summable hvalidL
  have hs0 := aggregate_summable valid_one
  have hw := series_centered_lower h L hUniform (centered_summable h hsR hsL hs0) i
  have hW : leafMass i * (1/(8*Real.sqrt (bridge i))) ≤
      leafMass i * (centered (leaves i) h+L) :=
    mul_le_mul_of_nonneg_left (hiT'.trans (by linarith only [hiT])) (leafMass_pos i).le
  have hEq : leafMass i * (1/(8*Real.sqrt (bridge i))) =
      (leafMass i / Real.sqrt (bridge i))/8 := by ring
  rw [hEq] at hW
  have hSum := centered_tsum h hsR hsL hs0
  have hAll : centered rho h =
      (1/2)*centered hub h + (∑' j,leafMass j*centered (leaves j) h) := by
    rw [← hSum,← centered_combine]
    unfold centered
    rw [rho_leaf_eq hvalidR,rho_leaf_eq hvalidL,rho_leaf_eq valid_one]
    rfl
  linarith only [hAll,hB,hw,hW,hi]

theorem rho_not_twice_contDiff : ¬ ContDiffAt ℝ 2 rho 1 := by
  intro h
  let K := second rho 1+1
  have hUpper : ∀ᶠ c in 𝓝 (1:ℝ), second rho c < K :=
    ContinuousAt.eventually_lt (local_second_continuous h).2 continuousAt_const
      (by unfold K; linarith)
  obtain ⟨δ,hδ,hδN⟩ := event_interval (P := fun c =>
    ContDiffAt ℝ 2 rho c ∧ second rho c≤K) (by
      filter_upwards [h.eventually (by norm_num),hUpper] with c hc hC
      exact ⟨hc,hC.le⟩)
  obtain ⟨ε,hε,hεN⟩ := centered_diverges K
  let t := min δ ε / 2
  have ht : 0<t := div_pos (lt_min hδ hε) (by norm_num)
  have htδ : t<δ := (half_lt_self (lt_min hδ hε)).trans_le (min_le_left _ _)
  have htε : t<ε := (half_lt_self (lt_min hδ hε)).trans_le (min_le_right _ _)
  have hu := centered_upper (fun c hc => (hδN c hc).1) (fun c hc => (hδN c hc).2) ht.ne'
    (show 1-t∈Ioo (1-δ) (1+δ) from ⟨by linarith,by linarith⟩)
    (show 1+t∈Ioo (1-δ) (1+δ) from ⟨by linarith,by linarith⟩)
  exact (not_lt_of_ge hu) (hεN t ht htε)

theorem rho_not_analytic : ¬ AnalyticAt ℝ rho 1 := by
  intro h
  exact rho_not_twice_contDiff (h.contDiffAt (n := 2))

#print axioms centered_diverges
#print axioms rho_not_analytic
end
end BJR
