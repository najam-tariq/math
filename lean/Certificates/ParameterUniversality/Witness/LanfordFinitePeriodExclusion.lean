import Witness.LanfordActualSignedTangency

namespace FeigenbaumTangency
open Set Function Filter
open scoped Topology
noncomputable section

/-- The abstract Cantor orbit identifies the exact raw iterates of the tip. -/
theorem FeigenbaumCantorOrbitData.tip_iterate_agrees {F : ℝ→ℝ} {a : ℝ} {K : Set ℝ}
    (D : FeigenbaumCantorOrbitData F a K) (n : ℕ) :
    (((D.orbit : K→K)^[n]) ⟨0,D.zero_mem⟩ : K).val = (F^[n]) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',D.agrees,ih]

theorem FeigenbaumCantorOrbitData.raw_tip_ne_return {F : ℝ→ℝ} {a : ℝ} {K : Set ℝ}
    (D : FeigenbaumCantorOrbitData F a K) {n : ℕ} (hn : 0<n) :
    (F^[n]) 0 ≠ 0 := by
  intro h
  apply D.tip_aperiodic n hn
  apply Subtype.ext
  exact (D.tip_iterate_agrees n).trans h

/-- Analyticity of any fixed critical return needs only the
analytic germs along the time-zero critical orbit. -/
theorem time_family_critical_iterate_analyticAt {G : ℝ×ℝ→ℝ} {F : ℝ→ℝ} {c : ℝ}
    (hBase : ∀ n : ℕ, G (0,(F^[n]) c)=F ((F^[n]) c))
    (hAnalytic : ∀ n : ℕ, AnalyticAt ℝ G (0,(F^[n]) c)) (n : ℕ) :
    AnalyticAt ℝ (fun t => ((fun x => G (t,x))^[n]) c) 0 ∧
      ((fun x => G (0,x))^[n]) c=(F^[n]) c := by
  induction n with
  | zero => simpa only [iterate_zero_apply] using
      (show AnalyticAt ℝ (fun _ : ℝ => c) 0 ∧ c=c from ⟨analyticAt_const,rfl⟩)
  | succ n ih =>
    obtain ⟨ha,he⟩ := ih
    refine ⟨?_,?_⟩
    · simp only [iterate_succ_apply']
      exact (hAnalytic n).comp_of_eq' (analyticAt_id.prod ha) (Prod.ext rfl he)
    · rw [iterate_succ_apply',iterate_succ_apply',he,hBase n]

/-- If the base critical orbit is aperiodic, every bounded set of periods
is excluded in a common time window. This gives no upper confinement of
the periods and does not assume that nearby periodic points exist. -/
theorem time_family_eventually_excludes_short_critical_returns
    {G : ℝ×ℝ→ℝ} {F : ℝ→ℝ} {c : ℝ}
    (hBase : ∀ n : ℕ, G (0,(F^[n]) c)=F ((F^[n]) c))
    (hAnalytic : ∀ n : ℕ, AnalyticAt ℝ G (0,(F^[n]) c))
    (hAperiodic : ∀ n : ℕ, 0<n → (F^[n]) c≠c) (M : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ n : ℕ, 0<n → n≤M → ¬ IsPeriodicPt (fun x => G (t,x)) n c := by
  have hOne (n : ℕ) (hn : 0<n) :
      ∀ᶠ t in 𝓝 (0:ℝ), ¬ IsPeriodicPt (fun x => G (t,x)) n c := by
    obtain ⟨hA,hEq⟩ := time_family_critical_iterate_analyticAt hBase hAnalytic n
    have hMem : ((fun x => G (0,x))^[n]) c ∈ ({c} : Set ℝ)ᶜ := hEq ▸ hAperiodic n hn
    exact hA.continuousAt.tendsto.eventually
      (isClosed_singleton.isOpen_compl.mem_nhds hMem)
  have hAll : ∀ᶠ t in 𝓝 (0:ℝ), ∀ n ∈ Finset.Icc 1 M,
      ¬ IsPeriodicPt (fun x => G (t,x)) n c :=
    (Finset.eventually_all _).2 fun n hn => hOne n (Finset.mem_Icc.mp hn).1
  exact hAll.mono fun _ h n hn hM => h n (Finset.mem_Icc.mpr ⟨hn,hM⟩)

theorem AnalyticQuadraticConjugateData.eventually_no_short_critical_returns
    {F v b : ℝ→ℝ} {a : ℝ} {Φ : ℝ→ℝ→ℝ}
    (D : AnalyticQuadraticConjugateData F v b Φ)
    (O : FeigenbaumCantorOrbitData F a (realFeigenbaumCantor F a)) (ha : a<1) (M : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ n : ℕ, 0<n → n≤M →
      ¬ IsPeriodicPt (oddQuadraticConjugate F v Φ t) n 0 := by
  obtain ⟨U,_,hU,hAu,_⟩ := D.open_chart
  have hI (n : ℕ) : (F^[n]) 0 ∈ Icc (-1:ℝ) 1 := by
    rw [← O.tip_iterate_agrees n]
    have h := O.within (((O.orbit : realFeigenbaumCantor F a → realFeigenbaumCantor F a)^[n])
      ⟨0,O.zero_mem⟩).property
    exact ⟨by linarith only [h.1,ha],h.2⟩
  exact time_family_eventually_excludes_short_critical_returns
    (fun n => (D.jet _ (hI n)).value)
    (fun n => hAu _ (hU ⟨rfl,hI n⟩)) (fun _ hn => O.raw_tip_ne_return hn) M

#print axioms time_family_critical_iterate_analyticAt
#print axioms AnalyticQuadraticConjugateData.eventually_no_short_critical_returns
end
end FeigenbaumTangency
