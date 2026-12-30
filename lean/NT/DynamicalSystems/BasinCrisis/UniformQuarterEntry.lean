import NT.DynamicalSystems.BasinCrisis.ReferencePlaqueAccessibility

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology BasinCrisis

noncomputable section

/-- The two bounding orbits of an invariant interval give a
uniform entry time into any neighborhood of their common limit. -/
theorem uniform_interval_entry_of_endpoint_limits {f : ℝ→ℝ} {a b l u c : ℝ}
    (hMap : MapsTo f (Icc a b) (Icc a b)) (hMono : MonotoneOn f (Icc a b))
    (hl : l∈Icc a b) (hu : u∈Icc a b)
    (hLeft : Tendsto (fun n : ℕ => (f^[n]) l) atTop (𝓝 c))
    (hRight : Tendsto (fun n : ℕ => (f^[n]) u) atTop (𝓝 c))
    {e : ℝ} (he : 0<e) :
    ∃ N : ℕ, ∀ n≥N, ∀ x∈Icc l u, |(f^[n]) x-c|<e := by
  have hMon (n : ℕ) : MonotoneOn (f^[n]) (Icc a b) := by
    induction n with
    | zero => exact monotone_id.monotoneOn _
    | succ n ih => rw [iterate_succ']; exact hMono.comp ih (hMap.iterate n)
  have hL := (Metric.tendsto_nhds.1 hLeft) e he
  have hU := (Metric.tendsto_nhds.1 hRight) e he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hL.and hU)
  refine ⟨N,fun n hn x hx => ?_⟩
  have hx' : x∈Icc a b := ⟨hl.1.trans hx.1,hx.2.trans hu.2⟩
  have h₁ := hMon n hl hx' hx.1
  have h₂ := hMon n hx' hu hx.2
  have hN' := hN n hn
  rw [Real.dist_eq,abs_lt] at hN'
  exact abs_lt.mpr ⟨by linarith only [hN'.1.1,h₁],by
    have h := (abs_lt.mp (by simpa only [Real.dist_eq] using hN'.2 : |(f^[n]) u-c|<e)).2
    linarith only [h,h₂]⟩

set_option maxHeartbeats 1000000 in
theorem referenceQuarter_phase_uniform_entry {δ ν ρ β e : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1/8) (hρ : ρ∈Ioo (-(1/4:ℝ)) 0)
    (hFix : referenceAngleLift δ ν (1/4) ρ=ρ)
    (hβ : 0<β) (hβ' : β<1) (he : 0<e) :
    ∃ N : ℕ, ∀ n≥N, ∀ θ : Circle, β≤dist θ (ρ:Circle) →
      dist ((angle δ ν quarter)^[n] θ) (((1/2-ρ:ℝ)):Circle)<e := by
  let f := referenceAngleLift δ ν (1/4)
  have hMono := (referenceQuarter_lift_strictMono hδ.le hδ' ν).monotone
  have hFixRight : f (ρ+1)=ρ+1 := by
    have hh (x : ℝ) : referenceAngleLift δ ν (1/4) (x+1)=referenceAngleLift δ ν (1/4) x+1 := by
      unfold referenceAngleLift
      rw [show 2*π*(x+1)=2*π*x+2*π by ring,sin_add_two_pi,cos_add_two_pi]
      ring
    change referenceAngleLift δ ν (1/4) (ρ+1)=ρ+1
    rw [hh,hFix]
  have hMap : MapsTo f (Icc ρ (ρ+1)) (Icc ρ (ρ+1)) := fun _ hx =>
    ⟨hFix ▸ hMono hx.1,hFixRight ▸ hMono hx.2⟩
  have hl : ρ+β∈Ioo ρ (ρ+1) := ⟨by linarith only [hβ],by linarith only [hβ']⟩
  have hu : ρ+1-β∈Ioo ρ (ρ+1) := ⟨by linarith only [hβ'],by linarith only [hβ]⟩
  have hρ₀ : -1/4<ρ := by linarith only [hρ.1]
  obtain ⟨N,hN⟩ := uniform_interval_entry_of_endpoint_limits hMap (hMono.monotoneOn _)
    (Ioo_subset_Icc_self hl) (Ioo_subset_Icc_self hu)
    (referenceQuarter_lift_attracts hδ hδ' hρ₀ hρ.2 hFix hl)
    (referenceQuarter_lift_attracts hδ hδ' hρ₀ hρ.2 hFix hu) he
  refine ⟨N,fun n hn θ hDist => ?_⟩
  letI : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
  let J := AddCircle.equivIco (1:ℝ) ρ
  let y : ℝ := (J θ).val
  have hy : (y:Circle)=θ := J.symm_apply_apply θ
  have hy' : y∈Ico ρ (ρ+1) := (J θ).property
  have hQ (u v : ℝ) : dist (u:Circle) (v:Circle)≤|u-v| := by
    rw [dist_eq_norm,←AddCircle.coe_sub,←Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm
  have hPeriod : ((ρ+1:ℝ):Circle)=(ρ:Circle) := by
    rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  have hLow := hDist.trans (hy ▸ hQ y ρ)
  have hUp := hDist.trans (hy ▸ hPeriod ▸ hQ y (ρ+1))
  rw [abs_of_nonneg (sub_nonneg.mpr hy'.1)] at hLow
  rw [abs_of_nonpos (sub_nonpos.mpr hy'.2.le)] at hUp
  have hy'' : y∈Icc (ρ+β) (ρ+1-β) := ⟨by linarith only [hLow],by linarith only [hUp]⟩
  have hSemi : Semiconj (fun x : ℝ => (x:Circle)) f (angle δ ν quarter) :=
    fun x => referenceAngleLift_projects δ ν (1/4) x
  rw [←hy,←hSemi.iterate_right n y]
  exact (hQ _ _).trans_lt (hN n hn y hy'')

set_option maxHeartbeats 1400000 in
theorem reference_quarter_uniform_sheet_entry_at
    {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ≤1/8) (hεB : ε*B₀<1)
    (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀)
    (hμ : μ≤0) (hμρ : |μ|≤ρ) (k : ℕ)
    {rep z₀ β e : ℝ} (hRep : rep∈Ioo (-(1/4:ℝ)) 0)
    (hFix : referenceAngleLift δ ν (1/4) rep=rep)
    (hZ : ∀ z∈Icc (0:ℝ) highTop,
      Tendsto (fun n : ℕ => ((realHeight ε η μ quarter)^[n]) z) atTop (𝓝 z₀))
    (hβ : 0<β) (hβ' : β<1) (he : 0<e) :
    ∃ N : ℕ, ∀ n≥N, ∀ θ : Circle, ∀ z∈Icc (0:ℝ) highTop,
      β≤dist θ (rep:Circle) →
      dist (((reference k δ ν ε η μ)^[n]) (quarter,θ,z))
        (quarter,((1/2-rep:ℝ):Circle),z₀)<e := by
  let Θ := (((1/2-rep:ℝ)):Circle)
  let s : State := (quarter,Θ,z₀)
  let F := reference k δ ν ε η μ
  obtain ⟨Nθ,hNθ⟩ := referenceQuarter_phase_uniform_entry hδ hδ' hRep hFix hβ hβ' he
  let G := realHeight ε η μ quarter
  have hTop : (0:ℝ)≤highTop := by norm_num
  have hGmap : MapsTo G (Icc (0:ℝ) highTop) (Icc 0 highTop) := fun y hy =>
    (reference_precritical_band_forward (k:=k) (δ:=δ) (ν:=ν) P hμ hμρ
      (show (quarter,Θ,y)∈physicalWindow 0 highTop from hy))
  have hGMono : MonotoneOn G (Icc (0:ℝ) highTop) :=
    (height_strict_mono P.positive_step.le hεB hB₀ η μ quarter).monotoneOn.mono
      (Icc_subset_Icc (by norm_num) (by norm_num))
  obtain ⟨Nz,hNz⟩ := uniform_interval_entry_of_endpoint_limits hGmap hGMono
    ⟨le_rfl,hTop⟩ ⟨hTop,le_rfl⟩ (hZ 0 ⟨le_rfl,hTop⟩) (hZ highTop ⟨hTop,le_rfl⟩) he
  let N := max Nθ Nz
  have hEnter (n : ℕ) (hn : N≤n) (t : State) (ht : t.1=quarter)
      (hz : t.2.2∈Icc 0 highTop) (hPhase : β≤dist t.2.1 (rep:Circle)) :
      dist ((F^[n]) t) s<e := by
    have hOrbit (j : ℕ) : (F^[j]) t=
        (quarter,((angle δ ν quarter)^[j]) t.2.1,(G^[j]) t.2.2) := by
      induction j with
      | zero =>
        simp only [iterate_zero_apply]
        exact Prod.ext ht rfl
      | succ j ih =>
        rw [iterate_succ_apply',ih,iterate_succ_apply',iterate_succ_apply']
        exact Prod.ext (quarter_fixed k) rfl
    rw [hOrbit,Prod.dist_eq,Prod.dist_eq,dist_self,max_lt_iff,max_lt_iff]
    exact ⟨he,hNθ n ((le_max_left _ _).trans hn) _ hPhase,
      by simpa only [Real.dist_eq] using hNz n ((le_max_right _ _).trans hn) _ hz⟩
  exact ⟨N,fun n hn θ z hz hPhase => hEnter n hn _ rfl hz hPhase⟩

set_option maxHeartbeats 1400000 in
/-- One entry time for every qualifying length-two reference
plaque. This is stronger than just convergence at an
unspecified point on each individual plaque. -/
theorem reference_long_plaque_uniform_quarter_entry
    {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ≤1/8) (hν : δ/(8*π)≤ν) (hν' : ν<δ/(4*π))
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀)
    (hμ : μ≤0) (hμρ : |μ|≤ρ) (k : ℕ) (hk : 321≤k) :
    ∃ s∈openSlab 0 highTop, reference k δ ν ε η μ s=s ∧ ∀ e>0, ∃ N : ℕ,
      ∀ (a : ℝ) (θ : ℝ→Circle) (z : ℝ→ℝ),
        (∀ t∈Icc a (a+2), z t∈Icc 0 highTop) →
        (∀ x∈Icc a (a+2), ∀ y∈Icc a (a+2), dist (θ x) (θ y)≤(δ/320)*|x-y|) →
        ∃ u∈Ioo a (a+2), ∀ n≥N,
          dist (((reference k δ ν ε η μ)^[n]) ((u:Circle),θ u,z u)) s<e := by
  have hν₀ : 0<ν := (div_pos hδ (by positivity)).trans_le hν
  obtain ⟨rep,hRep,_,_,hFix,hOpp⟩ := quarter_repelling_phase hδ hν₀ hν'
  obtain ⟨z₀,hz₀,hFixZ,hZ⟩ := referenceQuarter_height_attracts P hεB hB₀ hμ hμρ
  let Θ := (((1/2-rep:ℝ)):Circle)
  let s : State := (quarter,Θ,z₀)
  let F := reference k δ ν ε η μ
  have hFixΘ : angle δ ν quarter Θ=Θ := by
    have h : referenceAngleLift δ ν (1/4) (1/2-rep)=1/2-rep := by
      have hSin : sin (2*π*(1/2-rep))=sin (2*π*rep) := by
        rw [show 2*π*(1/2-rep)=π-2*π*rep by ring,sin_pi_sub]
      unfold referenceAngleLift at hFix ⊢
      rw [hSin]
      have hCosTerm : sin (4*π*(1/4))=0 := by rw [show 4*π*(1/4)=π by ring,sin_pi]
      rw [hCosTerm,zero_mul,add_zero] at hFix ⊢
      linarith only [hFix]
    change angle δ ν ((1/4:ℝ):Circle) (((1/2-rep:ℝ)):Circle)=(((1/2-rep:ℝ)):Circle)
    rw [←referenceAngleLift_projects]
    exact congrArg (fun z : ℝ => (z:Circle)) h
  have hFixed : F s=s := Prod.ext (quarter_fixed k) (Prod.ext hFixΘ hFixZ)
  refine ⟨s,hz₀,hFixed,fun e he => ?_⟩
  let β := ν/4
  have hβ : 0<β := by dsimp [β]; positivity
  have hβ' : β<1 := by
    have h := (lt_div_iff₀ (by positivity : 0<4*π)).mp hν'
    dsimp [β]
    nlinarith only [h,hδ',mul_nonneg hν₀.le (sub_nonneg.mpr pi_gt_three.le)]
  obtain ⟨N,hUniform⟩ :=
    reference_quarter_uniform_sheet_entry_at P hδ hδ' hεB hB₀ hμ hμρ k hRep hFix hZ hβ hβ' he
  have hEnter (n : ℕ) (hn : N≤n) (t : State) (ht : t.1=quarter)
      (hz : t.2.2∈Icc 0 highTop) (hPhase : β≤dist t.2.1 (rep:Circle)) :
      dist ((F^[n]) t) s<e := by
    have hEq : t=(quarter,t.2.1,t.2.2) := Prod.ext ht rfl
    rw [hEq]
    exact hUniform n hn _ _ hz hPhase
  refine ⟨N+1,fun a θ z hz hSlope => ?_⟩
  obtain ⟨u,v,hu,hv,huQ,hvQ,hBranch⟩ :=
    reference_two_branch_phase_margin_at hδ hδ' hν hν' rep hOpp k hk a θ hSlope
  rcases hBranch with h|h
  · exact ⟨u,hu,fun n hn => hEnter n (by omega) _ huQ (hz u (Ioo_subset_Icc_self hu)) h⟩
  · refine ⟨v,hv,fun n hn => ?_⟩
    let y : State := ((v:Circle),θ v,z v)
    have hBase : (F y).1=quarter := hvQ
    have hHeight : (F y).2.2∈Icc 0 highTop :=
      reference_precritical_band_forward P hμ hμρ (hz v (Ioo_subset_Icc_self hv))
    have hPhase : β≤dist (F y).2.1 (rep:Circle) := by
      dsimp [β]
      change ν/2≤dist (F y).2.1 (rep:Circle) at h
      linarith only [h,hν₀]
    have h' := hEnter (n-1) (by omega) (F y) hBase hHeight hPhase
    rwa [←iterate_succ_apply,show (n-1).succ=n by omega] at h'

#print axioms uniform_interval_entry_of_endpoint_limits
#print axioms referenceQuarter_phase_uniform_entry
#print axioms reference_quarter_uniform_sheet_entry_at
#print axioms reference_long_plaque_uniform_quarter_entry

end
end BasinCrisis
