import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTerminalStageBaseWidth

namespace AutonomousStrange.BaseProjective

open Set Filter SeparatedExcursions
open scoped BigOperators Topology
noncomputable section

/-- Geometric data for a literal moving critical region. The
chart, endpoint equations and lift placement are retained so the
same structure can serve as a parent at the next return. -/
structure MovingCriticalData (b α : ℝ) (hb : 0 < b) (U : Set ℝ)
    (region : ℝ→Set UnitAddCircle) (m : ℕ) (W : ℝ) where
  arcs : MovingArcs U W (initialVelocityMargin/2) 2
  region_eq : ∀ τ∈U, arcs.region τ=region τ
  open_region : ∀ τ∈U, IsOpen (region τ)
  right_continuous : ∀ τ∈U, ∀ i, ContinuousAt (arcs.right i) τ
  velocity : ∀ τ∈U, ∀ i, ∀ side : Bool,
    let e := if side then arcs.right i else arcs.left i
    ∃ d, HasDerivAt e d τ ∧
      |d-(-(BaseSine.slope (e τ:UnitAddCircle))⁻¹)| ≤ secondHigherVelocityError b
  fundamental_lift : ∀ τ∈U, ∀ i, Ioo (arcs.left i τ) (arcs.right i τ)⊆Icc (-1/4:ℝ) (3/4)
  phase_arc : ∀ τ∈U, ∀ i, ∀ u∈Ioo (arcs.left i τ) (arcs.right i τ),
    (u:UnitAddCircle)∈initialArc (initialBandRadius b) τ i
  chart : ∀ τ∈U, ∀ i, ∀ u∈closure (Ioo (arcs.left i τ) (arcs.right i τ)),
    ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α (scaleAnisotropy b hb) id (fun _ => τ) x m u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α (scaleAnisotropy b hb) id (fun _ => τ) y m u) 0 < 1/4
  roots : ∀ τ∈U, ∀ i,
    secondOrientedUpper b α (scaleAnisotropy b hb) τ m i (arcs.left i τ)=0 ∧
    secondOrientedLower b α (scaleAnisotropy b hb) τ m i (arcs.right i τ)=0

theorem MovingCriticalData.cover {b α : ℝ} {hb : 0 < b} {U : Set ℝ}
    {region : ℝ→Set UnitAddCircle} {m : ℕ} {W : ℝ}
    (old : MovingCriticalData b α hb U region m W) {τ : ℝ} (hτ : τ∈U) :
    region τ=⋃ i, ((↑) : ℝ→UnitAddCircle) '' Ioo (old.arcs.left i τ) (old.arcs.right i τ) := by
  rw [←old.region_eq τ hτ]
  unfold MovingArcs.region
  congr 1
  funext i
  exact (old.arcs.endpoints τ hτ i).2

set_option maxRecDepth 4096 in
/-- Any verified terminal stage upgrades actual moving critical
data to the actual child data. It also supplies the closed-parent
excursion obstruction needed when that parent is appended later. -/
theorem MovingCriticalData.child_step {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b) {U : Set ℝ} (hU : IsOpen U)
    (hwin : U⊆initialTwistWindow) (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2)
    {level : ℝ→ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {previous parent : ℝ→Set UnitAddCircle} {split next : ℕ} (hsp : 0 < split) (hn : split < next)
    {W : ℝ} (old : MovingCriticalData b α hb₀ U parent split W)
    (hstage : ∀ τ∈U, TerminalOverlapStage b (α,scaleAnisotropy b hb₀,τ) (level τ)
      size horizon (previous τ) (parent τ) split next)
    (hmix : ∀ τ∈U, ∃ h : ℕ, ∃ ε>0,
      mixedSeedGap (closure (parent τ)) (firstCritical b τ) (α:UnitAddCircle) h split ε)
    (hratio : (∑ i, ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)) ≤ 1/30)
    (htail : 60*(∑ i, (size i+2)) ≤ next) :
    let p (τ : ℝ) : Parameter := (α,scaleAnisotropy b hb₀,τ)
    let child (τ : ℝ) := interior (Prod.fst '' criticalOverlap b (p τ) (parent τ) next)
    ∃ new : MovingCriticalData b α hb₀ U child next ((8/Real.pi)*(b⁻¹)^(next/2)),
      (∀ τ∈U, ∀ i, Icc (new.arcs.left i τ) (new.arcs.right i τ)⊆
        Ioo (old.arcs.left i τ) (old.arcs.right i τ)) ∧
      ∀ τ∈U, Prod.fst '' criticalOverlap b (p τ) (closure (parent τ)) next ⊆ closure (child τ) := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let p (τ : ℝ) : Parameter := (α,a,τ)
  let raw (τ : ℝ) := Prod.fst '' criticalOverlap b (p τ) (parent τ) next
  let child (τ : ℝ) := interior (raw τ)
  let S (i : InitialArcLabel) (τ : ℝ) := Ioo (old.arcs.left i τ) (old.arcs.right i τ)
  let lift (i : InitialArcLabel) (τ : ℝ) := S i τ ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' child τ
  let low (i : InitialArcLabel) (τ : ℝ) := sInf (lift i τ)
  let high (i : InitialArcLabel) (τ : ℝ) := sSup (lift i τ)
  let e (i : InitialArcLabel) (right : Bool) (τ : ℝ) := if right then high i τ else low i τ
  have hn₀ : 0 < next := hsp.trans hn
  have hJ (τ : ℝ) (hτ : τ∈U) (i : InitialArcLabel) (u : ℝ) (hu : u∈S i τ) :
      (u:UnitAddCircle)∈parent τ := by
    rw [old.cover hτ]
    exact mem_iUnion.mpr ⟨i,u,hu,rfl⟩
  have hShortEnds (τ : ℝ) (hτ : τ∈U) (i : InitialArcLabel) : if i.2=true then
      firstStripUpperDiff b α a id (fun _ => τ) split (old.arcs.left i τ)=0 ∧
      firstStripLowerDiff b α a id (fun _ => τ) split (old.arcs.right i τ)=0
      else firstStripLowerDiff b α a id (fun _ => τ) split (old.arcs.left i τ)=0 ∧
      firstStripUpperDiff b α a id (fun _ => τ) split (old.arcs.right i τ)=0 := by
    have h := old.roots τ hτ i
    by_cases hi : i.2=true
    · simpa only [if_pos hi,secondOrientedUpper,secondOrientedLower,a] using h
    · simpa only [if_neg hi,secondOrientedUpper,secondOrientedLower,neg_eq_zero,a] using h
  have hGeom (τ : ℝ) (hτ : τ∈U) (i : InitialArcLabel) :
      low i τ∈S i τ ∧ high i τ∈S i τ ∧ low i τ < high i τ ∧
      S i τ ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' raw τ=Icc (low i τ) (high i τ) ∧
      lift i τ=Ioo (low i τ) (high i τ) ∧
      secondOrientedUpper b α a τ next i (low i τ)=0 ∧
      secondOrientedLower b α a τ next i (high i τ)=0 := by
    obtain ⟨h,ε,hε,hM⟩ := hmix τ hτ
    have hlt := (old.arcs.endpoints τ hτ i).1
    have hcl : closure (S i τ)=Icc (old.arcs.left i τ) (old.arcs.right i τ) := closure_Ioo hlt.ne
    obtain ⟨l,uR,hl,huR,hlr,hraw,hopen,hgl,hfr⟩ := TerminalOverlapStage.interval_step b α τ hb (hwin hτ)
      (old.open_region τ hτ) hsp hn hratio i hlt (hJ τ hτ i) (old.phase_arc τ hτ i)
      hε hM (hstage τ hτ) (fun u hu => old.chart τ hτ i u (hcl.symm ▸ hu)) (hShortEnds τ hτ i)
    change lift i τ=Ioo l uR at hopen
    have hlow : low i τ=l := by unfold low; rw [hopen,csInf_Ioo hlr]
    have hhigh : high i τ=uR := by unfold high; rw [hopen,csSup_Ioo hlr]
    rw [hlow,hhigh]
    exact ⟨hl,huR,hlr,hraw,hopen,hgl,hfr⟩
  have hVelocity (τ : ℝ) (hτ : τ∈U) (i : InitialArcLabel) (right : Bool) :
      ∃ d, HasDerivAt (e i right) d τ ∧
      |d-(-(BaseSine.slope (e i right τ:UnitAddCircle))⁻¹)| ≤ secondHigherVelocityError b := by
    let seed := firstHigherEndpointSeeds b i right
    let F := firstStripDifferencePair α a seed.1 seed.2 next
    obtain ⟨hx,hy⟩ := firstHigherEndpointSeeds_mem b hb i right
    have hroot (t : ℝ) (ht : t∈U) : e i right t∈S i t ∧ F (t,e i right t)=0 := by
      obtain ⟨hl,hr,_,_,_,hgl,hfr⟩ := hGeom t ht i
      cases hi : i.2 <;> cases right <;>
        simp only [e,F,hi,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,
          seed,firstHigherEndpointSeeds,firstStripDifferencePair,secondOrientedUpper,secondOrientedLower,
          neg_eq_zero] at hgl hfr ⊢
      · exact ⟨hl,hgl⟩
      · exact ⟨hr,hfr⟩
      · exact ⟨hl,hgl⟩
      · exact ⟨hr,hfr⟩
    have hunique (t : ℝ) (ht : t∈U) (u : ℝ) (hu : u∈S i t) (v : ℝ) (hv : v∈S i t)
        (huz : F (t,u)=0) (hvz : F (t,v)=0) : u=v := by
      have hExpand := TerminalOverlapStage.oriented_expand b α t hb (hwin ht) hsp hn hratio i
        (show Convex ℝ (S i t) from convex_Ioo _ _) (hJ t ht i) (old.phase_arc t ht i)
        hx hy (hstage t ht) (old.chart t ht i)
      change firstStripGraphDifference α a id (fun _ => t) seed.1 seed.2 next u=0 at huz
      change firstStripGraphDifference α a id (fun _ => t) seed.1 seed.2 next v=0 at hvz
      rcases lt_trichotomy u v with h | h | h
      · have h' := hExpand u hu v hv h.le
        rw [huz,hvz,sub_self] at h'
        exact ((mul_pos (by positivity : 0 < Real.pi/4) (sub_pos.mpr h)).not_ge h').elim
      · exact h
      · have h' := hExpand v hv u hu h.le
        rw [huz,hvz,sub_self] at h'
        exact ((mul_pos (by positivity : 0 < Real.pi/4) (sub_pos.mpr h)).not_ge h').elim
    let u := e i right τ
    have hu : u∈S i τ := (hroot τ hτ).1
    obtain ⟨hf,hB⟩ := TerminalOverlapStage.curves_chart_on_closure b α τ hb hsp hn.le (hJ τ hτ i)
      (hstage τ hτ) (old.chart τ hτ i) u (subset_closure hu) seed.1 hx seed.2 hy
    obtain ⟨v,hv,hvBound⟩ := TerminalOverlapStage.directional_difference b α hb hb₀
      (hasDerivAt_id u) (hasDerivAt_const u τ) hn₀ hratio hx hy (hstage τ hτ) (hJ τ hτ i u hu) hf hB
    obtain ⟨c,hc',hcBound⟩ := TerminalOverlapStage.directional_difference b α hb hb₀
      (hasDerivAt_const τ u) (hasDerivAt_id τ) hn₀ hratio hx hy (hstage τ hτ) (hJ τ hτ i u hu) hf hB
    simp only [id_eq,mul_one,add_zero,stripKickBound,abs_one,abs_zero] at hvBound
    simp only [id_eq,mul_zero,zero_add,stripKickBound,abs_one,abs_zero,mul_one,mul_zero] at hcBound
    have hcv : HasDerivAt (fun t => F (t,u)) c τ := by
      simpa only [F,firstStripDifferencePair,firstStripGraphDifference,firstForwardStripCurve,
        firstBackwardStripCurve,forwardCurveFiber,backwardCurveFiber,id_eq] using hc'
    have hvv : HasDerivAt (fun s => F (τ,s)) v u := hv
    have hvSigned := sine_phase_slope_signed b τ u v hb (hwin hτ) i (old.phase_arc τ hτ i u hu) hvBound
    have hvAbs : Real.pi/4≤|v| := by
      by_cases hi : i.2=true
      · exact (by simpa only [if_pos hi] using hvSigned : Real.pi/4≤v).trans (le_abs_self v)
      · have h : v≤ -Real.pi/4 := by simpa only [if_neg hi] using hvSigned
        exact (by linarith only [h] : Real.pi/4 ≤ -v).trans (neg_le_abs _)
    have hv₀ : v≠0 := by intro hz; rw [hz,abs_zero] at hvAbs; linarith only [hvAbs,Real.pi_pos]
    have hSmooth := stripDifferencePair_contDiffAt_of_chart α τ u a next seed.1 seed.2 hf hB
    obtain ⟨w,hw,_⟩ := old.arcs.derivative τ hτ i
    have hDeriv := moving_parent_root_hasDerivAt hU hτ hw.continuousAt (old.right_continuous τ hτ i)
      hroot hunique (hSmooth.of_le (by decide)) hcv hvv hv₀
    have hCrit : (u:UnitAddCircle)∈firstCritical b τ := by
      rw [firstCritical_four_arcs b τ hb (hwin hτ)]
      exact mem_iUnion.mpr ⟨i,old.phase_arc τ hτ i u hu⟩
    exact ⟨-c/v,hDeriv,implicit_sine_velocity_close b τ hb (hwin hτ) hCrit hvAbs hcBound hvBound⟩
  let piece (τ : ℝ) (i : InitialArcLabel) := ((↑) : ℝ→UnitAddCircle) '' lift i τ
  have hIn (τ : ℝ) (hτ : τ∈U) (i : InitialArcLabel) : Icc (low i τ) (high i τ)⊆S i τ := by
    obtain ⟨hl,hr,_,_,_,_,_⟩ := hGeom τ hτ i
    exact fun _ hu => ⟨hl.1.trans_le hu.1,hu.2.trans_lt hr.2⟩
  let arcs := movingArcs_of_sine_endpoints b hb hwin hErr piece low high
    (fun τ hτ i => by
      obtain ⟨_,_,hlt,_,hLift,_,_⟩ := hGeom τ hτ i
      exact ⟨hlt,by unfold piece; rw [hLift]⟩)
    (fun τ hτ i => old.fundamental_lift τ hτ i (hGeom τ hτ i).1)
    (fun τ hτ i x hx y hy => by
      obtain ⟨u,hu,rfl⟩ := hx
      obtain ⟨v,hv,rfl⟩ := hy
      obtain ⟨hF,hB⟩ := TerminalOverlapStage.strip_widths b α τ hb hratio htail hn₀ (hstage τ hτ)
      exact TerminalOverlapStage.base_width_on_lift b α τ hb (hwin hτ) hsp hn hratio i
        (show Convex ℝ (S i τ) from convex_Ioo _ _) (hJ τ hτ i) (old.phase_arc τ hτ i)
        (hstage τ hτ) hF hB (old.chart τ hτ i) u hu.1 v hv.1 (interior_subset hu.2) (interior_subset hv.2))
    (fun τ hτ i => old.phase_arc τ hτ i _ (hGeom τ hτ i).1)
    (fun τ hτ i => hVelocity τ hτ i false)
  have hRegion (τ : ℝ) (hτ : τ∈U) : arcs.region τ=child τ := by
    change (⋃ i,piece τ i)=child τ
    ext θ
    constructor
    · intro hθ
      obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hθ
      exact hu.2
    · intro hθ
      have hP : θ∈parent τ := by
        obtain ⟨z,hz,rfl⟩ := interior_subset hθ
        exact criticalOverlap_phase_mem b (p τ) _ next hz
      rw [old.cover hτ] at hP
      obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hP
      exact mem_iUnion.mpr ⟨i,u,⟨hu,hθ⟩,rfl⟩
  let new : MovingCriticalData b α hb₀ U child next ((8/Real.pi)*(b⁻¹)^(next/2)) := {
    arcs := arcs
    region_eq := hRegion
    open_region := fun _ _ => isOpen_interior
    right_continuous := fun τ hτ i => (hVelocity τ hτ i true).choose_spec.1.continuousAt
    velocity := fun τ hτ i side => by
      cases side
      · exact hVelocity τ hτ i false
      · exact hVelocity τ hτ i true
    fundamental_lift := fun τ hτ i => Ioo_subset_Icc_self.trans ((hIn τ hτ i).trans (old.fundamental_lift τ hτ i))
    phase_arc := fun τ hτ i u hu => old.phase_arc τ hτ i u (hIn τ hτ i (Ioo_subset_Icc_self hu))
    chart := fun τ hτ i u hu => TerminalOverlapStage.curves_chart_on_closure b α τ hb hsp hn.le
      (hJ τ hτ i) (hstage τ hτ) (old.chart τ hτ i) u
      (closure_mono (Ioo_subset_Icc_self.trans (hIn τ hτ i)) hu)
    roots := fun τ hτ i => ⟨(hGeom τ hτ i).2.2.2.2.2.1,(hGeom τ hτ i).2.2.2.2.2.2⟩
  }
  refine ⟨new,hIn,?_⟩
  intro τ hτ
  have hcover : parent τ⊆⋃ i, ((↑) : ℝ→UnitAddCircle) '' S i τ := (old.cover hτ).subset
  obtain ⟨h,ε,hε,hM⟩ := hmix τ hτ
  exact (TerminalOverlapStage.closed_parent_projection b α τ hb hsp hn
    (fun i => old.arcs.left i τ) (fun i => old.arcs.right i τ)
    (fun i => (old.arcs.endpoints τ hτ i).1) hcover (hJ τ hτ) hε hM
    (hstage τ hτ) (old.chart τ hτ) (hShortEnds τ hτ)).trans
    (raw_projection_subset_closure_of_lifts b (p τ) (parent τ) next _ _ hcover
      (fun i => ⟨low i τ,high i τ,(hGeom τ hτ i).2.2.1,(hGeom τ hτ i).2.2.2.1,
        (hGeom τ hτ i).2.2.2.2.1⟩))

#print axioms MovingCriticalData.cover
#print axioms MovingCriticalData.child_step

end
end AutonomousStrange.BaseProjective
