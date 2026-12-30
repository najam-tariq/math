import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFullFiberLimit

namespace AutonomousStrange.BaseProjective

open Set Filter Function
open scoped Topology
noncomputable section

set_option maxHeartbeats 900000 in
/-- Every old mark has the same set, return length, and positive
separation buffer at every later cell along a compatible path. -/
theorem ScheduledLayer.path_mark_persists {b α σ : ℝ} {hb : 0<b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hNext : ∀ j, ((X.run P j).interval (path j)).state.IsChild
      ((X.run P (j+1)).interval (path (j+1))).state)
    (j : ℕ) (i : Fin (3+j+1)) (k : ℕ) (hjk : j ≤ k) :
    let D (j : ℕ) := ((X.run P j).interval (path j)).state
    ∃ v : Fin (3+k+1), (D k).level τ v=(D j).level τ i ∧
      (D k).size v=(D j).size i ∧ (D k).margin v=(D j).margin i := by
  dsimp only
  let D (j : ℕ) := ((X.run P j).interval (path j)).state
  induction k, hjk using Nat.le_induction with
  | base => exact ⟨i,rfl,rfl,rfl⟩
  | succ k _ ih =>
    obtain ⟨v,hv₁,hv₂,hv₃⟩ := ih
    have hh : (D k).IsChild (D (k+1)) := hNext k
    refine ⟨v.castSucc,?_,?_,?_⟩
    · change (D (k+1)).level τ v.castSucc=(D j).level τ i
      rw [hh.level_eq,Fin.snoc_castSucc]
      exact hv₁
    · change (D (k+1)).size v.castSucc=(D j).size i
      rw [hh.size_eq,Fin.snoc_castSucc]
      exact hv₂
    · change (D (k+1)).margin v.castSucc=(D j).margin i
      rw [hh.margin_eq,Fin.snoc_castSucc]
      exact hv₃

theorem ScheduledLayer.pathBandMidpoint_mem_current {b α σ : ℝ} {hb : 0<b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (j : ℕ) (hτ : τ∈((X.run P j).interval (path j)).carrier) :
    (X.pathBandMidpoint P path τ j:UnitAddCircle)∈((X.run P j).interval (path j)).state.current τ := by
  let D := ((X.run P j).interval (path j)).state
  let i : InitialArcLabel := (false,false)
  let l := D.history.motion.arcs.left i τ
  let r := D.history.motion.arcs.right i τ
  let u := (l+r)/2
  have hlr : l<r := (D.history.motion.arcs.endpoints τ hτ i).1
  have hu : u∈Ioo l r := by dsimp [u]; constructor <;> linarith
  change (u:UnitAddCircle)∈D.current τ
  rw [D.history.motion.cover hτ]
  exact mem_iUnion.mpr ⟨i,u,hu,rfl⟩

set_option maxHeartbeats 1000000 in
/-- The positive distances from every fixed historical mark
survive along any converging subsequence of the band centers. -/
theorem ScheduledLayer.path_band_limit_margin {b α σ : ℝ} {hb : 0<b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier)
    (hNext : ∀ j, ((X.run P j).interval (path j)).state.IsChild
      ((X.run P (j+1)).interval (path (j+1))).state)
    {ζ : UnitAddCircle} {s : ℕ→ℕ} (hs : StrictMono s)
    (hLim : Tendsto (X.pathBandCenter P path τ ∘ s) atTop (𝓝 ζ)) :
    let D (j : ℕ) := ((X.run P j).interval (path j)).state
    ∀ j (i : Fin (3+j+1)) (k : ℤ), k∈Icc (1-((D j).size i:ℤ)) (((D j).size i:ℤ)+1) →
      ∀ y∈(D j).level τ i, (D j).margin i ≤ dist (y+k • (α:UnitAddCircle)) ζ := by
  dsimp only
  let D (j : ℕ) := ((X.run P j).interval (path j)).state
  intro j i k hk y hy
  have hDist := (tendsto_const_nhds (x := y+k • (α:UnitAddCircle))).dist hLim
  apply ge_of_tendsto hDist
  filter_upwards [(tendsto_atTop.1 hs.tendsto_atTop) j] with v hv
  obtain ⟨i',hL,hS,hM⟩ := X.path_mark_persists P path hNext j i (s v) hv
  have hx := (D (s v)).history.current_subset (hPath (s v))
    (X.pathBandMidpoint_mem_current P path (s v) (hPath (s v)))
  have hk' : k∈Icc (1-((D (s v)).size i':ℤ)) (((D (s v)).size i':ℤ)+1) := by rw [hS]; exact hk
  have hy' : y∈(D (s v)).level τ i' := by rw [hL]; exact hy
  have h := ((D (s v)).seed_gap τ (hPath (s v)) i' k hk' _ hx y hy').1.le
  rw [hM] at h
  change (D j).margin i ≤ dist (y+k • (α:UnitAddCircle))
    (X.pathBandCenter P path τ (s v))
  change (D j).margin i ≤ dist (y+k • (α:UnitAddCircle))
    ((X.pathBandMidpoint P path τ (s v):UnitAddCircle)+((D (s v)).next+1) • (α:UnitAddCircle))
  simpa only [natCast_zsmul,Int.natCast_add,Int.cast_ofNat] using h

set_option maxHeartbeats 850000 in
/-- The limiting band phase avoids the initial critical region.
After one step it avoids each mark for that mark's complete lead
window. This needs only the forward half of the mixed gap. -/
theorem ScheduledLayer.path_band_limit_clearance {b α σ : ℝ} {hb : 0<b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier)
    (hNext : ∀ j, ((X.run P j).interval (path j)).state.IsChild
      ((X.run P (j+1)).interval (path (j+1))).state)
    {ζ : UnitAddCircle} {s : ℕ→ℕ} (hs : StrictMono s)
    (hLim : Tendsto (X.pathBandCenter P path τ ∘ s) atTop (𝓝 ζ)) :
    let D (j : ℕ) := ((X.run P j).interval (path j)).state
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    ζ∉firstCritical b τ ∧
    ∀ j (i : Fin (3+j+1)) (d : ℕ), d<(D j).size i-1 →
      phaseOrbit p (ζ+(α:UnitAddCircle)) d∉(D j).level τ i := by
  dsimp only
  let D (j : ℕ) := ((X.run P j).interval (path j)).state
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  let ω := (α:UnitAddCircle)
  have h := X.path_band_limit_margin P path hPath hNext hs hLim
  constructor
  · intro hζ
    let S := ((D 0).history.stage τ (hPath 0)).scheme
    have hL : (D 0).level τ 0=firstCritical b τ := S.initial
    have hPos : 0<(D 0).size 0 := S.size_pos 0
    have hk : (0:ℤ)∈Icc (1-((D 0).size 0:ℤ)) (((D 0).size 0:ℤ)+1) := by
      constructor <;> omega
    have hdist := h 0 0 0 hk ζ (by rwa [hL])
    change (D 0).margin 0 ≤ dist (ζ+(0:ℤ) • ω) ζ at hdist
    have h0 : (D 0).margin 0≤0 := by simpa only [zero_zsmul,add_zero,dist_self] using hdist
    exact ((D 0).margin_pos 0).not_ge h0
  · intro j i d hd hy
    change d < (D j).size i-1 at hd
    let y := phaseOrbit p (ζ+ω) d
    let k : ℤ := -((d:ℤ)+1)
    have hk : k∈Icc (1-((D j).size i:ℤ)) (((D j).size i:ℤ)+1) := by
      dsimp [k]
      constructor <;> omega
    have hdist := h j i k hk y hy
    have he : y+k • ω=ζ := by
      dsimp only [y,k,phaseOrbit,p,Prod.fst]
      rw [neg_zsmul,add_zsmul,natCast_zsmul,one_zsmul]
      abel
    change (D j).margin i ≤ dist (y+k • ω) ζ at hdist
    rw [he,dist_self] at hdist
    exact ((D j).margin_pos i).not_ge hdist

#print axioms ScheduledLayer.path_mark_persists
#print axioms ScheduledLayer.pathBandMidpoint_mem_current
#print axioms ScheduledLayer.path_band_limit_margin
#print axioms ScheduledLayer.path_band_limit_clearance

end
end AutonomousStrange.BaseProjective
