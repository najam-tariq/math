import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveScheduledBudget
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveMovingTerminalHistory
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveUniformScaleTransition

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/-- State on one retained parameter interval. Index zero of the
terminal history is the initial critical region. Each other mark
is the closure of an explicitly moving open region in the past.
The current parent is carried separately until it becomes a mark. -/
structure ScheduledMovingCell (b α : ℝ) (hb₀ : 0 < b) (c : ℝ)
    (A M L j N : ℕ) (U : Set ℝ) where
  level : ℝ→Fin (N+1)→Set UnitAddCircle
  size : Fin (N+1)→ℕ
  horizon : Fin (N+1)→ℕ
  past : Fin N→PastMovingLevel U (initialVelocityMargin/2)
  previous : ℝ→Set UnitAddCircle
  parent : ℝ→Set UnitAddCircle
  current : ℝ→Set UnitAddCircle
  split : ℕ
  next : ℕ
  history : MovingTerminalHistory b α hb₀ U level size horizon previous parent current split next
  top : MovingArcs U (secondBaseDiameter b split) (initialVelocityMargin/2) 2
  top_eq : ∀ τ∈U, top.region τ=parent τ
  window : U⊆initialTwistWindow
  increasing : split < next
  time : SquareScheduleReturn A j next
  initial_size : size 0=M
  initial_horizon : horizon 0=L
  past_size : ∀ i, size i.succ=(past i).size
  past_horizon : ∀ i, horizon i.succ=(past i).horizon
  past_region : ∀ τ∈U, ∀ i, level τ i.succ=closure ((past i).arcs.region τ)
  past_nest : ∀ τ∈U, ∀ i, current τ⊆(past i).arcs.region τ
  margin : Fin (N+1)→ℝ
  initial_margin : margin 0=1/(2*b)
  past_margin : ∀ i, margin i.succ=(past i).width/2
  margin_pos : ∀ i, 0 < margin i
  seed_gap : ∀ τ∈U, ∀ i, mixedSeedGap (parent τ) (level τ i) (α:UnitAddCircle) (size i) next (margin i)
  total : (∑ i, (size i+2)) ≤ 2*squareHorizon A j
  ratios : (∑ i, ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)) ≤ scheduledRatioBudget j
  nearby : ∀ i, 8*c*(b⁻¹)^(squareHorizon A j) ≤ (past i).width/8
  top_nearby : 8*c*(b⁻¹)^(squareHorizon A j) ≤ secondBaseDiameter b split/8
  initial_gap : ∀ τ∈U, ∀ k : ℕ, 0 < k → k ≤ L →
    ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ, 30/b < dist y (x+(k:ℤ) • (α:UnitAddCircle))
  past_gap : ∀ τ∈U, ∀ i, ∀ k : ℕ, 0 < k → k ≤ (past i).horizon →
    ∀ x∈(past i).arcs.region τ, ∀ y∈(past i).arcs.region τ,
      10*(past i).width < dist y (x+(k:ℤ) • (α:UnitAddCircle))
  top_gap : ∀ τ∈U, ∀ k : ℕ, 0 < k → k ≤ 2*scaleGapMultiplier j*next →
    ∀ x∈parent τ, ∀ y∈parent τ,
      10*secondBaseDiameter b split < dist y (x+(k:ℤ) • (α:UnitAddCircle))

/-- The successor is the stage of this parent and appends its mark
at the end of this particular history. -/
structure ScheduledMovingCell.IsChild {b α : ℝ} {hb₀ : 0 < b} {c : ℝ}
    {A M L j N : ℕ} {U V : Set ℝ}
    (D : ScheduledMovingCell b α hb₀ c A M L j N U)
    (E : ScheduledMovingCell b α hb₀ c A M L (j+1) (N+1) V) : Prop where
  parent_eq : E.parent=D.current
  previous_eq : E.previous=D.parent
  split_eq : E.split=D.next
  level_eq : ∀ τ, E.level τ=Fin.snoc (α := fun _ => Set UnitAddCircle) (D.level τ) (closure (D.parent τ))
  size_eq : E.size=Fin.snoc (α := fun _ => ℕ) D.size D.next
  horizon_eq : E.horizon=Fin.snoc (α := fun _ => ℕ) D.horizon (2*scaleGapMultiplier j*D.next)
  margin_eq : E.margin=Fin.snoc (α := fun _ => ℝ) D.margin (secondBaseDiameter b D.split/2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
/-- On one scheduled cell, first select nearby return labels from
the older moving components. Then use the same labelled partition
for self-separation. On every retained piece the chosen label
produces the actual next stage with all induction data intact. -/
theorem ScheduledMovingCell.refine (b α σ c : ℝ)
    (hb : 24 ≤ b) (hb₀ : 0 < b) (hσ : 0 < σ) (hc : 0 < c) (hc₈ : c ≤ 1/8)
    {A S M L j N : ℕ} (hA : 65536 ≤ A) (hSA : 4*S ≤ A) (hAb : (A:ℝ) ≤ b^S)
    (hbσ : 33/σ ≤ b) (hbη : 4608/(c*(initialVelocityMargin/2)) ≤ b)
    (hbpad : 2+1024/(initialVelocityMargin/2) ≤ b)
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2)
    (hα : (α:UnitAddCircle)∈BaseDiophantine.good σ)
    {l u : ℝ} (hd : c*(b⁻¹)^(2*squareHorizon A j) ≤ (u-l)/4)
    (D : ScheduledMovingCell b α hb₀ c A M L j N (Ioo l u)) :
    let U := Ioo l u
    ∃ (C : ℕ) (keep : Fin C→Bool) (left right : Fin C→ℝ),
      0 < C ∧
      (∀ a, Ioo (left a) (right a)⊆U ∧
        c*(b⁻¹)^(2*squareHorizon A (j+1)) ≤ (right a-left a)/4) ∧
      Pairwise (fun a k => Disjoint (Ioo (left a) (right a)) (Ioo (left k) (right k))) ∧
      volume (U \ ⋃ a, if keep a then Ioo (left a) (right a) else ∅) ≤
        dyadicStageLoss j*volume U ∧
      ∀ a, keep a=true →
        ∃ E : ScheduledMovingCell b α hb₀ c A M L (j+1) (N+1) (Ioo (left a) (right a)),
          D.IsChild E := by
  dsimp only
  let U := Ioo l u
  let η := initialVelocityMargin/2
  let ω := (α:UnitAddCircle)
  let p (τ : ℝ) : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let H := 2*scaleGapMultiplier j*D.next
  let e := 8*c*(b⁻¹)^(squareHorizon A j)
  let hist : Fin (N+1)→PastMovingLevel U η :=
    Fin.snoc (α := fun _ => PastMovingLevel U η) D.past ⟨D.next,H,secondBaseDiameter b D.split,D.top⟩
  have hHistLast : hist (Fin.last N) = ⟨D.next,H,secondBaseDiameter b D.split,D.top⟩ :=
    Fin.snoc_last _ _
  have hHistCast (i : Fin N) : hist i.castSucc = D.past i := Fin.snoc_castSucc _ _ _
  have hη : 0 < η := div_pos initialVelocityMargin_pos (by norm_num)
  have hN₂ : 2 ≤ D.next := by
    have hH := squareHorizon_base_le A j (by omega)
    have hN := (squareHorizon_return_lower A j hA).trans D.time.1
    omega
  have hH₀ : 2*D.next ≤ H := by
    have hK : 1 ≤ scaleGapMultiplier j := by
      unfold scaleGapMultiplier
      exact Nat.succ_le_of_lt (by positivity)
    exact Nat.mul_le_mul_right D.next (by omega)
  have hSum := scheduled_mark_budget hA D.time D.total
  have hRatio' := scheduledRatioBudget_add hN₂ D.ratios
  have hRatio : (∑ i, ((D.size i+2:ℕ):ℝ)/((D.horizon i+1:ℕ):ℝ)) +
      ((D.next+2:ℕ):ℝ)/((H+1:ℕ):ℝ) ≤ 1/30 :=
    hRatio'.trans (scheduledRatioBudget_le (j+1))
  have hSize : M+1+∑ i,((hist i).size+1) ≤ 2*squareHorizon A (j+1) := by
    have hC : M+2+(∑ i,((hist i).size+2)) =
        (∑ i, (D.size i+2))+(D.next+2) := by
      rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
      simp only [hist,Fin.snoc_castSucc,Fin.snoc_last,D.initial_size,D.past_size,add_assoc]
    have hC' : (∑ i,((hist i).size+1)) ≤ ∑ i,((hist i).size+2) :=
      Finset.sum_le_sum (fun _ _ => by omega)
    omega
  have hR : ((M+2:ℕ):ℝ)/((L+1:ℕ):ℝ)+
      ∑ i, (((hist i).size+2:ℕ):ℝ)/(((hist i).horizon+1:ℕ):ℝ) ≤ 1/30 := by
    rw [Fin.sum_univ_castSucc]
    rw [Fin.sum_univ_succ] at hRatio
    simpa only [hist,Fin.snoc_castSucc,Fin.snoc_last,D.initial_size,D.initial_horizon,
      D.past_size,D.past_horizon,add_assoc] using hRatio
  have he : ∀ i, e ≤ (hist i).width/8 := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [hist,Fin.snoc_last] using D.top_nearby
    | cast i => simpa only [hist,Fin.snoc_castSucc] using D.nearby i
  have he₀ : 0 < e := by dsimp [e]; positivity
  have hw (i : Fin (N+1)) : 0 < (hist i).width := by linarith only [he₀,he i]
  have heInit : e < 1/(4*b) :=
    uniform_mixed_radius_lt_initial b c hb hc₈
      ((by omega : 2 ≤ A).trans (squareHorizon_base_le A j (by omega)))
  have hRet (τ : ℝ) (hτ : τ∈U) (i : Fin (N+1)) (k : ℕ) (hk : 0 < k) (hki : k ≤ (hist i).horizon) :
      ∀ x∈(hist i).arcs.region τ, ∀ y∈(hist i).arcs.region τ,
        10*(hist i).width < dist y (x+(k:ℤ) • ω) := by
    cases i using Fin.lastCases with
    | last =>
      rw [hHistLast] at hki ⊢
      rw [D.top_eq τ hτ]
      exact D.top_gap τ hτ k hk hki
    | cast i =>
      rw [hHistCast] at hki ⊢
      exact D.past_gap τ hτ i k hk hki
  have hNest₀ (τ : ℝ) (hτ : τ∈U) : D.current τ⊆firstCritical b τ := by
    have h := (D.history.stage τ hτ).scheme
    have hh : D.level τ 0=firstCritical b τ := h.initial
    rw [←hh]
    exact (D.history.current_subset hτ).trans (h.terminalIn 0)
  have hNest (τ : ℝ) (hτ : τ∈U) (i : Fin (N+1)) : D.current τ⊆(hist i).arcs.region τ := by
    cases i using Fin.lastCases with
    | last =>
      rw [hHistLast]
      rw [D.top_eq τ hτ]
      exact D.history.current_subset hτ
    | cast i => rw [hHistCast]; exact D.past_nest τ hτ i
  let good (q : ℕ) (τ : ℝ) : Prop :=
    SquareScheduleReturn A (j+1) q ∧ D.next < q ∧
    mixedSeedGap (D.current τ) (firstCritical b τ) ω M q (1/(2*b)) ∧
    ∀ i, mixedSeedGap (D.current τ) ((hist i).arcs.region τ) ω (hist i).size q (hist i).width
  have hLabel (τ : ℝ) (hτ : τ∈U) :
      ∃ q : ℕ, ∀ u∈U, |u-τ| ≤ e → good q u := by
    obtain ⟨q,hq,_,hOld,hqGood⟩ := squareHorizon_mixed_choices_of_moving_history A (j+1) hA b hb
      (convex_Ioo _ _) D.window e ω M L hist D.current hSize hR hw heInit he
      D.initial_gap hRet hNest₀ hNest τ hτ
    have hlt : D.next < q := by simpa only [hist,Fin.snoc_last] using hOld (Fin.last N)
    exact ⟨q,fun u hu hnear => ⟨hq,hlt,hqGood u hu hnear⟩⟩
  let v := (l+u)/2
  let d := (u-l)/4
  have hL : v-2*d=l := by dsimp [v,d]; ring
  have hR' : v+2*d=u := by dsimp [v,d]; ring
  have hSub : Ioo (v-2*d) (v+2*d)⊆U := by rw [hL,hR']
  have hLabel' (τ : ℝ) (hτ : τ∈Ioo (v-2*d) (v+2*d)) :
      ∃ q : ℕ, ∀ w∈Ioo (v-2*d) (v+2*d), |w-τ| ≤ e → good q w := by
    simpa only [hL,hR'] using hLabel τ (hSub hτ)
  obtain ⟨C,keep,label,left,right,hC,hPiece,hPair,hGood,hLoss⟩ :=
    squareHorizon_relative_children (j := j) b σ c η D.history.motion.arcs hb hσ hc hη
      hA hSA hAb hbσ hbη hbpad hd (le_refl e) D.time.1 hSub hα good hLabel'
  rw [hL,hR'] at hPiece hLoss
  refine ⟨C,keep,left,right,hC,hPiece,hPair,hLoss,?_⟩
  intro a ha
  let V := Ioo (left a) (right a)
  let q := label a
  have hVU : V⊆U := (hPiece a).1
  have hvMid : ((left a+right a)/2)∈V := by
    have hh := (hPiece a).2
    have hp : 0 < c*(b⁻¹)^(2*squareHorizon A (j+1)) := by positivity
    change left a < (left a+right a)/2 ∧ (left a+right a)/2 < right a
    constructor <;> linarith only [hh,hp]
  have hq := (hGood a ha _ hvMid).1.1
  have hNQ := (hGood a ha _ hvMid).1.2.1
  have hqH : q ≤ squareHorizon A (j+2) :=
    Nat.le_of_succ_le (SquareScheduleReturn.succ_le_horizon hA hq)
  have hLast : 60*((∑ i, (D.size i+2))+(D.next+2)) ≤ q :=
    hSum.trans ((by omega : squareHorizon A (j+1) ≤ 32*squareHorizon A (j+1)).trans
      ((squareHorizon_return_lower A (j+1) hA).trans hq.1))
  have hCurrent (τ : ℝ) (hτ : τ∈V) (k : ℕ) (hk : 0 < k) (hkD : k ≤ squareHorizon A (j+2)) :
      ∀ x∈D.current τ, ∀ y∈D.current τ,
        10*secondBaseDiameter b D.next < dist y (x+(k:ℤ) • ω) := by
    rw [←D.history.motion.region_eq τ (hVU hτ)]
    exact (hGood a ha τ hτ).2 k hk hkD
  have hWindow (τ : ℝ) (hτ : τ∈V) (i : Fin (N+1)) :
      mixedSeedGap (D.current τ) (D.level τ i) ω (D.size i) q (D.margin i) := by
    obtain ⟨hInit,hHigher⟩ := (hGood a ha τ hτ).1.2.2
    cases i using Fin.cases with
    | zero =>
      have heq : D.level τ 0=firstCritical b τ := (D.history.stage τ (hVU hτ)).scheme.initial
      simpa only [heq,D.initial_size,D.initial_margin] using hInit
    | succ i =>
      have h := hHigher i.castSucc
      rw [hHistCast] at h
      have hp := hw i.castSucc
      rw [hHistCast] at hp
      rw [D.past_region τ (hVU hτ),D.past_size,D.past_margin]
      exact mixedSeedGap.closure_right hp h
  have hW := secondBaseDiameter_pos b hb₀ D.split
  have hTop (τ : ℝ) (hτ : τ∈V) :
      mixedSeedGap (D.current τ) (closure (D.parent τ)) ω D.next q (secondBaseDiameter b D.split/2) := by
    have h := (hGood a ha τ hτ).1.2.2.2 (Fin.last N)
    rw [hHistLast,D.top_eq τ (hVU hτ)] at h
    exact mixedSeedGap.closure_right hW h
  obtain ⟨history⟩ := D.history.advance b α hb hb₀ hVU isOpen_Ioo (hVU.trans D.window)
    hErr (by omega : 0 < D.next) D.increasing.le hNQ hH₀
    (fun τ hτ => D.top_gap τ (hVU hτ)) (fun τ hτ k hk hkq => hCurrent τ hτ k hk (hkq.trans hqH))
    (fun τ ht i => ⟨D.margin i,D.margin_pos i,hWindow τ ht i⟩)
    (fun τ ht => ⟨_,half_pos hW,hTop τ ht⟩) hRatio hLast
  let past' : Fin (N+1)→PastMovingLevel V η :=
    Fin.snoc (α := fun _ => PastMovingLevel V η)
      (fun i => ⟨(D.past i).size,(D.past i).horizon,(D.past i).width,(D.past i).arcs.restrictCell hVU⟩)
      ⟨D.next,H,secondBaseDiameter b D.split,D.top.restrictCell hVU⟩
  have hPastLast : past' (Fin.last N) = ⟨D.next,H,secondBaseDiameter b D.split,D.top.restrictCell hVU⟩ :=
    Fin.snoc_last _ _
  have hPastCast (i : Fin N) : past' i.castSucc =
      ⟨(D.past i).size,(D.past i).horizon,(D.past i).width,(D.past i).arcs.restrictCell hVU⟩ :=
    Fin.snoc_castSucc _ _ _
  let size' : Fin (N+1+1)→ℕ := Fin.snoc (α := fun _ => ℕ) D.size D.next
  let horizon' : Fin (N+1+1)→ℕ := Fin.snoc (α := fun _ => ℕ) D.horizon H
  let margin' : Fin (N+1+1)→ℝ := Fin.snoc (α := fun _ => ℝ) D.margin (secondBaseDiameter b D.split/2)
  let level' (τ : ℝ) : Fin (N+1+1)→Set UnitAddCircle :=
    Fin.snoc (α := fun _ => Set UnitAddCircle) (D.level τ) (closure (D.parent τ))
  let child (τ : ℝ) := interior (Prod.fst '' criticalOverlap b (p τ) (D.current τ) q)
  have hZero : (0 : Fin (N+1+1))=(0 : Fin (N+1)).castSucc := rfl
  have hLastIndex : (Fin.last N).succ=Fin.last (N+1) := rfl
  have hCast (i : Fin N) : i.castSucc.succ=i.succ.castSucc := rfl
  have hMarginPos (i : Fin (N+1+1)) : 0 < margin' i := by
    cases i using Fin.lastCases with
    | last => simpa only [margin',Fin.snoc_last] using half_pos hW
    | cast i => simpa only [margin',Fin.snoc_castSucc] using D.margin_pos i
  have hSeedGap (τ : ℝ) (hτ : τ∈V) (i : Fin (N+1+1)) :
      mixedSeedGap (D.current τ) (level' τ i) ω (size' i) q (margin' i) := by
    cases i using Fin.lastCases with
    | last => simpa only [margin',size',level',Fin.snoc_last] using hTop τ hτ
    | cast i => simpa only [margin',size',level',Fin.snoc_castSucc] using hWindow τ hτ i
  refine ⟨{
    level := level'
    size := size'
    horizon := horizon'
    past := past'
    previous := D.parent
    parent := D.current
    current := child
    split := D.next
    next := q
    history := history
    top := D.history.motion.arcs.restrictCell hVU
    top_eq := fun τ hτ => D.history.motion.region_eq τ (hVU hτ)
    window := hVU.trans D.window
    increasing := hNQ
    time := hq
    initial_size := by rw [hZero]; simpa only [size',Fin.snoc_castSucc] using D.initial_size
    initial_horizon := by rw [hZero]; simpa only [horizon',Fin.snoc_castSucc] using D.initial_horizon
    past_size := ?_
    past_horizon := ?_
    past_region := ?_
    past_nest := ?_
    margin := margin'
    initial_margin := by rw [hZero]; simpa only [margin',Fin.snoc_castSucc] using D.initial_margin
    past_margin := ?_
    margin_pos := hMarginPos
    seed_gap := hSeedGap
    total := ?_
    ratios := ?_
    nearby := ?_
    top_nearby := uniform_mixed_radius_le_width b c hb hc₈ (D.time.succ_le_horizon hA)
    initial_gap := fun τ hτ => D.initial_gap τ (hVU hτ)
    past_gap := ?_
    top_gap := fun τ hτ k hk hkQ => hCurrent τ hτ k hk (hkQ.trans hq.2)
  },?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => simp only [hLastIndex,size',past',Fin.snoc_last]
    | cast i => simpa only [hCast,size',past',Fin.snoc_castSucc] using D.past_size i
  · intro i
    cases i using Fin.lastCases with
    | last => simp only [hLastIndex,horizon',past',Fin.snoc_last]
    | cast i => simpa only [hCast,horizon',past',Fin.snoc_castSucc] using D.past_horizon i
  · intro τ hτ i
    cases i using Fin.lastCases with
    | last =>
      rw [hPastLast]
      simp only [hLastIndex,level',Fin.snoc_last]
      change closure (D.parent τ)=closure (D.top.region τ)
      rw [D.top_eq τ (hVU hτ)]
    | cast i =>
      rw [hPastCast]
      simpa only [hCast,level',Fin.snoc_castSucc] using D.past_region τ (hVU hτ) i
  · intro τ hτ i
    have hsub := history.current_subset hτ
    cases i using Fin.lastCases with
    | last =>
      rw [hPastLast]
      change child τ⊆D.top.region τ
      rw [D.top_eq τ (hVU hτ)]
      exact hsub.trans (D.history.current_subset (hVU hτ))
    | cast i =>
      rw [hPastCast]
      exact hsub.trans (D.past_nest τ (hVU hτ) i)
  · intro i
    cases i using Fin.lastCases with
    | last => simp only [hLastIndex,margin',past',Fin.snoc_last]
    | cast i => simpa only [hCast,margin',past',Fin.snoc_castSucc] using D.past_margin i
  · rw [Fin.sum_univ_castSucc]
    simp only [size',Fin.snoc_castSucc,Fin.snoc_last]
    omega
  · rw [Fin.sum_univ_castSucc]
    simpa only [size',horizon',Fin.snoc_castSucc,Fin.snoc_last] using hRatio'
  · intro i
    have hh := scheduledPersistence_anti b c hb hc.le (j := j) hA
    cases i using Fin.lastCases with
    | last => simpa only [past',Fin.snoc_last] using hh.trans D.top_nearby
    | cast i => simpa only [past',Fin.snoc_castSucc] using hh.trans (D.nearby i)
  · intro τ hτ i k hk hkD
    have h := hRet τ (hVU hτ) i k hk
    cases i using Fin.lastCases with
    | last =>
      rw [hPastLast] at hkD ⊢
      rw [hHistLast] at h
      exact h hkD
    | cast i =>
      rw [hPastCast] at hkD ⊢
      rw [hHistCast] at h
      exact h hkD
  · exact ⟨rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl⟩

#print axioms ScheduledMovingCell.refine

end
end AutonomousStrange.BaseProjective
