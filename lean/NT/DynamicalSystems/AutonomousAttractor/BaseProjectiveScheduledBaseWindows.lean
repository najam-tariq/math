import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSingleOrbitExponent
import Mathlib.Data.ENNReal.BigOperators

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/-- All translates of one critical region by integers between
`-(m+1)` and `m+1`. Preimages make the rotation invariance of the
measure of each translate available directly. -/
def twoSidedBaseWindow (I : Set UnitAddCircle) (ω : UnitAddCircle) (m : ℕ) :
    Set UnitAddCircle :=
  ⋃ k : Fin (2*m+3), (fun θ : UnitAddCircle => θ+((k.val:ℤ)-(m+1:ℕ)) • ω) ⁻¹' I

theorem twoSidedBaseWindow_measure_le (I : Set UnitAddCircle) (hI : MeasurableSet I)
    (ω : UnitAddCircle) (m : ℕ) :
    volume (twoSidedBaseWindow I ω m) ≤ (2*m+3:ℕ) * volume I := by
  unfold twoSidedBaseWindow
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  have hz (k : Fin (2*m+3)) : volume ((fun θ : UnitAddCircle =>
      θ+((k.val:ℤ)-(m+1:ℕ)) • ω) ⁻¹' I)=volume I :=
    (measurePreserving_add_right volume _).measure_preimage hI.nullMeasurableSet
  simp only [hz,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

set_option maxHeartbeats 500000 in
/-- Four components, each within distance W of its left anchor,
have combined circle measure at most 8W. -/
theorem MovingArcs.measure_region_le {U : Set ℝ} {W η speed : ℝ}
    (D : MovingArcs U W η speed) (hW : 0≤W) {τ : ℝ} (hτ : τ∈U) :
    volume (D.region τ) ≤ ENNReal.ofReal (8*W) := by
  have hBall (i : InitialArcLabel) : volume (D.piece τ i)≤ENNReal.ofReal (2*W) := by
    have hsub : D.piece τ i ⊆ Metric.closedBall (D.anchor i τ) W :=
      fun x hx => Metric.mem_closedBall.mpr (by rw [dist_comm]; exact D.anchor_dist_le hτ i hx)
    apply (measure_mono hsub).trans
    rw [AddCircle.volume_closedBall]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  unfold MovingArcs.region
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun i _ => hBall i).trans ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (by norm_num) hW)]
  simp only [Finset.sum_const,Finset.card_univ,InitialArcLabel,Fintype.card_prod,Fintype.card_bool]
  apply ENNReal.ofReal_le_ofReal
  rw [nsmul_eq_mul]
  norm_num <;> linarith

set_option maxHeartbeats 600000 in
/-- The next return window around a scheduled current region
is exponentially small in the current return, despite including
all shifts up to the next return. -/
theorem ScheduledLayer.path_base_window_bound {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier) (j : ℕ) :
    let D (j : ℕ) := ((X.run P j).interval (path j)).state
    volume (twoSidedBaseWindow ((D j).current τ) (α:UnitAddCircle) (D (j+1)).next) ≤
      ENNReal.ofReal (128*(b⁻¹)^((D j).next/4)) := by
  dsimp only
  let D (j : ℕ) := ((X.run P j).interval (path j)).state
  let H := squareHorizon A j
  let n := (D j).next
  let m := (D (j+1)).next
  let I := (D j).current τ
  have hτ := hPath j
  have hb₁ : 1≤b := by have := P.base; linarith
  have hA : 2≤A := by have := P.horizon; omega
  have hn : 32*H≤n := (squareHorizon_return_lower A j P.horizon).trans (D j).time.1
  have hH : 2≤H := hA.trans (squareHorizon_base_le A j hA)
  have hm : (m:ℝ)≤b^H := by
    have hm₁ : m ≤ squareHorizon A (j+2) := Nat.le_of_succ_le ((D (j+1)).time.succ_le_horizon P.horizon)
    exact (by exact_mod_cast hm₁ : (m:ℝ)≤(squareHorizon A (j+2):ℝ)).trans
      (squareHorizon_next_exclusion_power A j S b hb₁ hA P.exponent P.growth)
  have hFactor : ((2*m+3:ℕ):ℝ)≤5*b^H := by
    push_cast
    linarith only [hm,(one_le_pow₀ hb₁ : 1≤b^H)]
  have hI : MeasurableSet I := ((D j).history.motion.open_region τ hτ).measurableSet
  have hVol : volume I≤ENNReal.ofReal (8*secondBaseDiameter b n) := by
    change volume ((D j).current τ)≤_
    rw [←(D j).history.motion.region_eq τ hτ]
    exact (D j).history.motion.arcs.measure_region_le (secondBaseDiameter_pos b hb n).le hτ
  have hExp : b^H*(b⁻¹)^(n/2)≤(b⁻¹)^(n/4) := by
    have hp : H+n/4≤n/2 := by omega
    calc
      _ ≤ b^H*(b⁻¹)^(H+n/4) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hb₁) hp) (by positivity)
      _ = _ := by
        rw [pow_add,←mul_assoc,←mul_pow,mul_inv_cancel₀ hb.ne',one_pow,one_mul]
  have hπ : 320/Real.pi≤(128:ℝ) := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith only [Real.pi_gt_three]
  change volume (twoSidedBaseWindow I (α:UnitAddCircle) m)≤_
  calc
    _ ≤ (2*m+3:ℕ)*volume I := twoSidedBaseWindow_measure_le I hI _ m
    _ ≤ (2*m+3:ℕ)*ENNReal.ofReal (8*secondBaseDiameter b n) := mul_le_mul_left' hVol _
    _ = ENNReal.ofReal (((2*m+3:ℕ):ℝ)*(8*secondBaseDiameter b n)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (128*(b⁻¹)^(n/4)) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (5*b^H)*(8*secondBaseDiameter b n) :=
          mul_le_mul_of_nonneg_right hFactor (by unfold secondBaseDiameter; positivity)
        _ = (320/Real.pi)*(b^H*(b⁻¹)^(n/2)) := by unfold secondBaseDiameter; ring
        _ ≤ _ := mul_le_mul hπ hExp (by positivity) (by norm_num)

/-- Geometric summation of a family of base windows given the
cutoff increase and individual smallness of each window. -/
theorem baseWindowTail_of_geometric_bound (b : ℝ) (hb : 0<b) (hb₂ : 2≤b)
    (n : ℕ→ℕ) (W : ℕ→Set UnitAddCircle)
    (hRate : ∀ u, n u/4+1≤n (u+1)/4)
    (hBound : ∀ u, volume (W u)≤ENNReal.ofReal (128*(b⁻¹)^(n u/4))) (j : ℕ) :
    volume (⋃ k : ℕ, W (j+k))≤ENNReal.ofReal (256*(b⁻¹)^(n j/4)) := by
  let q := b⁻¹
  let a := 128*q^(n j/4)
  have hq₀ : 0≤q := inv_nonneg.mpr hb.le
  have hq₂ : q≤1/2 := by simpa only [q,one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2) hb₂
  have hq₁ : q<1 := by linarith
  have hShift (k : ℕ) : n j/4+k≤n (j+k)/4 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ j k,←Nat.add_assoc]
      exact (Nat.add_le_add_right ih 1).trans (hRate (j+k))
  have ha : 0≤a := by dsimp [a]; positivity
  have hs : Summable (fun k : ℕ => q^k) := summable_geometric_of_lt_one hq₀ hq₁
  have hWin (k : ℕ) : volume (W (j+k))≤ENNReal.ofReal (a*q^k) := by
    refine (hBound (j+k)).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [a]
    rw [mul_assoc,←pow_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq₀ hq₁.le (hShift k)) (by norm_num)
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hWin).trans ?_)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs.mul_left a),
    tsum_mul_left,tsum_geometric_of_lt_one hq₀ hq₁]
  apply ENNReal.ofReal_le_ofReal
  have hInv : (1-q)⁻¹≤2 := by
    have h := inv_anti₀ (by norm_num : 0<(1/2:ℝ)) (show (1/2:ℝ)≤1-q by linarith)
    norm_num at h
    exact h
  exact (mul_le_mul_of_nonneg_left hInv ha).trans_eq (by dsimp [a,q]; ring)

set_option maxHeartbeats 650000 in
/-- All scheduled windows at and beyond a given level have
summably small total measure. This bounds the possible later
interference with a fixed earlier return. -/
theorem ScheduledLayer.path_base_window_tail {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier) (j : ℕ) :
    let D (j : ℕ) := ((X.run P j).interval (path j)).state
    volume (⋃ k : ℕ, twoSidedBaseWindow ((D (j+k)).current τ) (α:UnitAddCircle)
      (D (j+k+1)).next) ≤ ENNReal.ofReal (256*(b⁻¹)^((D j).next/4)) := by
  dsimp only
  let D (j : ℕ) := ((X.run P j).interval (path j)).state
  let n (j : ℕ) := (D j).next
  have hb₂ : 2≤b := by have := P.base; linarith
  have hTime (u : ℕ) : 32*squareHorizon A u≤n u :=
    (squareHorizon_return_lower A u P.horizon).trans (D u).time.1
  have hRate (u : ℕ) : n u/4+1≤n (u+1)/4 := by
    have ht := hTime (u+1)
    have hOld : n u+1 ≤ squareHorizon A (u+1) := (D u).time.succ_le_horizon P.horizon
    omega
  exact baseWindowTail_of_geometric_bound b hb hb₂ n
    (fun u => twoSidedBaseWindow ((D u).current τ) (α:UnitAddCircle) (n (u+1))) hRate
    (fun u => X.path_base_window_bound P path hPath u) j

#print axioms twoSidedBaseWindow_measure_le
#print axioms MovingArcs.measure_region_le
#print axioms ScheduledLayer.path_base_window_bound
#print axioms baseWindowTail_of_geometric_bound
#print axioms ScheduledLayer.path_base_window_tail

end
end AutonomousStrange.BaseProjective
