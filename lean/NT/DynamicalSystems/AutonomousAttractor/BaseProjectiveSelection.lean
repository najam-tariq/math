import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSplitGrowth
import NT.DynamicalSystems.AutonomousAttractor.SmoothResponseParameters

namespace AutonomousStrange.BaseProjective

open Function Filter Set MeasureTheory
open scoped Topology NNReal
noncomputable section

theorem phaseCircle_chord_upper (x y : UnitAddCircle) :
    ‖(phaseCircle x:ℂ)-(phaseCircle y:ℂ)‖ ≤ 2*Real.pi*dist x y := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective y
  let m := round (u-v)
  have he : clockCharacter (v+(m:ℝ))=clockCharacter v := by
    have hh := clockCharacter_sub_int (v+(m:ℝ)) m
    rwa [add_sub_cancel_right,eq_comm] at hh
  have hh := clockCharacter_lipschitz u (v+(m:ℝ))
  rw [he,show u-(v+(m:ℝ))=u-v-m by ring] at hh
  rw [phaseCircle_coe_character,phaseCircle_coe_character,dist_eq_norm,← AddCircle.coe_sub,
    UnitAddCircle.norm_eq]
  exact hh

theorem mobius_den_norm_lower (t : Small) (z : Circle) :
    1-|t.1| ≤ ‖(t.1:ℂ)*(z:ℂ)+1‖ := by
  simpa only [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,Circle.norm_coe,mul_one,add_comm] using
    norm_sub_le_norm_add (1:ℂ) ((t.1:ℂ)*(z:ℂ))

theorem mobius_chord_le (t : Small) (x y : Circle) :
    ‖(mobius t x:ℂ)-(mobius t y:ℂ)‖ ≤
      (‖1-(t.1:ℂ)^2‖/(1-|t.1|)^2)*‖(x:ℂ)-(y:ℂ)‖ := by
  have hDx := mobius_den_ne t x
  have hDy := mobius_den_ne t y
  have hEq : (mobius t x:ℂ)-(mobius t y:ℂ) =
      ((1-(t.1:ℂ)^2)*((x:ℂ)-(y:ℂ)))/(((t.1:ℂ)*(x:ℂ)+1)*((t.1:ℂ)*(y:ℂ)+1)) := by
    rw [mobius_coe,mobius_coe,mobiusValue,mobiusValue,div_sub_div _ _ hDx hDy]
    congr 1
    ring
  have hp : 0<1-|t.1| := sub_pos.mpr t.2
  have hProduct : (1-|t.1|)^2 ≤ ‖(t.1:ℂ)*(x:ℂ)+1‖*‖(t.1:ℂ)*(y:ℂ)+1‖ := by
    rw [sq]
    exact mul_le_mul (mobius_den_norm_lower t x) (mobius_den_norm_lower t y) hp.le (norm_nonneg _)
  rw [hEq,norm_div,norm_mul,norm_mul]
  refine (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp) hProduct).trans_eq ?_
  ring

theorem phaseCircle_stretch (a : Pos) (x : UnitAddCircle) :
    phaseCircle (stretch a x)=mobius (stretchParameter a) (phaseCircle x) := by
  change phaseCircle (phaseCircle.symm _) = _
  exact phaseCircle.apply_symm_apply _

theorem stretch_lipschitz (a : Pos) : ∃ K, LipschitzWith K (stretch a : UnitAddCircle→UnitAddCircle) := by
  let t := stretchParameter a
  let B : ℝ := ‖1-(t.1:ℂ)^2‖/(1-|t.1|)^2
  have hB : 0 ≤ B := by unfold B; positivity
  let K : ℝ≥0 := ⟨B*(2*Real.pi)/4,by positivity⟩
  refine ⟨K,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  apply (mul_le_mul_iff_of_pos_left (show (0:ℝ)<4 by norm_num)).mp
  calc
    4*dist (stretch a x) (stretch a y) ≤ ‖(phaseCircle (stretch a x):ℂ)-(phaseCircle (stretch a y):ℂ)‖ :=
      phaseCircle_chord_lower _ _
    _ ≤ B*‖(phaseCircle x:ℂ)-(phaseCircle y:ℂ)‖ := by
      rw [phaseCircle_stretch,phaseCircle_stretch]
      exact mobius_chord_le t _ _
    _ ≤ B*(2*Real.pi*dist x y) := mul_le_mul_of_nonneg_left (phaseCircle_chord_upper x y) hB
    _ = 4*((K:ℝ)*dist x y) := by dsimp [K]; ring

theorem circle_quotient_lipschitz :
    LipschitzWith 1 (fun x : ℝ => (x:UnitAddCircle)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,← AddCircle.coe_sub,UnitAddCircle.norm_eq,Real.dist_eq,NNReal.coe_one,one_mul]
  simpa only [Int.cast_zero,sub_zero] using round_le (x-y) 0

theorem baseReturn_lipschitz (p : Parameter) : ∃ K, LipschitzWith K (baseReturn p : Torus→Torus) := by
  obtain ⟨A,hA⟩ := stretch_lipschitz p.2.1
  obtain ⟨B,hB⟩ := circleTest_lipschitz true
  have hF : LipschitzWith (1*B) BaseSine.forcing := circle_quotient_lipschitz.comp hB
  have h₁ := (LipschitzWith.prod_fst : LipschitzWith 1 (@Prod.fst UnitAddCircle UnitAddCircle)).add
    (LipschitzWith.const (α := Torus) (p.1:UnitAddCircle))
  have h₂ := ((hA.comp (LipschitzWith.prod_snd : LipschitzWith 1 (@Prod.snd UnitAddCircle UnitAddCircle))).add
    (hF.comp LipschitzWith.prod_fst)).add (LipschitzWith.const (α := Torus) (p.2.2:UnitAddCircle))
  exact ⟨_,h₁.prodMk h₂⟩

/-- The actual base family can be passed to the smooth-response and clock
selection. The remaining dynamical inputs are positive-measure minimality
and independent expanding/contracting vectors for that family. -/
theorem select_projective_response_and_clock
    (μ : Measure Parameter) [SFinite μ] (initial : ℕ) {S : Set Parameter}
    (hS : MeasurableSet S) (hPos : 0<μ S) (hα : ∀ p∈S, Irrational p.1)
    (hMin : ∀ p∈S, ForwardMinimal (baseReturn p : Torus→Torus))
    (hSplit : ∀ p∈S, ∃ θ u s Lu Ls, wedge u s≠0 ∧ 0<Lu ∧ Ls<0 ∧
      growthLimit p θ u Lu ∧ growthLimit p θ s Ls) :
    ∃ (i : SmoothResponseChoice) (d : ClockDenominators), d.q 0=initial+2 ∧ Irrational d.beta ∧
      ∃ T ⊆ S, MeasurableSet T ∧ 0<μ T ∧
        ∀ p∈T, (∀ x, ¬ LipschitzNear
          (responseGraph (baseReturn p) (responseChoiceRho i) (responseChoiceOn i Prod.fst Prod.snd)) x) ∧
          (∀ z, DenseRange (fun n : ℕ =>
            (ClockMinimalSet.turn (baseReturn p) (d.beta:UnitAddCircle))^[n] z)) ∧
          DenseRange (fun k : ℤ => k • ((d.beta:UnitAddCircle),(p.1:UnitAddCircle))) := by
  apply select_smooth_response_and_clock_on_positive_measure μ initial baseReturn
    runForward_continuous runBackward_continuous hS hPos Prod.fst Prod.snd
    LipschitzWith.prod_fst LipschitzWith.prod_snd
    (fun x => ⟨(x,0),rfl⟩) Prod.fst
  · exact fun p _ => baseReturn_phase p
  · intro p hp
    obtain ⟨θ,u,s,Lu,Ls,hW,hLu,hLs,hu,hs⟩ := hSplit p hp
    exact response_pair_of_split_growth p (hα p hp) θ u s hW hLu hLs hu hs
  · exact hMin
  · exact fun p _ => baseReturn_lipschitz p

#print axioms phaseCircle_chord_upper
#print axioms mobius_chord_le
#print axioms baseReturn_lipschitz
#print axioms select_projective_response_and_clock

end
end AutonomousStrange.BaseProjective
