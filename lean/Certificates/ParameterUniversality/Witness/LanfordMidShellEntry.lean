import Witness.LanfordMidShellCellData
import Witness.LanfordActualRawShell

namespace FeigenbaumTangency
open Set Function
open LanfordGrid LanfordGrid.MidShellPoint
open scoped Topology
noncomputable section

/-- The verified replay cell is centered at 0.22 with radius 0.00005. -/
def lanfordMidShellInterval : Set ℝ := Icc ((11:ℝ)/50-1/20000) ((11:ℝ)/50+1/20000)

namespace LanfordGrid.MidShellPoint

private def μinverse16 : ℚ := -10/(((eigenScale:ℚ)/(unit:ℚ))^16)

private def centerScale : ℚ := μinverse16*(11/50)

private def scaledTrial (a : ℚ) : Ball := (Ball.exact eigenRow).scale 60 a.num a.den

private def seedCenter : Ball := (Ball.exact deepRow).add (scaledTrial centerScale)

private theorem scaledTrial_sound (a : ℚ) :
    (scaledTrial a).Encloses ((a:ℝ) • coeffs eigenRow unit) := by
  have hd : (0:ℤ)<(a.den:ℤ) := by exact_mod_cast a.den_pos
  have h := Ball.scale_sound 60 a.num hd (Ball.exact_sound eigenRow)
  have he : (a.num:ℝ)/(a.den:ℤ)=(a:ℝ) := by
    have h := congrArg (Rat.cast : ℚ→ℝ) (Rat.num_div_den a)
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,Int.cast_natCast] using h
  rw [he] at h
  exact h

private theorem initial_center_row : seedCenter.center = center 0 := by
  decide +kernel

private theorem initial_direction_row : (scaledTrial μinverse16).center=vector 0 := by
  decide +kernel

private theorem centerScale_cast : (centerScale:ℝ)= -(10*((11:ℝ)/50)/trialLambda^16) := by
  unfold centerScale μinverse16 trialLambda
  push_cast
  ring

private theorem dirScale_cast : (μinverse16:ℝ)= -(10:ℝ)/trialLambda^16 := by
  unfold μinverse16 trialLambda
  push_cast
  ring

private theorem seed_center_error :
    ‖lanfordDeepLine (-(10*((11:ℝ)/50)/trialLambda^16))-Point.weightedRow (center 0)‖≤
      10*(seedCenter.radius:ℝ)/(unit:ℝ) := by
  have h := Ball.add_sound (Ball.exact_sound deepRow) (scaledTrial_sound centerScale)
  change ‖coeffs deepRow unit+(centerScale:ℝ) • coeffs eigenRow unit-coeffs seedCenter.center unit‖ ≤ _ at h
  have hh := (lanfordWeight_norm_for_modulus _).trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 10))
  rw [lanfordWeight_sub_for_modulus,initial_center_row] at hh
  have hAdd (u v : WienerCoeffs) : lanfordWeight (u+v)=lanfordWeight u+lanfordWeight v := by
    have h0 := lanfordWeight_sub_for_modulus (u+v) v
    rw [add_sub_cancel_right] at h0
    exact eq_add_of_sub_eq h0.symm
  rw [hAdd,lanfordWeight_smul,centerScale_cast] at hh
  exact hh.trans_eq (by unfold seedCenter; ring)

private theorem seed_direction_error :
    ‖(-(10:ℝ)/trialLambda^16) • trialVector-Point.weightedRow (vector 0)‖≤
      10*((scaledTrial μinverse16).radius:ℝ)/(unit:ℝ) := by
  have h := scaledTrial_sound μinverse16
  change ‖(μinverse16:ℝ) • coeffs eigenRow unit-coeffs (scaledTrial μinverse16).center unit‖ ≤ _ at h
  have hh := (lanfordWeight_norm_for_modulus _).trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 10))
  rw [lanfordWeight_sub_for_modulus,lanfordWeight_smul,dirScale_cast,initial_direction_row] at hh
  exact hh.trans_eq (by ring)

/-- The same rounded center and direction are reusable at wider
parameter radii around this midpoint. -/
theorem mid_shell_center_round :
    ‖lanfordDeepLine (-(10*((11:ℝ)/50)/trialLambda^16))-Point.weightedRow (center 0)‖≤
      (220:ℝ)/(unit:ℝ) := by
  have hr : seedCenter.radius=22 := by decide +kernel
  simpa only [hr,Int.cast_ofNat,show (10:ℝ)*22=220 by norm_num] using seed_center_error

theorem mid_shell_vector_round :
    ‖(-(10:ℝ)/trialLambda^16) • trialVector-Point.weightedRow (vector 0)‖≤
      (240:ℝ)/(unit:ℝ) := by
  have hr : (scaledTrial μinverse16).radius=24 := by decide +kernel
  simpa only [hr,Int.cast_ofNat,show (10:ℝ)*24=240 by norm_num] using seed_direction_error

private theorem entry_round_budget :
    (20000:ℤ)*(11*10^55+10*seedCenter.radius)+10*(scaledTrial μinverse16).radius ≤ 20000*error 0 := by
  decide +kernel

theorem mid_shell_entry {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) :
    ∀ x, |x|≤(1:ℝ)/20000 →
      ‖g.orbit 16 ((11:ℝ)/50+x)-
        (Point.weightedRow (center 0)+x • Point.weightedRow (vector 0))‖≤(error 0:ℝ)/(unit:ℝ) := by
  intro x hx
  have hJ : (11:ℝ)/50+x∈Icc 0 lanfordDepth32High := by
    have hA := abs_le.mp hx
    norm_num [lanfordDepth32High]
    exact ⟨by linarith only [hA.1],by linarith only [hA.2]⟩
  have hPrefix := lanford_depth32_prefix_sixteen g.seed (Subset.rfl : Icc (0:ℝ) lanfordDepth32High ⊆ _)
    (fun s hs => ((g.broad_seed_preparation hp hNewton).2 s hs).2.2)
    ((11:ℝ)/50+x) hJ 16 le_rfl
  have hB := (Rat.cast_le (K:=ℝ)).2 (show lanfordDeepPrefixBudget 16≤(11:ℚ)/10^17 by decide +kernel)
  have hμ : 0 < trialLambda := by linarith only [LanfordGrid.trialLambda_bounds.1]
  let a := lanfordDeepLine (-(10*((11:ℝ)/50)/trialLambda^16))
  let d := (-(10:ℝ)/trialLambda^16) • trialVector
  have hL : lanfordDeepLine (trialLambda^16*lanfordDepth32Input ((11:ℝ)/50+x))=a+x • d := by
    have hCoeff : trialLambda^16*lanfordDepth32Input ((11:ℝ)/50+x)=
        -(10*((11:ℝ)/50)/trialLambda^16)+x*(-(10:ℝ)/trialLambda^16) := by
      unfold lanfordDepth32Input
      rw [show trialLambda^32=trialLambda^16*trialLambda^16 from pow_add trialLambda 16 16]
      field_simp [hμ.ne']
      ring
    dsimp only [a,d]
    rw [hCoeff,lanfordDeepLine,lanfordDeepLine,add_smul,smul_smul,add_assoc]
  have hErr := hPrefix.1
  change ‖g.orbit 16 ((11:ℝ)/50+x)-_‖ ≤ _ at hErr
  rw [hL] at hErr
  have hE := norm_sub_le_norm_sub_add_norm_sub (g.orbit 16 ((11:ℝ)/50+x))
    (a+x • d) (Point.weightedRow (center 0)+x • Point.weightedRow (vector 0))
  have hSub : a+x • d-(Point.weightedRow (center 0)+x • Point.weightedRow (vector 0))=
      (a-Point.weightedRow (center 0))+x • (d-Point.weightedRow (vector 0)) := by
    rw [smul_sub]; abel
  rw [hSub] at hE
  have hAdd := norm_add_le (a-Point.weightedRow (center 0)) (x • (d-Point.weightedRow (vector 0)))
  rw [norm_smul,Real.norm_eq_abs] at hAdd
  have hv := seed_direction_error
  change ‖d-Point.weightedRow (vector 0)‖ ≤ _ at hv
  have hProd := mul_le_mul hx hv (norm_nonneg _) (by norm_num : 0≤(1:ℝ)/20000)
  have hc := seed_center_error
  change ‖a-Point.weightedRow (center 0)‖ ≤ _ at hc
  have hInt : (20000:ℝ)*(11*10^55+10*(seedCenter.radius:ℝ))+
      10*((scaledTrial μinverse16).radius:ℝ) ≤ 20000*(error 0:ℝ) := by exact_mod_cast entry_round_budget
  have hReal := div_le_div_of_nonneg_right hInt
    (mul_pos (by norm_num : (0:ℝ) < 20000) unitR_pos).le
  have hUnit : (unit:ℝ)=(10:ℝ)^72 := by norm_num [unit]
  rw [hUnit] at hReal hv hc hProd ⊢
  norm_num at hB hReal hProd hc ⊢
  exact hE.trans (by linarith only [hErr,hB,hAdd,hProd,hc,hReal])

set_option maxRecDepth 16000 in
theorem mid_shell_terminal_test : (tube 16).RawFourNegative := by
  constructor <;> decide +kernel

/-- Once the sixteen affine steps have been audited, no further
arithmetic is needed to attach the terminal sign to the exact seed. -/
theorem mid_shell_raw_sign_of_replay {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p)
    (hSteps : ∀ j < 16, ∃ L ε η,
      LanfordAffineStep (tube j).center (Point.weightedRow (vector j)) (tube (j+1)).center
        (Point.weightedRow (vector (j+1))) (1/20000) ((rad j:ℝ)/(unit:ℝ))
        ((error j:ℝ)/(unit:ℝ)) ((error (j+1):ℝ)/(unit:ℝ)) L ε η) :
    ∀ s∈lanfordMidShellInterval,
      let H := lanfordRealCoeffMap (g.orbit 32 s)
      H 1∈Ioo (-1:ℝ) 0 ∧ H (H 1)∈Ioo (0:ℝ) 1 ∧ (H^[4]) 0 < 0 := by
  let Ψ := fun x => g.orbit 16 ((11:ℝ)/50+x)
  have hReplay : LanfordAffineTube Ψ (fun j => (tube j).center)
      (fun j => Point.weightedRow (vector j)) (1/20000) (fun j => (error j:ℝ)/(unit:ℝ)) 16 := by
    refine ⟨mid_shell_entry g hp hNewton,?_⟩
    intro j hj
    obtain ⟨L,ε,η,h⟩ := hSteps j hj
    exact ⟨_,L,ε,η,h⟩
  have hB : ‖(tube 16).center-(tube 16).center‖+(1:ℝ)/20000*‖Point.weightedRow (vector 16)‖+
      (error 16:ℝ)/(unit:ℝ)≤((tube 16).error:ℝ)/(unit:ℝ) := by
    rw [sub_self,norm_zero,zero_add]
    have hV := Ball.weightedSize_sound (Ball.exact_sound (vector 16))
    change ‖Point.weightedRow (vector 16)‖ ≤ _ at hV
    have hN : (Ball.exact (vector 16)).weightedSize+20000*error 16 ≤ 20000*rad 16 := by
      decide +kernel
    have hR : ((Ball.exact (vector 16)).weightedSize:ℝ)+20000*(error 16:ℝ) ≤ 20000*(rad 16:ℝ) := by exact_mod_cast hN
    dsimp only [tube]
    rw [show (unit:ℝ)=(10:ℝ)^72 by norm_num [unit]] at hV ⊢
    norm_num at hV ⊢
    linarith only [hV,hR]
  intro s hs
  have hx : |s-(11:ℝ)/50|≤(1:ℝ)/20000 := abs_le.mpr (by
    change (11:ℝ)/50-1/20000 ≤ s ∧ s≤(11:ℝ)/50+1/20000 at hs
    constructor <;> linarith only [hs.1,hs.2])
  have h := hReplay.raw_four_negative hB mid_shell_terminal_test (s-(11:ℝ)/50) hx
  have he : (lanfordWeightedReturn^[16]) (Ψ (s-(11:ℝ)/50))=g.orbit 32 s := by
    unfold Ψ LanfordCertifiedPhaseGraph.orbit
    rw [show (11:ℝ)/50+(s-11/50)=s by ring,←iterate_add_apply]
  dsimp only at h ⊢
  rwa [he] at h

/-- The inexpensive integer scale guard is separate from orbit entry. -/
theorem mid_shell_scale_upper (j : ℕ) (hj : j < 16) :
    10*(tube j).a+(tube j).error ≤ 5*unit := by
  interval_cases j <;> decide +kernel

/-- The same affine record provides the earlier strict windows needed to
transfer the terminal sign to the real signed family. -/
theorem mid_shell_reference_of_replay {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p)
    (hSteps : ∀ j < 16, ∃ L ε η,
      LanfordAffineStep (tube j).center (Point.weightedRow (vector j)) (tube (j+1)).center
        (Point.weightedRow (vector (j+1))) (1/20000) ((rad j:ℝ)/(unit:ℝ))
        ((error j:ℝ)/(unit:ℝ)) ((error (j+1):ℝ)/(unit:ℝ)) L ε η)
    (hGuards : ∀ j < 16, (tube j).Guards) :
    ∀ n < 32, ∀ s∈lanfordMidShellInterval,
      let F := lanfordRealCoeffMap (g.orbit n s)
      F 1 < 0 ∧ StrictOldReturnWindow F ∧
      EqOn (normalizedRealReturn F) (lanfordRealCoeffMap (g.orbit (n+1) s)) (Icc (-1:ℝ) 1) := by
  let Ψ := fun x => g.orbit 16 ((11:ℝ)/50+x)
  have hReplay : LanfordAffineTube Ψ (fun j => (tube j).center)
      (fun j => Point.weightedRow (vector j)) (1/20000) (fun j => (error j:ℝ)/(unit:ℝ)) 16 := by
    refine ⟨mid_shell_entry g hp hNewton,?_⟩
    intro j hj
    obtain ⟨L,ε,η,h⟩ := hSteps j hj
    exact ⟨_,L,ε,η,h⟩
  intro n hn s hs
  let q := g.orbit n s
  have hRange : s∈Icc (0:ℝ) lanfordDepth32High := by
    change (11:ℝ)/50-1/20000 ≤ s ∧ s≤(11:ℝ)/50+1/20000 at hs
    exact ⟨(by norm_num : (0:ℝ) ≤ 11/50-1/20000).trans hs.1,
      hs.2.trans (by norm_num [lanfordDepth32High])⟩
  have hInter (D : LanfordForwardDomain (lanfordUnweight q)) :
      EqOn (normalizedRealReturn (lanfordRealCoeffMap q))
        (lanfordRealCoeffMap (g.orbit (n+1) s)) (Icc (-1:ℝ) 1) := by
    intro z hz
    have hh := lanfordWeightedReturn_real_intertwines_forward D (abs_le.mpr hz)
    change normalizedRealReturn (lanfordRealCoeffMap q) z=
      lanfordRealCoeffMap ((lanfordWeightedReturn^[n+1]) (g.seed s)) z
    rw [iterate_succ_apply']
    exact hh.symm
  by_cases hsmall : n ≤ 16
  · have hB := (g.broad_seed_preparation hp hNewton).2
    have hP := lanford_depth32_prefix_sixteen g.seed (Subset.rfl : Icc (0:ℝ) lanfordDepth32High ⊆ _)
      (fun s hs => (hB s hs).2.2) s hRange n hsmall
    have hq : q∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := hP.2.1
    exact ⟨hP.2.2.trans_lt (by norm_num),lanford_strict_real_window_of_ball hq,
      hInter (lanfordUnweight_domain_of_weighted_dist hq).forwardDomain⟩
  let j := n-16
  have hj : j < 16 := by dsimp only [j]; omega
  have hx : |s-(11:ℝ)/50|≤(1:ℝ)/20000 := abs_le.mpr (by
    change (11:ℝ)/50-1/20000 ≤ s ∧ s≤(11:ℝ)/50+1/20000 at hs
    constructor <;> linarith only [hs.1,hs.2])
  have he : (lanfordWeightedReturn^[j]) (Ψ (s-(11:ℝ)/50))=q := by
    unfold Ψ q LanfordCertifiedPhaseGraph.orbit
    rw [add_sub_cancel,←iterate_add_apply,show j+16=n by dsimp only [j]; omega]
  have herr := hReplay.error hx j hj.le
  rw [he] at herr
  obtain ⟨_,_,_,hstep⟩ := hSteps j hj
  have hBall := hstep.in_ball hx herr
  have hq : (tube j).Contains q := by
    simpa only [ForwardGridTube.Contains,Metric.mem_closedBall,dist_eq_norm] using hBall
  have hg := hGuards j hj
  have hscale := (tube j).scales_lower hq hg
  have hNeg : lanfordRealCoeffMap q 1 < 0 := by
    rw [lanfordRealCoeffMap_endpoint]
    have h := hscale.1
    change (29:ℝ)/100 ≤ lanfordUnweight q 0-1 at h
    rw [lanfordUnweight_zero] at h
    linarith only [h]
  have hUpper : lanfordWienerScale (lanfordUnweight q)≤(1:ℝ)/2 := by
    have hd := (abs_le.mp ((tube j).scale_difference hq)).2
    have hN : (10:ℝ)*((tube j).a:ℝ)+((tube j).error:ℝ) ≤ 5*(unit:ℝ) := by
      exact_mod_cast mid_shell_scale_upper j hj
    have hh := div_le_div_of_nonneg_right hN unitR_pos.le
    rw [add_div,mul_div_assoc,mul_div_cancel_right₀ _ unitR_pos.ne'] at hh
    linarith only [hd,hh]
  have hW := lanford_forward_strict_real_window hscale.1 hUpper
    (Ball.guard_norm ((tube j).input_sound hq) hg.outer)
  exact ⟨hNeg,hW,hInter (hstep.guard _ hBall)⟩

#print axioms mid_shell_center_round
#print axioms mid_shell_vector_round
#print axioms mid_shell_entry
#print axioms mid_shell_terminal_test
#print axioms mid_shell_raw_sign_of_replay
#print axioms mid_shell_reference_of_replay

end LanfordGrid.MidShellPoint
end
end FeigenbaumTangency
