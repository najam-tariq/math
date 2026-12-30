import NT.DynamicalSystems.BasinCrisis.TiltedPlaque

namespace BasinCrisis

open Set Function Real MeasureTheory
open scoped Topology

noncomputable section

local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩

def physicalAngularMultiplier (δ : ℝ) (p : State) : ℝ :=
  1+δ*(cos1 p.2.1*sin1 p.1-sin1 p.2.1*sin2 p.1)

theorem physicalAngularMultiplier_liftProjection (δ : ℝ) (p : LiftState) :
    physicalAngularMultiplier δ (liftProjection p)=angularMultiplier δ p.1 p.2.1 := by
  rcases p with ⟨x,θ,z⟩
  change 1+δ*(cos1 (θ:Circle)*sin1 (x:Circle)-sin1 (θ:Circle)*sin2 (x:Circle)) =
    1+δ*(cos (2*π*θ)*waveSin 1 x-sin (2*π*θ)*waveSin 2 x)
  unfold waveSin frequency
  simp only [cos1_coe_all,sin1_coe_all,sin2_coe_all,Int.cast_one,Int.cast_ofNat,one_mul]
  rw [show 2*(2*π)*x=4*π*x by ring]

theorem physical_angular_log_continuous {δ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8) :
    Continuous (fun p : State => log (physicalAngularMultiplier δ p)) := by
  have hC : Continuous (physicalAngularMultiplier δ) := by
    unfold physicalAngularMultiplier
    exact continuous_const.add (continuous_const.mul
      ((((cos1_continuous.comp continuous_snd.fst).mul (sin1_continuous.comp continuous_fst))).sub
        ((sin1_continuous.comp continuous_snd.fst).mul (sin2_continuous.comp continuous_fst))))
  refine hC.log fun p => ?_
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective p.1
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective p.2.1
  have hp : liftProjection (x,θ,p.2.2)=p := Prod.ext hx (Prod.ext hθ rfl)
  rw [←hp,physicalAngularMultiplier_liftProjection]
  exact (lt_of_lt_of_le (by norm_num) (angularMultiplier_ge hδ hδ' _ _)).ne'

/-- Original probability on a forward horizontal image. This is
the pushforward of length on the initial horizontal circle. -/
def referencePlaqueMeasure (k n : ℕ) (δ ν ε η μ φ z : ℝ) : Measure State :=
  (volume : Measure Circle).map fun x => ((reference k δ ν ε η μ)^[n]) (x,(φ:Circle),z)

theorem referencePlaqueMeasure_probability (k n : ℕ) (δ ν ε η μ φ z : ℝ) :
    IsProbabilityMeasure (referencePlaqueMeasure k n δ ν ε η μ φ z) := by
  letI : IsProbabilityMeasure (volume : Measure Circle) :=
    ⟨by rw [AddCircle.measure_univ,ENNReal.ofReal_one]⟩
  exact Measure.isProbabilityMeasure_map (((reference_continuous k δ ν ε η μ).iterate n).comp
    (continuous_id.prodMk continuous_const)).aemeasurable

theorem referencePlaqueMeasure_succ (k n : ℕ) (δ ν ε η μ φ z : ℝ) :
    (referencePlaqueMeasure k n δ ν ε η μ φ z).map (reference k δ ν ε η μ) =
      referencePlaqueMeasure k (n+1) δ ν ε η μ φ z := by
  unfold referencePlaqueMeasure
  let hF := reference_continuous k δ ν ε η μ
  have hP : Continuous (fun x : Circle => ((reference k δ ν ε η μ)^[n]) (x,(φ:Circle),z)) :=
    (hF.iterate n).comp (continuous_id.prodMk continuous_const)
  rw [Measure.map_map hF.measurable hP.measurable]
  congr 1
  funext x
  exact (iterate_succ_apply' _ _ _).symm

theorem referencePlaqueMeasure_upper {k n : ℕ} {δ ν ε η μ φ z : ℝ}
    (hz : z∈Icc 0 highTop)
    (h : MapsTo (reference k δ ν ε η μ) upperBand upperBand) :
    ∀ᵐ p ∂(referencePlaqueMeasure k n δ ν ε η μ φ z), p∈upperBand := by
  unfold referencePlaqueMeasure
  let hF := reference_continuous k δ ν ε η μ
  have hP : Continuous (fun x : Circle => ((reference k δ ν ε η μ)^[n]) (x,(φ:Circle),z)) :=
    (hF.iterate n).comp (continuous_id.prodMk continuous_const)
  have hU : MeasurableSet upperBand := (slab_compact 0 highTop).isClosed.measurableSet
  exact (ae_map_iff (μ:=(volume : Measure Circle)) hP.aemeasurable hU).2
    (ae_of_all _ fun x => (h.iterate n) (show (x,(φ:Circle),z)∈upperBand from hz))

theorem referencePlaqueMeasure_horizontal {k n : ℕ} (hk : 0<k) (δ ν ε η μ φ z : ℝ) :
    MeasurePreserving (Prod.fst : State→Circle) (referencePlaqueMeasure k n δ ν ε η μ φ z) volume := by
  let G := reference k δ ν ε η μ
  let X := expandingBase k
  let p : Circle→State := fun x => (x,(φ:Circle),z)
  have hp : Continuous p := continuous_id.prodMk continuous_const
  have hg : Continuous (G^[n] ∘ p) := ((reference_continuous k δ ν ε η μ).iterate n).comp hp
  have hFst : Semiconj (Prod.fst : State→Circle) G X := fun _ => rfl
  have hEq : Prod.fst ∘ (G^[n] ∘ p)=X^[n] := funext fun x => (hFst.iterate_right n) (p x)
  have hX : MeasurePreserving X (volume : Measure Circle) volume :=
    (AddCircle.ergodic_nsmul (by omega : 1<4*k+1)).toMeasurePreserving
  refine ⟨continuous_fst.measurable,?_⟩
  change Measure.map Prod.fst ((volume : Measure Circle).map (G^[n] ∘ p))=volume
  rw [Measure.map_map continuous_fst.measurable hg.measurable,hEq]
  exact (hX.iterate n).map_eq

/-- An angular contraction bound for every finite pushforward
of the initial horizontal law. The reference horizontal lift is
affine, so the long image splits exactly into full unit pieces. -/
theorem referencePlaqueMeasure_angular_mean {k n : ℕ} (hk : 321≤k) {δ : ℝ} (hδ : 0<δ)
    (hδ' : δ≤1/8) (ν ε η μ φ z : ℝ) :
    (∫ p, log (physicalAngularMultiplier δ p) ∂(referencePlaqueMeasure k n δ ν ε η μ φ z))≤ -δ^2/16 := by
  let L := referenceRealLift k δ ν ε η μ
  let F := reference k δ ν ε η μ
  let A : State→ℝ := fun p => log (physicalAngularMultiplier δ p)
  let P : Circle→State := fun x => (F^[n]) (x,(φ:Circle),z)
  have hP : Continuous P := ((reference_continuous k δ ν ε η μ).iterate n).comp
    (continuous_id.prodMk continuous_const)
  have hA : Continuous A := physical_angular_log_continuous hδ.le hδ'
  change (∫ p, A p ∂((volume : Measure Circle).map P))≤_
  rw [integral_map hP.measurable.aemeasurable hA.aestronglyMeasurable]
  rw [←AddCircle.intervalIntegral_preimage (1:ℝ) 0 (fun x => A (P x)),zero_add]
  let N : ℕ := (4*k+1)^n
  have hN : 0<N := pow_pos (by omega) _
  let G : ℝ→ℝ := fun y => log (angularMultiplier δ y (referenceAnglePlaque k δ ν φ n y))
  have hG : Continuous G :=
    ((angularMultiplier_continuous δ).comp
      (continuous_id.prodMk (referenceAnglePlaque_continuous k n δ ν φ))).log
    (fun y => (lt_of_lt_of_le (by norm_num) (angularMultiplier_ge hδ.le hδ' y _)).ne')
  have heq : (fun x : ℝ => A (P (x:Circle)))=fun x => G ((N:ℝ)*x) := by
    funext x
    have hSem := ((referenceRealLift_semiconj k δ ν ε η μ).iterate_right n (x,φ,z)).symm
    change P (x:Circle)=liftProjection ((L^[n]) (x,φ,z)) at hSem
    rw [hSem]
    unfold A
    rw [physicalAngularMultiplier_liftProjection]
    obtain ⟨hx,hθ⟩ := referenceAnglePlaque_realized k n δ ν ε η μ φ z x
    rw [hθ,hx]
    change G ((4*(k:ℝ)+1)^n*x)=G ((N:ℝ)*x)
    simp only [N,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  rw [heq,intervalIntegral.integral_comp_mul_left G (by exact_mod_cast hN.ne'),mul_zero,mul_one,smul_eq_mul]
  have hs : ∑ i ∈ Finset.range N, (∫ x in (i:ℝ)..((i+1:ℕ):ℝ), G x) =
      ∫ x in (0:ℝ)..(N:ℝ), G x := by
    simpa only [Nat.cast_zero] using intervalIntegral.sum_integral_adjacent_intervals
      (a:=fun i : ℕ => (i:ℝ)) (n:=N) (fun i _ => hG.intervalIntegrable (i:ℝ) ((i+1:ℕ):ℝ))
  rw [←hs]
  have hsum : ∑ i ∈ Finset.range N, (∫ x in (i:ℝ)..((i+1:ℕ):ℝ), G x) ≤ (N:ℝ)*(-δ^2/16) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range N, (-δ^2/16:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Nat.cast_add,Nat.cast_one]
        exact referenceAnglePlaque_log_mean hk hδ hδ' ν φ n (i:ℝ)
      _ = _ := by simp [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by
    rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hN.ne'),one_mul])

#print axioms physicalAngularMultiplier_liftProjection
#print axioms referencePlaqueMeasure_probability
#print axioms referencePlaqueMeasure_succ
#print axioms referencePlaqueMeasure_upper
#print axioms referencePlaqueMeasure_horizontal
#print axioms referencePlaqueMeasure_angular_mean

end
end BasinCrisis
