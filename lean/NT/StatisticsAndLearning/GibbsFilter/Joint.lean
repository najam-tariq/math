import NT.StatisticsAndLearning.GibbsFilter.Normalized

namespace ParticleGibbs
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def jointMean (D : Observed) (t : ℕ) (f : Bool → Path t → ℝ) (x : Path t) : ℝ :=
  (gibbs D t x).mean (fun θ => f θ x)

def posteriorMean (D : Observed) (t : ℕ) (f : Bool → Path t → ℝ) : ℝ :=
  (∑ x : Path t, ∑ θ : Bool, pathJoint D t x θ * f θ x) / (model D).evidence t

theorem jointMean_abs (D : Observed) (t : ℕ) (f : Bool → Path t → ℝ)
    (hf : ∀ θ x, |f θ x| ≤ 1) (x : Path t) :
    |jointMean D t f x| ≤ 1 := by
  unfold jointMean
  refine ((gibbs D t x).abs_mean _).trans ?_
  rw [←(gibbs D t x).mean_const 1]
  exact (gibbs D t x).mono (fun θ => hf θ x)

theorem posteriorMean_eq (D : Observed) (t : ℕ) (f : Bool → Path t → ℝ) :
    posteriorMean D t f=(model D).target t (jointMean D t f) := by
  unfold posteriorMean Scheme.target
  rw [evidence_from_model]
  congr 1
  apply sum_congr rfl
  intro x _
  unfold jointMean Law.mean gibbs
  rw [mul_sum]
  apply sum_congr rfl
  intro θ _
  field_simp [(pathMass_pos D t x).ne']

abbrev PosteriorDraw (N t : ℕ) := Scheme.Tape Mark N t × (Fin N → Bool)

def finalGibbs (D : Observed) {N : ℕ} (t : ℕ) (x : Scheme.Tape Mark N t) : Law (Fin N → Bool) :=
  Law.pi (fun i => gibbs D t ((model D).particles t x i))

def jointRun (D : Observed) {N : ℕ} (hN : 0<N) (t : ℕ) : Law (PosteriorDraw N t) :=
  ((model D).run hN t).joint (finalGibbs D t)

def jointEstimate (D : Observed) {N : ℕ} (t : ℕ) (f : Bool → Path t → ℝ)
    (z : PosteriorDraw N t) : ℝ :=
  average (fun i => f (z.2 i) ((model D).particles t z.1 i))

theorem final_mean (D : Observed) {N : ℕ} (t : ℕ) (f : Bool → Path t → ℝ)
    (x : Scheme.Tape Mark N t) :
    (finalGibbs D t x).mean (fun θ => jointEstimate D t f (x,θ)) =
      empirical ((model D).particles t x) (jointMean D t f) :=
  mean_average (fun i => gibbs D t ((model D).particles t x i))
    (fun i θ => f θ ((model D).particles t x i))

theorem final_second (D : Observed) {N : ℕ} (t : ℕ) (f : Bool → Path t → ℝ)
    (hf : ∀ θ x, |f θ x| ≤ 1) (x : Scheme.Tape Mark N t) :
    (finalGibbs D t x).mean (fun θ =>
      (jointEstimate D t f (x,θ)-empirical ((model D).particles t x) (jointMean D t f))^2) ≤ 1/(N:ℝ) := by
  let e := (model D).particles t x
  let p (i : Fin N) := gibbs D t (e i)
  let g (i : Fin N) (θ : Bool) := f θ (e i)
  have he (θ : Fin N → Bool) :
      jointEstimate D t f (x,θ)-empirical e (jointMean D t f) =
        average (fun i => g i (θ i)-(p i).mean (g i)) := by
    rw [average_sub]
    rfl
  rw [(finalGibbs D t x).mean_congr (fun θ => congrArg (fun y : ℝ => y^2) (he θ))]
  change (Law.pi p).mean (fun θ => (average (fun i => g i (θ i)-(p i).mean (g i)))^2) ≤ _
  rw [mean_center_sq p g]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  by_cases hN : 0<N
  · rw [←average_const hN 1]
    apply average_mono
    intro i
    apply (sub_le_self _ (sq_nonneg _)).trans
    rw [←(p i).mean_const 1]
    exact (p i).mono fun θ => by
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hf θ (e i)) 2
      simpa [g,sq_abs] using hh
  · have hZ : N=0 := by omega
    subst N
    simp [average]

def jointMSE (D : Observed) {N : ℕ} (hN : 0<N) (t : ℕ) (f : Bool → Path t → ℝ) : ℝ :=
    (jointRun D hN t).mean (fun z => (jointEstimate D t f z-posteriorMean D t f)^2)

theorem jointMSE_le (D : Observed) {N : ℕ} (hN : 0<N) (t : ℕ) (f : Bool → Path t → ℝ)
    (hf : ∀ θ x, |f θ x| ≤ 1) :
    jointMSE D hN t f ≤ (model D).normMSE hN t (jointMean D t f)+1/(N:ℝ) := by
  unfold jointMSE jointRun
  rw [Law.mean_joint]
  have hL (x : Scheme.Tape Mark N t) :
      (finalGibbs D t x).mean (fun θ => (jointEstimate D t f (x,θ)-posteriorMean D t f)^2) ≤
        (empirical ((model D).particles t x) (jointMean D t f)-posteriorMean D t f)^2+1/(N:ℝ) := by
    rw [Law.mean_shift_sq,final_mean,add_comm]
    apply add_le_add_right
    exact final_second D t f hf x
  have hh := ((model D).run hN t).mono hL
  rw [Law.mean_add,Law.mean_const,posteriorMean_eq] at hh
  rw [posteriorMean_eq]
  exact hh

def finiteConstant (D : Observed) : ℝ :=
  let c := (model D).penalty 6
  32*(1+c*Real.exp c)

theorem joint_finite_particle_bound (D : Observed)
    (hRatio : ∀ {s t : ℕ} (p : Segment s t) (θ : Bool), post D t θ/post D s θ ≤ 2)
    {N : ℕ} (hN : 0<N) (t : ℕ) (f : Bool → Path t → ℝ)
    (hf : ∀ θ x, |f θ x| ≤ 1) :
    jointMSE D hN t f ≤ (finiteConstant D*(t:ℝ)+1)/(N:ℝ) := by
  have hC (t : ℕ) : (model D).Controlled 6 t ((model D).normer t) := by
    have hG := normalized_controlled D hRatio t (f := fun _ => 1) (by simp)
    rw [show (3:ℝ)*2=6 by norm_num] at hG
    simpa only [Scheme.normer,one_div] using hG
  have hF : (model D).Controlled 6 t (fun x => (jointMean D t f x)/(model D).evidence t) := by
    have hG := normalized_controlled D hRatio t (jointMean_abs D t f hf)
    rw [show (3:ℝ)*2=6 by norm_num] at hG
    exact hG
  have hb := (model D).normalized_bound hN (show (0:ℝ) ≤ 6 by norm_num) hC t _ (jointMean_abs D t f hf) hF
  have he := jointMSE_le D hN t f hf
  unfold finiteConstant
  rw [add_div]
  linarith only [hb,he]

/-- Exact finite particle bound in the informative submodel with a
deterministic direct zero under the specified true parameter. -/
theorem deterministic_direct_MSE (v : ℕ → Bool) {N : ℕ} (hN : 0<N) (t : ℕ)
    (f : Bool → Path t → ℝ) (hf : ∀ θ x, |f θ x| ≤ 1) :
    jointMSE (zeroData v) hN t f ≤ (finiteConstant (zeroData v)*(t:ℝ)+1)/(N:ℝ) :=
  joint_finite_particle_bound _ (zeroData_ratios v) hN t f hf

theorem positive_zero_sequence_MSE (v : ℕ → Bool) {N : ℕ} (hN : 0<N) (t : ℕ)
    (f : Bool → Path t → ℝ) (hf : ∀ θ x, |f θ x| ≤ 1) :
    jointMSE (positiveData (fun _ => false) v) hN t f ≤
      (finiteConstant (positiveData (fun _ => false) v)*(t:ℝ)+1)/(N:ℝ) :=
  joint_finite_particle_bound _ (positive_allzero_ratios v) hN t f hf

#print axioms deterministic_direct_MSE
end
end ParticleGibbs
