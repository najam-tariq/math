import NT.StatisticsAndLearning.GibbsFilter.Compare

namespace ParticleGibbs
open Finset Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1200000

universe u v
variable {X : ℕ → Type u} {M : ℕ → Type v} [∀ t,Fintype (X t)] [∀ t,Fintype (M t)]

namespace Scheme

theorem bias_square_bound (S : Scheme X M) (hu : S.hi ≤ 1) (t : ℕ) (f : X t → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (hN : 0<N),
      ((S.run hN t).mean (S.pathError t f))^2 ≤ C/(N:ℝ)^2 := by
  obtain ⟨C,K,hC,_,h⟩ := S.comparison_bounds hu t f
  refine ⟨C,hC,?_⟩
  intro N hN
  have hU : (S.run hN t).mean (S.estimateU t (S.centerTest t f))=0 := by
    rw [S.mean_U hN,S.centerTest_gamma]
  have hh := (S.run hN t).mean_sq_le
    (fun x => S.pathError t f x-S.estimateU t (S.centerTest t f) x)
  rw [Law.mean_sub,hU,sub_zero] at hh
  exact hh.trans (h N hN).1

theorem empirical_mean_tendsto (S : Scheme X M) (hu : S.hi ≤ 1) (t : ℕ) (f : X t → ℝ) :
    Tendsto (fun n : ℕ => (S.run (N := n+1) (Nat.succ_pos n) t).mean
      (fun x => empirical (S.particles t x) f)) atTop (𝓝 (S.target t f)) := by
  obtain ⟨C,hC,h⟩ := S.bias_square_bound hu t f
  rw [tendsto_iff_dist_tendsto_zero]
  have hT : Tendsto (fun n : ℕ => Real.sqrt (C/((n+1:ℕ):ℝ)^2)) atTop (𝓝 0) := by
    have hS := (scalar_over_n_tendsto C).mul (scalar_over_n_tendsto 1)
    have hEq (n : ℕ) : C/((n+1:ℕ):ℝ)*(1/((n+1:ℕ):ℝ))=C/((n+1:ℕ):ℝ)^2 := by ring
    simp only [hEq,mul_zero] at hS
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hS
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hT
  refine Eventually.of_forall fun n => ?_
  have hN := Nat.succ_pos n
  rw [Real.dist_eq]
  have he : (S.run (N := n+1) hN t).mean (S.pathError t f) =
     ((S.run (N := n+1) hN t).mean (fun x => empirical (S.particles t x) f))-S.target t f := by
    unfold pathError
    rw [Law.mean_sub,Law.mean_const]
  rw [←he]
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
  rw [sq_abs]
  exact h (n+1) hN
end Scheme

def gibbsVariance (D : Observed) (t : ℕ) (f : Bool → Path t → ℝ) (x : Path t) : ℝ :=
  (gibbs D t x).mean (fun θ => (f θ x)^2)-(jointMean D t f x)^2

theorem gibbsVariance_bounds (D : Observed) (t : ℕ) (f : Bool → Path t → ℝ)
    (hf : ∀ θ x, |f θ x|≤1) (x : Path t) : 0≤gibbsVariance D t f x ∧ gibbsVariance D t f x≤1 := by
  have h := (gibbs D t x).var_formula (fun θ => f θ x)
  have h' : (gibbs D t x).mean (fun θ => (f θ x-jointMean D t f x)^2)=gibbsVariance D t f x := h
  constructor
  · rw [←h']
    exact Law.mean_nonneg _ (fun _ => sq_nonneg _)
  · unfold gibbsVariance
    apply (sub_le_self _ (sq_nonneg _)).trans
    rw [←(gibbs D t x).mean_const 1]
    apply Law.mono
    intro θ
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf θ x) 2

theorem final_second_exact (D : Observed) {N : ℕ} (t : ℕ) (f : Bool → Path t → ℝ)
    (x : Scheme.Tape Mark N t) :
    (finalGibbs D t x).mean (fun θ =>
      (jointEstimate D t f (x,θ)-empirical ((model D).particles t x) (jointMean D t f))^2) =
        empirical ((model D).particles t x) (gibbsVariance D t f)/(N:ℝ) := by
  let e := (model D).particles t x
  let p (i : Fin N) := gibbs D t (e i)
  let g (i : Fin N) (θ : Bool) := f θ (e i)
  have he (θ : Fin N → Bool) :
      jointEstimate D t f (x,θ)-empirical e (jointMean D t f) =
        average (fun i => g i (θ i)-(p i).mean (g i)) := by
    rw [average_sub]
    rfl
  rw [(finalGibbs D t x).mean_congr (fun θ => congrArg (fun y : ℝ => y^2) (he θ))]
  exact mean_center_sq p g

def jointBias (D : Observed) {N : ℕ} (hN : 0<N) (t : ℕ) (f : Bool → Path t → ℝ) : ℝ :=
  (jointRun D hN t).mean (fun z => jointEstimate D t f z-posteriorMean D t f)

def jointVariance (D : Observed) {N : ℕ} (hN : 0<N) (t : ℕ) (f : Bool → Path t → ℝ) : ℝ :=
  (jointRun D hN t).mean (fun z => (jointEstimate D t f z-(jointRun D hN t).mean (jointEstimate D t f))^2)

theorem jointVariance_eq (D : Observed) {N : ℕ} (hN : 0<N) (t : ℕ) (f : Bool → Path t → ℝ) :
    jointVariance D hN t f = jointMSE D hN t f-(jointBias D hN t f)^2 := by
  unfold jointVariance jointMSE jointBias
  rw [Law.mean_shift_sq (jointRun D hN t) (jointEstimate D t f) (posteriorMean D t f),
    Law.mean_sub,Law.mean_const]
  ring

theorem jointBias_eq (D : Observed) {N : ℕ} (hN : 0<N) (t : ℕ) (f : Bool → Path t → ℝ) :
    jointBias D hN t f = ((model D).run hN t).mean ((model D).pathError t (jointMean D t f)) := by
  unfold jointBias jointRun Scheme.pathError
  rw [Law.mean_joint,posteriorMean_eq]
  have he (x : Scheme.Tape Mark N t) :
      (finalGibbs D t x).mean (fun θ => jointEstimate D t f (x,θ)-
        (model D).target t (jointMean D t f)) =
      empirical ((model D).particles t x) (jointMean D t f)-(model D).target t (jointMean D t f) := by
    rw [Law.mean_sub,Law.mean_const,final_mean]
  exact ((model D).run hN t).mean_congr he

theorem jointMSE_eq (D : Observed) {N : ℕ} (hN : 0<N) (t : ℕ) (f : Bool → Path t → ℝ) :
    jointMSE D hN t f =
      (model D).normMSE hN t (jointMean D t f)+
      (((model D).run hN t).mean (fun x => empirical ((model D).particles t x) (gibbsVariance D t f)))/(N:ℝ) := by
  unfold jointMSE jointRun
  rw [Law.mean_joint]
  have hL (x : Scheme.Tape Mark N t) :
      (finalGibbs D t x).mean (fun θ => (jointEstimate D t f (x,θ)-posteriorMean D t f)^2) =
        (empirical ((model D).particles t x) (jointMean D t f)-posteriorMean D t f)^2+
        empirical ((model D).particles t x) (gibbsVariance D t f)/(N:ℝ) := by
    rw [Law.mean_shift_sq,final_mean,final_second_exact]
    ring
  rw [((model D).run hN t).mean_congr hL,Law.mean_add,Law.mean_div,posteriorMean_eq]
  rfl

def asymptoticVariance (D : Observed) (t : ℕ) (f : Bool → Path t → ℝ) : ℝ :=
  (model D).varianceCoefficient t ((model D).centerTest t (jointMean D t f))+
  (model D).target t (gibbsVariance D t f)

theorem variance_limit (D : Observed) (t : ℕ) (f : Bool → Path t → ℝ) :
    Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*jointVariance D (N := n+1) (Nat.succ_pos n) t f)
      atTop (𝓝 (asymptoticVariance D t f)) := by
  have hu : (model D).hi≤1 := le_rfl
  have hA := (model D).scaled_path_mse_tendsto hu t (jointMean D t f)
  have hB := (model D).empirical_mean_tendsto hu t (gibbsVariance D t f)
  obtain ⟨C,hC,hQ⟩ := (model D).bias_square_bound hu t (jointMean D t f)
  have hD : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*(jointBias D (N := n+1) (Nat.succ_pos n) t f)^2)
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (Scheme.scalar_over_n_tendsto C)
    refine Eventually.of_forall fun n => ?_
    rw [jointBias_eq]
    have hp : 0<((n+1:ℕ):ℝ) := by positivity
    refine (mul_le_mul_of_nonneg_left (hQ _ (Nat.succ_pos _)) hp.le).trans_eq ?_
    field_simp [hp.ne']
  have hh := (hA.add hB).sub hD
  have he (n : ℕ) : ((n+1:ℕ):ℝ)*jointVariance D (N := n+1) (Nat.succ_pos n) t f =
      ((n+1:ℕ):ℝ)*(model D).normMSE (N := n+1) (Nat.succ_pos n) t (jointMean D t f)+
        ((model D).run (N := n+1) (Nat.succ_pos n) t).mean
          (fun x => empirical ((model D).particles t x) (gibbsVariance D t f)) -
        ((n+1:ℕ):ℝ)*(jointBias D (N := n+1) (Nat.succ_pos n) t f)^2 := by
    rw [jointVariance_eq,jointMSE_eq]
    field_simp
  simp_rw [he]
  simpa only [asymptoticVariance,sub_zero] using hh

#print axioms variance_limit
end
end ParticleGibbs
