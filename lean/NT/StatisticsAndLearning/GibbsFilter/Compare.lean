import NT.StatisticsAndLearning.GibbsFilter.AsymCore
import NT.StatisticsAndLearning.GibbsFilter.Joint

namespace ParticleGibbs
open Finset Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1200000

namespace Law
variable {A : Type*} [Fintype A]

theorem cauchy_square (p : Law A) (f g : A → ℝ) :
    (p.mean (fun a => f a*g a))^2  ≤
      p.mean (fun a => (f a)^2)*p.mean (fun a => (g a)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset A)
    (fun a => Real.sqrt (p.mass a)*f a) (fun a => Real.sqrt (p.mass a)*g a)
  have he (a : A) : (Real.sqrt (p.mass a)*f a)*(Real.sqrt (p.mass a)*g a) =
      p.mass a*(f a*g a) := by
    rw [show ∀ x y z : ℝ, (x*y)*(x*z)=x^2*(y*z) by intros; ring,
      Real.sq_sqrt (p.nonneg a)]
  simpa only [he,mul_pow,Real.sq_sqrt (p.nonneg _),mean] using h
end Law

universe u v
variable {X : ℕ → Type u} {M : ℕ → Type v} [∀ t,Fintype (X t)] [∀ t,Fintype (M t)]

namespace Scheme

def centerTest (S : Scheme X M) (t : ℕ) (f : X t → ℝ) : X t → ℝ :=
  fun x => (f x-S.target t f)/S.evidence t

theorem centerTest_gamma (S : Scheme X M) (t : ℕ) (f : X t → ℝ) :
    S.gamma t (S.centerTest t f)=0 := by
  have hZ := (S.evidence_pos t).ne'
  have hSub : S.gamma t (fun x => f x-S.target t f) =
      S.gamma t f - S.gamma t (fun _ => S.target t f) := by
    have h := S.mean_U (N := 1) (by norm_num) t (fun x => f x-S.target t f)
    have hE (x : Tape M 1 t) :
        S.estimateU t (fun a => f a-S.target t f) x =
          S.estimateU t f x-S.estimateU t (fun _ => S.target t f) x := by
      unfold estimateU empirical
      rw [average_sub,mul_sub]
    rw [(S.run (N := 1) (by norm_num) t).mean_congr hE,Law.mean_sub,S.mean_U,S.mean_U] at h
    exact h.symm
  have he : S.centerTest t f=(fun x => (S.evidence t)⁻¹*(f x-S.target t f)) := by
    funext x
    unfold centerTest
    rw [div_eq_mul_inv,mul_comm]
  rw [he,gamma_mul,hSub]
  have hc : S.gamma t (fun _ => S.target t f)=S.target t f*S.evidence t := by
    change S.gamma t (fun _ => S.target t f)=_
    rw [show (fun _ : X t => S.target t f)=(fun _ : X t => S.target t f*1) by simp,S.gamma_mul]
    rfl
  rw [hc,target]
  field_simp [hZ]
  ring

def pathError (S : Scheme X M) {N : ℕ} (t : ℕ) (f : X t → ℝ) (x : Tape M N t) : ℝ :=
  empirical (S.particles t x) f-S.target t f

theorem productLower (S : Scheme X M) {N : ℕ} (hN : 0<N) (t : ℕ) (x : Tape M N t) :
    S.lo^t  ≤  S.weightProduct t x := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [pow_succ]
    exact mul_le_mul (ih x.1) ((S.step t).massMean_ge hN x.2.1 (S.low t))
      S.lo_pos.le (S.weightProduct_pos hN t x.1).le

theorem centerTest_sample (S : Scheme X M) {N : ℕ} (hN : 0<N) (t : ℕ) (f : X t → ℝ)
    (x : Tape M N t) :
    S.estimateU t (S.centerTest t f) x =
      (S.weightProduct t x/S.evidence t)*S.pathError t f x := by
  unfold centerTest
  rw [estimateU_scaled]
  unfold pathError empirical
  rw [average_sub,average_const hN]

theorem comparison_bounds (S : Scheme X M) (hu : S.hi ≤ 1) (t : ℕ) (f : X t → ℝ) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ (N : ℕ) (hN : 0<N),
      (S.run hN t).mean (fun x => (S.pathError t f x-S.estimateU t (S.centerTest t f) x)^2)  ≤  C/(N:ℝ)^2 ∧
      (S.run hN t).mean (fun x => (S.pathError t f x+S.estimateU t (S.centerTest t f) x)^2)  ≤  K/(N:ℝ) := by
  let g := S.centerTest t f
  let Z := S.evidence t
  let lam := S.lo^t/Z
  have hLam : 0<lam := div_pos (pow_pos S.lo_pos _) (S.evidence_pos t)
  let H := supBound g
  let J := supBound (S.normer t)
  let C := fourthCoef t*((2*H)^4+(2*J)^4)/(2*lam^2)
  let K := 4*(t:ℝ)*H^2*(1/lam^2+1)
  have hcoef (n : ℕ) : 0 ≤ fourthCoef n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => simp only [fourthCoef]; positivity
  have hFourth := hcoef t
  refine ⟨C,K,by unfold C; positivity,by unfold K; positivity,?_⟩
  intro N hN
  let P := S.run hN t
  let e := S.pathError (N := N) t f
  let u := S.estimateU (N := N) t g
  let a (x : Tape M N t) := S.weightProduct t x/Z
  have hZ : 0<Z := S.evidence_pos t
  have ha (x : Tape M N t) : lam ≤ a x :=
    div_le_div_of_nonneg_right (S.productLower hN t x) hZ.le
  have hs (x : Tape M N t) : u x=a x*e x := S.centerTest_sample hN t f x
  have hu0 := S.centerTest_gamma t f
  have hQ := S.errU_coarse hu hN t g (supBound_nonneg g) (abs_le_supBound g)
  have hU := S.err4_le hu hN t g (supBound_nonneg g) (abs_le_supBound g)
  have hA := S.err4_le hu hN t (S.normer t) (supBound_nonneg (S.normer t)) (abs_le_supBound _)
  change S.gamma t g=0 at hu0
  unfold err4 at hU hA
  rw [hu0] at hU
  simp only [sub_zero] at hU
  simp_rw [S.normer_sample hN,S.normer_exact] at hA
  change P.mean (fun x => (u x)^4) ≤ fourthCoef t*(2*H)^4/(N:ℝ)^2 at hU
  change P.mean (fun x => (a x-1)^4) ≤ fourthCoef t*(2*J)^4/(N:ℝ)^2 at hA
  unfold errU at hQ
  rw [hu0] at hQ
  simp only [sub_zero] at hQ
  change P.mean (fun x => (u x)^2) ≤ 2*(t:ℝ)*H^2/(N:ℝ) at hQ
  have hL0 (x : Tape M N t) : lam^2 ≤ (a x)^2 := pow_le_pow_left₀ hLam.le (ha x) 2
  constructor
  · have hp (x : Tape M N t) :
        lam^2*(e x-u x)^2 ≤ ((a x-1)^4+(u x)^4)/2 := by
      have he := mul_le_mul_of_nonneg_right (hL0 x) (sq_nonneg (e x-u x))
      have hD : (a x)^2*(e x-u x)^2=(1-a x)^2*(u x)^2 := by
        rw [hs]
        ring
      rw [hD] at he
      nlinarith only [he,sq_nonneg ((a x-1)^2-(u x)^2)]
    have hh := P.mono hp
    rw [Law.mean_mul,Law.mean_div,Law.mean_add] at hh
    change P.mean (fun x => (e x-u x)^2)  ≤  _
    -- Move the positive square outside the fixed-horizon error bound.
    apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hLam)).1
    refine hh.trans ?_
    calc
      _  ≤  (fourthCoef t*(2*J)^4/(N:ℝ)^2+fourthCoef t*(2*H)^4/(N:ℝ)^2)/2 :=
        div_le_div_of_nonneg_right (add_le_add hA hU) (by norm_num)
      _ = lam^2*(C/(N:ℝ)^2) := by unfold C; field_simp [hLam.ne']; ring
  · have he (x : Tape M N t) : lam^2*(e x)^2 ≤ (u x)^2 := by
      rw [hs,mul_pow]
      exact mul_le_mul_of_nonneg_right (hL0 x) (sq_nonneg _)
    have hEM := P.mono he
    rw [Law.mean_mul] at hEM
    have hE : P.mean (fun x => (e x)^2) ≤ (2*(t:ℝ)*H^2/(N:ℝ))/lam^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hLam)).2
      rw [mul_comm]
      exact hEM.trans hQ
    have hp (x : Tape M N t) : (e x+u x)^2 ≤ 2*((e x)^2+(u x)^2) := by
      nlinarith only [sq_nonneg (e x-u x)]
    have hh := P.mono hp
    rw [Law.mean_mul, Law.mean_add] at hh
    change P.mean (fun x => (e x+u x)^2) ≤ _
    refine hh.trans ((mul_le_mul_of_nonneg_left (add_le_add hE hQ) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
    unfold K
    ring

theorem scaled_path_mse_tendsto (S : Scheme X M) (hu : S.hi ≤ 1) (t : ℕ) (f : X t → ℝ) :
    Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*S.normMSE (N := n+1) (Nat.succ_pos n) t f) atTop
      (𝓝 (S.varianceCoefficient t (S.centerTest t f))) := by
  let g := S.centerTest t f
  let A (n : ℕ) := ((n+1:ℕ):ℝ)*S.normMSE (N := n+1) (Nat.succ_pos n) t f
  let B (n : ℕ) := ((n+1:ℕ):ℝ)*S.errU (N := n+1) (Nat.succ_pos n) t g
  obtain ⟨C,K,hC,hK,hB⟩ := S.comparison_bounds hu t f
  have hdist : Tendsto (fun n => A n-B n) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hCurv : Tendsto (fun n : ℕ => Real.sqrt ((C*K)/((n+1:ℕ):ℝ))) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp (scalar_over_n_tendsto (C*K)))
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hCurv
    refine Eventually.of_forall fun n => ?_
    let N := n+1
    let hN : 0<N := Nat.succ_pos n
    let P := S.run hN t
    let u := S.estimateU (N := N) t g
    let e := S.pathError (N := N) t f
    have hNR : 0<(N:ℝ) := by exact_mod_cast hN
    have hG : S.gamma t g=0 := S.centerTest_gamma t f
    have hA : A n=(N:ℝ)*P.mean (fun x => (e x)^2) := rfl
    have hD : B n=(N:ℝ)*P.mean (fun x => (u x)^2) := by
      change (N:ℝ)*P.mean (fun x => (u x-S.gamma t g)^2)=_
      rw [hG]
      simp
    rw [Real.dist_eq,sub_zero,hA,hD,←mul_sub,←Law.mean_sub]
    have he (x : Tape M N t) : (e x)^2-(u x)^2=(e x-u x)*(e x+u x) := by ring
    rw [P.mean_congr he,abs_mul,abs_of_pos hNR]
    have hSq := P.cauchy_square (fun x => e x-u x) (fun x => e x+u x)
    have hEx := hB N hN
    have hEx' := mul_le_mul hEx.1 hEx.2 (P.mean_nonneg fun _ => sq_nonneg _) (by positivity : 0 ≤ C/(N:ℝ)^2)
    have hSq' := mul_le_mul_of_nonneg_left (hSq.trans hEx') (sq_nonneg (N:ℝ))
    have hR : (N:ℝ)^2*(C/(N:ℝ)^2*(K/(N:ℝ)))=C*K/(N:ℝ) := by field_simp [hNR.ne']
    rw [hR] at hSq'
    have h : 0 ≤ C*K/(N:ℝ) := by positivity
    apply (Real.le_sqrt (by positivity) h).2
    rw [mul_pow,sq_abs]
    exact hSq'
  have hLim := S.scaled_second_tendsto hu t g
  have h := hdist.add hLim
  simpa only [sub_add_cancel,zero_add,A,B,g] using h

#print axioms scaled_path_mse_tendsto
end Scheme
end
end ParticleGibbs
