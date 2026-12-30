import NT.StatisticsAndLearning.GibbsFilter.Odds

namespace ParticleGibbs
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 950000

universe u v
variable {X : ℕ → Type u} {M : ℕ → Type v} [∀ t,Fintype (X t)] [∀ t,Fintype (M t)]

namespace Scheme

def target (S : Scheme X M) (t : ℕ) (f : X t → ℝ) : ℝ := S.gamma t f/S.evidence t

theorem target_eq_gamma (S : Scheme X M) (t : ℕ) (f : X t → ℝ) :
    S.target t f=S.gamma t (fun x => f x/S.evidence t) := by
  have he : (fun x => f x/S.evidence t) = (fun x => (S.evidence t)⁻¹*f x) := by
    funext x; rw [div_eq_mul_inv,mul_comm]
  rw [he,S.gamma_mul,target,div_eq_mul_inv,mul_comm]

theorem target_abs (S : Scheme X M) (t : ℕ) (f : X t → ℝ) (h : ∀ x, |f x| ≤ 1) :
    |S.target t f| ≤ 1 := by
  have hz := S.evidence_pos t
  unfold target
  rw [abs_div,abs_of_pos hz,div_le_one hz]
  apply abs_le.2
  constructor
  · have hl : ∀ x, (-1:ℝ)*1 ≤ f x := fun x => by simpa using (abs_le.mp (h x)).1
    have hm := S.gamma_mono t hl
    rw [gamma_mul] at hm
    change (-1:ℝ)*S.evidence t ≤ S.gamma t f at hm
    simpa using hm
  · exact S.gamma_mono t (fun x => (abs_le.mp (h x)).2)

theorem empirical_abs {A : Type*} {N : ℕ} (hN : 0<N) (x : Fin N → A) (f : A → ℝ)
    (h : ∀ a, |f a| ≤ 1) : |empirical x f| ≤ 1 := by
  apply abs_le.2
  constructor
  · have hl := average_mono (f := fun _ : Fin N => (-1:ℝ)) (g := fun i => f (x i))
      (fun i => (abs_le.mp (h (x i))).1)
    rw [average_const hN] at hl
    exact hl
  · have hu := average_mono (f := fun i => f (x i)) (g := fun _ : Fin N => 1)
      (fun i => (abs_le.mp (h (x i))).2)
    rw [average_const hN] at hu
    exact hu

theorem estimateU_scaled (S : Scheme X M) {N : ℕ} (t : ℕ) (f : X t → ℝ)
    (x : Tape M N t) :
    S.estimateU t (fun y => f y/S.evidence t) x =
      (S.weightProduct t x/S.evidence t)*empirical (S.particles t x) f := by
  unfold estimateU empirical
  simp_rw [div_eq_mul_inv, mul_comm (_ : ℝ) ((S.evidence t)⁻¹)]
  rw [average_mul]
  ring

theorem ratio_pointwise {a f μ : ℝ} (ha : 0<a) (hf : |f| ≤ 1) (hμ : |μ| ≤ 1) :
    (f-μ)^2 ≤ 8*(a*f-μ)^2+16*(a-1)^2 := by
  by_cases h : (1/2:ℝ) ≤ a
  · have hB : (1:ℝ) ≤ 4*a^2 := by nlinarith only [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ a+1/2 by linarith)]
    have h' := mul_le_mul_of_nonneg_right hB (sq_nonneg (f-μ))
    have hm : (μ*(a-1))^2 ≤ (a-1)^2 := by
      have e := pow_le_pow_left₀ (abs_nonneg μ) hμ 2
      rw [sq_abs] at e
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by simpa using e)
    have hk := sq_nonneg ((a*f-μ)+μ*(a-1))
    nlinarith only [h',hm,hk,sq_nonneg (a-1)]
  · have hD : |f-μ| ≤ 2 := by
      have h' := abs_sub f μ
      linarith only [h',hf,hμ]
    have hD' := pow_le_pow_left₀ (abs_nonneg _) hD 2
    rw [sq_abs] at hD'
    have he := mul_nonneg (show 0 ≤ 1/2-a by linarith) (show 0 ≤ 3/2-a by linarith)
    nlinarith only [hD',he,sq_nonneg (a*f-μ)]

def normMSE (S : Scheme X M) {N : ℕ} (hN : 0<N) (t : ℕ) (f : X t → ℝ) : ℝ :=
  (S.run hN t).mean (fun x => (empirical (S.particles t x) f-S.target t f)^2)

theorem normalized_bound_raw (S : Scheme X M) {N : ℕ} (hN : 0<N) {B : ℝ} (hB : 0 ≤ B)
    (hC : ∀ t, S.Controlled B t (S.normer t))
    (t : ℕ) (f : X t → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hg : S.Controlled B t (fun x => f x/S.evidence t)) :
    S.normMSE hN t f  ≤  24*((1+S.penalty B/(N:ℝ))^t-1) := by
  have hA := S.uniform_second hN hB hC t _ hg
  have hB' := S.uniform_second hN hB hC t _ (hC t)
  have he (x : Tape M N t) :
      (empirical (S.particles t x) f-S.target t f)^2  ≤
        8*(S.estimateU t (fun y => f y/S.evidence t) x-S.gamma t (fun y => f y/S.evidence t))^2+
        16*(S.estimateU t (S.normer t) x-S.gamma t (S.normer t))^2 := by
    rw [estimateU_scaled,normer_sample S hN,normer_exact,←target_eq_gamma]
    exact ratio_pointwise (div_pos (S.weightProduct_pos hN t x) (S.evidence_pos t))
      (empirical_abs hN (S.particles t x) f hf) (S.target_abs t f hf)
  have hh := (S.run hN t).mono he
  rw [Law.mean_add,Law.mean_mul,Law.mean_mul] at hh
  change S.normMSE hN t f  ≤
    8*S.errU hN t (fun y => f y/S.evidence t)+16*S.errU hN t (S.normer t) at hh
  linarith only [hh,hA,hB']

theorem power_error_bound {D : ℝ} (hD : 0 ≤ D) {t N : ℕ} (hN : 0<N) (ht : t ≤ N) :
    (1+D/(N:ℝ))^t-1 ≤ D*Real.exp D*(t:ℝ)/(N:ℝ) := by
  let a := D/(N:ℝ)
  have ha : 0 ≤ a := div_nonneg hD (Nat.cast_nonneg _)
  have htR : (t:ℝ) ≤ (N:ℝ) := by exact_mod_cast ht
  have hNR : 0<(N:ℝ) := by exact_mod_cast hN
  have hTa : a*t ≤ D := by
    unfold a
    rw [div_mul_eq_mul_div, div_le_iff₀ hNR]
    exact mul_le_mul_of_nonneg_left htR hD
  have hT0 : 0 ≤ a*t := mul_nonneg ha (Nat.cast_nonneg _)
  have h₁ : (1+a)^t≤Real.exp (a*t) := by
    have hh : 1+a ≤ Real.exp a := by simpa [add_comm] using Real.add_one_le_exp a
    exact (pow_le_pow_left₀ (by positivity) hh t).trans_eq
      (by rw [mul_comm a (t:ℝ),Real.exp_nat_mul])
  have h₂ : 1-Real.exp (-(a*t)) ≤ a*t := by linarith [Real.add_one_le_exp (-(a*t))]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (a*t)).le
  rw [mul_sub,mul_one,←Real.exp_add,add_neg_cancel,Real.exp_zero] at h₃
  have h₄ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hTa) hT0
  have h := (sub_le_sub_right h₁ 1).trans (h₃.trans h₄)
  exact h.trans_eq (by unfold a; ring)

theorem normalized_bound (S : Scheme X M) {N : ℕ} (hN : 0<N) {B : ℝ} (hB : 0 ≤ B)
    (hC : ∀ t, S.Controlled B t (S.normer t))
    (t : ℕ) (f : X t → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hg : S.Controlled B t (fun x => f x/S.evidence t)) :
    S.normMSE hN t f  ≤  32*(1+S.penalty B*Real.exp (S.penalty B))*(t:ℝ)/(N:ℝ) := by
  let D := S.penalty B
  have hD : 0 ≤ D := S.penalty_nonneg B
  have h0 : 0  ≤  D*Real.exp D := mul_nonneg hD (Real.exp_pos _).le
  have ht0 : 0  ≤  (t:ℝ)/(N:ℝ) := by positivity
  by_cases hTN : t ≤ N
  · have hV := S.normalized_bound_raw hN hB hC t f hf hg
    have h1 := power_error_bound hD hN hTN
    change S.normMSE hN t f  ≤  24*((1+D/(N:ℝ))^t-1) at hV
    change _  ≤  32*(1+D*Real.exp D)*(t:ℝ)/(N:ℝ)
    calc
      _  ≤  24*((1+D/(N:ℝ))^t-1) := hV
      _  ≤  24*(D*Real.exp D*(t:ℝ)/(N:ℝ)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (24*(D*Real.exp D))*((t:ℝ)/(N:ℝ)) := by ring
      _ ≤ (32*(1+D*Real.exp D))*((t:ℝ)/(N:ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [h0]) ht0
      _ = _ := by ring
  · have hZ : S.normMSE hN t f ≤ 4 := by
      unfold normMSE
      rw [←(S.run hN t).mean_const (4:ℝ)]
      apply Law.mono
      intro x
      have he := abs_sub (empirical (S.particles t x) f) (S.target t f)
      have hA := empirical_abs hN (S.particles t x) f hf
      have hT := S.target_abs t f hf
      have hh := pow_le_pow_left₀ (abs_nonneg _)
        (by linarith only [he,hA,hT] : |empirical (S.particles t x) f-S.target t f| ≤ 2) 2
      norm_num [sq_abs] at hh
      exact hh
    have htN : (1:ℝ) ≤ (t:ℝ)/(N:ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hN),one_mul]
      exact_mod_cast (show N ≤ t by omega)
    change _  ≤  32*(1+D*Real.exp D)*(t:ℝ)/(N:ℝ)
    rw [mul_div_assoc]
    have hV := mul_le_mul (show (4:ℝ) ≤ 32*(1+D*Real.exp D) by linarith only [h0])
      htN zero_le_one (by linarith only [h0])
    rw [mul_one] at hV
    exact hZ.trans hV

end Scheme
end
end ParticleGibbs
