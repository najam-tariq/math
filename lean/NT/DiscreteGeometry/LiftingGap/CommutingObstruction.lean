import NT.DiscreteGeometry.LiftingGap.RealFourier

namespace CohnElkies
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

def forward (f : ℝ → ℝ) (x : ℝ) : ℝ := f (x+1)-f x

def fd : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | k+1, f => forward (fd k f)

def cd : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | k+1, f => fun x => 2*cd k f x-cd k f (x-1)-cd k f (x+1)

def periodicMultiplier (x : ℝ) : ℝ := 4*(Real.sin (Real.pi*x))^2

theorem forward_tendsto {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (forward f) atTop (𝓝 0) := by
  simpa only [forward,Function.comp_def,sub_self] using
    (hf.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub hf

theorem fd_forward (n : ℕ) (f : ℝ → ℝ) : fd n (forward f)=fd (n+1) f := by
  induction n with
  | zero => rfl
  | succ n ihn =>
    change forward (fd n (forward f)) = forward (fd (n+1) f)
    rw [ihn]

theorem step_nondec_bound {f : ℝ → ℝ} {x : ℝ} (hX : 0 ≤ x)
    (hstep : ∀ t, 0 ≤ t → f t≤f (t+1)) (hf : Tendsto f atTop (𝓝 0)) : f x≤0 := by
  have hS (n : ℕ) : f x≤f (x+(n:ℝ)) := by
    induction n with
    | zero => simpa
    | succ n hn =>
      rw [Nat.cast_succ,←add_assoc]
      exact hn.trans (hstep _ (add_nonneg hX (Nat.cast_nonneg _)))
  have hU : Tendsto (fun n : ℕ => x+(n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop
  have hT : Tendsto (fun n : ℕ => f (x+(n:ℝ))) atTop (𝓝 0) := hf.comp hU
  exact ge_of_tendsto' hT hS

theorem sign_of_high_difference {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (n : ℕ) (h : ∀ x, 0 ≤ x → 0 ≤ fd n f x) :
    ∀ x, 0 ≤ x → 0 ≤ (-1:ℝ)^n*f x := by
  induction n generalizing f with
  | zero =>
    intro x hx
    simpa [fd] using h x hx
  | succ n ih =>
    have hG : ∀ x, 0 ≤ x → 0 ≤ (-1:ℝ)^n*forward f x := by
      apply ih (forward_tendsto hf)
      simpa only [fd_forward] using h
    intro x hx
    let a := (-1:ℝ)^n
    let F (t : ℝ) := a*f t
    have ht : Tendsto F atTop (𝓝 0) := by
      simpa [F] using (tendsto_const_nhds (x := a)).mul hf
    have hs (t : ℝ) (ht : 0 ≤ t) : F t≤F (t+1) := by
      have h₁ := hG t ht
      change 0 ≤ a*(f (t+1)-f t) at h₁
      change a*f t ≤ a*f (t+1)
      linarith only [h₁]
    have hB := step_nondec_bound hx hs ht
    rw [pow_succ]
    change 0 ≤ (a*(-1))*f x
    change a*f x ≤ 0 at hB
    linarith only [hB]

theorem center_forward (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    cd k f (x+k)=(-1:ℝ)^k*fd (2*k) f x := by
  induction k generalizing x with
  | zero => simp [cd,fd]
  | succ k ih =>
    have he₀ : x+(↑(k+1):ℝ)=(x+1)+(k:ℝ) := by push_cast; ring
    have he₁ : x+(↑(k+1):ℝ)-1=x+(k:ℝ) := by rw [he₀]; ring
    have he₂ : x+(↑(k+1):ℝ)+1=(x+1+1)+(k:ℝ) := by rw [he₀]; ring
    have hNF : 2*(k+1)=2*k+1+1 := by omega
    change 2*cd k f (x+(↑(k+1):ℝ))-cd k f (x+(↑(k+1):ℝ)-1)-
      cd k f (x+(↑(k+1):ℝ)+1) = (-1:ℝ)^(k+1)*fd (2*(k+1)) f x
    rw [he₁,he₂,he₀,ih,ih,ih,hNF]
    simp only [fd,forward,pow_succ]
    ring

theorem cd_cont (k : ℕ) {f : ℝ → ℝ} (hc : Continuous f) : Continuous (cd k f) := by
  induction k with
  | zero => exact hc
  | succ k ih => unfold cd; fun_prop

theorem cd_tail_of_multiplied_sign {f : ℝ → ℝ} (hf : Continuous f) {k : ℕ} (hk : 0<k)
    (h : ∀ x, 1 ≤ x → 0 ≤ (periodicMultiplier x)^k*cd k f x) :
    ∀ x, 1 ≤ x → 0 ≤ cd k f x := by
  intro x hx
  have ha (y : ℝ) (hy : 1 ≤ y) (he : Real.sin (Real.pi*y)≠0) : 0 ≤ cd k f y := by
    have hp : 0 < (periodicMultiplier y)^k := by
      exact pow_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero he)) _
    by_contra! hn
    exact (not_le_of_gt (mul_neg_of_pos_of_neg hp hn)) (h y hy)
  by_cases he : Real.sin (Real.pi*x)=0
  · let u (n : ℕ) := ((n:ℝ)+2)⁻¹
    have hu (n : ℕ) : 0<u n := by dsimp [u]; positivity
    have hU (n : ℕ) : u n<1 := by
      apply (inv_lt_one₀ (by positivity : 0<(n:ℝ)+2)).2
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hTR : Tendsto u atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have hXR : Tendsto (fun n => x+u n) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add hTR
    have hcos : Real.cos (Real.pi*x)≠0 := by
      intro hh
      have h := Real.sin_sq_add_cos_sq (Real.pi*x)
      rw [he,hh] at h
      norm_num at h
    have hsep (n : ℕ) : Real.sin (Real.pi*(x+u n))≠0 := by
      rw [mul_add,Real.sin_add,he,zero_mul,zero_add]
      exact mul_ne_zero hcos
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hu n)) (by nlinarith [hU n,Real.pi_pos])).ne'
    have hZ : Tendsto (fun n : ℕ => cd k f (x+u n)) atTop (𝓝 (cd k f x)) :=
      (cd_cont k hf).continuousAt.tendsto.comp hXR
    exact ge_of_tendsto' hZ (fun n => ha (x+u n) (by linarith [hu n]) (hsep n))
  · exact ha x hx he

theorem commuting_operator_failure {p : ℝ → ℝ} (hp : Integrable p) (hc : Continuous p)
    (he : Function.Even p) (hd : Tendsto p atTop (𝓝 0))
    (hF : realTransform p 0= -p 0) {k : ℕ} (hk : 0<k)
    (hG : ∀ x, 1 ≤ x → 0 ≤ (periodicMultiplier x)^k*cd k p x) :
    p=0 := by
  have hD := cd_tail_of_multiplied_sign hc hk hG
  let a := (-1:ℝ)^k
  let f (x : ℝ) := a*p x
  have hFD (n : ℕ) : fd n f = fun x => a*fd n p x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext x
      simp only [fd,forward,ih]
      ring
  have ht : Tendsto f atTop (𝓝 0) := by simpa [f] using (tendsto_const_nhds (x := a)).mul hd
  have hH (x : ℝ) (hx : 0 ≤ x) : 0 ≤ fd (2*k) f x := by
    rw [hFD]
    change 0 ≤ (-1:ℝ)^k*fd (2*k) p x
    rw [←center_forward]
    exact hD _ (by
      have : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
      linarith)
  have hPos (x : ℝ) : 0 ≤ f x := by
    have hh (t : ℝ) (ht0 : 0 ≤ t) : 0 ≤ f t := by
      have hf := sign_of_high_difference ht (2*k) hH t ht0
      simpa [pow_mul] using hf
    rcases le_or_gt 0 x with hx|hx
    · exact hh x hx
    · have hN := hh (-x) (by linarith)
      simpa only [f,he x] using hN
  have hInt := hp.const_mul a
  have hD0 : (∫ x, f x)= -f 0 := by
    unfold f
    rw [integral_const_mul]
    have hh : (∫ x, p x) = -p 0 := by simpa [realTransform,cosine] using hF
    rw [hh]
    ring
  have h0 : (∫ x, f x)=0 := by
    have hh : 0 ≤ ∫ x, f x := integral_nonneg (show 0 ≤ f from hPos)
    linarith only [hD0,hPos 0,hh]
  have hAE : f =ᵐ[volume] (0:ℝ → ℝ) :=
    (integral_eq_zero_iff_of_nonneg hPos hInt).1 h0
  have hf0 : f=0 := Measure.eq_of_ae_eq hAE (continuous_const.mul hc) continuous_const
  funext x
  have hh := congrFun hf0 x
  exact (mul_eq_zero.1 hh).resolve_left (pow_ne_zero _ (by norm_num))

#print axioms commuting_operator_failure
end
end CohnElkies
