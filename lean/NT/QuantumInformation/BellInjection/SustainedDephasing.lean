import NT.QuantumInformation.BellInjection.PhysicalMixedState

open scoped Classical
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d]

def collectiveScale (γ : ℝ) (n : ℕ) : ℝ := γ/Real.sqrt n

/-- For a prescribed fraction c of hidden spectators, this is the
uniform upper bound on the off-diagonal Bell phase factor. -/
def dephasingEnvelope (γ T c : ℝ) : ℝ :=
  Real.exp (-c*(γ*T)^2/(2*(d:ℝ)^4))

lemma dephasingEnvelope_nonneg (γ T c : ℝ) : 0 ≤ dephasingEnvelope d γ T c :=
  (Real.exp_pos _).le

/-- With g=γ/√n and at least a fraction c of the spectators hidden,
the exponential bound is independent of n throughout the time window. -/
theorem fractional_dephasing {J : Type*} [Fintype J] (m n : ℕ) [NeZero m]
    {γ T t : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ T) (ht₀ : T ≤ t) (ht₁ : t ≤ 2*T)
    (hn : 0 < n) (hsize : (4*γ*T)^2 ≤ (n:ℝ)) {c : ℝ} (hU : c*(n:ℝ) ≤ (Fintype.card J:ℝ))
    (visible : ℝ) (u v : BellLabel d) (huv : u≠v) :
    ‖mixedBlockFactor d J m (collectiveScale γ n) t visible u v‖ ≤ dephasingEnvelope d γ T c := by
  unfold dephasingEnvelope
  let N : ℝ := n
  let g := collectiveScale γ n
  let b : ℝ := Fintype.card J
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hroot : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hg : 0 ≤ g := div_nonneg hγ hroot.le
  have hD : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hstep : 4*g*T ≤ 1 := by
    change 4*(γ/Real.sqrt N)*T ≤ 1
    have h := (Real.le_sqrt (by positivity) hN.le).mpr hsize
    rw [show 4*(γ/Real.sqrt N)*T=(4*γ*T)/Real.sqrt N by ring]
    exact (div_le_one hroot).mpr h
  have hhidden : c*N ≤ b := hU
  have hscale : (g*T)^2=(γ*T)^2/N := by
    change (γ/Real.sqrt N*T)^2=(γ*T)^2/N
    rw [show γ/Real.sqrt N*T=(γ*T)/Real.sqrt N by ring,div_pow,Real.sq_sqrt hN.le]
  refine (mixedBlockFactor_offdiag_bound d m visible hg hT ht₀ ht₁ hstep u v huv).trans ?_
  apply Real.exp_le_exp.mpr
  change -b*(g*T)^2/(2*(d:ℝ)^4)≤_
  rw [hscale]
  have hcoeff : c*(γ*T)^2 ≤ b*((γ*T)^2/N) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hN).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hhidden (sq_nonneg (γ*T))]
  calc
    _ = -(b*((γ*T)^2/N))/(2*(d:ℝ)^4) := by ring
    _ ≤ -(c*(γ*T)^2)/(2*(d:ℝ)^4) :=
      div_le_div_of_nonneg_right (neg_le_neg hcoeff) (by positivity)
    _ = _ := by ring

/-- With g=γ/√n, if at least half the original spectators are hidden,
the bound is independent of n throughout the time window. -/
theorem near_half_dephasing {J : Type*} [Fintype J] (m n : ℕ) [NeZero m]
    {γ T t : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ T) (ht₀ : T ≤ t) (ht₁ : t ≤ 2*T)
    (hn : 0 < n) (hsize : (4*γ*T)^2 ≤ (n:ℝ)) (hU : n ≤ 2*Fintype.card J)
    (visible : ℝ) (u v : BellLabel d) (huv : u≠v) :
    ‖mixedBlockFactor d J m (collectiveScale γ n) t visible u v‖ ≤ Real.exp (-(γ*T)^2/(4*(d:ℝ)^4)) := by
  have hJ : (n:ℝ) ≤ 2*(Fintype.card J:ℝ) := by exact_mod_cast hU
  have h := fractional_dephasing d m n hγ hT ht₀ ht₁ hn hsize
    (c := 1/2) (show (1/2:ℝ)*(n:ℝ) ≤ (Fintype.card J:ℝ) by linarith) visible u v huv
  rwa [dephasingEnvelope,show -(1/2:ℝ)*(γ*T)^2/(2*(d:ℝ)^4) =
    -(γ*T)^2/(4*(d:ℝ)^4) by ring] at h

/-- Any prescribed scalar dephasing tolerance holds on a fixed window,
uniformly for all large systems and all hidden subsets of size ≥n/2. -/
theorem fixed_dimension_dephasing_window (γ ε : ℝ) (hγ : 0 < γ) (hε : 0<ε) :
    ∃ T>0, ∃ n₀ : ℕ, ∀ n≥n₀, ∀ (J : Type) [Fintype J] (m : ℕ) [NeZero m],
      n ≤ 2*Fintype.card J → ∀ t∈Set.Icc T (2*T), ∀ visible u v, u≠v →
        ‖mixedBlockFactor d J m (collectiveScale γ n) t visible u v‖≤ε := by
  let L := max 1 (-Real.log ε)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  let T := 2*(d:ℝ)^2*Real.sqrt L/γ
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hT : 0 < T := by unfold T; positivity
  have hA : γ*T=2*(d:ℝ)^2*Real.sqrt L := by
    unfold T
    rw [←mul_div_assoc,mul_comm γ,mul_div_cancel_right₀ _ hγ.ne']
  have hB : (γ*T)^2/(4*(d:ℝ)^4)=L := by
    rw [hA,mul_pow,Real.sq_sqrt hL.le]
    field_simp [hd.ne']
    <;> ring
  have hC : Real.exp (-(γ*T)^2/(4*(d:ℝ)^4))≤ε := by
    rw [neg_div,hB]
    exact (Real.exp_le_exp.mpr (by have hh := le_max_right (1:ℝ) (-Real.log ε); linarith)).trans_eq
      (Real.exp_log hε)
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge (max (1:ℝ) ((4*γ*T)^2))
  refine ⟨T,hT,n₀,?_⟩
  intro n hn J _ m _ hhidden t ht visible u v huv
  have hn' : max (1:ℝ) ((4*γ*T)^2) ≤ (n:ℝ) := hn₀.trans (Nat.cast_le.mpr hn)
  have hlarge : (4*γ*T)^2 ≤ (n:ℝ) := (le_max_right _ _).trans hn'
  have hnPos : 0 < n := Nat.cast_pos.mp (zero_lt_one.trans_le ((le_max_left _ _).trans hn'))
  exact (near_half_dephasing d m n hγ.le hT.le ht.1 ht.2 hnPos hlarge hhidden visible u v huv).trans hC

#print axioms fractional_dephasing
#print axioms near_half_dephasing
#print axioms fixed_dimension_dephasing_window

end
end FastScramblers
