import NT.DynamicalSystems.AutonomousAttractor.ClockProfile

namespace AutonomousStrange

open Filter Set
open scoped BigOperators Topology

noncomputable section

/-- The character of the additive circle, evaluated on a real lift. -/
def clockCharacter (x : ℝ) : ℂ := Complex.exp (Complex.I * (↑(2*Real.pi*x) : ℂ))

theorem clockCharacter_norm (x : ℝ) : ‖clockCharacter x‖=1 := by
  rw [clockCharacter, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem clockCharacter_re (x : ℝ) : (clockCharacter x).re = Real.cos (2*Real.pi*x) := by
  rw [clockCharacter,mul_comm]
  exact Complex.exp_ofReal_mul_I_re _

theorem clockCharacter_add (x y : ℝ) :
    clockCharacter (x+y) = clockCharacter x * clockCharacter y := by
  unfold clockCharacter
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem clockCharacter_nat (x : ℝ) (n : ℕ) :
    clockCharacter ((n:ℝ)*x) = clockCharacter x ^ n := by
  unfold clockCharacter
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem clockCharacter_int (m : ℤ) : clockCharacter (m:ℝ)=1 := by
  unfold clockCharacter
  rw [← Complex.exp_int_mul_two_pi_mul_I m]
  push_cast
  ring_nf

theorem clockCharacter_sub_int (x : ℝ) (m : ℤ) :
    clockCharacter (x-m)=clockCharacter x := by
  have he := clockCharacter_add (x-m) m
  rw [sub_add_cancel,clockCharacter_int,mul_one] at he
  exact he.symm

theorem clockCharacter_lipschitz (x y : ℝ) :
    ‖clockCharacter x-clockCharacter y‖≤2*Real.pi*|x-y| := by
  have he : clockCharacter x=clockCharacter y*clockCharacter (x-y) := by
    rw [← clockCharacter_add]
    congr 1
    ring
  rw [he,← mul_sub_one, norm_mul,clockCharacter_norm,one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(x-y))).trans_eq ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]

/-- A real cosine mode summed along a finite orbit segment. -/
def orbitCosine (β : ℝ) (q N : ℕ) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.range N, Real.cos (2*Real.pi*((q:ℝ)*(x+(l:ℝ)*β)))

theorem orbitCosine_complex (β : ℝ) (q N : ℕ) (x : ℝ) :
    orbitCosine β q N x =
    (clockCharacter ((q:ℝ)*x) * ∑ l ∈ Finset.range N, clockCharacter ((q:ℝ)*β)^l).re := by
  unfold orbitCosine
  rw [Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← clockCharacter_nat, ← clockCharacter_add, clockCharacter_re]
  ring_nf

/-- If (Nβ) lies near an integer, the numerator of the geometric sum
for each older mode is small. The denominator belongs to that older mode,
not to the return mode. -/
theorem older_mode_bound (β x D : ℝ) (q N : ℕ) (m : ℤ)
    (hD : 0<D) (hmode : D ≤ ‖clockCharacter ((q:ℝ)*β)-1‖) :
    |orbitCosine β q N x|≤ (2*Real.pi*(q:ℝ)*|(N:ℝ)*β-m|)/D := by
  let z := clockCharacter ((q:ℝ)*β)
  let S := ∑ l ∈ Finset.range N, z^l
  have hsum : S*(z-1)=z^N-1 := geom_sum_mul z N
  have hnorm := congrArg norm hsum
  rw [norm_mul] at hnorm
  have hnum : ‖z^N-1‖≤2*Real.pi*(q:ℝ)*|(N:ℝ)*β-m| := by
    have hz : z^N=clockCharacter ((q:ℝ)*((N:ℝ)*β-m)) := by
      have he := clockCharacter_sub_int ((N:ℝ)*((q:ℝ)*β)) ((q:ℤ)*m)
      unfold z
      rw [← clockCharacter_nat,← he]
      congr 1
      push_cast
      ring
    rw [hz, ← show clockCharacter 0=1 by simp [clockCharacter]]
    have h := clockCharacter_lipschitz ((q:ℝ)*((N:ℝ)*β-m)) 0
    rw [sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
    convert h using 1; ring
  have hS : ‖S‖ ≤ (2*Real.pi*(q:ℝ)*|(N:ℝ)*β-m|)/D := by
    apply (le_div_iff₀ hD).mpr
    exact (mul_le_mul_of_nonneg_left hmode (norm_nonneg S)).trans (hnorm.trans_le hnum)
  rw [orbitCosine_complex]
  refine (Complex.abs_re_le_norm _).trans ?_
  change ‖clockCharacter ((q:ℝ)*x)* S‖≤_
  rw [norm_mul,clockCharacter_norm,one_mul]
  exact hS

/-- The return mode stays nearly in phase throughout the whole orbit
segment; the total unweighted error is at most 2π N² times its winding error. -/
theorem resonant_mode_bound (β x : ℝ) (q N : ℕ) (m : ℤ) :
    |orbitCosine β q N x-(N:ℝ)*Real.cos (2*Real.pi*((q:ℝ)*x))|
      ≤ 2*Real.pi*(N:ℝ)^2*|(q:ℝ)*β-m| := by
  have hterm (l : ℕ) (hl : l∈Finset.range N) :
      |Real.cos (2*Real.pi*((q:ℝ)*(x+(l:ℝ)*β)))-
          Real.cos (2*Real.pi*((q:ℝ)*x))|
      ≤ 2*Real.pi*(N:ℝ)*|(q:ℝ)*β-m| := by
    rw [← clockCharacter_re, ← clockCharacter_re, ← Complex.sub_re]
    apply (Complex.abs_re_le_norm _).trans
    rw [← clockCharacter_sub_int _ ((l:ℤ)*m)]
    refine (clockCharacter_lipschitz _ _).trans ?_
    have he : (q:ℝ)*(x+(l:ℝ)*β)-↑((l:ℤ)*m)-(q:ℝ)*x =
        (l:ℝ)*((q:ℝ)*β-m) := by push_cast; ring
    rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have hlo : (l:ℝ) ≤ (N:ℝ) := by exact_mod_cast (Finset.mem_range.mp hl).le
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo (abs_nonneg _))
        (by positivity : 0≤2*Real.pi)
  unfold orbitCosine
  rw [← show (∑ _ ∈ Finset.range N, Real.cos (2*Real.pi*((q:ℝ)*x))) =
      (N:ℝ)*Real.cos (2*Real.pi*((q:ℝ)*x)) by simp [nsmul_eq_mul],
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ l ∈ Finset.range N, |Real.cos (2*Real.pi*((q:ℝ)*(x+(l:ℝ)*β)))-
        Real.cos (2*Real.pi*((q:ℝ)*x))| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ ∈ Finset.range N, 2*Real.pi*(N:ℝ)*|(q:ℝ)*β-m| :=
      Finset.sum_le_sum hterm
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

theorem orbitCosine_abs_le (β x : ℝ) (q N : ℕ) : |orbitCosine β q N x|≤N := by
  calc
    _ ≤ ∑ l ∈ Finset.range N, |Real.cos (2*Real.pi*((q:ℝ)*(x+(l:ℝ)*β)))| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ ∈ Finset.range N, (1:ℝ) := Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _
    _ = _ := by simp

#print axioms older_mode_bound
#print axioms resonant_mode_bound

end
end AutonomousStrange
