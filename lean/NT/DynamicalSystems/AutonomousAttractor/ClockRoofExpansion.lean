import NT.DynamicalSystems.AutonomousAttractor.ClockModes

namespace AutonomousStrange

open Filter Set
open scoped BigOperators Topology
noncomputable section

def clockWeight (q : ℕ → ℕ) (j : ℕ) : ℝ := Real.exp (-(q j : ℝ))

def cosineRoof (q : ℕ → ℕ) (c x : ℝ) : ℝ :=
  1+c*∑' i, clockWeight q i * Real.cos (2*Real.pi*((q i:ℝ)*x))

def roofSum (q : ℕ → ℕ) (β c : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.range N, cosineRoof q c (x+(l:ℝ)*β)

theorem weight_pos (q : ℕ → ℕ) (i : ℕ) : 0<clockWeight q i := Real.exp_pos _

theorem weight_summable {q : ℕ → ℕ} (hq : StrictMono q) : Summable (clockWeight q) :=
  Real.summable_exp_neg_nat.comp_injective hq.injective

theorem weighted_frequency_summable {q : ℕ → ℕ} (hq : StrictMono q) :
    Summable (fun j => (q j:ℝ)*clockWeight q j) := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul 1 (show (0:ℝ)<1 by norm_num)
  exact (by simpa [pow_one,neg_mul] using h :
    Summable (fun i : ℕ => (i:ℝ)*Real.exp (-(i:ℝ)))).comp_injective hq.injective

theorem roofSum_eq {q : ℕ → ℕ} (hq : StrictMono q) (β c : ℝ) (N : ℕ) (x : ℝ) :
    roofSum q β c N x = N+c*∑' i, clockWeight q i * orbitCosine β (q i) N x := by
  let F (l i : ℕ) := clockWeight q i * Real.cos (2*Real.pi*((q i:ℝ)*(x+(l:ℝ)*β)))
  have hF (l : ℕ) : Summable (F l) := Summable.of_norm_bounded (weight_summable hq)
    (fun i => by
      simp only [F,Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos q i)]
      exact mul_le_of_le_one_right (weight_pos q i).le (Real.abs_cos_le_one _))
  have he : (∑ l ∈ Finset.range N, ∑' i, F l i) =
      ∑' i, clockWeight q i*orbitCosine β (q i) N x := by
    rw [← Summable.tsum_finsetSum (fun i _ => hF i)]
    apply tsum_congr
    intro i
    simp [F,orbitCosine,Finset.mul_sum]
  unfold roofSum cosineRoof
  change (∑ l ∈ Finset.range N, (1+c*(∑' i, F l i)))=_
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    ← Finset.mul_sum,he]

theorem weightedOrbit_summable {q : ℕ → ℕ} (hq : StrictMono q) (β x : ℝ) (N : ℕ) :
    Summable (fun i => clockWeight q i*orbitCosine β (q i) N x) := by
  apply Summable.of_norm_bounded ((weight_summable hq).mul_right (N:ℝ))
  intro i
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos q i)]
  exact mul_le_mul_of_nonneg_left (orbitCosine_abs_le β x (q i) N) (weight_pos q i).le

def exponentialTailConstant : ℝ := ∑' n : ℕ, Real.exp (-(n:ℝ))

theorem clockWeight_tail_bound {q : ℕ → ℕ} (hq : StrictMono q) (j : ℕ) :
    (∑' i, clockWeight q (i+j)) ≤ clockWeight q j * exponentialTailConstant := by
  have hsum : Summable (fun i => clockWeight q (i+j)) :=
    (weight_summable hq).comp_injective (fun a b he => Nat.add_right_cancel he)
  have hmono (i : ℕ) : q j+i ≤ q (i+j) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := hq (show i+j < i+1+j by omega)
      omega
  calc
    _ ≤ ∑' i : ℕ, clockWeight q j*Real.exp (-(i:ℝ)) :=
      hsum.tsum_le_tsum (fun i => by
        rw [clockWeight,clockWeight,← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hi : (q j:ℝ)+i ≤ q (i+j) := by exact_mod_cast hmono i
        linarith) (Real.summable_exp_neg_nat.mul_left _)
    _ = _ := tsum_mul_left

theorem orbitTail_bound {q : ℕ → ℕ} (hq : StrictMono q) (β x : ℝ) (N j : ℕ) :
    |∑' i, clockWeight q (i+j)*orbitCosine β (q (i+j)) N x| ≤
      (N:ℝ)*clockWeight q j*exponentialTailConstant := by
  let f (i : ℕ) := clockWeight q (i+j)*orbitCosine β (q (i+j)) N x
  let b (i : ℕ) := (N:ℝ)*clockWeight q (i+j)
  have hb : Summable b := ((weight_summable hq).comp_injective
    (fun a b he => Nat.add_right_cancel he)).mul_left _
  have hw (i : ℕ) : ‖f i‖ ≤ b i := by
    simp only [f,b,Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos q _),mul_comm (N:ℝ)]
    exact mul_le_mul_of_nonneg_left (orbitCosine_abs_le β x _ N) (weight_pos q _).le
  have hf := Summable.of_nonneg_of_le (fun i => norm_nonneg (f i)) hw hb
  calc
    _ = ‖∑' i, f i‖ := rfl
    _ ≤ ∑' i, ‖f i‖ := norm_tsum_le_tsum_norm hf
    _ ≤ ∑' i, b i := hf.tsum_le_tsum hw hb
    _ = (N:ℝ)*(∑' i, clockWeight q (i+j)) := tsum_mul_left
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (clockWeight_tail_bound hq j) (Nat.cast_nonneg _)

/-- The return-time proof needs just these arithmetic conditions on the
frequencies, winding errors and return times. They are kept separate
from the analytic mode estimates. -/
structure ClockReturnData where
  beta : ℝ
  q : ℕ → ℕ
  N : ℕ → ℕ
  nearest : ℕ → ℤ
  wind : ℕ → ℤ
  q_strict : StrictMono (α := ℕ) (β := ℕ) q
  q_pos : ∀ j, 0 < q j
  older_denominator : ∀ j i : ℕ, i < j →
    ((q j:ℝ))⁻¹ ≤ ‖clockCharacter ((q i:ℝ)*beta)-1‖
  amplitude : Tendsto (fun j => (N j:ℝ)*clockWeight q j) atTop (𝓝 1)
  return_error : Tendsto (fun j => (q j:ℝ)*|(N j:ℝ)*beta-wind j|) atTop (𝓝 0)
  resonance_error : Tendsto (fun j => (N j:ℝ)*|(q j:ℝ)*beta-nearest j|) atTop (𝓝 0)
  gap : Tendsto (fun j => (q (j+1):ℝ)-(q j:ℝ)) atTop atTop

namespace ClockReturnData

def weightedFrequency (d : ClockReturnData) : ℝ :=
  ∑' i, (d.q i:ℝ)*clockWeight d.q i

def olderError (d : ClockReturnData) (j : ℕ) : ℝ :=
  (2*Real.pi*((d.q j:ℝ)*|(d.N j:ℝ)*d.beta-d.wind j|))*d.weightedFrequency

def resonanceError (d : ClockReturnData) (j : ℕ) : ℝ :=
  2*Real.pi*((d.N j:ℝ)*clockWeight d.q j)*((d.N j:ℝ)*|(d.q j:ℝ)*d.beta-d.nearest j|)

def tailError (d : ClockReturnData) (j : ℕ) : ℝ :=
  (d.N j:ℝ)*clockWeight d.q (j+1)*exponentialTailConstant

theorem older_bound (d : ClockReturnData) (j : ℕ) (x : ℝ) :
    |∑ i ∈ Finset.range j, clockWeight d.q i*orbitCosine d.beta (d.q i) (d.N j) x|
      ≤ d.olderError j := by
  let u := 2*Real.pi*((d.q j:ℝ)*|(d.N j:ℝ)*d.beta-d.wind j|)
  have hu : 0≤u := by dsimp [u]; positivity
  calc
    _ ≤ ∑ i ∈ Finset.range j, |clockWeight d.q i*orbitCosine d.beta (d.q i) (d.N j) x| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ Finset.range j, u*((d.q i:ℝ)*clockWeight d.q i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hq : (0:ℝ)<d.q j := by exact_mod_cast d.q_pos j
      have ho := older_mode_bound d.beta x ((d.q j:ℝ)⁻¹) (d.q i) (d.N j) (d.wind j)
        (inv_pos.mpr hq) (d.older_denominator j i (Finset.mem_range.mp hi))
      rw [div_inv_eq_mul] at ho
      rw [abs_mul,abs_of_pos (weight_pos _ _)]
      refine (mul_le_mul_of_nonneg_left ho (weight_pos _ _).le).trans_eq ?_
      unfold u
      ring
    _ ≤ d.olderError j := by
      unfold olderError weightedFrequency
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hu
      exact (weighted_frequency_summable d.q_strict).sum_le_tsum _ (fun i _ => mul_nonneg (Nat.cast_nonneg _) (weight_pos d.q i).le)

theorem resonant_bound (d : ClockReturnData) (j : ℕ) (x : ℝ) :
    |clockWeight d.q j * orbitCosine d.beta (d.q j) (d.N j) x -
      Real.cos (2*Real.pi*((d.q j:ℝ)*x))| ≤
      d.resonanceError j+|(d.N j:ℝ)*clockWeight d.q j-1| := by
  let w := clockWeight d.q j
  let a := Real.cos (2*Real.pi*((d.q j:ℝ)*x))
  let B := orbitCosine d.beta (d.q j) (d.N j) x
  have hres := resonant_mode_bound d.beta x (d.q j) (d.N j) (d.nearest j)
  change |w*B-a|≤_
  rw [show w*B-a=w*(B-(d.N j:ℝ)*a)+((d.N j:ℝ)*w-1)*a by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (weight_pos _ _)]
    exact (mul_le_mul_of_nonneg_left hres (weight_pos _ _).le).trans_eq (by
      unfold resonanceError
      ring)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem tail_tendsto_zero (d : ClockReturnData) :
    Tendsto d.tailError atTop (𝓝 0) := by
  have h := (d.amplitude.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp d.gap)).mul_const
    exponentialTailConstant
  simp only [mul_zero,zero_mul] at h
  apply h.congr
  intro j
  simp only [Function.comp_apply, tailError, clockWeight]
  rw [mul_assoc (d.N j : ℝ),← Real.exp_add]
  congr 2 <;> ring

/-- The uniform cosine return-time expansion of the literal infinite roof.
The error bound is a single sequence independent of the phase x. -/
theorem roof_uniform_return_profile (d : ClockReturnData) (c : ℝ) :
    ∃ E : ℕ→ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ j x,
      |roofSum d.q d.beta c (d.N j) x-((d.N j:ℝ)+c*Real.cos (2*Real.pi*((d.q j:ℝ)*x)))|
        ≤ E j := by
  let E (j : ℕ) := |c| * (d.olderError j + (d.resonanceError j+|(d.N j:ℝ)*clockWeight d.q j-1|)
    +d.tailError j)
  refine ⟨E,?_ ,?_⟩
  · have hO : Tendsto d.olderError atTop (𝓝 0) := by
      simpa only [olderError,mul_zero,zero_mul] using
        (d.return_error.const_mul (2*Real.pi)).mul_const d.weightedFrequency
    have hR : Tendsto d.resonanceError atTop (𝓝 0) := by
      simpa only [resonanceError,mul_zero] using
        (d.amplitude.const_mul (2*Real.pi)).mul d.resonance_error
    have hA : Tendsto (fun j => |(d.N j:ℝ)*clockWeight d.q j-1|) atTop (𝓝 0) := by
      simpa only [sub_self,abs_zero] using (d.amplitude.sub_const 1).abs
    simpa only [E,zero_add,mul_zero] using
      ((hO.add (hR.add hA)).add d.tail_tendsto_zero).const_mul |c|
  · intro j x
    rw [roofSum_eq d.q_strict]
    let f (i : ℕ) := clockWeight d.q i*orbitCosine d.beta (d.q i) (d.N j) x
    let a := Real.cos (2*Real.pi*((d.q j:ℝ)*x))
    have hs := weightedOrbit_summable d.q_strict d.beta x (d.N j)
    change |((d.N j:ℝ)+c*∑' i, f i)-((d.N j:ℝ)+c*a)|≤_
    have hsplit := hs.sum_add_tsum_nat_add (j+1)
    change (∑ i ∈ Finset.range (j+1), f i)+(∑' i, f (i+(j+1))) = ∑' i, f i at hsplit
    rw [Finset.sum_range_succ] at hsplit
    rw [← hsplit,show (d.N j:ℝ)+c*((∑ i ∈ Finset.range j, f i)+f j+(∑' i, f (i+(j+1))))-
      ((d.N j:ℝ)+c*a) = c*((∑ i ∈ Finset.range j, f i)+(f j-a)+(∑' i, f (i+(j+1)))) by ring,
      abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
    calc
      _ ≤ (|(∑ i ∈ Finset.range j, f i)+(f j-a)|+|∑' i, f (i+(j+1))|) := abs_add_le ..
      _ ≤ _ := add_le_add ((abs_add_le ..).trans
        (add_le_add (d.older_bound j x) (d.resonant_bound j x)))
        (orbitTail_bound d.q_strict d.beta x (d.N j) (j+1))

end ClockReturnData

#print axioms roofSum_eq
#print axioms ClockReturnData.roof_uniform_return_profile

end
end AutonomousStrange
