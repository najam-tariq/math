module

public import Bridge.Residual
public import Bridge.Growth

/-! Remove one full prime-power factor before applying the divisor
estimate. Its reciprocal square root series always costs less than 4. -/
public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted HS.AlmostSimple.BinaryMass
open Real Finset

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem prime_power_term {p : ℕ} (hp : p.Prime) (k : ℕ) : moment (p^k) ≤ 4 := by
  have ht : term p ≤ (3:ℝ)/4 := by
    apply (term_upper (a:=7500) hp.pos (by nlinarith [hp.two_le])).trans
    norm_num
  have he (i : ℕ) : term (p^i) = term p^i := by
    induction i with
    | zero => simp [term]
    | succ i ih => rw [pow_succ,pow_succ,←ih]; simp [term,Real.sqrt_mul,mul_comm]
  unfold moment
  rw [Nat.sum_divisors_prime_pow hp]
  simp_rw [he]
  have hle : (∑ i ∈ Finset.range (k+1), term p^i) ≤ ∑ i ∈ Finset.range (k+1), ((3:ℝ)/4)^i :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (term_nonneg p) ht _
  refine hle.trans ?_
  rw [geom_sum_eq (by norm_num : (3:ℝ)/4 ≠ 1)]
  apply (div_le_iff_of_neg (by norm_num)).mpr
  linarith [pow_pos (by norm_num : (0:ℝ)<3/4) (k+1)]

theorem kernel_moment {X : Type} [Group X] [Finite X] {m : ℕ}
    (hm : ∀ H : Subgroup X, H ≠ ⊤ → m ≤ H.index) :
    (kernelMass X:ℝ)^24 * m^12 ≤ moment (Nat.card X)^24 := by
  have h : (kernelMass X:ℝ) * √(m:ℝ) ≤ moment (Nat.card X) := by
    have hsub : properIndices X ⊆ (Nat.card X).divisors := by
      intro i hi
      obtain ⟨_,U,rfl⟩ := (mem_properIndices X i).mp hi
      exact Nat.mem_divisors.mpr ⟨U.index_dvd_card,Nat.card_pos.ne'⟩
    unfold kernelMass moment
    push_cast
    rw [sum_mul]
    refine (sum_le_sum ?_).trans
      (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => term_nonneg i))
    intro i hi
    obtain ⟨h1,U,rfl⟩ := (mem_properIndices X i).mp hi
    have h0 : (0:ℝ) < U.index := by exact_mod_cast (show 0 < U.index by omega)
    have ht := hm U (fun e => h1.ne' (Subgroup.index_eq_one.mpr e))
    rw [term,div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ h0).mpr
    convert sqrt_le_sqrt (show (m:ℝ) ≤ U.index by exact_mod_cast ht) using 1
    have hr := sqrt_pos.2 h0
    field_simp
    nlinarith [sq_sqrt h0.le]
  have h0 : (0:ℝ) ≤ kernelMass X := by exact_mod_cast kernelMass_nonneg X
  have hb := pow_le_pow_left₀ (by positivity) h 24
  rwa [mul_pow,show (24:ℕ) = 2*12 from rfl,pow_mul (√(m:ℝ)),sq_sqrt (by positivity)] at hb


theorem trimmed {X : Type} [Group X] [Finite X] {m p n t : ℕ}
    (hp : p.Prime) (he : Nat.card X = p^n*t)
    (hm : ∀ H : Subgroup X, H ≠ ⊤ → m ≤ H.index) :
    (kernelMass X:ℝ)^24 * m^12 ≤ 68^24 * (t:ℝ) := by
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h => by
    rw [h,mul_zero] at he
    exact Nat.card_pos.ne' he)
  refine (kernel_moment hm).trans ?_
  rw [he]
  have h := (moment_submul (pow_ne_zero n hp.ne_zero) ht.ne').trans
    (mul_le_mul_of_nonneg_right (prime_power_term hp n) (moment_nonneg t))
  apply (pow_le_pow_left₀ (moment_nonneg _) h 24).trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (moment24 t) (by positivity)).trans_eq (by ring)

#print axioms prime_power_term
#print axioms trimmed

theorem from_trimmed {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hn : ∃ a b : N, ¬Commute a b) (hc : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1)
    {e : ExceptionalFamily} {p f a r n t : ℕ}
    (h : Actual N e p f) (he : groupOrder (p^f) e = p^n*t)
    (ht : t ≤ (p^f)^r) (hr : r ≤ 12*a)
    (hm : ∀ H : Subgroup N, H ≠ ⊤ → (p^f)^a ≤ H.index)
    (hcst : (68 * quotientMassBound (outer e (p^f) f))^24 < ((p^f:ℕ):ℚ)^(12*a-r)) :
    CosetIndexRepetition G := by
  letI := schreier hn
  letI := quotient_solvable_of_outer N hc
  obtain ⟨ha,hs⟩ := parameters h
  have hf := ha.2.1
  have hpos : outer e (p^f) f ≠ 0 := by
    unfold outer
    split <;> cases e <;> simp [automorphismFactor] <;> omega
  apply normal_extension_of_solvable_quotient N hpos
    ((quotient_card_dvd_outer N hc).trans (outer_bound h))
  let b := quotientMassBound (outer e (p^f) f)
  have hp : 0 < p^f := pow_pos ha.1.pos _
  have hc1 : (68 * b)^24 * t < (((p^f)^a:ℕ):ℚ)^12 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by positivity)) ?_
    rw [Nat.cast_pow (p^f) r, Nat.cast_pow (p^f) a]
    refine (mul_lt_mul_of_pos_right hcst (by positivity : (0:ℚ) < ((p^f:ℕ):ℚ)^r)).trans_eq ?_
    rw [←pow_add,Nat.sub_add_cancel hr,mul_comm 12 a,pow_mul]
  have hc2 : (68 * (b:ℝ))^24 * t < (((p^f)^a:ℕ):ℝ)^12 := by exact_mod_cast hc1
  change kernelMass N * b < 1
  by_contra! hbad
  have hb : (1:ℝ) ≤ (kernelMass N:ℝ) * (b:ℝ) := by exact_mod_cast hbad
  have hl := trimmed ha.1 (hs.trans he) hm
  have hm' := mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ (b:ℝ)^24)
  exact (not_le_of_gt hc2) (calc
    _ ≤ ((kernelMass N:ℝ)*b)^24 * (((p^f)^a:ℕ):ℝ)^12 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb)
    _ = _ := by rw [mul_pow]; ring
    _ ≤ _ := hm'
    _ = _ := by ring)
#print axioms from_trimmed

end HS.Classified
