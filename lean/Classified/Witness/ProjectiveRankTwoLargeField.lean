module

public import Witness.ProjectiveRankTwoIndexBound
public import Witness.ProjectiveRankTwoOuterAbelian
public import Witness.DivisorCountCube
public import Witness.ClassicalLog

set_option backward.privateInPublic true

@[expose] public section

open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple.RankTwo

/-- Divisors of a prime-power multiple are obtained from one of f+1
powers times a divisor of the other factor. Overcounting suffices. -/
private theorem cutoff_power_multiple_sum {p f m b : ℕ} (hp : p.Prime) (hm : 0 < m) :
    (((p^f*m).divisors).filter (· ≤ b)).sum id ≤ (f+1)*m.divisors.card*b := by
  let D := (((p^f*m).divisors).filter (· ≤ b))
  let L := (Finset.range (f+1)) ×ˢ m.divisors
  let mulPair (z : ℕ × ℕ) := p^z.1*z.2
  have hsub : D ⊆ L.image mulPair := by
    intro d hd
    have hdvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    obtain ⟨r,s,hr,hs,he⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hr
    exact Finset.mem_image.mpr ⟨(i,s),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Nat.mem_divisors.mpr ⟨hs,hm.ne'⟩⟩,he.symm⟩
  have hcard : D.card ≤ (f+1)*m.divisors.card := by
    have h := (Finset.card_le_card hsub).trans Finset.card_image_le
    simpa [L,Finset.card_product] using h
  calc
    _ ≤ ∑ _ ∈ D, b := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
    _ = D.card*b := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

def rankTwoMassCoefficient (q f : ℕ) : ℕ :=
  let d := (2:ℕ).gcd (q-1)
  d*(f+1)*(d*f)

/-- The sharp coefficient in the cube test uses the actual quotient
mass instead of the coarse integer bound on that mass. -/
def rankTwoRationalCoefficient (q f : ℕ) : ℚ :=
  let d := (2:ℕ).gcd (q-1)
  (d:ℚ)*((f+1:ℕ):ℚ)*quotientMassBound (d*f)

/-- A uniform quantitative test for every finite-field rank-two socle.
The right side grows exponentially in the field exponent, while the
cube on the left only has polynomial growth. -/
theorem pslTwo_extension_of_rational_cube_criterion
    {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]
    (hK : Nat.card K = p^f)
    (hCriterion : (96:ℚ)*(rankTwoRationalCoefficient (Nat.card K) f)^3 < Nat.card K)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G := by
  let q := Nat.card K
  let d := (2:ℕ).gcd (q-1)
  let t := d*f
  let m := (q^2-1)/d
  let c := m.divisors.card
  let A := (f+1)*c*d
  let C := rankTwoRationalCoefficient q f
  have hq : 1 < q := Finite.one_lt_card
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by decide : 0 < 2)
  have hf : 0 < f := by
    by_contra! h
    have he : f = 0 := by omega
    simp [he] at hK
    exact (by omega : q ≠ 1) hK
  have hsquare : (q-1)*(q+1)=q^2-1 := by
    rw [Nat.sub_mul,one_mul,Nat.mul_add,mul_one,pow_two]
    omega
  have hdvd : d ∣ q^2-1 := by
    rw [← hsquare]
    exact (Nat.gcd_dvd_right 2 (q-1)).trans (dvd_mul_right _ _)
  have hmVal : m*d = q^2-1 := Nat.div_mul_cancel hdvd
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    intro hz
    have hq2 := Nat.pow_le_pow_left (show 2 ≤ q by omega) 2
    rw [hz,zero_mul] at hmVal
    norm_num at hq2
    omega)
  have hmLe : m ≤ q^2 := by
    have h := Nat.mul_le_mul_left m (show 1 ≤ d by omega)
    rw [mul_one,hmVal] at h
    exact h.trans (Nat.sub_le _ _)
  have hCard : Nat.card N = q*m :=
    (Nat.card_congr e.toEquiv).trans
      ((pslTwo_card_of_card_pow hK).trans (Nat.mul_div_assoc q hdvd))
  let D := (q*m).divisors.filter (· ≤ d*m)
  have hCover (H : Subgroup N) (hH : H ≠ ⊤) : Nat.card H ∈ D := by
    let H' := H.map e.toMonoidHom
    have hEq : H'.index = H.index := Subgroup.index_map_equiv H e
    have hH' : H' ≠ ⊤ := fun hh =>
      hH (Subgroup.index_eq_one.mp (hEq.symm.trans (Subgroup.index_eq_one.mpr hh)))
    have hi := pslTwo_index_lower_scaled hK H' hH'
    rw [hEq] at hi
    have hI : q ≤ d*H.index := by change q-1 < d*H.index at hi; omega
    have hh := Nat.mul_le_mul_left (Nat.card H) hI
    have hprod : Nat.card H*(d*H.index) = (d*m)*q := by
      calc
        _ = d*(Nat.card H*H.index) := by ac_rfl
        _ = _ := by rw [H.card_mul_index,hCard]; ac_rfl
    rw [hprod] at hh
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨hCard ▸ H.card_subgroup_dvd_card,mul_ne_zero (by omega) hm.ne'⟩,?_⟩
    exact Nat.le_of_mul_le_mul_right hh (by omega : 0 < q)
  have hMass := kernelMass_le_order_sum (X:=N) D hCover
  rw [← Nat.cast_sum,hCard] at hMass
  have hD : D.sum id ≤ A*m := by
    have h := cutoff_power_multiple_sum (f:=f) (b:=d*m) (Fact.out : Nat.Prime p) hm
    change ((p^f*m).divisors.filter (· ≤ d*m)).sum id ≤ _ at h
    rw [← hK] at h
    exact h.trans_eq (by dsimp only [A,c]; ring)
  have hDN : ((D.sum id:ℕ):ℚ) ≤ (A:ℚ)*m := by exact_mod_cast hD
  have hMass' : kernelMass N ≤ (A:ℚ)/q := by
    refine hMass.trans ?_
    change ((D.sum id:ℕ):ℚ)/((q*m:ℕ):ℚ) ≤ (A:ℚ)/q
    rw [Nat.cast_mul]
    have hQ : (0:ℚ) < q := by exact_mod_cast (show 0<q by omega)
    have hmQ : (0:ℚ) < m := by exact_mod_cast hm
    apply (div_le_div_iff₀ (mul_pos hQ hmQ) hQ).mpr
    have he : ((A:ℚ)*m)*q = (A:ℚ)*((q:ℚ)*m) := by ring
    exact (mul_le_mul_of_nonneg_right hDN hQ.le).trans_eq he
  change (96:ℚ)*C^3 < (q:ℚ) at hCriterion
  have hqQ : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hC0 : 0 ≤ C := by
    change 0 ≤ (d:ℚ)*((f+1:ℕ):ℚ)*quotientMassBound t
    exact mul_nonneg (by positivity) (quotientMass_nonneg t)
  have hτ : (c:ℚ)^3 ≤ 96*(m:ℚ) := by exact_mod_cast divisor_count_cube_le m
  have hmQ : (m:ℚ) ≤ (q:ℚ)^2 := by exact_mod_cast hmLe
  have hCube : (C*(c:ℚ))^3 < (q:ℚ)^3 := by
    calc
      _ = C^3*(c:ℚ)^3 := by ring
      _ ≤ C^3*(96*(m:ℚ)) := mul_le_mul_of_nonneg_left hτ (pow_nonneg hC0 3)
      _ = (96*C^3)*(m:ℚ) := by ring
      _ ≤ (96*C^3)*(q:ℚ)^2 := mul_le_mul_of_nonneg_left hmQ (by positivity)
      _ < (q:ℚ)*(q:ℚ)^2 := mul_lt_mul_of_pos_right hCriterion (pow_pos hqQ 2)
      _ = _ := by ring
  have hCq : C*(c:ℚ) < q := lt_of_pow_lt_pow_left₀ 3 hqQ.le hCube
  have hAM : (A:ℚ)*quotientMassBound t < q := by
    have he : (A:ℚ)*quotientMassBound t = C*(c:ℚ) := by
      dsimp only [A,C,t,rankTwoRationalCoefficient,d]
      push_cast
      ring
    rwa [he]
  have hScore : kernelMass N * quotientMassBound t < 1 := by
    refine (mul_le_mul_of_nonneg_right hMass' (quotientMass_nonneg t)).trans_lt ?_
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hqQ).mpr (by simpa only [one_mul] using hAM)
  have hOut := (Nat.card_congr (outerAutCongr e).toEquiv).trans (pslTwo_outer_card_of_card_pow hK)
  have hDiv := quotient_card_dvd_outer N hC
  rw [hOut] at hDiv
  exact normal_extension N (Nat.mul_pos hd hf).ne' hDiv
    (pslTwo_socle_quotient_repetition p N e hC) hScore

/-- The coarser integer criterion follows by bounding the quotient mass
by the order of the outer group. -/
theorem pslTwo_extension_of_cube_criterion
    {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]
    (hK : Nat.card K = p^f)
    (hCriterion : 96*(rankTwoMassCoefficient (Nat.card K) f)^3 < Nat.card K)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G := by
  apply pslTwo_extension_of_rational_cube_criterion hK ?_ N e hC
  let d := (2:ℕ).gcd (Nat.card K-1)
  let t := d*f
  have hM : quotientMassBound t ≤ (t:ℚ) :=
    (quotientMassBound_le_card t).trans (by exact_mod_cast Nat.card_divisors_le_self t)
  have hLe : rankTwoRationalCoefficient (Nat.card K) f ≤ (rankTwoMassCoefficient (Nat.card K) f:ℚ) := by
    change (d:ℚ)*((f+1:ℕ):ℚ)*quotientMassBound t ≤ ((d*(f+1)*t:ℕ):ℚ)
    push_cast
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have h0 : 0 ≤ rankTwoRationalCoefficient (Nat.card K) f := by
    change 0 ≤ (d:ℚ)*((f+1:ℕ):ℚ)*quotientMassBound t
    exact mul_nonneg (by positivity) (quotientMass_nonneg t)
  have hLarge : (96:ℚ)*((rankTwoMassCoefficient (Nat.card K) f:ℚ)^3) < Nat.card K := by
    exact_mod_cast hCriterion
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hLe 3) (by norm_num)).trans_lt hLarge

private theorem large_exponent_poly {f : ℕ} (hf : 50 ≤ f) :
    6144*(f*(f+1))^3 < 2^f := by
  induction f, hf using Nat.le_induction with
  | base => decide
  | succ f hf ih =>
      have h := Nat.pow_le_pow_left (show 4*(f+2) ≤ 5*f by omega) 3
      rw [mul_pow,mul_pow] at h
      have h' : 64*(f+2)^3 ≤ 64*(2*f^3) := by
        calc
          _ ≤ 125*f^3 := h
          _ ≤ 128*f^3 := Nat.mul_le_mul_right _ (by decide)
          _ = _ := by ring
      have hc := Nat.le_of_mul_le_mul_left h' (by decide : 0<64)
      have hPoly : ((f+1)*(f+2))^3 ≤ 2*(f*(f+1))^3 := by
        rw [mul_pow,mul_pow]
        calc
          _ ≤ (f+1)^3*(2*f^3) := Nat.mul_le_mul_left _ hc
          _ = _ := by ring
      calc
        _ ≤ 6144*(2*(f*(f+1))^3) := Nat.mul_le_mul_left _ hPoly
        _ = 2*(6144*(f*(f+1))^3) := by ring
        _ < 2*2^f := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = _ := by rw [pow_succ]; ac_rfl

/-- In particular all fields of order at least 2^50 satisfy the test. -/
theorem pslTwo_extension_of_huge_field
    {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]
    (hK : Nat.card K = p^f) (hSize : 2^50 ≤ Nat.card K)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G := by
  apply pslTwo_extension_of_cube_criterion hK ?_ N e hC
  let d := (2:ℕ).gcd (Nat.card K-1)
  have hd : d ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 2 _)
  have hC' : rankTwoMassCoefficient (Nat.card K) f ≤ 4*(f*(f+1)) := by
    change d*(f+1)*(d*f) ≤ _
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ hd) (Nat.mul_le_mul_right _ hd)).trans_eq (by ring)
  have hMain : 6144*(f*(f+1))^3 < Nat.card K := by
    by_cases hf : f ≤ 50
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul hf (Nat.succ_le_succ hf)) 3)).trans_lt
        ((show 6144*(50*51)^3 < 2^50 by decide).trans_le hSize)
    · exact (large_exponent_poly (by omega)).trans_le
        ((Nat.pow_le_pow_left (Fact.out : Nat.Prime p).two_le f).trans_eq hK.symm)
  calc
    _ ≤ 96*(4*(f*(f+1)))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hC' 3)
    _ = _ := by ring
    _ < _ := hMain

#print axioms pslTwo_extension_of_rational_cube_criterion
#print axioms pslTwo_extension_of_cube_criterion
#print axioms pslTwo_extension_of_huge_field

end HS.AlmostSimple.RankTwo
