/- Frozen reference for family 033. Keep separate from the candidate import graph. -/
import NT.StatisticsAndLearning.Interpolation.Experiment
import Mathlib.Order.Filter.AtTopBot.Archimedean

namespace EMC

open Filter
open scoped Topology

noncomputable section

instance wider_neZero (k : ℕ) [NeZero k] : NeZero (64*k) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne k)⟩

theorem wider_value (k : ℕ) : width (64*k)=64*width k := by unfold width; omega

theorem complexity_reversal (p : Bool) (k : ℕ) [NeZero k] :
    effectiveComplexity p k < effectiveComplexity p (64*k) := by
  have ha := complexity_upper p k
  have h : 16*width k≤effectiveComplexity p (64*k) := by
    apply le_csSup (admissible_bdd p (64*k))
    have hm : 0<16*width k := Nat.mul_pos (by decide) (width_pos k)
    have he := trainingRisk_upper p (k:=64*k) hm
    have hb := width_real_pos k
    rw [wider_value] at he
    have hc : (((16*width k-1:ℕ):ℝ))≤16*(width k:ℝ) := by
      exact_mod_cast Nat.sub_le (16*width k) 1
    change trainingRisk p (64*k) (16*width k)≤1/10
    refine he.trans ?_
    have hDen : 0<(8:ℝ)*((64*width k:ℕ):ℝ) :=
      mul_pos (by norm_num) (by exact_mod_cast Nat.mul_pos (by decide : 0<64) (width_pos k))
    apply (div_le_iff₀ hDen).mpr
    push_cast
    linarith only [hc,hb]
  exact ha.trans_le h

theorem coarse_advantage (p : Bool) {k n : ℕ} [NeZero k] (hn : 2*n≤width k) :
    (n:ℝ)/(16*(width k:ℝ)) ≤ 1/2-testRisk p k n := by
  let b := (width k:ℝ)
  have hB : 0<b := width_real_pos k
  have hB' : 1≤b := by
    dsimp [b]
    exact_mod_cast (show 1≤width k from width_pos k)
  have hnR : 2*(n:ℝ)≤b := by
    have hh : ((2*n:ℕ):ℝ)≤(width k:ℝ) := by exact_mod_cast hn
    push_cast at hh
    exact hh
  have hz : 0≤1/b := by positivity
  have hq : 1/b≤1 := by
    apply (div_le_iff₀ hB).2
    simpa using hB'
  have he := bernoulli_lower hz hq (n-1)
  have hh : ((n-1:ℕ):ℝ)*(1/b)≤1/2 := by
    rw [mul_one_div]
    apply (div_le_iff₀ hB).2
    have hn' : ((n-1:ℕ):ℝ)≤n := by exact_mod_cast Nat.sub_le n 1
    linarith only [hnR,hn']
  have hpow : (1/2:ℝ)≤(1-1/b)^(n-1) := by linarith only [he,hh]
  have hT := (testRisk_bounds p (k:=k) (m:=n)).1
  have hx := mul_le_mul_of_nonneg_left hpow (show 0≤(1/8)*((n:ℝ)/b) by positivity)
  change _≤1/2-testRisk p k n at hT
  exact (by ring_nf; exact le_rfl :
      (n:ℝ)/(16*b)≤(1/8)*((n:ℝ)/b)*(1/2)).trans (hx.trans hT)

theorem main_test_reversal (p : Bool) {k n : ℕ} [NeZero k] (hn : 2*n≤width k) :
    15*(n:ℝ)/(256*(width k:ℝ)) ≤ testRisk p (64*k) n-testRisk p k n := by
  have hA := coarse_advantage p (k:=k) hn
  have hB := (testRisk_bounds p (k:=64*k) (m:=n)).2
  rw [wider_value] at hB
  push_cast at hB
  have he : (1/4)*((n:ℝ)/(64*(width k:ℝ)))=(n:ℝ)/(256*(width k:ℝ)) := by
    field_simp [(width_real_pos k).ne']
    ring
  rw [he] at hB
  calc
    _ = (n:ℝ)/(16*(width k:ℝ))-(n:ℝ)/(256*(width k:ℝ)) := by
      field_simp [(width_real_pos k).ne']
      <;> ring
    _ ≤ _ := by linarith only [hA,hB]

theorem width_reversal (p : Bool) {k n : ℕ} [NeZero k] (h₀ : 0<n) (hn : 2*n≤width k) :
    effectiveComplexity p k < effectiveComplexity p (64*k) ∧
      testRisk p k n < testRisk p (64*k) n := by
  refine ⟨complexity_reversal p k,?_⟩
  have h := main_test_reversal p (k:=k) hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast h₀
  have hW := width_real_pos k
  have hp : 0<15*(n:ℝ)/(256*(width k:ℝ)) := by positivity
  exact sub_pos.mp (hp.trans_le h)

theorem complexity_rate (p : Bool) (n : ℕ) [NeZero n] :
    (8/15:ℝ)*(n:ℝ) ≤ (effectiveComplexity p (n^2):ℝ)/(n:ℝ) := by
  let k := n^2
  haveI : NeZero k := ⟨pow_ne_zero _ (NeZero.ne n)⟩
  have hnR : 0<(n:ℝ) := by exact_mod_cast NeZero.pos n
  have hh := complexity_lower p k
  have hhR : ((4*width k/15+1:ℕ):ℝ)≤(effectiveComplexity p k:ℝ) := by exact_mod_cast hh
  have hdiv : 4*width k < (4*width k/15+1)*15 := by
    have h1 := Nat.div_add_mod (4*width k) 15
    have h2 := Nat.mod_lt (4*width k) (by decide : 0<15)
    omega
  have hdivR : 4*(width k:ℝ)<((4*width k/15+1:ℕ):ℝ)*15 := by exact_mod_cast hdiv
  have hw : (width k:ℝ)=2*(n:ℝ)^2 := by unfold width k; push_cast; rfl
  rw [hw] at hdivR
  apply (le_div_iff₀ hnR).mpr
  change (8/15:ℝ)*(n:ℝ)*(n:ℝ) ≤ (effectiveComplexity p k:ℝ)
  linarith only [hhR,hdivR]

/-- At arbitrarily large actual sample size and arbitrarily large ratios
to the actual EMC, increasing EMC strictly worsens the test error. -/
theorem large_sample_overparameterized_reversal (p : Bool) (M : ℕ) (R : ℝ) :
    ∃ n k : ℕ, M≤n ∧ 0<n ∧
      R<(effectiveComplexity p k:ℝ)/(n:ℝ) ∧
      R<(effectiveComplexity p (64*k):ℝ)/(n:ℝ) ∧
      effectiveComplexity p k<effectiveComplexity p (64*k) ∧
      testRisk p k n<testRisk p (64*k) n := by
  obtain ⟨t,ht⟩ := exists_nat_gt (15*R/8)
  let n := t+M+1
  let k := n^2
  have hn : 0<n := by dsimp [n]; omega
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero k := ⟨pow_ne_zero _ hn.ne'⟩
  have hpos : 0<(n:ℝ) := by exact_mod_cast hn
  have hx : 2*n≤width k := by
    unfold width k
    nlinarith [Nat.mul_le_mul_right n (show 1≤n from hn)]
  obtain ⟨hc,hr⟩ := width_reversal p (k:=k) hn hx
  have hl := complexity_rate p n
  have htr : (t:ℝ)≤n := by exact_mod_cast (show t≤n by dsimp [n]; omega)
  have hR : R<(8/15:ℝ)*(n:ℝ) := by linarith only [ht,htr]
  have hcR : (effectiveComplexity p k:ℝ)<effectiveComplexity p (64*k) := by exact_mod_cast hc
  refine ⟨n,k,by dsimp [n]; omega,hn, hR.trans_le hl,?_,hc,hr⟩
  exact (hR.trans_le hl).trans (div_lt_div_of_pos_right hcR hpos)

#print axioms width_reversal
#print axioms large_sample_overparameterized_reversal
end
end EMC
