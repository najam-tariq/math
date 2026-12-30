import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

open scoped ENNReal NNReal

namespace Watts

noncomputable def pmfAvg {A : Type*} (p : PMF A) (g : A → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, p a * g a

theorem pmfAvg_pure {A : Type*} (a : A) (g : A → ℝ≥0∞) :
    pmfAvg (PMF.pure a) g = g a := by
  classical
  unfold pmfAvg
  rw [tsum_eq_single a]
  · simp [PMF.pure_apply]
  · intro b hb
    simp [PMF.pure_apply,hb]

theorem pmfAvg_bind {A B : Type*} (p : PMF A) (q : A → PMF B) (g : B → ℝ≥0∞) :
    pmfAvg (p.bind q) g = pmfAvg p (fun a => pmfAvg (q a) g) := by
  unfold pmfAvg
  simp_rw [PMF.bind_apply,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp_rw [mul_assoc,ENNReal.tsum_mul_left]

theorem pmfAvg_map {A B : Type*} (p : PMF A) (f : A → B) (g : B → ℝ≥0∞) :
    pmfAvg (p.map f) g = pmfAvg p (fun a => g (f a)) := by
  rw [PMF.map,pmfAvg_bind]
  simp only [Function.comp_apply,pmfAvg_pure]

theorem pmfAvg_const_mul {A : Type*} (p : PMF A) (c : ℝ≥0∞) (g : A → ℝ≥0∞) :
    pmfAvg p (fun a => c*g a) = c*pmfAvg p g := by
  unfold pmfAvg
  rw [← ENNReal.tsum_mul_left]
  simp_rw [mul_left_comm]

noncomputable def pgf (p : PMF ℕ) (s : ℝ≥0∞) : ℝ≥0∞ := pmfAvg p (fun k => s^k)

theorem pgf_le_one (p : PMF ℕ) {s : ℝ≥0∞} (hs : s ≤ 1) : pgf p s ≤ 1 := by
  rw [← p.tsum_coe]
  exact ENNReal.tsum_le_tsum (fun n => mul_le_of_le_one_right' (pow_le_one' hs n))

theorem pgf_mono (p : PMF ℕ) : Monotone (pgf p) := by
  intro a b hab
  exact ENNReal.tsum_le_tsum (fun n => mul_le_mul_right (pow_le_pow_left' hab n) _)

/-- Sum of k independent draws from the given offspring law. -/
noncomputable def iidTotal (p : PMF ℕ) : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | k+1 => p.bind (fun x => (iidTotal p k).map (fun y => x+y))

theorem pgf_iidTotal (p : PMF ℕ) (k : ℕ) (s : ℝ≥0∞) :
    pgf (iidTotal p k) s = (pgf p s)^k := by
  induction k with
  | zero => simp [iidTotal,pgf,pmfAvg_pure]
  | succ k ih =>
    unfold pgf at ih ⊢
    simp only [iidTotal,pmfAvg_bind,pmfAvg_map,pow_add,pmfAvg_const_mul,ih]
    rw [pmfAvg]
    simp_rw [← mul_assoc]
    rw [ENNReal.tsum_mul_right,pow_one]
    exact mul_comm _ _

/-- Finite-generation distributions of a Galton–Watson population.
Conditioning on the first generation leaves an independent population
for the remaining generations. The initial generation has k individuals. -/
noncomputable def branchingPopulation (p : PMF ℕ) : ℕ → ℕ → PMF ℕ
  | 0, k => PMF.pure k
  | n+1, k => (iidTotal p k).bind (branchingPopulation p n)

noncomputable def dieBy (p : PMF ℕ) (n : ℕ) : ℝ≥0∞ := (pgf p)^[n] 0

@[simp] theorem dieBy_zero (p : PMF ℕ) : dieBy p 0 = 0 := rfl

theorem dieBy_succ (p : PMF ℕ) (n : ℕ) : dieBy p (n+1) = pgf p (dieBy p n) :=
  Function.iterate_succ_apply' _ _ _

theorem dieBy_le_one (p : PMF ℕ) (n : ℕ) : dieBy p n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [dieBy_succ]; exact pgf_le_one p ih

theorem dieBy_mono (p : PMF ℕ) : Monotone (dieBy p) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => simp
  | succ n ih => simpa only [dieBy_succ] using pgf_mono p ih

/-- The probability of an empty nth generation with k initial
individuals is the kth power of the iterated generating function at zero. -/
theorem empty_generation (p : PMF ℕ) (n k : ℕ) :
    branchingPopulation p n k 0 = dieBy p n ^ k := by
  classical
  induction n generalizing k with
  | zero =>
    by_cases h : k = 0
    · subst k; simp [branchingPopulation,PMF.pure_apply]
    · simp [branchingPopulation,PMF.pure_apply,Ne.symm h,zero_pow h]
  | succ n ih =>
    simp only [branchingPopulation,PMF.bind_apply,ih]
    change pgf (iidTotal p k) (dieBy p n) = _
    rw [pgf_iidTotal,dieBy_succ]

/-- The uniform seed is already active. Its degree law, not the
followed-edge offspring law, supplies the initial number of branches. -/
noncomputable def seedPopulation (root offspring : PMF ℕ) (n : ℕ) : PMF ℕ :=
  root.bind (branchingPopulation offspring n)

theorem empty_seed_generation (root p : PMF ℕ) (n : ℕ) :
    seedPopulation root p n 0 = pgf root (dieBy p n) := by
  simp only [seedPopulation,PMF.bind_apply,empty_generation,pgf,pmfAvg]

#print axioms empty_generation
#print axioms empty_seed_generation

end Watts
