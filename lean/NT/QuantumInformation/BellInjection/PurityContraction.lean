import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset Matrix
open scoped Classical BigOperators
namespace FastScramblers
noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B]

def traceOutRight (M : Matrix (A×B) (A×B) ℂ) : Matrix A A ℂ :=
  fun a a' => ∑ b : B,M (a,b) (a',b)

def traceOutLeft (M : Matrix (A×B) (A×B) ℂ) : Matrix B B ℂ :=
  fun b b' => ∑ a : A,M (a,b) (a,b')

def squareTrace {X : Type*} [Fintype X] (M : Matrix X X ℂ) : ℂ :=
  Matrix.trace (M*M)

lemma squareTrace_eq {X : Type*} [Fintype X] (M : Matrix X X ℂ) :
    squareTrace M=∑ ij : X×X,M ij.1 ij.2*M ij.2 ij.1 := by
  unfold squareTrace
  rw [Fintype.sum_prod_type]
  rfl

abbrev TwoCopies (A B : Type*) := (A×B)×(A×B)

def densityTwoCopies (M : Matrix (A×B) (A×B) ℂ) : Matrix (TwoCopies A B) (TwoCopies A B) ℂ :=
  fun x y => M x.1 y.1*M x.2 y.2

/-- Right multiplication by the full swap exchanges the columns
corresponding to the two copies. -/
def swapCopyColumns (K : Matrix (TwoCopies A B) (TwoCopies A B) ℂ) :
    Matrix (TwoCopies A B) (TwoCopies A B) ℂ :=
  fun x y => K x (y.2,y.1)

/-- Trace against the partial swap of just the left subsystem. -/
def leftSwapTrace (K : Matrix (TwoCopies A B) (TwoCopies A B) ℂ) : ℂ :=
  ∑ w : (A×A)×(B×B),
    K ((w.1.1,w.2.1),(w.1.2,w.2.2)) ((w.1.2,w.2.1),(w.1.1,w.2.2))

theorem leftSwapTrace_twoCopies (M : Matrix (A×B) (A×B) ℂ) :
    leftSwapTrace (densityTwoCopies M)=squareTrace (traceOutRight M) := by
  rw [squareTrace_eq]
  unfold leftSwapTrace
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ij _
  rw [Fintype.sum_prod_type]
  simp only [densityTwoCopies,traceOutRight,Finset.sum_mul_sum]

theorem leftSwapTrace_swapCopies (M : Matrix (A×B) (A×B) ℂ) :
    leftSwapTrace (swapCopyColumns (densityTwoCopies M))=squareTrace (traceOutLeft M) := by
  rw [squareTrace_eq]
  unfold leftSwapTrace
  rw [← (Equiv.prodComm (B×B) (A×A)).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ij _
  rw [Fintype.sum_prod_type]
  simp only [Equiv.prodComm_apply,Prod.swap,swapCopyColumns,densityTwoCopies,traceOutLeft,Finset.sum_mul_sum]

/-- The two-copy contraction used on the averaged Haar output. This
checks the finite matrix identity given the two-copy moment, without
assuming that any unverified probability measure has that moment. -/
theorem complement_purity_from_two_copy (D : ℕ) (Ω : Matrix (A×B) (A×B) ℂ)
    (E : Matrix (TwoCopies A B) (TwoCopies A B) ℂ)
    (hE : E=((D:ℂ)/(D+1:ℕ)) • (densityTwoCopies Ω+swapCopyColumns (densityTwoCopies Ω))) :
    leftSwapTrace E=((D:ℂ)/(D+1:ℕ))*
      (squareTrace (traceOutRight Ω)+squareTrace (traceOutLeft Ω)) := by
  rw [hE, mul_add, ← leftSwapTrace_twoCopies,← leftSwapTrace_swapCopies]
  simp only [leftSwapTrace,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum]

/-- Every integer physical cut strictly below half leaves at least
two extra sites in the physical complement of the largest cut. -/
theorem largest_cut_two_site_gap (n s : ℕ) (hn : Even n) (hs : 2*s<n+2) :
    s+2≤n+2-s := by
  obtain ⟨k,hk⟩ := hn
  omega

/-- After including one d-level reference site on the cut side,
the dimension ratio is still at most 1/d at the largest allowed cut. -/
theorem near_half_reference_ratio (d n s : ℕ) (hd : 0<d) (hn : Even n) (hs : 2*s<n+2) :
    (d:ℝ)^(s+1)/(d:ℝ)^(n+2-s) ≤ 1/(d:ℝ) := by
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hbase : 1≤(d:ℝ) := by exact_mod_cast hd
  have hdim : (d:ℝ)^(s+2)≤(d:ℝ)^(n+2-s) :=
    pow_le_pow_right₀ hbase (largest_cut_two_site_gap n s hn hs)
  rw [div_le_div_iff₀ (pow_pos hd' _) hd',one_mul]
  simpa only [show s+2=(s+1)+1 by omega,pow_succ] using hdim

/-- The same computation without the reference gains a second power
of the physical local dimension. -/
theorem near_half_physical_ratio (d n s : ℕ) (hd : 0<d) (hn : Even n) (hs : 2*s<n+2) :
    (d:ℝ)^s/(d:ℝ)^(n+2-s) ≤ 1/(d:ℝ)^2 := by
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hbase : 1≤(d:ℝ) := by exact_mod_cast hd
  have hdim : (d:ℝ)^(s+2)≤(d:ℝ)^(n+2-s) :=
    pow_le_pow_right₀ hbase (largest_cut_two_site_gap n s hn hs)
  rw [div_le_div_iff₀ (pow_pos hd' _) (pow_pos hd' _),one_mul]
  simpa only [pow_add] using hdim

#print axioms complement_purity_from_two_copy
#print axioms near_half_reference_ratio
#print axioms near_half_physical_ratio

end
end FastScramblers
