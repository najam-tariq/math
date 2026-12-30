import NT.MathematicalPhysics.Aklt.Influence
import NT.MathematicalPhysics.Aklt.ChainIntegral
import NT.MathematicalPhysics.Aklt.Singlet

namespace AKLT

open Set MeasureTheory
open scoped BigOperators

section RowComparison

variable {V : Type*} [Fintype V]

/-- No direct boundary discrepancy can reach i by fewer than n open
influence steps. The zero-depth claim has no restriction. -/
def ProtectedDepth (C : V→V→ℝ) (boundary : V→ℝ) : ℕ→V→Prop
  | 0, _ => True
  | n+1, i => boundary i=0 ∧ ∀ j, C i j≠0 → ProtectedDepth C boundary n j

/-- The deterministic part of the finite-volume disagreement comparison:
once a disagreement vector satisfies the one-site comparison inequality,
it contracts by one factor q per protected layer. -/
theorem disagreement_of_depth {C : V→V→ℝ} {boundary p : V→ℝ} {q : ℝ}
    (hq : 0≤q) (hC : ∀ i j, 0≤C i j) (hrow : ∀ i, ∑ j, C i j≤q)
    (hp : ∀ i, p i≤1) (hineq : ∀ i, p i≤(∑ j, C i j*p j)+boundary i)
    (n : ℕ) (i : V) (h : ProtectedDepth C boundary n i) : p i≤q^n := by
  classical
  induction n generalizing i with
  | zero => simpa only [pow_zero] using hp i
  | succ n ih =>
    obtain ⟨hb,hh⟩ := h
    calc
      p i ≤ (∑ j, C i j*p j)+boundary i := hineq i
      _ = ∑ j, C i j*p j := by rw [hb,add_zero]
      _ ≤ ∑ j, C i j*q^n := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hw : C i j=0
        · simp [hw]
        · exact mul_le_mul_of_nonneg_left (ih j (hh j hw)) (hC i j)
      _ ≤ q^(n+1) := by
        rw [← Finset.sum_mul,pow_succ,mul_comm (q^n) q]
        exact mul_le_mul_of_nonneg_right (hrow i) (pow_nonneg hq n)

end RowComparison

theorem power_three_large (n : ℕ) : n+1≤3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

/-- d+1 is the physical coarse dimension and r+1 the number of blocks
on each coarse bond. The number of ports/vertices per side of a block
is the physical coordination number 2(d+1). -/
noncomputable def coarseCoupling (d r : ℕ) : ℝ :=
  letI : NeZero (2*d+2) := ⟨by omega⟩
  (actualPortLaw (2*d+2)).coeff^(r+1)

theorem coarseCoupling_bound (d r : ℕ) : |coarseCoupling d r| ≤ (1/3:ℝ)^(r+1) := by
  letI : NeZero (2*d+2) := ⟨by omega⟩
  unfold coarseCoupling
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (actualPortLaw (2*d+2)).coeff_bound _

theorem coarseCoupling_lt_one (d r : ℕ) : |coarseCoupling d r| < 1 :=
  (coarseCoupling_bound d r).trans_lt (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))

theorem coarse_bond_integral (d r : ℕ) (u v : Sphere) :
    letI : NeZero (2*d+2) := ⟨by omega⟩
    (∫ t, chainBonds (2*d+2) u v (r+1) t ∂chainMeasure (2*d+2) (r+1)) =
      1+coarseCoupling d r*dot (direction u) (direction v) :=
  explicit_chain_weight (2*d+2) (r+1) u v

/-- The same integer choice of chain length yields the exact graph
and the quantitative classical transfer comparison in every dimension. -/
theorem decorated_lattice_transfer_certificate (d : ℕ) :
    ∃ r : ℕ,
      (Site.lattice d r).Connected ∧
      (Site.lattice d r).IsBipartite ∧
      (∀ v, Nat.card ((Site.lattice d r).neighborSet v)=2*(d+1)) ∧
      |coarseCoupling d r| ≤ (1/3:ℝ)^(r+1) ∧
      (2*((d+1:ℕ):ℝ))*(2*|coarseCoupling d r|/(1-|coarseCoupling d r|))≤1/2 := by
  let r := 8*(d+1)
  obtain ⟨hconn,hbi,hdegree,_⟩ := Site.decorated_lattice d r
  refine ⟨r,hconn,hbi,hdegree,coarseCoupling_bound d r,?_⟩
  apply influence_row_sum (d:=d+1) (r:=r+1) _ (by omega) (coarseCoupling_bound d r)
  have h := power_three_large (r+1)
  dsimp [r] at h ⊢
  omega

#print axioms disagreement_of_depth
#print axioms coarse_bond_integral
#print axioms decorated_lattice_transfer_certificate

end AKLT
