import Witness.LanfordAdaptedPairStep

namespace FeigenbaumTangency

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A finite nonautonomous product, indexed by its first step and its length. -/
def realTangentSegment (A : ℕ → X →ₗ[ℝ] X) (i : ℕ) : ℕ → X →ₗ[ℝ] X
  | 0 => LinearMap.id
  | n+1 => (realTangentSegment A (i+1) n).comp (A i)
termination_by n => n

/-- A uniform bound on the rough principal block, a smoothing remainder,
and growth on the strong norm control the full weak product. Neither norm
needs to make the common dense space complete for this estimate. -/
theorem realTangentSegment_weak_of_smoothing
    (A Q R : ℕ → X →ₗ[ℝ] X) (hSplit : ∀ i, A i = Q i+R i)
    (weak strong : X → ℝ)
    (hW : ∀ x, 0≤weak x) (hTri : ∀ x y, weak (x+y)≤weak x+weak y)
    (hLe : ∀ x, weak x≤ strong x)
    {θ D P Λ α : ℝ} (hθ : 0≤θ) (hD : 0≤D) (hP : 0≤P) (hΛ : 0≤Λ)
    (hαQ : θ<α) (hαA : Λ≤α)
    (hQ : ∀ i x, weak (Q i x)≤θ*weak x)
    (hR : ∀ i x, strong (R i x)≤D*weak x)
    (hA : ∀ i n x, strong (realTangentSegment A i n x)≤P*Λ^n*strong x) :
    ∃ C≥1, ∀ i n x, weak (realTangentSegment A i n x)≤C*α^n*weak x := by
  let C := max 1 (P*D/(α-θ))
  have hC : 1≤C := le_max_left _ _
  have hC₀ : 0≤C := zero_le_one.trans hC
  have hα : 0<α := hθ.trans_lt hαQ
  have hBalance : P*D≤C*(α-θ) :=
    (div_le_iff₀ (sub_pos.mpr hαQ)).1 (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro i n
  induction n generalizing i with
  | zero =>
    intro x
    simpa only [realTangentSegment,LinearMap.id_apply,pow_zero,mul_one,one_mul] using
      mul_le_mul_of_nonneg_right hC (hW x)
  | succ n ih =>
    intro x
    rw [realTangentSegment,LinearMap.comp_apply,hSplit i,LinearMap.add_apply,map_add]
    have hq := (ih (i+1) (Q i x)).trans
      (mul_le_mul_of_nonneg_left (hQ i x) (mul_nonneg hC₀ (pow_nonneg hα.le _)))
    have hr := (hLe _).trans ((hA (i+1) n (R i x)).trans
      (mul_le_mul_of_nonneg_left (hR i x) (mul_nonneg hP (pow_nonneg hΛ _))))
    have hcoeff : P*Λ^n*(D*weak x) ≤ P*α^n*(D*weak x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hΛ hαA _) hP) (mul_nonneg hD (hW x))
    calc
      _ ≤ C*α^n*(θ*weak x)+P*α^n*(D*weak x) :=
        (hTri _ _).trans (add_le_add hq (hr.trans hcoeff))
      _ = (C*θ+P*D)*(α^n*weak x) := by ring
      _ ≤ (C*α)*(α^n*weak x) :=
        mul_le_mul_of_nonneg_right (by linarith only [hBalance])
          (mul_nonneg (pow_nonneg hα.le _) (hW x))
      _ = C*α^(n+1)*weak x := by rw [pow_succ]; ring

/-- A forcing at geometric rate `β` dominates the weaker rate of
the inhomogeneous propagator. The bound is independent of the length. -/
theorem realTangentSegment_forced_geometric
    (A : ℕ → X →ₗ[ℝ] X) (weak : X → ℝ)
    (hZero : weak 0=0) (hTri : ∀ x y, weak (x+y)≤weak x+weak y)
    {α β C B : ℝ} (hα : 0≤α) (hGap : α<β) (hC : 0≤C)
    (hProduct : ∀ i n x, weak (realTangentSegment A i n x)≤C*α^n*weak x)
    (z f : ℕ → X) (hStep : ∀ i, z (i+1) = A i (z i)+f i)
    (hF : ∀ i, weak (f i)≤B*β^i) :
    ∀ i n, weak (z (i+n)-realTangentSegment A i n (z i)) ≤
      C*B*β^i*((β^n-α^n)/(β-α)) := by
  have hGap₀ : 0<β-α := sub_pos.mpr hGap
  have hβ : 0<β := hα.trans_lt hGap
  intro i n
  induction n generalizing i with
  | zero =>
    simp [realTangentSegment,hZero]
  | succ n ih =>
    have hSum : z (i+(n+1))-realTangentSegment A i (n+1) (z i) =
        (z ((i+1)+n)-realTangentSegment A (i+1) n (z (i+1)))+
          realTangentSegment A (i+1) n (f i) := by
      rw [show i+(n+1)=(i+1)+n by omega,realTangentSegment,LinearMap.comp_apply,hStep i,map_add]
      abel
    rw [hSum]
    have h := (hProduct (i+1) n (f i)).trans
      (mul_le_mul_of_nonneg_left (hF i) (mul_nonneg hC (pow_nonneg hα _)))
    refine (hTri _ _).trans ((add_le_add (ih (i+1)) h).trans_eq ?_)
    rw [pow_succ β i,pow_succ β n,pow_succ α n]
    field_simp
    ring

#print axioms realTangentSegment_forced_geometric

#print axioms realTangentSegment_weak_of_smoothing

end FeigenbaumTangency
