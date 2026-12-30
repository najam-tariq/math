import Witness.LanfordResidualCertificate
import Mathlib.Analysis.Calculus.MeanValue

namespace FeigenbaumTangency
open Set Filter Function
open scoped ENNReal Topology NNReal
noncomputable section

abbrev BoundedOrbit (E : Type*) [NormedAddCommGroup E] :=
  lp (fun _ : ℕ => E) ∞

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def boundedOrbitOf (g : ℕ → E) {C : ℝ} (h : ∀ n, ‖g n‖ ≤ C) : BoundedOrbit E :=
  ⟨g,memℓp_infty ⟨C,by rintro _ ⟨n,rfl⟩; exact h n⟩⟩

@[simp] theorem boundedOrbitOf_apply (g : ℕ → E) {C : ℝ} (h : ∀ n, ‖g n‖ ≤ C) (n : ℕ) :
    boundedOrbitOf g h n=g n := rfl

theorem boundedOrbit_norm_le {z : BoundedOrbit E} {C : ℝ} (h : ∀ n, ‖z n‖ ≤ C) :
    ‖z‖≤C := lp.norm_le_of_forall_le' C h

theorem boundedOrbit_point_norm (z : BoundedOrbit E) (n : ℕ) : ‖z n‖≤‖z‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero z n

def boundedOrbitEval (n : ℕ) : BoundedOrbit E →L[ℝ] E :=
  let L : BoundedOrbit E →ₗ[ℝ] E :=
    { toFun := fun z => z n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  L.mkContinuous 1 (fun z => by
    change ‖z n‖≤1*‖z‖
    rw [one_mul]
    exact boundedOrbit_point_norm z n)

@[simp] theorem boundedOrbitEval_apply (n : ℕ) (z : BoundedOrbit E) :
    boundedOrbitEval n z=z n := rfl

/-- Assemble uniformly bounded coordinate maps into a bounded-sequence operator. -/
def boundedOrbitCLM (P : ℕ → (E →L[ℝ] F)) {K : ℝ}
    (h : ∀ n x, ‖P n x‖≤K*‖x‖) : E →L[ℝ] BoundedOrbit F :=
  let L : E →ₗ[ℝ] BoundedOrbit F :=
    { toFun := fun x => boundedOrbitOf (fun n => P n x) (fun n => h n x)
      map_add' := fun x y => by
        apply lp.ext
        funext n
        change P n (x+y)=P n x+P n y
        exact map_add (P n) x y
      map_smul' := fun c x => by
        apply lp.ext
        funext n
        change P n (c • x)=c • P n x
        exact map_smul (P n) c x }
  L.mkContinuous K (fun x => boundedOrbit_norm_le (fun n => h n x))

@[simp] theorem boundedOrbitCLM_apply (P : ℕ → (E →L[ℝ] F)) {K : ℝ}
    (h : ∀ n x, ‖P n x‖≤K*‖x‖) (x : E) (n : ℕ) :
    boundedOrbitCLM P h x n=P n x := rfl

abbrev OrbitPoint (E : Type*) := ℝ × E

def orbitDriftCoord (q : ℝ) (B : E →L[ℝ] E) (n : ℕ) :
    BoundedOrbit (OrbitPoint E) →L[ℝ] OrbitPoint E :=
  let L := q • ((ContinuousLinearMap.fst ℝ ℝ E).comp (boundedOrbitEval (n+1)))
  let R := B.comp (ContinuousLinearMap.snd ℝ ℝ E)
  L.prod (n.casesOn 0 (fun k => R.comp (boundedOrbitEval k)))

@[simp] theorem orbitDriftCoord_apply (q : ℝ) (B : E →L[ℝ] E) (n : ℕ)
    (z : BoundedOrbit (OrbitPoint E)) :
    orbitDriftCoord q B n z=(q*(z (n+1)).1,n.casesOn 0 (fun k => B (z k).2)) := by
  cases n <;> rfl

theorem orbitDriftCoord_norm_le (q : ℝ) (B : E →L[ℝ] E) (n : ℕ)
    (z : BoundedOrbit (OrbitPoint E)) :
    ‖orbitDriftCoord q B n z‖ ≤ max |q| ‖B‖*‖z‖ := by
  rw [orbitDriftCoord_apply,Prod.norm_def]
  have hmax : 0 ≤ max |q| ‖B‖ := (abs_nonneg q).trans (le_max_left _ _)
  apply max_le
  · rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (le_max_left _ _) ((norm_fst_le (z (n+1))).trans (boundedOrbit_point_norm z _))
      (abs_nonneg _) ((abs_nonneg q).trans (le_max_left _ _))
  · cases n with
    | zero =>
      change ‖(0:E)‖ ≤ max |q| ‖B‖ * ‖z‖
      rw [norm_zero]
      exact mul_nonneg hmax (norm_nonneg _)
    | succ n =>
      change ‖B (z n).2‖≤_
      exact (B.le_opNorm _).trans
        (mul_le_mul (le_max_right _ _) ((norm_snd_le (z n)).trans (boundedOrbit_point_norm z _))
          (norm_nonneg _) ((norm_nonneg B).trans (le_max_right _ _)))

def orbitDrift (q : ℝ) (B : E →L[ℝ] E) :
    BoundedOrbit (OrbitPoint E) →L[ℝ] BoundedOrbit (OrbitPoint E) :=
  boundedOrbitCLM (orbitDriftCoord q B) (orbitDriftCoord_norm_le q B)

theorem orbitDrift_norm_le (q : ℝ) (B : E →L[ℝ] E) :
    ‖orbitDrift q B‖ ≤ max |q| ‖B‖ :=
  (orbitDrift q B).opNorm_le_bound ((abs_nonneg q).trans (le_max_left _ _)) (fun z =>
    boundedOrbit_norm_le (orbitDriftCoord_norm_le q B · z))

def orbitSeedCoord (n : ℕ) : E →L[ℝ] OrbitPoint E :=
  n.casesOn ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) (fun _ => 0)

@[simp] theorem orbitSeedCoord_apply (n : ℕ) (y : E) :
    orbitSeedCoord n y=(0,n.casesOn y (fun _ => 0)) := by cases n <;> rfl

def orbitSeed : E →L[ℝ] BoundedOrbit (OrbitPoint E) :=
  boundedOrbitCLM orbitSeedCoord (K:=1) (fun n y => by
    rw [orbitSeedCoord_apply,Prod.norm_def,norm_zero,one_mul]
    cases n <;> simp)

theorem orbitSeed_norm_le (y : E) : ‖orbitSeed y‖≤‖y‖ := by
  apply boundedOrbit_norm_le
  intro n
  change ‖orbitSeedCoord n y‖≤‖y‖
  rw [orbitSeedCoord_apply,Prod.norm_def,norm_zero]
  cases n <;> simp

/-- The two diagonal linear recurrences become a single
well-posed equation on bounded orbits. The unstable recurrence
is solved backwards; the stable recurrence is solved forwards. -/
theorem orbitDrift_isUnit_one_sub {q : ℝ} {B : E →L[ℝ] E} [CompleteSpace E]
    (hq : |q|<1) (hB : ‖B‖<1) : IsUnit (1-orbitDrift q B) :=
  (Units.oneSub (orbitDrift q B) ((orbitDrift_norm_le q B).trans_lt (max_lt hq hB))).isUnit

#print axioms orbitDrift_isUnit_one_sub
end
end FeigenbaumTangency
