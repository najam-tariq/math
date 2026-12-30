import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTwoScaleSeedSelection
import Mathlib.Analysis.Convex.Topology

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

/-- The critical-strip construction with an arbitrary current base
region. Its specialization to the initial region is the first overlap. -/
def criticalForwardSeed (b : ℝ) (p : Parameter) (J : Set UnitAddCircle) (m : ℕ) : Set Torus :=
  {z | phaseOrbit p z.1 (m-1)∈J ∧ z.2∈firstContracting b}

def criticalBackwardSeed (b : ℝ) (p : Parameter) (J : Set UnitAddCircle) (m : ℕ) : Set Torus :=
  {z | backPhaseOrbit p z.1 (m+1)∈J ∧ z.2∈firstExpanding b}

def criticalOverlap (b : ℝ) (p : Parameter) (J : Set UnitAddCircle) (m : ℕ) : Set Torus :=
  ((baseReturn p)^[m-1]) '' criticalForwardSeed b p J m ∩
    ((baseReturn p).symm^[m+1]) '' criticalBackwardSeed b p J m

def criticalForwardStrip (b : ℝ) (p : Parameter) (J : Set UnitAddCircle) (m : ℕ) : Set Torus :=
  ((baseReturn p)^[m]) '' criticalForwardSeed b p J m

def criticalBackwardStrip (b : ℝ) (p : Parameter) (J : Set UnitAddCircle) (m : ℕ) : Set Torus :=
  ((baseReturn p).symm^[m]) '' criticalBackwardSeed b p J m

theorem criticalStrips_inter_eq_image_overlap (b : ℝ) (p : Parameter) (J : Set UnitAddCircle)
    {m : ℕ} (hm : 0 < m) :
    criticalForwardStrip b p J m ∩ criticalBackwardStrip b p J m =
      baseReturn p '' criticalOverlap b p J m := by
  have hF : ((baseReturn p : Torus→Torus) ∘ ((baseReturn p)^[m-1])) = ((baseReturn p)^[m]) := by
    funext z
    change baseReturn p (((baseReturn p)^[m-1]) z)=_
    conv_rhs => rw [show m=m-1+1 by omega,iterate_succ_apply']
  have hB : ((baseReturn p : Torus→Torus) ∘ ((baseReturn p).symm^[m+1])) =
      ((baseReturn p).symm^[m]) := by
    funext z
    change baseReturn p (((baseReturn p).symm^[m+1]) z)=_
    rw [iterate_succ_apply',(baseReturn p).apply_symm_apply]
  unfold criticalForwardStrip criticalBackwardStrip criticalOverlap
  rw [((baseReturn p).injective.injOn (s := (Set.univ : Set Torus))).image_inter
    (subset_univ _) (subset_univ _),image_image,image_image]
  change _ = (((baseReturn p : Torus→Torus) ∘ ((baseReturn p)^[m-1])) '' criticalForwardSeed b p J m) ∩
    (((baseReturn p : Torus→Torus) ∘ ((baseReturn p).symm^[m+1])) '' criticalBackwardSeed b p J m)
  rw [hF,hB]

/-- The second overlap C₁ is formed using the actual I₁ as the new
base region. No assumption on the shape of I₂ enters its definition. -/
def secondOverlap (b : ℝ) (p : Parameter) (M m : ℕ) : Set Torus :=
  criticalOverlap b p (firstHigherCritical b p M) m

def secondHigherCritical (b : ℝ) (p : Parameter) (M m : ℕ) : Set UnitAddCircle :=
  interior (Prod.fst '' secondOverlap b p M m)

theorem criticalOverlap_phase_mem (b : ℝ) (p : Parameter) (J : Set UnitAddCircle)
    (m : ℕ) {z : Torus} (hz : z∈criticalOverlap b p J m) : z.1∈J := by
  obtain ⟨x,hx,rfl⟩ := hz.1
  rw [baseReturn_first_iterate]
  exact hx.1

theorem secondHigherCritical_subset_first (b : ℝ) (p : Parameter) (M m : ℕ) :
    secondHigherCritical b p M m ⊆ firstHigherCritical b p M := by
  intro u hu
  obtain ⟨z,hz,rfl⟩ := interior_subset hu
  exact criticalOverlap_phase_mem b p _ m hz

/-- At scale zero the raw projection is contained in the closure of I₁.
This allows escape to be proved even at the boundary of the open
critical region, once the orbit excludes its closure. -/
theorem firstOverlap_projection_subset_closure (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    Prod.fst '' firstOverlap b p M ⊆ closure (firstHigherCritical b p M) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro θ hθ
  have hC : θ∈firstCritical b τ := by
    obtain ⟨z,hz,rfl⟩ := hθ
    exact criticalOverlap_phase_mem b p (firstCritical b τ) M hz
  rw [firstCritical_four_arcs b τ hb hτ] at hC
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hC
  let A := firstRawHigherArcLift b p M i
  let S := firstHigherArcLift b p M i
  have hI : S=interior A := firstHigherArcLift_eq_interior b p M i
  have huA : u∈A := ⟨hu,hθ⟩
  obtain ⟨v,hv,hvi⟩ := firstHigherCritical_meets_initialArc b α τ hb hτ M hNR i
  obtain ⟨r,hr,rfl⟩ := hvi
  have hne : (interior A).Nonempty := ⟨r,hI ▸ (show r∈S from ⟨hr,hv⟩)⟩
  have hc : Convex ℝ A := (firstRawHigherArcLift_ordConnected b α τ hb hτ hM hNR i).convex
  have hsub : (interior A) ⊆ ((↑) : ℝ→UnitAddCircle) ⁻¹' firstHigherCritical b p M := by
    rw [← hI]
    exact inter_subset_right
  have hsub' : closure (interior A) ⊆
      ((↑) : ℝ→UnitAddCircle) ⁻¹' closure (firstHigherCritical b p M) :=
    (closure_mono hsub).trans ((AddCircle.continuous_mk' 1).closure_preimage_subset _)
  apply hsub'
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hne]
  exact subset_closure huA

/-- If a visit to I₀ is outside the closure of I₁, it is impossible
to have both a contracting fiber M−1 steps before it and an expanding
fiber M+1 steps after it. This is the finite excursion obstruction. -/
theorem firstCritical_excursion_obstruction (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    ∀ z : Torus, z.1∈firstCritical b τ → z.1∉closure (firstHigherCritical b p M) →
      ¬ ((((baseReturn p).symm^[M-1]) z).2∈firstContracting b ∧
         (((baseReturn p)^[M+1]) z).2∈firstExpanding b) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let F := baseReturn p
  intro z hz hNot ⟨hC,hE⟩
  let a := (F.symm^[M-1]) z
  let c := (F^[M+1]) z
  have hf : (F^[M-1]) a=z := by
    exact (F.right_inv.iterate (M-1)) z
  have hg : (F.symm^[M+1]) c=z := by
    exact (F.left_inv.iterate (M+1)) z
  have ha : a∈firstForwardSeed b p M := by
    refine ⟨?_,hC⟩
    change phaseOrbit p a.1 (M-1)∈firstCritical b τ
    have hp : ((F^[M-1]) a).1=phaseOrbit p a.1 (M-1) := baseReturn_first_iterate p a (M-1)
    rw [← hp]
    exact (congrArg Prod.fst hf).symm ▸ hz
  have hc : c∈firstBackwardSeed b p M := by
    refine ⟨?_,hE⟩
    change backPhaseOrbit p c.1 (M+1)∈firstCritical b τ
    rw [← baseReturn_symm_first_iterate p c (M+1)]
    exact (congrArg Prod.fst hg).symm ▸ hz
  exact hNot (firstOverlap_projection_subset_closure b α τ hb hτ hM hNR
    ⟨z,⟨⟨a,ha,hf⟩,⟨c,hc,hg⟩⟩,rfl⟩)

#print axioms criticalStrips_inter_eq_image_overlap
#print axioms secondHigherCritical_subset_first
#print axioms firstOverlap_projection_subset_closure
#print axioms firstCritical_excursion_obstruction

end
end AutonomousStrange.BaseProjective
