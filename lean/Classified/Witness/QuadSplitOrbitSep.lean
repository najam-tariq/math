module

public import Witness.QuadSplitDetStab
public import Witness.QuadSplitOrbitCount

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
open QuadraticMap
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]

/-- The standard maximal totally singular four-space of the split
eight-dimensional paired model: the second coordinate vanishes. -/
def splitW0 : Submodule K (Space K E 4) :=
  LinearMap.ker ((LinearMap.fst K (Coords K 4) E).comp
    (LinearMap.snd K (Coords K 4) (Coords K 4 × E)))

theorem mem_splitW0 {v : Space K E 4} :
    v ∈ splitW0 (K := K) (E := E) ↔ v.2.1 = 0 := by
  constructor
  · intro hv
    exact hv
  · intro hv
    exact hv

theorem splitW0_total_singular {Q : QuadraticForm K E}
    (hfin : Module.finrank K E = 0) :
    ∀ w ∈ splitW0 (K := K) (E := E), form Q 4 w = 0 := by
  haveI : Module.Finite K E := Module.Finite.of_finite
  haveI : Subsingleton E := (Module.finrank_zero_iff (R := K) (M := E)).mp hfin
  intro w hw
  have hw2 : w.2.1 = 0 := hw
  have hE : w.2.2 = (0 : E) := Subsingleton.elim _ _
  rw [form_apply, hw2, hE, map_zero Q]
  simp

theorem finrank_splitW0 (hfin : Module.finrank K E = 0) :
    Module.finrank K (splitW0 (K := K) (E := E)) = 4 := by
  haveI : Module.Finite K E := Module.Finite.of_finite
  let proj : Space K E 4 →ₗ[K] Coords K 4 :=
    (LinearMap.fst K (Coords K 4) E).comp (LinearMap.snd K (Coords K 4) (Coords K 4 × E))
  have hsurj : Function.Surjective proj := by
    intro y
    exact ⟨(0, (y, 0)), rfl⟩
  have hker : splitW0 (K := K) (E := E) = LinearMap.ker proj := rfl
  have h := LinearMap.finrank_range_add_finrank_ker proj
  have hrange : LinearMap.range proj = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top] at h
  have hcs : Module.finrank K (Coords K 4) = 4 := by simp [Coords]
  have hsp : Module.finrank K (Space K E 4) = 8 := by
    rw [space_finrank, hfin]
  rw [hker]
  omega

/-- In odd characteristic the derived orthogonal group of the split
eight-dimensional paired model has at least two orbits on maximal totally
singular four-spaces: a reflection in a nonsingular vector sends the
standard space to another one, and no derived element can do the same
because all transporters differ by an element of the stabilizer, which has
determinant one, while the reflection has determinant minus one. -/
theorem exists_separated_max_total_singular_of_odd
    {Q : QuadraticForm K E} (ha : Q.Anisotropic)
    (hfin : Module.finrank K E = 0) (h2 : (2 : K) ≠ 0) :
    ∃ W W' : Submodule K (Space K E 4),
      (∀ x ∈ W, form Q 4 x = 0) ∧ Module.finrank K W = 4 ∧
      (∀ x ∈ W', form Q 4 x = 0) ∧ Module.finrank K W' = 4 ∧
      W' ∉ orbitSet (form Q 4) W := by
  classical
  haveI : Module.Finite K E := Module.Finite.of_finite
  haveI : Subsingleton E := (Module.finrank_zero_iff (R := K) (M := E)).mp hfin
  let W := splitW0 (K := K) (E := E)
  have hWtot : ∀ x ∈ W, form Q 4 x = 0 := splitW0_total_singular (Q := Q) hfin
  have hWfin : Module.finrank K W = 4 := finrank_splitW0 (K := K) (E := E) hfin
  have hsp : Module.finrank K (Space K E 4) = 8 := by
    rw [space_finrank, hfin]
  have hnd : Nondeg (form Q 4) :=
    form_nondeg (Q := Q) ha hfin (by omega) (fun hc => by omega) 4
  let v : Space K E 4 :=
    (Pi.single (3 : Fin 4) (1 : K), (Pi.single (3 : Fin 4) (1 : K), 0))
  have hv1 : form Q 4 v = 1 := by
    rw [form_apply]
    have hdot : v.1 ⬝ᵥ v.2.1 = 1 := by
      rw [dotProduct]
      simp [v, Pi.single_apply]
    rw [hdot, map_zero Q, add_zero]
  have hv : form Q 4 v ≠ 0 := by
    rw [hv1]
    exact one_ne_zero
  let g0 : orth (form Q 4) := reflect (form Q 4) hv
  have hdet0 : detOrthHom (form Q 4) g0 = -1 := by
    apply Units.ext
    simp only [Units.val_neg, Units.val_one]
    change (LinearEquiv.det g0.val : K) = -1
    rw [LinearEquiv.coe_det]
    exact det_reflect (form Q 4) hv
  have hg02 : g0 * g0 = 1 := reflect_mul_self (form Q 4) hv
  let W' : Submodule K (Space K E 4) := W.map (g0.val : Space K E 4 →ₗ[K] Space K E 4)
  have hW'tot : ∀ x ∈ W', form Q 4 x = 0 := by
    rintro x ⟨y, hy, rfl⟩
    change form Q 4 ((g0 : Space K E 4 ≃ₗ[K] Space K E 4) y) = 0
    rw [g0.property y]
    exact hWtot y hy
  have hW'fin : Module.finrank K W' = 4 := by
    change Module.finrank K (W.map (g0.val : Space K E 4 →ₗ[K] Space K E 4)) = 4
    rw [LinearEquiv.finrank_map_eq, hWfin]
  refine ⟨W, W', hWtot, hWfin, hW'tot, hW'fin, ?_⟩
  intro hmem
  obtain ⟨g, hg⟩ := hmem
  have hdetg : detOrthHom (form Q 4) g = 1 :=
    detOrthHom_commutator_eq_one (form Q 4) g.2
  have hsq : (g0.val : Space K E 4 →ₗ[K] Space K E 4).comp
      (g0.val : Space K E 4 →ₗ[K] Space K E 4) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hval := congrArg
      (fun z : orth (form Q 4) => ((z : Space K E 4 ≃ₗ[K] Space K E 4) x)) hg02
    simpa using hval
  have hstab : W.map (((g0 * g : orth (form Q 4)).val) : Space K E 4 →ₗ[K] Space K E 4) = W := by
    have hcomp : (((g0 * g : orth (form Q 4)).val) : Space K E 4 →ₗ[K] Space K E 4) =
        (g0.val : Space K E 4 →ₗ[K] Space K E 4).comp
          (g.val : Space K E 4 →ₗ[K] Space K E 4) := rfl
    rw [hcomp]
    calc Submodule.map ((g0.val : Space K E 4 →ₗ[K] Space K E 4).comp
          (g.val : Space K E 4 →ₗ[K] Space K E 4)) W
        = (W.map (g.val : Space K E 4 →ₗ[K] Space K E 4)).map
            (g0.val : Space K E 4 →ₗ[K] Space K E 4) :=
          Submodule.map_comp (g.val : Space K E 4 →ₗ[K] Space K E 4)
            (g0.val : Space K E 4 →ₗ[K] Space K E 4) W
      _ = W'.map (g0.val : Space K E 4 →ₗ[K] Space K E 4) := by rw [← hg]
      _ = (W.map (g0.val : Space K E 4 →ₗ[K] Space K E 4)).map
            (g0.val : Space K E 4 →ₗ[K] Space K E 4) := rfl
      _ = W.map ((g0.val : Space K E 4 →ₗ[K] Space K E 4).comp
            (g0.val : Space K E 4 →ₗ[K] Space K E 4)) :=
          (Submodule.map_comp _ _ _).symm
      _ = W.map LinearMap.id := by rw [hsq]
      _ = W := Submodule.map_id W
  have hdet1 : detOrthHom (form Q 4) (g0 * g) = 1 :=
    detOrthHom_eq_one_of_stabilizes_total (form Q 4) hnd W hWtot
      (by rw [hWfin, hsp]) (g0 * g) hstab
  have hdet2 : detOrthHom (form Q 4) (g0 * g) = -1 := by
    rw [map_mul, hdet0, hdetg, mul_one]
  have hval : (-1 : K) = 1 := by
    have h := hdet1.symm.trans hdet2
    have h' := congrArg (fun u : Kˣ => (u : K)) h
    simpa using h'.symm
  apply h2
  calc (2 : K) = 1 + 1 := by norm_num
    _ = (-1) + 1 := by rw [hval]
    _ = 0 := by ring

#print axioms mem_splitW0
#print axioms splitW0_total_singular
#print axioms finrank_splitW0
#print axioms exists_separated_max_total_singular_of_odd

end
end HS.AlmostSimple.Quadratic
