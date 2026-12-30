import NT.MathematicalPhysics.Aklt.PhysicalEffects

open Complex Finset Matrix
open scoped BigOperators Matrix ComplexOrder

namespace AKLT.FiniteTensor

open ManySite

theorem finiteHamiltonian_psd {V : Type*} [Fintype V] [LinearOrder V]
    (E : Finset (Bond V)) (z : ℕ) : (finiteHamiltonian E z).PosSemidef := by
  let H := finiteHamiltonian E z
  have hH : H.IsHermitian := finiteHamiltonian_hermitian _ _
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH (fun x => ?_)
  exact Complex.nonneg_iff.mpr ⟨finiteHamiltonian_nonnegative _ x,
    (hH.im_star_dotProduct_mulVec_self x).symm⟩

end AKLT.FiniteTensor

namespace AKLT.CoarseRegion

open FiniteTensor LocalAlgebra Site

attribute [local instance] siteDecEq

variable {d : ℕ}

/-- Ordered cut edges leaving an arbitrary physical support, counted
once from their inside endpoint. -/
abbrev Leaving (S : Finset (Site d (8*(d+1)))) :=
  {e : Site d (8*(d+1)) × Site d (8*(d+1)) //
    e.1∈S ∧ e.2∉S ∧ (lattice d (8*(d+1))).Adj e.1 e.2}

noncomputable def leavingEmbedding (S : Finset (Site d (8*(d+1)))) :
    Leaving S ↪ (↥S × PortIndex d) := by
  classical
  choose f hf he using fun u : Site d (8*(d+1)) => exact_neighbors u
  have hfind (e : Leaving S) : ∃ i, f e.val.1 i=e.val.2 := by
    have h : e.val.2∈(lattice d (8*(d+1))).neighborSet e.val.1 := e.property.2.2
    rwa [he] at h
  let idx (e : Leaving S) : PortIndex d := Classical.choose (hfind e)
  have hidx (e : Leaving S) : f e.val.1 (idx e)=e.val.2 := Classical.choose_spec (hfind e)
  refine ⟨fun e => (⟨e.val.1,e.property.1⟩,idx e),?_⟩
  intro e g h
  have h₁ : e.val.1=g.val.1 := congrArg (fun x : ↥S × PortIndex d => x.1.val) h
  have h₂ : idx e=idx g := congrArg Prod.snd h
  apply Subtype.ext
  apply Prod.ext h₁
  exact (hidx e).symm.trans ((by rw [h₁,h₂] : f e.val.1 (idx e)=f g.val.1 (idx g)).trans (hidx g))

noncomputable instance leavingFintype (S : Finset (Site d (8*(d+1)))) : Fintype (Leaving S) :=
  Fintype.ofInjective _ (leavingEmbedding S).injective

noncomputable def collar (S : Finset (Site d (8*(d+1)))) : Finset (Site d (8*(d+1))) :=
  S ∪ (univ : Finset (Leaving S)).image (fun e => e.val.2)

theorem subset_collar (S : Finset (Site d (8*(d+1)))) : S⊆collar S := subset_union_left

theorem leaving_pair_subset_collar {S : Finset (Site d (8*(d+1)))} (e : Leaving S) :
    pairSupport e.val.1 e.val.2 ⊆ collar S := by
  intro u hu
  simp only [pairSupport,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact subset_collar S e.property.1
  · exact mem_union_right _ (mem_image.mpr ⟨e,mem_univ _,rfl⟩)

abbrev PhysicalLocal (d : ℕ) (S : Finset (Site d (8*(d+1)))) :=
  LocalMatrix (Fin (2*(d+1)+1)) S

/-- The compressed physical Hamiltonian on a general finite support. -/
noncomputable def insideHamiltonian (S : Finset (Site d (8*(d+1)))) : PhysicalLocal d S :=
  compressOccupation (finiteHamiltonian (regionBonds (lattice d (8*(d+1))) S) (2*(d+1)))

noncomputable def crossingEffect {S : Finset (Site d (8*(d+1)))} (e : Leaving S) :
    PhysicalLocal d (collar S) :=
  lift (leaving_pair_subset_collar e) (physicalPairOn e.val.1 e.val.2 (2*(d+1)))

theorem crossingEffect_bounds {S : Finset (Site d (8*(d+1)))} (e : Leaving S) :
    (crossingEffect e).PosSemidef ∧ (1-crossingEffect e).PosSemidef := by
  have hP := physicalPairOn_effect e.val.1 e.val.2 e.property.2.2.ne (2*(d+1))
  exact ⟨lift_posSemidef _ hP.1,lift_effect_complement _ hP.2⟩

/-- All Hamiltonian terms touching S, with each inside or crossing
edge included exactly once. -/
noncomputable def incidentHamiltonian (S : Finset (Site d (8*(d+1)))) :
    PhysicalLocal d (collar S) :=
  lift (subset_collar S) (insideHamiltonian S)+∑ e : Leaving S, crossingEffect e

/-- The local algebraic ground-state test for every observable.
The commutator uses the full set of bond terms meeting its support. -/
def IsAlgebraicGroundState (d : ℕ) (ω : AKLTAlgebraicState d) : Prop :=
  ∀ (S : Finset (Site d (8*(d+1)))) (A : PhysicalLocal d S),
    let C := lift (subset_collar S) A
    let H := incidentHamiltonian S
    0 ≤ ω.evalLocal (collar S) (Cᴴ*(H*C-C*H))

/-- Local replacement applied directly to the ground-state condition
on the physical algebra and the exact set of crossing bonds. -/
theorem algebraicGroundState_inside_energy_bound (ω : AKLTAlgebraicState d)
    (hG : IsAlgebraicGroundState d ω) (S : Finset (Site d (8*(d+1))))
    (ψ : Config (Fin (2*(d+1)+1)) S → ℂ)
    (hψ : insideHamiltonian S *ᵥ ψ=0) (hu : ∑ j, Complex.normSq (ψ j)=1) :
    (ω.evalLocal S (insideHamiltonian S)).re ≤ (Fintype.card (Leaving S):ℝ) := by
  let T := collar S
  let H := lift (subset_collar S) (insideHamiltonian S)
  let A (j : Config (Fin (2*(d+1)+1)) S) : PhysicalLocal d T :=
    lift (subset_collar S) (resetOp ψ j)
  let φ := ω.localState T
  letI : Nonempty (Config (Fin (2*(d+1)+1)) T) := ⟨fun _ => 0⟩
  have hI : (∑ j, (A j)ᴴ * A j)=1 := by
    have he := congrArg (lift (subset_collar S)) (sum_resetOp_adjoint_product ψ hu)
    rw [lift_sum,lift_one] at he
    simp only [lift_mul,lift_conjTranspose] at he
    exact he
  have hH (j) : H*A j=0 := by
    change lift (subset_collar S) (insideHamiltonian S) * lift (subset_collar S) (resetOp ψ j)=0
    rw [←lift_mul,resetOp_annihilated _ ψ hψ j]
    exact map_zero (liftAlgHom (subset_collar S))
  have hCond (j) : 0≤(φ.eval
      ((A j)ᴴ*((H+∑ e : Leaving S, crossingEffect e)*A j-A j*(H+∑ e : Leaving S, crossingEffect e)))).re :=
    (Complex.nonneg_iff.mp (hG S (resetOp ψ j))).1
  have he := reset_energy_bound φ A H crossingEffect hI hH crossingEffect_bounds hCond
  change (ω.evalLocal T (lift (subset_collar S) (insideHamiltonian S))).re ≤ _ at he
  rwa [AlgebraicState.evalLocal_lift] at he

theorem insideHamiltonian_psd (S : Finset (Site d (8*(d+1)))) :
    (insideHamiltonian S).PosSemidef :=
  compressOccupation_psd (finiteHamiltonian_psd _ _)

theorem insideHamiltonian_energy_nonneg (ω : AKLTAlgebraicState d)
    (S : Finset (Site d (8*(d+1)))) : 0≤(ω.evalLocal S (insideHamiltonian S)).re := by
  letI : Nonempty (Config (Fin (2*(d+1)+1)) S) := ⟨fun _ => 0⟩
  exact (ω.localState S).eval_psd_nonneg _ (insideHamiltonian_psd S)

#print axioms crossingEffect_bounds
#print axioms algebraicGroundState_inside_energy_bound

end AKLT.CoarseRegion
