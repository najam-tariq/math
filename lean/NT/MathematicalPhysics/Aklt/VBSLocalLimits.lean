import NT.MathematicalPhysics.Aklt.AKLTConjecture

open Complex Finset Matrix Filter
open scoped BigOperators Matrix ComplexOrder Topology

namespace AKLT.CoarseRegion

open Site FiniteTensor LocalAlgebra ManySite

attribute [local instance] siteDecEq

variable {d : ℕ}

private theorem finite_zero_energy_each_bond (S : Finset (Site d (8*(d+1))))
    (σ : MatrixState (Config (Fin (2*(d+1)+1)) S))
    (hE : (σ.eval (insideHamiltonian S)).re=0)
    (x y : S) (hxy : (lattice d (8*(d+1))).Adj x.val y.val) :
    σ.eval (lift (pairSupport_subset S x y) (physicalPairOn x.val y.val (2*(d+1))))=0 := by
  let E := regionBonds (lattice d (8*(d+1))) S
  let P (e : Bond (↥S)) : PhysicalLocal d S :=
    lift (pairSupport_subset S e.lo e.hi) (physicalPairOn e.lo.val e.hi.val (2*(d+1)))
  letI : Nonempty (Config (Fin (2*(d+1)+1)) S) := ⟨fun _ => 0⟩
  have hp (e : Bond (↥S)) : (P e).PosSemidef :=
    lift_posSemidef _ (physicalPairOn_effect e.lo.val e.hi.val
      (fun he => e.ne (Subtype.ext he)) (2*(d+1))).1
  have he : ∑ e∈E, (σ.eval (P e)).re=0 := by
    unfold insideHamiltonian at hE
    rw [physicalHamiltonian_eq_sum_local,map_sum,Complex.re_sum] at hE
    exact hE
  have hPos (e : Bond (↥S)) : 0≤(σ.eval (P e)).re := σ.eval_psd_nonneg _ (hp e)
  let b := orient x y (fun he => hxy.ne (congrArg Subtype.val he))
  have hb : b∈E := by
    apply (mem_graphBonds _ _).mpr
    unfold b orient
    split
    · exact hxy
    · exact hxy.symm
  have hr := (sum_eq_zero_iff_of_nonneg (fun e _ => hPos e)).mp he b hb
  have hi : (σ.eval (P b)).im=0 := by
    have hs := σ.expect_adjoint (P b)
    rw [(hp b).isHermitian.eq] at hs
    exact Complex.conj_eq_iff_im.mp hs
  have hz : σ.eval (P b)=0 := Complex.ext hr hi
  by_cases ho : x<y
  · simpa only [P,b,orient,dif_pos ho] using hz
  · simp only [P,b,orient,dif_neg ho] at hz
    rwa [lift_physicalPair_swap] at hz

/-- The local limit condition for finite states in their physical
occupation spaces, along an exhaustion by finite supports. -/
def IsVBSLocalLimit (ω : AKLTAlgebraicState d)
    (S : ℕ → Finset (Site d (8*(d+1))))
    (σ : ∀ n, MatrixState (Config (Fin (2*(d+1)+1)) (S n))) : Prop :=
  ∀ (T : Finset (Site d (8*(d+1)))) (A : PhysicalLocal d T),
    Tendsto (fun n => if h : T⊆S n then (σ n).eval (lift h A) else 0)
      atTop (𝓝 (ω.evalLocal T A))

/-- Every actual local limit of finite zero-energy VBS states is
frustration free. The finite energies may come from arbitrary
admissible valence-bond boundary tensors. -/
theorem frustrationFree_of_vbs_local_limit (ω : AKLTAlgebraicState d)
    (S : ℕ → Finset (Site d (8*(d+1))))
    (σ : ∀ n, MatrixState (Config (Fin (2*(d+1)+1)) (S n)))
    (hcover : ∀ T, ∀ᶠ n in atTop, T⊆S n)
    (hE : ∀ n, ((σ n).eval (insideHamiltonian (S n))).re=0)
    (hlim : IsVBSLocalLimit ω S σ) : IsFrustrationFree d ω := by
  intro x y hxy
  let T := pairSupport x y
  let A := physicalPairOn x y (2*(d+1))
  let f (n : ℕ) := if h : T⊆S n then (σ n).eval (lift h A) else 0
  have he : ∀ᶠ n in atTop, f n=0 := by
    refine (hcover T).mono (fun n hn => ?_)
    have hx : x∈S n := hn (by simp [T,pairSupport])
    have hy : y∈S n := hn (by simp [T,pairSupport])
    rw [show f n=(σ n).eval (lift hn A) from dif_pos hn]
    exact finite_zero_energy_each_bond (S n) (σ n) (hE n) ⟨x,hx⟩ ⟨y,hy⟩ hxy
  have hg : (fun _ : ℕ => (0:ℂ)) =ᶠ[atTop] f := he.mono (fun _ h => h.symm)
  exact tendsto_nhds_unique (hlim T A) (Tendsto.congr' hg tendsto_const_nhds)

#print axioms frustrationFree_of_vbs_local_limit

end AKLT.CoarseRegion
