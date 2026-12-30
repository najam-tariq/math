import NT.GeometryAndTopology.ClosedBasis.Shear

open Finset
open scoped Classical

namespace FGBasis

noncomputable section

variable {C T V : Type} [DecidableEq C] [TopologicalSpace T] [CommRing V] [Algebra ℂ V]
variable (D : ClosedGeometry C T V)
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The same coefficient table over a deformation coefficient ring.
This is a statement about the free skein module and specialization
of bases, not about an automorphism of the skein multiplication. -/
def liftN (b : Module.Basis (Label D.compatible) R M) : M →ₗ[R] M :=
  b.constr R fun i =>
    if h : FourPants i then
      ∑ Q ∈ i.val.support.powerset.attach,
        ((-4 : R) ^ ((i.val.support \ Q.val).card)) •
          b (uniformLabel Q.val (h.1.2.1.mono (Finset.mem_powerset.mp Q.property)) 2)
    else 0

theorem liftN_basis (b : Module.Basis (Label D.compatible) R M)
    (i : Label D.compatible) :
    liftN D b (b i) =
      if h : FourPants i then
        ∑ Q ∈ i.val.support.powerset.attach,
          ((-4 : R) ^ ((i.val.support \ Q.val).card)) •
            b (uniformLabel Q.val (h.1.2.1.mono (Finset.mem_powerset.mp Q.property)) 2)
      else 0 := by simp [liftN]

theorem liftN_two (b : Module.Basis (Label D.compatible) R M)
    (P : Finset C) (hp : (P : Set C).Pairwise D.compatible) :
    liftN D b (b (uniformLabel P hp 2)) = 0 := by
  have h := uniformTwo_not_four hp
  simp [liftN,h]

theorem liftN_twice (b : Module.Basis (Label D.compatible) R M) (x : M) :
    liftN D b (liftN D b x) = 0 := by
  suffices h : (liftN D b).comp (liftN D b) = 0 from LinearMap.congr_fun h x
  apply b.ext
  intro i
  change liftN D b (liftN D b (b i)) = 0
  rw [liftN_basis D b i]
  split_ifs
  · rw [map_sum]
    apply Finset.sum_eq_zero
    intro Q _
    rw [map_smul,liftN_two,smul_zero]
  · exact map_zero _

def quantumShift (b : Module.Basis (Label D.compatible) R M) : M ≃ₗ[R] M where
  __ := LinearMap.id + liftN D b
  invFun := fun x => x-liftN D b x
  left_inv := fun x => by
    change (x+liftN D b x)-liftN D b (x+liftN D b x) = x
    rw [map_add,liftN_twice,add_zero,add_sub_cancel_right]
  right_inv := fun x => by
    change x-liftN D b x+liftN D b (x-liftN D b x) = x
    rw [map_sub,liftN_twice,sub_zero,sub_add_cancel]

theorem liftN_specializes (b : Module.Basis (Label D.compatible) R M) (φ : R →+* ℂ)
    (s : M →ₛₗ[φ] V) (hs : ∀ i, s (b i) = D.mono i) (x : M) :
    s (liftN D b x) = D.N (s x) := by
  suffices he : s.comp (liftN D b) = D.N.comp s from LinearMap.congr_fun he x
  apply b.ext
  intro i
  change s (liftN D b (b i)) = D.N (s (b i))
  rw [liftN,Module.Basis.constr_basis,hs,D.N_mono]
  split_ifs with h
  · rw [D.term_expansion _ h.1.2.1,map_sum]
    apply Finset.sum_congr rfl
    intro Q _
    rw [map_smulₛₗ,map_pow,map_neg,map_ofNat,hs]
  · exact map_zero _

theorem quantumShift_specializes (b : Module.Basis (Label D.compatible) R M)
    (φ : R →+* ℂ) (s : M →ₛₗ[φ] V) (hs : ∀ i, s (b i) = D.mono i) (x : M) :
    s (quantumShift D b x) = D.shift 1 (s x) := by
  change s (x+liftN D b x) = _
  rw [map_add,liftN_specializes D b φ s hs,D.shift_apply,one_smul]

#print axioms quantumShift_specializes

end
end FGBasis
