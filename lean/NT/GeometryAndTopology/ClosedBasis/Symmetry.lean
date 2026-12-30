import NT.GeometryAndTopology.ClosedBasis.Shear

open Finset Set Filter Topology
open scoped Classical

namespace FGBasis

noncomputable section

variable {C T V : Type*} [DecidableEq C] [TopologicalSpace T] [CommRing V] [Algebra ℂ V]
variable {compatible : C → C → Prop}

theorem pants_image (e : Equiv.Perm C)
    (h : ∀ a b, compatible (e a) (e b) ↔ compatible a b)
    {P : Finset C} (hp : Pants compatible P) : Pants compatible (P.image e) := by
  refine ⟨(Finset.card_image_of_injective P e.injective).trans hp.1,?_ ,?_⟩
  · rintro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact (h a b).mpr (hp.2.1 ha hb (fun e' => hne (congrArg e e')))
  · intro x hx
    refine Finset.mem_image.mpr ⟨e.symm x,?_ ,e.apply_symm_apply x⟩
    apply hp.2.2
    intro y hy
    apply (h _ _).mp
    rw [e.apply_symm_apply]
    exact hx (e y) (Finset.mem_image_of_mem _ hy)

theorem pants_image_iff (e : Equiv.Perm C)
    (h : ∀ a b, compatible (e a) (e b) ↔ compatible a b) (P : Finset C) :
    Pants compatible (P.image e) ↔ Pants compatible P := by
  refine ⟨fun hp => ?_,pants_image e h⟩
  have h' (a b) : compatible (e.symm a) (e.symm b) ↔ compatible a b := by
    simpa using (h (e.symm a) (e.symm b)).symm
  have hs : (P.image e).image e.symm = P := by
    rw [Finset.image_image]
    simp
  exact hs ▸ pants_image e.symm h' hp

variable (D : ClosedGeometry C T V)

/-- The mapping class action on curves, weights, and trace functions.
Only these geometric action facts are needed for equivariance. -/
structure Symmetry where
  curve : Equiv.Perm C
  label : Equiv.Perm (Label D.compatible)
  compatible : ∀ a b, D.compatible (curve a) (curve b) ↔ D.compatible a b
  support : ∀ i, (label i).val.support = i.val.support.image curve
  weights : ∀ i a, (label i).val (curve a) = i.val a
  action : V ≃ₐ[ℂ] V
  trace : ∀ a, action (D.trace a) = D.trace (curve a)

variable {D}

theorem Symmetry.mono (S : Symmetry D) (i : Label D.compatible) :
    S.action (D.mono i) = D.mono (S.label i) := by
  rw [D.mono_trace,D.mono_trace]
  unfold traceMonomial
  rw [S.support, map_prod, Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro a _
    rw [map_pow,S.trace,S.weights]
  · intro a _ b _ h
    exact S.curve.injective h

theorem Symmetry.term_map (S : Symmetry D) (P : Finset C) :
    S.action (D.term P) = D.term (P.image S.curve) := by
  unfold ClosedGeometry.term
  rw [map_prod,Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro a _
    rw [map_sub,map_pow,S.trace,map_ofNat]
  · intro a _ b _ h
    exact S.curve.injective h

theorem Symmetry.four_iff (S : Symmetry D) (i : Label D.compatible) :
    FourPants (S.label i) ↔ FourPants i := by
  unfold FourPants
  rw [S.support, pants_image_iff S.curve S.compatible]
  apply and_congr_right
  intro _
  have hs (a : C) : weightsOf (i.val.support.image S.curve) 4 (S.curve a) =
      weightsOf i.val.support 4 a := by
    simp [Finset.mem_image]
  constructor
  · intro h
    ext a
    have hg := congrFun (congrArg DFunLike.coe h) (S.curve a)
    rwa [show (S.label i).val (S.curve a) = i.val a from S.weights _ _,hs] at hg
  · intro h
    ext a
    obtain ⟨a,rfl⟩ := S.curve.surjective a
    rw [S.weights,hs]
    exact congrFun (congrArg DFunLike.coe h) a

theorem Symmetry.N_commutes (S : Symmetry D) (x : V) :
    D.N (S.action x) = S.action (D.N x) := by
  have h : D.N.comp S.action.toLinearMap = S.action.toLinearMap.comp D.N := by
    apply D.mono.ext
    intro i
    change D.N (S.action (D.mono i)) = S.action (D.N (D.mono i))
    rw [S.mono,D.N_mono,D.N_mono,S.four_iff]
    split_ifs
    · rw [S.support,S.term_map]
    · simp
  exact LinearMap.congr_fun h x

theorem Symmetry.shift_commutes (S : Symmetry D) (c : ℂ) (x : V) :
    D.shift c (S.action x) = S.action (D.shift c x) := by
  have hsm : S.action (c • D.N x) = c • S.action (D.N x) :=
    S.action.toLinearEquiv.map_smul c (D.N x)
  rw [D.shift_apply,D.shift_apply,S.N_commutes,map_add,hsm]

#print axioms Symmetry.shift_commutes

end
end FGBasis
