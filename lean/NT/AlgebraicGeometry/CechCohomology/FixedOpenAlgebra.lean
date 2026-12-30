import Mathlib

namespace SerreFAC
noncomputable section

universe u v

/-- The ordinary cochain algebra behind forgetting a distinguished
member. No acyclicity is assumed in degree zero. -/
structure IntegralComplex where
  C : ℕ → Type u
  [groups : ∀ n, AddCommGroup (C n)]
  d : ∀ n, C n →+ C (n+1)
  square : ∀ n (x : C n), d (n+1) (d n x)=0
attribute [instance] IntegralComplex.groups

def IntegralComplex.ExactAt (A : IntegralComplex) (n : ℕ) : Prop :=
  ∀ z : A.C (n+1), A.d (n+1) z=0 → ∃ u : A.C n, A.d n u=z

structure Forget (A : IntegralComplex.{u}) (B : IntegralComplex.{v}) where
  project : ∀ n, B.C n →+ A.C n
  commute : ∀ n (x : B.C n), project (n+1) (B.d n x)=A.d n (project n x)
  onto : ∀ n, Function.Surjective (project n)

variable {A : IntegralComplex.{u}} {B : IntegralComplex.{v}} (p : Forget A B)

/-- If the base is acyclic in positive degree q, every q-cocycle
has a cohomologous representative in the forgetful kernel. -/
theorem Forget.kernel_surjects (n : ℕ) (ha : A.ExactAt n)
    (z : B.C (n+1)) (hz : B.d (n+1) z=0) :
    ∃ u : B.C n, B.d (n+1) (z-B.d n u)=0 ∧ p.project (n+1) (z-B.d n u)=0 := by
  have hA : A.d (n+1) (p.project (n+1) z)=0 := by
    rw [← p.commute (n+1),hz,map_zero]
  obtain ⟨a,ha⟩ := ha _ hA
  obtain ⟨u,hu⟩ := p.onto n a
  refine ⟨u,?_,?_⟩
  · rw [map_sub,hz,B.square,sub_zero]
  · rw [map_sub,p.commute,hu,ha,sub_self]

/-- If the base is acyclic in degree q−1, a degree-q kernel
cocycle that is a boundary already has a primitive in the kernel. -/
theorem Forget.kernel_detects_boundaries (n : ℕ) (ha : A.ExactAt n)
    (u : B.C (n+1)) (hu : p.project (n+2) (B.d (n+1) u)=0) :
    ∃ v : B.C (n+1), p.project (n+1) v=0 ∧ B.d (n+1) v=B.d (n+1) u := by
  have hA : A.d (n+1) (p.project (n+1) u)=0 := (p.commute (n+1) u).symm.trans hu
  obtain ⟨a,ha⟩ := ha _ hA
  obtain ⟨w,hw⟩ := p.onto n a
  refine ⟨u-B.d n w,?_,?_⟩
  · rw [map_sub,p.commute,hw,ha,sub_self]
  · rw [map_sub,B.square,sub_zero]

#print axioms Forget.kernel_surjects
#print axioms Forget.kernel_detects_boundaries

end
end SerreFAC
