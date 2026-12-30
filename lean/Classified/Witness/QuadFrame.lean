module

public import Witness.QuadRoot

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

variable {D : Type} [AddCommGroup D] [Module K D]


structure Frame (Q : QuadraticForm K E) (D : Type) [AddCommGroup D] [Module K D] where
  v : E
  u : E
  a : E
  b : E
  L : D →ₗ[K] E
  qv : Q v=0
  qu : Q u=0
  qa : Q a=0
  qb : Q b=0
  va : polar Q v a=1
  ub : polar Q u b=1
  vu : polar Q v u=0
  vb : polar Q v b=0
  au : polar Q a u=0
  ab : polar Q a b=0
  vl : ∀ x, polar Q v (L x)=0
  ul : ∀ x, polar Q u (L x)=0
  al : ∀ x, polar Q a (L x)=0
  bl : ∀ x, polar Q b (L x)=0
  onto : ∀ x, x≠0 → ∀ t : K, ∃ y, polar Q (L x) (L y)=t

theorem wing (hu : Q u=0) (hv : Q v=0) (hvu : polar Q v u=0)
    (hw : polar Q u w=0) (hvw : polar Q v w=0) (hz : polar Q v z=0)
    (huz : polar Q u z=1) (ht : ∀ t : K, shear Q v (t • u)∈commutator (orth Q)) :
    shear Q v w∈commutator (orth Q) := by
  have he := shifted_mem Q hu hv hvu hw hvw hz
  rw [huz,one_smul,sub_eq_add_neg,shear_add Q hv hvw (by simp [hvu])] at he
  exact (Subgroup.mul_mem_cancel_right _ (by rw [←neg_smul]; apply ht)).mp he

variable (F : Frame Q D) [Nontrivial D]

theorem base_mem (t : K) : shear Q F.v (t • F.u)∈commutator (orth Q) := by
  obtain ⟨x,hx⟩ := exists_ne (0:D)
  obtain ⟨y,hy⟩ := F.onto x hx 1
  exact root_mem Q F.qu F.qv F.vu (F.ul x) (F.vl x) (F.vl y) (F.ul y) hy t

theorem first_mem (x : D) : shear Q F.v (F.L x)∈commutator (orth Q) :=
  wing Q F.qu F.qv F.vu (F.ul x) (F.vl x) F.vb F.ub (base_mem Q F)

theorem second_mem (x : D) : shear Q F.u (F.L x)∈commutator (orth Q) := by
  have he : polar Q F.u F.v=0 := by rw [polar_comm,F.vu]
  obtain ⟨y,hy⟩ := exists_ne (0:D)
  obtain ⟨z,hz⟩ := F.onto y hy 1
  exact wing Q F.qv F.qu he (F.vl x) (F.ul x) (by rw [polar_comm,F.au]) F.va
    (root_mem Q F.qv F.qu he (F.vl y) (F.ul y) (F.ul z) (F.vl z) hz)

theorem opposite_mem (x : D) : shear Q F.a (F.L x)∈commutator (orth Q) := by
  obtain ⟨y,hy⟩ := exists_ne (0:D)
  obtain ⟨z,hz⟩ := F.onto y hy 1
  exact wing Q F.qu F.qa F.au (F.ul x) (F.al x) F.ab F.ub
    (root_mem Q F.qu F.qa F.au (F.ul y) (F.al y) (F.al z) (F.ul z) hz)

#print axioms first_mem
#print axioms second_mem
#print axioms opposite_mem

end
end HS.AlmostSimple.Quadratic
