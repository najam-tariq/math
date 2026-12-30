module

public import Witness.QuadLineKernel

@[expose] public section

open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000


variable {L : E ≃+ E} {σ : K ≃+* K} {c : K}

def bySim (hs : Similitude Q L σ c) (g : orth Q) : orth Q := by
  let T := (L.symm.trans g.val.toAddEquiv).trans L
  refine ⟨{ T with map_smul' := ?_ },?_⟩
  · intro a x
    obtain ⟨r,rfl⟩ := σ.surjective a
    obtain ⟨y,rfl⟩ := L.surjective x
    change L (g.val (L.symm (σ r • L y)))=σ r • L (g.val (L.symm (L y)))
    rw [←hs.2.1,L.symm_apply_apply,L.symm_apply_apply,map_smul,hs.2.1]
  intro x
  change Q (L (g.val (L.symm x)))=Q x
  rw [hs.2.2,g.property,←hs.2.2,L.apply_symm_apply]

def simOrth (hs : Similitude Q L σ c) : orth Q →* orth Q where
  toFun := bySim Q hs
  map_one' := ortho_ext _ (fun x => L.apply_symm_apply x)
  map_mul' g k := by
    apply ortho_ext
    intro x
    change L (g.val (k.val (L.symm x)))=L (g.val (L.symm (L (k.val (L.symm x)))))
    rw [L.symm_apply_apply]

abbrev simOmega (hs : Similitude Q L σ c) := restriction (simOrth Q hs)

theorem sim_apply (hs : Similitude Q L σ c) (g : Omega Q) (x : E) :
    (simOmega Q hs g).val.val (L x)=L (g.val.val x) := by
  change L (g.val.val (L.symm (L x)))=_
  rw [L.symm_apply_apply]

def Induced (F : MulAut (project (orth Q))) : Prop :=
  ∃ (L : E ≃+ E) (σ : K ≃+* K) (c : K) (hs : Similitude Q L σ c),
    ∀ g : Omega Q, F (bar Q g)=bar Q (simOmega Q hs g)

#print axioms sim_apply

end
end HS.AlmostSimple.Quadratic
