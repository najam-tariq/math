module

public import Witness.QuadFixed

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000


def SelfCentral (P : Subgroup (Omega Q)) : Prop :=
  Subgroup.centralizer (P.map (bar Q))=P.map (bar Q)

theorem central_fixes (hz : ∀ g∈Subgroup.center (Omega Q), ∃ c : K, ∀ v, g.val.val v=c • v)
    (P : Subgroup (Omega Q)) (hc : SelfCentral Q P) (a : Omega Q)
    (ha : ∀ g∈P, Commute g a)
    (hx : v∈fixedSpace Q P) (hne : v≠0) (hv : a.val.val v=v)
    (hy : w∈fixedSpace Q P) : a.val.val w=w := by
  have hm : bar Q a∈P.map (bar Q) := by
    rw [←show Subgroup.centralizer (P.map (bar Q))=P.map (bar Q) from hc]
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨g,hg,rfl⟩
    exact ((ha g hg).map (bar Q)).eq
  obtain ⟨b,hb,he⟩ := hm
  obtain ⟨c,hc'⟩ := hz _ (central_div he.symm)
  have ht (x) (h : x∈fixedSpace Q P) : a.val.val x=c • x := by
    have hf := hc' x
    rw [Subgroup.coe_mul,act_mul,h _ (P.inv_mem hb)] at hf
    exact hf
  have hc1 : c=1 := smul_left_injective K hne ((ht v hx).symm.trans (hv.trans (one_smul K v).symm))
  rw [ht _ hy,hc1,one_smul]

#print axioms central_fixes

end
end HS.AlmostSimple.Quadratic
