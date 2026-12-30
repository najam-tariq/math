module

public import Witness.QuadFirstLabel
public import Witness.QuadNearTravel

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

def LineSet : Set (project (orth (plane Q))) :=
  {a | ∃ g : Omega (plane Q), bar _ g=a ∧ ∃ c : K, g.val.val (left K E)=c • left K E}

theorem all_labels (h : TwoPairs Q) (ht : TransNull Q)
    (U : Subgroup (project (orth (plane Q))))
    (hs : ∀ g∈LineSet Q, ∀ a∈U, g*a*g⁻¹∈U)
    (x : Singular Q) (hx : tr Q h x.val∈U) : pointGroup Q h≤U := by
  have hl (v : E) (hv : Q v=0) : tr Q h v∈U := by
    by_cases hz : v=0
    · subst v
      exact (show tr Q h 0=1 from map_one (pointMap Q h)).symm ▸ U.one_mem
    obtain ⟨k,hk⟩ := ht x ⟨v,hv,hz⟩
    let g := restriction (liftHom Q) k
    have he : g.val.val (left K E)=left K E := (lift Q k.val).property.1
    have hg : bar _ g∈LineSet Q := ⟨g,rfl,1,by rw [he,one_smul]⟩
    have hh := hs _ hg _ hx
    rw [(tr_conj Q h g he x.val).1,show (g.val.val (mid K x.val)).2.2=v from hk] at hh
    exact hh
  rintro _ ⟨a,rfl⟩
  apply singular_generate Q h (fun v => tr Q h v∈U) hl _ a.toAdd
  intro u v hu hv
  change pointMap Q h (Multiplicative.ofAdd (u-v))∈U
  rw [show Multiplicative.ofAdd (u-v)=Multiplicative.ofAdd u * (Multiplicative.ofAdd v)⁻¹ by rw [sub_eq_add_neg]; rfl,
    map_mul,map_inv]
  exact U.mul_mem hu (U.inv_mem hv)

#print axioms all_labels

end
end HS.AlmostSimple.Quadratic
