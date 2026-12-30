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

variable {p : ℕ} [Fact p.Prime]

theorem fixed_injection {D : Type} [Zero D] [Finite D] (hd : p ∣ Nat.card D)
    (P : Subgroup (Omega Q)) (hp : IsPGroup p P)
    (j : D → E) (hi : Function.Injective j) (hz : j 0=0)
    (hs : ∀ g∈P, ∀ x, ∃ y, g.val.val (j x)=j y) :
    ∃ x : D, x≠0 ∧ j x∈fixedSpace Q P := by
  choose a ha using (fun g : P => hs g.val g.property)
  letI : MulAction P D := {
    smul := a
    one_smul := fun x => hi (ha 1 x).symm
    mul_smul := fun g k x => hi (by
      change j (a (g*k) x)=j (a g (a k x))
      rw [←ha,←ha,←ha]
      rfl) }
  have hh : (0:D)∈MulAction.fixedPoints P D := fun g => hi (by
    change j (a g 0)=_
    rw [←ha,hz,map_zero])
  obtain ⟨x,hx,hx0⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point D hd hh
  exact ⟨x,Ne.symm hx0,fun g hg => (ha ⟨g,hg⟩ x).trans (congrArg j (hx ⟨g,hg⟩))⟩

theorem fixed_complement [Finite E] (hd : p ∣ Nat.card E)
    (P : Subgroup (Omega (plane Q))) (hp : IsPGroup p P) (k : orth (plane Q))
    (hl : k.val (left K E)∈fixedSpace (plane Q) P)
    (hr : k.val (right K E)∈fixedSpace (plane Q) P) :
    ∃ u : E, u≠0 ∧ k.val (mid K u)∈fixedSpace (plane Q) P := by
  apply fixed_injection _ hd P hp (fun u => k.val (mid K u))
    (fun _ _ e => congrArg (fun v => v.2.2) (k.val.injective e)) (map_zero k.val)
  intro g hg u
  let t : FixPair Q := ⟨k⁻¹*g.val*k,by
    rw [act_mul,act_mul,hl g hg]; exact k.val.symm_apply_apply _,by
    rw [act_mul,act_mul,hr g hg]; exact k.val.symm_apply_apply _⟩
  refine ⟨(t.val.val (mid K u)).2.2,?_⟩
  rw [←on_mid Q t]
  exact (k.val.apply_symm_apply _).symm

#print axioms fixed_complement

end
end HS.AlmostSimple.Quadratic
