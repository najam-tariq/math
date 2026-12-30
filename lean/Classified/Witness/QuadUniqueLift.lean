module

public import Witness.QuadImage

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem primary_lifts_le {G : Type} [Group G]
    (hz : ∀ z∈Subgroup.center G, ∀ n : ℕ, z^(p^n)=1 → z=1)
    {P T : Subgroup G} (hp : IsPGroup p P) (ht : IsPGroup p T)
    (he : P.map (centralProjection G) ≤ T.map (centralProjection G)) : P≤T := by
  intro a ha
  obtain ⟨b,hb,he'⟩ := he ⟨a,ha,rfl⟩
  obtain ⟨i,hi⟩ := hp ⟨a,ha⟩
  obtain ⟨j,hj⟩ := ht ⟨b,hb⟩
  have h1 : a^(p^i)=1 := congrArg Subtype.val hi
  have h2 : b^(p^j)=1 := congrArg Subtype.val hj
  have ha' : a^(p^(i+j))=1 := by rw [pow_add,pow_mul,h1,one_pow]
  have hb' : b^(p^(i+j))=1 := by rw [add_comm i,pow_add,pow_mul,h2,one_pow]
  have h := central_div he'.symm
  have hc : Commute (a*b⁻¹) b := (Subgroup.mem_center_iff.mp h _).symm
  have hh := hc.mul_pow (p^(i+j))
  rw [inv_mul_cancel_right,ha',hb',mul_one] at hh
  exact (mul_inv_eq_one.mp (hz _ h (i+j) hh.symm)).symm ▸ hb

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000


theorem unique_lift (h : TwoPairs Q) [CharP K p]
    {P T : Subgroup (Omega (plane Q))} (hp : IsPGroup p P) (ht : IsPGroup p T)
    (he : P.map (bar (plane Q))=T.map (bar (plane Q))) : P=T := by
  have hz (z) (ha : z∈Subgroup.center (Omega (plane Q))) (n : ℕ) :=
    center_primary Q h p ha (n:=n)
  exact le_antisymm (primary_lifts_le hz hp ht he.le) (primary_lifts_le hz ht hp he.ge)

#print axioms unique_lift

end
end HS.AlmostSimple.Quadratic
