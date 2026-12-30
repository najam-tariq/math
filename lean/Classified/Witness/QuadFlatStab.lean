module

public import Witness.QuadPushStab

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


theorem lift_normal {G : Type} [Group G] {p : ℕ}
    (hz : ∀ z∈Subgroup.center G, ∀ n : ℕ, z^(p^n)=1 → z=1)
    (P : Subgroup G) (hp : IsPGroup p P) (F : MulAut (G ⧸ Subgroup.center G))
    (U : Subgroup (G ⧸ Subgroup.center G)) (hm : P.map (centralProjection G)=U.map F.toMonoidHom)
    (g k : G) (he : F (centralProjection G g)=centralProjection G k)
    (hs : ∀ a∈U, centralProjection G g*a*(centralProjection G g)⁻¹∈U) :
    ∀ a∈P, k*a*k⁻¹∈P := by
  have ht : P.map (MulAut.conj k).toMonoidHom ≤ P := by
    apply primary_lifts_le hz (hp.map _) hp
    rw [hm]
    rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    have hb : centralProjection G a∈U.map F.toMonoidHom := by rw [←hm]; exact ⟨a,ha,rfl⟩
    obtain ⟨b,hb,hb'⟩ := hb
    refine ⟨_,hs b hb,?_⟩
    change F _=centralProjection G (k*a*k⁻¹)
    change F b=_ at hb'
    rw [map_mul,map_mul,map_inv,he,hb',map_mul,map_mul,map_inv]
  exact fun a ha => ht ⟨a,ha,rfl⟩

def Compatible (F : MulAut (project (orth Q))) (e : E) (W : Submodule K E) :=
  ∀ g k : Omega Q, F (bar Q g)=bar Q k → g.val.val e=e → ∀ x∈W, k.val.val x∈W

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000


theorem compatible_flat (h : TwoPairs Q) (p : ℕ) [Fact p.Prime] [CharP K p]
    (F : MulAut (project (orth (plane Q)))) (P : Subgroup (Omega (plane Q)))
    (hm : P.map (bar (plane Q))=(pointGroup Q h).map F.toMonoidHom) (hp : IsPGroup p P)
    (W : Submodule K (PlaneSpace K E))
    (hw : ∀ v, v∈W ↔ v∈fixedSpace (plane Q) P ∧ plane Q v=0) :
    Compatible (plane Q) F (left K E) W := by
  intro g k he hg x hx
  have hz (z) (ha : z∈Subgroup.center (Omega (plane Q))) (n : ℕ) :=
    center_primary Q h p ha (n:=n)
  have hh : F (bar _ g⁻¹)=bar _ k⁻¹ := by rw [map_inv,map_inv,map_inv,he]
  have hs := lift_normal hz P hp F _ hm _ _ hh (point_stab Q h g⁻¹ (inverse_at _ hg))
  obtain ⟨hx',hq⟩ := (hw x).mp hx
  refine (hw _).mpr ⟨?_,(k.val.property _).trans hq⟩
  intro a ha
  have ht := hx' _ (hs a ha)
  rw [inv_inv] at ht
  change k.val.val.symm (a.val.val (k.val.val x))=x at ht
  exact (k.val.val.symm_apply_eq.mp ht)

#print axioms compatible_flat

end
end HS.AlmostSimple.Quadratic
