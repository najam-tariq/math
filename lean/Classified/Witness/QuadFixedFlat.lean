module

public import Witness.QuadOrthogonal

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

theorem self_image {G : Type} [Group G] (F : MulAut G)
    (U : Subgroup G) (hc : Subgroup.centralizer U=U) :
    Subgroup.centralizer (U.map F.toMonoidHom)=U.map F.toMonoidHom := by
  ext g
  obtain ⟨x,rfl⟩ := F.surjective g
  constructor
  · intro hx
    refine ⟨x,?_,rfl⟩
    rw [←hc]
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    apply F.injective
    rw [map_mul,map_mul]
    exact Subgroup.mem_centralizer_iff.mp hx (F y) ⟨y,hy,rfl⟩
  rintro ⟨a,ha,he⟩
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨b,hb,rfl⟩
  rw [←he,←map_mul,←map_mul,Subgroup.mem_centralizer_iff.mp (show a∈Subgroup.centralizer U
    by rw [hc]; exact ha) b hb]

theorem fixed_flat [Finite E] (h : TwoPairs Q) (hr : Regular Q) (hd : p ∣ Nat.card E)
    (P : Subgroup (Omega (plane Q))) (hp : IsPGroup p P) (hc : SelfCentral (plane Q) P) :
    ∃ W : Submodule K (PlaneSpace K E), ∀ v,
      v∈W ↔ v∈fixedSpace (plane Q) P ∧ plane Q v=0 := by
  let W : Submodule K (PlaneSpace K E) := {
    carrier := {v | v∈fixedSpace (plane Q) P ∧ plane Q v=0}
    zero_mem' := ⟨Submodule.zero_mem _,QuadraticMap.map_zero _⟩
    add_mem' := fun {x y} hx hy => ⟨Submodule.add_mem _ hx.1 hy.1,by
      rw [QuadraticMap.map_add (plane Q),hx.2,hy.2,fixed_orthogonal Q h hr hd P hp hc hx.1 hy.1 hx.2 hy.2,
        zero_add,zero_add]⟩
    smul_mem' := fun c x hx => ⟨Submodule.smul_mem _ c hx.1,by
      rw [QuadraticMap.map_smul,hx.2,smul_zero]⟩ }
  exact ⟨W,fun _ => Iff.rfl⟩

theorem point_primary (h : TwoPairs Q) (p : ℕ) [CharP K p] :
    IsPGroup p (pointGroup Q h) := by
  rintro ⟨_,x,rfl⟩
  refine ⟨1,Subtype.ext ?_⟩
  rw [Subgroup.coe_pow,pow_one]
  change (bar _ (translation Q h x))^p=1
  rw [←map_pow,translation_pow,map_one]

#print axioms fixed_flat
#print axioms self_image
#print axioms point_primary

end
end HS.AlmostSimple.Quadratic
