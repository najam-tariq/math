module

public import Witness.QuadAnisotropic
public import Witness.PolarPlane

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


open BinarySp (NZ nz_card)
variable [Finite K] [Finite E] (h : Q.Anisotropic) (hs : Nat.card E=Nat.card K^2)

def perp (v : E) := LinearMap.ker (Q.polarBilin v)

include h hs in
theorem perp_count (hv : v≠0) : Nat.card (perp Q v)=Nat.card K := by
  obtain ⟨x,hx⟩ := no_radical Q h hs hv
  have he : LinearMap.range (Q.polarBilin v)=⊤ := by
    apply top_unique
    intro t _
    refine ⟨(t / polar Q v x) • x,?_⟩
    rw [map_smul,smul_eq_mul,polarBilin_apply_apply,div_mul_cancel₀ _ hx]
  have hc := Polar.card_linear (Q.polarBilin v)
  rw [he,Nat.card_congr (Submodule.topEquiv (R:=K) (M:=K)).toEquiv,hs,pow_two] at hc
  exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=K)) hc.symm

include h hs in
theorem perp_line (hv : v≠0) (hw : w≠0) (he : polar Q v w=0)
    (hz : polar Q v z=0) : ∃ b : K, b • w=z := by
  let f := fun b : K => (⟨b • w,by
    change polar Q v _=0
    rw [polar_smul_right,he,smul_zero]⟩ : perp Q v)
  have hi : Function.Injective f := fun _ _ e => smul_left_injective K hw
    (congrArg (fun a : perp Q v => a.val) e)
  obtain ⟨b,hb⟩ := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi,(perp_count Q h hs hv).symm⟩).2 ⟨z,hz⟩
  exact ⟨b,congrArg (fun a : perp Q v => a.val) hb⟩

abbrev level (v : E) := {x | Q x=Q v}

def orbitMap (h : Q.Anisotropic) (v : E) (x : NZ E) : ↥(level Q v) :=
  let g := reflect Q (v:=x.val) (fun e => x.property (h _ e))
  ⟨g.val v,g.property v⟩

omit [Finite K] [Finite E] in
theorem orbit_fixed (v : E) (x : NZ E) :
    (orbitMap Q h v x).val=v ↔ polar Q v x.val=0 := by
  unfold orbitMap
  dsimp only
  rw [reflect_apply,sub_eq_self,smul_eq_zero,mul_eq_zero,polar_comm Q x.val v]
  simp [x.property,show Q x.val≠0 from fun e => x.property (h _ e)]

#print axioms perp_line

end
end HS.AlmostSimple.Quadratic
