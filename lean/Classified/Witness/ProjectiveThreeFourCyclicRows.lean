module

public import Witness.ProjectiveThreeFourComputedField
public import Mathlib.GroupTheory.Sylow

@[expose] public section

open Matrix
open scoped MatrixGroups Pointwise

namespace HS.AlmostSimple.PSL34

abbrev V := Fin 3 → K
abbrev M := Matrix (Fin 3) (Fin 3) K
abbrev SL3 := SL(3,K)
abbrev Projective3 := PSL(3,K)

def proj : SL3 →* Projective3 := QuotientGroup.mk' (Subgroup.center SL3)

def raw : SL3 →* M where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem raw_injective : Function.Injective raw := Subtype.val_injective

def e₀ : V := Pi.single 0 1
def e₁ : V := Pi.single 1 1
def e₂ : V := Pi.single 2 1

def cyclicCols (a : M) (v : V) : M :=
  fun i j => ![v i,(a *ᵥ v) i,(a *ᵥ (a *ᵥ v)) i] j

def CompanionShape (a : M) : Prop := a *ᵥ e₀=e₁ ∧ a *ᵥ e₁=e₂

instance (a : M) : Decidable (CompanionShape a) := by unfold CompanionShape; infer_instance

private theorem nth_col (a : M) (i j : Fin 3) : (a *ᵥ Pi.single j 1) i=a i j := by
  rw [Matrix.mulVec_single_one]
  rfl

theorem from_first_column {a d g : M} (ha : CompanionShape a) (h : g*a=d*g) :
    g=cyclicCols d (g *ᵥ e₀) := by
  have h₁ : g *ᵥ e₁=d *ᵥ (g *ᵥ e₀) := by
    have he := congrArg (fun m : M => m *ᵥ e₀) h
    change (g*a) *ᵥ e₀=(d*g) *ᵥ e₀ at he
    rwa [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,ha.1] at he
  have h₂ : g *ᵥ e₂=d *ᵥ (d *ᵥ (g *ᵥ e₀)) := by
    have he := congrArg (fun m : M => m *ᵥ e₁) h
    change (g*a) *ᵥ e₁=(d*g) *ᵥ e₁ at he
    rwa [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,ha.2,h₁] at he
  apply Matrix.ext
  intro i j
  fin_cases j
  · change g i 0=(g *ᵥ e₀) i
    exact (nth_col g i 0).symm
  · change g i 1=(d *ᵥ (g *ᵥ e₀)) i
    rw [←h₁]
    exact (nth_col g i 1).symm
  · change g i 2=(d *ᵥ (d *ᵥ (g *ᵥ e₀))) i
    rw [←h₂]
    exact (nth_col g i 2).symm

theorem cyclic_first_column (d : M) (v : V) : cyclicCols d v *ᵥ e₀=v := by
  funext i
  exact nth_col (cyclicCols d v) i 0

private theorem mul_scalar_raw (a : M) (c : K) :
    a*Matrix.scalar (Fin 3) c=c • a := by
  apply Matrix.ext
  intro i j
  simp [Matrix.scalar_apply,Matrix.mul_diagonal,mul_comm]

theorem raw_scalar_of_proj_eq {x y : SL3} (h : proj x=proj y) :
    ∃ c : K, x.val=c • y.val := by
  have hz : y⁻¹*x∈Subgroup.center SL3 := QuotientGroup.eq.mp h.symm
  obtain ⟨c,_,hc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
  refine ⟨c,?_⟩
  rw [←mul_scalar_raw,hc]
  change x.val=(y*(y⁻¹*x)).val
  rw [←mul_assoc,mul_inv_cancel,one_mul]

theorem proj_eq_of_raw_scalar {x y : SL3} {c : K} (h : x.val=c • y.val) :
    proj x=proj y := by
  have he : (y⁻¹*x).val=Matrix.scalar (Fin 3) c := by
    change (y⁻¹).val*x.val=_
    rw [h,←mul_scalar_raw,←mul_assoc]
    change (y⁻¹*y).val*Matrix.scalar (Fin 3) c=_
    rw [inv_mul_cancel]
    exact Matrix.one_mul _
  have hdet := (y⁻¹*x).prop
  rw [he,Matrix.scalar_apply,Matrix.det_diagonal,Finset.prod_const] at hdet
  have hc : y⁻¹*x∈Subgroup.center SL3 :=
    Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨c,hdet,he.symm⟩
  exact (QuotientGroup.eq.mpr hc).symm

def rowMatrix {p : ℕ} (a : M) (r : Fin p × K × V) : M :=
  cyclicCols (r.2.1 • a^r.1.val) r.2.2

def RowValid {p : ℕ} (a : M) (r : Fin p × K × V) : Prop :=
  r.1.val≠0 ∧ (rowMatrix a r).det=1 ∧
    rowMatrix a r*a=(r.2.1 • a^r.1.val)*rowMatrix a r

instance {p : ℕ} (a : M) (r : Fin p × K × V) : Decidable (RowValid a r) := by
  unfold RowValid
  infer_instance

abbrev Row (p : ℕ) (a : M) := {r : Fin p × K × V // RowValid a r}

def rowLift {p : ℕ} {a : M} (r : Row p a) : SL3 :=
  ⟨rowMatrix a r.val,r.property.2.1⟩

theorem rowLift_conj {p : ℕ} {a : SL3} (r : Row p a.val) :
    (rowLift r*a*(rowLift r)⁻¹).val = r.val.2.1 • (a^r.val.1.val).val := by
  have h := r.property.2.2
  change (rowLift r).val*a.val= _ * (rowLift r).val at h
  change (rowLift r).val*a.val*((rowLift r)⁻¹).val=_
  rw [h,Matrix.mul_assoc]
  have he : (rowLift r).val*((rowLift r)⁻¹).val = (1:M) := by
    change (rowLift r*(rowLift r)⁻¹).val=(1:SL3).val
    rw [mul_inv_cancel]
  rw [he,Matrix.mul_one]
  exact congrArg (fun S : M => r.val.2.1 • S) ((map_pow raw a r.val.1.val).symm)

#print axioms from_first_column
#print axioms raw_scalar_of_proj_eq
#print axioms proj_eq_of_raw_scalar
#print axioms rowLift_conj
end HS.AlmostSimple.PSL34
