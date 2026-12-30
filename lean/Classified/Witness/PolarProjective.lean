module

public import Witness.PolarOrbitSize
public import Mathlib.GroupTheory.Sylow

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

abbrev P (B : Form K V) := sp B ⧸ Subgroup.center (sp B)
abbrev proj := QuotientGroup.mk' (Subgroup.center (sp B))

def root (v : V) (a : K) : P B := proj B (tr B v a)

variable {v w : V}

theorem tr_inj (hv : v≠0) : Function.Injective (tr B v) := by
  intro c d he
  obtain ⟨x,hx⟩ := partner B hv
  have h := congrArg (fun g : sp B => g.val x) he
  try dsimp only at h
  rw [tr_apply,tr_apply,hx,mul_one,mul_one,add_right_inj] at h
  exact smul_left_injective K hv h

theorem tr_scale (v : V) (c a : K) : tr B (c • v) a=tr B v (c^2*a) := by
  apply sp_ext B
  intro x
  rw [tr_apply,tr_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,←mul_smul]
  congr 2
  ring

theorem tr_vector {c a : K} (ha : a≠0) (hv : v≠0)
    (he : tr B v a=tr B w c) : ∃ t : K, t≠0 ∧ v=t • w := by
  obtain ⟨x,hx⟩ := partner B hv
  have h := congrArg (fun g : sp B => g.val x) he
  try dsimp only at h
  rw [tr_apply,tr_apply,hx,mul_one,add_right_inj] at h
  have hz : v=(a⁻¹*(c*B.pair w x)) • w := by rw [mul_smul,←h,inv_smul_smul₀ ha]
  exact ⟨_,fun e => hv (by rwa [e,zero_smul] at hz),hz⟩

theorem center_sq {z : sp B} (hz : z∈Subgroup.center (sp B)) : z*z=1 := by
  apply sp_ext B
  intro x
  by_cases hx : x=0
  · simp [hx]
  have h := conj_tr B z x 1
  rw [←Subgroup.mem_center_iff.mp hz _,mul_inv_cancel_right] at h
  obtain ⟨a,_,ha⟩ := tr_vector B one_ne_zero (z.val.map_ne_zero_iff.mpr hx) h.symm
  have he : a^2=1 := by
    rw [ha,tr_scale,mul_one] at h
    exact tr_inj B hx h.symm
  rw [act_mul,ha,map_smul,ha,←mul_smul,←pow_two,he,one_smul,act_one]

theorem proj_unique {g h : sp B} {p : ℕ} (hp : Odd p) (hg : g^p=1) (hh : h^p=1)
    (he : proj B g=proj B h) : g=h := by
  let z := g*h⁻¹
  have hz : z∈Subgroup.center (sp B) := (QuotientGroup.eq_one_iff z).mp (by
    change proj B (g*h⁻¹)=1
    rw [map_mul,map_inv,he,mul_inv_cancel])
  have he' : z*h=g := inv_mul_cancel_right g h
  have hc : Commute z h := (Subgroup.mem_center_iff.mp hz h).symm
  have h1 : z^p=1 := by
    rw [←he',hc.mul_pow,hh,mul_one] at hg
    exact hg
  obtain ⟨k,rfl⟩ := hp
  rw [pow_succ,pow_mul,pow_two,center_sq B hz,one_pow,one_mul] at h1
  exact mul_inv_eq_one.mp h1

theorem tr_pow (v : V) (c : K) (m : ℕ) : tr B v c ^ m=tr B v ((m:K)*c) := by
  induction m with
  | zero => simp [tr_zero]
  | succ m ih => rw [pow_succ,ih,←tr_add,Nat.cast_succ,add_mul,one_mul]

theorem tr_char (p : ℕ) [CharP K p] (v : V) (c : K) : tr B v c ^ p=1 := by
  rw [tr_pow,CharP.cast_eq_zero K p,zero_mul,tr_zero]

theorem root_inj {p : ℕ} [CharP K p] (hp : Odd p) (hv : v≠0) :
    Function.Injective (root B v) :=
  fun _ _ h => tr_inj B hv (proj_unique B hp (tr_char B _ _ _) (tr_char B _ _ _) h)

theorem root_conj (g : sp B) (v : V) (a : K) :
    proj B g * root B v a * (proj B g)⁻¹=root B (g.val v) a := by
  rw [root,root,←map_inv,←map_mul,←map_mul,conj_tr]

#print axioms center_sq
#print axioms root_inj

end
end HS.AlmostSimple.Polar
