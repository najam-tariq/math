module

public import Bridge.LargeRoots
public import Bridge.Directions
import all Bridge.Directions

public noncomputable section
namespace HS.Classified.Large
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LieType.Ree CFSG.LieType.Ree.ReeTag CFSG.LieType.Ree.LargeReeCover
open CFSG.LieType.Chevalley.RootOps
open CFSG.LieType.Ree.LargeReeInvolution
open scoped commutatorElement

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

variable {K : Type} [Field K] [Finite K] [CharP K F4.prime] {a : ℕ}
variable (hK : Nat.card K = 2 ^ (2 * a + 1))
include hK

omit [CharP K F4.prime] in
theorem twist_cancel (t : K) : (t ^ 2 ^ a) ^ (2 * 2 ^ a) = t := by
  obtain ⟨ρ,σ,hρ,hσ,h,-⟩ := large_Ree_field_powers a K hK
  rw [← hρ, ← hσ]
  exact DFunLike.congr_fun h t

omit [CharP K F4.prime] in
theorem twist_add (x y : K) : (x+y) ^ 2 ^ a = x ^ 2 ^ a + y ^ 2 ^ a := by
  obtain ⟨ρ,σ,hρ,-⟩ := large_Ree_field_powers a K hK
  simp only [←hρ, map_add]

theorem curve_mem (r : Pair) (h : OK r) (x : K) : curve a r x ∈ F4.reeGamma K a := by
  obtain ⟨hij,hd,he,hl,hs⟩ := h
  have hi : IsRoot F4.tag (rt r.1) :=
    ((isRoot_pos_iff_f4 _).mpr ⟨r.1,hij.1,hij.2.1,rfl⟩).1
  have hj : IsRoot F4.tag (rt r.2) :=
    ((isRoot_pos_iff_f4 _).mpr ⟨r.2,hij.2.2.1,hij.2.2.2.1,rfl⟩).1
  have h1 : rt r.1 ∈ F4.longRoots :=
    ⟨hi, lengthParam_eq_prime_iff.mpr (hl.trans (by decide +kernel))⟩
  have h2 : rt r.2 ∈ F4.shortRoots := ⟨hj,lengthParam_eq_one_iff.mpr hs⟩
  let u : adjointGroup F4.tag K := ⟨P r.1 x,pinnedX_mem_adjointGroup _ _⟩
  let v : adjointGroup F4.tag K := ⟨P r.2 (x ^ 2 ^ a),pinnedX_mem_adjointGroup _ _⟩
  have hu : F4.finiteReeAut K a u = v := by
    unfold u
    simp only [P, finiteReeAut_pinnedX_F4 hi]
    apply Subtype.ext
    change pinnedX F4.tag K (F4.dualRoot (rt r.1))
      (x ^ F4.relationExponent a (pinnedData F4.tag (rt r.1)).1) = P r.2 (x ^ 2 ^ a)
    rw [show F4.dualRoot (rt r.1) = rt r.2 from funext hd,
      (relationExponent_pinnedData_F4 hi).1 h1]
    rfl
  have hv : F4.finiteReeAut K a v = u := by
    unfold v
    simp only [P, finiteReeAut_pinnedX_F4 hj]
    apply Subtype.ext
    change pinnedX F4.tag K (F4.dualRoot (rt r.2))
      ((x ^ 2 ^ a) ^ F4.relationExponent a (pinnedData F4.tag (rt r.2)).1) = P r.1 x
    rw [show F4.dualRoot (rt r.2) = rt r.1 from funext he,
      (relationExponent_pinnedData_F4 hj).2 h2,twist_cancel hK]
    rfl
  apply mem_reeGamma_of_fixed (u*v).property
  change ((F4.finiteReeAut K a (u*v) : adjointGroup F4.tag K) : ModGL F4.tag K) = curve a r x
  rw [map_mul,hu,hv]
  exact (comm hij x (x ^ 2 ^ a)).eq.symm

@[expose] def ray (r : Pair) (h : OK r) : Multiplicative K →* F4.reeGamma K a where
  toFun x := ⟨curve a r x.toAdd,curve_mem hK r h _⟩
  map_one' := by
    apply Subtype.ext
    change curve a r (0 : K) = 1
    have z (i : ℕ) : P i (0:K) = 1 := pinnedX_zero _ _ _
    rw [curve,zero_pow (by positivity),z,z,mul_one]
  map_mul' x y := by
    apply Subtype.ext
    change curve a r (x.toAdd + y.toAdd) = curve a r x.toAdd * curve a r y.toAdd
    have c (i : ℕ) (s t : K) : P i (s+t) = P i s * P i t := pinnedX_add _ _ _ _ _
    unfold curve
    rw [twist_add hK,c,c]
    exact (comm h.1 y.toAdd (x.toAdd ^ 2 ^ a)).mul_mul_mul_comm _ _

theorem curve_center (x : K) : curve a Z x = centralZ K a (x ^ 2 ^ a) := by
  have h44 : rt Z.2 = centralRoot44 := by
    funext j
    change Fin 4 at j
    fin_cases j <;> decide +kernel
  have h47 : rt Z.1 = centralRoot47 := by
    funext j
    change Fin 4 at j
    fin_cases j <;> decide +kernel
  rw [curve,(comm Z_ok.1 _ _).eq,centralZ,twist_cancel hK,P,P,h44,h47]

#print axioms curve_mem
#print axioms ray
#print axioms curve_center


omit hK in
theorem conjugate (i : Fin 2) (s t : K) :
    curve a (B i) s * curve a (A i) t * (curve a (B i) s)⁻¹ =
      curve a (A i) t * curve a Z (s*t) := by
  have aux {G : Type} [Group G] (u v x y w z : G)
      (huv : Commute u v) (huy : Commute u y) (hvx : Commute v x)
      (hw : ⁅u,x⁆ = w) (hz : ⁅v,y⁆ = z) (hxz : Commute x z) :
      u*v*(x*y)*(u*v)⁻¹ = w*z*(x*y) := by
    have ex : u*v*x*(u*v)⁻¹ = w*x := by
      rw [mul_assoc u v x,hvx.eq,←hw,commutatorElement_def]
      group
    have ey : u*v*y*(u*v)⁻¹ = z*y := by
      rw [huv.eq,mul_assoc v u y,huy.eq,←hz,commutatorElement_def]
      group
    rw [show u*v*(x*y)*(u*v)⁻¹ = (u*v*x*(u*v)⁻¹)*(u*v*y*(u*v)⁻¹) by group,
      ex,ey,hxz.mul_mul_mul_comm]
  rw [(sep a (AZ i) t (s*t)).eq]
  obtain ⟨ll,ls,sl,ss⟩ := meet i
  unfold curve
  rw [mul_pow]
  exact aux (G:=ModGL F4.tag K) _ _ _ _ _ _ (comm (B_ok i).1 _ _) (comm ls _ _) (comm sl _ _)
    (bracket ll _ _) (bracket ss _ _) (comm (AZ i).2.1 _ _)

theorem central_conj (x y : Multiplicative K) (hx : x ≠ 1) (hy : y ≠ 1) :
    IsConj (ray hK Z Z_ok x) (ray hK Z Z_ok y) := by
  have hx0 : x.toAdd ≠ 0 := fun h => hx (Multiplicative.toAdd.injective h)
  have hy0 : y.toAdd ≠ 0 := fun h => hy (Multiplicative.toAdd.injective h)
  let u := Units.mk0 (y.toAdd / x.toAdd) (div_ne_zero hy0 hx0)
  let g : F4.reeGamma K a := ⟨torusPair a (u,1), torusPair_mem_reeGamma a hK _⟩
  refine isConj_iff.mpr ⟨g,Subtype.ext ?_⟩
  change torusPair a (u,1) * curve a Z x.toAdd * (torusPair a (u,1))⁻¹ = curve a Z y.toAdd
  rw [curve_center hK,curve_center hK,torusPair_conj_centralZ hK,←mul_pow,
    Units.val_mk0,div_mul_cancel₀ _ hx0]

theorem nontrivial : ∃ z, ray hK Z Z_ok z ≠ 1 := by
  refine ⟨Multiplicative.ofAdd 1,fun he => ?_⟩
  have h : curve a Z (1:K) = 1 := congrArg Subtype.val he
  rw [curve_center hK,one_pow,← centralZ_zero (K:=K) (a:=a)] at h
  exact one_ne_zero (centralZ_injective h)

end HS.Classified.Large
