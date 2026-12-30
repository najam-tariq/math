import NT.DiscreteGeometry.MixedPackings.GramRootCone
import NT.DiscreteGeometry.MixedPackings.SuspensionConfigurations
import Mathlib.Order.Filter.Cofinite

open Set Filter Matrix
open scoped Matrix Matrix.Norms.Elementwise Topology
namespace TSStack
noncomputable section

namespace Stacking

def affineCenter (S : Stacking) (F : Mat4) (u : LayerIndex→Point) (q : LayerIndex) : Point :=
  linear4 F (S.basisCenter q)+u q

/-- Full physical nonoverlap, with no restriction to an affine
displacement at individual sites. -/
def affinePackingFeasible (S : Stacking) (F : Mat4) (u : LayerIndex→Point) : Prop :=
  ∀ p q : LayerIndex, p≠q → 2≤distSq (S.affineCenter F u p) (S.affineCenter F u q)

def horizontalTranslateIndex (q : LayerIndex) (k : ℕ) : LayerIndex :=
  q+((k:ℤ) • e 0,0)

lemma horizontalTranslateIndex_injective (q : LayerIndex) :
    Function.Injective (horizontalTranslateIndex q) := by
  intro k l he
  have h := congrArg (fun z : LayerIndex => z.1 0) he
  change q.1 0+(k:ℤ)*(e 0) 0=q.1 0+(l:ℤ)*(e 0) 0 at h
  simp [e] at h
  exact h

lemma horizontalTranslateIndex_tendsto (q : LayerIndex) :
    Tendsto (horizontalTranslateIndex q) atTop cofinite := by
  rw [← Nat.cofinite_eq_atTop]
  exact (horizontalTranslateIndex_injective q).tendsto_cofinite

lemma horizontalTranslateIndex_pair_ne {p q : LayerIndex} (h : p≠q) (k : ℕ) :
    horizontalTranslateIndex p k≠horizontalTranslateIndex q k := fun he =>
  h (add_right_cancel he)

lemma basisCenter_translate_horizontal (S : Stacking) (q : LayerIndex) (h : Z3) :
    S.basisCenter (q+(h,0))=S.basisCenter q+(asReal (basisVector h),0) := by
  apply Prod.ext
  · change S.horizontal (q.2+0)+asReal (basisVector (q.1+h))=
      S.horizontal q.2+asReal (basisVector q.1)+asReal (basisVector h)
    rw [add_zero,basisVector_add',asReal_add',add_assoc]
  · change S.vertical (q.2+0)=S.vertical q.2+0
    simp

lemma translated_delta (S : Stacking) (p q : LayerIndex) (k : ℕ) :
    S.basisCenter (horizontalTranslateIndex q k)-S.basisCenter (horizontalTranslateIndex p k)=
      S.basisCenter q-S.basisCenter p := by
  unfold horizontalTranslateIndex
  rw [S.basisCenter_translate_horizontal,S.basisCenter_translate_horizontal,add_sub_add_right_eq_sub]

/-- Every originally tangent edge, translated along a horizontal
lattice line, tests the affine map itself in the limit. -/
theorem nominalContact_of_vanishing (S : Stacking) (F : Mat4) (u : LayerIndex→Point)
    (hu : Tendsto u cofinite (𝓝 0)) (hf : S.affinePackingFeasible F u)
    (p q : LayerIndex) (hΔ : distSq 0 (S.basisCenter q-S.basisCenter p)=2) :
    2≤distSq 0 (linear4 F (S.basisCenter q-S.basisCenter p)) := by
  have hpq : p≠q := by
    intro h
    subst q
    rw [sub_self] at hΔ
    norm_num [distSq,sqr] at hΔ
  let v := linear4 F (S.basisCenter q-S.basisCenter p)
  have htq := hu.comp (horizontalTranslateIndex_tendsto q)
  have htp := hu.comp (horizontalTranslateIndex_tendsto p)
  have ht := tendsto_const_nhds (x:=v) |>.add (htq.sub htp)
  rw [sub_self,add_zero] at ht
  apply ge_of_tendsto' (distSq_zero_continuous.continuousAt.tendsto.comp ht)
  intro k
  have hh := hf (horizontalTranslateIndex p k) (horizontalTranslateIndex q k)
    (horizontalTranslateIndex_pair_ne hpq k)
  rw [distSq_as_difference] at hh
  unfold affineCenter at hh
  rw [show linear4 F (S.basisCenter (horizontalTranslateIndex q k))+u (horizontalTranslateIndex q k)-
        (linear4 F (S.basisCenter (horizontalTranslateIndex p k))+u (horizontalTranslateIndex p k))=
      (linear4 F (S.basisCenter (horizontalTranslateIndex q k))-
        linear4 F (S.basisCenter (horizontalTranslateIndex p k)))+
      (u (horizontalTranslateIndex q k)-u (horizontalTranslateIndex p k)) by abel,
    ← linear4_sub_point,S.translated_delta] at hh
  exact hh

end Stacking

def integerRootSign (b : Bool) : ℤ := if b then 1 else -1

@[simp] lemma cast_integerRootSign (b : Bool) : (integerRootSign b:ℝ)=rootSign b := by
  cases b <;> simp [integerRootSign,rootSign]

def horizontalPairRoot (i j : Fin 3) (b : Bool) : Z3 :=
  Pi.single i 1+Pi.single j (integerRootSign b)

def signedAxisRoot (i : Fin 3) (b : Bool) : Z3 :=
  Pi.single i (integerRootSign b)

theorem horizontalPairRoot_mem (i j : Fin 3) (h : i≠j) (b : Bool) :
    horizontalPairRoot i j b∈horizontalRoots := by
  apply (horizontalRoots_exact _).mpr
  fin_cases i <;> fin_cases j <;> cases b <;>
    first | exact (h rfl).elim | decide

theorem signedAxisRoot_mem (i : Fin 3) (b : Bool) :
    signedAxisRoot i b∈Gap.axisUnit := by
  apply (Gap.axisUnit_exact _).mpr
  fin_cases i <;> cases b <;> decide

theorem pointVector_horizontalPairRoot (i j : Fin 3) (b : Bool) :
    pointVector (asReal (horizontalPairRoot i j b),0)=rootVector4 i.castSucc j.castSucc b := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · have hi : (Fin.last 3)≠i.castSucc := (Fin.castSucc_ne_last i).symm
    have hj : (Fin.last 3)≠j.castSucc := (Fin.castSucc_ne_last j).symm
    simp only [pointVector,rootVector4,Fin.snoc_last,Pi.add_apply,Pi.single_apply,
      if_neg hi,if_neg hj,add_zero]
  · simp [pointVector,rootVector4,horizontalPairRoot,asReal,Pi.add_apply,Pi.single_apply]

theorem pointVector_verticalPairRoot (i : Fin 3) (b : Bool) :
    pointVector (asReal (signedAxisRoot i b),1)=rootVector4 (Fin.last 3) i.castSucc b := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · have hi : (Fin.last 3)≠i.castSucc := (Fin.castSucc_ne_last i).symm
    simp only [pointVector,rootVector4,Fin.snoc_last,Pi.add_apply,Pi.single_apply,
      if_true,if_neg hi,add_zero]
  · have hl : l.castSucc≠Fin.last 3 := Fin.castSucc_ne_last l
    simp only [pointVector,rootVector4,signedAxisRoot,asReal,Fin.snoc_castSucc,Pi.add_apply,
      Pi.single_apply,if_neg hl,zero_add,Fin.castSucc_inj]
    split <;> simp

lemma ortho_offset_axis (i : Fin 3) (b : Bool) :
    Gap.ortho.horizontalOffset (signedAxisRoot i b-e 0)=asReal (signedAxisRoot i b) := by
  have h := asReal_sub (signedAxisRoot i b) (e 0)
  rw [Gap.horizontalOffset,h]
  have h0 : Gap.ortho.shift=asReal (e 0) := by
    rw [Gap.shift]
    funext k
    fin_cases k <;> norm_num [asReal,e]
  rw [h0,sub_add_cancel]

theorem swapped_rootQuadratic (C : Mat4) (i j : Fin 4) (b : Bool) :
    quadratic4 C (rootVector4 i j b)=quadratic4 C (rootVector4 j i b) := by
  rw [quadratic4_rootVector,quadratic4_rootVector]
  cases b <;> simp [rootSign] <;> ring

/-- The actual horizontal and O-gap contact differences include all
signed D₄ tests needed for a symmetric form. -/
theorem Stacking.rootCone_of_tangent_contact_tests (S : Stacking)
    {C : Mat4} (hC : Cᵀ=C) {k : ℤ} (hk : S.mark k=Gap.ortho)
    (hn : ∀ (p q : LayerIndex) (v : Point), S.basisCenter q-S.basisCenter p=v →
      distSq 0 v=2 → 0≤quadratic4 C (pointVector v)) : RootCone C := by
  apply (RootCone_iff_rootQuadratics hC).mpr
  have hHor (i j : Fin 3) (hij : i≠j) (b : Bool) :
      0≤quadratic4 C (rootVector4 i.castSucc j.castSucc b) := by
    let w := horizontalPairRoot i j b
    have hw : w∈horizontalRoots := horizontalPairRoot_mem i j hij b
    have hwD := horizontalRoots_D3 hw
    let p : LayerIndex := (0,0)
    let v : Point := (asReal w,0)
    have h2 : distSq 0 v=2 := by
      simp [v,distSq,sqr_cast,(horizontalRoots_exact _).mp hw]
    have h := hn p (p+(basisCoordinates w hwD,0)) v
      (S.basisCenter_horizontal_delta p w hwD) h2
    rwa [pointVector_horizontalPairRoot] at h
  have hMix (i : Fin 3) (b : Bool) :
      0≤quadratic4 C (rootVector4 (Fin.last 3) i.castSucc b) := by
    let z := signedAxisRoot i b-e 0
    have hz : z∈Gap.ortho.steps :=
      List.mem_map.mpr ⟨signedAxisRoot i b,signedAxisRoot_mem i b,rfl⟩
    have hzD := Gap.ortho.steps_D3 hz
    let p : LayerIndex := (0,k)
    let v : Point := (asReal (signedAxisRoot i b),1)
    have hv : (Gap.ortho.horizontalOffset z,Gap.ortho.height)=v :=
      Prod.ext (ortho_offset_axis i b) rfl
    have he := S.basisCenter_upward_delta p z hzD
    change _ = ((S.mark k).horizontalOffset z,(S.mark k).height) at he
    rw [hk,hv] at he
    have h2 : distSq 0 v=2 := by
      rw [← hv]
      simpa [distSq] using (Gap.ortho.adjacent_distance z hzD).2.mpr hz
    have h := hn p (p+(basisCoordinates z hzD,1)) v he h2
    rwa [pointVector_verticalPairRoot] at h
  intro i j hij b
  revert hij
  refine Fin.lastCases ?_ (fun a => ?_) i
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · intro h
      exact (h rfl).elim
    · intro _
      exact hMix k b
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · intro _
      rw [swapped_rootQuadratic]
      exact hMix a b
    · intro h
      exact hHor a k (fun he => h (congrArg Fin.castSucc he)) b

/-- The signed D₄ tests for an affine matrix come from horizontal
contacts and a single O interlock. Each such contact has arbitrarily
far horizontal translates, even when the gap word is not periodic. -/
theorem Stacking.gramChange_rootCone_of_vanishing (S : Stacking) (F : Mat4)
    (u : LayerIndex→Point) (hu : Tendsto u cofinite (𝓝 0))
    (hf : S.affinePackingFeasible F u) {k : ℤ} (hk : S.mark k=Gap.ortho) :
    RootCone (gramChange F) := by
  apply S.rootCone_of_tangent_contact_tests (gramChange_symmetric F) hk
  intro p q v he h2
  have hd : distSq 0 (S.basisCenter q-S.basisCenter p)=2 := by rw [he,h2]
  have hv := S.nominalContact_of_vanishing F u hu hf p q hd
  rw [quadratic4_gramChange,sub_nonneg,h2]
  simpa only [he] using hv

#print axioms Stacking.nominalContact_of_vanishing
#print axioms Stacking.gramChange_rootCone_of_vanishing

end
end TSStack
