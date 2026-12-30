import NT.DiscreteGeometry.MixedPackings.Euclidean
import Mathlib.Algebra.Ring.Periodic

open Set Real

namespace TSStack
noncomputable section

private theorem gap_height_injective : Function.Injective Gap.height := by
  intro a b hab
  have h := congrArg (fun t : ℝ => t^2) hab
  change a.height^2 = b.height^2 at h
  rw [Gap.height_sq,Gap.height_sq] at h
  cases a <;> cases b <;> norm_num [Gap.heightSq] at *

private theorem int_strictMono_surj_add (f : ℤ → ℤ) (hm : StrictMono f)
    (hs : Function.Surjective f) (i : ℤ) : f i = i + f 0 := by
  have hSucc (j : ℤ) : f (j+1) = f j+1 := by
    have hlt := hm (show j < j+1 by omega)
    by_contra hn
    obtain ⟨k,hk⟩ := hs (f j+1)
    have h1 : j<k := hm.lt_iff_lt.mp (by omega)
    have h2 : k<j+1 := hm.lt_iff_lt.mp (by omega)
    omega
  have hP : Function.Periodic (fun j => f j-j) (1:ℤ) := by
    intro j
    change f (j+1)-(j+1) = f j-j
    rw [hSucc]
    omega
  have h := hP.zsmul_eq i
  simp only [zsmul_one] at h
  change f i-i=f 0-0 at h
  omega

/-- A translation period with nonzero vertical component induces a
nonzero integer period of the exact interlock sequence. Horizontal
lattice periods are not excluded. -/
theorem Stacking.mark_period_of_vertical_translation (S : Stacking)
    (a : R3) {v : ℝ} (hv : v ≠ 0)
    (hp : (fun z => z + toEuclidean (a,v)) '' S.euclideanCenters = S.euclideanCenters) :
    ∃ k : ℤ, k ≠ 0 ∧ Function.Periodic S.mark k := by
  have hF (i : ℤ) : ∃ j : ℤ, S.vertical j = S.vertical i+v := by
    let z : Index := (i,⟨0,D3_zero⟩)
    have hm : toEuclidean (S.center z)+toEuclidean (a,v) ∈ S.euclideanCenters := by
      rw [← hp]
      exact ⟨toEuclidean (S.center z),⟨z,rfl⟩,rfl⟩
    obtain ⟨j,hj⟩ := hm
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) hj
    exact ⟨j.1,h⟩
  have hB (j : ℤ) : ∃ i : ℤ, S.vertical j = S.vertical i+v := by
    let z : Index := (j,⟨0,D3_zero⟩)
    have hm : toEuclidean (S.center z) ∈ S.euclideanCenters := ⟨z,rfl⟩
    rw [← hp] at hm
    obtain ⟨_,⟨i,rfl⟩,he⟩ := hm
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) he
    exact ⟨i.1,h.symm⟩
  choose f hf using hF
  have hMono : StrictMono f := by
    intro i j hij
    apply S.vertical_strictMono.lt_iff_lt.mp
    rw [hf,hf]
    have h := S.vertical_strictMono hij
    linarith only [h]
  have hSurj : Function.Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := hB j
    exact ⟨i,S.vertical_strictMono.injective ((hf i).trans hi.symm)⟩
  let k := f 0
  have hShift (i : ℤ) : S.vertical (i+k) = S.vertical i+v := by
    rw [← int_strictMono_surj_add f hMono hSurj i]
    exact hf i
  have hk : k ≠ 0 := by
    intro h
    have he := hShift 0
    rw [h,add_zero] at he
    exact hv (by linarith only [he])
  refine ⟨k,hk,fun i => ?_⟩
  apply gap_height_injective
  have h₀ := hShift i
  have h₁ := hShift (i+1)
  rw [show i+1+k=(i+k)+1 by omega,S.vertical_succ (i+k),S.vertical_succ i] at h₁
  linarith only [h₀,h₁]

#print axioms Stacking.mark_period_of_vertical_translation

end
end TSStack
