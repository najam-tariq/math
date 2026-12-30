module

public import Witness.QuadMatch

@[expose] public section

open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000


theorem null_proportional (hr : Regular Q) (hx : Q v=0) (hy : Q w=0) (hn : v≠0)
    (hp : ∀ z, polar Q v z=0 → polar Q w z=0) : ∃ a : K, w=a • v := by
  obtain ⟨b,hb⟩ := paired_with Q hr hx hn
  refine ⟨polar Q w b / polar Q v b, regular_separate Q hr
    (by rw [QuadraticMap.map_smul,hx,smul_zero,hy]) ?_⟩
  intro z
  have he := hp (z-(polar Q v z / polar Q v b) • b)
    (by rw [polar_sub_right,polar_smul_right,smul_eq_mul,div_mul_cancel₀ _ hb,sub_self])
  rw [polar_sub_right,polar_smul_right,smul_eq_mul,sub_eq_zero] at he
  rw [he,polar_smul_left,smul_eq_mul]
  ring

theorem boundary_test {x y : PlaneSpace K E} (hr : Regular Q)
    (hx : plane Q x=0) (hn : x≠0) (hy : plane Q y=0)
    (hb : x.2.1=0) (hc : y.2.1=0)
    (ht : ∀ t, polar (plane Q) x (partnerVec Q t)=0 ↔ polar (plane Q) y (partnerVec Q t)=0) :
    ∃ a : K, y=a • x := by
  have he (z : PlaneSpace K E) (hz : z.2.1=1) :
      polar (plane Q) x z=0 ↔ polar (plane Q) y z=0 := by
    simpa [plane_pair,partnerVec,hb,hc,hz] using ht z.2.2
  by_cases ha : ∃ a : K, x=a • left K E
  · obtain ⟨a,ha⟩ := ha
    have h0 : a≠0 := fun h => hn (ha.trans (by rw [h,zero_smul]))
    have hl : ∃ b : K, y=b • left K E := by
      by_contra ho
      obtain ⟨z,hz,h1⟩ := push_partner Q hr hy ho
      have hh := (he z h1).mpr hz
      rw [ha,polar_smul_left,left_pair,h1,smul_eq_mul,mul_one] at hh
      exact h0 hh
    obtain ⟨b,hb'⟩ := hl
    exact ⟨b/a,by rw [ha,hb',smul_smul,div_mul_cancel₀ _ h0]⟩
  obtain ⟨b,hb',h1⟩ := push_partner Q hr hx ha
  have hb'' := (he b h1).mp hb'
  apply null_proportional _ (plane_regular Q hr) hx hy hn
  intro z hz
  let t := 1-z.2.1
  have hh := (he (z+t • b) (by simp [h1,t,smul_eq_mul])).mp (by simp [hz,hb'])
  simpa [hb''] using hh

#print axioms boundary_test

end
end HS.AlmostSimple.Quadratic
