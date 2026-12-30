import NT.DynamicalSystems.BasinCrisis.NewtonRotationInverseBounds
import NT.DynamicalSystems.BasinCrisis.NewtonCohomologyUniqueness

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option synthInstance.maxHeartbeats 140000

/-- The linear left-hand side of the three actual retained rows. -/
def newtonTopOutput {s : ℝ} (B : CoupledNewtonData (NewtonAnalytic s))
    (F C : NewtonAnalytic s →ₗ[ℂ] NewtonAnalytic s)
    (p : NewtonDirections (NewtonAnalytic s)) :
    NewtonAnalytic s × NewtonAnalytic s × NewtonAnalytic s :=
  (F p.1+p.2.2.2.1 • B.fm+p.2.2.2.2 • B.fv,
    C p.2.1+B.D*p.1+p.2.2.2.1 • B.sm+p.2.2.2.2 • B.sv,
    C p.2.2.1+B.U*p.1+B.T*p.2.1+p.2.2.2.1 • B.tm+p.2.2.2.2 • B.tv)

theorem newtonTopOutput_of_rows {s : ℝ} {B : CoupledNewtonData (NewtonAnalytic s)}
    {F C : NewtonAnalytic s →ₗ[ℂ] NewtonAnalytic s} {p : NewtonDirections (NewtonAnalytic s)}
    (h : B.NewtonTopRows F C p) : newtonTopOutput B F C p = (B.fastRhs,B.slowRhs,B.tangentRhs) :=
  Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

theorem newtonTopOutput_sub {s : ℝ} (B : CoupledNewtonData (NewtonAnalytic s))
    (F C : NewtonAnalytic s →ₗ[ℂ] NewtonAnalytic s) (p q : NewtonDirections (NewtonAnalytic s)) :
    newtonTopOutput B F C (p-q) = newtonTopOutput B F C p-newtonTopOutput B F C q := by
  rcases p with ⟨x,y,t,m,v⟩
  rcases q with ⟨a,b,c,d,e⟩
  simp only [newtonTopOutput,Prod.mk_sub_mk,map_sub,mul_sub,sub_smul]
  exact Prod.ext (by abel) (Prod.ext (by abel) (by abel))

theorem newtonTopOutput_smul {s : ℝ} (B : CoupledNewtonData (NewtonAnalytic s))
    (F C : NewtonAnalytic s →ₗ[ℂ] NewtonAnalytic s) (a : ℂ) (p : NewtonDirections (NewtonAnalytic s)) :
    newtonTopOutput B F C (a • p) = a • newtonTopOutput B F C p := by
  rcases p with ⟨x,y,t,m,v⟩
  simp only [newtonTopOutput,Prod.smul_mk,map_smul,mul_smul_comm,smul_add,smul_smul,smul_eq_mul]

private theorem fast_linear_solution_unique {s α : ℝ} {Λ u v : NewtonAnalytic s}
    (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖)
    (h : newtonFast α Λ u = newtonFast α Λ v) : u = v := by
  have he : newtonFast α Λ (u-v) = 0 := by rw [map_sub,h,sub_self]
  have h0 := newtonFast_solution_bound hΛ he
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact norm_le_zero_iff.mp (by simpa using h0)

set_option maxHeartbeats 1250000 in
/-- The normalized homogeneous top rows have zero kernel. The
argument uses the actual two mean denominators and the normalized
free slow response, so no bounded choice of a particular solve
enters uniqueness. -/
theorem newton_top_normalized_kernel {s α γ τ : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ)
    (B : CoupledNewtonData (NewtonAnalytic s)) (Λ xm xv yv x0 : NewtonAnalytic s)
    (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖)
    (hxm : newtonFast α Λ xm = -B.fm) (hxv : newtonFast α Λ xv = -B.fv)
    (hp₁ : newtonMean hs (B.slowColumnM xm) ≠ 0)
    (hmv : newtonMean hs yv = 0)
    (hyv : newtonCohomology s α yv = (B.reduceSlow (newtonMean hs) x0 xm xv).slowv)
    (hp₂ : newtonMean hs (B.tangentColumn (B.reduceSlow (newtonMean hs) x0 xm xv) yv) ≠ 0)
    (p : NewtonDirections (NewtonAnalytic s))
    (hrows : newtonTopOutput B (newtonFast α Λ) (newtonCohomology s α) p = 0)
    (hy₀ : newtonMean hs p.2.1 = 0) (ht₀ : newtonMean hs p.2.2.1 = 0) :
    p = 0 := by
  let F := newtonFast α Λ
  let C := newtonCohomology s α
  let M := newtonMean hs
  let S := B.reduceSlow M x0 xm xv
  rcases p with ⟨x,y,t,m,v⟩
  have hfast : F x+m • B.fm+v • B.fv = 0 := congrArg Prod.fst hrows
  have hslow : C y+B.D*x+m • B.sm+v • B.sv = 0 := congrArg (fun p => p.2.1) hrows
  have htan : C t+B.U*x+B.T*y+m • B.tm+v • B.tv = 0 := congrArg (fun p => p.2.2) hrows
  have hx : x = m • xm+v • xv := by
    apply fast_linear_solution_unique hΛ
    rw [map_add,map_smul,map_smul,hxm,hxv]
    rw [← sub_eq_zero] at hfast ⊢
    convert hfast using 1 <;> module
  have hslow' : C y+m • B.slowColumnM xm+v • B.slowColumnV xv = 0 := by
    rw [hx] at hslow
    convert hslow using 1
    simp only [slowColumnM,slowColumnV,mul_add,mul_smul_comm,smul_add]
    abel
  have hslowMean : m*M (B.slowColumnM xm)+v*M (B.slowColumnV xv) = 0 := by
    have h := congrArg (fun z : NewtonAnalytic s => M z) hslow'
    have h0 : M (C y) = 0 := stripMean_cohomology (α:=α) hs y.property.2
    simpa only [map_add,map_smul,smul_eq_mul,map_zero,h0,zero_add] using h
  have hm : m = v*S.mv := by
    apply (mul_left_inj' hp₁).mp
    change m*M (B.slowColumnM xm) =
      (v*(-M (B.slowColumnV xv)/M (B.slowColumnM xm)))*M (B.slowColumnM xm)
    rw [mul_assoc,div_mul_cancel₀ _ hp₁]
    linear_combination hslowMean
  have hy : y = v • yv := by
    apply newton_cohomology_normalized_unique hs hγ hα
    · change C y = C (v • yv)
      rw [map_smul,hyv]
      change C y = v • (-(B.slowColumnV xv+S.mv • B.slowColumnM xm))
      rw [hm] at hslow'
      rw [← sub_eq_zero]
      convert hslow' using 1 <;> module
    · change M y = M (v • yv)
      rw [map_smul,hmv,smul_zero]
      exact hy₀
  have hx' : x = v • S.fastv := by rw [hx,hm]; simp [S,reduceSlow,smul_add,smul_smul,add_comm]
  have htan' : C t+v • B.tangentColumn S yv = 0 := by
    rw [hx',hy,hm] at htan
    convert htan using 1
    simp only [tangentColumn,smul_add,mul_smul_comm,smul_smul]
    abel
  have hv : v = 0 := by
    have h := congrArg (fun z : NewtonAnalytic s => M z) htan'
    have h0 : M (C t) = 0 := stripMean_cohomology (α:=α) hs t.property.2
    have he : v*M (B.tangentColumn S yv) = 0 := by
      simpa only [map_add,map_smul,smul_eq_mul,map_zero,h0,zero_add] using h
    exact (mul_eq_zero.mp he).resolve_right hp₂
  have ht : t = 0 := by
    refine newton_cohomology_zero_normalized hs hγ hα t ?_ ht₀
    simpa only [hv,zero_smul,add_zero] using htan'
  simp [hx',hy,hm,hv,ht]

#print axioms newton_top_normalized_kernel

end
end CoupledNewtonData
end BasinCrisis
