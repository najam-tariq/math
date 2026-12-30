import NT.DynamicalSystems.BasinCrisis.CoupledNewtonAlgebra

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

variable {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

def map (ψ : A →ₐ[ℂ] B) (d : CoupledNewtonData A) : CoupledNewtonData B where
  U := ψ d.U
  T := ψ d.T
  D := ψ d.D
  fm := ψ d.fm
  fv := ψ d.fv
  sm := ψ d.sm
  sv := ψ d.sv
  tm := ψ d.tm
  tv := ψ d.tv
  fastRhs := ψ d.fastRhs
  slowRhs := ψ d.slowRhs
  tangentRhs := ψ d.tangentRhs
  heightRhs := ψ d.heightRhs

def mapSlow (ψ : A →ₐ[ℂ] B) (d : NewtonSlowReduction A) : NewtonSlowReduction B :=
  ⟨d.m0, d.mv, ψ d.fast0, ψ d.fastv, ψ d.slow0, ψ d.slowv⟩

def mapTangent (ψ : A →ₐ[ℂ] B) (d : NewtonTangentReduction A) : NewtonTangentReduction B :=
  ⟨d.v0, d.vq, ψ d.tangent0, ψ d.tangentq⟩

theorem map_slow_reduction (ψ : A →ₐ[ℂ] B) (d : CoupledNewtonData A)
    (m : A →ₗ[ℂ] ℂ) (n : B →ₗ[ℂ] ℂ) (hn : ∀ x, n (ψ x) = m x) (x0 xm xv : A) :
    (d.map ψ).reduceSlow n (ψ x0) (ψ xm) (ψ xv) = mapSlow ψ (d.reduceSlow m x0 xm xv) := by
  have h0 : (d.map ψ).slowData (ψ x0) = ψ (d.slowData x0) := by simp [map, slowData]
  have hm : (d.map ψ).slowColumnM (ψ xm) = ψ (d.slowColumnM xm) := by simp [map, slowColumnM]
  have hv : (d.map ψ).slowColumnV (ψ xv) = ψ (d.slowColumnV xv) := by simp [map, slowColumnV]
  simp [reduceSlow, h0, hm, hv, hn, mapSlow]

theorem map_tangent_reduction (ψ : A →ₐ[ℂ] B) (d : CoupledNewtonData A)
    (m : A →ₗ[ℂ] ℂ) (n : B →ₗ[ℂ] ℂ) (hn : ∀ x, n (ψ x) = m x)
    (S : NewtonSlowReduction A) (y0 yv : A) :
    (d.map ψ).reduceTangent n (mapSlow ψ S) (ψ y0) (ψ yv) =
      mapTangent ψ (d.reduceTangent m S y0 yv) := by
  have h0 : (d.map ψ).tangentData (mapSlow ψ S) (ψ y0) = ψ (d.tangentData S y0) := by
    simp [map, mapSlow, tangentData]
  have hv : (d.map ψ).tangentColumn (mapSlow ψ S) (ψ yv) = ψ (d.tangentColumn S yv) := by
    simp [map, mapSlow, tangentColumn]
  have hT : (d.map ψ).T = ψ d.T := rfl
  simp [reduceTangent, h0, hv, hn, mapTangent, hT]

def NewtonTopRows (d : CoupledNewtonData A) (F C : A →ₗ[ℂ] A) (p : NewtonDirections A) : Prop :=
  let (x, y, t, m, v) := p
  F x + m • d.fm + v • d.fv = d.fastRhs ∧
  C y + d.D * x + m • d.sm + v • d.sv = d.slowRhs ∧
  C t + d.U * x + d.T * y + m • d.tm + v • d.tv = d.tangentRhs

/-- The first three rows give an affine correction with one free scalar,
the mean of its slow component. -/
theorem coupled_newton_top_rows (d : CoupledNewtonData A) (mean : A →ₗ[ℂ] ℂ)
    (F C : A →ₗ[ℂ] A) (hc : C 1 = 0)
    (x0 xm xv : A) (hx0 : F x0 = d.fastRhs) (hxm : F xm = -d.fm) (hxv : F xv = -d.fv)
    (y0 yv : A)
    (hy0 : C y0 = (d.reduceSlow mean x0 xm xv).slow0)
    (hyv : C yv = (d.reduceSlow mean x0 xm xv).slowv)
    (t0 tq : A)
    (ht0 : C t0 = (d.reduceTangent mean (d.reduceSlow mean x0 xm xv) y0 yv).tangent0)
    (htq : C tq = (d.reduceTangent mean (d.reduceSlow mean x0 xm xv) y0 yv).tangentq)
    (q : ℂ) :
    let S := d.reduceSlow mean x0 xm xv
    let W := d.reduceTangent mean S y0 yv
    d.NewtonTopRows F C (direction0 S W y0 yv t0 + q • directionq S W yv tq) := by
  let S := d.reduceSlow mean x0 xm xv
  let W := d.reduceTangent mean S y0 yv
  let p0 := direction0 S W y0 yv t0
  let pq := directionq S W yv tq
  let v := W.v0 + q * W.vq
  let p : NewtonDirections A :=
    ⟨S.fast0 + v • S.fastv, y0 + v • yv + q • (1 : A), t0 + q • tq, S.m0 + v * S.mv, v⟩
  have hp : p0 + q • pq = p := by
    simp only [p0, pq, p, direction0, directionq, v, Prod.add_def, Prod.smul_mk]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl)))
    · module
    · module
    · simp only [smul_eq_mul]
      ring
  change d.NewtonTopRows F C (p0 + q • pq)
  rw [hp]
  obtain ⟨hF, hC⟩ := d.reduceSlow_rows mean F C hc x0 xm xv hx0 hxm hxv y0 yv hy0 hyv v q
  refine ⟨hF, hC, ?_⟩
  change C (t0 + q • tq) + d.U * (S.fast0 + v • S.fastv) +
      d.T * (y0 + v • yv + q • (1 : A)) + (S.m0 + v * S.mv) • d.tm + v • d.tv = d.tangentRhs
  simp only [map_add, map_smul, ht0, htq, v, W, reduceTangent,
    tangentData, tangentColumn, mul_add, mul_smul_comm, mul_one]
  module

#print axioms map_slow_reduction
#print axioms map_tangent_reduction
#print axioms coupled_newton_top_rows

end
end CoupledNewtonData
end BasinCrisis
