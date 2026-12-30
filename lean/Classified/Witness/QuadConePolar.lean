module

public import Witness.QuadAdditive

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

variable {D : Type} [AddCommGroup D] [Module K D] (F : Frame Q D) (f : E ≃+ E)


theorem cone_right (hf : ConeMap Q f) (hx : Q v=0) (hy : Q w=0) (he : polar Q v w=0) :
    polar Q (f v) (f w)=0 := by
  have hh := (hf (v+w)).mpr (by rw [QuadraticMap.map_add Q,hx,hy,he,zero_add,zero_add])
  rwa [map_add,QuadraticMap.map_add Q,(hf _).mpr hx,(hf _).mpr hy,zero_add,zero_add] at hh

theorem cone_perp (hf : ConeMap Q f) (hv : Q v=0)
    (hu : Q u=0) (hw : Q w=0) (hp : polar Q u w=1)
    (hvu : polar Q v u=0) (hvw : polar Q v w=0) (hz : polar Q v z=0) :
    polar Q (f v) (f z)=0 := by
  have step (x : E) (hx : polar Q v x=0) (he : polar Q u x≠0) :
      polar Q (f v) (f x)=0 := by
    let a := -Q x / polar Q u x
    have ht : Q (x+a • u)=0 := by
      rw [QuadraticMap.map_add Q,QuadraticMap.map_smul,hu,smul_zero,add_zero,polar_smul_right,
        polar_comm Q x u,smul_eq_mul,show a=_ from rfl,div_mul_cancel₀ _ he,add_neg_cancel]
    have ha := cone_right Q f hf hv ht (by simp [hx,hvu])
    have hb := cone_right Q f hf hv (v:=v) (w:=a • u) (by simp [QuadraticMap.map_smul,hu])
      (by simp [hvu])
    rwa [map_add,polar_add_right,hb,add_zero] at ha
  by_cases h : polar Q u z=0
  · have ht := step (z+w) (by simp [hz,hvw]) (by simp [h,hp])
    rwa [map_add,polar_add_right,cone_right Q f hf hv hw hvw,add_zero] at ht
  exact step z hz h

theorem cone_factor (hf : ConeMap Q f) (hv : Q v=0)
    (hu : Q u=0) (hw : Q w=0) (hp : polar Q u w=1)
    (hvu : polar Q v u=0) (hvw : polar Q v w=0) (hz : polar Q v z=1)
    (t : K) (x : E) :
    polar Q (f (t • v)) (f x)=polar Q (f (t • v)) (f (polar Q v x • z)) := by
  have hh : polar Q (t • v) (x-polar Q v x • z)=0 := by
    simp [hz,smul_eq_mul,mul_comm]
  have ht := cone_perp Q f hf (v:=t • v) (by simp [QuadraticMap.map_smul,hv]) hu hw hp
    (by simp [hvu]) (by simp [hvw]) hh
  rwa [map_sub,polar_sub_right,sub_eq_zero] at ht

theorem plane_link (hf : ConeMap Q f) (t r : K) :
    polar Q (f (t • F.v)) (f (r • F.a))=polar Q (f F.u) (f ((t*r) • F.b)) := by
  let x := t • F.v + r • F.a
  let y := F.u + (-(t*r)) • F.b
  have hx : Q x=t*r := by
    simp [x,QuadraticMap.map_add Q,QuadraticMap.map_smul,F.qv,F.qa,F.va,smul_eq_mul,mul_comm]
  have hy : Q y=-(t*r) := by
    simp [y,QuadraticMap.map_add Q,QuadraticMap.map_smul,F.qu,F.qb,F.ub,smul_eq_mul]
  have hz : Q (x+y)=0 := by
    rw [QuadraticMap.map_add Q,hx,hy]
    simp [x,y,F.vu,F.vb,F.au,F.ab]
  have hxy : polar Q (f x) (f y)=0 := by
    unfold x y
    rw [map_add,polar_add_left,cone_perp Q f hf _ F.qu F.qb F.ub,
      cone_perp Q f hf _ F.qu F.qb F.ub,zero_add]
    all_goals simp [QuadraticMap.map_smul,F.qv,F.qa,F.vu,F.vb,F.au,F.ab]
  have hh := (hf _).mpr hz
  rw [map_add,QuadraticMap.map_add Q,hxy,add_zero] at hh
  unfold x y at hh
  rw [map_add f,map_add f,QuadraticMap.map_add Q,QuadraticMap.map_add Q,
    (hf (t • F.v)).mpr (by simp [QuadraticMap.map_smul,F.qv]),(hf (r • F.a)).mpr (by simp [QuadraticMap.map_smul,F.qa]),
    (hf _).mpr F.qu,(hf (-(t*r) • F.b)).mpr (by simp [QuadraticMap.map_smul,F.qb]),
    neg_smul,map_neg,polar_neg_right] at hh
  simpa [←sub_eq_add_neg,sub_eq_zero] using hh

#print axioms cone_factor
#print axioms plane_link

end
end HS.AlmostSimple.Quadratic
