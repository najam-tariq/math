import NT.DiscreteGeometry.MixedPackings.Stack

open Set Finset Real
open scoped ENNReal

namespace TSStack
noncomputable section

/-- The product chart identified with the actual Euclidean norm in
dimension four, rather than the sup norm of a function type. -/
def toEuclidean (p : Point) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![p.1 0,p.1 1,p.1 2,p.2]

def fromEuclidean (p : EuclideanSpace ℝ (Fin 4)) : Point :=
  (![p 0,p 1,p 2],p 3)

theorem toEuclidean_right (p : EuclideanSpace ℝ (Fin 4)) : toEuclidean (fromEuclidean p)=p := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> rfl

theorem toEuclidean_left (p : Point) : fromEuclidean (toEuclidean p)=p := by
  refine Prod.ext ?_ (show (fromEuclidean (toEuclidean p)).2=p.2 from rfl)
  funext i
  fin_cases i <;> rfl

theorem distSq_eq_euclidean (p q : Point) :
    distSq p q=dist (toEuclidean p) (toEuclidean q)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  have h4 (f : Fin 4 → ℝ) : (∑ i, f i) = f 0+f 1+f 2+f 3 := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_three]
    change f 0+(f 1+f 2+f 3) = _
    ring
  simp only [distSq,sqr,h4,Fin.sum_univ_three,Pi.sub_apply,Real.dist_eq,sq_abs]
  change (q.1 0-p.1 0)^2+(q.1 1-p.1 1)^2+(q.1 2-p.1 2)^2+(q.2-p.2)^2 =
    (p.1 0-q.1 0)^2+(p.1 1-q.1 1)^2+(p.1 2-q.1 2)^2+(p.2-q.2)^2
  ring

namespace Stacking

variable (S : Stacking)

def euclideanCenters : Set (EuclideanSpace ℝ (Fin 4)) := Set.range (toEuclidean ∘ S.center)

theorem centers_injective : Function.Injective (toEuclidean ∘ S.center) := by
  intro p q h
  by_contra hp
  have hd := S.packing_lower p q hp
  rw [distSq_eq_euclidean] at hd
  change toEuclidean (S.center p)=toEuclidean (S.center q) at h
  rw [h,dist_self] at hd
  norm_num at hd

theorem minimum_distance :
    S.euclideanCenters.Pairwise (fun p q => sqrt 2 ≤ dist p q) := by
  intro p hp q hq hne
  obtain ⟨x,rfl⟩ := hp
  obtain ⟨y,rfl⟩ := hq
  have hxy : x≠y := fun h => hne (congrArg (toEuclidean ∘ S.center) h)
  have hh := S.packing_lower x y hxy
  rw [distSq_eq_euclidean] at hh
  apply (sqrt_le_iff).2
  exact ⟨dist_nonneg,hh⟩

theorem covering_radius :
    ∀ p : EuclideanSpace ℝ (Fin 4), ∃ q∈S.euclideanCenters, dist p q ≤ sqrt 21/4 := by
  intro p
  obtain ⟨i,hi⟩ := S.strict_saturation (fromEuclidean p)
  refine ⟨toEuclidean (S.center i),⟨i,rfl⟩,?_⟩
  rw [distSq_eq_euclidean,toEuclidean_right] at hi
  have h₂ : (sqrt 21/4)^2=21/16 := by
    rw [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]
    norm_num
  apply (pow_le_pow_iff_left₀ dist_nonneg (by positivity) (by decide : 2≠0)).mp
  rwa [h₂]

theorem covering_radius_strict : sqrt 21/4 < sqrt 2 := by
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2≠0)).mp
  rw [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 21),sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

/-- Every deterministic mixture is an actual packing of balls of
diameter √2, and even an exactly tangent extra ball cannot be inserted. -/
theorem strictly_saturated_packing :
    S.euclideanCenters.Pairwise (fun p q => sqrt 2 ≤ dist p q) ∧
    ∀ p : EuclideanSpace ℝ (Fin 4), ∃ q∈S.euclideanCenters, dist p q < sqrt 2 := by
  refine ⟨S.minimum_distance,fun p => ?_⟩
  obtain ⟨q,hq,hd⟩ := S.covering_radius p
  exact ⟨q,hq,hd.trans_lt covering_radius_strict⟩

end Stacking

#print axioms Stacking.strictly_saturated_packing

end
end TSStack
