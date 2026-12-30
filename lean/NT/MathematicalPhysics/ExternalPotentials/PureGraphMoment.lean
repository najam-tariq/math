import NT.MathematicalPhysics.ExternalPotentials.GraphSymmetry
import NT.MathematicalPhysics.ExternalPotentials.GraphIdentities
import NT.MathematicalPhysics.ExternalPotentials.PairingGraphEnumeration

namespace KontsevichExternal

open KontsevichPotential
open scoped NNReal BigOperators

noncomputable section

variable {n s : ℕ}

open GraphRationalCertificate

private theorem inverseLabels_ne_zero (lam : Fin n → ℝ≥0) (h : ∀ i, 0 < lam i)
    (z : Fin s → Fin n) (i : Fin s) : (inversePrecision lam ∘ z) i ≠ 0 := by
  obtain ⟨v,hv,he⟩ := inversePrecision_positive lam (h (z i))
  change inversePrecision lam (z i) ≠ 0
  rw [he]
  exact_mod_cast hv.ne'

private theorem inverseLabels_add_ne_zero (lam : Fin n → ℝ≥0) (h : ∀ i, 0 < lam i)
    (z : Fin s → Fin n) (i j : Fin s) :
    (inversePrecision lam ∘ z) i + (inversePrecision lam ∘ z) j ≠ 0 := by
  obtain ⟨v,hv,he⟩ := inversePrecision_positive lam (h (z i))
  obtain ⟨w,hw,hf⟩ := inversePrecision_positive lam (h (z j))
  change inversePrecision lam (z i)+inversePrecision lam (z j) ≠ 0
  rw [he,hf]
  exact_mod_cast (add_pos hv hw).ne'

private theorem sum_three_monomial (lam : Fin n → ℝ≥0) (a b c : ℕ) :
    (∑ z : Fin 3 → Fin n, inversePrecision lam (z 0)^a * inversePrecision lam (z 1)^b *
        inversePrecision lam (z 2)^c) = inverseTrace lam a*inverseTrace lam b*inverseTrace lam c := by
  simpa [Fin.prod_univ_succ,mul_assoc] using sum_face_monomial lam ![a,b,c]

private theorem sum_five_monomial (lam : Fin n → ℝ≥0) :
    (∑ z : Fin 5 → Fin n, inversePrecision lam (z 0)*inversePrecision lam (z 1)*
        inversePrecision lam (z 2)*inversePrecision lam (z 3)*inversePrecision lam (z 4))
      = inverseTrace lam 1^5 := by
  have h := sum_face_monomial (s:=5) lam (fun _ => 1)
  simpa [Fin.prod_univ_succ,mul_assoc,pow_succ] using h

private theorem eval_compactWeighted {s : ℕ} (hs : 0<s) (D : NatPolynomialCheck.Poly)
    (x : Fin s → ℂ) :
    NatPolynomialCheck.eval (fun e => edgeRationalFactor x (decodeEdge hs e)) D =
      (((compactWeighted hs D).map (weightedGraphValue x)).sum) := by
  simp [NatPolynomialCheck.eval,compactWeighted,weightedGraphValue,List.map_map,Function.comp_def]
  rfl

local instance : GraphRationalCertificate := checkedGraphRationalCertificate

theorem three_face_graph_partition {n : ℕ} (lam : Fin n → ℝ≥0) (h : ∀ i, 0<lam i) :
    ((threeKinds.map (fun k => (shapeWeight k:ℂ)*graphPartition lam k)).sum) =
      600*inverseTrace lam 1^2*inverseTrace lam 3 := by
  have hSize : ∀ k ∈ threeKinds, graphSize k=3 := by
    intro k hk
    have h' := List.mem_range'.mp hk
    rw [graphSize,if_neg (by omega),if_pos (by omega)]
  have hh := sum_labels_symmetricCodes lam h (by decide : 0<3) (by decide) threeKinds hSize
  simp only [compactThree_checked,eval_compactWeighted] at hh
  change (∑ z : Fin 3 → Fin n, (threeGraphs.map (weightedGraphValue (inversePrecision lam ∘ z))).sum)=_ at hh
  have hpoint (z : Fin 3 → Fin n) := three_rational_graphs (inversePrecision lam ∘ z)
    (inverseLabels_ne_zero lam h z) (inverseLabels_add_ne_zero lam h z)
  simp_rw [hpoint,Function.comp_apply] at hh
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib] at hh
  have hA := sum_three_monomial lam 3 1 1
  have hB := sum_three_monomial lam 1 3 1
  have hC := sum_three_monomial lam 1 1 3
  simp only [pow_one] at hA hB hC
  rw [hA,hB,hC] at hh
  norm_num at hh
  linear_combination -(1/6:ℂ)*hh

theorem five_face_graph_partition {n : ℕ} (lam : Fin n → ℝ≥0) (h : ∀ i, 0<lam i) :
    ((fiveKinds.map (fun k => (shapeWeight k:ℂ)*graphPartition lam k)).sum) =
      180*inverseTrace lam 1^5 := by
  have hSize : ∀ k ∈ fiveKinds, graphSize k=5 := by
    intro k hk
    have h' := List.mem_range'.mp hk
    rw [graphSize,if_neg (by omega),if_neg (by omega)]
  have hh := sum_labels_symmetricCodes lam h (by decide : 0<5) (by decide) fiveKinds hSize
  simp only [compactFive_checked,eval_compactWeighted] at hh
  change (∑ z : Fin 5 → Fin n, (fiveGraphs.map (weightedGraphValue (inversePrecision lam ∘ z))).sum)=_ at hh
  have hpoint (z : Fin 5 → Fin n) := five_rational_graphs (inversePrecision lam ∘ z)
    (inverseLabels_ne_zero lam h z) (inverseLabels_add_ne_zero lam h z)
  simp_rw [hpoint,Function.comp_apply] at hh
  rw [← Finset.mul_sum,sum_five_monomial] at hh
  norm_num at hh
  linear_combination -(1/120:ℂ)*hh

/-- The exact homogeneous fifth-trace square moment of the archived pure
quintic witness at every positive diagonal precision. -/
theorem pure_quintic_gaussian_moment (lam : Fin n → ℝ≥0) (h : ∀ i, 0 < lam i) :
    wick (coordinateVariance lam) (tracePower n 5 ^ 2) =
      180*inverseTrace lam 1 ^ 5+600*inverseTrace lam 1 ^ 2*inverseTrace lam 3+
        165*inverseTrace lam 5 := by
  rw [wick_fifth_trace_square_graphs]
  change ((List.range 18).map (fun k => (shapeWeight k:ℂ)*graphPartition lam k)).sum=_
  rw [show List.range 18=[0]++threeKinds++fiveKinds by decide]
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,three_face_graph_partition lam h,five_face_graph_partition lam h,
    graphPartition_one_face lam h]
  norm_num [shapeWeight,graphCounts]
  ring

#print axioms pure_quintic_gaussian_moment

end
end KontsevichExternal
