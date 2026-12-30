import NT.DiscreteGeometry.MixedPackings.StressData
import NT.DiscreteGeometry.MixedPackings.PeriodicHorizontal

open Set Finset Real

namespace TSStack
noncomputable section

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

def trace3 (B : Mat3) : ℝ := ∑ j, B j j

def quad3 (B : Mat3) (x : R3) : ℝ := dot3 x (B.mulVec x)

lemma quad3_coords (B : Mat3) (x : R3) :
    quad3 B x =
      x 0*(B 0 0*x 0+B 0 1*x 1+B 0 2*x 2)+
      x 1*(B 1 0*x 0+B 1 1*x 1+B 1 2*x 2)+
      x 2*(B 2 0*x 0+B 2 1*x 1+B 2 2*x 2) := by
  simp only [quad3,dot3,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem trace3_nonneg_and_skew {B : Mat3}
    (h : ∀ w∈horizontalRoots, 0 ≤ quad3 B (asReal w)) :
    0 ≤ trace3 B ∧ (trace3 B=0 → ∀ i j, B i j+B j i=0) := by
  have p₁ := h (![1,1,0]:Z3) (by simp [horizontalRoots])
  have n₁ := h (![1,-1,0]:Z3) (by simp [horizontalRoots])
  have p₂ := h (![1,0,1]:Z3) (by simp [horizontalRoots])
  have n₂ := h (![1,0,-1]:Z3) (by simp [horizontalRoots])
  have p₃ := h (![0,1,1]:Z3) (by simp [horizontalRoots])
  have n₃ := h (![0,1,-1]:Z3) (by simp [horizontalRoots])
  simp only [quad3_coords] at p₁ n₁ p₂ n₂ p₃ n₃
  have hc (a b c : ℤ) :
      (asReal ![a,b,c]) 0=(a:ℝ) ∧ (asReal ![a,b,c]) 1=(b:ℝ) ∧ (asReal ![a,b,c]) 2=(c:ℝ) :=
    ⟨rfl,rfl,rfl⟩
  simp only [(hc _ _ _).1,(hc _ _ _).2.1,(hc _ _ _).2.2,
    Int.cast_zero,Int.cast_one,Int.cast_neg,one_mul,mul_one,zero_mul,mul_zero,
    add_zero,zero_add] at p₁ n₁ p₂ n₂ p₃ n₃
  have hT : trace3 B=B 0 0+B 1 1+B 2 2 := Fin.sum_univ_three _
  rw [hT]
  refine ⟨by linarith only [p₁,n₁,p₂,n₂,p₃,n₃],?_⟩
  intro ht
  have h00 : B 0 0=0 := by linarith only [ht,p₁,n₁,p₂,n₂,p₃,n₃]
  have h11 : B 1 1=0 := by linarith only [ht,p₁,n₁,p₂,n₂,p₃,n₃]
  have h22 : B 2 2=0 := by linarith only [ht,p₁,n₁,p₂,n₂,p₃,n₃]
  have h01 : B 0 1+B 1 0=0 := by linarith only [h00,h11,p₁,n₁]
  have h02 : B 0 2+B 2 0=0 := by linarith only [h00,h22,p₂,n₂]
  have h12 : B 1 2+B 2 1=0 := by linarith only [h11,h22,p₃,n₃]
  intro i j
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact h01 | exact h02 | exact h12
    | (change B 0 0+B 0 0=0; rw [h00,add_zero])
    | (change B 1 1+B 1 1=0; rw [h11,add_zero])
    | (change B 2 2+B 2 2=0; rw [h22,add_zero])
    | (change B 1 0+B 0 1=0; rwa [add_comm])
    | (change B 2 0+B 0 2=0; rwa [add_comm])
    | (change B 2 1+B 1 2=0; rwa [add_comm])

theorem quad3_eq_zero_of_skew {B : Mat3} (hB : ∀ i j, B i j+B j i=0) (x : R3) :
    quad3 B x=0 := by
  have h (i j : Fin 3) : B i j = -B j i := eq_neg_of_add_eq_zero_left (hB i j)
  have h₀ : B 0 0=0 := by linarith only [hB 0 0]
  have h₁ : B 1 1=0 := by linarith only [hB 1 1]
  have h₂ : B 2 2=0 := by linarith only [hB 2 2]
  rw [quad3_coords,h₀,h₁,h₂,h 1 0,h 2 0,h 2 1]
  ring

theorem rootBasis_member (i : Fin 3) : rootBasis i∈horizontalRoots := by
  fin_cases i
  · change rootBasis 0∈horizontalRoots
    simp [rootBasis_zero,horizontalRoots]
  · change rootBasis 1∈horizontalRoots
    simp [rootBasis_one,horizontalRoots]
  · change rootBasis 2∈horizontalRoots
    simp [rootBasis_two,horizontalRoots]

theorem rootBasis_sub_member {i j : Fin 3} (hne : i≠j) :
    rootBasis i-rootBasis j∈horizontalRoots := by
  rw [horizontalRoots_exact]
  fin_cases i <;> fin_cases j <;>
    first
    | exact False.elim (hne rfl)
    | decide

/-- The contact offsets of either upward gap span the horizontal space.
This is the finite linear separator used after averaging the bar equations. -/
theorem gap_offsets_span (g : Gap) {v : R3}
    (h : ∀ z∈g.steps, dot3 (g.horizontalOffset z) v=0) : v=0 := by
  have hdot (z : Z3) (hz : z∈g.steps) :
      (g.horizontalOffset z 0)*v 0+(g.horizontalOffset z 1)*v 1+
      (g.horizontalOffset z 2)*v 2=0 := by
    simpa only [dot3,Fin.sum_univ_three] using h z hz
  cases g with
  | ortho =>
    have hm (u : Z3) (hu : u∈Gap.axisUnit) : Gap.ortho.horizontalOffset (u-e 0)=asReal u := by
      funext i
      have he : (asReal (e 0)) i = Gap.ortho.shift i := by
        have h0 := Gap.e0_vec
        rw [h0]
        fin_cases i <;> first | exact Int.cast_one | exact Int.cast_zero
      change ((u i-e 0 i : ℤ):ℝ)+Gap.ortho.shift i = (u i:ℝ)
      rw [Int.cast_sub,← he]
      change (u i:ℝ)-(e 0 i:ℝ)+(e 0 i:ℝ)=(u i:ℝ)
      ring
    have hA (u : Z3) (hu : u∈Gap.axisUnit) : dot3 (asReal u) v=0 := by
      have hh := h _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
      rwa [hm u hu] at hh
    have h0 := hA (![1,0,0]) (by simp [Gap.axisUnit])
    have h1 := hA (![0,1,0]) (by simp [Gap.axisUnit])
    have h2 := hA (![0,0,1]) (by simp [Gap.axisUnit])
    simp only [dot3_vec,Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero,zero_add] at h0 h1 h2
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  | tetra =>
    have h0 := hdot (![0,0,0]) (by simp [Gap.steps])
    have h1 := hdot (![0,-1,-1]) (by simp [Gap.steps])
    have h2 := hdot (![-1,0,-1]) (by simp [Gap.steps])
    have hv (a b c : ℤ) :
        Gap.tetra.horizontalOffset ![a,b,c] 0=(a:ℝ)+1/2 ∧
        Gap.tetra.horizontalOffset ![a,b,c] 1=(b:ℝ)+1/2 ∧
        Gap.tetra.horizontalOffset ![a,b,c] 2=(c:ℝ)+1/2 := ⟨rfl,rfl,rfl⟩
    simp only [(hv _ _ _).1,(hv _ _ _).2.1,(hv _ _ _).2.2,Int.cast_zero,Int.cast_neg,Int.cast_one]
      at h0 h1 h2
    funext i
    fin_cases i
    · change v 0=0; linarith only [h0,h1,h2]
    · change v 1=0; linarith only [h0,h1,h2]
    · change v 2=0; linarith only [h0,h1,h2]

#print axioms trace3_nonneg_and_skew
#print axioms gap_offsets_span

end
end TSStack
