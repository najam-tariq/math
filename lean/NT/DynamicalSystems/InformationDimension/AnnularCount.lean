import NT.DynamicalSystems.InformationDimension.GridGeometry

open Set Topology
open scoped Classical BigOperators

namespace FOY
noncomputable section
open Real

def annularStrip (J : Set ℝ) := {z : ℂ |
  ∃ x∈J, ∃ y∈Ico (0:ℝ) 1, z=annularPoint x y}

def angularPiece (J : Set ℝ) {N : ℕ} (j : Fin N) := {z : ℂ |
  ∃ x∈J, ∃ y∈Ico ((j.val:ℝ)/N) ((j.val+1:ℝ)/N), z=annularPoint x y}

theorem angle_index {N : ℕ} (hN : 0<N) {y : ℝ} (hy : y∈Ico (0:ℝ) 1) :
    ∃ j : Fin N, y∈Ico ((j.val:ℝ)/N) ((j.val+1:ℝ)/N) := by
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  let k := ⌊(N:ℝ)*y⌋₊
  have hNy : 0≤(N:ℝ)*y := mul_nonneg hN'.le hy.1
  have hk : k < N := (Nat.floor_lt hNy).mpr (by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hy.2 hN')
  refine ⟨⟨k,hk⟩,?_⟩
  change (k:ℝ)/N≤y ∧ y<((k:ℝ)+1)/N
  have h₀ : (k:ℝ)≤(N:ℝ)*y := Nat.floor_le hNy
  have h₁ : (N:ℝ)*y<(k:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨(div_le_iff₀ hN').mpr (by rw [mul_comm]; exact h₀),
    (lt_div_iff₀ hN').mpr (by rw [mul_comm]; exact h₁)⟩

theorem piece_arc_dist {N : ℕ} (hN : 0<N) (j : Fin N)
    {y z : ℝ} (hy : y∈Ico ((j.val:ℝ)/N) ((j.val+1:ℝ)/N))
    (hz : z∈Ico ((j.val:ℝ)/N) ((j.val+1:ℝ)/N)) : |y-z| ≤ 1/N := by
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hLen : ((j.val:ℝ)+1)/N-(j.val:ℝ)/N=1/N := by
    rw [← sub_div]
    congr 1
    ring
  exact abs_le.mpr ⟨by linarith only [hy.1,hz.2,hLen],by linarith only [hy.2,hz.1,hLen]⟩

theorem annular_cell_count {C : ℝ} (_hC : 0≤C) :
    ∃ D : ℕ, ∀ {ε : ℝ}, 0<ε → ε≤1 → ∀ J : Set ℝ, J⊆Icc (0:ℝ) 1 →
    (∀ x∈J, ∀ u∈J, |x-u|≤C*ε) →
      ∃ T : Finset (ℤ×ℤ), gridIndex ε '' annularStrip J ⊆ (T : Set (ℤ×ℤ)) ∧
      (T.card:ℝ) ≤ (2*D:ℝ)/ε := by
  obtain ⟨D,hD⟩ := bounded_hits (C+8*π)
  refine ⟨D,?_⟩
  intro ε hε hε₁ J hJ hWidth
  let N := ⌈ε⁻¹⌉₊
  have hN : 0<N := Nat.one_le_ceil_iff.mpr (inv_pos.mpr hε)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hN₀ : ε⁻¹ ≤ (N:ℝ) := Nat.le_ceil _
  have hN₁ : (N:ℝ) < ε⁻¹+1 := Nat.ceil_lt_add_one (inv_nonneg.mpr hε.le)
  have hLen : 1/(N:ℝ)≤ε := by
    apply (div_le_iff₀ hN').mpr
    have hh := mul_le_mul_of_nonneg_left hN₀ hε.le
    rwa [mul_inv_cancel₀ hε.ne'] at hh
  have hPiece (j : Fin N) : ∃ T : Finset (ℤ×ℤ),
      gridIndex ε '' angularPiece J j ⊆ (T : Set (ℤ×ℤ)) ∧ T.card≤D := by
    apply hD ε hε (angularPiece J j)
    rintro _ ⟨x,hx,y,hy,rfl⟩ _ ⟨u,hu,z,hz,rfl⟩
    have H := annular_diameter (x := x) (hJ hu) y z
    apply H.trans
    have H0 := mul_le_mul_of_nonneg_left ((piece_arc_dist hN j hy hz).trans hLen)
      (show 0≤8*π by positivity)
    linarith only [hWidth x hx u hu,H0]
  choose T hT hTD using hPiece
  let U := Finset.univ.biUnion T
  refine ⟨U,?_,?_⟩
  · rintro _ ⟨w,⟨x,hx,y,hy,rfl⟩,rfl⟩
    obtain ⟨j,hj⟩ := angle_index hN hy
    apply Finset.mem_biUnion.mpr
    exact ⟨j,Finset.mem_univ _,hT j ⟨_,⟨x,hx,y,hj,rfl⟩,rfl⟩⟩
  · have H : U.card ≤ N*D := by
      simpa only [U,Finset.card_univ,Fintype.card_fin] using
        (Finset.card_biUnion_le_card_mul Finset.univ T D (fun j _ => hTD j))
    have H' : (U.card:ℝ)≤(N:ℝ)*D := by exact_mod_cast H
    have hInv : 1≤ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
    have hUpper : (N:ℝ)≤2/ε := by
      rw [div_eq_mul_inv]
      linarith only [hN₁,hInv]
    exact H'.trans ((mul_le_mul_of_nonneg_right hUpper (Nat.cast_nonneg _)).trans_eq (by ring))

#print axioms annular_cell_count

end
end FOY
