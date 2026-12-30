import NT.DiscreteGeometry.MixedPackings.Lattice

open Set Finset Real

namespace TSStack
noncomputable section

inductive Gap
  | ortho
  | tetra
  deriving DecidableEq

namespace Gap

def height : Gap → ℝ
  | ortho => 1
  | tetra => sqrt 5/2

def shift (g : Gap) : R3 := match g with
  | ortho => ![1,0,0]
  | tetra => ![1/2,1/2,1/2]

def horizontalSq : Gap → ℚ
  | ortho => 1
  | tetra => 3/4

def heightSq : Gap → ℚ
  | ortho => 1
  | tetra => 5/4

def axisUnit : List Z3 := [![1,0,0],![-1,0,0],![0,1,0],![0,-1,0],![0,0,1],![0,0,-1]]

/-- Horizontal lattice-index changes across an upward contact. The
actual displacement adds the stated shift of the next layer. -/
def steps : Gap → List Z3
  | ortho => axisUnit.map (fun u => u-e 0)
  | tetra => [![0,0,0],![0,-1,-1],![-1,0,-1],![-1,-1,0]]

def count : Gap → ℕ
  | ortho => 6
  | tetra => 4

def horizontalOffset (g : Gap) (z : Z3) : R3 := asReal z + g.shift

theorem height_sq (g : Gap) : g.height^2 = (g.heightSq:ℝ) := by
  cases g
  · norm_num [height,heightSq]
  · simp only [height,heightSq,Rat.cast_div,Rat.cast_ofNat,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    norm_num

theorem height_bounds (g : Gap) : 1 ≤ g.height ∧ g.height ≤ sqrt 5/2 := by
  have h : (1:ℝ) ≤ sqrt 5/2 := by
    have h' : (2:ℝ) ≤ sqrt 5 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [h']
  cases g
  · exact ⟨le_rfl,h⟩
  · exact ⟨h,le_rfl⟩

lemma int_sq_ge_one {a : ℤ} (ha : a≠0) : 1 ≤ a^2 := by
  rcases lt_or_gt_of_ne ha with hl|hr
  · have h : a≤-1 := by omega
    have hh : 0≤(a+1)*a := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    nlinarith only [h,hh]
  · have h : 1≤a := by omega
    have hh : 0≤(a-1)*a := mul_nonneg (by omega) (by omega)
    nlinarith only [h,hh]

lemma sqz_ge_one {z : Z3} (hz : z≠0) : 1 ≤ sqz z := by
  have he : ∃ i, z i≠0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨i,hi⟩ := he
  exact (int_sq_ge_one hi).trans (Finset.single_le_sum
    (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i))

theorem axisUnit_exact (z : Z3) : z∈axisUnit ↔ sqz z=1 := by
  constructor
  · intro h
    simp only [axisUnit,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h <;> rw [h] <;> decide
  · intro h
    simp only [sqz,Fin.sum_univ_three] at h
    let a : ℤ := z 0
    let b : ℤ := z 1
    let c : ℤ := z 2
    change a^2+b^2+c^2=1 at h
    have he : z = ![a,b,c] := by funext i; fin_cases i <;> rfl
    rw [he]
    obtain ⟨ha,ha'⟩ := int_coord_small (a := a) (by nlinarith only [h,sq_nonneg b,sq_nonneg c])
    obtain ⟨hb,hb'⟩ := int_coord_small (a := b) (by nlinarith only [h,sq_nonneg a,sq_nonneg c])
    obtain ⟨hc,hc'⟩ := int_coord_small (a := c) (by nlinarith only [h,sq_nonneg a,sq_nonneg b])
    interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at h <;> decide

theorem ortho_minSq (z : Z3) (hz : D3 z) :
    1 ≤ sqz (z+e 0) ∧ (sqz (z+e 0)=1 ↔ z∈Gap.ortho.steps) := by
  have hh : ¬ D3 (z+e 0) := by
    intro h
    have he := D3_sub h hz
    rw [add_sub_cancel_left] at he
    have hk : ¬ D3 (e 0) := by norm_num [D3,Fin.sum_univ_three,e,Int.even_iff]
    exact hk he
  have hn : z+e 0≠0 := fun h => hh (h.symm ▸ D3_zero)
  refine ⟨sqz_ge_one hn,?_⟩
  rw [← axisUnit_exact]
  constructor
  · intro h
    exact List.mem_map.mpr ⟨z+e 0,h,add_sub_cancel_right _ _⟩
  · rintro h
    obtain ⟨v,hv,he⟩ := List.mem_map.mp h
    rwa [← he,sub_add_cancel]

def tetraDoubled (z : Z3) : Z3 := fun i => 2*z i+1

theorem tetra_minSq (z : Z3) (hz : D3 z) :
    3 ≤ sqz (tetraDoubled z) ∧ (sqz (tetraDoubled z)=3 ↔ z∈Gap.tetra.steps) := by
  have hs (i : Fin 3) : 1 ≤ (2*z i+1)^2 := int_sq_ge_one (by omega)
  refine ⟨by simp only [sqz,Fin.sum_univ_three,tetraDoubled]; linarith only [hs 0,hs 1,hs 2],?_⟩
  constructor
  · intro hh
    simp only [sqz,Fin.sum_univ_three,tetraDoubled] at hh
    have h (i : Fin 3) : -1≤z i ∧ z i≤0 := by
      have hb (a b c : ℤ) : a^2+b^2+c^2=3 → 1≤b^2 → 1≤c^2 → a^2≤3 := by
        intro h1 h2 h3
        linarith only [h1,h2,h3]
      have hm : (2*z i+1)^2≤3 := by
        fin_cases i
        · exact hb _ _ _ hh (hs 1) (hs 2)
        · change (2*z 1+1)^2 ≤ 3
          apply hb _ (2*z 0+1) (2*z 2+1) _ (hs 0) (hs 2)
          linarith only [hh]
        · change (2*z 2+1)^2 ≤ 3
          apply hb _ (2*z 0+1) (2*z 1+1) _ (hs 0) (hs 1)
          linarith only [hh]
      obtain ⟨hl,hu⟩ := int_coord_small hm
      omega
    let a : ℤ := z 0
    let b : ℤ := z 1
    let c : ℤ := z 2
    have he : z=![a,b,c] := by funext i; fin_cases i <;> rfl
    rw [he]
    obtain ⟨ha,ha'⟩ := h 0
    obtain ⟨hb,hb'⟩ := h 1
    obtain ⟨hc,hc'⟩ := h 2
    change -1≤a at ha; change a≤0 at ha'
    change -1≤b at hb; change b≤0 at hb'
    change -1≤c at hc; change c≤0 at hc'
    obtain ⟨k,hk⟩ := hz
    simp only [Fin.sum_univ_three] at hk
    change a+b+c=k+k at hk
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first | decide | (exfalso; omega)
  · intro hh
    simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with h|h|h|h <;> rw [h] <;> decide

theorem ortho_horizontal_sq (z : Z3) :
    sqr (Gap.ortho.horizontalOffset z) = (sqz (z+e 0):ℝ) := by
  rw [← sqr_cast]
  congr 1
  funext i
  fin_cases i <;> simp [sqr,asReal,horizontalOffset,shift,e,Pi.add_apply]

theorem tetra_horizontal_sq (z : Z3) :
    sqr (Gap.tetra.horizontalOffset z) = (sqz (tetraDoubled z):ℝ)/4 := by
  rw [← sqr_cast]
  simp [sqr, Fin.sum_univ_three, asReal,horizontalOffset,shift,tetraDoubled,Pi.add_apply]
  ring

/-- Actual four-dimensional squared distance and exact tangency across
either adjacent gap. Distinct layers farther apart are handled separately. -/
theorem adjacent_distance (g : Gap) (z : Z3) (hz : D3 z) :
    2 ≤ sqr (g.horizontalOffset z)+g.height^2 ∧
      (sqr (g.horizontalOffset z)+g.height^2=2 ↔ z∈g.steps) := by
  cases g
  · rw [ortho_horizontal_sq,height_sq]
    norm_num [heightSq]
    have h := ortho_minSq z hz
    refine ⟨?_,?_⟩
    · have hh : (1:ℝ) ≤ (sqz (z+e 0):ℝ) := by exact_mod_cast h.1
      linarith only [hh]
    · rw [← h.2]
      constructor
      · intro hh
        exact_mod_cast (show (sqz (z+e 0):ℝ)=1 by linarith only [hh])
      · intro hh
        norm_num [hh]
  · rw [tetra_horizontal_sq,height_sq]
    norm_num [heightSq]
    have h := tetra_minSq z hz
    refine ⟨?_,?_⟩
    · have hh : (3:ℝ) ≤ (sqz (tetraDoubled z):ℝ) := by exact_mod_cast h.1
      linarith only [hh]
    · rw [← h.2]
      constructor
      · intro hh
        exact_mod_cast (show (sqz (tetraDoubled z):ℝ)=3 by linarith only [hh])
      · intro hh
        norm_num [hh]

#print axioms adjacent_distance

end Gap
end
end TSStack
