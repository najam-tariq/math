import NT.DiscreteGeometry.MixedPackings.Gaps

open Real

namespace TSStack
noncomputable section

namespace Gap

def shiftQ : Gap → Fin 3 → ℚ
  | ortho => ![1,0,0]
  | tetra => ![1/2,1/2,1/2]

def offsetQ (g : Gap) (z : Z3) : Fin 3 → ℚ :=
  fun i => (z i:ℚ)+g.shiftQ i

theorem shiftQ_real (g : Gap) (i : Fin 3) : (g.shiftQ i:ℝ)=g.shift i := by
  cases g <;> fin_cases i <;>
    first | exact Rat.cast_one | exact Rat.cast_zero | exact Rat.cast_div_ofNat _ _ (by norm_num) | norm_num [shift,shiftQ]

theorem offsetQ_real (g : Gap) (z : Z3) (i : Fin 3) :
    (g.offsetQ z i:ℝ)=g.horizontalOffset z i := by
  simp [offsetQ,horizontalOffset,asReal,Pi.add_apply,g.shiftQ_real i]

theorem steps_count (g : Gap) : g.steps.length=g.count := by cases g <;> decide

theorem steps_count_pos (g : Gap) : 0<g.count := by cases g <;> decide

theorem e0_vec : e 0 = ![1,0,0] := by
  funext i
  fin_cases i <;> decide

theorem offset_sum_zero_rat (g : Gap) (i : Fin 3) :
    (g.steps.map (fun z => g.offsetQ z i)).sum=0 := by
  cases g <;> fin_cases i <;> norm_num [steps,axisUnit,offsetQ,shiftQ,e0_vec,Pi.sub_apply,Matrix.cons_val_succ]

theorem offset_moment_rat (g : Gap) (i j : Fin 3) :
    (g.steps.map (fun z => g.offsetQ z i*g.offsetQ z j)).sum =
      if i=j then (g.count:ℚ)*g.horizontalSq/3 else 0 := by
  cases g <;> fin_cases i <;> fin_cases j <;>
    norm_num [steps,axisUnit,offsetQ,shiftQ,e0_vec,Pi.sub_apply,Matrix.cons_val_succ,count,horizontalSq]

theorem offset_sum_zero (g : Gap) (i : Fin 3) :
    (g.steps.map (fun z => g.horizontalOffset z i)).sum=0 := by
  simp_rw [← g.offsetQ_real]
  have h := congrArg (Rat.castHom ℝ) (g.offset_sum_zero_rat i)
  simpa only [map_list_sum,map_zero,List.map_map,Function.comp_def,Rat.coe_castHom] using h

theorem offset_moment (g : Gap) (i j : Fin 3) :
    (g.steps.map (fun z => g.horizontalOffset z i*g.horizontalOffset z j)).sum =
      if i=j then (g.count:ℝ)*(g.horizontalSq:ℝ)/3 else 0 := by
  simp_rw [← g.offsetQ_real]
  by_cases h : i=j
  · rw [if_pos h]
    have hh := g.offset_moment_rat i j
    rw [if_pos h] at hh
    have hR := congrArg (Rat.castHom ℝ) hh
    simpa only [map_list_sum,map_zero,List.map_map,Function.comp_def,Rat.coe_castHom,
      Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat] using hR
  · rw [if_neg h]
    have hh := g.offset_moment_rat i j
    rw [if_neg h] at hh
    have hR := congrArg (Rat.castHom ℝ) hh
    simpa only [map_list_sum,map_zero,List.map_map,Function.comp_def,Rat.coe_castHom,
      Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat] using hR

theorem steps_D3 (g : Gap) {z : Z3} (hz : z∈g.steps) : D3 z := by
  cases g with
  | ortho =>
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    simp only [axisUnit,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with h|h|h|h|h|h <;> rw [h]
    all_goals
      first
      | change Even (0:ℤ)
      | change Even (-2:ℤ)
    all_goals norm_num [Int.even_iff]
  | tetra =>
    simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with h|h|h|h <;> rw [h]
    all_goals
      first
      | change Even (0:ℤ)
      | change Even (-2:ℤ)
    all_goals norm_num [Int.even_iff]

/-- Stress of one upward edge, as a multiplier of the displacement
vector; its vertical component sums to one at each layer site. -/
def upwardWeight (g : Gap) : ℝ := 1/((g.count:ℝ)*g.height)

theorem upwardWeight_pos (g : Gap) : 0<g.upwardWeight := by
  unfold upwardWeight
  have hn : 0<(g.count:ℝ) := by exact_mod_cast g.steps_count_pos
  have hh := zero_lt_one.trans_le g.height_bounds.1
  positivity

theorem upward_total_vertical (g : Gap) : (g.count:ℝ)*g.upwardWeight*g.height=1 := by
  have hn : (g.count:ℝ)≠0 := by exact_mod_cast g.steps_count_pos.ne'
  have hh := (zero_lt_one.trans_le g.height_bounds.1).ne'
  unfold upwardWeight
  field_simp [hn,hh]

/-- Horizontal contact weight in one layer for the isotropic periodic
stress normalization. -/
def layerWeight (g : Gap) : ℝ := (g.height-(g.horizontalSq:ℝ)/(3*g.height))/4

theorem layerWeight_pos (g : Gap) : 0<g.layerWeight := by
  have h := g.height_bounds.1
  have hh : 0<3*g.height := by linarith only [h]
  have hs : (g.horizontalSq:ℝ) ≤ 1 := by cases g <;> norm_num [horizontalSq]
  have ht : (g.horizontalSq:ℝ)/(3*g.height) < g.height := by
    apply (div_lt_iff₀ hh).mpr
    nlinarith only [h,hs,mul_nonneg (by linarith only [h] : 0 ≤ g.height) (sub_nonneg.mpr h)]
  exact div_pos (sub_pos.mpr ht) (by norm_num)

theorem stress_upward_horizontal_moment (g : Gap) (i j : Fin 3) :
    g.upwardWeight * (g.steps.map (fun z => g.horizontalOffset z i*g.horizontalOffset z j)).sum =
      if i=j then (g.horizontalSq:ℝ)/(3*g.height) else 0 := by
  rw [g.offset_moment]
  by_cases h : i=j
  · rw [if_pos h,if_pos h]
    have hn : (g.count:ℝ)≠0 := by exact_mod_cast g.steps_count_pos.ne'
    have hh := (zero_lt_one.trans_le g.height_bounds.1).ne'
    unfold upwardWeight
    field_simp [hn,hh]
  · simp [h]

theorem stress_block_diagonal (g : Gap) (i : Fin 3) :
    g.upwardWeight * (g.steps.map (fun z => g.horizontalOffset z i*g.horizontalOffset z i)).sum +
      4*g.layerWeight = g.height := by
  rw [g.stress_upward_horizontal_moment,if_pos rfl,layerWeight]
  ring

end Gap
end

#print axioms Gap.stress_block_diagonal

end TSStack
