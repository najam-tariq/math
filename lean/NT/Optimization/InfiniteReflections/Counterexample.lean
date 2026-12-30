import NT.Optimization.InfiniteReflections.Aperiodic
import NT.Optimization.InfiniteReflections.IsolatedLimit
import NT.Optimization.InfiniteReflections.Nonstationary

namespace GaoHan

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

noncomputable section

theorem vertex_unit (i : Slot) : ‖vertices i‖=1 := by
  have h := initial_regular i i
  rw [real_inner_self_eq_norm_sq,if_pos rfl] at h
  nlinarith [norm_nonneg (vertices i)]

private theorem pow_preserves_circle {s : O} {a : E}
    (ha : s • a=a) {x : E} (hx : x∈axisCircle a) (n : ℕ) :
    s^n • x∈axisCircle a := by
  have hfix : s^n • a=a := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact one_smul O a
    | succ n ih =>
      rw [pow_succ]
      exact (SemigroupAction.mul_smul (s^n) s a).trans
        ((congrArg (fun u : E => (s^n) • u) ha).trans ih)
  have ho := frame_inner (s^n) a x
  have hs := frame_inner (s^n) x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx.1] at hs
  rw [hfix,hx.2] at ho
  exact ⟨by nlinarith [norm_nonneg (s^n • x)],ho⟩

private theorem alternate_circle {j : Slot} (hj : j≠0) (a : E)
    (hfix : pairSpin j • a=a) (ha₀ : vertices 0∈axisCircle a)
    (haj : vertices j∈axisCircle a) (u : ℕ) :
    frame (alternate j) u • vertices (alternate j u)∈axisCircle a := by
  let n := u/2
  by_cases he : u%2=0
  · have hu : u=2*n := by dsimp [n]; omega
    rw [hu,alternate_even,alternate_finish]
    exact pow_preserves_circle hfix ha₀ n
  · have hu : u=2*n+1 := by dsimp [n]; omega
    rw [hu,alternate_odd,frame,alternate_even,alternate_finish]
    have h : ((pairSpin j)^n*reflectionFrame 0) • vertices j=(pairSpin j)^n • vertices j :=
      (mul_smul _ _ _).trans (congrArg (fun x : E=>(pairSpin j)^n • x) (reflection_retains hj))
    rw [h]
    exact pow_preserves_circle hfix haj n

theorem all_alternate_tips_in_shape {j : Slot} (hj : j≠0) (u : ℕ) :
    frame (alternate j) u • vertices (alternate j u)∈limitingCircles := by
  fin_cases j
  · exact (hj rfl).elim
  · apply Or.inl
    apply alternate_circle hj axisA spinA_fixes _ _ u
    · refine ⟨vertex_unit _,?_⟩
      have h := initial_regular 2 0
      rw [if_neg (by decide : (2:Slot)≠0)] at h
      exact h
    · exact ⟨axisB_unit,axes_inner⟩
  · apply Or.inr
    apply alternate_circle hj axisB spinB_fixes _ _ u
    · refine ⟨vertex_unit _,?_⟩
      have h := initial_regular 1 0
      rw [if_neg (by decide : (1:Slot)≠0)] at h
      exact h
    · exact ⟨axisA_unit,(real_inner_comm axisA axisB).trans axes_inner⟩

set_option maxHeartbeats 1500000 in
theorem departure_in_block_shape (cs : ℕ→Chunk) (t : ℕ) :
    (startFrame cs t)⁻¹ • departing (assembledWord cs) t∈limitingCircles := by
  let n := chunkIndex cs t
  let u := t-offset cs n
  have hn := chunkIndex_bounds cs t
  have ht : t=offset cs n+u := by have hb : offset cs n≤t := hn.1; dsimp [u]; omega
  have hlt : u<chunkLen (cs n) := by
    have hb : t<offset cs n+chunkLen (cs n) := hn.2
    omega
  let q := frame (assembledWord cs) (offset cs n)
  change q⁻¹ • departing (assembledWord cs) t∈limitingCircles
  have he : departing (assembledWord cs) t =
      q • (frame (alternate (cs n).label) u • vertices (alternate (cs n).label u)) := by
    unfold departing
    rw [tetra_is_frame,ht,frame_inside _ _ _ hlt.le,assembled_at _ _ _ hlt]
    exact mul_smul _ _ _
  let v : E := frame (alternate (cs n).label) u • vertices (alternate (cs n).label u)
  have he' : departing (assembledWord cs) t = q • v := he
  have hcancel : q⁻¹ • (q • v) = v := inv_smul_smul q v
  have hh : q⁻¹ • departing (assembledWord cs) t = v :=
    (congrArg (fun x : E => q⁻¹ • x) he').trans hcancel
  rw [hh]
  exact all_alternate_tips_in_shape (cs n).label_ne_zero u

def rationalSphere : Set E :=
  range (fun c : Slot→ℚ=>coordMap (fun i=>(c i:ℝ))) ∩ {x | ‖x‖=1}

theorem rationalSphere_enumerated :
    ∃ z : ℕ→E, rationalSphere=range z := by
  have h : rationalSphere.Countable :=
    (Set.countable_range _).mono (Set.inter_subset_left)
  have hne : rationalSphere.Nonempty := by
    let w₀ : Word := fun _=>0
    refine ⟨tetra w₀ 0 0,⟨_,rfl⟩,tetra_unit _ _ _⟩
  exact h.exists_eq_range hne

theorem departure_in_rationalSphere (w : Word) (n : ℕ) :
    departing w n∈rationalSphere :=
  ⟨⟨coeff w n (w n),rfl⟩,tetra_unit _ _ _⟩

theorem isolated_word_exists :
    ∃ w : Word, recurrent w ∧ nonbacktracking w ∧ ¬EventuallyPeriodic w ∧
      isolatedVisits (departing w) := by
  obtain ⟨z,hz⟩ := rationalSphere_enumerated
  have hzU (n : ℕ) : ‖z n‖=1 := by
    have h : z n∈rationalSphere := by rw [hz]; exact mem_range_self n
    exact h.2
  let w := chosenWord z hzU
  let cs := chosenChunks z hzU
  obtain ⟨Q,havoid,hconv₀,hconv₁⟩ := limit_frame z hzU
  have hnb : nonbacktracking w := chosen_nonbacktrack z hzU
  have hCon : Tendsto (startFrame cs) atTop (𝓝 Q) := startFrame_tendsto hconv₀ hconv₁
  have hout (n : ℕ) : Q⁻¹ • departing w n ∉ limitingCircles := by
    have hm := departure_in_rationalSphere w n
    rw [hz] at hm
    obtain ⟨j,hj⟩ := hm
    rw [←hj]
    exact havoid j
  exact ⟨w,chosen_recurrent z hzU,hnb,chosen_aperiodic z hzU,
    isolated_of_frame_limit _ _ _ _ (departing_injective hnb)
      ((isClosed_axisCircle _).union (isClosed_axisCircle _)) hCon
        (departure_in_block_shape cs) hout⟩

/-- The unnumbered convex finiteness conjecture after Gao–Han
Example 2.3 fails even for a smooth strongly convex objective in
dimension three and an initially regular tetrahedron. -/
theorem infinite_strict_reflections :
    ∃ f : E→ℝ, ContDiff ℝ ∞ f ∧ StrongConvexOn univ 1 f ∧
      fderiv ℝ f 0 ≠ 0 ∧ (∀ c : ℝ, Bornology.IsBounded {x | f x≤c}) ∧
      ∃ w : Word, ¬EventuallyPeriodic w ∧ (∀ n, Regular (tetra w n)) ∧
        ∀ n, StrictDirect f (tetra w n) (tetra w (n+1)) (w n) := by
  obtain ⟨w,hr,hn,hp,hi⟩ := isolated_word_exists
  obtain ⟨f,hf,hc,hd,hb,hrun⟩ := nonstationary_run_of_isolated w hr hn hi
  exact ⟨f,hf,hc,hd,hb,w,hp,tetra_regular w,hrun⟩

#print axioms isolated_word_exists
#print axioms infinite_strict_reflections

end
end GaoHan
