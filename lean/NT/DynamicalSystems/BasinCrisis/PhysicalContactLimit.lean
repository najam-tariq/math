import NT.DynamicalSystems.BasinCrisis.PhysicalSupportCenterContact

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology BoundedContinuousFunction BasinCrisis

noncomputable section

local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩

/-- The part of the physical support on the center sheet has a
nonempty compact forward-invariant part in any forward-invariant
height strip above which the drift is strictly downward. -/
theorem physical_support_meets_trapped_center_strip
    {F : State→State}
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    {g : UpperSheetCenter→ℝ} (hg : Continuous g)
    (hSheet : Semiconj (centerSheetEmbedding g) (centerSheetUpdate F hIn g) F)
    (m : ProbabilityMeasure State) (hS : MapsTo F (m : Measure State).support (m : Measure State).support)
    (hMeet : ∃ z, centerSheetEmbedding g z∈(m : Measure State).support)
    (b : ℝ) (hFall : ∀ z : UpperSheetCenter, b<z.2.val → (centerSheetUpdate F hIn g z).2.val<z.2.val)
    (hTrap : ∀ z : UpperSheetCenter, z.2.val≤b → (centerSheetUpdate F hIn g z).2.val≤b) :
    let Q : Set UpperSheetCenter := {z | centerSheetEmbedding g z∈(m : Measure State).support ∧ z.2.val≤b}
    IsCompact Q ∧ Q.Nonempty ∧ MapsTo (centerSheetUpdate F hIn g) Q Q := by
  let S := centerSheetEmbedding g ⁻¹' (m : Measure State).support
  have hK : IsCompact S := ((m : Measure State).isClosed_support.preimage
    (centerSheetEmbedding_continuous hg)).isCompact
  have hForward : MapsTo (centerSheetUpdate F hIn g) S S := by
    intro z hz
    change centerSheetEmbedding g (centerSheetUpdate F hIn g z)∈(m : Measure State).support
    rw [hSheet.eq]
    exact hS hz
  have hHeight : Continuous (fun z : UpperSheetCenter => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  obtain ⟨z,hz,hMin⟩ := hK.exists_isMinOn hMeet hHeight.continuousOn
  have hz' : z.2.val≤b := le_of_not_gt fun h =>
    (hFall z h).not_ge (hMin (hForward hz))
  exact ⟨hK.inter_right (isClosed_le hHeight continuous_const),⟨z,hz,hz'⟩,
    fun _ h => ⟨hForward h.1,hTrap _ h.2⟩⟩

/-- A one-sided quadratic fold bound and vertical monotonicity give
the support a trapped strip of height proportional to the square root
of the distance to the critical parameter. -/
theorem physical_support_meets_precritical_fold_strip
    {F : State→State}
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    {g : UpperSheetCenter→ℝ} (hg : Continuous g)
    (hSheet : Semiconj (centerSheetEmbedding g) (centerSheetUpdate F hIn g) F)
    (m : ProbabilityMeasure State) (hS : MapsTo F (m : Measure State).support (m : Measure State).support)
    (hMeet : ∃ z, centerSheetEmbedding g z∈(m : Measure State).support)
    {A c d : ℝ} (hA : 0<A) (hc : 0<c) (hd : 0<d)
    (hSmall : √(2*A*d/c)≤highTop)
    (hDrift : ∀ z : UpperSheetCenter, (centerSheetUpdate F hIn g z).2.val-z.2.val≤A*d-c*z.2.val^2)
    (hMono : ∀ θ : Circle, Monotone (fun z : ↥(Icc (0:ℝ) highTop) =>
      (centerSheetUpdate F hIn g (θ,z)).2.val)) :
    let Q : Set UpperSheetCenter :=
      {z | centerSheetEmbedding g z∈(m : Measure State).support ∧ z.2.val≤√(2*A*d/c)}
    IsCompact Q ∧ Q.Nonempty ∧ MapsTo (centerSheetUpdate F hIn g) Q Q := by
  let b := √(2*A*d/c)
  have hb₀ : 0≤b := sqrt_nonneg _
  have hb₂ : b^2=2*A*d/c := Real.sq_sqrt (by positivity)
  have hbEq : c*b^2=2*A*d := by rw [hb₂,mul_comm,div_mul_cancel₀ _ hc.ne']
  have hDown (z : UpperSheetCenter) (hz : b≤z.2.val) :
      (centerSheetUpdate F hIn g z).2.val<z.2.val := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb₀ hz (2:ℕ)) hc.le
    have hPos := mul_pos hA hd
    linarith only [hDrift z,hh,hbEq,hPos]
  refine physical_support_meets_trapped_center_strip hIn hg hSheet m hS hMeet b
    (fun z hz => hDown z hz.le) ?_
  intro z hz
  let b' : ↥(Icc (0:ℝ) highTop) := ⟨b,hb₀,hSmall⟩
  have hz' : z.2≤b' := hz
  have he : (centerSheetUpdate F hIn g (z.1,b')).2.val<b := hDown (z.1,b') le_rfl
  have hh := hMono z.1 hz'
  exact hh.trans he.le

theorem irrational_rotation_forward_dense {α : ℝ} (hα : Irrational α) (θ : Circle) :
    DenseRange (fun n : ℕ => θ+n • (α:Circle)) := by
  let q (n : ℕ) := θ+n • (α:Circle)
  let T (x : Circle) := x+(α:Circle)
  have hT : Continuous T := continuous_id.add continuous_const
  have hMap : MapsTo T (range q) (range q) := by
    rintro _ ⟨n,rfl⟩
    exact ⟨n+1,by simp only [q,T,succ_nsmul,add_assoc]⟩
  have hClosure := irrational_rotation_closed_trap_eq_univ hα
    (isClosed_closure (s:=range q)) ⟨q 0,subset_closure (mem_range_self 0)⟩ (hMap.closure hT)
  intro θ'
  change θ'∈closure (range q)
  rw [hClosure]
  exact mem_univ θ'

set_option maxHeartbeats 1200000 in
/-- As forward-invariant support pieces collapse to a neutral circle,
they approach every phase along the full sequence, not only along
one subsequence. This gives the parameter-limit step once the
inward strip and its shrinking bound have been verified. -/
theorem neutral_circle_approached_by_invariant_pieces
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    (Fs : ℕ→C(X,X)) {F : C(X,X)} (hF : Tendsto Fs atTop (𝓝 F))
    (C : Circle→X) (hC : Continuous C) {α : ℝ} (hα : Irrational α)
    (hRot : ∀ θ, F (C θ)=C (θ+(α:Circle)))
    (K : ℕ→Set X) (hNe : ∀ n, (K n).Nonempty)
    (hInv : ∀ n, MapsTo (Fs n) (K n) (K n))
    (err : ℕ→ℝ) (hErr : Tendsto err atTop (𝓝 0))
    (hNear : ∀ n x, x∈K n → ∃ θ, dist x (C θ)≤err n) :
    ∀ (θ : Circle) (ε : ℝ), 0<ε →
      ∀ᶠ n in atTop, ∃ x∈K n, dist x (C θ)<ε := by
  intro θ ε hε
  by_contra hBad
  obtain ⟨φ,hφ,hBadφ⟩ := extraction_of_frequently_atTop (not_eventually.mp hBad)
  choose x hx using fun i => hNe (φ i)
  choose s hs using fun i => hNear (φ i) (x i) (hx i)
  obtain ⟨z,ψ,hψ,hz⟩ := CompactSpace.tendsto_subseq s
  let η (n : ℕ) := φ (ψ n)
  have hη : Tendsto η atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hCz : Tendsto (fun n => C (s (ψ n))) atTop (𝓝 (C z)) :=
    hC.continuousAt.tendsto.comp hz
  have hx₀ : Tendsto (fun n => x (ψ n)) atTop (𝓝 (C z)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have ht := (tendsto_iff_dist_tendsto_zero.mp hCz)
    have hu := (hErr.comp hη).add ht
    rw [zero_add] at hu
    refine squeeze_zero (g:=fun n => err (η n)+dist (C (s (ψ n))) (C z)) (fun _ => dist_nonneg)
      (fun n => (dist_triangle _ (C (s (ψ n))) _).trans (add_le_add (hs _) le_rfl)) hu
  have hIter (j : ℕ) : Tendsto (fun n => ((Fs (η n))^[j]) (x (ψ n))) atTop (𝓝 ((F^[j]) (C z))) := by
    induction j with
    | zero => simpa only [iterate_zero_apply] using hx₀
    | succ j ih =>
      simpa only [iterate_succ_apply'] using
        (continuous_fst.eval continuous_snd : Continuous (fun p : C(X,X)×X => p.1 p.2)).continuousAt.tendsto.comp
          ((hF.comp hη).prodMk_nhds ih)
  have hRotIter (n : ℕ) : (F^[n]) (C z)=C (z+n • (α:Circle)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',ih,hRot,succ_nsmul,add_assoc]
  have hDense := irrational_rotation_forward_dense hα z
  obtain ⟨_,hj,⟨j,rfl⟩⟩ := mem_closure_iff.mp (hDense θ) (C ⁻¹' Metric.ball (C θ) (ε/2))
    (Metric.isOpen_ball.preimage hC) (Metric.mem_ball_self (half_pos hε))
  have hj' : dist ((F^[j]) (C z)) (C θ)<ε := by
    rw [hRotIter j]
    exact (Metric.mem_ball.mp hj).trans (half_lt_self hε)
  have hOpen : IsOpen (Metric.ball (C θ) ε) := Metric.isOpen_ball
  have hEventually := (hIter j).eventually (hOpen.mem_nhds (Metric.mem_ball.mpr hj'))
  obtain ⟨n,hn⟩ := hEventually.exists
  exact hBadφ (ψ n) ⟨_,(hInv (η n)).iterate j (hx (ψ n)),Metric.mem_ball.mp hn⟩

#print axioms physical_support_meets_trapped_center_strip
#print axioms physical_support_meets_precritical_fold_strip
#print axioms irrational_rotation_forward_dense
#print axioms neutral_circle_approached_by_invariant_pieces

end
end BasinCrisis
