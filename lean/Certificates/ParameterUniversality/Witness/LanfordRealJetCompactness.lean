import Witness.LanfordRealFourthBound
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

namespace FeigenbaumTangency
open Set Filter Function
open scoped NNReal Topology
noncomputable section

abbrev OldRealInterval := Icc (-1:ℝ) 1
abbrev OldRealJetTuple := Fin 4 → (BoundedContinuousFunction OldRealInterval ℝ)

local instance : CompactSpace OldRealInterval := isCompact_iff_compactSpace.mp isCompact_Icc

def oldRealJetTuple (h : ℝ→ℝ) (hh : ContDiff ℝ shapeSmoothOrder h) : OldRealJetTuple :=
  fun j => BoundedContinuousFunction.mkOfCompact
    ⟨fun x => iteratedDeriv j.val h (x:ℝ),
      (hh.continuous_iteratedDeriv j.val (WithTop.coe_le_coe.mpr le_top)).comp continuous_subtype_val⟩

@[simp] theorem oldRealJetTuple_apply (h : ℝ→ℝ) (hh : ContDiff ℝ shapeSmoothOrder h)
    (j : Fin 4) (x : OldRealInterval) :
    oldRealJetTuple h hh j x=iteratedDeriv j.val h (x:ℝ) := rfl

private def oldJetCarrier (b : ℝ≥0) : Set (BoundedContinuousFunction OldRealInterval ℝ) :=
  {f | LipschitzWith b f ∧ ∀ x, f x∈Icc (-(b:ℝ)) (b:ℝ)}

private theorem oldJetCarrier_closure_compact (b : ℝ≥0) :
    IsCompact (closure (oldJetCarrier b)) := by
  apply BoundedContinuousFunction.arzela_ascoli (Icc (-(b:ℝ)) (b:ℝ)) isCompact_Icc
  · exact fun f x hf => hf.2 x
  · exact (LipschitzWith.uniformEquicontinuous (fun f : oldJetCarrier b => (f.val : OldRealInterval→ℝ))
      b (fun f => f.property.1)).equicontinuous

private theorem oldRealJetTuple_mem_carrier {h : ℝ→ℝ}
    (hh : ContDiff ℝ shapeSmoothOrder h) {b : ℝ≥0}
    (hb : FiniteJetBound 4 h (Icc (-1:ℝ) 1) (b:ℝ)) (j : Fin 4) :
    oldRealJetTuple h hh j∈oldJetCarrier b := by
  refine ⟨lipschitzWith_iff_dist_le_mul.mpr ?_,fun x => abs_le.mp (hb j (by omega) x x.2)⟩
  intro x y
  let f := iteratedDeriv j.val h
  have hF : ContDiff ℝ shapeSmoothOrder f := by
    unfold f
    generalize j.val=n
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hh
    | succ n ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
  have hD (z : ℝ) (hz : z∈Icc (-1:ℝ) 1) : ‖deriv f z‖≤(b:ℝ) := by
    rw [Real.norm_eq_abs,show f=iteratedDeriv j.val h from rfl,←iteratedDeriv_succ]
    exact hb (j.val+1) (by omega) z hz
  change dist (f x) (f y) ≤ (b:ℝ)*dist (x:ℝ) (y:ℝ)
  rw [dist_eq_norm,dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hF.differentiable (by simp [shapeSmoothOrder]) z)
    hD (convex_Icc _ _) y.2 x.2

/-- Uniformly bounded fourth jets have totally bounded
lower-jet tuples on the old interval. The carrier uses
the genuine sup metric on the function restrictions. -/
theorem old_real_lower_jets_totallyBounded (b : ℝ≥0) :
    TotallyBounded {z : OldRealJetTuple | ∃ h : ℝ→ℝ,
      ∃ hh : ContDiff ℝ shapeSmoothOrder h,
        FiniteJetBound 4 h (Icc (-1:ℝ) 1) (b:ℝ) ∧ z=oldRealJetTuple h hh} := by
  have hC : IsCompact ((univ : Set (Fin 4)).pi (fun _ => closure (oldJetCarrier b))) :=
    isCompact_univ_pi (fun _ => oldJetCarrier_closure_compact b)
  apply hC.totallyBounded.subset
  rintro z ⟨h,hh,hB,rfl⟩ j _
  exact subset_closure (oldRealJetTuple_mem_carrier hh hB j)

theorem finite_old_real_lower_jet_cover (b : ℝ≥0) {ε : ℝ} (hε : 0<ε) :
    ∃ C : Set OldRealJetTuple, C.Finite ∧
      ∀ h : ℝ→ℝ, ∀ hh : ContDiff ℝ shapeSmoothOrder h,
        FiniteJetBound 4 h (Icc (-1:ℝ) 1) (b:ℝ) →
        ∃ z∈C, dist (oldRealJetTuple h hh) z<ε := by
  obtain ⟨C,hC,hcov⟩ := Metric.totallyBounded_iff.mp (old_real_lower_jets_totallyBounded b) ε hε
  refine ⟨C,hC,fun h hh hB => ?_⟩
  have h := hcov (show oldRealJetTuple h hh∈{z : OldRealJetTuple | ∃ h : ℝ→ℝ,
      ∃ hh : ContDiff ℝ shapeSmoothOrder h,
        FiniteJetBound 4 h (Icc (-1:ℝ) 1) (b:ℝ) ∧ z=oldRealJetTuple h hh} from
      ⟨h,hh,hB,rfl⟩)
  obtain ⟨z,hz,hd⟩ := mem_iUnion₂.mp h
  exact ⟨z,hz,hd⟩

/-- The tuple distance controls the actual derivatives of
the difference, including the endpoint derivatives. -/
theorem old_real_lower_jet_distance_bound {h k : ℝ→ℝ}
    (hh : ContDiff ℝ shapeSmoothOrder h) (hk : ContDiff ℝ shapeSmoothOrder k)
    {ε : ℝ} (he : dist (oldRealJetTuple h hh) (oldRealJetTuple k hk)≤ε) :
    FiniteJetBound 3 (h-k) (Icc (-1:ℝ) 1) ε := by
  intro j hj x hx
  let i : Fin 4 := ⟨j,by omega⟩
  have hd := (BoundedContinuousFunction.dist_coe_le_dist (f:=oldRealJetTuple h hh i)
    (g:=oldRealJetTuple k hk i) (⟨x,hx⟩:OldRealInterval)).trans
      ((dist_le_pi_dist (oldRealJetTuple h hh) (oldRealJetTuple k hk) i).trans he)
  have hJ : (j:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  rw [iteratedDeriv_sub (hh.of_le hJ).contDiffAt (hk.of_le hJ).contDiffAt]
  simpa only [oldRealJetTuple_apply,Real.dist_eq,i] using hd

/-- Finite subdivision in the lower jets lets the actual
real derivative shrink the fourth-jet diameter by 3/5,
up to any prescribed additive error. This is the finite
cover estimate before passing to a completed smooth space. -/
theorem LanfordBranchSetup.real_tangent_shrinks_finite_jet_cover
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (H : LanfordCoefficientEnclosure u ν)
    (b : ℝ≥0) {ε : ℝ} (he : 0<ε) :
    ∃ δ>0, ∃ C : Set OldRealJetTuple, C.Finite ∧
      (∀ h : ℝ→ℝ, ∀ hh : ContDiff ℝ shapeSmoothOrder h,
        FiniteJetBound 4 h (Icc (-1:ℝ) 1) (b:ℝ) →
        ∃ z∈C, dist (oldRealJetTuple h hh) z<δ) ∧
      ∀ (h k : ℝ→ℝ) (hh : ContDiff ℝ shapeSmoothOrder h) (hk : ContDiff ℝ shapeSmoothOrder k)
        (z : OldRealJetTuple) (D : ℝ), 0≤D →
        dist (oldRealJetTuple h hh) z<δ →
        dist (oldRealJetTuple k hk) z<δ →
        (∀ x∈Icc (-1:ℝ) 1, |iteratedDeriv 4 (h-k) x|≤D) →
        FiniteJetBound 4 ((normalizedRealReturnTangent F) h-(normalizedRealReturnTangent F) k)
          (Icc (-1:ℝ) 1) (((3:ℝ)/5)*D+ε) := by
  let I := Icc (-1:ℝ) 1
  have hU : MapsTo (fun x => F 1*x) I I := by
    intro x hx
    apply abs_le.mp
    rw [B.branch.right_endpoint,abs_mul,abs_neg,abs_of_pos B.branch.scale_pos]
    exact (mul_le_of_le_one_right B.branch.scale_pos.le (abs_le.mpr hx)).trans B.branch.scale_lt_one.le
  have hV : MapsTo (fun x => F (F 1*x)) I I := by
    intro x hx
    have h := B.chart.old_mapsTo (hU hx)
    exact ⟨by linarith only [h.1,B.branch.scale_lt_one],h.2⟩
  obtain ⟨M,hM,hLow⟩ := normalizedRealReturnTangent_jetBound F B.branch.smoothF hU hV 3
  obtain ⟨A,hA,hTop⟩ := B.normalized_return_fourth_order_estimate H
  let δ := ε/(2*(M+A+1))
  have hP : 0<M+A+1 := by linarith only [hM,hA]
  have hδ : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨C,hC,hCov⟩ := finite_old_real_lower_jet_cover b hδ
  refine ⟨δ,hδ,C,hC,hCov,?_⟩
  intro h k hh hk z D hD hhz hkz h4
  let L := normalizedRealReturnTangent F
  have hab : dist (oldRealJetTuple h hh) (oldRealJetTuple k hk)≤2*δ := by
    have hp := dist_triangle (oldRealJetTuple h hh) z (oldRealJetTuple k hk)
    rw [dist_comm z] at hp
    linarith only [hp,hhz,hkz]
  have h3 := old_real_lower_jet_distance_bound hh hk hab
  have hE : 0≤(2:ℝ)*δ := by positivity
  have heq : (M+A+1)*(2*δ)=ε := by dsimp only [δ]; field_simp
  have hSE : M*(2*δ)≤ε :=
    ((mul_le_mul_of_nonneg_right (show M≤M+A+1 by linarith only [hA]) hE)).trans_eq heq
  have hTE : A*(2*δ)≤ε :=
    ((mul_le_mul_of_nonneg_right (show A≤M+A+1 by linarith only [hM]) hE)).trans_eq heq
  change FiniteJetBound 4 (L h-L k) I (((3:ℝ)/5)*D+ε)
  rw [←map_sub]
  intro j hj x hx
  by_cases hj3 : j≤3
  · have hBound := (hLow (h-k) (hh.sub hk) _ hE h3) j hj3 x hx
    linarith only [hBound,hSE,hD]
  · have hj4 : j=4 := by omega
    rw [hj4]
    have hBound := hTop (h-k) (hh.sub hk) _ hE D hD h3 h4 x hx
    linarith only [hBound,hTE]

def normalizedRealTangentOrbit (F h : ℝ→ℝ) (n : ℕ) : ℝ→ℝ :=
  ((⇑(normalizedRealReturnTangent F))^[n]) h

theorem normalizedRealTangentOrbit_smooth {F h : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hh : ContDiff ℝ shapeSmoothOrder h) (n : ℕ) :
    ContDiff ℝ shapeSmoothOrder (normalizedRealTangentOrbit F h n) := by
  induction n with
  | zero => exact hh
  | succ n ih =>
    unfold normalizedRealTangentOrbit
    rw [Function.iterate_succ_apply']
    exact normalizedRealReturnTangent_smooth hF ih

/-- Bounded linearized trajectories of sufficiently large
finite length can be sorted into finitely many classes
whose endpoints are arbitrarily close in the actual fourth
jet. The class records a finite itinerary of lower-jet balls. -/
theorem LanfordBranchSetup.real_tangent_orbit_finite_jet_compactness
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (H : LanfordCoefficientEnclosure u ν)
    (b : ℝ≥0) {ε : ℝ} (he : 0<ε) :
    ∃ (N : ℕ) (δ : ℝ) (C : Set OldRealJetTuple), 0<δ ∧ C.Finite ∧
      (∀ h : ℝ→ℝ, ∀ hh : ContDiff ℝ shapeSmoothOrder h,
        (∀ n≤N, FiniteJetBound 4 (normalizedRealTangentOrbit F h n) (Icc (-1:ℝ) 1) (b:ℝ)) →
        ∃ label : Fin N→C, ∀ i : Fin N,
          dist (oldRealJetTuple _ (normalizedRealTangentOrbit_smooth B.branch.smoothF hh i.val))
            (label i).val<δ) ∧
      ∀ (h k : ℝ→ℝ) (hh : ContDiff ℝ shapeSmoothOrder h) (hk : ContDiff ℝ shapeSmoothOrder k),
        FiniteJetBound 4 h (Icc (-1:ℝ) 1) (b:ℝ) →
        FiniteJetBound 4 k (Icc (-1:ℝ) 1) (b:ℝ) →
        ∀ label : Fin N→C,
        (∀ i : Fin N, dist (oldRealJetTuple _ (normalizedRealTangentOrbit_smooth B.branch.smoothF hh i.val))
          (label i).val<δ) →
        (∀ i : Fin N, dist (oldRealJetTuple _ (normalizedRealTangentOrbit_smooth B.branch.smoothF hk i.val))
          (label i).val<δ) →
        FiniteJetBound 4 (normalizedRealTangentOrbit F h N-normalizedRealTangentOrbit F k N)
          (Icc (-1:ℝ) 1) ε := by
  have hlim : Tendsto (fun n : ℕ => ((3:ℝ)/5)^n*(2*(b:ℝ))) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r:=(3:ℝ)/5) (by norm_num)).mul_const (2*(b:ℝ))
  obtain ⟨N,hN⟩ := (hlim.eventually (Iio_mem_nhds (show (0:ℝ)<ε/2 by positivity))).exists
  have hN' : ((3:ℝ)/5)^N*(2*(b:ℝ))<ε/2 := hN
  obtain ⟨δ,hδ,C,hC,hCov,hShrink⟩ :=
    B.real_tangent_shrinks_finite_jet_cover H b (show 0<ε/5 by positivity)
  refine ⟨N,δ,C,hδ,hC,?_,?_⟩
  · intro h hh hBound
    have hE (i : Fin N) : ∃ c : C,
        dist (oldRealJetTuple _ (normalizedRealTangentOrbit_smooth B.branch.smoothF hh i.val))
          c.val<δ := by
      obtain ⟨c,hc,hD⟩ := hCov _ (normalizedRealTangentOrbit_smooth B.branch.smoothF hh i.val)
        (hBound i.val i.isLt.le)
      exact ⟨⟨c,hc⟩,hD⟩
    choose label hl using hE
    exact ⟨label,hl⟩
  · intro h k hh hk hB₁ hB₂ label hlh hlk
    let A := normalizedRealReturnTangent F
    let D := fun j : ℕ => ((3:ℝ)/5)^j*(2*(b:ℝ))+ε/2
    have hD0 (j : ℕ) : 0≤D j := by dsimp only [D]; positivity
    have hDstep (j : ℕ) : ((3:ℝ)/5)*D j+ε/5=D (j+1) := by dsimp only [D]; rw [pow_succ]; ring
    have hB (j : ℕ) (hj : j≤N) :
        FiniteJetBound 4 (normalizedRealTangentOrbit F h j-normalizedRealTangentOrbit F k j)
          (Icc (-1:ℝ) 1) (D j) := by
      induction j with
      | zero =>
        have h0 := FiniteJetBound.sub hh hk hB₁ hB₂
        intro l hl x hx
        change |iteratedDeriv l (h-k) x|≤ D 0
        exact (h0 l hl x hx).trans (by dsimp [D]; linarith only [he])
      | succ j ih =>
        let i : Fin N := ⟨j,by omega⟩
        have hh' := normalizedRealTangentOrbit_smooth B.branch.smoothF hh i.val
        have hk' := normalizedRealTangentOrbit_smooth B.branch.smoothF hk i.val
        have h4 (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) :
            |iteratedDeriv 4 (normalizedRealTangentOrbit F h j-normalizedRealTangentOrbit F k j) x|≤D j :=
          ih (by omega) 4 le_rfl x hx
        have hS := hShrink _ _ hh' hk' (label i) (D j) (hD0 j) (hlh i) (hlk i) h4
        rw [hDstep] at hS
        simpa only [normalizedRealTangentOrbit,Function.iterate_succ_apply'] using hS
    intro j hj x hx
    exact (hB N le_rfl j hj x hx).trans (by dsimp only [D]; linarith only [hN'])

#print axioms LanfordBranchSetup.real_tangent_orbit_finite_jet_compactness

#print axioms LanfordBranchSetup.real_tangent_shrinks_finite_jet_cover

#print axioms old_real_lower_jets_totallyBounded
#print axioms finite_old_real_lower_jet_cover
#print axioms old_real_lower_jet_distance_bound

end
end FeigenbaumTangency
