import Witness.LanfordWorkingShellReplay

namespace FeigenbaumTangency
open Set Filter Function
open LanfordGrid
open scoped Topology
noncomputable section

/-- The reference comparison consumed by physical shell exclusion, whether
the orbit was checked in one replay or shared across multiple replays. -/
def LanfordShellReference (I : Set ℝ) : Prop :=
  ∀ {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p),
    p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) → lanfordWeightedNewton p=p →
    (∀ j < 32, ∀ z∈I, let H := lanfordRealCoeffMap (g.orbit j z)
      H 1<0 ∧ StrictOldReturnWindow H ∧
        EqOn (normalizedRealReturn H) (lanfordRealCoeffMap (g.orbit (j+1) z)) (Icc (-1:ℝ) 1)) ∧
    ∀ z∈I, let H := lanfordRealCoeffMap (g.orbit 32 z)
      H 1∈Ioo (-1:ℝ) 0 ∧ H (H 1)∈Ioo (0:ℝ) 1 ∧ (H^[4]) 0<0

/-- An entry bound at an arbitrary return, rather than only at return 16.
A shared prefix can supply the entry to several later segments. -/
def LanfordShellEntry (s T : ℝ) (start : ℕ) (c v : WienerCoeffs) (e : ℝ) : Prop :=
  ∀ {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p),
    p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) → lanfordWeightedNewton p=p →
    ∀ x : ℝ, |x|≤T → ‖g.orbit start (s+x)-(c+x • v)‖≤e

structure LanfordShellSegment (s T : ℝ) (start length : ℕ) (tube : ℕ→ForwardGridTube)
    (v : ℕ→Row) (e : ℕ→ℝ) (cap : ℕ) : Prop where
  entry : LanfordShellEntry s T start (tube 0).center (Point.weightedRow (v 0)) (e 0)
  step : ∀ j < length, ∃ L ε η,
    LanfordAffineStep (tube j).center (Point.weightedRow (v j)) (tube (j+1)).center
      (Point.weightedRow (v (j+1))) T (((tube j).error:ℝ)/(unit:ℝ)) (e j) (e (j+1)) L ε η
  guards : ∀ j < length, (tube j).WideGuards cap
  upper : ∀ j < length, 10*(tube j).a+(tube j).error ≤ 5*unit

theorem LanfordShellSegment.affine {s T start length tube v e cap}
    (h : LanfordShellSegment s T start length tube v e cap)
    {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) (hN : lanfordWeightedNewton p=p) :
    LanfordAffineTube (fun x => g.orbit start (s+x)) (fun j => (tube j).center)
      (fun j => Point.weightedRow (v j)) T e length := by
  refine ⟨h.entry g hp hN,fun j hj => ?_⟩
  obtain ⟨L,ε,η,hj⟩ := h.step j hj
  exact ⟨_,L,ε,η,hj⟩

theorem LanfordShellSegment.entry_at {s T start length tube v e cap}
    (h : LanfordShellSegment s T start length tube v e cap) {j : ℕ} (hj : j≤length) :
    LanfordShellEntry s T (start+j) (tube j).center (Point.weightedRow (v j)) (e j) := by
  intro p g hp hN x hx
  have hh := (h.affine g hp hN).error hx j hj
  change ‖(lanfordWeightedReturn^[j]) (g.orbit start (s+x))-
    ((tube j).center+x • Point.weightedRow (v j))‖≤e j at hh
  unfold LanfordCertifiedPhaseGraph.orbit at hh ⊢
  rwa [←iterate_add_apply,Nat.add_comm j start] at hh

/-- Rebase a verified broad affine tube at a child midpoint. The child
reuses the parent's direction; the only new entry arithmetic rounds the
shifted center. This does not require recomputing the parent's steps. -/
theorem LanfordShellEntry.rebase {s T s' T' : ℝ} {start : ℕ} {c v c' : WienerCoeffs} {e ε : ℝ}
    (h : LanfordShellEntry s T start c v e) (hSub : |s'-s|+T'≤T)
    (hRound : ‖c+(s'-s) • v-c'‖≤ε) :
    LanfordShellEntry s' T' start c' v (e+ε) := by
  intro p g hp hN x hx
  have hAbs : |s'-s+x|≤T := (abs_add_le _ _).trans ((add_le_add_right hx _).trans hSub)
  have he := h g hp hN (s'-s+x) hAbs
  rw [show s+(s'-s+x)=s'+x by ring] at he
  have hh := norm_add_le
    (g.orbit start (s'+x)-(c+(s'-s+x) • v)) (c+(s'-s) • v-c')
  rw [show g.orbit start (s'+x)-(c+(s'-s+x) • v)+(c+(s'-s) • v-c')=
      g.orbit start (s'+x)-(c'+x • v) by rw [add_smul]; abel] at hh
  exact hh.trans (add_le_add he hRound)

theorem LanfordShellSegment.step_reference {s T start length tube v e cap}
    (h : LanfordShellSegment s T start length tube v e cap) {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) {j : ℕ} (hj : j<length) {z : ℝ} (hz : z∈Icc (s-T) (s+T)) :
    let H := lanfordRealCoeffMap (g.orbit (start+j) z)
    H 1<0 ∧ StrictOldReturnWindow H ∧
      EqOn (normalizedRealReturn H) (lanfordRealCoeffMap (g.orbit (start+j+1) z)) (Icc (-1:ℝ) 1) := by
  have hx : |z-s|≤T := abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  obtain ⟨L,ε,η,hStep⟩ := h.step j hj
  have hh := h.entry_at hj.le g hp hN (z-s) hx
  rw [show s+(z-s)=z by ring] at hh
  have hBall := hStep.in_ball hx hh
  have hB : (tube j).Contains (g.orbit (start+j) z) := by
    simpa only [ForwardGridTube.Contains,Metric.mem_closedBall,dist_eq_norm] using hBall
  have hW := (tube j).wide_strict_windows hB (h.guards j hj) (h.upper j hj)
  refine ⟨hW.1,hW.2,fun x hx => ?_⟩
  have hDom := (tube j).domain_at hB (h.guards j hj)
  have he := lanfordWeightedReturn_real_intertwines_forward hDom (abs_le.mpr hx)
  change normalizedRealReturn (lanfordRealCoeffMap (g.orbit (start+j) z)) x=
    lanfordRealCoeffMap ((lanfordWeightedReturn^[start+j+1]) (g.seed z)) x
  rw [iterate_succ_apply']
  exact he.symm

private theorem lanford_initial_sixteen_reference {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) {j : ℕ} (hj : j≤16)
    {z : ℝ} (hz : z∈Icc (0:ℝ) lanfordDepth32High) :
    let H := lanfordRealCoeffMap (g.orbit j z)
    H 1<0 ∧ StrictOldReturnWindow H ∧
      EqOn (normalizedRealReturn H) (lanfordRealCoeffMap (g.orbit (j+1) z)) (Icc (-1:ℝ) 1) := by
  have hS := (g.broad_seed_preparation hp hN).2
  have hP := lanford_depth32_prefix_sixteen g.seed (Subset.rfl : Icc (0:ℝ) lanfordDepth32High⊆_)
    (fun z hz => (hS z hz).2.2) z hz j hj
  refine ⟨hP.2.2.trans_lt (by norm_num),lanford_strict_real_window_of_ball hP.2.1,fun x hx => ?_⟩
  have he := lanfordWeightedReturn_real_intertwines_forward
    ((lanfordUnweight_domain_of_weighted_dist hP.2.1).forwardDomain) (abs_le.mpr hx)
  change normalizedRealReturn (lanfordRealCoeffMap (g.orbit j z)) x=
    lanfordRealCoeffMap ((lanfordWeightedReturn^[j+1]) (g.seed z)) x
  rw [iterate_succ_apply']
  exact he.symm

/-- The old prefix covers all early evaluations; a shared segment handles
the next returns for the parent, and a rebased child handles only its
remaining returns and sign. All three describe the same reference orbit. -/
theorem lanford_shell_reference_of_segments {s T s' T' : ℝ} {cut : ℕ}
    {tube tube' : ℕ→ForwardGridTube} {v v' : ℕ→Row} {e e' : ℕ→ℝ} {cap cap' : ℕ}
    (hcut : cut≤16) (hSub : |s'-s|+T'≤T) (hLo : 0<s'-T') (hHi : s'+T'≤lanfordDepth32High)
    (hPrefix : LanfordShellSegment s T 16 cut tube v e cap)
    (hTail : LanfordShellSegment s' T' (16+cut) (16-cut) tube' v' e' cap')
    (hSize : T'*‖Point.weightedRow (v' (16-cut))‖+e' (16-cut)≤
      ((tube' (16-cut)).error:ℝ)/(unit:ℝ))
    (hSign : (tube' (16-cut)).RawFourNegative) :
    LanfordShellReference (Icc (s'-T') (s'+T')) := by
  intro p g hp hN
  constructor
  · intro j hj z hz
    by_cases h : j≤16
    · exact lanford_initial_sixteen_reference g hp hN h ⟨hLo.le.trans hz.1,hz.2.trans hHi⟩
    · by_cases hj' : j<16+cut
      · have hParent : z∈Icc (s-T) (s+T) := by
          have hx : |z-s'|≤T' := abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
          have hM : |z-s|≤T := by
            rw [show z-s=(s'-s)+(z-s') by ring]
            exact (abs_add_le _ _).trans ((add_le_add_right hx _).trans hSub)
          exact ⟨by linarith only [(abs_le.mp hM).1],by linarith only [(abs_le.mp hM).2]⟩
        have hh := hPrefix.step_reference g hp hN (j:=j-16) (by omega) hParent
        simpa only [show 16+(j-16)=j by omega] using hh
      · have hh := hTail.step_reference g hp hN (j:=j-(16+cut)) (by omega) hz
        simpa only [show 16+cut+(j-(16+cut))=j by omega] using hh
  · intro z hz
    have hx : |z-s'|≤T' := abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
    have hS := (hTail.affine g hp hN).raw_four_negative
      (t:=tube' (16-cut)) (by simpa only [sub_self,norm_zero,zero_add] using hSize) hSign _ hx
    change _ ∧ _ ∧ _ at hS
    have he : (lanfordWeightedReturn^[16-cut]) (g.orbit (16+cut) (s'+(z-s')))=g.orbit 32 z := by
      unfold LanfordCertifiedPhaseGraph.orbit
      rw [show s'+(z-s')=z by ring,←iterate_add_apply,show 16-cut+(16+cut)=32 by omega]
    rw [he] at hS
    exact hS

/-- The ordinary independent replays are a special case of shell
reference coverage. -/
theorem lanford_shell_reference_of_cover {I : Set ℝ}
    (h : ∀ z∈I, ∃ (s T : ℝ) (ts : ℕ→ForwardGridTube)
      (vs : ℕ→Row) (e : ℕ→ℝ) (k : ℕ),
      WorkingShellReplay s T ts vs e k ∧ z∈Icc (s-T) (s+T)) : LanfordShellReference I := by
  intro p g hp hN
  constructor
  · intro j hj z hz
    obtain ⟨s,T,ts,vs,e,k,hReplay,hz⟩ := h z hz
    exact (hReplay.reference g hp hN).1 j hj z hz
  · intro z hz
    obtain ⟨s,T,ts,vs,e,k,hReplay,hz⟩ := h z hz
    exact (hReplay.reference g hp hN).2 z hz

/-- Reference certificates compose before the physical family is chosen. -/
theorem LanfordShellReference.union {I J : Set ℝ}
    (hI : LanfordShellReference I) (hJ : LanfordShellReference J) :
    LanfordShellReference (I∪J) := by
  intro p g hp hN
  have hi := hI g hp hN
  have hj := hJ g hp hN
  exact ⟨fun j h s hs => hs.elim (hi.1 j h s) (hj.1 j h s),
    fun s hs => hs.elim (hi.2 s) (hj.2 s)⟩

theorem LanfordShellReference.mono {I J : Set ℝ}
    (h : LanfordShellReference J) (hs : I⊆J) : LanfordShellReference I := by
  intro p g hp hN
  have hh := h g hp hN
  exact ⟨fun j hj z hz => hh.1 j hj z (hs hz),fun z hz => hh.2 z (hs hz)⟩

/-- An exact shared-prefix certificate can be joined to older
full cells at their common closed boundary. -/
theorem LanfordShellReference.join_closed {a b c : ℝ}
    (h₁ : LanfordShellReference (Icc a b)) (h₂ : LanfordShellReference (Icc b c)) :
    LanfordShellReference (Icc a c) := by
  apply LanfordShellReference.mono (LanfordShellReference.union h₁ h₂)
  intro x hx
  by_cases h : x≤b
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨(lt_of_not_ge h).le,hx.2⟩

#print axioms LanfordShellReference.join_closed
#print axioms lanford_shell_reference_of_cover
#print axioms LanfordShellReference.union
#print axioms LanfordShellReference.mono
#print axioms LanfordShellEntry.rebase
#print axioms LanfordShellSegment.entry_at
#print axioms lanford_shell_reference_of_segments

end
end FeigenbaumTangency
