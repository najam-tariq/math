import NT.Optimization.InfiniteReflections.RotationWords
import Mathlib.Analysis.SpecificLimits.Basic

namespace GaoHan

open Set Filter Metric
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

def limitingCircles : Set E := axisCircle axisA ∪ axisCircle axisB

def forbidden (z : E) : Set O := {q | q⁻¹ • z∈limitingCircles}

theorem forbidden_closed (z : E) : IsClosed (forbidden z) := by
  have h : IsClosed limitingCircles := (isClosed_axisCircle _).union (isClosed_axisCircle _)
  exact h.preimage (frame_continuous.comp (continuous_inv.prodMk continuous_const))

def radiusBound (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem radius_pos (n : ℕ) : 0<radiusBound n := by unfold radiusBound; positivity

def firstBlock (k l : ℕ) (swap : Bool) : O := if swap then spinB^l else spinA^k

def secondBlock (k l : ℕ) (swap : Bool) : O := if swap then spinA^k else spinB^l

structure FrameBall where
  center : O
  radius : ℝ
  pos : 0<radius

def FrameBall.closed (q : FrameBall) : Set O := closedBall q.center q.radius

structure BlockStep (z : E) (n : ℕ) (old : FrameBall) where
  k : ℕ
  l : ℕ
  k_long : n+1≤k
  l_long : n+1≤l
  swap : Bool
  A_close : dist (spinA^k) 1 < radiusBound n
  B_close : dist (spinB^l) 1 < radiusBound n
  next : FrameBall
  frame_eq : next.center=old.center*firstBlock k l swap*secondBlock k l swap
  radius_le : next.radius≤radiusBound (n+1)
  nested : next.closed ⊆ old.closed
  avoids : next.closed ⊆ (forbidden z)ᶜ

private theorem shifted_unit (q : O) {z : E} (h : ‖z‖=1) : ‖q • z‖=1 := by
  have hh := frame_inner q z z
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h] at hh
  nlinarith [norm_nonneg (q • z)]

theorem block_step_exists (z : E) (hz : ‖z‖=1) (n : ℕ) (old : FrameBall) :
    Nonempty (BlockStep z n old) := by
  let q := old.center
  have hcont : Continuous (fun xy : O×O=>q*xy.1*xy.2) := by fun_prop
  obtain ⟨δ,hδ,hfit⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x:=(1,1))) old.radius old.pos
  let η := min δ (radiusBound n)
  have hη : 0<η := lt_min hδ (radius_pos n)
  let z' := q⁻¹ • z
  have hz' : ‖z'‖=1 := shifted_unit _ hz
  obtain ⟨k,hk,l,hl,hkC,hlC,homit⟩ :=
    tetrahedral_blocks_omit hz' (n+1) (ball_mem_nhds (1:O) hη)
  have hK : dist (spinA^k) 1 < δ := hkC.trans_le (min_le_left _ _)
  have hL : dist (spinB^l) 1 < δ := hlC.trans_le (min_le_left _ _)
  obtain ⟨swap,hO⟩ : ∃ swap : Bool,
      z'∉ (fun x : E=> (firstBlock k l swap*secondBlock k l swap) • x) '' limitingCircles := by
    rcases homit with hs|hs
    · exact ⟨false,hs⟩
    · exact ⟨true,hs⟩
  let q' := q*firstBlock k l swap*secondBlock k l swap
  have hq : q'∈ball q old.radius := by
    have hs₁ : dist (firstBlock k l swap) 1 < δ := by
      cases swap <;> assumption
    have hs₂ : dist (secondBlock k l swap) 1 < δ := by
      cases swap <;> assumption
    have hh : dist (firstBlock k l swap,secondBlock k l swap) ((1:O),(1:O)) < δ := by
      rw [Prod.dist_eq]
      exact max_lt hs₁ hs₂
    simpa [mem_ball,q'] using hfit hh
  have hf : q'∉forbidden z := by
    intro hq'
    apply hO
    refine ⟨q'⁻¹ • z,hq',?_⟩
    change (firstBlock k l swap*secondBlock k l swap) • (q'⁻¹ • z) = q⁻¹ • z
    let D : O := firstBlock k l swap * secondBlock k l swap
    change D • (q'⁻¹ • z) = q⁻¹ • z
    have hqDef : q' = q * D := by simp [q',D,mul_assoc]
    have hcancel : D * q'⁻¹ = q⁻¹ := by rw [hqDef,mul_inv_rev,←mul_assoc,mul_inv_cancel,one_mul]
    exact (SemigroupAction.mul_smul D q'⁻¹ z).symm.trans (congrArg (fun g : O => g • z) hcancel)
  have hOpt : IsOpen (ball q old.radius∩(forbidden z)ᶜ) :=
    isOpen_ball.inter (forbidden_closed z).isOpen_compl
  obtain ⟨e,he,hes⟩ := Metric.mem_nhds_iff.mp (hOpt.mem_nhds ⟨hq,hf⟩)
  let r := min (e/2) (radiusBound (n+1))
  have hr : 0<r := lt_min (by positivity) (radius_pos _)
  have hsub : closedBall q' r ⊆ ball q old.radius∩(forbidden z)ᶜ :=
    (closedBall_subset_ball (show r<e by exact (min_le_left _ _).trans_lt (by linarith))).trans hes
  refine ⟨⟨k,l,hk,hl,swap,hkC.trans_le (min_le_right _ _),hlC.trans_le (min_le_right _ _),
    ⟨q',r,hr⟩,rfl,min_le_right _ _,?_,?_⟩⟩
  · intro y hy
    exact ball_subset_closedBall (hsub hy).1
  · exact fun y hy=>(hsub hy).2

def nextStep (z : E) (hz : ‖z‖=1) (n : ℕ) (b : FrameBall) : BlockStep z n b :=
  Classical.choice (block_step_exists z hz n b)

def frameBalls (z : ℕ→E) (hz : ∀ n, ‖z n‖=1) : ℕ→FrameBall
  | 0 => ⟨1,1,one_pos⟩
  | n+1 => (nextStep (z n) (hz n) n (frameBalls z hz n)).next

def stage (z : ℕ→E) (hz : ∀ n, ‖z n‖=1) (n : ℕ) : BlockStep (z n) n (frameBalls z hz n) :=
  nextStep (z n) (hz n) n (frameBalls z hz n)

theorem limit_frame (z : ℕ→E) (hz : ∀ n, ‖z n‖=1) :
    ∃ Q : O, (∀ n, Q∉forbidden (z n)) ∧
      Tendsto (fun n=>(frameBalls z hz n).center) atTop (𝓝 Q) ∧
      Tendsto (fun n=>(frameBalls z hz n).center *
        firstBlock (stage z hz n).k (stage z hz n).l (stage z hz n).swap) atTop (𝓝 Q) := by
  let b := frameBalls z hz
  have hnest (n : ℕ) : (b (n+1)).closed ⊆ (b n).closed := (stage z hz n).nested
  have hpos (n : ℕ) : (b n).closed.Nonempty :=
    ⟨(b n).center,mem_closedBall_self (b n).pos.le⟩
  obtain ⟨Q,hQ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n=>(b n).closed) hnest hpos (isCompact_closedBall _ _) (fun _=>isClosed_closedBall)
  have hQn (n : ℕ) : Q ∈ (b n).closed := Set.mem_iInter.mp hQ n
  have hB (n : ℕ) : (b n).radius ≤ radiusBound n := by
    cases n with
    | zero => simp [b,frameBalls,radiusBound]
    | succ n => exact (stage z hz n).radius_le
  have hDecay : Tendsto radiusBound atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hQconv : Tendsto (fun n=>(b n).center) atTop (𝓝 Q) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hDecay ε hε
    refine ⟨N,fun n hn=>?_⟩
    have hb := hN n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (radius_pos n).le] at hb
    rw [dist_comm]
    exact ((hQn n : dist Q (b n).center ≤ (b n).radius).trans (hB n)).trans_lt hb
  have hsteps : Tendsto (fun n=>firstBlock (stage z hz n).k (stage z hz n).l (stage z hz n).swap)
      atTop (𝓝 (1:O)) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hDecay ε hε
    refine ⟨N,fun n hn=>?_⟩
    have hb := hN n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (radius_pos n).le] at hb
    have hnear : dist
        (firstBlock (stage z hz n).k (stage z hz n).l (stage z hz n).swap) 1 <
        radiusBound n := by
      unfold firstBlock
      split
      · exact (stage z hz n).B_close
      · exact (stage z hz n).A_close
    exact hnear.trans hb
  refine ⟨Q,fun n => (stage z hz n).avoids (hQn (n+1)),hQconv,?_⟩
  simpa only [mul_one] using hQconv.mul hsteps

#print axioms block_step_exists
#print axioms limit_frame

end
end GaoHan
