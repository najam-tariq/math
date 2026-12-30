import NT.RandomGraphs.Analyticity.Hazard
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace BJR
open Set Filter
open scoped Topology ContDiff
noncomputable section

def second (f : ℝ → ℝ) : ℝ → ℝ := deriv (deriv f)
def centered (f : ℝ → ℝ) (h : ℝ) : ℝ := (f (1+h)+f (1-h)-2*f 1)/h^2

theorem local_second_continuous {f : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ 2 f x) :
    ContinuousAt (deriv f) x ∧ ContinuousAt (second f) x := by
  obtain ⟨u,hu,hx,hf⟩ := h.contDiffOn' (m := 2) le_rfl (by norm_num)
  have hf' : ContDiffOn ℝ 2 f u := hf.mono (fun _ hy => ⟨by simp,hy⟩)
  have h₁ : ContDiffOn ℝ 1 (deriv f) u := hf'.deriv_of_isOpen hu (by norm_num)
  have h₂ : ContDiffOn ℝ 0 (deriv (deriv f)) u := h₁.deriv_of_isOpen hu (by norm_num)
  exact ⟨(h₁.continuousOn x hx).continuousAt (hu.mem_nhds hx),
    (h₂.continuousOn x hx).continuousAt (hu.mem_nhds hx)⟩

theorem event_interval {P : ℝ → Prop} (h : ∀ᶠ c in 𝓝 (1:ℝ), P c) :
    ∃ δ : ℝ, 0<δ ∧ ∀ c∈Ioo (1-δ) (1+δ), P c := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ,hδ,fun c hc => hh ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [hc.1,hc.2]

theorem centered_lower {f : ℝ → ℝ} {a b h K : ℝ}
    (hf : ∀ x∈Ioo a b, ContDiffAt ℝ 2 f x)
    (hK : ∀ x∈Ioo a b, K≤second f x)
    (hh : h≠0) (hL : 1-h∈Ioo a b) (hR : 1+h∈Ioo a b) : K≤centered f h := by
  let F (x : ℝ) := f x - K*x^2/2
  let D (x : ℝ) := deriv f x - K*x
  have hS : ContDiffOn ℝ 2 f (Ioo a b) := fun x hx => (hf x hx).contDiffWithinAt
  have h2 : (2 : WithTop ℕ∞) = 1+1 := by norm_num
  have h1 : ContDiffOn ℝ 1 (deriv f) (Ioo a b) := by
    rw [h2,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at hS
    exact hS.2.2
  have hd (x : ℝ) (hx : x∈Ioo a b) : HasDerivAt F (D x) x := by
    have hX := ((hf x hx).differentiableAt (by norm_num)).hasDerivAt
    have hY := (((hasDerivAt_id x).pow 2).const_mul K).div_const 2
    convert hX.sub hY using 1
    simp [D]
    ring
  have hd' (x : ℝ) (hx : x∈Ioo a b) : HasDerivAt (deriv F) (second f x-K) x := by
    have hs := ((h1 x hx).contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by norm_num)
    have h := hs.hasDerivAt.sub ((hasDerivAt_id x).const_mul K)
    have hev : deriv F =ᶠ[𝓝 x] D := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hd y hy).deriv
    apply hev.hasDerivAt_iff.mpr
    simpa [D,second,Pi.sub_apply] using h
  have hconv : ConvexOn ℝ (Ioo a b) F := by
    apply convexOn_of_deriv2_nonneg' (convex_Ioo ..)
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd' x hx).differentiableAt.differentiableWithinAt)
    intro x hx
    change 0≤deriv (deriv F) x
    rw [(hd' x hx).deriv]
    exact sub_nonneg.mpr (hK x hx)
  have hM := hconv.2 hL hR (show (0:ℝ)≤1/2 by norm_num)
    (show (0:ℝ)≤1/2 by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul] at hM
  have he : (1/2:ℝ)*(1-h)+(1/2)*(1+h) = 1 := by ring
  rw [he] at hM
  unfold centered
  rw [le_div_iff₀ (sq_pos_of_ne_zero hh)]
  dsimp [F] at hM
  nlinarith only [hM]

theorem centered_upper {f : ℝ → ℝ} {a b h K : ℝ}
    (hf : ∀ x∈Ioo a b, ContDiffAt ℝ 2 f x)
    (hK : ∀ x∈Ioo a b, second f x≤K)
    (hh : h≠0) (hL : 1-h∈Ioo a b) (hR : 1+h∈Ioo a b) : centered f h≤K := by
  have hK' (x : ℝ) (hx : x∈Ioo a b) : -K≤second (fun y => -f y) x := by
    have he : (deriv (fun y => -f y)) = fun y => -deriv f y := by
      funext y
      exact deriv.neg (f := f)
    unfold second
    rw [he]
    have hE : deriv (fun y => -deriv f y) x = -deriv (deriv f) x :=
      deriv.neg (f := deriv f)
    rw [hE]
    exact neg_le_neg (hK x hx)
  have he := centered_lower (fun x hx => (hf x hx).neg) hK' hh hL hR
  have hE : centered (fun y => -f y) h = -centered f h := by
    unfold centered
    rw [← neg_div]
    congr 1
    ring
  rw [hE] at he
  linarith only [he]

end
end BJR
