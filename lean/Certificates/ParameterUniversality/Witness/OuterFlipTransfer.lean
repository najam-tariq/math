import Witness.OuterFlipSound
import Witness.FlipCompactSigns
import Witness.UniformDerivativeTransfer

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

def MovingSpace (F : ℕ→ℝ→ℝ) (H : ℝ→ℝ) : Prop :=
  ∀ x∈Ioo (-1:ℝ) 1, x≠0 → ∀ (ns : ℕ→ℕ) (xs : ℕ→ℝ),
    Tendsto ns atTop atTop → Tendsto xs atTop (𝓝 x) →
    Tendsto (fun j => F (ns j) (xs j)) atTop (𝓝 (H x)) ∧
    Tendsto (fun j => deriv (F (ns j)) (xs j)) atTop (𝓝 (deriv H x))

theorem moving_space_of_cap {F : ℕ→ℝ→ℝ} {H : ℝ→ℝ} {M : ℝ}
    (hM : 0≤M) (hcap : ∀ᶠ j in atTop, CurvatureCap (F j) (Ioo (-1:ℝ) 1) M)
    (ha : ∀ x∈Ioo (-1:ℝ) 1, AnalyticAt ℝ H x)
    (h : ∀ x∈Ioo (-1:ℝ) 1, x≠0 → ∀ (ns : ℕ→ℕ) (xs : ℕ→ℝ),
      Tendsto ns atTop atTop → Tendsto xs atTop (𝓝 x) →
      Tendsto (fun j => F (ns j) (xs j)) atTop (𝓝 (H x))) : MovingSpace F H := by
  intro x hx hn ns xs hns hxs
  refine ⟨h x hx hn ns xs hns hxs,?_⟩
  let C := |deriv (deriv H) x|+1
  have hC : 0≤C := by unfold C; positivity
  have hh : ∀ᶠ y in 𝓝 x, |deriv (deriv H) y|<C :=
    (ha x hx).deriv.deriv.continuousAt.abs.tendsto.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨a,b,_,hI,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem (Ioo_mem_nhds hx.1 hx.2) hh)
  have hH : CurvatureCap H (Icc a b) C := by
    intro z hz
    have hz' := ha z (hsub hz).1
    exact ⟨hz'.differentiableAt,hz'.deriv.differentiableAt,
      (show |deriv (deriv H) z|<C from (hsub hz).2).le⟩
  have hF : ∀ᶠ j in atTop, CurvatureCap (F (ns j)) (Icc a b) M :=
    (hns.eventually hcap).mono fun _ hi z hz => hi z (hsub hz).1
  have hv : ∀ᶠ z in 𝓝 x, Tendsto (fun j => F (ns j) z-H z) atTop (𝓝 0) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2,eventually_ne_nhds hn] with z hz hne
    simpa only [sub_self] using (h z hz hne ns (fun _ => z) hns tendsto_const_nhds).sub_const (H z)
  have hd := transfer_derivative_difference (G:=fun _ => H) (convex_Icc a b) hI hxs hM hC hF
    (.of_forall fun _ => hH) hv
  simpa only [sub_add_cancel,zero_add] using hd.add_const (deriv H x)

theorem MovingSpace.strip {F : ℕ→ℝ→ℝ} {H : ℝ→ℝ} {repel : Bool}
    (h : MovingSpace F H) (hs : OuterStrip repel H) :
    ∀ᶠ n in atTop, OuterStrip repel (F n) := by
  obtain ⟨l,r,hl,hlr,hr,hfl,hfr,hbox⟩ := hs
  have hx (x : ℝ) (hi : x∈Icc l r) : x∈Ioo (-1:ℝ) 1 ∧ x≠0 :=
    ⟨⟨(by norm_num : (-1:ℝ)< -1/5).trans_le (hl.trans hi.1),(hi.2.trans_lt hr).trans zero_lt_one⟩,(hi.2.trans_lt hr).ne⟩
  have hy (x : ℝ) (hi : x∈Icc l r) : H x∈Ioo (-1:ℝ) 1 ∧ H x≠0 :=
    ⟨⟨(by norm_num : (-1:ℝ)<0).trans (hbox x hi).1.1,(hbox x hi).1.2⟩,(hbox x hi).1.1.ne'⟩
  have ht (x : ℝ) (hi : x∈Icc l r) : Tendsto (fun n => F n (F n x)) atTop (𝓝 (H (H x))) :=
    (h _ (hy x hi).1 (hy x hi).2 id _ tendsto_id
      (h x (hx x hi).1 (hx x hi).2 id (fun _ => x) tendsto_id tendsto_const_nhds).1).1
  have hb : ∀ᶠ n in atTop, ∀ x∈Icc l r, F n x∈Ioo (0:ℝ) 1 ∧
      OuterSign repel (deriv (F n) (F n x)*deriv (F n) x) := by
    apply compact_eventual_test isCompact_Icc
    intro x hi ns xs hns hxs
    obtain ⟨hv,hd⟩ := h x (hx x hi).1 (hx x hi).2 ns xs hns (tendsto_nhdsWithin_iff.mp hxs).1
    have hd' := (h _ (hy x hi).1 (hy x hi).2 ns _ hns hv).2.mul hd
    obtain ⟨hp,hm⟩ := hbox x hi
    apply (hv.eventually (Ioo_mem_nhds hp.1 hp.2)).and
    cases repel
    · exact hd'.eventually (lt_mem_nhds hm)
    · exact hd'.eventually (gt_mem_nhds hm)
  filter_upwards [hb,(ht l (left_mem_Icc.mpr hlr.le)).eventually (lt_mem_nhds hfl),
    (ht r (right_mem_Icc.mpr hlr.le)).eventually (gt_mem_nhds hfr)] with n hn h1 h2
  exact ⟨l,r,hl,hlr,hr,h1,h2,hn⟩

#print axioms moving_space_of_cap
#print axioms MovingSpace.strip
end
end FeigenbaumTangency.LanfordFlipBox
