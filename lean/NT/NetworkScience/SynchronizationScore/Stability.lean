import NT.NetworkScience.SynchronizationScore.Evolution
import NT.NetworkScience.SynchronizationScore.Threshold
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Semicontinuity.Basic

namespace DCB
open Finset Set Filter
open scoped BigOperators Topology
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

private theorem interior_subinterval {t T s : ℝ} (ht : t≤T) (hs : s∈interior (Icc (0:ℝ) t)) :
    Icc (0:ℝ) T ∈ 𝓝 s := by
  apply mem_of_superset (mem_nhds_iff.mpr ⟨interior (Icc 0 t),interior_subset,isOpen_interior,hs⟩)
  exact Icc_subset_Icc_right ht

private theorem sum_const_on {T : ℝ} (hT : 0≤T) {g : ℝ→ℝ}
    (hg : ∀ t∈Icc (0:ℝ) T, HasDerivWithinAt g 0 (Icc 0 T) t) :
    ∀ t∈Icc (0:ℝ) T, g t=g 0 := by
  have hc : ContinuousOn g (Icc 0 T) := fun t ht => (hg t ht).continuousWithinAt
  have hd (t : ℝ) (ht : t∈interior (Icc (0:ℝ) T)) : HasDerivAt g 0 t :=
    (hg t (interior_subset ht)).hasDerivAt (interior_subinterval le_rfl ht)
  have hdiff : DifferentiableOn ℝ g (interior (Icc 0 T)) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  have h₁ := monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hc hdiff
    (fun t ht => by rw [(hd t ht).deriv])
  have h₂ := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hc hdiff
    (fun t ht => by rw [(hd t ht).deriv])
  intro t ht
  exact le_antisymm (h₂ ⟨le_rfl,hT⟩ ht ht.1) (h₁ ⟨le_rfl,hT⟩ ht ht.1)

private theorem energy_derivative {u : ℝ→V→ℝ} {q : V→ℝ} {p : V→ℝ} {S : Set ℝ}
    {t : ℝ} (hu : HasDerivWithinAt u q S t) :
    HasDerivWithinAt (fun s=>vertexSq (u s-p))
      (2*∑ v,(u t-p) v*q v) S t := by
  have h₁ (v : V) : HasDerivWithinAt (fun s=>u s v-p v) (q v) S t :=
    (hasDerivWithinAt_pi.mp hu v).sub_const (p v)
  have hh := HasDerivWithinAt.fun_sum (u:=univ) (fun v _ => (h₁ v).pow 2)
  unfold vertexSq
  convert hh using 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [Pi.sub_apply,Nat.reduceSubDiff,pow_one,Nat.cast_ofNat]
  ring

/-- A strict dissipativity estimate in the rotation quotient proves
exponential convergence of every solution starting sufficiently close. -/
theorem exponential_decay_of_work (p : V→ℝ) {δ r T : ℝ}
    (hδ : 0<δ) (hT : 0≤T) (F : (V→ℝ)→V→ℝ)
    (hzero : ∀ q, (∑ v,F q v)=0)
    (hwork : ∀ q, (∑ v,(q-p) v)=0 → vertexSq (q-p)≤r^2 →
        (∑ v,(q-p) v*F q v)≤ -δ*vertexSq (q-p))
    {u : ℝ→V→ℝ}
    (hu : ∀ t∈Icc (0:ℝ) T, HasDerivWithinAt u (F (u t)) (Icc 0 T) t)
    (hmean : ∑ v,(u 0-p) v=0) (hclose : vertexSq (u 0-p)<r^2) :
    ∀ t∈Icc (0:ℝ) T, vertexSq (u t-p)≤Real.exp (-(2*δ)*t)*
      vertexSq (u 0-p) := by
  let S := Icc (0:ℝ) T
  let c := 2*δ
  let H (t : ℝ) := vertexSq (u t-p)
  have hcp : 0<c := by dsimp [c]; positivity
  have hz (t : ℝ) (ht : t∈S) : ∑ v,(u t-p) v=0 := by
    rw [←hmean]
    apply sum_const_on hT _ t ht
    intro s hs
    have hder := HasDerivWithinAt.fun_sum (u:=univ)
      (fun v _ => (hasDerivWithinAt_pi.mp (hu s hs) v).sub_const (p v))
    have hh := hzero (u s)
    exact hh ▸ hder
  have hder (t : ℝ) (ht : t∈S) : HasDerivWithinAt H
      (2*∑ v,(u t-p) v*F (u t) v) S t :=
    energy_derivative (hu t ht)
  have hcont : ContinuousOn H S := fun t ht => (hder t ht).continuousWithinAt
  have integrate (t : ℝ) (ht : t∈S)
      (hin : ∀ s∈interior (Icc (0:ℝ) t), H s≤r^2) :
      H t≤Real.exp (-c*t)*H 0 := by
    let f (s : ℝ) := Real.exp (c*s)*H s
    have hfcont : ContinuousOn f (Icc 0 t) :=
      (by fun_prop : Continuous (fun s:ℝ => Real.exp (c*s))).continuousOn.mul
        (hcont.mono (Icc_subset_Icc_right ht.2))
    have hfd (s : ℝ) (hs : s∈interior (Icc (0:ℝ) t)) :
        HasDerivAt f (Real.exp (c*s)*(c*H s+
          2*∑ v,(u s-p) v*F (u s) v)) s := by
      have hS := Icc_subset_Icc_right ht.2 (interior_subset hs)
      have hs' := (hder s hS).hasDerivAt (interior_subinterval ht.2 hs)
      have he := ((hasDerivAt_id s).const_mul c).exp
      have hd := he.mul hs'
      convert hd using 1
      simp [id]
      ring
    have hanti : AntitoneOn f (Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hfcont
      · exact fun s hs => (hfd s hs).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hfd s hs).deriv]
        apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        have hS := Icc_subset_Icc_right ht.2 (interior_subset hs)
        have hw := hwork (u s) (hz s hS) (hin s hs)
        change (∑ v,(u s-p) v*F (u s) v)≤ -δ*H s at hw
        change (2*δ)*H s+2*(∑ v,(u s-p) v*F (u s) v)≤0
        nlinarith only [hw]
    have he := hanti ⟨le_rfl,ht.1⟩ ⟨ht.1,le_rfl⟩ ht.1
    change Real.exp (c*t)*H t≤Real.exp (c*0)*H 0 at he
    rw [mul_zero,Real.exp_zero,one_mul] at he
    have hh := mul_le_mul_of_nonneg_left he (Real.exp_pos (-c*t)).le
    rw [←mul_assoc,←Real.exp_add,show -c*t+c*t=0 by ring,Real.exp_zero,one_mul] at hh
    exact hh
  have hsafe (t : ℝ) (ht : t∈S) : H t<r^2 := by
    by_contra! hbad
    let A := S ∩ H ⁻¹' Ici (r^2)
    have hA : IsCompact A :=
      hcont.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc _
    obtain ⟨s,hs,hmin⟩ := hA.exists_isLeast (⟨t,ht,hbad⟩ : A.Nonempty)
    have hins (x : ℝ) (hr : x∈interior (Icc (0:ℝ) s)) : H x≤r^2 := by
      have hr' : x∈Ioo (0:ℝ) s := by rwa [interior_Icc] at hr
      have hrS : x∈S := ⟨hr'.1.le,hr'.2.le.trans hs.1.2⟩
      by_contra! hbig
      exact (not_le_of_gt hr'.2) (hmin ⟨hrS,hbig.le⟩)
    have hest := integrate s hs.1 hins
    have hexp : Real.exp (-c*s)≤1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcp.le) hs.1.1)
    have hle : H s≤H 0 := hest.trans (mul_le_of_le_one_left (vertexSq_nonneg _) hexp)
    exact (not_le_of_gt hclose) (hs.2.trans hle)
  intro t ht
  exact integrate t ht (fun s hs => (hsafe s (Icc_subset_Icc_right ht.2 (interior_subset hs))).le)

theorem witness_exponential_stability (h k : ℕ) :
    ∃ c : ℝ, 0<c ∧
      ∀ (p : Vertex h k→ℝ) (T : ℝ), 0≤T →
        (∑ v,(p-truePhase h k) v)=0 →
        vertexSq (p-truePhase h k)<margin^2 →
        (∃ u : ℝ→Vertex h k→ℝ, u 0=p ∧ Solves tail head (omega h k) T u) ∧
        (∀ u : ℝ→Vertex h k→ℝ, u 0=p → Solves tail head (omega h k) T u →
          ∀ t∈Icc 0 T, vertexSq (u t-truePhase h k)≤
            Real.exp (-c*t)*vertexSq (p-truePhase h k)) := by
  obtain ⟨m,hm,hco⟩ := network_coercivity h k
  refine ⟨2*Real.cos angleWindow*m,by exact mul_pos (mul_pos (by norm_num) window_cos_pos) hm,?_⟩
  intro p T hT hsum hclose
  refine ⟨exists_solution tail head (omega h k) p hT,?_⟩
  intro u h0 hu
  have hz q := field_zero_sum (tail : Arc h k→_) head (omega h k) q (zero_sum_divFlow _ _ _)
  have hw (q : Vertex h k→ℝ) (hs : (∑ v,(q-truePhase h k) v)=0)
      (hnear : vertexSq (q-truePhase h k)≤margin^2) :=
    local_work_bound (tail : Arc h k→_) head (truePhase h k) q m (hco _ hs)
      (fun e=>bounded_arc_phase h k (tail e) (head e)) hnear
  have hra : vertexSq (u 0-truePhase h k)<margin^2 := by rwa [h0]
  have hma : (∑ v,(u 0-truePhase h k) v)=0 := by rwa [h0]
  simpa only [h0,mul_assoc] using
    exponential_decay_of_work (truePhase h k) (mul_pos window_cos_pos hm) hT _ hz hw hu hma hra

#print axioms witness_exponential_stability

end
end DCB
