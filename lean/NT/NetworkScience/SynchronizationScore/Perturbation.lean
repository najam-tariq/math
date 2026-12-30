import NT.NetworkScience.SynchronizationScore.Stability
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace DCB
open Finset Set Filter
open scoped BigOperators Topology
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

def weightedField (ta he : E→V) (ω : V→ℝ) (a : E→ℝ) (p : V→ℝ) : V→ℝ :=
  ω-divFlow ta he (fun e=>a e*Real.sin (drop ta he p e))

theorem sum_weightedField (ta he : E→V) (ω : V→ℝ) (a : E→ℝ) (p : V→ℝ)
    (h : ∑ v,ω v=0) : (∑ v,weightedField ta he ω a p v)=0 := by
  simp [weightedField,Pi.sub_apply,Finset.sum_sub_distrib,h,zero_sum_divFlow]

def potentialEnergy (ta he : E→V) (ω : V→ℝ) (a : E→ℝ) (p : V→ℝ) : ℝ :=
  (∑ e,a e*(1-Real.cos (drop ta he p e)))-(∑ v,p v*ω v)

theorem energy_cont (ta he : E→V) :
    Continuous (fun x : ((V→ℝ)×(E→ℝ))×(V→ℝ)=>potentialEnergy ta he x.1.1 x.1.2 x.2) := by
  unfold potentialEnergy drop
  fun_prop

private theorem directional_derivative (ta he : E→V) (ω : V→ℝ) (a : E→ℝ)
    (p z : V→ℝ) (t : ℝ) :
    HasDerivAt (fun s=>potentialEnergy ta he ω a (p+s•z))
      (-(∑ v,z v*weightedField ta he ω a (p+t•z) v)) t := by
  have hd (e : E) :
      HasDerivAt (fun s:ℝ=>drop ta he (p+s•z) e) (drop ta he z e) t := by
    unfold drop
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have h (v : V) := ((hasDerivAt_id t).mul_const (z v)).const_add (p v)
    simpa [id] using (h (ta e)).sub (h (he e))
  have hf (e : E) :
      HasDerivAt (fun s : ℝ=>a e*(1-Real.cos (drop ta he (p+s•z) e)))
        ((a e*Real.sin (drop ta he (p+t•z) e))*drop ta he z e) t := by
    have hc := ((hd e).cos.neg.const_add 1).const_mul (a e)
    convert hc using 1
    ring
  have hv (v : V) :
      HasDerivAt (fun s : ℝ => (p+s•z) v*ω v) (z v*ω v) t := by
    simpa [id,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using
      (((hasDerivAt_id t).mul_const (z v)).const_add (p v)).mul_const (ω v)
  have hh := (HasDerivAt.fun_sum (u:=univ) (fun e _=>hf e)).sub
    (HasDerivAt.fun_sum (u:=univ) (fun v _=>hv v))
  unfold potentialEnergy
  convert hh using 1
  rw [←incidence_pairing]
  simp [weightedField,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem centered_ball_compact (p : V→ℝ) (r : ℝ) (hr : 0≤r) :
    IsCompact {q : V→ℝ | (∑ v,(q-p) v)=0 ∧ vertexSq (q-p)≤r^2} := by
  let S : Set (V→ℝ) := {q | (∑ v,(q-p) v)=0 ∧ vertexSq (q-p)≤r^2}
  let C : Set (V→ℝ) := Set.pi Set.univ fun i=>Icc (p i-r) (p i+r)
  have hsum : Continuous (fun q:V→ℝ=>∑ v,(q-p) v) := by fun_prop
  have hsq : Continuous (fun q:V→ℝ=>vertexSq (q-p)) := by unfold vertexSq; fun_prop
  have hS : IsClosed S := (isClosed_eq hsum continuous_const).inter (isClosed_le hsq continuous_const)
  refine (isCompact_univ_pi fun i=>isCompact_Icc (a:=p i-r) (b:=p i+r)).of_isClosed_subset hS ?_
  intro q hq i _
  have hqi := abs_le.mp (point_bound_of_vertexSq (q-p) hr hq.2 i)
  change p i-r≤q i ∧ q i≤p i+r
  simp only [Pi.sub_apply] at hqi
  exact ⟨by linarith only [hqi.1],by linarith only [hqi.2]⟩

private theorem base_energy_gap (ta he : E→V) (p : V→ℝ) {m : ℝ}
    (hc : ∀ z : V→ℝ,(∑ v,z v)=0 → m*vertexSq z≤edgeSq ta he z)
    (hp : ∀ e,|drop ta he p e|≤Real.pi/3)
    (z : V→ℝ) (hz : ∑ v,z v=0) (hnear : vertexSq z≤margin^2) :
    let ω := divFlow ta he (fun e=>Real.sin (drop ta he p e))
    potentialEnergy ta he ω (fun _=>1) (p+z) ≥
      potentialEnergy ta he ω (fun _=>1) p + (Real.cos angleWindow*m/2)*vertexSq z := by
  dsimp only
  let ω := divFlow ta he (fun e=>Real.sin (drop ta he p e))
  let G (s : ℝ) := potentialEnergy ta he ω (fun _=>1) (p+s•z)-
    (Real.cos angleWindow*m/2)*vertexSq z*s^2
  have hg (s : ℝ) : HasDerivAt G
      (-(∑ v,z v*field ta he ω (p+s•z) v)-Real.cos angleWindow*m*vertexSq z*s) s := by
    have h₁ := directional_derivative ta he ω (fun _=>1) p z s
    have h₂ := (((hasDerivAt_id s).pow 2).const_mul ((Real.cos angleWindow*m/2)*vertexSq z))
    have heq (q : V→ℝ) : weightedField ta he ω (fun _=>1) q=field ta he ω q := by
      simp [weightedField,field]
    rw [heq] at h₁
    convert h₁.sub h₂ using 1
    simp [id]
    ring
  have hmono : MonotoneOn G (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s _=>(hg s).continuousAt.continuousWithinAt)
      (fun s _=>(hg s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hg s).deriv]
    have hs' : s∈Ioo (0:ℝ) 1 := by rwa [interior_Icc] at hs
    have hsub : p+s•z-p=s•z := by abel
    have hsum : ∑ v,(p+s•z-p) v=0 := by
      rw [hsub]
      simp [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum,hz]
    have hv : vertexSq (p+s•z-p)≤margin^2 := by
      rw [hsub,vertexSq_smul]
      have hh : s^2≤1 := pow_le_one₀ hs'.1.le hs'.2.le
      exact (mul_le_of_le_one_left (vertexSq_nonneg z) hh).trans hnear
    have hw := local_work_bound ta he p (p+s•z) m (hc _ hsum) hp hv
    rw [hsub,vertexSq_smul] at hw
    have hw' : s*(∑ v,z v*field ta he ω (p+s•z) v) ≤
        s*(-(Real.cos angleWindow*m)*vertexSq z*s) := by
      rw [Finset.mul_sum]
      calc _ = ∑ v,(s•z) v*field ta he ω (p+s•z) v := by
             apply sum_congr rfl
             intro i _
             simp [Pi.smul_apply,mul_assoc]
           _ ≤ _ := hw.trans (by apply le_of_eq; ring)
    have hwork := (mul_le_mul_iff_right₀ hs'.1).mp hw'
    linarith only [hwork]
  have hh := hmono (show (0:ℝ)∈Set.Icc (0:ℝ) 1 by simp) (show (1:ℝ)∈Set.Icc (0:ℝ) 1 by simp) (by norm_num)
  simp [G] at hh
  linarith only [hh]

theorem perturbation_equilibrium (ta he : E→V) (p : V→ℝ) (m r : ℝ)
    (hm : 0<m) (hr : 0<r) (hrm : r≤margin)
    (hc : ∀ z : V→ℝ,(∑ v,z v)=0 → m*vertexSq z≤edgeSq ta he z)
    (hp : ∀ e,|drop ta he p e|≤Real.pi/3) :
    let ω := divFlow ta he (fun e=>Real.sin (drop ta he p e))
    ∀ᶠ x : (V→ℝ)×(E→ℝ) in 𝓝 (ω,fun _=>1),
      (∑ v,x.1 v)=0 →
      ∃ q : V→ℝ, (∑ v,(q-p) v)=0 ∧ vertexSq (q-p)<r^2 ∧
        weightedField ta he x.1 x.2 q=0 := by
  let ω := divFlow ta he (fun e=>Real.sin (drop ta he p e))
  let S : Set (V→ℝ) := {q | (∑ v,(q-p) v)=0 ∧ vertexSq (q-p)≤r^2}
  let C : Set (V→ℝ) := {q | (∑ v,(q-p) v)=0 ∧ vertexSq (q-p)=r^2}
  have hS : IsCompact S := centered_ball_compact p r hr.le
  have hsq : Continuous (fun q:V→ℝ=>vertexSq (q-p)) := by unfold vertexSq; fun_prop
  have hC : IsCompact C := by
    have hh := hS.inter_right (isClosed_eq hsq (continuous_const : Continuous fun _ : V→ℝ=>r^2))
    convert hh using 1
    ext q
    change ((∑ v,(q-p) v)=0 ∧ vertexSq (q-p)=r^2) ↔
      ((∑ v,(q-p) v)=0 ∧ vertexSq (q-p)≤r^2) ∧ vertexSq (q-p)=r^2
    exact ⟨fun h=>⟨⟨h.1,h.2.le⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
  have hpS : p∈S := by simpa [S,vertexSq] using sq_nonneg r
  have hboundary (q : V→ℝ) (hq : q∈C) :
      potentialEnergy ta he ω (fun _=>1) p<potentialEnergy ta he ω (fun _=>1) q := by
    have hq' := hq.2.le.trans (pow_le_pow_left₀ hr.le hrm 2)
    have hb := base_energy_gap ta he p hc hp (q-p) hq.1 hq'
    rw [show p+(q-p)=q by abel] at hb
    have hrq : vertexSq (q-p)=r^2 := hq.2
    rw [hrq] at hb
    have hpos : 0<(Real.cos angleWindow*m/2)*r^2 := by
      exact mul_pos (div_pos (mul_pos window_cos_pos hm) (by norm_num)) (sq_pos_of_pos hr)
    linarith only [hb,hpos]
  have hE : Continuous (fun x : ((V→ℝ)×(E→ℝ))×(V→ℝ)=>
      potentialEnergy ta he x.1.1 x.1.2 p) :=
    (energy_cont ta he).comp (continuous_fst.prodMk continuous_const)
  have hnear := hC.eventually_forall_of_forall_eventually
    (x₀ := ((ω,(fun _=>1)) : (V→ℝ)×(E→ℝ)))
    (P:=fun (x : (V→ℝ)×(E→ℝ)) q=>potentialEnergy ta he x.1 x.2 p<potentialEnergy ta he x.1 x.2 q)
    (fun q hq=>(hE.continuousAt.eventually_lt (energy_cont ta he).continuousAt (hboundary q hq)))
  filter_upwards [hnear] with x hx hsum
  have hxE : Continuous (potentialEnergy ta he x.1 x.2) :=
    (energy_cont ta he).comp (continuous_const.prodMk continuous_id)
  obtain ⟨q,hq,hmin⟩ := hS.exists_isMinOn ⟨p,hpS⟩ hxE.continuousOn
  have hqi : vertexSq (q-p)<r^2 := by
    refine lt_of_le_of_ne hq.2 (fun h => ?_)
    exact (not_lt_of_ge (hmin hpS)) (hx q ⟨hq.1,h⟩)
  let f := weightedField ta he x.1 x.2 q
  let ψ (t : ℝ) := potentialEnergy ta he x.1 x.2 (q+t•f)
  have hf0 : ∑ v,f v=0 := sum_weightedField ta he _ _ _ hsum
  have hpath (t : ℝ) : (∑ v,(q+t•f-p) v)=0 := by
    rw [show q+t•f-p=(q-p)+t•f by abel]
    simp only [Pi.add_apply,Finset.sum_add_distrib,Pi.smul_apply,smul_eq_mul,←Finset.mul_sum]
    rw [hq.1,hf0,mul_zero,add_zero]
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, vertexSq (q+t•f-p)<r^2 := by
    have hh : Continuous (fun t : ℝ=>vertexSq (q+t•f-p)) := by unfold vertexSq; fun_prop
    exact hh.continuousAt.eventually_lt continuousAt_const (by simpa using hqi)
  have hloc : IsLocalMin ψ 0 := by
    filter_upwards [hsmall] with t ht
    exact (by simpa [ψ] using hmin (show q+t•f∈S from ⟨hpath t,ht.le⟩))
  have hd := directional_derivative ta he x.1 x.2 q f 0
  have hder := hloc.deriv_eq_zero
  change deriv ψ 0=0 at hder
  rw [hd.deriv] at hder
  have hh : vertexSq f=0 := by
    simpa [f,vertexSq,pow_two] using hder
  have hzero : f=0 := by
    by_contra h
    exact (vertexSq_pos h).ne' hh
  exact ⟨q,hq.1,hqi,hzero⟩

#print axioms perturbation_equilibrium

end
end DCB
