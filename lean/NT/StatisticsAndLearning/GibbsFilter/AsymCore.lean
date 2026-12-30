import NT.StatisticsAndLearning.GibbsFilter.FilterFourth
import NT.StatisticsAndLearning.GibbsFilter.Covariance

namespace ParticleGibbs
open Finset Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1300000

universe u v
variable {X : ℕ → Type u} {M : ℕ → Type v} [∀ t,Fintype (X t)] [∀ t,Fintype (M t)]

namespace Scheme

theorem abs_q_le (S : Scheme X M) (hu : S.hi ≤ 1) (t : ℕ) {f : X (t+1) → ℝ}
    {H : ℝ} (hf : ∀ x, |f x| ≤ H) (x : X t) : |(S.step t).q f x| ≤ H := by
  unfold Step.q
  refine (((S.step t).proposal x).abs_mean _).trans ?_
  rw [←((S.step t).proposal x).mean_const H]
  apply Law.mono
  intro y
  rw [abs_mul,abs_of_pos ((S.step t).positive y)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((S.high t y).trans hu)).trans (hf _)

theorem errU_coarse (S : Scheme X M) (hu : S.hi ≤ 1) {N : ℕ} (hN : 0<N) (t : ℕ)
    (f : X t → ℝ) {H : ℝ} (hH : 0 ≤ H) (hb : ∀ x, |f x| ≤ H) :
    S.errU hN t f ≤ (2*(t:ℝ)*H^2)/(N:ℝ) := by
  induction t with
  | zero => rw [errU_zero]; simp
  | succ t ih =>
    rw [errU_step]
    let g := (S.step t).q f
    have hOld := ih g (S.abs_q_le hu t hb)
    have hNew (x : Tape M N t) :
        (S.weightProduct t x)^2 * (((S.step t).sample hN (S.particles t x)).mean
          (fun z => ((S.step t).estimate f z-empirical (S.particles t x) g)^2)) ≤ 2*H^2/(N:ℝ) := by
      have hw : (S.weightProduct t x)^2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (S.weightProduct_pos hN t x).le (S.weightProduct_le_one hu hN t x) 2
      let p := (S.step t).sample hN (S.particles t x)
      let q (z : Step.Draw N (M t)) := ((S.step t).estimate f z-empirical (S.particles t x) g)^2
      have h0 : 0 ≤ p.mean q := p.mean_nonneg (fun _ => sq_nonneg _)
      have hb' := (S.step t).stage_second_le hN (S.particles t x) (fun y => (S.high t y).trans hu)
        hH f hb
      change (S.weightProduct t x)^2 * p.mean q ≤ _
      exact (mul_le_of_le_one_left h0 hw).trans (by simpa [p,q,g] using hb')
    have hE := (S.run hN t).mono hNew
    rw [Law.mean_const] at hE
    rw [Nat.cast_succ]
    have H : 2*((t:ℝ)+1)*H^2/(N:ℝ) = 2*(t:ℝ)*H^2/(N:ℝ)+2*H^2/(N:ℝ) := by ring
    rw [H]
    exact add_le_add hOld hE

def supBound {A : Type*} [Fintype A] (f : A → ℝ) : ℝ := ∑ x, |f x|

theorem supBound_nonneg {A : Type*} [Fintype A] (f : A → ℝ) : 0 ≤ supBound f :=
  sum_nonneg fun _ _ => abs_nonneg _
theorem abs_le_supBound {A : Type*} [Fintype A] (f : A → ℝ) (x : A) : |f x| ≤ supBound f := by
  change |f x| ≤ ∑ y, |f y|
  exact single_le_sum (f := fun y : A => |f y|) (fun _ _ => abs_nonneg _) (mem_univ _)

def gram (S : Scheme X M) {N : ℕ} (hN : 0<N) (t : ℕ) (f g : X t → ℝ) : ℝ :=
  (S.run hN t).mean (fun x => S.estimateU t f x*S.estimateU t g x)

theorem gram_dist_bound (S : Scheme X M) {N : ℕ} (hN : 0<N) (t : ℕ) (f g : X t → ℝ) :
    |S.gram hN t f g-S.gamma t f*S.gamma t g|  ≤  (S.errU hN t f+S.errU hN t g)/2 := by
  let P := S.run hN t
  let U := S.estimateU (N := N) t f
  let V := S.estimateU (N := N) t g
  let a := S.gamma t f
  let b := S.gamma t g
  have hU : P.mean U = a := S.mean_U hN t f
  have hV : P.mean V = b := S.mean_U hN t g
  have hL : P.mean (fun x => (U x-a)*(V x-b))=S.gram hN t f g-a*b := by
    have hp (x : Tape M N t) : (U x-a)*(V x-b)=U x*V x-b*U x-a*V x+a*b := by ring
    simp_rw [hp,Law.mean_add,Law.mean_sub,Law.mean_mul,Law.mean_const,hU,hV]
    change P.mean (fun x => U x*V x)-b*a-a*b+a*b=P.mean (fun x => U x*V x)-a*b
    ring
  rw [←hL]
  refine (P.abs_mean _).trans ?_
  have hPoint (x : Tape M N t) :
      |(U x-a)*(V x-b)| ≤ ((U x-a)^2+(V x-b)^2)/2 := by
    rw [abs_mul]
    have hx := sq_nonneg (|U x-a|-|V x-b|)
    rw [sub_sq,sq_abs,sq_abs] at hx
    linarith only [hx]
  have hh := P.mono hPoint
  rw [Law.mean_div,Law.mean_add] at hh
  exact hh

theorem scalar_over_n_tendsto (c : ℝ) :
    Tendsto (fun n : ℕ => c/((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  simpa only [div_eq_mul_inv,mul_zero] using h.const_mul c

theorem gram_tendsto (S : Scheme X M) (hu : S.hi ≤ 1) (t : ℕ) (f g : X t → ℝ) :
    Tendsto (fun n : ℕ => S.gram (N := n+1) (Nat.succ_pos n) t f g)
      atTop (𝓝 (S.gamma t f*S.gamma t g)) := by
  let C := (t:ℝ)*((supBound f)^2+(supBound g)^2)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg))
    ?_ (scalar_over_n_tendsto C)
  refine Eventually.of_forall ?_
  intro n
  have h₁ := S.errU_coarse hu (Nat.succ_pos n) t f (supBound_nonneg f) (abs_le_supBound f)
  have h₂ := S.errU_coarse hu (Nat.succ_pos n) t g (supBound_nonneg g) (abs_le_supBound g)
  rw [Real.dist_eq]
  refine (S.gram_dist_bound (Nat.succ_pos n) t f g).trans ?_
  calc
    _  ≤  (((2*(t:ℝ)*(supBound f)^2)/((n+1:ℕ):ℝ))+
        ((2*(t:ℝ)*(supBound g)^2)/((n+1:ℕ):ℝ)))/2 :=
      div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num)
    _ = _ := by unfold C; ring

def varianceCoefficient (S : Scheme X M) : (t : ℕ) → (X t → ℝ) → ℝ
  | 0, _ => 0
  | t+1, g =>
    let P := S.step t
    S.varianceCoefficient t (P.q g) + S.evidence t*S.gamma t (P.qVariance g) +
      S.gamma t (P.q (fun _ => 1))*S.gamma t (P.q (fun x => (g x)^2)) -
      (S.gamma t (P.q g))^2

theorem errU_scaled_step (S : Scheme X M) {N : ℕ} (hN : 0<N) (t : ℕ) (f : X (t+1) → ℝ) :
    (N:ℝ)*S.errU hN (t+1) f =
      (N:ℝ)*S.errU hN t ((S.step t).q f) +
      S.gram hN t (fun _ => 1) ((S.step t).qVariance f) +
      S.gram hN t ((S.step t).q (fun _ => 1)) ((S.step t).q (fun a => (f a)^2)) -
      S.gram hN t ((S.step t).q f) ((S.step t).q f) +
      S.gram hN t (fun _ => 1) ((S.step t).corr f)/(N:ℝ) := by
  let P := S.step t
  let D := S.run hN t
  let U (g : X t → ℝ) := S.estimateU (N := N) t g
  let q := P.q f
  let q₀ := P.q (fun _ => 1)
  let q₂ := P.q (fun a => (f a)^2)
  let v := P.qVariance f
  let c := P.corr f
  have hN0 : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  rw [errU_step]
  have he (x : Tape M N t) :
      S.weightProduct t x ^ 2 * ((S.step t).sample hN (S.particles t x)).mean
        (fun y => ((S.step t).estimate f y-empirical (S.particles t x) q)^2) =
      (U (fun _ => 1) x*U v x+U q₀ x*U q₂ x-U q x*U q x+
        U (fun _ => 1) x*U c x/(N:ℝ))/(N:ℝ) := by
    dsimp only [P,q,q₀,q₂,v,c]
    rw [(S.step t).variance_stage hN,(S.step t).mean_resVariance hN]
    unfold U estimateU
    have hE : empirical (S.particles t x) (fun _ => (1:ℝ))=1 := average_const hN 1
    rw [hE]
    ring
  rw [D.mean_congr he]
  simp only [Law.mean_div,Law.mean_add,Law.mean_sub]
  change (N:ℝ)*
    (S.errU hN t q+(S.gram hN t (fun _ => 1) v+S.gram hN t q₀ q₂-S.gram hN t q q+
       S.gram hN t (fun _ => 1) c/(N:ℝ))/(N:ℝ))=_
  field_simp [hN0]
  dsimp [P,q,q₀,q₂,v,c]
  ring

theorem scaled_second_tendsto (S : Scheme X M) (hu : S.hi ≤ 1) (t : ℕ) (f : X t → ℝ) :
    Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*S.errU (N := n+1) (Nat.succ_pos n) t f)
      atTop (𝓝 (S.varianceCoefficient t f)) := by
  induction t with
  | zero =>
    simpa only [errU_zero,mul_zero,varianceCoefficient] using (tendsto_const_nhds (x := (0:ℝ)))
  | succ t ih =>
    simp_rw [errU_scaled_step]
    let P := S.step t
    let q := P.q f
    have h₁ := ih q
    have h₂ := S.gram_tendsto hu t (fun _ => 1) (P.qVariance f)
    have h₃ := S.gram_tendsto hu t (P.q (fun _ => 1)) (P.q (fun a => (f a)^2))
    have h₄ := S.gram_tendsto hu t q q
    have h₅ := (S.gram_tendsto hu t (fun _ => 1) (P.corr f)).mul (scalar_over_n_tendsto 1)
    have h := (((h₁.add h₂).add h₃).sub h₄).add h₅
    simpa only [P,q,varianceCoefficient,evidence,pow_two,mul_zero,add_zero,one_div,←div_eq_mul_inv] using h

#print axioms scaled_second_tendsto
end Scheme
end
end ParticleGibbs
