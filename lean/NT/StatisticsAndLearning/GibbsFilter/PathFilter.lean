import NT.StatisticsAndLearning.GibbsFilter.Stage

namespace ParticleGibbs
open Finset Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 900000

universe u v
variable {X : ℕ → Type u} {M : ℕ → Type v} [∀ t,Fintype (X t)] [∀ t,Fintype (M t)]

structure Scheme (X : ℕ → Type u) (M : ℕ → Type v) [∀ t,Fintype (M t)] where
  start : X 0
  step : ∀ t, Step (X t) (X (t+1)) (M t)
  lo : ℝ
  hi : ℝ
  lo_pos : 0<lo
  low : ∀ t z, lo≤(step t).weight z
  high : ∀ t z, (step t).weight z≤hi

namespace Scheme

abbrev Tape (M : ℕ → Type v) (N : ℕ) : ℕ → Type v
  | 0 => PUnit
  | t+1 => Tape M N t × Step.Draw N (M t)

instance tapeFinite (N : ℕ) (t : ℕ) : Fintype (Tape M N t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ t ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Tape M N t × Step.Draw N (M t)))

def particles (S : Scheme X M) {N : ℕ} : (t : ℕ) → Tape M N t → Step.Input N (X t)
  | 0, _ => fun _ => S.start
  | t+1, z => (S.step t).out z.2

def weightProduct (S : Scheme X M) {N : ℕ} : (t : ℕ) → Tape M N t → ℝ
  | 0, _ => 1
  | t+1, z => S.weightProduct t z.1 * (S.step t).massMean z.2.1

def run (S : Scheme X M) {N : ℕ} (hN : 0<N) : (t : ℕ) → Law (Tape M N t)
  | 0 => Law.point PUnit.unit
  | t+1 => (S.run hN t).joint (fun x => (S.step t).sample hN (S.particles t x))

def estimateU (S : Scheme X M) {N : ℕ} (t : ℕ) (h : X t → ℝ) (x : Tape M N t) : ℝ :=
  S.weightProduct t x * empirical (S.particles t x) h

theorem weightProduct_pos (S : Scheme X M) {N : ℕ} (hN : 0<N) (t : ℕ) (x : Tape M N t) :
    0<S.weightProduct t x := by
  induction t with
  | zero => exact zero_lt_one
  | succ t ih => exact mul_pos (ih x.1) ((S.step t).massMean_pos hN x.2.1)

def gamma (S : Scheme X M) : (t : ℕ) → (X t → ℝ) → ℝ
  | 0, h => h S.start
  | t+1, h => S.gamma t ((S.step t).q h)

def evidence (S : Scheme X M) (t : ℕ) : ℝ := S.gamma t (fun _ => 1)

theorem q_mono {A B M' : Type*} [Fintype M'] (S : Step A B M') {f g : B → ℝ} (h : ∀ x, f x≤g x) (x : A) :
    S.q f x≤S.q g x :=
  (S.proposal x).mono (fun y => mul_le_mul_of_nonneg_left (h _) (S.positive y).le)

theorem gamma_mono (S : Scheme X M) (t : ℕ) {f g : X t → ℝ} (h : ∀ x, f x≤g x) :
    S.gamma t f≤S.gamma t g := by
  induction t with
  | zero => exact h _
  | succ t ih => exact ih (fun x => q_mono (S.step t) h x)

theorem q_mul {A B M' : Type*} [Fintype M'] (S : Step A B M') (c : ℝ) (h : B → ℝ) (x : A) :
    S.q (fun y => c*h y) x=c*S.q h x := by
  have he : (fun y => S.weight y*(c*h (S.next y))) = fun y => c*(S.weight y*h (S.next y)) := by
    funext y; ring
  unfold Step.q
  rw [he,Law.mean_mul]

theorem gamma_mul (S : Scheme X M) (t : ℕ) (c : ℝ) (h : X t → ℝ) :
    S.gamma t (fun y => c*h y)=c*S.gamma t h := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change S.gamma t ((S.step t).q (fun y => c*h y)) = c*S.gamma t ((S.step t).q h)
    have he := funext (q_mul (S.step t) c h)
    rw [he,ih]

theorem evidence_step (S : Scheme X M) (t : ℕ) :
    S.lo*S.evidence t≤S.evidence (t+1) := by
  have h := S.gamma_mono t (f := fun _ => S.lo) (g := (S.step t).q (fun _ => 1)) (by
    intro x
    unfold Step.q
    rw [← (S.step t |>.proposal x).mean_const S.lo]
    apply Law.mono
    intro y
    simpa using S.low t y)
  rw [show (fun _ : X t => S.lo)=(fun _ : X t => S.lo*1) by simp,S.gamma_mul] at h
  exact h

theorem evidence_pos (S : Scheme X M) (t : ℕ) : 0 < S.evidence t := by
  induction t with
  | zero => exact zero_lt_one
  | succ t ih => exact (mul_pos S.lo_pos ih).trans_le (S.evidence_step t)

theorem mean_U (S : Scheme X M) {N : ℕ} (hN : 0<N) (t : ℕ) (g : X t → ℝ) :
    (S.run hN t).mean (S.estimateU t g)=S.gamma t g := by
  induction t with
  | zero =>
    rw [run,Law.mean_point]
    change 1*average (fun _ : Fin N => g S.start)=g S.start
    rw [average_const hN,one_mul]
  | succ t ih =>
    rw [run,Law.mean_joint]
    have he (x : Tape M N t) (z : Step.Draw N (M t)) :
        S.estimateU (t+1) g (x,z) = S.weightProduct t x*(S.step t).estimate g z := by
      change (S.weightProduct t x*(S.step t).massMean z.1) *
        empirical ((S.step t).out z) g = S.weightProduct t x *
          ((S.step t).massMean z.1*empirical ((S.step t).out z) g)
      ring
    simp_rw [he,Law.mean_mul,Step.mean_estimate]
    exact ih ((S.step t).q g)

def errU (S : Scheme X M) {N : ℕ} (hN : 0<N) (t : ℕ) (g : X t → ℝ) : ℝ :=
  (S.run hN t).mean (fun x => (S.estimateU t g x-S.gamma t g)^2)

def normer (S : Scheme X M) (t : ℕ) : X t → ℝ := fun _ => (S.evidence t)⁻¹

def scaleMoment (S : Scheme X M) {N : ℕ} (hN : 0<N) (t : ℕ) : ℝ :=
  (S.run hN t).mean (fun x => (S.weightProduct t x / S.evidence t)^2)

theorem normer_exact (S : Scheme X M) (t : ℕ) : S.gamma t (S.normer t)=1 := by
  unfold normer
  rw [show (fun _ : X t => (S.evidence t)⁻¹)=(fun _ : X t => (S.evidence t)⁻¹*1) by simp,
    gamma_mul]
  change (S.evidence t)⁻¹*S.evidence t=1
  exact inv_mul_cancel₀ (S.evidence_pos t).ne'

theorem normer_sample (S : Scheme X M) {N : ℕ} (hN : 0<N) (t : ℕ) (x : Tape M N t) :
    S.estimateU t (S.normer t) x=S.weightProduct t x / S.evidence t := by
  unfold estimateU empirical normer
  rw [average_const hN,div_eq_mul_inv]

theorem scaleMoment_eq (S : Scheme X M) {N : ℕ} (hN : 0<N) (t : ℕ) :
    S.scaleMoment hN t=1+S.errU hN t (S.normer t) := by
  unfold scaleMoment errU
  simp_rw [←S.normer_sample hN,←S.normer_exact t]
  rw [←S.mean_U hN,Law.var_formula]
  rw [S.mean_U hN,S.normer_exact]
  ring

theorem errU_zero (S : Scheme X M) {N : ℕ} (hN : 0<N) (g : X 0 → ℝ) : S.errU hN 0 g=0 := by
  unfold errU
  rw [run,Law.mean_point]
  change (1*average (fun _ : Fin N => g S.start)-g S.start)^2=0
  rw [average_const hN,one_mul,sub_self,zero_pow (by norm_num : (2:ℕ)≠0)]

theorem errU_step (S : Scheme X M) {N : ℕ} (hN : 0<N) (t : ℕ) (g : X (t+1) → ℝ) :
    S.errU hN (t+1) g = S.errU hN t ((S.step t).q g) +
      (S.run hN t).mean (fun x => (S.weightProduct t x)^2*
        (((S.step t).sample hN (S.particles t x)).mean (fun z =>
          ((S.step t).estimate g z-empirical (S.particles t x) ((S.step t).q g))^2))) := by
  unfold errU
  rw [run,Law.mean_joint]
  have he (x : Tape M N t) :
      ((S.step t).sample hN (S.particles t x)).mean
        (fun z => (S.estimateU (t+1) g (x,z)-S.gamma (t+1) g)^2) =
      (S.estimateU t ((S.step t).q g) x-S.gamma t ((S.step t).q g))^2+
      (S.weightProduct t x)^2*
        (((S.step t).sample hN (S.particles t x)).mean (fun z =>
          ((S.step t).estimate g z-empirical (S.particles t x) ((S.step t).q g))^2)) := by
    let p := (S.step t).sample hN (S.particles t x)
    let W := S.weightProduct t x
    let m := empirical (S.particles t x) ((S.step t).q g)
    let G := S.gamma t ((S.step t).q g)
    let a := (S.step t).estimate g (N := N)
    have e0 (z : Step.Draw N (M t)) : S.estimateU (t+1) g (x,z)=W*a z := by
      unfold estimateU weightProduct particles W a Step.estimate
      ring
    simp_rw [e0]
    change p.mean (fun z => (W*a z-G)^2) = (W*m-G)^2+W^2*p.mean (fun z => (a z-m)^2)
    have he := p.mean_shift_sq (fun z => W*a z) G
    rw [p.mean_mul,Step.mean_estimate] at he
    have hfac (z : Step.Draw N (M t)) : (W*a z-W*m)^2 = W^2*(a z-m)^2 := by ring
    change p.mean (fun z => (W*a z-G)^2) = p.mean (fun z => (W*a z-W*m)^2)+(W*m-G)^2 at he
    rw [p.mean_congr hfac,p.mean_mul] at he
    exact he.trans (add_comm _ _)
  have hE := (S.run hN t).mean_congr he
  rw [hE,Law.mean_add]

def Controlled (S : Scheme X M) (B : ℝ) : (t : ℕ) → (X t → ℝ) → Prop
  | 0, _ => True
  | t+1, g => (∀ x, |g x|≤B/S.evidence (t+1)) ∧
              S.Controlled B t ((S.step t).q g)

def penalty (S : Scheme X M) (B : ℝ) : ℝ := 2*B^2*(S.hi/S.lo)^2

theorem penalty_nonneg (S : Scheme X M) (B : ℝ) : 0 ≤ S.penalty B := by unfold penalty; positivity

theorem errU_step_le (S : Scheme X M) {N : ℕ} (hN : 0<N) (t : ℕ) {B : ℝ}
    (hB : 0≤B) (g : X (t+1) → ℝ) (hg : ∀ x, |g x|≤B/S.evidence (t+1)) :
    S.errU hN (t+1) g ≤ S.errU hN t ((S.step t).q g)+ S.penalty B/(N:ℝ)*S.scaleMoment hN t := by
  rw [errU_step,scaleMoment,←Law.mean_mul]
  apply add_le_add_right
  apply Law.mono
  intro x
  let W := S.weightProduct t x
  let Z := S.evidence t
  let Z' := S.evidence (t+1)
  have hZ : 0<Z := S.evidence_pos t
  have hZ' : 0<Z' := S.evidence_pos (t+1)
  have h1 := (S.step t).stage_second_le hN (S.particles t x) (S.high t)
    (div_nonneg hB hZ'.le) g hg
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg W)).trans ?_
  have hl := S.lo_pos
  have hb := S.evidence_step t
  have hc : Z/Z'≤1/S.lo := by
    rw [div_le_div_iff₀ hZ' hl,one_mul]
    simpa [mul_comm] using hb
  have hW : 0≤W := (S.weightProduct_pos hN t x).le
  have hnR : 0≤(N:ℝ) := Nat.cast_nonneg _
  have he : W/Z'≤(W/Z)/S.lo := by
    calc
      _ = (W/Z)*(Z/Z') := by field_simp [hZ.ne']
      _ ≤ (W/Z)*(1/S.lo) := mul_le_mul_of_nonneg_left hc (div_nonneg hW hZ.le)
      _ = _ := by ring
  have hh := pow_le_pow_left₀ (div_nonneg hW hZ'.le) he 2
  calc
    _ = (2*S.hi^2*B^2/(N:ℝ))*(W/Z')^2 := by ring
    _ ≤ (2*S.hi^2*B^2/(N:ℝ))*((W/Z)/S.lo)^2 :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by unfold penalty; ring

theorem uniform_second (S : Scheme X M) {N : ℕ} (hN : 0<N) {B : ℝ} (hB : 0≤B)
    (hC : ∀ t, S.Controlled B t (S.normer t)) (t : ℕ) :
    ∀ (g : X t → ℝ), S.Controlled B t g →
      S.errU hN t g ≤ (1+S.penalty B/(N:ℝ))^t-1 := by
  induction t with
  | zero =>
    intro g _
    rw [errU_zero]
    norm_num
  | succ t ih =>
    intro g hg
    obtain ⟨hg,hr⟩ := hg
    have hV := ih ((S.step t).q g) hr
    have hA := ih (S.normer t) (hC t)
    have hM : S.scaleMoment hN t ≤ (1+S.penalty B/(N:ℝ))^t := by
      rw [scaleMoment_eq]
      linarith only [hA]
    have hx := S.errU_step_le hN t hB g hg
    have hh := mul_le_mul_of_nonneg_left hM (show 0≤S.penalty B/(N:ℝ) from div_nonneg (S.penalty_nonneg B) (Nat.cast_nonneg _))
    rw [pow_succ]
    linarith only [hV,hx,hh]

#print axioms errU_step
#print axioms uniform_second
end Scheme
end
end ParticleGibbs
