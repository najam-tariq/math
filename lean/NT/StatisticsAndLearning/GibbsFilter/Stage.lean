import NT.StatisticsAndLearning.GibbsFilter.Finite

namespace ParticleGibbs
open Finset
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 900000

namespace Law
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

def joint (p : Law A) (Q : A → Law B) : Law (A×B) where
  mass x := p.mass x.1*(Q x.1).mass x.2
  nonneg x := mul_nonneg (p.nonneg _) ((Q _).nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp only [←mul_sum,Law.total,mul_one,p.total]

theorem mean_joint (p : Law A) (Q : A → Law B) (f : A×B → ℝ) :
    (p.joint Q).mean f=p.mean (fun a => (Q a).mean (fun b => f (a,b))) := by
  unfold mean joint
  rw [Fintype.sum_prod_type]
  simp only [mul_sum,mul_assoc]

theorem mean_shift_sq (p : Law A) (f : A → ℝ) (c : ℝ) :
    p.mean (fun x => (f x-c)^2) = p.mean (fun x => (f x-p.mean f)^2)+(p.mean f-c)^2 := by
  rw [p.var_formula]
  simp_rw [sub_sq,mean_add,mean_sub,mean_const]
  have he : p.mean (fun x => 2*f x*c) = (2*c)*p.mean f := by
    have he : (fun x => 2*f x*c) = fun x => (2*c)*f x := by funext x; ring
    rw [he,Law.mean_mul]
  rw [he]
  ring
end Law

/-- One bootstrap step: each old particle proposes an independent weighted
mark; the next particles are independently resampled from the marked array. -/
structure Step (A B M : Type*) [Fintype M] where
  proposal : A → Law M
  next : M → B
  weight : M → ℝ
  positive : ∀ x, 0<weight x

namespace Step
variable {A B M : Type*} [Fintype A] [Fintype B] [Fintype M]

def q (S : Step A B M) (h : B → ℝ) (x : A) : ℝ :=
  (S.proposal x).mean (fun mark => S.weight mark*h (S.next mark))

abbrev Input (N : ℕ) (A : Type*) := Fin N → A
abbrev Draw (N : ℕ) (M : Type*) := (Fin N → M) × (Fin N → Fin N)

def massMean (S : Step A B M) {N : ℕ} (y : Fin N → M) : ℝ :=
  average (fun i => S.weight (y i))

def weighted (S : Step A B M) {N : ℕ} (y : Fin N → M) (h : B → ℝ) : ℝ :=
  average (fun i => S.weight (y i)*h (S.next (y i)))

theorem massMean_pos (S : Step A B M) {N : ℕ} (hN : 0<N) (y : Fin N → M) :
    0<S.massMean y := by
  unfold massMean average
  exact div_pos (sum_pos (fun i _ => S.positive (y i)) ⟨⟨0,hN⟩,mem_univ _⟩)
    (by exact_mod_cast hN)

def resampling (S : Step A B M) {N : ℕ} (hN : 0<N) (y : Fin N → M) : Law (Fin N) where
  mass i := S.weight (y i)/(∑ j, S.weight (y j))
  nonneg i := div_nonneg (S.positive _).le (sum_nonneg fun j _ => (S.positive _).le)
  total := by
    rw [←sum_div]
    exact div_self (sum_pos (fun j _ => S.positive (y j)) ⟨⟨0,hN⟩,mem_univ _⟩).ne'

def markLaw (S : Step A B M) {N : ℕ} (x : Input N A) : Law (Fin N → M) :=
  Law.pi (fun i => S.proposal (x i))

def copies (S : Step A B M) {N : ℕ} (hN : 0<N) (y : Fin N → M) : Law (Fin N → Fin N) :=
  Law.pi (fun _ : Fin N => S.resampling hN y)

def sample (S : Step A B M) {N : ℕ} (hN : 0<N) (x : Input N A) : Law (Draw N M) :=
  (S.markLaw x).joint (S.copies hN)

def out (S : Step A B M) {N : ℕ} (z : Draw N M) : Input N B := fun i => S.next (z.1 (z.2 i))

def estimate (S : Step A B M) {N : ℕ} (h : B → ℝ) (z : Draw N M) : ℝ :=
  S.massMean z.1 * empirical (S.out z) h

theorem resampling_mean (S : Step A B M) {N : ℕ} (hN : 0<N) (y : Fin N → M) (h : B → ℝ) :
    (S.resampling hN y).mean (fun i => h (S.next (y i))) =
      S.weighted y h/S.massMean y := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  unfold resampling Law.mean weighted massMean average
  simp_rw [div_mul_eq_mul_div]
  rw [←sum_div]
  have hs : (∑ j, S.weight (y j))≠0 :=
    (sum_pos (fun j _ => S.positive (y j)) ⟨⟨0,hN⟩,mem_univ _⟩).ne'
  field_simp [hn,hs]

theorem mean_copies (S : Step A B M) {N : ℕ} (hN : 0<N) (y : Fin N → M) (h : B → ℝ) :
    (S.copies hN y).mean (fun w => S.estimate h (y,w))=S.weighted y h := by
  change ((Law.pi fun _ : Fin N => S.resampling hN y).mean fun w =>
    S.massMean y * average (fun i => h (S.next (y (w i))))) = _
  rw [Law.mean_mul,mean_average (fun _ : Fin N => S.resampling hN y)
    (fun _ i => h (S.next (y i))),average_const hN,resampling_mean]
  field_simp [(S.massMean_pos hN y).ne']

theorem mean_weighted (S : Step A B M) {N : ℕ} (x : Input N A) (h : B → ℝ) :
    (S.markLaw x).mean (fun y => S.weighted y h)=empirical x (S.q h) :=
  mean_average (fun i => S.proposal (x i)) (fun _ m => S.weight m*h (S.next m))

theorem mean_estimate (S : Step A B M) {N : ℕ} (hN : 0<N) (x : Input N A) (h : B → ℝ) :
    (S.sample hN x).mean (S.estimate h)=empirical x (S.q h) := by
  rw [sample,Law.mean_joint]
  simp_rw [mean_copies S hN]
  exact S.mean_weighted x h

theorem var_copies (S : Step A B M) {N : ℕ} (hN : 0<N) (y : Fin N → M) (h : B → ℝ) :
    (S.copies hN y).mean (fun w => (S.estimate h (y,w)-S.weighted y h)^2) =
      (S.massMean y*S.weighted y (fun a => (h a)^2)-(S.weighted y h)^2)/(N:ℝ) := by
  let v (i : Fin N) := h (S.next (y i))
  let r := S.resampling hN y
  let m := S.massMean y
  let W := S.weighted y h
  let W₂ := S.weighted y (fun a => (h a)^2)
  have hm : m≠0 := (S.massMean_pos hN y).ne'
  have he : r.mean v=W/m := S.resampling_mean hN y h
  have he₂ : r.mean (fun i => (v i)^2)=W₂/m := S.resampling_mean hN y (fun a => (h a)^2)
  have hCenter (w : Fin N → Fin N) :
      (S.estimate h (y,w)-W)^2 =
        m^2*(average (fun i : Fin N => v (w i)-r.mean v))^2 := by
    change (m*average (fun i : Fin N => v (w i))-W)^2=_
    rw [average_sub,average_const hN,he]
    field_simp [hm]
  have heC := (S.copies hN y).mean_congr hCenter
  rw [heC]
  rw [Law.mean_mul]
  unfold copies
  rw [show S.resampling hN y=r by rfl,mean_center_sq (fun _ : Fin N => r) (fun _ => v),
    average_const hN,he,he₂]
  change m^2*((W₂/m-(W/m)^2)/(N:ℝ))=(m*W₂-W^2)/(N:ℝ)
  have hmul : m^2*(W₂/m-(W/m)^2)=m*W₂-W^2 := by field_simp [hm]
  rw [←mul_div_assoc,hmul]

def qVariance (S : Step A B M) (h : B → ℝ) (x : A) : ℝ :=
  (S.proposal x).mean (fun y => (S.weight y*h (S.next y))^2)-(S.q h x)^2

def resVariance (S : Step A B M) {N : ℕ} (h : B → ℝ) (y : Fin N → M) : ℝ :=
  S.massMean y*S.weighted y (fun a => (h a)^2)-(S.weighted y h)^2

theorem variance_stage (S : Step A B M) {N : ℕ} (hN : 0<N) (x : Input N A) (h : B → ℝ) :
    (S.sample hN x).mean (fun z => (S.estimate h z-empirical x (S.q h))^2) =
      (empirical x (S.qVariance h)+(S.markLaw x).mean (S.resVariance h))/(N:ℝ) := by
  rw [sample,Law.mean_joint]
  have he (y : Fin N → M) :
      (S.copies hN y).mean (fun w => (S.estimate h (y,w)-empirical x (S.q h))^2) =
        S.resVariance h y/(N:ℝ)+(S.weighted y h-empirical x (S.q h))^2 := by
    rw [Law.mean_shift_sq,mean_copies,var_copies]
    rfl
  simp_rw [he,Law.mean_add,Law.mean_div]
  have hs :
      (S.markLaw x).mean (fun y => (S.weighted y h-empirical x (S.q h))^2) =
      empirical x (S.qVariance h)/(N:ℝ) := by
    unfold markLaw
    have hf (y : Fin N → M) :
      S.weighted y h-empirical x (S.q h) =
        average (fun i => S.weight (y i)*h (S.next (y i)) -
          (S.proposal (x i)).mean (fun m => S.weight m*h (S.next m))) := by
      rw [average_sub]
      rfl
    simp_rw [hf]
    exact mean_center_sq (fun i => S.proposal (x i)) (fun _ m => S.weight m*h (S.next m))
  rw [hs,add_div,add_comm]

theorem massMean_le (S : Step A B M) {N : ℕ} (hN : 0<N) (y : Fin N → M) {u : ℝ}
    (hu : ∀ m, S.weight m≤u) : S.massMean y≤u := by
  rw [←average_const hN u]
  exact average_mono fun i => hu _

theorem massMean_ge (S : Step A B M) {N : ℕ} (hN : 0<N) (y : Fin N → M) {l : ℝ}
    (hl : ∀ m, l≤S.weight m) : l≤S.massMean y := by
  rw [←average_const hN l]
  exact average_mono fun i => hl _

theorem qVariance_le (S : Step A B M) {u H : ℝ} (hu : ∀ m, S.weight m≤u)
    (hH : 0≤H) (h : B → ℝ) (hh : ∀ x, |h x|≤H) (a : A) : S.qVariance h a≤u^2*H^2 := by
  apply (sub_le_self _ (sq_nonneg _)).trans
  rw [←(S.proposal a).mean_const (u^2*H^2)]
  apply Law.mono
  intro m
  have h₀ := mul_le_mul (hu m) (hh (S.next m)) (abs_nonneg _) ((S.positive m).le.trans (hu m))
  have hE : |S.weight m*h (S.next m)|≤u*H := by
    rwa [abs_mul,abs_of_pos (S.positive _)]
  have hp := pow_le_pow_left₀ (abs_nonneg _) hE 2
  simpa only [sq_abs,mul_pow] using hp

theorem resVariance_le (S : Step A B M) {u H : ℝ} {N : ℕ} (hN : 0<N) (y : Fin N → M)
    (hu : ∀ m, S.weight m≤u) (h : B → ℝ) (hh : ∀ x, |h x|≤H) : S.resVariance h y≤u^2*H^2 := by
  have hu0 : 0≤u := (S.positive (y ⟨0,hN⟩)).le.trans (hu _)
  have hW : S.weighted y (fun x => (h x)^2)≤u*H^2 := by
    rw [←average_const hN (u*H^2)]
    apply average_mono
    intro i
    have hp := pow_le_pow_left₀ (abs_nonneg _) (hh (S.next (y i))) 2
    rw [sq_abs] at hp
    exact mul_le_mul (hu _) hp (sq_nonneg _) hu0
  have hW0 : 0 ≤ S.weighted y (fun x => (h x)^2) :=
    average_nonneg fun i => mul_nonneg (S.positive _).le (sq_nonneg _)
  unfold resVariance
  apply (sub_le_self _ (sq_nonneg _)).trans
  exact (mul_le_mul (S.massMean_le hN y hu) hW hW0 hu0).trans_eq (by ring)

theorem stage_second_le (S : Step A B M) {N : ℕ} (hN : 0<N) (x : Input N A)
    {u H : ℝ} (hu : ∀ m, S.weight m≤u) (hH : 0≤H) (h : B → ℝ) (hh : ∀ x, |h x|≤H) :
    (S.sample hN x).mean (fun z => (S.estimate h z-empirical x (S.q h))^2) ≤
      2*u^2*H^2/(N:ℝ) := by
  rw [S.variance_stage hN x h]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hA : empirical x (S.qVariance h)≤u^2*H^2 := by
    rw [← average_const hN (u^2*H^2)]
    exact average_mono fun i => S.qVariance_le hu hH h hh (x i)
  have hB : (S.markLaw x).mean (S.resVariance h)≤u^2*H^2 := by
    rw [← (S.markLaw x).mean_const (u^2*H^2)]
    exact (S.markLaw x).mono fun y => S.resVariance_le hN y hu h hh
  nlinarith only [hA,hB]

#print axioms variance_stage
end Step
end
end ParticleGibbs
