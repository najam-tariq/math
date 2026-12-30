import NT.StatisticsAndLearning.GibbsFilter.Stage

namespace ParticleGibbs
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 950000

theorem average_center_cross {A : Type*} [Fintype A] {N : ℕ} (p : Fin N → Law A)
    (f g : Fin N → A → ℝ) :
    (Law.pi p).mean (fun x =>
      average (fun i => f i (x i)-(p i).mean (f i))*
      average (fun i => g i (x i)-(p i).mean (g i))) =
    average (fun i =>
      (p i).mean (fun a => f i a*g i a)-(p i).mean (f i)*(p i).mean (g i))/(N:ℝ) := by
  let f₀ (i : Fin N) (a : A) := f i a-(p i).mean (f i)
  let g₀ (i : Fin N) (a : A) := g i a-(p i).mean (g i)
  change (Law.pi p).mean (fun x => average (fun i => f₀ i (x i))*average (fun i => g₀ i (x i))) = _
  have hC (x : Fin N → A) :
      average (fun i => f₀ i (x i))*average (fun i => g₀ i (x i)) =
        (∑ i, ∑ j, f₀ i (x i)*g₀ j (x j))/(N:ℝ)^2 := by
    unfold average
    rw [div_mul_div_comm,pow_two,sum_mul]
    simp_rw [mul_sum]
  simp_rw [hC,Law.mean_div,Law.mean_sum]
  have hD (i : Fin N) : (p i).mean (fun a => f₀ i a*g₀ i a) =
      (p i).mean (fun a => f i a*g i a)-(p i).mean (f i)*(p i).mean (g i) := by
    let P := p i
    let a := P.mean (f i)
    let b := P.mean (g i)
    have he (x : A) : f₀ i x*g₀ i x = f i x*g i x-b*f i x-a*g i x+a*b := by
      unfold f₀ g₀ a b P
      ring
    change P.mean (fun a => f₀ i a*g₀ i a)=_
    rw [P.mean_congr he]
    simp only [Law.mean_sub,Law.mean_add,Law.mean_mul,Law.mean_const]
    change P.mean (fun a => f i a*g i a)-b*a-a*b+a*b = P.mean (fun a => f i a*g i a)-a*b
    ring
  have h₁ (i : Fin N) : (p i).mean (f₀ i)=0 := by unfold f₀; rw [Law.mean_sub,Law.mean_const,sub_self]
  have h₂ (i : Fin N) : (p i).mean (g₀ i)=0 := by unfold g₀; rw [Law.mean_sub,Law.mean_const,sub_self]
  have hh (i : Fin N) : ∑ j, (Law.pi p).mean (fun a => f₀ i (a i)*g₀ j (a j)) =
      (p i).mean (fun a => f i a*g i a)-(p i).mean (f i)*(p i).mean (g i) := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact (Law.mean_coord p i (fun a => f₀ i a*g₀ i a)).trans (hD i)
    · intro j _ hij
      rw [Law.mean_two p (Ne.symm hij),h₁,h₂,zero_mul]
  simp_rw [hh]
  unfold average
  rw [div_div,pow_two]

theorem average_product_mean {A : Type*} [Fintype A] {N : ℕ} (hN : 0<N)
    (p : Fin N → Law A) (f g : Fin N → A → ℝ) :
    (Law.pi p).mean (fun x => average (fun i => f i (x i))*average (fun i => g i (x i))) =
    average (fun i => (p i).mean (f i))*average (fun i => (p i).mean (g i)) +
      average (fun i =>
      (p i).mean (fun a => f i a*g i a)-(p i).mean (f i)*(p i).mean (g i))/(N:ℝ) := by
  let P := Law.pi p
  let F (x : Fin N → A) := average (fun i => f i (x i))
  let G (x : Fin N → A) := average (fun i => g i (x i))
  let a := average (fun i => (p i).mean (f i))
  let b := average (fun i => (p i).mean (g i))
  have hf : P.mean F=a := mean_average p f
  have hg : P.mean G=b := mean_average p g
  have he (x : Fin N → A) : (F x-a)*(G x-b)=F x*G x-b*F x-a*G x+a*b := by ring
  have hh := average_center_cross p f g
  have heF (x : Fin N → A) : average (fun i => f i (x i)-(p i).mean (f i))=F x-a := by
    rw [average_sub]
  have heG (x : Fin N → A) : average (fun i => g i (x i)-(p i).mean (g i))=G x-b := by
    rw [average_sub]
  rw [P.mean_congr (fun x => congrArg₂ (·*·) (heF x) (heG x))] at hh
  change P.mean (fun x => (F x-a)*(G x-b)) = _ at hh
  rw [P.mean_congr he] at hh
  simp_rw [Law.mean_add,Law.mean_sub,Law.mean_mul,Law.mean_const,hf,hg] at hh
  change P.mean (fun x => F x*G x)=_
  linarith only [hh]

namespace Step
variable {A B M : Type*} [Fintype A] [Fintype B] [Fintype M]

def qCov (S : Step A B M) (f g : B → ℝ) (x : A) : ℝ :=
  (S.proposal x).mean (fun y => (S.weight y*f (S.next y))*(S.weight y*g (S.next y))) -
    S.q f x*S.q g x

theorem mark_product (S : Step A B M) {N : ℕ} (hN : 0<N) (x : Input N A) (f g : B → ℝ) :
    (S.markLaw x).mean (fun y => S.weighted y f*S.weighted y g) =
      empirical x (S.q f)*empirical x (S.q g)+empirical x (S.qCov f g)/(N:ℝ) :=
  average_product_mean hN (fun i => S.proposal (x i))
    (fun _ y => S.weight y*f (S.next y)) (fun _ y => S.weight y*g (S.next y))

def corr (S : Step A B M) (h : B → ℝ) (x : A) : ℝ :=
  S.qCov (fun _ => 1) (fun z => (h z)^2) x-S.qCov h h x

theorem mean_resVariance (S : Step A B M) {N : ℕ} (hN : 0<N) (x : Input N A) (h : B → ℝ) :
    (S.markLaw x).mean (S.resVariance h) =
      empirical x (S.q (fun _ => 1))*empirical x (S.q (fun a => (h a)^2))-
      (empirical x (S.q h))^2+empirical x (S.corr h)/(N:ℝ) := by
  have H (y : Fin N → M) : S.massMean y = S.weighted y (fun _ => 1) := by
    simp [massMean,weighted]
  unfold resVariance
  simp_rw [H,pow_two]
  rw [Law.mean_sub,S.mark_product hN,S.mark_product hN]
  have he : empirical x (S.corr h)=
      empirical x (S.qCov (fun _ => 1) (fun a => (h a)^2))-empirical x (S.qCov h h) := by
    unfold empirical corr
    rw [average_sub]
  rw [he]
  ring

#print axioms mean_resVariance
end Step
end
end ParticleGibbs
