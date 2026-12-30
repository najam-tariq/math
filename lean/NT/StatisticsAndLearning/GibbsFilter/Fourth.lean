import NT.StatisticsAndLearning.GibbsFilter.Stage

namespace ParticleGibbs
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

namespace Law
variable {A B : Type*} [Fintype A] [Fintype B]

theorem mean_joint_mul (p : Law A) (q : Law B) (f : A → ℝ) (g : B → ℝ) :
    (p.joint (fun _ => q)).mean (fun z => f z.1*g z.2)=p.mean f*q.mean g := by
  rw [mean_joint]
  simp only [mean_mul]
  have he : (fun a => f a*q.mean g)=(fun a => q.mean g*f a) := by funext x; ring
  rw [he,mean_mul,mul_comm]

theorem pi_split {N : ℕ} (p : Fin (N+1) → Law A) (g : (Fin (N+1) → A) → ℝ) :
    (Law.pi p).mean g =
      ((p 0).joint (fun _ => Law.pi (fun i : Fin N => p i.succ))).mean
        (fun z => g (Fin.cons z.1 z.2)) := by
  unfold mean joint pi
  let e := Fin.consEquiv (fun _ : Fin (N+1) => A)
  rw [←e.sum_comp]
  apply sum_congr rfl
  intro z _
  change ((∏ i : Fin (N+1), (p i).mass ((Fin.cons (α := fun _ : Fin (N+1) => A) z.1 z.2) i)) * g (Fin.cons z.1 z.2)) = _
  rw [Fin.prod_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]

theorem mean_plus_fourth (p : Law A) (q : Law B) (f : A → ℝ) (g : B → ℝ)
    (hf : p.mean f=0) (hg : q.mean g=0) :
    (p.joint (fun _ => q)).mean (fun x => (f x.1+g x.2)^4) =
      p.mean (fun a => (f a)^4)+q.mean (fun b => (g b)^4)+
        6*p.mean (fun a => (f a)^2)*q.mean (fun b => (g b)^2) := by
  let P := p.joint (fun _ => q)
  have hPoint (z : A×B) :
      (f z.1+g z.2)^4 =
        (f z.1)^4 + 4*((f z.1)^3*g z.2) +
          6*((f z.1)^2*(g z.2)^2)+4*(f z.1*(g z.2)^3)+(g z.2)^4 := by ring
  have h₁ : P.mean (fun z => (f z.1)^4)=p.mean (fun a => (f a)^4) := by
    rw [mean_joint]
    simp
  have h₂ : P.mean (fun z => (g z.2)^4)=q.mean (fun b => (g b)^4) := by
    rw [mean_joint]
    simp
  change P.mean (fun x => (f x.1+g x.2)^4) = _
  rw [P.mean_congr hPoint]
  simp_rw [mean_add,mean_mul,h₁,h₂]
  unfold P
  rw [mean_joint_mul p q (fun x => (f x)^3) g,mean_joint_mul p q f (fun x => (g x)^3),
    mean_joint_mul p q (fun a => (f a)^2) (fun b => (g b)^2),hf,hg]
  ring
end Law

theorem independent_sum_mean {A : Type*} [Fintype A] {N : ℕ} (p : Fin N → Law A)
    (f : Fin N → A → ℝ) :
    (Law.pi p).mean (fun x => ∑ i, f i (x i)) = ∑ i, (p i).mean (f i) := by
  rw [Law.mean_sum]
  apply sum_congr rfl
  intro i _
  exact Law.mean_coord p i (f i)

theorem centered_sum_second {A : Type*} [Fintype A] {N : ℕ} (p : Fin N → Law A)
    (f : Fin N → A → ℝ) (hc : ∀ i, (p i).mean (f i)=0) :
    (Law.pi p).mean (fun x => (∑ i, f i (x i))^2) = ∑ i, (p i).mean (fun a => (f i a)^2) := by
  have hE (x : Fin N → A) :
      (∑ i, f i (x i))^2=∑ i,∑ j,f i (x i)*f j (x j) := by
    rw [pow_two,sum_mul]
    exact sum_congr rfl (fun i _ => mul_sum _ _ _)
  simp_rw [hE,Law.mean_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · exact Law.mean_coord p i (fun x => f i x*f i x) |>.trans (by simp only [pow_two])
  · intro j _ hij
    rw [Law.mean_two p (Ne.symm hij),hc,zero_mul]

theorem independent_sum_fourth_le {A : Type*} [Fintype A] {N : ℕ} (p : Fin N → Law A)
    (f : Fin N → A → ℝ) (hc : ∀ i, (p i).mean (f i)=0) {H : ℝ}
    (hH : 0≤H) (hb : ∀ i x, |f i x|≤H) :
    (Law.pi p).mean (fun x => (∑ i, f i (x i))^4)≤3*(N:ℝ)^2*H^4 := by
  induction N with
  | zero => simp
  | succ n ih =>
    let q := Law.pi (fun i : Fin n => p i.succ)
    let g (x : Fin n → A) := ∑ i : Fin n, f i.succ (x i)
    let a := p 0
    let v := f 0
    have ha : a.mean v=0 := hc 0
    have hg : q.mean g=0 := by
      unfold q g
      rw [independent_sum_mean]
      simp [hc]
    have hsplit : (Law.pi p).mean (fun x => (∑ i, f i (x i))^4) =
        (a.joint (fun _ => q)).mean (fun z => (v z.1+g z.2)^4) := by
      rw [Law.pi_split]
      conv_lhs =>
        arg 2
        intro z
        rw [Fin.sum_univ_succ,Fin.cons_zero]
        simp only [Fin.cons_succ]
    rw [hsplit,Law.mean_plus_fourth a q v g ha hg]
    have hTail : q.mean (fun x => (g x)^4)≤3*(n:ℝ)^2*H^4 :=
      ih (fun i => p i.succ) (fun i => f i.succ) (fun i => hc i.succ) (fun i => hb i.succ)
    have hTail2 : q.mean (fun x => (g x)^2)≤(n:ℝ)*H^2 := by
      unfold q g
      rw [centered_sum_second (fun i : Fin n => p i.succ) (fun i => f i.succ) (fun i => hc i.succ)]
      calc
        _ ≤ ∑ _j : Fin n,H^2 := by
          apply sum_le_sum
          intro j _
          rw [←(p j.succ).mean_const (H^2)]
          apply Law.mono
          intro x
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb j.succ x) 2
        _ = _ := by simp
    have hHead2 : a.mean (fun x => (v x)^2)≤H^2 := by
      rw [←a.mean_const (H^2)]
      apply Law.mono
      intro x
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb 0 x) 2
    have hHead4 : a.mean (fun x => (v x)^4)≤H^4 := by
      rw [←a.mean_const (H^4)]
      apply Law.mono
      intro x
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hb 0 x) 4
      rw [show |f 0 x|^4 = (f 0 x)^4 by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,pow_mul,sq_abs]] at hh
      exact hh
    have hMix := mul_le_mul hHead2 hTail2 (q.mean_nonneg fun _ => sq_nonneg _) (sq_nonneg H)
    rw [Nat.cast_succ]
    nlinarith only [hTail,hHead4,hMix,show 0≤H^4 by positivity]

theorem centered_average_fourth_le {A : Type*} [Fintype A] {N : ℕ} (hN : 0<N)
    (p : Fin N → Law A) (f : Fin N → A → ℝ) {H : ℝ}
    (hH : 0≤H) (hb : ∀ i x, |f i x|≤H) :
    (Law.pi p).mean (fun x => (average (fun i => f i (x i)-(p i).mean (f i)))^4) ≤
      3*(2*H)^4/(N:ℝ)^2 := by
  let g (i : Fin N) (x : A) := f i x-(p i).mean (f i)
  have hc (i : Fin N) : (p i).mean (g i)=0 := by rw [show g i=fun x => f i x-(p i).mean (f i) by rfl,Law.mean_sub,Law.mean_const,sub_self]
  have hB (i : Fin N) (x : A) : |g i x|≤2*H := by
    have hMean := ((p i).abs_mean (f i)).trans ((p i).mono (hb i))
    rw [Law.mean_const] at hMean
    exact (abs_sub _ _).trans (by linarith [hb i x])
  have h := independent_sum_fourth_le p g hc (by positivity : 0≤2*H) hB
  have hp : 0<(N:ℝ) := by exact_mod_cast hN
  change (Law.pi p).mean (fun x => (average (fun i => g i (x i)))^4)≤_
  simp only [average,div_pow,Law.mean_div]
  apply (div_le_iff₀ (pow_pos hp 4)).2
  refine h.trans_eq ?_
  field_simp [hp.ne']

#print axioms centered_average_fourth_le
end
end ParticleGibbs
