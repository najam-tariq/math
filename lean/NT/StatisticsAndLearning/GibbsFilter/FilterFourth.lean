import NT.StatisticsAndLearning.GibbsFilter.Fourth
import NT.StatisticsAndLearning.GibbsFilter.PathFilter

namespace ParticleGibbs
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1100000

theorem add_fourth_bound (a b : ℝ) : (a+b)^4≤8*(a^4+b^4) := by
  have h₁ : (a+b)^2≤2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  have h₂ := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
  nlinarith only [h₂,sq_nonneg (a^2-b^2)]

namespace Step
variable {A B M : Type*} [Fintype A] [Fintype B] [Fintype M]

theorem stage_fourth_le (S : Step A B M) {N : ℕ} (hN : 0<N) (x : Input N A)
    (hw : ∀ m, S.weight m≤1) {H : ℝ} (hH : 0≤H)
    (f : B → ℝ) (hf : ∀ z, |f z|≤H) :
    (S.sample hN x).mean (fun z => (S.estimate f z-empirical x (S.q f))^4) ≤ 48*(2*H)^4/(N:ℝ)^2 := by
  let m (y : Fin N → M) := S.massMean y
  let W (y : Fin N → M) := S.weighted y f
  let μ := empirical x (S.q f)
  let C := 3*(2*H)^4/(N:ℝ)^2
  have hC : 0≤C := by unfold C; positivity
  have hProp : (S.markLaw x).mean (fun y => (W y-μ)^4)≤C := by
    let g (_i : Fin N) (z : M) := S.weight z*f (S.next z)
    have he (y : Fin N → M) : W y-μ =
        average (fun i => g i (y i)-(S.proposal (x i)).mean (g i)) := by
      rw [average_sub]
      rfl
    simp_rw [he]
    exact centered_average_fourth_le hN (fun i => S.proposal (x i)) g hH
      (fun i z => by
        rw [show g i z = S.weight z*f (S.next z) by rfl,abs_mul,abs_of_pos (S.positive z)]
        have hh := mul_le_mul (hw z) (hf (S.next z)) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
        simpa using hh)
  have hRes (y : Fin N → M) :
      (S.copies hN y).mean (fun z => (S.estimate f (y,z)-W y)^4) ≤ C := by
    let r := S.resampling hN y
    let v (i : Fin N) := f (S.next (y i))
    have he : r.mean v=W y/m y := S.resampling_mean hN y f
    have hm : m y≠0 := (S.massMean_pos hN y).ne'
    let d (z : Fin N → Fin N) := average (fun i => v (z i)-r.mean v)
    have hB : (Law.pi (fun _ : Fin N => r)).mean (fun z => (d z)^4)≤C :=
      centered_average_fourth_le hN (fun _ : Fin N => r) (fun _ => v) hH
        (fun _ i => hf (S.next (y i)))
    have hP (z : Fin N → Fin N) :
        (S.estimate f (y,z)-W y)^4 = (m y)^4*(d z)^4 := by
      unfold d
      change (m y*average (fun i => v (z i))-W y)^4 = _
      rw [average_sub,average_const hN,he]
      field_simp [hm]
    have hh := (S.copies hN y).mean_congr hP
    rw [hh,Law.mean_mul]
    have hM : (m y)^4≤1 := by
      simpa using pow_le_pow_left₀ (S.massMean_pos hN y).le (S.massMean_le hN y hw) 4
    exact (mul_le_mul hM hB (Law.mean_nonneg _ fun _ => by positivity) (by norm_num)).trans_eq (by ring)
  rw [sample,Law.mean_joint]
  let P := S.markLaw x
  have hSum (y : Fin N → M) :
      (S.copies hN y).mean (fun z => (S.estimate f (y,z)-μ)^4) ≤
        8*(C+(W y-μ)^4) := by
    calc
      _ ≤ (S.copies hN y).mean (fun z => 8*((S.estimate f (y,z)-W y)^4+(W y-μ)^4)) := by
        apply Law.mono
        intro z
        have ht := add_fourth_bound (S.estimate f (y,z)-W y) (W y-μ)
        rw [sub_add_sub_cancel] at ht
        exact ht
      _ ≤ _ := by
        rw [Law.mean_mul,Law.mean_add,Law.mean_const]
        linarith only [hRes y]
  have hL := P.mono hSum
  rw [Law.mean_mul,Law.mean_add,Law.mean_const] at hL
  calc
    _ ≤ _ := hL
    _ ≤ 8*(C+C) := by linarith only [hProp]
    _ = _ := by unfold C; ring
end Step

universe u v
variable {X : ℕ → Type u} {M : ℕ → Type v} [∀ t,Fintype (X t)] [∀ t,Fintype (M t)]

namespace Scheme

def fourthCoef : ℕ → ℝ
  | 0 => 0
  | t+1 => 8*fourthCoef t+384

def err4 (S : Scheme X M) {N : ℕ} (hN : 0<N) (t : ℕ) (g : X t → ℝ) : ℝ :=
  (S.run hN t).mean (fun x => (S.estimateU t g x-S.gamma t g)^4)

theorem weightProduct_le_one (S : Scheme X M) (hu : S.hi≤1)
    {N : ℕ} (hN : 0<N) (t : ℕ) (x : Tape M N t) : S.weightProduct t x≤1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact (mul_le_mul (ih x.1) (((S.step t).massMean_le hN x.2.1 (S.high t)).trans hu)
      ((S.step t).massMean_pos hN x.2.1).le (by norm_num : (0:ℝ)≤1)).trans_eq (by norm_num)

theorem err4_le (S : Scheme X M) (hu : S.hi≤1) {N : ℕ} (hN : 0<N) (t : ℕ)
    (f : X t → ℝ) {H : ℝ} (hH : 0≤H) (hf : ∀ x, |f x|≤H) :
    S.err4 hN t f ≤ fourthCoef t*(2*H)^4/(N:ℝ)^2 := by
  induction t with
  | zero =>
    unfold err4 fourthCoef
    rw [run,Law.mean_point]
    change (1*average (fun _ : Fin N => f S.start)-f S.start)^4≤_
    rw [average_const hN,one_mul,sub_self]
    norm_num
  | succ t ih =>
    let q := (S.step t).q f
    have hq (x : X t) : |q x|≤H := by
      have hS (z : M t) : (S.step t).weight z≤1 := (S.high t z).trans hu
      refine ((S.step t).proposal x).abs_mean _ |>.trans ?_
      rw [←((S.step t).proposal x).mean_const H]
      apply Law.mono
      intro z
      rw [abs_mul,abs_of_pos ((S.step t).positive z)]
      exact mul_le_of_le_one_left ((abs_nonneg _)) (hS z) |>.trans (hf _)
    have hPrev := ih q hq
    unfold err4
    rw [run,Law.mean_joint]
    have hBound (x : Tape M N t) :
      ((S.step t).sample hN (S.particles t x)).mean
        (fun y => (S.estimateU (t+1) f (x,y)-S.gamma (t+1) f)^4) ≤
      8*((S.estimateU t q x-S.gamma t q)^4+48*(2*H)^4/(N:ℝ)^2) := by
      let W := S.weightProduct t x
      let m := empirical (S.particles t x) q
      let G := S.gamma t q
      let p := (S.step t).sample hN (S.particles t x)
      have he (y : Step.Draw N (M t)) :
          (S.estimateU (t+1) f (x,y)-S.gamma (t+1) f)^4 ≤
            8*((W*m-G)^4+W^4*((S.step t).estimate f y-m)^4) := by
        change ((W*(S.step t).massMean y.1)*empirical ((S.step t).out y) f-G)^4 ≤ _
        have h := add_fourth_bound (W*m-G) (W*((S.step t).estimate f y-m))
        unfold Step.estimate at h
        rw [show ∀ a b c d e : ℝ, a*b-c+a*(d*e-b)=a*d*e-c by intros; ring,mul_pow] at h
        exact h
      have hStep := p.mono he
      rw [Law.mean_mul,Law.mean_add,Law.mean_const,Law.mean_mul] at hStep
      refine hStep.trans ?_
      have hFour := (S.step t).stage_fourth_le hN (S.particles t x) (fun z => (S.high t z).trans hu)
        hH f hf
      have hW : W^4≤1 := by
        simpa using pow_le_pow_left₀ (S.weightProduct_pos hN t x).le (S.weightProduct_le_one hu hN t x) 4
      have hm := mul_le_mul hW hFour (p.mean_nonneg fun _ => by positivity) (by norm_num : (0:ℝ)≤1)
      change _ ≤ 8*((W*m-G)^4+48*(2*H)^4/(N:ℝ)^2)
      linarith only [hm]
    have hEstimate := (S.run hN t).mono hBound
    rw [Law.mean_mul,Law.mean_add,Law.mean_const] at hEstimate
    change _ ≤ 8*(S.err4 hN t q+48*(2*H)^4/(N:ℝ)^2) at hEstimate
    refine hEstimate.trans ?_
    rw [fourthCoef]
    calc
      _ ≤ 8*(fourthCoef t*(2*H)^4/(N:ℝ)^2+48*(2*H)^4/(N:ℝ)^2) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hPrev _) (by norm_num)
      _ = _ := by ring

#print axioms err4_le
end Scheme
end
end ParticleGibbs
