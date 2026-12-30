import Mathlib

namespace ParticleGibbs
open Finset
open scoped BigOperators Topology
noncomputable section

/-- A probability mass function on a finite sample space. -/
structure Law (A : Type*) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace Law
variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]

def mean (p : Law A) (f : A → ℝ) : ℝ := ∑ a, p.mass a * f a

theorem mean_congr (p : Law A) {f g : A → ℝ} (e : ∀ a, f a=g a) :
    p.mean f=p.mean g := by simp only [mean,e]

@[simp] theorem mean_const (p : Law A) (c : ℝ) : p.mean (fun _ => c)=c := by
  rw [mean,←sum_mul,p.total,one_mul]

theorem mean_add (p : Law A) (f g : A → ℝ) :
    p.mean (fun a => f a+g a)=p.mean f+p.mean g := by simp [mean,mul_add,sum_add_distrib]

theorem mean_sub (p : Law A) (f g : A → ℝ) :
    p.mean (fun a => f a-g a)=p.mean f-p.mean g := by simp [mean,mul_sub,sum_sub_distrib]

theorem mean_mul (p : Law A) (c : ℝ) (f : A → ℝ) :
    p.mean (fun a => c*f a)=c*p.mean f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem mean_div (p : Law A) (c : ℝ) (f : A → ℝ) :
    p.mean (fun a => f a/c)=p.mean f/c := by
  simpa [div_eq_mul_inv,mul_comm] using p.mean_mul c⁻¹ f

theorem mean_sum (p : Law A) (s : Finset I) (f : I → A → ℝ) :
    p.mean (fun a => ∑ i ∈ s, f i a)=∑ i ∈ s, p.mean (f i) := by
  unfold mean
  simp only [mul_sum]
  rw [sum_comm]

theorem mono (p : Law A) {f g : A → ℝ} (h : ∀ a, f a≤g a) : p.mean f≤p.mean g := by
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (p.nonneg a)

theorem mean_nonneg (p : Law A) {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ p.mean f :=
  sum_nonneg fun a _ => mul_nonneg (p.nonneg a) (h a)

theorem abs_mean (p : Law A) (f : A → ℝ) :
    |p.mean f|≤p.mean (fun a => |f a|) := by
  calc
    _ ≤ ∑ a, |p.mass a*f a| := abs_sum_le_sum_abs _ _
    _ = _ := by simp [mean,abs_mul,abs_of_nonneg (p.nonneg _)]

theorem var_formula (p : Law A) (f : A → ℝ) :
    p.mean (fun a => (f a-p.mean f)^2)=p.mean (fun a => (f a)^2)-(p.mean f)^2 := by
  simp_rw [sub_sq,mean_add,mean_sub,mean_const]
  have h := p.mean_mul (2*p.mean f) f
  have he : p.mean (fun a => 2*f a*p.mean f) = (2*p.mean f)*p.mean f := by
    have he : (fun a => 2*f a*p.mean f) = fun a => (2*p.mean f)*f a := by
      funext x; ring
    rw [he]
    exact h
  rw [he]
  ring

theorem mean_sq_le (p : Law A) (f : A → ℝ) :
    (p.mean f)^2 ≤ p.mean (fun a => (f a)^2) := by
  rw [←sub_nonneg,←p.var_formula]
  exact p.mean_nonneg fun _ => sq_nonneg _

def point (x : A) : Law A := by
  classical
  exact ⟨fun a => if a=x then 1 else 0,fun a => by by_cases h : a=x <;> simp [h],by simp⟩

@[simp] theorem mean_point (x : A) (f : A → ℝ) : (point x).mean f=f x := by
  classical
  unfold mean point
  simp [ite_mul]

def bind (p : Law A) (Q : A → Law B) : Law B where
  mass b := ∑ a, p.mass a * (Q a).mass b
  nonneg b := sum_nonneg fun a _ => mul_nonneg (p.nonneg a) ((Q a).nonneg b)
  total := by
    rw [sum_comm]
    simp only [←mul_sum,Law.total,mul_one,p.total]

theorem mean_bind (p : Law A) (Q : A → Law B) (f : B → ℝ) :
    (p.bind Q).mean f=p.mean (fun a => (Q a).mean f) := by
  unfold mean bind
  simp only [sum_mul, mul_sum,mul_assoc]
  exact sum_comm

def map (p : Law A) (f : A → B) : Law B := p.bind (fun a => point (f a))
@[simp] theorem mean_map (p : Law A) (f : A → B) (g : B → ℝ) :
    (p.map f).mean g=p.mean (fun x => g (f x)) := by simp [map,mean_bind]

def pi {β : I → Type*} [DecidableEq I] [∀ i,Fintype (β i)] (p : ∀ i, Law (β i)) :
    Law (∀ i, β i) where
  mass x := ∏ i, (p i).mass (x i)
  nonneg x := prod_nonneg fun i _ => (p i).nonneg _
  total := by rw [←Fintype.prod_sum]; simp only [Law.total,prod_const_one]

theorem mean_pi {β : I → Type*} [DecidableEq I] [∀ i,Fintype (β i)] (p : ∀ i, Law (β i))
    (f : ∀ i, β i → ℝ) : (Law.pi p).mean (fun x => ∏ i, f i (x i))=∏ i, (p i).mean (f i) := by
  unfold mean pi
  simp only [←prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem mean_coord [DecidableEq I] (p : I → Law A) (i : I) (f : A → ℝ) :
    (Law.pi p).mean (fun x => f (x i))=(p i).mean f := by
  have h (x : I → A) : f (x i)=∏ j, if j=i then f (x j) else 1 := by simp
  have H (j : I) : (p j).mean (fun a => if j=i then f a else 1) =
      if j=i then (p i).mean f else 1 := by by_cases hj : j=i <;> simp_all
  calc
    _ = (Law.pi p).mean (fun x => ∏ j, if j=i then f (x j) else 1) := (pi p).mean_congr h
    _ = _ := by rw [mean_pi p (fun j a => if j=i then f a else 1)]; simp_rw [H]; simp

theorem mean_two [DecidableEq I] (p : I → Law A) {i j : I} (hij : i≠j) (f g : A → ℝ) :
    (Law.pi p).mean (fun x => f (x i)*g (x j))=(p i).mean f*(p j).mean g := by
  let H (k : I) (a : A) := if k=i then f a else if k=j then g a else 1
  have h (x : I → A) : f (x i)*g (x j) = ∏ k,H k (x k) := by
    have he (k : I) :
        H k (x k)=(if k=i then f (x k) else 1)*(if k=j then g (x k) else 1) := by
      by_cases hi : k=i
      · subst k; simp [H,hij]
      · by_cases hj : k=j <;> simp [H,hi,hj,Ne.symm hij]
    simp_rw [he,prod_mul_distrib]
    simp
  have he (k : I) : (p k).mean (H k) =
      (if k=i then (p i).mean f else 1)*(if k=j then (p j).mean g else 1) := by
    by_cases hi : k=i
    · subst k; simp [H,hij]
    · by_cases hj : k=j
      · subst k; simp [H,hi]
      · simp [H,hi,hj]
  calc
    _ = (pi p).mean (fun x => ∏ k,H k (x k)) := (pi p).mean_congr h
    _ = _ := by rw [mean_pi]; simp_rw [he,prod_mul_distrib]; simp

end Law

def average {N : ℕ} (f : Fin N → ℝ) : ℝ := (∑ i, f i)/(N:ℝ)
def empirical {A : Type*} {N : ℕ} (x : Fin N → A) (h : A → ℝ) : ℝ := average (fun i => h (x i))

theorem average_const {N : ℕ} (hN : 0<N) (c : ℝ) : average (fun _ : Fin N => c)=c := by
  have h : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  simp [average,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,h]

theorem average_add {N : ℕ} (f g : Fin N → ℝ) :
    average (fun i => f i+g i)=average f+average g := by simp [average,sum_add_distrib,add_div]

theorem average_sub {N : ℕ} (f g : Fin N → ℝ) :
    average (fun i => f i-g i)=average f-average g := by simp [average,sum_sub_distrib,sub_div]

theorem average_mul {N : ℕ} (c : ℝ) (f : Fin N → ℝ) :
    average (fun i => c*f i)=c*average f := by simp [average,←mul_sum,mul_div_assoc]

theorem average_mono {N : ℕ} {f g : Fin N → ℝ} (h : ∀ i, f i≤g i) : average f≤average g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

theorem average_nonneg {N : ℕ} {f : Fin N → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ average f :=
  div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

theorem mean_average {A : Type*} [Fintype A] {N : ℕ} (p : Fin N → Law A) (f : Fin N → A → ℝ) :
    (Law.pi p).mean (fun a => average (fun i => f i (a i))) =
      average (fun i => (p i).mean (f i)) := by
  unfold average
  rw [Law.mean_div,Law.mean_sum]
  simp_rw [Law.mean_coord]

theorem mean_center_sq {A : Type*} [Fintype A] {N : ℕ} (p : Fin N → Law A) (f : Fin N → A → ℝ) :
    (Law.pi p).mean (fun a => (average (fun i => f i (a i)-(p i).mean (f i)))^2) =
      average (fun i => (p i).mean (fun x => (f i x)^2)-((p i).mean (f i))^2) / (N:ℝ) := by
  let g (i : Fin N) (a : A) := f i a-(p i).mean (f i)
  have h0 (i : Fin N) : (p i).mean (g i)=0 := by simp [g,Law.mean_sub]
  have hSq (a : Fin N → A) :
      (average (fun i => g i (a i)))^2=(∑ i,∑ j,g i (a i)*g j (a j))/(N:ℝ)^2 := by
    unfold average
    rw [div_pow,pow_two,sum_mul]
    exact congrArg (fun x : ℝ => x/(N:ℝ)^2) (sum_congr rfl fun _ _ => mul_sum _ _ _)
  change (Law.pi p).mean (fun a => (average (fun i => g i (a i)))^2)=_
  simp_rw [hSq,Law.mean_div,Law.mean_sum]
  have hh (i : Fin N) : ∑ j, (Law.pi p).mean (fun a => g i (a i)*g j (a j)) =
      (p i).mean (fun x => (f i x)^2)-((p i).mean (f i))^2 := by
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · change (Law.pi p).mean (fun a => (fun x => g i x*g i x) (a i)) = _
      refine (Law.mean_coord p i (fun x => g i x*g i x)).trans ?_
      simpa only [←pow_two,g] using (p i).var_formula (f i)
    · intro j _ hij
      rw [Law.mean_two p (Ne.symm hij),h0,zero_mul]
  simp_rw [hh]
  unfold average
  rw [div_div,pow_two]

#print axioms mean_center_sq
end
end ParticleGibbs
