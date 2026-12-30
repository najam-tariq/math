import Mathlib

open Set Finset

namespace TSStack

abbrev Z3 := Fin 3 → ℤ
abbrev R3 := Fin 3 → ℝ

def D3 (z : Z3) : Prop := Even (∑ i, z i)

def asReal (z : Z3) : R3 := fun i => z i
def e (i : Fin 3) : Z3 := fun j => if i=j then 1 else 0
def sqz (z : Z3) : ℤ := ∑ i, (z i)^2
def sqr (z : R3) : ℝ := ∑ i, (z i)^2

theorem sqr_cast (z : Z3) : sqr (asReal z) = (sqz z:ℝ) := by
  simp [sqr,sqz,asReal]

theorem sqr_nonneg (z : R3) : 0 ≤ sqr z := by
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem sqr_sub_comm (x y : R3) : sqr (x-y) = sqr (y-x) := by
  unfold sqr
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

theorem D3_zero : D3 0 := by simp [D3]

theorem D3_add {x y : Z3} (hx : D3 x) (hy : D3 y) : D3 (x+y) := by
  unfold D3 at *
  simpa only [Pi.add_apply,Finset.sum_add_distrib] using hx.add hy

theorem D3_neg {x : Z3} (hx : D3 x) : D3 (-x) := by
  unfold D3 at *
  simpa only [Pi.neg_apply,Finset.sum_neg_distrib] using hx.neg

theorem D3_sub {x y : Z3} (hx : D3 x) (hy : D3 y) : D3 (x-y) := by
  simpa [sub_eq_add_neg] using D3_add hx (D3_neg hy)

def basisVector (z : Z3) : Z3 := ![z 0+z 1,z 0+z 2,z 1+z 2]

theorem D3_basis (v : Z3) : D3 v ↔ ∃ z : Z3, basisVector z=v := by
  constructor
  · rintro ⟨k,hk⟩
    simp only [Fin.sum_univ_three] at hk
    refine ⟨![k-v 2,k-v 1,k-v 0],?_⟩
    funext i
    fin_cases i <;> simp [basisVector] <;> omega
  · rintro ⟨z,rfl⟩
    refine ⟨z 0+z 1+z 2,?_⟩
    simp [Fin.sum_univ_three,basisVector]
    ring

theorem basisVector_injective : Function.Injective basisVector := by
  intro u v h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [basisVector] at h0 h1 h2
  funext i
  fin_cases i
  · change u 0 = v 0; omega
  · change u 1 = v 1; omega
  · change u 2 = v 2; omega

lemma int_coord_small {a : ℤ} (h : a^2 ≤ 3) : -1≤a ∧ a≤1 := by
  constructor
  · by_contra! ht
    have h' : 0≤(a+2)*a := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    nlinarith only [h,ht,h',show a≤-2 by omega]
  · by_contra! ht
    have h' : 0≤(a-2)*a := mul_nonneg (by omega) (by omega)
    nlinarith only [h,ht,h',show 2≤a by omega]

lemma small_even_triple {a b c : ℤ} (he : Even (a+b+c)) (h : a^2+b^2+c^2 < 2) :
    a=0 ∧ b=0 ∧ c=0 := by
  obtain ⟨k,hk⟩ := he
  obtain ⟨ha₀,ha₁⟩ := int_coord_small (a:=a) (by nlinarith only [h,sq_nonneg b,sq_nonneg c])
  obtain ⟨hb₀,hb₁⟩ := int_coord_small (a:=b) (by nlinarith only [h,sq_nonneg a,sq_nonneg c])
  obtain ⟨hc₀,hc₁⟩ := int_coord_small (a:=c) (by nlinarith only [h,sq_nonneg a,sq_nonneg b])
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at h <;> norm_num at hk ⊢ <;> omega

theorem D3_minSq {z : Z3} (h : D3 z) (hn : z ≠ 0) : (2:ℤ) ≤ sqz z := by
  by_contra! he
  simp only [D3,Fin.sum_univ_three] at h
  simp only [sqz,Fin.sum_univ_three] at he
  obtain ⟨h0,h1,h2⟩ := small_even_triple h he
  apply hn
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

def horizontalRoots : Finset Z3 :=
  {![1,1,0],![1,-1,0],![-1,1,0],![-1,-1,0],
   ![1,0,1],![1,0,-1],![-1,0,1],![-1,0,-1],
   ![0,1,1],![0,1,-1],![0,-1,1],![0,-1,-1]}

theorem horizontalRoots_exact (z : Z3) : z ∈ horizontalRoots ↔ sqz z=2 := by
  classical
  constructor
  · intro hz
    simp only [horizontalRoots,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
  · intro h
    simp only [sqz,Fin.sum_univ_three] at h
    have h0 := int_coord_small (a := z 0) (by nlinarith only [h,sq_nonneg (z 1),sq_nonneg (z 2)])
    have h1 := int_coord_small (a := z 1) (by nlinarith only [h,sq_nonneg (z 0),sq_nonneg (z 2)])
    have h2 := int_coord_small (a := z 2) (by nlinarith only [h,sq_nonneg (z 0),sq_nonneg (z 1)])
    have he : z = ![z 0,z 1,z 2] := by funext i; fin_cases i <;> rfl
    rw [he]
    let a : ℤ := z 0
    let b : ℤ := z 1
    let c : ℤ := z 2
    change ![a,b,c] ∈ horizontalRoots
    change a^2+b^2+c^2=2 at h
    change -1≤a ∧ a≤1 at h0
    change -1≤b ∧ b≤1 at h1
    change -1≤c ∧ c≤1 at h2
    obtain ⟨ha,ha'⟩ := h0
    obtain ⟨hb,hb'⟩ := h1
    obtain ⟨hc,hc'⟩ := h2
    interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at h <;> decide

theorem horizontalRoots_D3 {z : Z3} (hz : z∈horizontalRoots) : D3 z := by
  classical
  simp only [horizontalRoots,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
  all_goals
    first
    | change Even (2:ℤ)
    | change Even (0:ℤ)
    | change Even (-2:ℤ)
  all_goals norm_num [Int.even_iff]

/-- The D₃ lattice is precisely the parity-even integer lattice. Its
three displayed basis vectors generate every parity-even point. -/
theorem d3_min_distance_and_basis (z : Z3) :
    (D3 z ↔ ∃ w, basisVector w=z) ∧ (D3 z → z≠0 → 2 ≤ sqr (asReal z)) := by
  refine ⟨D3_basis z,?_⟩
  intro hz hn
  rw [sqr_cast]
  exact_mod_cast D3_minSq hz hn

#print axioms d3_min_distance_and_basis
#print axioms horizontalRoots_exact

end TSStack
