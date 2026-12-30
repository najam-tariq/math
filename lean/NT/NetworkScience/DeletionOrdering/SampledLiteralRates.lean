import NT.NetworkScience.DeletionOrdering.SampledLiteralCoupling

open Filter Finset
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

lemma literalTargetClass_of_strict {V : Type} [Fintype V] (τ : V→Type3) (i : Type3) (r : ℕ)
    (h₀ : sampledAboveCount τ i < r)
    (h₁ : r < sampledAboveCount τ i+sampledClassCount τ i) :
    literalTargetClass τ r=i := by
  fin_cases i
  · change sampledAboveCount τ 0 < r at h₀
    rw [sampledAboveCount_zero] at h₀
    unfold literalTargetClass
    rw [if_neg (by omega),if_neg (by omega)]
    rfl
  · change sampledAboveCount τ 1 < r at h₀
    change r < sampledAboveCount τ 1+sampledClassCount τ 1 at h₁
    rw [sampledAboveCount_one] at h₀ h₁
    unfold literalTargetClass
    rw [if_neg (by omega),if_pos (by omega)]
    rfl
  · change r < sampledAboveCount τ 2+sampledClassCount τ 2 at h₁
    rw [sampledAboveCount_two] at h₁
    unfold literalTargetClass
    rw [if_pos (by omega)]
    rfl

lemma literalTargetedCutAt_rates {V : Type} [Fintype V] (τ : V→Type3) (r : ℕ)
    (i : Type3) (v : V) :
    (literalTargetedCutAt τ r i).productRates v =
      if τ v=i then (literalTargetedCutAt τ r i).eligibleRate else if τ v < i then 1 else 0 := by
  let D := literalTargetedCutAt τ r i
  by_cases h : τ v=i
  · let a : D.Eligible := ⟨v,h⟩
    have he : D.equiv (Sum.inl a)=v := rfl
    calc
      _ = D.productRates (D.equiv (Sum.inl a)) := congrArg D.productRates he.symm
      _ = D.eligibleRate := D.productRates_eligible a
      _ = _ := by rw [if_pos h]
  · let b : D.Outside := ⟨v,h⟩
    have he : D.equiv (Sum.inr b)=v := rfl
    calc
      _ = D.productRates (D.equiv (Sum.inr b)) := congrArg D.productRates he.symm
      _ = Retention.deterministicRate D.outside b := D.productRates_outside b
      _ = _ := by rw [if_neg h]; simp [D,b,literalTargetedCutAt,Retention.deterministicRate]

lemma literalUniformCut_rates {V : Type} [Fintype V] (r : ℕ) (v : V) :
    (literalUniformCut V r).productRates v=(literalUniformCut V r).eligibleRate := by
  let D := literalUniformCut V r
  have he : D.equiv (Sum.inl v)=v := rfl
  exact (congrArg D.productRates he.symm).trans (D.productRates_eligible v)

lemma integer_removal_fraction_limit (N : ℕ→ℕ)
    (hN : Tendsto (fun n => (N n:ℝ)) atTop atTop) (a b : ℕ) :
    Tendsto (fun n => ((a*N n/b:ℕ):ℝ)/(N n:ℝ)) atTop (𝓝 ((a:ℝ)/b)) := by
  have h := bounded_floor_fraction N hN (show 0 ≤ (a:ℝ)/b by positivity) (fun _ => 0)
      (fun _ => (show (0:ℕ) ≤ 1 by decide))
  apply h.congr
  intro n
  simp only [add_zero]
  congr 2
  rw [← mul_div_assoc,mul_comm (N n:ℝ),← Nat.cast_mul,Nat.floor_div_natCast,Nat.floor_natCast]

lemma literal_uniform_rate_limit (size : ℕ→ℕ) (hsize : Tendsto size atTop atTop) (a b : ℕ)
    (hab : a ≤ b) :
    Tendsto (fun n => (literalUniformCut (EvenVertices (size n))
      (a*Fintype.card (EvenVertices (size n))/b)).eligibleRate) atTop (𝓝 (1-(a:ℝ)/b)) := by
  let N (n : ℕ) := Fintype.card (EvenVertices (size n))
  have hN : Tendsto (fun n => (N n:ℝ)) atTop atTop := evenVertices_card_diverges.comp hsize
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (integer_removal_fraction_limit N hN a b)
  apply h.congr
  intro n
  have hN0 : (N n:ℝ)≠0 := by dsimp [N]; rw [Fintype.card_fin]; positivity
  have hr : a*N n/b ≤ N n :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right (N n) hab)
  change 1-((a*N n/b:ℕ):ℝ)/(N n:ℝ)=((N n-a*N n/b:ℕ):ℝ)/(N n:ℝ)
  rw [Nat.cast_sub hr,sub_div,div_self hN0]

lemma sampled_above_fraction_limit (size : ℕ→ℕ) (τ : ∀ n,DegreeSample (size n))
    (hm : ∀ i, Tendsto (fun n => sampledClassFraction (τ n) i) atTop (𝓝 (vertex i))) (i : Type3) :
    Tendsto (fun n => (sampledAboveCount (τ n) i:ℝ)/(Fintype.card (EvenVertices (size n)):ℝ))
      atTop (𝓝 (above i)) := by
  fin_cases i
  · have hA : above 0=vertex 1+vertex 2 := by norm_num [above,vertex,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    change Tendsto (fun n => (sampledAboveCount (τ n) 0:ℝ)/(Fintype.card (EvenVertices (size n)):ℝ))
      atTop (𝓝 (above 0))
    simp_rw [sampledAboveCount_zero,Nat.cast_add,add_div,hA]
    exact (hm 1).add (hm 2)
  · have hA : above 1=vertex 2 := by norm_num [above,vertex,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    change Tendsto (fun n => (sampledAboveCount (τ n) 1:ℝ)/(Fintype.card (EvenVertices (size n)):ℝ))
      atTop (𝓝 (above 1))
    simp_rw [sampledAboveCount_one,hA]
    exact hm 2
  · have hA : above 2=0 := by rfl
    change Tendsto (fun n => (sampledAboveCount (τ n) 2:ℝ)/(Fintype.card (EvenVertices (size n)):ℝ))
      atTop (𝓝 (above 2))
    simp_rw [sampledAboveCount_two,Nat.cast_zero,zero_div,hA]
    exact tendsto_const_nhds

/-- Typical sampled populations select the same partially deleted
degree class as the source calculation. The eligible retention rate
then converges to that of the corresponding independent cut. -/
theorem literal_targeted_rate_limit (size : ℕ→ℕ) (τ : ∀ n,DegreeSample (size n))
    (hsize : Tendsto size atTop atTop)
    (hm : ∀ i, Tendsto (fun n => sampledClassFraction (τ n) i) atTop (𝓝 (vertex i)))
    (a b : ℕ) (i : Type3) (hi₀ : above i < (a:ℝ)/b)
    (hi₁ : (a:ℝ)/b < above i+vertex i) :
    (∀ᶠ n in atTop, literalTargetClass (τ n) (a*Fintype.card (EvenVertices (size n))/b)=i) ∧
    Tendsto (fun n => (literalTargetedCut (τ n)
      (a*Fintype.card (EvenVertices (size n))/b)).eligibleRate)
      atTop (𝓝 (((above i+vertex i)-(a:ℝ)/b)/vertex i)) := by
  let N (n : ℕ) := Fintype.card (EvenVertices (size n))
  let R (n : ℕ) := a*N n/b
  let C (n : ℕ) := sampledClassCount (τ n) i
  let B (n : ℕ) := sampledAboveCount (τ n) i
  have hN : Tendsto (fun n => (N n:ℝ)) atTop atTop := evenVertices_card_diverges.comp hsize
  have hR := integer_removal_fraction_limit N hN a b
  have hB := sampled_above_fraction_limit size τ hm i
  have hC := hm i
  have hPlus := hB.add hC
  have hl := hB.eventually_lt hR hi₀
  have hu := hR.eventually_lt hPlus hi₁
  have hf : ∀ᶠ n in atTop, B n < R n ∧ R n < B n+C n := by
    filter_upwards [hl,hu,hN.eventually (eventually_gt_atTop (0:ℝ))] with n hn₀ hn₁ hn
    change (B n:ℝ)/(N n:ℝ) < (R n:ℝ)/(N n:ℝ) at hn₀
    change (R n:ℝ)/(N n:ℝ) < (B n:ℝ)/(N n:ℝ)+(C n:ℝ)/(N n:ℝ) at hn₁
    rw [← add_div,div_lt_div_iff_of_pos_right hn] at hn₁
    rw [div_lt_div_iff_of_pos_right hn] at hn₀
    exact ⟨by exact_mod_cast hn₀,by exact_mod_cast hn₁⟩
  have hClass : ∀ᶠ n in atTop, literalTargetClass (τ n) (R n)=i :=
    hf.mono fun n hn => literalTargetClass_of_strict (τ n) i (R n) hn.1 hn.2
  refine ⟨hClass,?_⟩
  have h := (hPlus.sub hR).div hC (vertex_pos i).ne'
  apply h.congr'
  filter_upwards [hf,hClass,hN.eventually (eventually_gt_atTop (0:ℝ))] with n hn hcl hn0
  symm
  change (literalTargetedCut (τ n) (R n)).eligibleRate=_
  rw [literalTargetedCut,hcl]
  symm
  unfold LiteralCut.eligibleRate
  change ((B n:ℝ)/(N n:ℝ)+(C n:ℝ)/(N n:ℝ)-(R n:ℝ)/(N n:ℝ))/((C n:ℝ)/(N n:ℝ)) =
    ((C n-(R n-B n):ℕ):ℝ)/(Fintype.card (SampledClass (τ n) i):ℝ)
  rw [sampledClass_card,Nat.cast_sub (show R n-B n ≤ C n by omega),Nat.cast_sub hn.1.le]
  rw [← add_div,← sub_div,div_div_div_cancel_right₀ hn0.ne']
  congr 1
  ring

/-- The exact-count coupling's variance condition holds uniformly
along any sequence whose active class grows and whose rate stays in
the interior. -/
theorem literal_eligible_variance_eventual {V : ℕ→ Type} (D : ∀ n,LiteralCut (V n))
    (hN : Tendsto (fun n => (Fintype.card (D n).Eligible:ℝ)) atTop atTop)
    {p : ℝ} (hp₀ : 0<p) (hp₁ : p<1)
    (hr : Tendsto (fun n => (D n).eligibleRate) atTop (𝓝 p)) :
    ∀ᶠ n in atTop, 1≤(Fintype.card (D n).Eligible:ℝ)*
      ((D n).eligibleRate*(1-(D n).eligibleRate)) := by
  have hpos : 0<p*(1-p)/2 := half_pos (mul_pos hp₀ (sub_pos.mpr hp₁))
  have hVar := hr.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hr)
  have h₁ := (tendsto_order.1 hVar).1 (p*(1-p)/2) (by linarith)
  have h₂ := hN.eventually (eventually_ge_atTop (1/(p*(1-p)/2)))
  filter_upwards [h₁,h₂] with n hn₁ hn₂
  have hh := (div_le_iff₀ hpos).mp hn₂
  exact hh.trans (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hn₁.le
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (D n).Eligible)))

#print axioms integer_removal_fraction_limit
#print axioms literal_uniform_rate_limit
#print axioms literal_targeted_rate_limit
#print axioms literal_eligible_variance_eventual

end Pairing
end
end Newman
