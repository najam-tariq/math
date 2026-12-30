import NT.DynamicalSystems.BasinCrisis.TwoSidedChartComparison

namespace BasinCrisis

open Function Set
noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A fixed numerical upper bound on the number of ordered partitions
at every order through three. The coefficients are independent of
the spaces, maps, and point. -/
def cubicPartitionBudget : ℝ :=
  1 + ∑ i ∈ Finset.range 4, (Fintype.card (OrderedFinpartition i) : ℝ)

theorem cubicPartitionBudget_one_le : 1 ≤ cubicPartitionBudget := by
  unfold cubicPartitionBudget
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

private theorem cubicPartitionBudget_card {i : ℕ} (hi : i ≤ 3) :
    (Fintype.card (OrderedFinpartition i) : ℝ) ≤ cubicPartitionBudget := by
  unfold cubicPartitionBudget
  have h := Finset.single_le_sum (s := Finset.range 4)
    (f := fun i => (Fintype.card (OrderedFinpartition i) : ℝ))
    (fun i _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (show i < 4 by omega))
  exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem chart_jet_lipschitz_of_next {f : E→F} {n : ℕ} {B : ℝ}
    (hf : ContDiff ℝ (n+1:ℕ) f)
    (hb : ∀ x, ‖iteratedFDeriv ℝ (n+1) f x‖ ≤ B) (x y : E) :
    ‖iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y‖ ≤ B*‖x-y‖ := by
  have hd : ContDiff ℝ 1 (iteratedFDeriv ℝ n f) :=
    hf.iteratedFDeriv_right (by exact_mod_cast (show 1+n≤n+1 by omega))
  apply (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hd.differentiable_one p) _ (mem_univ y) (mem_univ x)
  intro p _
  rw [norm_fderiv_iteratedFDeriv]
  exact hb p

theorem chart_identity_positive_jets (n : ℕ) :
    UniformChartPositiveJets (id : E→E) n 1 := by
  intro x j hj _
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [←norm_iteratedFDeriv_fderiv,show fderiv ℝ (id : E→E) =
    fun _ => ContinuousLinearMap.id ℝ E from funext fun _ => fderiv_id]
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
  | succ i => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i),Pi.zero_apply,norm_zero]; norm_num

theorem chart_shift_positive_jets3_at {a : E→E} {w : ℝ}
    (hw : w ≤ 1) (ha : ContDiff ℝ 3 a) (x : E)
    (hA : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j a x‖ ≤ w) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (id+a) x‖ ≤ 2 := by
  intro j hj₁ hj
  rw [iteratedFDeriv_add contDiff_id (ha.of_le (by exact_mod_cast hj)),Pi.add_apply]
  exact (norm_add_le _ _).trans
    ((add_le_add (chart_identity_positive_jets 3 x j hj₁ hj) ((hA j hj).trans hw)).trans_eq (by norm_num))

set_option maxHeartbeats 2500000 in
/-- Compare all derivatives through order three after an input
displacement. In the positive orders each Taylor partition uses
only positive derivatives of the outer map and input charts. -/
theorem chart_comp_shift_jet3_error_at {f : E→F} {a : E→E} {B w : ℝ}
    (hB : 0 ≤ B) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (hf : ContDiff ℝ 4 f)
    (hF : UniformChartPositiveJets f 4 B) (ha : ContDiff ℝ 3 a) (x : E)
    (hA : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j a x‖ ≤ w) :
    ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j (f∘(id+a)-f) x‖ ≤ 32*cubicPartitionBudget*B*w := by
  let J : E→E := id+a
  let hb : ContDiff ℝ 3 J := contDiff_id.add ha
  have hF₃ : ContDiff ℝ 3 f := hf.of_le (by norm_num)
  have hAx : ‖a x‖ ≤ w := by simpa only [norm_iteratedFDeriv_zero] using hA 0 (by decide)
  have hDx : ‖J x-x‖ ≤ w := by
    change ‖x+a x-x‖ ≤ w
    rw [add_sub_cancel_left]
    exact hAx
  have hOuterDiff (i : ℕ) (hi : i ≤ 3) :
      ‖iteratedFDeriv ℝ i f (J x)-iteratedFDeriv ℝ i f x‖ ≤ B*w :=
    (chart_jet_lipschitz_of_next (n:=i) (hf.of_le (by exact_mod_cast (show i+1≤4 by omega)))
      (fun p => hF p (i+1) (by omega) (by omega)) (J x) x).trans
      (mul_le_mul_of_nonneg_left hDx hB)
  intro j hj
  by_cases hz : j = 0
  · subst j
    have h0 := hOuterDiff 0 (by decide)
    rw [norm_iteratedFDeriv_zero]
    change ‖f (J x)-f x‖ ≤ _
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,←map_sub,
      LinearIsometryEquiv.norm_map] at h0
    exact h0.trans (by
      have hc : 1 ≤ 32*cubicPartitionBudget := by linarith [cubicPartitionBudget_one_le]
      simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right hc (mul_nonneg hB hw₀))
  · have hj' : 0<j := Nat.pos_of_ne_zero hz
    have hjt : (j:WithTop ℕ∞)≤3 := by exact_mod_cast hj
    have hJp := chart_shift_positive_jets3_at hw₁ ha x hA
    have hIt : ‖iteratedFDeriv ℝ j (f∘J-f) x‖ =
        ‖(ftaylorSeries ℝ f (J x)).taylorComp (ftaylorSeries ℝ J x) j -
         (ftaylorSeries ℝ f x).taylorComp (ftaylorSeries ℝ id x) j‖ := by
      rw [iteratedFDeriv_sub ((hF₃.comp hb).of_le hjt) (hF₃.of_le hjt),Pi.sub_apply,
        iteratedFDeriv_comp hF₃.contDiffAt hb.contDiffAt hjt]
      have hh := iteratedFDeriv_comp (f:=id) (x:=x) (g:=f) (n:=3)
        hF₃.contDiffAt contDiff_id.contDiffAt hjt
      simpa only [Function.comp_id,id_eq] using congrArg
        (fun T => ‖(ftaylorSeries ℝ f (J x)).taylorComp (ftaylorSeries ℝ J x) j - T‖) hh
    rw [hIt]
    unfold FormalMultilinearSeries.taylorComp
    rw [←Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : OrderedFinpartition j, 32*B*w := by
        apply Finset.sum_le_sum
        intro c _
        let P := fun i : Fin c.length => iteratedFDeriv ℝ (c.partSize i) J x
        let R := fun i : Fin c.length => iteratedFDeriv ℝ (c.partSize i) (id : E→E) x
        have hP : ‖P‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (x:=P) (by norm_num : (0:ℝ)≤2)).mpr fun i =>
          hJp _ (c.partSize_pos i) ((c.partSize_le i).trans hj)
        have hR : ‖R‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (x:=R) (by norm_num : (0:ℝ)≤2)).mpr fun i =>
          ((chart_identity_positive_jets 3 x _ (c.partSize_pos i) ((c.partSize_le i).trans hj))).trans (by norm_num)
        have hPR : ‖P-R‖ ≤ w := (pi_norm_le_iff_of_nonneg (x:=P-R) hw₀).mpr fun i => by
          have hi := (c.partSize_le i).trans hj
          change ‖iteratedFDeriv ℝ (c.partSize i) (id+a) x-iteratedFDeriv ℝ (c.partSize i) (id : E→E) x‖≤w
          rw [iteratedFDeriv_add contDiff_id (ha.of_le (by exact_mod_cast hi)),Pi.add_apply,add_sub_cancel_left]
          exact hA _ hi
        have hlo : 1≤c.length := c.length_pos hj'
        have hhi := c.length_le.trans hj
        have hLen : (c.length:ℝ)≤3 := by exact_mod_cast hhi
        have hiPow : max ‖P‖ ‖R‖ ^ (c.length-1)≤8 := by
          have hh := pow_le_pow_left₀ (le_trans (norm_nonneg P) (le_max_left _ _)) (max_le hP hR) (c.length-1)
          exact hh.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show c.length-1≤3 by omega)).trans_eq (by norm_num))
        have hpProd : (∏ i, ‖R i‖) ≤ 8 := by
          calc
            _ ≤ ∏ _ : Fin c.length, (2:ℝ) := Finset.prod_le_prod
              (fun i _ => norm_nonneg _) (fun i _ => (norm_le_pi_norm R i).trans hR)
            _ = (2:ℝ)^c.length := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
            _ ≤ 8 := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hhi).trans_eq (by norm_num)
        change ‖c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length f (J x)) P -
          c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length f x) R‖ ≤ _
        refine (c.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le _ _ _ _).trans ?_
        calc
          _ ≤ B*3*8*w + (B*w)*8 := by
            gcongr
            · exact hF (J x) _ hlo (by omega)
            · exact hOuterDiff _ hhi
          _ = 32*B*w := by ring
      _ ≤ 32*cubicPartitionBudget*B*w := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        calc
          _ ≤ cubicPartitionBudget * (32*B*w) :=
            mul_le_mul_of_nonneg_right (cubicPartitionBudget_card hj) (by positivity)
          _ = _ := by ring

theorem chart_jet3_comp_at {f : F→G} {g : E→F} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (x : E) (ha : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j f (g x)‖ ≤ A)
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j (f∘g) x‖ ≤ 6*A*B^3 := by
  intro j hj
  have hh := norm_iteratedFDeriv_comp_le hf hg
    (show (j:WithTop ℕ∞) ≤ 3 by exact_mod_cast hj) x
    (fun i hi => ha i (hi.trans hj))
    (fun i hi₁ hi =>
      (hb i hi₁ (hi.trans hj)).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hi₁))
  have hfac : (j.factorial:ℝ) ≤ 6 := by exact_mod_cast (Nat.factorial_le hj : j.factorial ≤ 6)
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hA) (pow_le_pow_right₀ hB hj)
    (by positivity) (by positivity))

theorem chart_jet3_comp {f : F→G} {g : E→F} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (ha : UniformChartJets f 3 A) (hb : UniformChartPositiveJets g 3 B) :
    UniformChartJets (f∘g) 3 (6*A*B^3) :=
  fun x => chart_jet3_comp_at hA hB hf hg x (ha (g x)) (hb x)

private theorem chart_iteratedFDeriv3_sub_const {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {h : V→W} (hc : ContDiff ℝ 3 h) (c : W) (v : V) (i : ℕ) (hi₁ : 1 ≤ i) (hi : i ≤ 3) :
    iteratedFDeriv ℝ i (h-fun _ => c) v=iteratedFDeriv ℝ i h v := by
  rw [iteratedFDeriv_sub (hc.of_le (by exact_mod_cast hi)) contDiff_const,
    iteratedFDeriv_const_of_ne (by omega),Pi.sub_apply,Pi.zero_apply,sub_zero]

/-- Only the positive outer derivatives enter the corresponding
estimate for a lift that is unbounded in value. -/
theorem chart_positive_jet3_comp_at {f : F→G} {g : E→F} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (x : E)
    (ha : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j f (g x)‖ ≤ A)
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (f∘g) x‖ ≤ 6*A*B^3 := by
  intro j hj₁ hj
  let f₀ : F→G := f-fun _ => f (g x)
  have hf₀ : ContDiff ℝ 3 f₀ := hf.sub contDiff_const
  have hfac : (j.factorial:ℝ) ≤ 6 := by exact_mod_cast (Nat.factorial_le hj : j.factorial ≤ 6)
  have hh := norm_iteratedFDeriv_comp_le hf₀ hg
    (show (j:WithTop ℕ∞) ≤ 3 by exact_mod_cast hj) x (C:=A) (D:=B)
    (fun i hi => by
      by_cases hi₀ : i=0
      · subst i
        rw [norm_iteratedFDeriv_zero]
        simpa only [f₀,Pi.sub_apply,sub_self,norm_zero] using hA
      · rw [show f₀ = f-fun _ => f (g x) from rfl,chart_iteratedFDeriv3_sub_const hf _ _ i (by omega) (hi.trans hj)]
        exact ha i (by omega) (hi.trans hj))
    (fun i hi₁ hi =>
      (hb i hi₁ (hi.trans hj)).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hi₁))
  change ‖iteratedFDeriv ℝ j ((f∘g)-fun _ => f (g x)) x‖ ≤ _ at hh
  rw [chart_iteratedFDeriv3_sub_const (hf.comp hg) _ _ j hj₁ hj] at hh
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hA) (pow_le_pow_right₀ hB hj)
    (by positivity) (by positivity))

theorem chart_positive_jet3_comp {f : F→G} {g : E→F} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (ha : UniformChartPositiveJets f 3 A) (hb : UniformChartPositiveJets g 3 B) :
    UniformChartPositiveJets (f∘g) 3 (6*A*B^3) :=
  fun x => chart_positive_jet3_comp_at hA hB hf hg x (ha (g x)) (hb x)


/-- Compare a map after changes of both input and output coordinates.
Only the reference derivatives are needed globally. The three
errors are read at the actual input, shifted input, and output. -/
theorem two_sided_chart_jet3_error_at
    {f ref a b : E→E} {B w σ v : ℝ} (hB : 1 ≤ B) (hw : 0 ≤ w) (hw₁ : w ≤ 1)
    (hσ : 0 ≤ σ) (hv : 0 ≤ v) (x : E)
    (hF : ContDiff ℝ 3 f) (hR : ContDiff ℝ 4 ref) (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b)
    (hr : UniformChartPositiveJets ref 4 B)
    (hA : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j a x‖ ≤ w)
    (hE : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j (f-ref) (x+a x)‖ ≤ σ)
    (hC : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j b (f (x+a x))‖ ≤ v) :
    ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j (((id+b)∘f∘(id+a))-ref) x‖ ≤
        32*cubicPartitionBudget*B*w+48*σ+6*v*(48*(B+σ))^3 := by
  let J : E → E := id+a
  let H : E → E := f∘J
  let e : E → E := f-ref
  let h : E → E := ref∘J-ref
  have hR₂ : ContDiff ℝ 3 ref := hR.of_le (by norm_num)
  have hJ : ContDiff ℝ 3 J := contDiff_id.add ha
  have hH : ContDiff ℝ 3 H := hF.comp hJ
  have he : ContDiff ℝ 3 e := hF.sub hR₂
  have hh : ContDiff ℝ 3 h := (hR₂.comp hJ).sub hR₂
  have hJb := chart_shift_positive_jets3_at hw₁ ha x hA
  have hFb (j : ℕ) (hj₁ : 1 ≤ j) (hj : j ≤ 3) : ‖iteratedFDeriv ℝ j f (J x)‖ ≤ B+σ := by
    have e' : f=e+ref := (sub_add_cancel _ _).symm
    have ht : (j:WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
    rw [e',iteratedFDeriv_add (he.of_le ht) (hR₂.of_le ht),Pi.add_apply]
    refine (norm_add_le _ _).trans ?_
    rw [add_comm B σ]
    exact add_le_add (hE j hj) (hr (J x) j hj₁ (by omega))
  have hHb (j : ℕ) (hj₁ : 1 ≤ j) (hj : j ≤ 3) :
      ‖iteratedFDeriv ℝ j H x‖ ≤ 48*(B+σ) := by
    have hh := chart_positive_jet3_comp_at (show 0 ≤ B+σ by linarith) (by norm_num : (1:ℝ)≤2)
      hF hJ x hFb hJb j hj₁ hj
    exact hh.trans_eq (by ring)
  have h1 := chart_comp_shift_jet3_error_at (show 0 ≤ B by linarith) hw hw₁ hR hr ha x hA
  have h2 := chart_jet3_comp_at hσ (by norm_num : (1:ℝ)≤2) he hJ x hE hJb
  have h3 := chart_jet3_comp_at hv (show 1 ≤ 48*(B+σ) by linarith) hb hH x hC hHb
  have e' : ((id+b)∘f∘(id+a))-ref = (h+(e∘J))+(b∘H) := by
    funext p
    change f (J p)+b (f (J p))-ref p=ref (J p)-ref p+(f (J p)-ref (J p))+b (f (J p))
    abel
  intro j hj
  have ht : (j:WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have hC₁ : ContDiff ℝ 3 (h+e∘J) := hh.add (he.comp hJ)
  rw [e',iteratedFDeriv_add (hC₁.of_le ht) ((hb.comp hH).of_le ht),
    iteratedFDeriv_add (hh.of_le ht) ((he.comp hJ).of_le ht),Pi.add_apply,Pi.add_apply]
  have hh₂ := (h2 j hj).trans_eq (by ring : 6*σ*2^3=48*σ)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (h1 j hj) hh₂)) (h3 j hj))


#print axioms two_sided_chart_jet3_error_at

#print axioms chart_comp_shift_jet3_error_at

end
end BasinCrisis
