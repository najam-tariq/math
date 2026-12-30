import NT.AlgebraicComplexity.MultiplicationLength.VandermondeFamily

namespace KruskalLength

open MvPolynomial Finset Set
open scoped BigOperators

section Programs

variable {ι τ Ω : Type*}

theorem constant_mem (s : List (Poly ι)) (c : ℝ) : C c ∈ workspace s := by
  have h : (1 : Poly ι) ∈ workspace s := Submodule.subset_span (Or.inl (Or.inl rfl))
  simpa [smul_eq_C_mul] using (workspace s).smul_mem c h

theorem workspace_cons_le {s t : List (Poly ι)} {p : Poly ι}
    (hs : workspace s ≤ workspace t) (hp : p ∈ workspace t) :
    workspace (p::s) ≤ workspace t := by
  apply Submodule.span_le.mpr
  intro q hq
  rcases hq with hq | hq
  · exact hs (Submodule.subset_span (Or.inl hq))
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact hs (register_mem hq)

/-- Auxiliary program that still lists constant-factor products after a
substitution. Those products are removed before counting the new length. -/
inductive WeakRun (ι : Type*) : List (Poly ι) → Prop
  | none : WeakRun ι []
  | mul {s : List (Poly ι)} {u v : Poly ι} :
      WeakRun ι s → u ∈ workspace s → v ∈ workspace s → WeakRun ι (u*v :: s)

theorem weakRun_compress {s : List (Poly ι)} (h : WeakRun ι s) :
    ∃ t : List (Poly ι), ActiveRun ι t ∧ t.length ≤ s.length ∧ workspace s ≤ workspace t := by
  classical
  induction h with
  | none => exact ⟨[],ActiveRun.none,le_rfl,le_rfl⟩
  | @mul s u v _ hu hv ih =>
    obtain ⟨t,ht,hlen,hspan⟩ := ih
    have hu' := hspan hu
    have hv' := hspan hv
    by_cases hn : ∃ c, u=C c
    · obtain ⟨c,rfl⟩ := hn
      refine ⟨t,ht,hlen.trans (by simp),workspace_cons_le hspan ?_⟩
      rw [← smul_eq_C_mul]
      exact (workspace t).smul_mem c hv'
    · by_cases hn' : ∃ c, v=C c
      · obtain ⟨c,rfl⟩ := hn'
        refine ⟨t,ht,hlen.trans (by simp),workspace_cons_le hspan ?_⟩
        rw [mul_comm,← smul_eq_C_mul]
        exact (workspace t).smul_mem c hu'
      · have hmono : workspace t ≤ workspace (u*v::t) :=
          workspace_mono (fun _ hq => List.mem_cons_of_mem _ hq)
        exact ⟨u*v::t,ActiveRun.mul ht hu' hv' (not_exists.mp hn) (not_exists.mp hn'),
          Nat.succ_le_succ hlen,workspace_cons_le (hspan.trans hmono) (register_mem (by simp))⟩

theorem substitution_workspace (e : ι → Poly τ) (he : ∀ i, e i ∈ workspace [])
    (s : List (Poly ι)) :
    workspace s ≤ (workspace (s.map (aeval e))).comap (aeval e).toLinearMap := by
  apply Submodule.span_le.mpr
  intro p hp
  change aeval e p ∈ workspace (s.map (aeval e))
  rcases hp with (hp | ⟨i,rfl⟩) | hp
  · rw [show p=1 from hp,map_one]
    exact Submodule.subset_span (Or.inl (Or.inl rfl))
  · rw [aeval_X]
    exact workspace_mono (List.nil_subset _) (he i)
  · exact register_mem (List.mem_map_of_mem hp)

theorem substitution_weakRun (e : ι → Poly τ) (he : ∀ i, e i ∈ workspace [])
    {s : List (Poly ι)} (h : ActiveRun ι s) : WeakRun τ (s.map (aeval e)) := by
  induction h with
  | none => exact WeakRun.none
  | @mul s u v _ hu hv _ _ ih =>
    simp only [List.map_cons,map_mul]
    exact WeakRun.mul ih (substitution_workspace e he s hu) (substitution_workspace e he s hv)

theorem length_substitution_le {f : Ω → Poly ι} (hf : ∃ n, CanCompute f n)
    (e : ι → Poly τ) (he : ∀ i, e i ∈ workspace []) :
    lengthScore (fun k => aeval e (f k)) ≤ lengthScore f := by
  obtain ⟨s,hs,hlen,hout⟩ := lengthScore_achieved hf
  obtain ⟨t,ht,htlen,hspan⟩ := weakRun_compress (substitution_weakRun e he hs)
  have hcomp : CanCompute (fun k => aeval e (f k)) t.length :=
    ⟨t,ht,rfl,fun k => hspan (substitution_workspace e he s (hout k))⟩
  have htlen' : t.length ≤ lengthScore f := by simpa only [List.length_map,hlen] using htlen
  exact (lengthScore_upper hcomp).trans htlen'

end Programs

section Coordinates

variable {ι κ μ ν Ω : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq μ]

theorem coord_sum (u : μ → ℝ) : (∑ j, u j • (Pi.single j (1:ℝ) : μ → ℝ))=u := by
  funext i
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite]

/-- Change the first input by an actual linear map, expressed on the
coordinate vectors in the domain. -/
noncomputable def pull (X : ι → κ → Ω → ℝ) (f : (μ → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    μ → κ → Ω → ℝ := compress X (fun i => f (Pi.single i 1))

omit [Fintype κ] in
theorem firstFlatten_pull (X : ι → κ → Ω → ℝ)
    (f : (μ → ℝ) →ₗ[ℝ] (ι → ℝ)) (u : μ → ℝ) :
    firstFlatten (pull X f) u = firstFlatten X (f u) := by
  funext j k
  simp only [firstFlatten_apply,pull,compress]
  conv_rhs => rw [← coord_sum u,map_sum]; simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem arrayEval_pull (X : ι → κ → Ω → ℝ)
    (f : (μ → ℝ) →ₗ[ℝ] (ι → ℝ)) (u : μ → ℝ) (v : κ → ℝ) (k : Ω) :
    arrayEval (pull X f) u v k=arrayEval X (f u) v k := by
  rw [arrayEval_firstFlatten,arrayEval_firstFlatten,firstFlatten_pull]

omit [Fintype κ] in
theorem firstFlatten_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → κ → Ω → ℝ) (i : ι) :
    firstFlatten X (Pi.single i 1)=X i := by
  funext j k
  simp [firstFlatten_apply,Pi.single_apply,ite_mul]

omit [Fintype κ] in
theorem firstFlatten_injective {ι : Type*} [Fintype ι] :
    Function.Injective (firstFlatten : (ι → κ → Ω → ℝ) → _) := by
  classical
  intro X Y h
  funext i j k
  have he := congrArg (fun f : (ι → ℝ) →ₗ[ℝ] (κ → Ω → ℝ) => f (Pi.single i 1) j k) h
  simpa only [firstFlatten_single] using he

omit [Fintype κ] in
theorem pull_comp [Fintype ν] [DecidableEq ν] (X : ι → κ → Ω → ℝ)
    (f : (μ → ℝ) →ₗ[ℝ] (ι → ℝ)) (g : (ν → ℝ) →ₗ[ℝ] (μ → ℝ)) :
    pull (pull X f) g = pull X (f.comp g) := by
  apply firstFlatten_injective
  ext u j k
  simp only [firstFlatten_pull,LinearMap.comp_apply]

private noncomputable def substFirst (f : (μ → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    ι ⊕ κ → Poly (μ ⊕ κ) :=
  Sum.elim (fun i => ∑ j, f (Pi.single j 1) i • X (.inl j)) (fun k => X (.inr k))

theorem arrayOutput_pull (A : ι → κ → Ω → ℝ)
    (f : (μ → ℝ) →ₗ[ℝ] (ι → ℝ)) (k : Ω) :
    arrayOutput (pull A f) k = aeval (substFirst f) (arrayOutput A k) := by
  apply MvPolynomial.funext
  intro z
  let u : μ → ℝ := z ∘ Sum.inl
  let v : κ → ℝ := z ∘ Sum.inr
  have hz : Sum.elim u v=z := Sum.elim_comp_inl_inr z
  have he : (fun i : ι ⊕ κ => eval z (substFirst f i))=Sum.elim (f u) v := by
    funext i
    rcases i with i | j
    · have hu := congrArg (fun w : μ → ℝ => f w i) (coord_sum u)
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hu
      simp only [substFirst,Sum.elim_inl,map_sum,smul_eq_C_mul,map_mul,eval_C,eval_X]
      exact (Finset.sum_congr rfl (fun j _ =>
        mul_comm (f (Pi.single j 1) i) (u j))).trans hu
    · simp [substFirst,v]
  have hC : (eval z).comp (algebraMap ℝ (Poly (μ ⊕ κ))) = RingHom.id ℝ := by
    ext c
    simp
  calc
    eval z (arrayOutput (pull A f) k) =
        eval (Sum.elim u v) (arrayOutput (pull A f) k) := by rw [hz]
    _ = arrayEval A (f u) v k := by rw [arrayOutput_eval,arrayEval_pull]
    _ = eval (Sum.elim (f u) v) (arrayOutput A k) := (arrayOutput_eval A (f u) v k).symm
    _ = eval z (aeval (substFirst f) (arrayOutput A k)) := by
      rw [aeval_eq_eval₂Hom,map_eval₂Hom,he,hC]
      rfl

theorem length_pull_le (X : ι → κ → Ω → ℝ)
    (f : (μ → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    lengthScore (arrayOutput (pull X f)) ≤ lengthScore (arrayOutput X) := by
  have h : arrayOutput (pull X f) = fun k => aeval (substFirst f) (arrayOutput X k) :=
    funext (arrayOutput_pull X f)
  rw [h]
  apply length_substitution_le (arrayOutput_computable X)
  intro i
  rcases i with i | j
  · exact (workspace []).sum_mem fun j _ => (workspace []).smul_mem _ (input_mem _ _)
  · exact input_mem _ _

end Coordinates

#print axioms length_substitution_le
#print axioms length_pull_le

end KruskalLength
