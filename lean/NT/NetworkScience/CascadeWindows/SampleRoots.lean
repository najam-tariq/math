import NT.NetworkScience.CascadeWindows.Samples
import NT.NetworkScience.CascadeWindows.ResponseCalc

open Set Finset

namespace Watts

structure SampleRoots {L : Law} {m : ℕ} (S : Samples L m) where
  points : Fin m → ℝ
  increasing : StrictMono points
  between : ∀ i, points i ∈ Set.Ioo (S.values i.castSucc) (S.values i.succ)
  root : ∀ i, response L (points i) = 1

theorem Samples.haveRoots {L : Law} {m : ℕ} (S : Samples L m) :
    Nonempty (SampleRoots S) := by
  have hs (i : Fin m) :
      (response L (S.values i.castSucc) < 1 ∧ 1 < response L (S.values i.succ)) ∨
      (response L (S.values i.succ) < 1 ∧ 1 < response L (S.values i.castSucc)) := by
    have h₁ := S.sign i.castSucc
    have h₂ := S.sign i.succ
    change SignAt L i.val (S.values i.castSucc) at h₁
    change SignAt L (i.val+1) (S.values i.succ) at h₂
    have he : Even (i.val+1) ↔ ¬ Even i.val :=
      Nat.even_add_one
    by_cases h : Even i.val
    · have hh : ¬ Even (i.val+1) := fun h' => he.mp h' h
      exact Or.inl ⟨by simpa only [SignAt,if_pos h] using h₁,
        by simpa only [SignAt,if_neg hh] using h₂⟩
    · have hh : Even (i.val+1) := he.mpr h
      exact Or.inr ⟨by simpa only [SignAt,if_pos hh] using h₂,
        by simpa only [SignAt,if_neg h] using h₁⟩
  have hg (i : Fin m) := root_between (response_continuous L)
    (S.increasing i.castSucc_lt_succ) (hs i)
  choose x hx hr using hg
  refine ⟨⟨x,?_,hx,hr⟩⟩
  intro i j hij
  have hc : i.succ ≤ j.castSucc := by
    change i.val+1 ≤ j.val
    exact Nat.succ_le_of_lt hij
  exact (hx i).2.trans_le ((S.increasing.monotone hc).trans (hx j).1.le)

theorem SampleRoots.positive {L : Law} {m : ℕ} {S : Samples L m} (X : SampleRoots S)
    (i : Fin m) : 0 < X.points i := (S.positive i.castSucc).trans (X.between i).1

theorem SampleRoots.series_roots {L : Law} {m : ℕ} {S : Samples L m} (X : SampleRoots S)
    (i : Fin m) : 0 < X.points i ∧ expSeries (coeff L) (X.points i)=0 :=
  ⟨X.positive i,(is_response_root _ _).mpr (X.root i)⟩

theorem coefficient_zero (L : Law) : coeff L 0 < 0 := by norm_num [coeff]
theorem coefficient_one (L : Law) : coeff L 1 ≤ 0 := by
  have h := (vulnerability_bounds L (k := 2) (by decide)).2
  norm_num [coeff]
  linarith

theorem SampleRoots.all_roots {L : Law} {m : ℕ} {S : Samples L m}
    (X : SampleRoots S) {ks : List ℕ} (cover : PlateauCover (coeff L) 1 ks)
    (hlen : 2*ks.length ≤ m) :
    ∀ t, 0 < t → (response L t=1 ↔ ∃ i, t=X.points i) := by
  classical
  intro t ht
  constructor
  · intro he
    by_contra hnone
    let s := Finset.univ.image X.points
    have hn : t ∉ s := by
      intro hm
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
      exact hnone ⟨i,hi.symm⟩
    have hs : (insert t s).card = m+1 := by
      rw [card_insert_of_notMem hn,card_image_of_injective _ X.increasing.injective,
        card_univ,Fintype.card_fin]
    apply cover_no_excess (coeff_bound L) cover (coefficient_zero L) (coefficient_one L)
    apply orderedZeros_of_finite (insert t s) (show 2*ks.length+1 ≤ (insert t s).card by omega)
    intro y hy
    rcases mem_insert.mp hy with rfl | hi
    · exact ⟨ht,(is_response_root L _).mpr he⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      exact X.series_roots i
  · rintro ⟨i,rfl⟩
    exact X.root i

theorem SampleRoots.simple {L : Law} {m : ℕ} {S : Samples L (m+1)}
    (X : SampleRoots S) {ks : List ℕ} (cover : PlateauCover (coeff L) 1 ks)
    (hlen : 2*ks.length ≤ m+1) (i : Fin (m+1)) :
    deriv (response L) (X.points i) ≠ 0 := by
  intro h
  have hresponse : HasDerivAt (response L) 0 (X.points i) := by
    rw [← h]
    exact (response_differentiableAt _ _).hasDerivAt
  have hn := (Real.hasDerivAt_exp (X.points i)).mul (hresponse.sub_const 1)
  have he : (fun y => Real.exp y*(response L y-1)) = expSeries (coeff L) :=
    funext (fun y => (response_numerator L y).symm)
  change HasDerivAt (fun y => Real.exp y*(response L y-1)) _ (X.points i) at hn
  rw [he,X.root i] at hn
  have hzero : HasDerivAt (expSeries (coeff L)) 0 (X.points i) := by simpa using hn
  exact cover_saturated_not_stationary (coeff_bound L) cover (coefficient_zero L)
    (coefficient_one L) hlen X.points X.increasing X.series_roots i
    ((hasDerivAt_expSeries (coeff_bound L) _).unique hzero)

#print axioms SampleRoots.all_roots
#print axioms SampleRoots.simple

end Watts
