import NT.GeometryAndTopology.TraceIndecomposability.Words
import NT.GeometryAndTopology.TraceIndecomposability.Surface

namespace FGTrace

variable {I R : Type*} [DecidableEq I] [CommRing R]

/-- Data provided by one marked rank-two shear chart. The geometric inputs
are the shear pullback, the turn products for the three cuffs, and their
edge paths up to the basepoint conjugations. The data do not assert
positivity or integer exponents for the proposed summands. -/
structure ShearChart (I R : Type*) [DecidableEq I] [CommRing R] (x y z : R) where
  embed : Laurent I →+* R
  embed_injective : Function.Injective embed
  a : List (Letter I)
  b : List (Letter I)
  c : List (Letter I)
  edgePath : SurfaceGroup →* FreeGroup I
  baseA : FreeGroup I
  baseB : FreeGroup I
  baseC : FreeGroup I
  path_a : pathWord a = baseA * edgePath cuffA * baseA⁻¹
  path_b : pathWord b = baseB * edgePath cuffB * baseB⁻¹
  path_c : pathWord c = baseC * edgePath cuffC * baseC⁻¹
  trace_a : embed (traceWord a) = x
  trace_b : embed (traceWord b) = y
  trace_c : embed (traceWord c) = z

theorem edgeParity_conj (a g : FreeGroup I) : edgeParity (g * a * g⁻¹) = edgeParity a := by
  rw [map_mul,map_mul,map_inv]
  calc
    _ = (edgeParity g * (edgeParity g)⁻¹) * edgeParity a := by ac_rfl
    _ = _ := by simp

theorem ShearChart.pants_parity {x y z : R} (T : ShearChart I R x y z) :
    wordParity T.a + wordParity T.b + wordParity T.c = 0 := by
  rw [← edgeParity_word, ← edgeParity_word, ← edgeParity_word,
    T.path_a, T.path_b, T.path_c, edgeParity_conj, edgeParity_conj, edgeParity_conj]
  let h := edgeParity.comp T.edgePath
  have H : h (cuffA * cuffB * cuffC) = h 1 := congrArg h pants_relation
  rw [map_mul,map_mul,map_one] at H
  exact congrArg Multiplicative.toAdd H

omit [DecidableEq I] in
theorem positive_two : Positive (2 : Laurent I) := by
  rw [← one_add_one_eq_two]
  exact positive_add positive_one positive_one

omit [DecidableEq I] in
theorem homogeneous_two : Homogeneous 0 (2 : Laurent I) := by
  simpa only [one_add_one_eq_two] using (homogeneous_add (I := I) homogeneous_one homogeneous_one)

omit [DecidableEq I] in
theorem positive_square {f : Laurent I} (h : Positive f) : Positive (f^2) := by
  rw [pow_two]
  exact positive_mul h h

omit [DecidableEq I] in
theorem homogeneous_square {f : Laurent I} {p : Parity I} (h : Homogeneous p f) :
    Homogeneous 0 (f^2) := by
  rw [pow_two, ← parity_self_add p]
  exact homogeneous_mul h h

theorem word_first_positive (a c : List (Letter I)) :
    Positive (first (traceWord a) (traceWord c)) := by
  unfold first
  exact positive_mul (positive_square (traceWord_positive a))
    (positive_square (traceWord_positive c))

theorem word_first_even (a c : List (Letter I)) :
    Homogeneous 0 (first (traceWord a) (traceWord c)) := by
  unfold first
  simpa using homogeneous_mul (homogeneous_square (traceWord_homogeneous a))
    (homogeneous_square (traceWord_homogeneous c))

theorem word_second_positive (a b c : List (Letter I)) :
    Positive (second (traceWord a) (traceWord b) (traceWord c)) := by
  unfold second
  refine positive_add (positive_add ?_ (traceWord_square_positive b)) ?_
  · exact positive_mul (positive_mul (positive_square (traceWord_positive a))
      (traceWord_square_positive a)) (positive_square (traceWord_positive b))
  · exact positive_mul (positive_mul positive_two (positive_add (traceWord_square_positive a)
      positive_one)) (positive_mul (positive_mul (traceWord_positive a)
      (traceWord_positive b)) (traceWord_positive c))

theorem word_second_even (a b c : List (Letter I))
    (h : wordParity a + wordParity b + wordParity c = 0) :
    Homogeneous 0 (second (traceWord a) (traceWord b) (traceWord c)) := by
  have hprod : Homogeneous 0 (traceWord a * traceWord b * traceWord c) := by
    rw [← h]
    exact homogeneous_mul (homogeneous_mul (traceWord_homogeneous a)
      (traceWord_homogeneous b)) (traceWord_homogeneous c)
  have hmul {f g : Laurent I} (hf : Homogeneous 0 f) (hg : Homogeneous 0 g) :
      Homogeneous 0 (f*g) := by simpa using homogeneous_mul hf hg
  unfold second
  refine homogeneous_add (homogeneous_add ?_ (traceWord_square_homogeneous b)) ?_
  · exact hmul (hmul (homogeneous_square (traceWord_homogeneous a))
      (traceWord_square_homogeneous a)) (homogeneous_square (traceWord_homogeneous b))
  · exact hmul (hmul homogeneous_two (homogeneous_add (traceWord_square_homogeneous a)
      homogeneous_one)) hprod

theorem word_first_atOnes (a c : List (Letter I)) :
    0 < atOnes (first (traceWord a) (traceWord c)) := by
  have ha : 0 < atOnes (traceWord a) := lt_of_lt_of_le (by decide) (traceWord_atOnes a)
  have hc : 0 < atOnes (traceWord c) := lt_of_lt_of_le (by decide) (traceWord_atOnes c)
  unfold first
  rw [map_mul,map_pow,map_pow]
  exact mul_pos (pow_pos ha _) (pow_pos hc _)

theorem word_second_atOnes (a b c : List (Letter I)) :
    0 < atOnes (second (traceWord a) (traceWord b) (traceWord c)) := by
  have ha := traceWord_atOnes a
  have hb := traceWord_atOnes b
  have hc := traceWord_atOnes c
  have ha₂ := pow_le_pow_left₀ (show (0 : ℤ) ≤ 2 by decide) ha 2
  have hb₂ := pow_le_pow_left₀ (show (0 : ℤ) ≤ 2 by decide) hb 2
  norm_num at ha₂ hb₂
  have hpa : 0 ≤ (atOnes (traceWord a))^2 - 2 := by omega
  have hpb : 0 < (atOnes (traceWord b))^2 - 2 := by omega
  unfold second
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat]
  have h₁ := mul_nonneg (mul_nonneg (sq_nonneg (atOnes (traceWord a))) hpa)
    (sq_nonneg (atOnes (traceWord b)))
  have h₂ := mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ 2 by decide)
    (add_nonneg hpa (show (0 : ℤ) ≤ 1 by decide)))
    (mul_nonneg (mul_nonneg (show 0 ≤ atOnes (traceWord a) by omega)
      (show 0 ≤ atOnes (traceWord b) by omega)) (show 0 ≤ atOnes (traceWord c) by omega))
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos h₁ hpb) h₂

theorem ShearChart.first_integral {x y z : R} (T : ShearChart I R x y z) :
    ∃ q : Laurent I, Positive q ∧ T.embed (doubleLaurent q) = first x z := by
  obtain ⟨q,hq,h⟩ := descend (word_first_positive T.a T.c) (word_first_even T.a T.c)
  refine ⟨q,hq,?_⟩
  rw [h]
  simp [first,T.trace_a,T.trace_c]

theorem ShearChart.second_integral {x y z : R} (T : ShearChart I R x y z) :
    ∃ q : Laurent I, Positive q ∧ T.embed (doubleLaurent q) = second x y z := by
  obtain ⟨q,hq,h⟩ := descend (word_second_positive T.a T.b T.c)
    (word_second_even T.a T.b T.c T.pants_parity)
  refine ⟨q,hq,?_⟩
  rw [h]
  simp [second,T.trace_a,T.trace_b,T.trace_c,map_ofNat]

theorem ShearChart.first_ne_zero {x y z : R} (T : ShearChart I R x y z) : first x z ≠ 0 := by
  intro h
  have eq : T.embed (first (traceWord T.a) (traceWord T.c)) = T.embed 0 := by
    simp [first,T.trace_a,T.trace_c]
    exact h
  have hz := congrArg atOnes (T.embed_injective eq)
  rw [map_zero] at hz
  exact (ne_of_gt (word_first_atOnes T.a T.c)) hz

theorem ShearChart.second_ne_zero {x y z : R} (T : ShearChart I R x y z) : second x y z ≠ 0 := by
  intro h
  have eq : T.embed (second (traceWord T.a) (traceWord T.b) (traceWord T.c)) = T.embed 0 := by
    simp [second,T.trace_a,T.trace_b,T.trace_c,map_ofNat]
    exact h
  have hz := congrArg atOnes (T.embed_injective eq)
  rw [map_zero] at hz
  exact (ne_of_gt (word_second_atOnes T.a T.b T.c)) hz

#print axioms ShearChart.second_integral

end FGTrace
