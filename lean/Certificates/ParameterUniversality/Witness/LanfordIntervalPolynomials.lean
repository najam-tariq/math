import Witness.LanfordDirectedIntervals
import Witness.LanfordResidualCertificate

namespace FeigenbaumTangency

open Polynomial
open scoped Polynomial BigOperators

abbrev LanfordPolyBox := List LanfordInterval

namespace LanfordPolyBox

/-- Coefficient enclosures, including zero padding. -/
def Encloses (p : LanfordPolyBox) (P : ℚ[X]) : Prop :=
  ∀ n, (p.getD n 0).Encloses (P.coeff n)

theorem coeff_zero_beyond {p : LanfordPolyBox} {P : ℚ[X]} (hp : p.Encloses P)
    {n : ℕ} (hn : p.length≤n) : P.coeff n=0 := by
  have h := hp n
  rw [List.getD_eq_default _ _ hn] at h
  exact LanfordInterval.eq_zero_of_zero_interval h

private def tabulate (N : ℕ) (f : ℕ→LanfordInterval) : LanfordPolyBox :=
  (List.range N).map f

private theorem tabulate_getD {N n : ℕ} (hn : n<N) (f) :
    (tabulate N f).getD n 0=f n := by
  unfold tabulate
  have h : n < ((List.range N).map f).length := by simpa using hn
  rw [List.getD_eq_getElem _ _ h,List.getElem_map,List.getElem_range]

def ofRationals (p : List ℚ) : LanfordPolyBox := p.map LanfordInterval.embed

theorem ofRationals_sound (p : List ℚ) : (ofRationals p).Encloses (lanfordListPolynomial p) := by
  intro n
  rw [lanfordListPolynomial_coeff,ofRationals]
  have h : LanfordInterval.embed 0=0 := by
    simp [LanfordInterval.embed]
  have he := List.getD_map (n:=n) p (0:ℚ) LanfordInterval.embed
  rw [h] at he
  rw [he]
  exact LanfordInterval.embed_sound _

theorem nil_sound : Encloses [] 0 := by
  intro n
  exact LanfordInterval.zero_sound

def add (p q : LanfordPolyBox) : LanfordPolyBox :=
  tabulate (max p.length q.length) (fun n => p.getD n 0+q.getD n 0)

def neg (p : LanfordPolyBox) : LanfordPolyBox := p.map LanfordInterval.neg

def scale (s : LanfordInterval) (p : LanfordPolyBox) : LanfordPolyBox :=
  p.map (s.mul ·)

theorem add_sound {p q : LanfordPolyBox} {P Q : ℚ[X]} (hp : p.Encloses P) (hq : q.Encloses Q) :
    (p.add q).Encloses (P+Q) := by
  intro n
  rw [coeff_add]
  by_cases hn : n < max p.length q.length
  · rw [add,tabulate_getD hn]
    exact LanfordInterval.add_sound (hp _) (hq _)
  · have hl : (p.add q).length≤n := by simpa [add,tabulate] using le_of_not_gt hn
    rw [List.getD_eq_default _ _ hl,coeff_zero_beyond hp ((le_max_left _ _).trans (le_of_not_gt hn)),
      coeff_zero_beyond hq ((le_max_right _ _).trans (le_of_not_gt hn)),add_zero]
    exact LanfordInterval.zero_sound

theorem neg_sound {p : LanfordPolyBox} {P : ℚ[X]} (hp : p.Encloses P) :
    p.neg.Encloses (-P) := by
  intro n
  rw [coeff_neg,neg]
  have hz : LanfordInterval.neg 0=0 := rfl
  rw [←hz,List.getD_map]
  exact LanfordInterval.neg_sound (hp _)

theorem scale_sound {p : LanfordPolyBox} {P : ℚ[X]} {s : LanfordInterval} {r : ℚ}
    (hs : s.Encloses r) (hp : p.Encloses P) :
    (p.scale s).Encloses (C r*P) := by
  intro n
  rw [coeff_C_mul,scale]
  have he := List.getD_map (n:=n) p (0:LanfordInterval) (s.mul ·)
  simp only [LanfordInterval.mul_zero] at he
  rw [he]
  exact LanfordInterval.mul_sound hs (hp _)

/-- Only indices that can carry a nonzero convolution term.
The low cut avoids reading the long zero-padded ends. -/
private def convIndices (m k n : ℕ) : List ℕ :=
  List.range' (n+1-k) (min (n+1) m-(n+1-k))

private theorem mem_convIndices {m k n i : ℕ} :
    i∈convIndices m k n ↔ i≤n ∧ i < m ∧ n-i < k := by
  unfold convIndices
  constructor
  · intro hi
    obtain ⟨j,hj,he⟩ := List.mem_range'.mp hi
    omega
  · rintro ⟨hi,him,hik⟩
    apply List.mem_range'.mpr
    refine ⟨i-(n+1-k),by omega,?_⟩
    omega

private def rawConv (p q : LanfordPolyBox) (n : ℕ) : LanfordInterval :=
  ((convIndices p.length q.length n).map (fun i =>
    (p.getD i 0).rawMul (q.getD (n-i) 0))).sum

def mul (p q : LanfordPolyBox) : LanfordPolyBox :=
  tabulate (p.length+q.length-1) (fun n => (rawConv p q n).roundRaw)

private theorem fst_list_sum (L : List LanfordInterval) : L.sum.1=(L.map Prod.fst).sum := by
  induction L with
  | nil => rfl
  | cons a as ih => exact congrArg (a.1+·) ih

private theorem snd_list_sum (L : List LanfordInterval) : L.sum.2=(L.map Prod.snd).sum := by
  induction L with
  | nil => rfl
  | cons a as ih => exact congrArg (a.2+·) ih

private theorem coeff_convolution_on_indices {p q : LanfordPolyBox} {P Q : ℚ[X]}
    (hp : p.Encloses P) (hq : q.Encloses Q) (n : ℕ) :
    (P*Q).coeff n = ∑ i ∈ (convIndices p.length q.length n).toFinset,
      P.coeff i*Q.coeff (n-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  apply Finset.sum_subset
  · intro i hi
    have h := mem_convIndices.mp (List.mem_toFinset.mp hi)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h.1)
  · intro i hi hi'
    have hin : i≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    by_cases hip : i<p.length
    · have hiq : q.length≤n-i := by
        by_contra! h
        exact hi' (List.mem_toFinset.mpr (mem_convIndices.mpr ⟨hin,hip,h⟩))
      simp only [coeff_zero_beyond hq hiq,mul_zero]
    · simp only [coeff_zero_beyond hp (Nat.le_of_not_gt hip),zero_mul]

theorem mul_sound {p q : LanfordPolyBox} {P Q : ℚ[X]} (hp : p.Encloses P) (hq : q.Encloses Q) :
    (p.mul q).Encloses (P*Q) := by
  intro n
  by_cases hn : n < p.length+q.length-1
  · rw [mul,tabulate_getD hn]
    have hNodup : (convIndices p.length q.length n).Nodup := by
      unfold convIndices
      exact List.nodup_range'
    apply LanfordInterval.roundRaw_sound
    · rw [rawConv,fst_list_sum,List.map_map,←List.sum_toFinset _ hNodup,Int.cast_sum,
        coeff_convolution_on_indices hp hq,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have h := (LanfordInterval.rawMul_sound (hp i) (hq (n-i))).1
      convert h using 1
      ring
    · rw [rawConv,snd_list_sum,List.map_map,←List.sum_toFinset _ hNodup,Int.cast_sum,
        coeff_convolution_on_indices hp hq,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have h := (LanfordInterval.rawMul_sound (hp i) (hq (n-i))).2
      convert h using 1
      ring
  · have hl : (p.mul q).length≤n := by simpa [mul,tabulate] using le_of_not_gt hn
    rw [List.getD_eq_default _ _ hl,coeff_convolution_on_indices hp hq]
    have he : (convIndices p.length q.length n).toFinset=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have h := mem_convIndices.mp (List.mem_toFinset.mp hi)
      omega
    rw [he,Finset.sum_empty]
    exact LanfordInterval.zero_sound

/-- Horner evaluation of the center's exact coefficient list
at an interval-enclosed polynomial. -/
def comp (p : List ℚ) (q : LanfordPolyBox) : LanfordPolyBox :=
  p.foldr (fun b acc => (ofRationals [b]).add (q.mul acc)) []

theorem comp_sound (p : List ℚ) {q : LanfordPolyBox} {Q : ℚ[X]}
    (hq : q.Encloses Q) : (comp p q).Encloses ((lanfordListPolynomial p).comp Q) := by
  induction p with
  | nil => simpa only [comp,List.foldr_nil,lanfordListPolynomial,zero_comp] using nil_sound
  | cons a p ih =>
    have hh := add_sound (ofRationals_sound [a]) (mul_sound hq ih)
    have hc : lanfordListPolynomial [a] = C a := by simp [lanfordListPolynomial]
    change ((ofRationals [a]).add (q.mul (comp p q))).Encloses ((C a+X*lanfordListPolynomial p).comp Q)
    simpa only [hc,add_comp,C_comp,mul_comp,X_comp] using hh

#print axioms LanfordPolyBox.mul_sound
#print axioms LanfordPolyBox.comp_sound

end LanfordPolyBox
end FeigenbaumTangency
