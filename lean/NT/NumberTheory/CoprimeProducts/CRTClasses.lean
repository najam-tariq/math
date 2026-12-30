import NT.NumberTheory.CoprimeProducts.Covering
import NT.NumberTheory.CoprimeProducts.Rectangles

namespace McNewSetty

open Finset
open scoped Finset BigOperators

variable {m n a b : ℕ}

theorem crt_fst (hc : m.Coprime n) (x : ZMod (m*n)) :
    (ZMod.chineseRemainder hc x).1=ZMod.castHom (Nat.dvd_mul_right m n) (ZMod m) x := by
  exact DFunLike.congr_fun (RingHom.ext_zmod
    ((RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hc).toRingHom)
    (ZMod.castHom (Nat.dvd_mul_right m n) (ZMod m))) x

theorem crt_snd (hc : m.Coprime n) (x : ZMod (m*n)) :
    (ZMod.chineseRemainder hc x).2=ZMod.castHom (Nat.dvd_mul_left n m) (ZMod n) x := by
  exact DFunLike.congr_fun (RingHom.ext_zmod
    ((RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hc).toRingHom)
    (ZMod.castHom (Nat.dvd_mul_left n m) (ZMod n))) x

/-- A factor division and the full CRT comparison describe the same pair
of residues, by uniqueness of ring maps out of ZMod. -/
theorem crt_project (hmn : m.Coprime n) (hab : a.Coprime b)
    (ha : a∣m) (hb : b∣n) (x : ZMod (m*n)) :
    ZMod.chineseRemainder hab (ZMod.castHom (Nat.mul_dvd_mul ha hb) (ZMod (a*b)) x) =
      (ZMod.castHom ha (ZMod a) (ZMod.chineseRemainder hmn x).1,
       ZMod.castHom hb (ZMod b) (ZMod.chineseRemainder hmn x).2) := by
  ext
  · exact DFunLike.congr_fun (RingHom.ext_zmod
      ((RingHom.fst (ZMod a) (ZMod b)).comp ((ZMod.chineseRemainder hab).toRingHom.comp
        (ZMod.castHom (Nat.mul_dvd_mul ha hb) (ZMod (a*b)))))
      ((ZMod.castHom ha (ZMod a)).comp ((RingHom.fst (ZMod m) (ZMod n)).comp
        (ZMod.chineseRemainder hmn).toRingHom))) x
  · exact DFunLike.congr_fun (RingHom.ext_zmod
      ((RingHom.snd (ZMod a) (ZMod b)).comp ((ZMod.chineseRemainder hab).toRingHom.comp
        (ZMod.castHom (Nat.mul_dvd_mul ha hb) (ZMod (a*b)))))
      ((ZMod.castHom hb (ZMod b)).comp ((RingHom.snd (ZMod m) (ZMod n)).comp
        (ZMod.chineseRemainder hmn).toRingHom))) x

theorem residueFiber_crt_mem [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (ha : a∣m) (hb : b∣n) (x r : ZMod (m*n)) :
    x ∈ residueFiber (Nat.mul_dvd_mul ha hb)
        (ZMod.castHom (Nat.mul_dvd_mul ha hb) (ZMod (a*b)) r) ↔
      (ZMod.chineseRemainder hmn x).1 ∈ residueFiber ha
          (ZMod.castHom ha (ZMod a) (ZMod.chineseRemainder hmn r).1) ∧
      (ZMod.chineseRemainder hmn x).2 ∈ residueFiber hb
          (ZMod.castHom hb (ZMod b) (ZMod.chineseRemainder hmn r).2) := by
  let e := ZMod.chineseRemainder ((hmn.coprime_dvd_left ha).coprime_dvd_right hb)
  simp only [mem_residueFiber]
  rw [← e.injective.eq_iff]
  change ZMod.chineseRemainder _ _ = ZMod.chineseRemainder _ _ ↔ _
  rw [crt_project hmn,crt_project hmn,Prod.mk.injEq]

theorem residueFiber_left_mem [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (ha : a∣m) (x r : ZMod (m*n)) :
    x ∈ residueFiber (ha.trans (Nat.dvd_mul_right m n))
        (ZMod.castHom (ha.trans (Nat.dvd_mul_right m n)) (ZMod a) r) ↔
      (ZMod.chineseRemainder hmn x).1 ∈ residueFiber ha
          (ZMod.castHom ha (ZMod a) (ZMod.chineseRemainder hmn r).1) := by
  simp only [mem_residueFiber,crt_fst]
  change _ ↔ ((ZMod.castHom ha (ZMod a)).comp (ZMod.castHom (Nat.dvd_mul_right m n) (ZMod m))) x =
    ((ZMod.castHom ha (ZMod a)).comp (ZMod.castHom (Nat.dvd_mul_right m n) (ZMod m))) r
  rw [ZMod.castHom_comp]

theorem residueFiber_right_mem [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (hb : b∣n) (x r : ZMod (m*n)) :
    x ∈ residueFiber (hb.trans (Nat.dvd_mul_left n m))
        (ZMod.castHom (hb.trans (Nat.dvd_mul_left n m)) (ZMod b) r) ↔
      (ZMod.chineseRemainder hmn x).2 ∈ residueFiber hb
          (ZMod.castHom hb (ZMod b) (ZMod.chineseRemainder hmn r).2) := by
  simp only [mem_residueFiber,crt_snd]
  change _ ↔ ((ZMod.castHom hb (ZMod b)).comp (ZMod.castHom (Nat.dvd_mul_left n m) (ZMod n))) x =
    ((ZMod.castHom hb (ZMod b)).comp (ZMod.castHom (Nat.dvd_mul_left n m) (ZMod n))) r
  rw [ZMod.castHom_comp]

def leftDivisor [NeZero m] [NeZero n] (d : ActiveDivisor m) : ActiveDivisor (m*n) :=
  ⟨d.val,mem_activeDivisors_iff.mpr ⟨(mem_activeDivisors_iff.mp d.property).1,
    d.dvd.trans (Nat.dvd_mul_right m n),NeZero.ne _⟩⟩

def rightDivisor [NeZero m] [NeZero n] (d : ActiveDivisor n) : ActiveDivisor (m*n) :=
  ⟨d.val,mem_activeDivisors_iff.mpr ⟨(mem_activeDivisors_iff.mp d.property).1,
    d.dvd.trans (Nat.dvd_mul_left n m),NeZero.ne _⟩⟩

def mixedDivisor [NeZero m] [NeZero n] (d : ActiveDivisor m) (e : ActiveDivisor n) :
    ActiveDivisor (m*n) :=
  ⟨d.val*e.val,mem_activeDivisors_iff.mpr ⟨fun h =>
    (mem_activeDivisors_iff.mp d.property).1 (Nat.eq_one_of_mul_eq_one_right h),
    Nat.mul_dvd_mul d.dvd e.dvd,NeZero.ne _⟩⟩

theorem activeDivisor_cases [NeZero m] [NeZero n] (hc : m.Coprime n)
    (t : ActiveDivisor (m*n)) :
    (∃ d, t=leftDivisor (n:=n) d) ∨ (∃ e, t=rightDivisor (m:=m) e) ∨
      ∃ d e, t=mixedDivisor d e := by
  let a := t.val.gcd m
  let b := t.val.gcd n
  have he : a*b=t.val := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr t.dvd
  have ha : a∣m := Nat.gcd_dvd_right _ _
  have hb : b∣n := Nat.gcd_dvd_right _ _
  have ht := (mem_activeDivisors_iff.mp t.property).1
  by_cases hA : a=1
  · have hB : b≠1 := by intro hB; apply ht; simpa [hA,hB] using he.symm
    refine Or.inr (Or.inl ⟨⟨b,mem_activeDivisors_iff.mpr ⟨hB,hb,NeZero.ne _⟩⟩,?_⟩)
    apply Subtype.ext
    simpa [rightDivisor,hA] using he.symm
  by_cases hB : b=1
  · refine Or.inl ⟨⟨a,mem_activeDivisors_iff.mpr ⟨hA,ha,NeZero.ne _⟩⟩,?_⟩
    apply Subtype.ext
    simpa [leftDivisor,hB] using he.symm
  · refine Or.inr (Or.inr ⟨⟨a,mem_activeDivisors_iff.mpr ⟨hA,ha,NeZero.ne _⟩⟩,
        ⟨b,mem_activeDivisors_iff.mpr ⟨hB,hb,NeZero.ne _⟩⟩,?_⟩)
    exact Subtype.ext he.symm

def leftChoices [NeZero m] [NeZero n] (hc : m.Coprime n) (c : CoverSystem (m*n)) :
    CoverSystem m := fun d => (ZMod.chineseRemainder hc (c (leftDivisor d))).1

def rightChoices [NeZero m] [NeZero n] (hc : m.Coprime n) (c : CoverSystem (m*n)) :
    CoverSystem n := fun d => (ZMod.chineseRemainder hc (c (rightDivisor d))).2

#print axioms residueFiber_crt_mem
#print axioms activeDivisor_cases

end McNewSetty
