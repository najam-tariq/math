import NT.MathematicalPhysics.KitaevSquares.Cycle

namespace LocalSquares

open Finset
open scoped BigOperators

noncomputable section

def orientMean {m : ℕ} (f : Spin m → ℝ) (s : Spin m) : ℝ :=
  (f s + f (flip s true))/2

def sectorTest {m : ℕ} (f : Spin m → ℝ) (t : Sector m) : ℝ :=
  orientMean f (oneSpin (cut₀ t))+orientMean f (oneSpin (cut₁ t))+
    orientMean f (oneSpin (cut₂ t))-orientMean f (three t)

def signedTest {m : ℕ} (f : Spin m→ℝ) : ℝ :=
  (∑ t : Sector m, sectorTest f t)/(2*(4*m:ℕ))

theorem flip_twice {m : ℕ} (s : Spin m) (b : Bool) : flip (flip s b) b=s := by
  funext v; unfold flip; cases s v <;> cases b <;> rfl

theorem orientMean_flip {m : ℕ} (f : Spin m→ℝ) (s : Spin m) (b : Bool) :
    orientMean f (flip s b)=orientMean f s := by
  cases b
  · have h : flip s false=s := by funext i; simp [flip]
    rw [h]
  · rw [orientMean,flip_twice,orientMean]
    ring

theorem sector_congr_arc {m : ℕ} (f : Spin m→ℝ) (t : Sector m) (s : V m) (l : ℕ)
    (hl : l≤4*m) (hlocal : ∀ a b : Spin m, (∀ v ∈ arcVertices s l, a v=b v) → f a=f b)
    (hn : ∀ a, 0≤f a) : 0≤sectorTest f t := by
  have hmean_nonneg (a : Spin m) : 0≤orientMean f a :=
    div_nonneg (add_nonneg (hn _) (hn _)) (by norm_num)
  have hMean (a : Spin m) (o : Bool) (h : ∀ v ∈ arcVertices s l, three t v=flip a o v) :
      orientMean f (three t) = orientMean f a := by
    unfold orientMean
    rw [hlocal _ _ h,hlocal (flip (three t) true) (flip (flip a o) true)
      (fun v hv=>congrArg (fun b=>Bool.xor b true) (h v hv))]
    exact (orientMean_flip f a o)
  rcases three_agrees_with_one t s l hl with h₀|h₁|h₂
  · obtain ⟨o,ho⟩ := h₀
    rw [sectorTest,hMean _ o ho]
    linarith [hmean_nonneg (oneSpin (cut₁ t)),hmean_nonneg (oneSpin (cut₂ t))]
  · obtain ⟨o,ho⟩ := h₁
    rw [sectorTest,hMean _ o ho]
    linarith [hmean_nonneg (oneSpin (cut₀ t)),hmean_nonneg (oneSpin (cut₂ t))]
  · obtain ⟨o,ho⟩ := h₂
    rw [sectorTest,hMean _ o ho]
    linarith [hmean_nonneg (oneSpin (cut₀ t)),hmean_nonneg (oneSpin (cut₁ t))]

theorem signedTest_nonneg {m : ℕ} (f : Spin m→ℝ) (s : V m) (l : ℕ)
    (hl : l≤4*m) (hlocal : ∀ a b : Spin m, (∀ v ∈ arcVertices s l, a v=b v) → f a=f b)
    (hn : ∀ a, 0≤f a) : 0≤signedTest f := by
  unfold signedTest
  exact div_nonneg (sum_nonneg (fun t _=>sector_congr_arc f t s l hl hlocal hn)) (by positivity)

theorem signedTest_add {m : ℕ} (f g : Spin m→ℝ) :
    signedTest (fun s=>f s+g s)=signedTest f+signedTest g := by
  have he (t : Sector m) : sectorTest (fun s=>f s+g s) t=sectorTest f t+sectorTest g t := by
    unfold sectorTest orientMean
    ring
  simp only [signedTest,he,sum_add_distrib,add_div]

theorem signedTest_smul {m : ℕ} (c : ℝ) (f : Spin m→ℝ) :
    signedTest (fun s=>c*f s)=c*signedTest f := by
  have he (t : Sector m) : sectorTest (fun s=>c*f s) t=c*sectorTest f t := by
    unfold sectorTest orientMean; ring
  simp only [signedTest,he,←mul_sum,mul_div_assoc]

theorem signedTest_sub {m : ℕ} (f g : Spin m→ℝ) :
    signedTest (fun s=>f s-g s)=signedTest f-signedTest g := by
  simp only [sub_eq_add_neg]
  rw [signedTest_add,show (fun s=> -g s)=(fun s=> (-1:ℝ)*g s) by funext; ring,signedTest_smul]
  ring

theorem signedTest_const {m : ℕ} (hm : 0<m) (c : ℝ) : signedTest (fun _ : Spin m=>c)=c := by
  have he (t : Sector m) : sectorTest (fun _ : Spin m=>c) t=2*c := by
    unfold sectorTest orientMean; ring
  have hn : (0:ℝ)<(4*m:ℕ) := by exact_mod_cast (show 0<4*m by omega)
  simp only [signedTest,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem signedTest_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι→Spin m→ℝ) :
    signedTest (fun a=>∑ i∈s, f i a)=∑ i∈s, signedTest (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signedTest,sectorTest,orientMean]
  | insert i s hi ih => simp only [sum_insert hi,signedTest_add,ih]

theorem signedTest_bound {m : ℕ} {f : Spin m→ℝ} {b : ℝ}
    (h : ∀ s, |f s|≤b) : |signedTest f|≤2*b := by
  by_cases hm : m=0
  · subst m
    have hb := (abs_nonneg _).trans (h (fun _=>false))
    simp [signedTest,hb]
  have hn : (0:ℝ)<(4*m:ℕ) := by exact_mod_cast (show 0<4*m by omega)
  have havg (a : Spin m) : |orientMean f a|≤b := by
    unfold orientMean
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
    exact (abs_add_le _ _).trans (by linarith [h a,h (flip a true)])
  have hterm (t : Sector m) : |sectorTest f t|≤4*b := by
    apply abs_le.mpr
    have h₁ := abs_le.mp (havg (oneSpin (cut₀ t)))
    have h₂ := abs_le.mp (havg (oneSpin (cut₁ t)))
    have h₃ := abs_le.mp (havg (oneSpin (cut₂ t)))
    have h₄ := abs_le.mp (havg (three t))
    unfold sectorTest
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]
  unfold signedTest
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2*(4*m:ℕ)),div_le_iff₀ (by positivity)]
  have hs := sum_le_sum (fun t (_ : t∈(univ : Finset (Sector m)))=>hterm t)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact (abs_sum_le_sum_abs _ _).trans (hs.trans (by ring_nf; rfl))

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem bit_nonneg (b : Bool) : 0≤bit b := by cases b <;> norm_num [bit]

theorem bit_flip_mean {m : ℕ} (v : V m) (s : Spin m) :
    orientMean (fun a=>bit (a v)) s = 1/2 := by
  cases h : s v <;> norm_num [orientMean,flip,bit,h]

theorem signed_pin {m : ℕ} (hm : 0<m) (v : V m) :
    signedTest (fun a=>bit (a v))=1/2 := by
  have h (t : Sector m) : sectorTest (fun a=>bit (a v)) t =
      sectorTest (fun _ : Spin m=>1/2) t := by
    unfold sectorTest
    simp only [bit_flip_mean]
    unfold orientMean
    ring
  simpa only [signedTest,h] using signedTest_const hm (1/2)

theorem distinct_cuts {m : ℕ} (t : Sector m) :
    cut₀ t≠cut₁ t ∧ cut₀ t≠cut₂ t ∧ cut₁ t≠cut₂ t := by
  have hg := t.isLt
  refine ⟨fun h=>?_,fun h=>?_,fun h=>?_⟩ <;>
    have h' := congrArg Fin.val h <;> dsimp [cut₀,cut₁,cut₂] at h' <;> omega

theorem signed_bad {m : ℕ} (e : V m) :
    signedTest (fun a=>bit (bad a e))=0 := by
  have he (t : Sector m) : sectorTest (fun a=>bit (bad a e)) t=0 := by
    unfold sectorTest orientMean
    simp only [bad_flip,bad_oneSpin,three,bad_tripleSpin]
    have h := distinct_cuts t
    by_cases h₀ : cut₀ t=e
    · have h₁ : cut₁ t≠e := fun he=>h.1 (h₀.trans he.symm)
      have h₂ : cut₂ t≠e := fun he=>h.2.1 (h₀.trans he.symm)
      simp [h₀,h₁,h₂,bit]

    · by_cases h₁ : cut₁ t=e
      · have h₂ : cut₂ t≠e := fun he=>h.2.2 (h₁.trans he.symm)
        simp [h₀,h₁,h₂,bit]
      · by_cases h₂ : cut₂ t=e <;> simp [h₀,h₁,h₂,bit]
  simp only [signedTest,he,sum_const_zero,zero_div]

def pin {m : ℕ} (hm : 0<m) : V m := ⟨0,by omega⟩
def last {m : ℕ} (hm : 0<m) : V m := ⟨12*m-1,by omega⟩

def weight {m : ℕ} (e : V m) : ℝ := if lastEdge e then 1 else 2

def perimeterEnergy {m : ℕ} (hm : 0<m) (s : Spin m) : ℝ :=
  (∑ e : V m, weight e * bit (bad s e)) + bit (s (pin hm)) - 1

theorem signed_perimeter_energy {m : ℕ} (hm : 0<m) :
    signedTest (perimeterEnergy hm) = -(1/2) := by
  unfold perimeterEnergy
  rw [signedTest_sub,signedTest_add,signedTest_sum,signed_pin hm,signedTest_const hm]
  simp_rw [signedTest_smul,signed_bad,mul_zero,sum_const_zero]
  norm_num

theorem constant_perimeter_energy {m : ℕ} (hm : 0<m) (b : Bool) :
    perimeterEnergy hm (fun _=>b)=bit b := by
  have hb (e : V m) : bad (fun _=>b) e=lastEdge e := by
    cases b <;> simp [bad]
  have hs (e : V m) : weight e*bit (bad (fun _=>b) e) =
      if e=last hm then 1 else 0 := by
    have hlast : e.val+1=12*m ↔ e=last hm := by
      constructor
      · intro h; apply Fin.ext; dsimp [last]; omega
      · rintro rfl; dsimp [last]; omega
    simp only [hb,weight,bit,lastEdge,hlast]
    by_cases h : e=last hm <;> simp [h]
  simp only [perimeterEnergy,hs]
  rw [sum_ite_eq',if_pos (mem_univ _)]
  ring

theorem perimeter_gap {m : ℕ} (hm : 0<m) (s : Spin m) :
    (s=(fun _=>false) ∧ perimeterEnergy hm s=0) ∨ 1≤perimeterEnergy hm s := by
  classical
  by_cases h : ∃ e : V m, e.val+1<12*m ∧ bad s e=true
  · obtain ⟨e,he,hb⟩ := h
    apply Or.inr
    have hw : weight e * bit (bad s e)=2 := by
      simp [weight,lastEdge,show e.val+1≠12*m by omega,hb,bit]
    have hsum : weight e * bit (bad s e) ≤ ∑ i : V m, weight i*bit (bad s i) :=
      single_le_sum (fun i _=>mul_nonneg (by unfold weight; split <;> norm_num) (bit_nonneg _)) (mem_univ e)
    unfold perimeterEnergy
    linarith [bit_nonneg (s (pin hm))]
  · push_neg at h
    have hc (l : ℕ) : ∀ hl : l < 12*m, s ⟨l,hl⟩=s (pin hm) := by
      induction l with
      | zero => intro hl; rfl
      | succ l ih =>
        intro hl
        let e : V m := ⟨l,by omega⟩
        have hEq : bad s e=false := by
          have H := h e hl
          cases hb : bad s e
          · rfl
          · contradiction
        have hnext : next e=⟨l+1,hl⟩ := by
          apply Fin.ext; simp [next,e,hl]
        have hlst : lastEdge e=false := decide_eq_false (by change l+1≠12*m; omega)
        simp only [bad,hnext,hlst,Bool.xor_false] at hEq
        have hu : s e=s ⟨l+1,hl⟩ := by
          generalize s e=p at hEq ⊢
          generalize s ⟨l+1,hl⟩=q at hEq ⊢
          cases p <;> cases q <;> simp_all
        exact hu.symm.trans (ih (by omega))
    have cs (e : V m) : s e=s (pin hm) := hc e.val e.isLt
    have he : s=fun _=>s (pin hm) := funext cs
    cases hsv : s (pin hm)
    · have he' : s=fun _=>false := by simpa only [hsv] using he
      exact Or.inl ⟨he', by rw [he',constant_perimeter_energy]; rfl⟩
    · have he' : s=fun _=>true := by simpa only [hsv] using he
      exact Or.inr (by rw [he',constant_perimeter_energy]; exact le_rfl)

#print axioms signedTest_nonneg
#print axioms signed_perimeter_energy
#print axioms perimeter_gap
end
end LocalSquares
