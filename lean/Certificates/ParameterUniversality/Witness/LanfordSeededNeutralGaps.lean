import Witness.LanfordPhysicalNeutralGaps
import Witness.FirstContactSlope
import Witness.AfterMerger

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology

/-- A fixed seed for the physical family, including the neutral
old-period orbit at the first contact with multiplier -1 on the
same branch that is later strictly repelling. The maximal attracting
arc from the following center coalesces with this very branch. Its
join is the unique neutral contact in the open gap, with strictly
negative multiplier derivative. -/
theorem exists_seeded_physical_neutral_gaps :
    ∃ lam : ℝ, (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      Real.sqrt lam≠lam ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), 0<eps ∧ ∃ pStar∈Ioo (0:ℝ) 1,
        ∃ f critical cutoff, AppendixAShape f critical cutoff ∧ deriv (deriv f) critical<0 ∧
          ∃ (r : ℕ) (B : ℕ→ℝ), 0<r ∧ StrictMono B ∧ Tendsto B atTop (𝓝 pStar) ∧
            Tendsto (fun n : ℕ => (B (n+1)-B n)/(B (n+2)-B (n+1))) atTop (𝓝 (Real.sqrt lam)) ∧
            ∀ n, B n∈Ioo (0:ℝ) pStar ∧
              minimalPeriod (fun x => B n*f x) critical=r*2^n ∧
              firstNewAfter (fun p x => p*f x) critical (r*2^(n+1)) (B n) (B (n+1)) ∧
              (∃ δ>0, ∀ p∈Metric.ball (B n) δ, ∃ x : ℝ,
                minimalPeriod (fun y => p*f y) x=r*2^n ∧
                |deriv ((fun y => p*f y)^[r*2^n]) x|<1) ∧
              ∃ u∈Ioo (B n) (B (n+1)), ∃ z : ℝ,
                minimalPeriod (fun y => u*f y) z=r*2^n ∧
                HasDerivAt ((fun y => u*f y)^[r*2^n]) (-1) z ∧
                ∃ w∈Ioo u (B (n+1)), ∃ a X Y,
                  JoinedCycles f (r*2^n) critical (B n) (B (n+1)) a X Y ∧
                  u=a ∧ X u=z ∧
                  (∀ q∈Ioo (B n) (B (n+1)), cycleSlope f (r*2^n) (q,X q)= -1 → q=u) ∧
                  (∀ q∈Ioo a (B (n+1)), X q∈uIoo (Y q) (physicalCycleReturn f (r*2^n) (q,Y q)) ∧
                    cycleSlope f (r*2^n) (q,X q)< -1) ∧
                  HasDerivAt (fun q => cycleSlope f (r*2^n) (q,X q))
                    (contactSlope f (r*2^n) a (X a)) a ∧ contactSlope f (r*2^n) a (X a)<0 ∧
                  (∀ q∈Ico (B n) u, |deriv ((fun x => q*f x)^[r*2^n]) (X q)|<1) ∧
                  deriv ((fun x => w*f x)^[r*2^n]) (X w)< -1 ∧
                  HasDerivAt (fun q => deriv ((fun x => q*f x)^[r*2^n]) (X q))
                    (contactSlope f (r*2^n) u z) u ∧ contactSlope f (r*2^n) u z<0 ∧
                  ∃ y∈Ioo (0:ℝ) (X w), X w<((fun x => w*f x)^[r*2^n]) y ∧
                    minimalPeriod (fun x => w*f x) y=r*2^(n+1) ∧
                    deriv ((fun x => w*f x)^[r*2^(n+1)]) y≤1 := by
  obtain ⟨lam,hLo,hHi,hNe,hProfile⟩ := exists_physical_neutral_gaps
  refine ⟨lam,hLo,hHi,hNe,?_⟩
  filter_upwards [hProfile] with eps he
  obtain ⟨heps,pStar,hStar,f,x,c,hShape,hQuad,B,hT,hGap,hLate⟩ := he
  obtain ⟨N,hN⟩ := eventually_atTop.mp hLate
  let C := fun n => B (n+N)
  let r := (2:ℕ)^(N+33)
  have hr (n : ℕ) : r*2^n=2^(n+N+33) := by
    unfold r
    rw [←pow_add,show N+33+n=n+N+33 by omega]
  have hmono : StrictMono C := strictMono_nat_of_lt_succ (fun n => by
    simpa only [C,Nat.add_right_comm n 1 N] using (hN (n+N) (Nat.le_add_left _ _)).2.1)
  refine ⟨heps,pStar,hStar,f,x,c,hShape,hQuad,r,C,by unfold r; positivity,hmono,
    hT.comp (tendsto_add_atTop_nat N),?_,?_⟩
  · apply (hGap.comp (tendsto_add_atTop_nat N)).congr
    intro n
    simp only [comp_apply,gapRatio,gap,C,Nat.add_right_comm n 1 N,Nat.add_right_comm n 2 N,
      show ∀ j : ℕ, j+1+1=j+2 by omega]
  · intro n
    obtain ⟨hB,hord,hp,hWord,hfirst,hExclude,hneutral⟩ := hN (n+N) (Nat.le_add_left _ _)
    rw [hr n,hr (n+1),show n+1+N+33=n+N+34 by omega]
    have hSucc : C (n+1)=B (n+N+1) := by unfold C; rw [Nat.add_right_comm]
    rw [hSucc]
    have hback : BackwardContinuation f (2^(n+N+33)) x (B (n+N)) (B (n+N+1)) := by
      obtain ⟨_,_,_,_,hfirst',_,v,hv,_,_,_,w,hw,Z,hZ,hZb,_,hZper,_,hneg,hopp,_⟩ :=
        hN (n+N+1) (by omega)
      have hr1 := (hN (n+N+1+1) (by omega)).1.2.trans hStar.2
      exact backward_continuation hShape hB.1 hord ⟨hv.1.trans hw.1,hw.2⟩ hr1 hp hfirst hfirst'
        (hZ.mono (Icc_subset_Icc_right hw.2.le)) hZb
        (fun q hq => hZper q (Icc_subset_Icc_right hw.2.le hq)) hneg hopp
    have hInterior := interior_continuation (n:=n+N+32) hShape
      ⟨hB.1,hB.2.trans hStar.2⟩ hp (by rw [←pow_succ]; exact hfirst) hWord
      (hN (n+N+1) (by omega)).2.2.2.1 hback
    have hMerge := coalescing_branch (n:=n+N+32) hShape
      (hN (n+N+1) (by omega)).2.2.2.1 (by rw [←pow_succ]; exact hfirst) (fun t ht => (hExclude t ht).excludes) hInterior
    obtain ⟨u,hu,z,hz,hd,w,hw,X,hX,hc,he,hper,hatt,hrep,_,v,hv,_,hnegV,huniq⟩ := hneutral
    have hnxt := hN (n+N+1) (by omega)
    obtain ⟨a,U,V,J⟩ := join_cycles (n:=n+N+32) hShape hB.1 (hnxt.1.2.trans hStar.2) hp
      (by rw [←pow_succ]; exact hnxt.2.2.1) (by rw [←pow_succ]; exact hfirst)
      hWord hnxt.2.2.2.1 hMerge
    have hafter := J.after (n:=n+N+32) hShape hB.1 (hnxt.1.2.trans hStar.2)
      (by rw [←pow_succ]; exact hnxt.2.2.1) (by rw [←pow_succ]; exact hfirst)
      hnxt.2.2.2.1 hExclude
    have halign := J.old.agree hShape.smooth hord.le le_rfl hX hc hper
    have hsub : Icc (B (n+N)) w⊆Icc (B (n+N)) (B (n+N+1)) := Icc_subset_Icc_right hw.2.le
    have heq := halign.mono hsub
    have hu' : U u=z := (heq (show u∈Icc (B (n+N)) w from ⟨hu.1.le,hw.1.le⟩)).trans he
    have hAligned : ∀ t∈Ico (B (n+N)) u, |cycleSlope f (2^(n+N+33)) (t,U t)|<1 := by
      intro t ht
      rw [heq (show t∈Icc (B (n+N)) w from ⟨ht.1,(ht.2.trans hw.1).le⟩)]
      exact hatt t ht
    have hrep' : deriv ((fun x => w*f x)^[2^(n+N+33)]) (U w)< -1 := by
      rw [heq (right_mem_Icc.mpr (hu.1.trans hw.1).le)]
      exact hrep
    have hflip := hd.deriv
    rw [←hu'] at hflip
    have hU := J.old.cont.mono hsub
    have hPer (t : ℝ) (ht : t∈Icc (B (n+N)) w) := J.old.period t (hsub ht)
    have huV := huniq u hu (by rw [he]; exact hd.deriv)
    have huni (q : ℝ) (hq : q∈Ioo (B (n+N)) (B (n+N+1)))
        (h : cycleSlope f (2^(n+N+33)) (q,U q)= -1) : q=u := by
      rw [halign (Ioo_subset_Icc_self hq)] at h
      exact (huniq q hq h).trans huV.symm
    have hau := huni a J.interior J.neutral
    subst a
    subst v
    rw [←halign (Ioo_subset_Icc_self hu)] at hnegV
    have hdU := marked_contact_deriv hShape.smooth hu.1 hu.2 J.old.cont J.old.period hflip
    have hdZ := hdU
    rw [hu'] at hdZ
    have hnegZ := hnegV
    rw [hu'] at hnegZ
    have hpair := double_at_repelling_mark hShape
      (one_lt_pow₀ (by decide : (1:ℕ)<2) (by omega : n+N+33≠0))
      (hu.1.trans hw.1) hU J.old.center hPer hrep'
    exact ⟨hB,hp,hfirst,hShape.attracting_window_of_center (by positivity) hp,
      u,hu,z,hz,hd,w,hw,u,U,V,J,rfl,hu',huni,hafter,hdU,hnegV,hAligned,hrep',hdZ,hnegZ,hpair⟩

#print axioms exists_seeded_physical_neutral_gaps
end FeigenbaumTangency.LanfordFlipBox
