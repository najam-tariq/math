import Witness.StrictPairOrbit
import Witness.AppendixAShape

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

variable {g f : ℝ→ℝ} {p c d x : ℝ} {k : ℕ}

theorem PairedSides.avoid (h : PairedSides g c x k) (hk : 0<k)
    (hp : IsPeriodicPt g (k*2) x) (j : ℕ) : (g^[j]) x≠c := by
  rw [←hp.iterate_mod_apply j]
  let i := j%(k*2)
  have hi : i<k*2 := Nat.mod_lt _ (by omega)
  change (g^[i]) x≠c
  intro he
  rcases lt_or_ge i k with hlt|hle
  · exact h i hlt (he ▸ left_mem_uIcc)
  · apply h (i-k) (by omega)
    rw [Nat.sub_add_cancel hle,he]
    exact right_mem_uIcc

/-- Every noncritical cycle of period at least two in [0,1] is strictly
between the second and first critical images. The minimum has to arrive
from the descending side; otherwise its own image could not exceed it. -/
theorem pair_trapped (H : AppendixAShape f c d) (hp : p∈Ioo (0:ℝ) 1)
    (hk : 0<k) (hx : x∈Icc (0:ℝ) 1)
    (hper : minimalPeriod (fun z => p*f z) x=k*2)
    (hs : PairedSides (fun z => p*f z) c x k) :
    x∈Ioo (p*f (p*f c)) (p*f c) := by
  let F := fun z => p*f z
  let N := k*2
  let u := fun j => (F^[j]) x
  have hN : 1<N := by unfold N; omega
  have hP : IsPeriodicPt F N x := by rw [show N=minimalPeriod F x from hper.symm]; exact isPeriodicPt_minimalPeriod _ _
  have hav (i : ℕ) : u i≠c := hs.avoid hk hP i
  have hstep (i : ℕ) : u (i+1)=F (u i) := iterate_succ_apply' _ _ _
  have hu (i : ℕ) : u i∈Icc (0:ℝ) 1 := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [hstep]
      have h0 : 0≤f (u i) := by
        rcases ih.1.eq_or_lt with e|e
        · rw [←e,H.left_zero]
        rcases ih.2.eq_or_lt with e'|e'
        · rw [e',H.right_zero]
        exact (H.interior_positive _ ⟨e,e'⟩).le
      exact ⟨mul_nonneg hp.1.le h0,(mul_le_of_le_one_right hp.1.le
        (H.strict_peak _ ih (hav i)).le).trans hp.2.le⟩
  have hpre (i : ℕ) : F (u (i+N-1))=u i := by
    rw [←hstep,show i+N-1+1=i+N by omega]
    unfold u
    rw [iterate_add_apply,hP.eq]
  have hub (i : ℕ) : u i<p := by
    have h := mul_lt_mul_of_pos_left (H.strict_peak _ (hu (i+N-1)) (hav _)) hp.1
    exact (hpre i).symm.trans_lt (h.trans_eq (mul_one _))
  obtain ⟨i,_,hi⟩ := (Finset.range N).exists_min_image u
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  have hmin (j : ℕ) : u i≤u j := (hi _ (Finset.mem_range.mpr
    (Nat.mod_lt j (by omega : 0<N)))).trans_eq (hP.iterate_mod_apply j)
  have hstrict : u i<F (u i) := by
    refine ((hmin (i+1)).trans_eq (hstep i)).lt_of_ne fun he => ?_
    have hfixed : IsFixedPt F (u i) := he.symm
    have hmin' : minimalPeriod F (u i)=N :=
      (minimalPeriod_apply_iterate (mk_mem_periodicPts (by omega : 0<N) hP) i).trans hper
    exact hN.ne ((minimalPeriod_eq_one_iff_isFixedPt.mpr hfixed).symm.trans hmin')
  let j := i+N-1
  have hright : c<u j := by
    by_contra! hle
    have hmono : F (u i)≤F (u j) := mul_le_mul_of_nonneg_left
      (H.increasing.monotoneOn ⟨(hu i).1,(hmin j).trans hle⟩ ⟨(hu j).1,hle⟩ (hmin j)) hp.1.le
    exact hstrict.not_ge (hmono.trans_eq (hpre i))
  have hlt : F p<F (u j) := mul_lt_mul_of_pos_left
    (H.decreasing ⟨hright.le,(hu j).2⟩ ⟨hright.le.trans (hub j).le,hp.2.le⟩ (hub j)) hp.1
  rw [H.peak_value,mul_one]
  exact ⟨(hlt.trans_eq (hpre i)).trans_le (hmin 0),hub 0⟩

#print axioms PairedSides.avoid
#print axioms pair_trapped
end
end FeigenbaumTangency.LanfordFlipBox
