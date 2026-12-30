import NT.GraphTheory.LoopyGames.Statement
import NT.GraphTheory.LoopyGames.Replay

namespace KNSV

def loopyWitnessKey : List Nat := [0,0,0,0,3,5]

theorem archived_of_complete_replay_counts {A B : Table}
    (hG : ReplayPrefix 20 (graphG.drop 4) prefixG A)
    (hH : ReplayPrefix 20 (graphH.drop 4) prefixH B)
    (hU : ∀ k, tableCount uKey k A = tableCount uKey k B)
    (hLG : tableCount loopyKey loopyWitnessKey A = 6471)
    (hLH : tableCount loopyKey loopyWitnessKey B = 6472) : ArchivedWitness := by
  have g {K : Type} [BEq K] (key : State→K)
      (hf : ∀ m s,key (forget m s)=key s)
      (hp : ∀ {s t},List.Perm s t → key s=key t) (q : K) :
      tableCount key q (fastTable 13 graphG)=tableCount key q A := by
    unfold fastTable
    rw [fastRun_prefix 4,prefixG_checked]
    exact hG.count key hf hp q
  have h {K : Type} [BEq K] (key : State→K)
      (hf : ∀ m s,key (forget m s)=key s)
      (hp : ∀ {s t},List.Perm s t → key s=key t) (q : K) :
      tableCount key q (fastTable 13 graphH)=tableCount key q B := by
    unfold fastTable
    rw [fastRun_prefix 4,prefixH_checked]
    exact hH.count key hf hp q
  refine ⟨?_,?_,?_⟩
  · funext k
    rw [uCoeff_fast,uCoeff_fast,g uKey uKey_forget uKey_perm,h uKey uKey_forget uKey_perm]
    exact hU k
  · change loopyCoeff 13 graphG 16 loopyWitnessKey=6471
    unfold loopyCoeff
    rw [if_pos (by decide : 16 = graphG.length-loopyWitnessKey.sum)]
    rw [loopyCoeff_fast,g loopyKey loopyKey_forget loopyKey_perm,hLG]
  · change loopyCoeff 13 graphH 16 loopyWitnessKey=6472
    unfold loopyCoeff
    rw [if_pos (by decide : 16 = graphH.length-loopyWitnessKey.sum)]
    rw [loopyCoeff_fast,h loopyKey loopyKey_forget loopyKey_perm,hLH]

theorem archived_of_complete_replays {A B : Table}
    (hG : ReplayPrefix 20 (graphG.drop 4) prefixG A)
    (hH : ReplayPrefix 20 (graphH.drop 4) prefixH B)
    (hU : uHistogram A = uHistogram B)
    (hLG : tableCount loopyKey loopyWitnessKey A = 6471)
    (hLH : tableCount loopyKey loopyWitnessKey B = 6472) : ArchivedWitness :=
  archived_of_complete_replay_counts hG hH (uHistogram_congr hU) hLG hLH

#print axioms archived_of_complete_replay_counts
#print axioms archived_of_complete_replays

end KNSV
