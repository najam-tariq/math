import NT.GraphTheory.LoopyGames.ScalarEnd.Compare12
import NT.GraphTheory.LoopyGames.ScalarEnd.GraphG
import NT.GraphTheory.LoopyGames.ScalarEnd.GraphH

namespace KNSV
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

private def gatherG16 : WireRows := [
 (67617,5381),(1066016,7138),(90657,45824),(75297,998),(67137,418),(1073696,8850),(75297,7868),(67137,2563),
 (1196578,34631),(67617,1289),(74817,4161),(270672419,8320),(1319460,23332),(82977,26399)
]
private theorem gatherOKG16 : gather (packedG.map Prod.snd) 16=gatherG16 := by decide +kernel
private def gatherH16 : WireRows := [
 (67617,5381),(1066016,7138),(90657,45824),(75297,998),(67137,418),(1073696,8850),(75297,7868),(67137,2563),
 (1196578,34631),(67617,1289),(74817,4161),(270672419,8320),(1319460,23332),(82977,26399)
]
private theorem gatherOKH16 : gather (packedH.map Prod.snd) 16=gatherH16 := by decide +kernel
theorem uMerge16 : tidyWire (gather (packedG.map Prod.snd) 16)=tidyWire (gather (packedH.map Prod.snd) 16) := by
  rw [gatherOKG16,gatherOKH16]
  decide +kernel
private def gatherG17 : WireRows := [
 (67618,1657),(74818,3975),(82978,28436),(67618,3548),(1073697,12155),(90658,55053),(75298,1763),(67138,656),
 (1196579,22842),(67618,88),(75298,6585),(67138,1846),(1073697,1702),(1319461,11365),(1066017,10623),(36006142496,3593),
 (270672420,3579)
]
private theorem gatherOKG17 : gather (packedG.map Prod.snd) 17=gatherG17 := by decide +kernel
private def gatherH17 : WireRows := [
 (67618,1657),(74818,3975),(82978,28436),(67618,3548),(1073697,12155),(90658,55053),(75298,1763),(67138,656),
 (1196579,22842),(67618,88),(75298,6585),(67138,1846),(1073697,1702),(1319461,11365),(1066017,10623),(36006142496,3593),
 (270672420,3579)
]
private theorem gatherOKH17 : gather (packedH.map Prod.snd) 17=gatherH17 := by decide +kernel
theorem uMerge17 : tidyWire (gather (packedG.map Prod.snd) 17)=tidyWire (gather (packedH.map Prod.snd) 17) := by
  rw [gatherOKG17,gatherOKH17]
  decide +kernel
private def gatherG18 : WireRows := [
 (67619,102),(75299,3762),(1073698,8401),(67139,899),(67619,1017),(1196580,11702),(943136,6026),(934976,862),
 (270672421,1116),(36006142497,551),(82979,21759),(74819,2681),(67619,1581),(1073698,2449),(1066018,8361),(1319462,4329),
 (90659,47254),(75299,1559),(67139,509),(950816,7672),(36006142497,1208)
]
private theorem gatherOKG18 : gather (packedG.map Prod.snd) 18=gatherG18 := by decide +kernel
private def gatherH18 : WireRows := [
 (67619,102),(75299,3762),(1073698,8401),(67139,899),(67619,1017),(1196580,11702),(943136,6026),(934976,862),
 (270672421,1116),(36006142497,551),(82979,21759),(74819,2681),(67619,1581),(1073698,2449),(1066018,8361),(1319462,4329),
 (90659,47254),(75299,1559),(67139,509),(950816,7672),(36006142497,1208)
]
private theorem gatherOKH18 : gather (packedH.map Prod.snd) 18=gatherH18 := by decide +kernel
theorem uMerge18 : tidyWire (gather (packedG.map Prod.snd) 18)=tidyWire (gather (packedH.map Prod.snd) 18) := by
  rw [gatherOKG18,gatherOKH18]
  decide +kernel
private def gatherG19 : WireRows := [
 (90660,32309),(75300,942),(67140,268),(950817,2485),(943137,6786),(1196581,4644),(934977,1056),(67620,49),
 (75300,1659),(1073699,1765),(67140,341),(1319463,1224),(1066019,4603),(36006142498,188),(950817,8188),(67620,413),
 (270672422,227),(943137,1271),(82980,13096),(74820,1399),(1073699,3966),(67620,585),(36006142498,125)
]
private theorem gatherOKG19 : gather (packedG.map Prod.snd) 19=gatherG19 := by decide +kernel
private def gatherH19 : WireRows := [
 (90660,32309),(75300,942),(67140,268),(950817,2483),(943137,6784),(1196581,4644),(934977,1056),(67620,49),
 (75300,1659),(1073699,1765),(67140,341),(1319463,1224),(1066019,4603),(36006142498,188),(950817,8190),(67620,413),
 (270672422,227),(943137,1273),(82980,13096),(74820,1399),(1073699,3966),(67620,585),(36006142498,125)
]
private theorem gatherOKH19 : gather (packedH.map Prod.snd) 19=gatherH19 := by decide +kernel
theorem uMerge19 : tidyWire (gather (packedG.map Prod.snd) 19)=tidyWire (gather (packedH.map Prod.snd) 19) := by
  rw [gatherOKG19,gatherOKH19]
  decide +kernel

end KNSV
