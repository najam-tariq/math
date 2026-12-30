import NT.GraphTheory.LoopyGames.ScalarEnd.Compare4
import NT.GraphTheory.LoopyGames.ScalarEnd.GraphG
import NT.GraphTheory.LoopyGames.ScalarEnd.GraphH

namespace KNSV
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

private def gatherG8 : WireRows := [
 (2787254819,151),(5704,174),(4264,1),(5224,2),(5224,9),(52112269856,2618),(2787254819,121),(2219057699,4),
 (424,914),(3290571301,33),(2755797539,244),(6184,1325),(8942694572577,112),(44059206180,20),(107898741072416,80),(4744,1)
]
private theorem gatherOKG8 : gather (packedG.map Prod.snd) 8=gatherG8 := by decide +kernel
private def gatherH8 : WireRows := [
 (2787254819,151),(5704,174),(4264,1),(5224,2),(5224,9),(52112269856,2618),(2787254819,121),(2219057699,4),
 (424,914),(3290571301,33),(2755797539,244),(6184,1325),(8942694572577,112),(44059206180,20),(107898741072416,80),(4744,1)
]
private theorem gatherOKH8 : gather (packedH.map Prod.snd) 8=gatherH8 := by decide +kernel
theorem uMerge8 : tidyWire (gather (packedG.map Prod.snd) 8)=tidyWire (gather (packedH.map Prod.snd) 8) := by
  rw [gatherOKG8,gatherOKH8]
  decide +kernel
private def gatherG9 : WireRows := [
 (8942694572578,17),(5705,32),(2787254820,15),(2755797540,25),(5225,1),(52112269857,2454),(6881110270496,894),(425,298),
 (6185,339),(2787254820,22),(107898741072417,13)
]
private theorem gatherOKG9 : gather (packedG.map Prod.snd) 9=gatherG9 := by decide +kernel
private def gatherH9 : WireRows := [
 (8942694572578,17),(5705,32),(2787254820,15),(2755797540,25),(5225,1),(52112269857,2454),(6881110270496,894),(425,298),
 (6185,339),(2787254820,22),(107898741072417,13)
]
private theorem gatherOKH9 : gather (packedH.map Prod.snd) 9=gatherH9 := by decide +kernel
theorem uMerge9 : tidyWire (gather (packedG.map Prod.snd) 9)=tidyWire (gather (packedH.map Prod.snd) 9) := by
  rw [gatherOKG9,gatherOKH9]
  decide +kernel
private def gatherG10 : WireRows := [
 (5706,3),(8942694572579,1),(2787254821,3),(52112269858,1220),(426,73),(6186,58),(6881110270497,141)
]
private theorem gatherOKG10 : gather (packedG.map Prod.snd) 10=gatherG10 := by decide +kernel
private def gatherH10 : WireRows := [
 (5706,3),(8942694572579,1),(2787254821,3),(52112269858,1220),(426,73),(6186,58),(6881110270497,141)
]
private theorem gatherOKH10 : gather (packedH.map Prod.snd) 10=gatherH10 := by decide +kernel
theorem uMerge10 : tidyWire (gather (packedG.map Prod.snd) 10)=tidyWire (gather (packedH.map Prod.snd) 10) := by
  rw [gatherOKG10,gatherOKH10]
  decide +kernel
private def gatherG11 : WireRows := [
 (52112269859,404),(427,12),(6187,5)
]
private theorem gatherOKG11 : gather (packedG.map Prod.snd) 11=gatherG11 := by decide +kernel
private def gatherH11 : WireRows := [
 (52112269859,404),(427,12),(6187,5)
]
private theorem gatherOKH11 : gather (packedH.map Prod.snd) 11=gatherH11 := by decide +kernel
theorem uMerge11 : tidyWire (gather (packedG.map Prod.snd) 11)=tidyWire (gather (packedH.map Prod.snd) 11) := by
  rw [gatherOKG11,gatherOKH11]
  decide +kernel

end KNSV
