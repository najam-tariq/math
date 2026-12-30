import NT.GraphTheory.LoopyGames.ScalarEnd.Compare8
import NT.GraphTheory.LoopyGames.ScalarEnd.GraphG
import NT.GraphTheory.LoopyGames.ScalarEnd.GraphH

namespace KNSV
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

private def gatherG12 : WireRows := [
 (52112269860,87),(428,1),(1319456,23444)
]
private theorem gatherOKG12 : gather (packedG.map Prod.snd) 12=gatherG12 := by decide +kernel
private def gatherH12 : WireRows := [
 (52112269860,87),(428,1),(1319456,23444)
]
private theorem gatherOKH12 : gather (packedH.map Prod.snd) 12=gatherH12 := by decide +kernel
theorem uMerge12 : tidyWire (gather (packedG.map Prod.snd) 12)=tidyWire (gather (packedH.map Prod.snd) 12) := by
  rw [gatherOKG12,gatherOKH12]
  decide +kernel
private def gatherG13 : WireRows := [
 (270672416,12398),(1319457,46728),(52112269861,9),(9607679205057056,1),(4690676949536,560)
]
private theorem gatherOKG13 : gather (packedG.map Prod.snd) 13=gatherG13 := by decide +kernel
private def gatherH13 : WireRows := [
 (270672416,12398),(1319457,46728),(52112269861,9),(9607679205057056,1),(4690676949536,560)
]
private theorem gatherOKH13 : gather (packedH.map Prod.snd) 13=gatherH13 := by decide +kernel
theorem uMerge13 : tidyWire (gather (packedG.map Prod.snd) 13)=tidyWire (gather (packedH.map Prod.snd) 13) := by
  rw [gatherOKG13,gatherOKH13]
  decide +kernel
private def gatherG14 : WireRows := [
 (1196576,21420),(1319458,50003),(270672417,18230)
]
private theorem gatherOKG14 : gather (packedG.map Prod.snd) 14=gatherG14 := by decide +kernel
private def gatherH14 : WireRows := [
 (1196576,21420),(1319458,50003),(270672417,18230)
]
private theorem gatherOKH14 : gather (packedH.map Prod.snd) 14=gatherH14 := by decide +kernel
theorem uMerge14 : tidyWire (gather (packedG.map Prod.snd) 14)=tidyWire (gather (packedH.map Prod.snd) 14) := by
  rw [gatherOKG14,gatherOKH14]
  decide +kernel
private def gatherG15 : WireRows := [
 (1319459,38413),(75296,4748),(67136,1778),(82976,13022),(74816,2318),(270672418,14594),(67616,4000),(1196577,37280),
 (90656,20268)
]
private theorem gatherOKG15 : gather (packedG.map Prod.snd) 15=gatherG15 := by decide +kernel
private def gatherH15 : WireRows := [
 (1319459,38413),(75296,4748),(67136,1778),(82976,13022),(74816,2318),(270672418,14594),(67616,4000),(1196577,37280),
 (90656,20268)
]
private theorem gatherOKH15 : gather (packedH.map Prod.snd) 15=gatherH15 := by decide +kernel
theorem uMerge15 : tidyWire (gather (packedG.map Prod.snd) 15)=tidyWire (gather (packedH.map Prod.snd) 15) := by
  rw [gatherOKG15,gatherOKH15]
  decide +kernel

end KNSV
