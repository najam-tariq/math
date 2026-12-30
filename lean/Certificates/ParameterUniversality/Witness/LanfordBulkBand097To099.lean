import Witness.LanfordBulkBand
import Witness.LanfordBulkCell097Complete
import Witness.LanfordBulkCell098Complete
import Witness.LanfordBulkCell099Complete

namespace FeigenbaumTangency
noncomputable section

theorem lanford_bulk_band_097_to_099 :
    LanfordBulkBand ((26893621:ℝ)/10^8) ((28393621:ℝ)/10^8) :=
  (LanfordBulkBand.of_replay_interval LanfordGrid.BulkCell097.replay LanfordGrid.BulkCell097.interval_eq).join
    ((LanfordBulkBand.of_replay_interval LanfordGrid.BulkCell098.replay LanfordGrid.BulkCell098.interval_eq).join
      (LanfordBulkBand.of_replay_interval LanfordGrid.BulkCell099.replay LanfordGrid.BulkCell099.interval_eq))

#print axioms lanford_bulk_band_097_to_099
end
end FeigenbaumTangency
