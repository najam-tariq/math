import Witness.LanfordBulkCell011Complete
import Witness.LanfordBulkCell012Complete
import Witness.LanfordBulkCell013Complete
import Witness.LanfordBulkCell014Complete
import Witness.LanfordBulkCell015Complete
import Witness.LanfordBulkCell016Complete
import Witness.LanfordBulkCell017Complete
import Witness.LanfordBulkCell018Complete
import Witness.LanfordBulkCell019Complete
import Witness.LanfordBulkCell020Complete
import Witness.LanfordBulkCell021Complete
import Witness.LanfordBulkCell022Complete
import Witness.LanfordBulkBand

namespace FeigenbaumTangency
open LanfordGrid
noncomputable section

/-- The checked adjacent lower cells, before joining to the seam. -/
theorem lanford_bulk_band_011_to_022 :
    LanfordBulkBand ((8921344:ℝ)/10^8) ((9055786:ℝ)/10^8) :=
  (LanfordBulkBand.of_replay_interval BulkCell011.replay BulkCell011.interval_eq).join
    ((LanfordBulkBand.of_replay_interval BulkCell012.replay BulkCell012.interval_eq).join
    ((LanfordBulkBand.of_replay_interval BulkCell013.replay BulkCell013.interval_eq).join
    ((LanfordBulkBand.of_replay_interval BulkCell014.replay BulkCell014.interval_eq).join
    ((LanfordBulkBand.of_replay_interval BulkCell015.replay BulkCell015.interval_eq).join
    ((LanfordBulkBand.of_replay_interval BulkCell016.replay BulkCell016.interval_eq).join
    ((LanfordBulkBand.of_replay_interval BulkCell017.replay BulkCell017.interval_eq).join
    ((LanfordBulkBand.of_replay_interval BulkCell018.replay BulkCell018.interval_eq).join
    ((LanfordBulkBand.of_replay_interval BulkCell019.replay BulkCell019.interval_eq).join
    ((LanfordBulkBand.of_replay_interval BulkCell020.replay BulkCell020.interval_eq).join
    ((LanfordBulkBand.of_replay_interval BulkCell021.replay BulkCell021.interval_eq).join
    ((LanfordBulkBand.of_replay_interval BulkCell022.replay BulkCell022.interval_eq))))))))))))

#print axioms lanford_bulk_band_011_to_022

end
end FeigenbaumTangency
