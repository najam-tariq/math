import Witness.OuterFlipTest
import Witness.LanfordBulkCell011Data
import Witness.LanfordBulkCell012Data
import Witness.LanfordBulkCell013Data
import Witness.LanfordBulkCell014Data
import Witness.LanfordBulkCell015Data
import Witness.LanfordBulkCell016Data
import Witness.LanfordBulkCell017Data
import Witness.LanfordBulkCell018Data
import Witness.LanfordBulkCell019Data
import Witness.LanfordBulkCell020Data
import Witness.LanfordBulkCell021Data
import Witness.LanfordBulkCell022Data
import Witness.LanfordBulkPrefix023To033Cut10Cell023Data
import Witness.LanfordBulkPrefix023To033Cut10Cell024Data
import Witness.LanfordBulkPrefix023To033Cut10Cell025Data
import Witness.LanfordBulkPrefix023To033Cut10Cell026Data
import Witness.LanfordBulkPrefix023To033Cut10Cell027Data
import Witness.LanfordBulkPrefix023To033Cut10Cell028Data
import Witness.LanfordBulkPrefix023To033Cut10Cell029Data
import Witness.LanfordBulkPrefix023To033Cut10Cell030Data
import Witness.LanfordBulkPrefix023To033Cut10Cell031Data
import Witness.LanfordBulkPrefix023To033Cut10Cell032Data
import Witness.LanfordBulkPrefix023To033Cut10Cell033Data
import Witness.LanfordBulkPrefix034To043Cut10Cell034Data
import Witness.LanfordBulkPrefix034To043Cut10Cell035Data
import Witness.LanfordBulkPrefix034To043Cut10Cell036Data
import Witness.LanfordBulkPrefix034To043Cut10Cell037Data
import Witness.LanfordBulkPrefix034To043Cut10Cell038Data
import Witness.LanfordBulkPrefix034To043Cut10Cell039Data
import Witness.LanfordBulkPrefix034To043Cut10Cell040Data
import Witness.LanfordBulkPrefix034To043Cut10Cell041Data
import Witness.LanfordBulkPrefix034To043Cut10Cell042Data
import Witness.LanfordBulkPrefix034To043Cut10Cell043Data
import Witness.LanfordBulkPrefix044To049Cut13Cell044Data
import Witness.LanfordBulkPrefix044To049Cut13Cell045Data
import Witness.LanfordBulkPrefix044To049Cut13Cell046Data
import Witness.LanfordBulkPrefix044To049Cut13Cell047Data
import Witness.LanfordBulkPrefix044To049Cut13Cell048Data
import Witness.LanfordBulkPrefix044To049Cut13Cell049Data
import Witness.LanfordBulkPrefix050To055Cut10Cell050Data
import Witness.LanfordBulkPrefix050To055Cut10Cell051Data
import Witness.LanfordBulkPrefix050To055Cut10Cell052Data
import Witness.LanfordBulkPrefix050To055Cut10Cell053Data

namespace FeigenbaumTangency.LanfordFlipBox
open LanfordGrid
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem outer_011 : outerTest BulkCell011.datum true (8923000/10^8) (8924976/10^8) (-19056/10^5) (-19041/10^5) := by
  decide +kernel

theorem outer_012 : outerTest BulkCell012.datum true (8924976/10^8) (8929516/10^8) (-19056/10^5) (-19039/10^5) := by
  decide +kernel

theorem outer_013 : outerTest BulkCell013.datum true (8929516/10^8) (8935191/10^8) (-19054/10^5) (-19037/10^5) := by
  decide +kernel

theorem outer_014 : outerTest BulkCell014.datum true (8935191/10^8) (8942284/10^8) (-19052/10^5) (-19035/10^5) := by
  decide +kernel

theorem outer_015 : outerTest BulkCell015.datum true (8942284/10^8) (8951150/10^8) (-19050/10^5) (-19031/10^5) := by
  decide +kernel

theorem outer_016 : outerTest BulkCell016.datum true (8951150/10^8) (8962232/10^8) (-19047/10^5) (-19027/10^5) := by
  decide +kernel

theorem outer_017 : outerTest BulkCell017.datum true (8962232/10^8) (8976084/10^8) (-19043/10^5) (-19022/10^5) := by
  decide +kernel

theorem outer_018 : outerTest BulkCell018.datum true (8976084/10^8) (8993399/10^8) (-19038/10^5) (-19015/10^5) := by
  decide +kernel

theorem outer_019 : outerTest BulkCell019.datum true (8993399/10^8) (9004220/10^8) (-19031/10^5) (-19012/10^5) := by
  decide +kernel

theorem outer_020 : outerTest BulkCell020.datum true (9004220/10^8) (9017746/10^8) (-19027/10^5) (-19007/10^5) := by
  decide +kernel

theorem outer_021 : outerTest BulkCell021.datum true (9017746/10^8) (9034653/10^8) (-19023/10^5) (-19000/10^5) := by
  decide +kernel

theorem outer_022 : outerTest BulkCell022.datum true (9034653/10^8) (9055786/10^8) (-19017/10^5) (-18992/10^5) := by
  decide +kernel

theorem outer_023 : outerTest BulkPrefix023To033Cut10Cell023.datum true (9055786/10^8) (9082202/10^8) (-19010/10^5) (-18982/10^5) := by
  decide +kernel

theorem outer_024 : outerTest BulkPrefix023To033Cut10Cell024.datum true (9082202/10^8) (9115222/10^8) (-19001/10^5) (-18969/10^5) := by
  decide +kernel

theorem outer_025 : outerTest BulkPrefix023To033Cut10Cell025.datum true (9115222/10^8) (9156497/10^8) (-18990/10^5) (-18953/10^5) := by
  decide +kernel

theorem outer_026 : outerTest BulkPrefix023To033Cut10Cell026.datum true (9156497/10^8) (9208090/10^8) (-18976/10^5) (-18933/10^5) := by
  decide +kernel

theorem outer_027 : outerTest BulkPrefix023To033Cut10Cell027.datum true (9208090/10^8) (9272581/10^8) (-18959/10^5) (-18908/10^5) := by
  decide +kernel

theorem outer_028 : outerTest BulkPrefix023To033Cut10Cell028.datum true (9272581/10^8) (9312887/10^8) (-18932/10^5) (-18896/10^5) := by
  decide +kernel

theorem outer_029 : outerTest BulkPrefix023To033Cut10Cell029.datum true (9312887/10^8) (9363269/10^8) (-18919/10^5) (-18876/10^5) := by
  decide +kernel

theorem outer_030 : outerTest BulkPrefix023To033Cut10Cell030.datum true (9363269/10^8) (9426246/10^8) (-18902/10^5) (-18851/10^5) := by
  decide +kernel

theorem outer_031 : outerTest BulkPrefix023To033Cut10Cell031.datum true (9426246/10^8) (9504967/10^8) (-18881/10^5) (-18820/10^5) := by
  decide +kernel

theorem outer_032 : outerTest BulkPrefix023To033Cut10Cell032.datum true (9504967/10^8) (9603368/10^8) (-18856/10^5) (-18780/10^5) := by
  decide +kernel

theorem outer_033 : outerTest BulkPrefix023To033Cut10Cell033.datum true (9603368/10^8) (9726369/10^8) (-18825/10^5) (-18729/10^5) := by
  decide +kernel

theorem outer_034 : outerTest BulkPrefix034To043Cut10Cell034.datum true (9726369/10^8) (9880120/10^8) (-18789/10^5) (-18662/10^5) := by
  decide +kernel

theorem outer_035 : outerTest BulkPrefix034To043Cut10Cell035.datum true (9880120/10^8) (9976214/10^8) (-18718/10^5) (-18641/10^5) := by
  decide +kernel

theorem outer_036 : outerTest BulkPrefix034To043Cut10Cell036.datum true (9976214/10^8) (10096331/10^8) (-18687/10^5) (-18590/10^5) := by
  decide +kernel

theorem outer_037 : outerTest BulkPrefix034To043Cut10Cell037.datum true (10096331/10^8) (10246477/10^8) (-18650/10^5) (-18526/10^5) := by
  decide +kernel

theorem outer_038 : outerTest BulkPrefix034To043Cut10Cell038.datum true (10246477/10^8) (10434159/10^8) (-18606/10^5) (-18444/10^5) := by
  decide +kernel

theorem outer_039 : outerTest BulkPrefix034To043Cut10Cell039.datum true (10434159/10^8) (10668761/10^8) (-18553/10^5) (-18336/10^5) := by
  decide +kernel

theorem outer_040 : outerTest BulkPrefix034To043Cut10Cell040.datum true (10668761/10^8) (10815387/10^8) (-18433/10^5) (-18312/10^5) := by
  decide +kernel

theorem outer_041 : outerTest BulkPrefix034To043Cut10Cell041.datum true (10815387/10^8) (10998669/10^8) (-18389/10^5) (-18230/10^5) := by
  decide +kernel

theorem outer_042 : outerTest BulkPrefix034To043Cut10Cell042.datum true (10998669/10^8) (11227771/10^8) (-18336/10^5) (-18125/10^5) := by
  decide +kernel

theorem outer_043 : outerTest BulkPrefix034To043Cut10Cell043.datum true (11227771/10^8) (11514148/10^8) (-18275/10^5) (-17987/10^5) := by
  decide +kernel

theorem outer_044 : outerTest BulkPrefix044To049Cut13Cell044.datum true (11514148/10^8) (11693133/10^8) (-18153/10^5) (-17929/10^5) := by
  decide +kernel

theorem outer_045 : outerTest BulkPrefix044To049Cut13Cell045.datum true (11693133/10^8) (11916864/10^8) (-18100/10^5) (-17824/10^5) := by
  decide +kernel

theorem outer_046 : outerTest BulkPrefix044To049Cut13Cell046.datum true (11916864/10^8) (12196527/10^8) (-18039/10^5) (-17687/10^5) := by
  decide +kernel

theorem outer_047 : outerTest BulkPrefix044To049Cut13Cell047.datum true (12196527/10^8) (12371316/10^8) (-17884/10^5) (-17663/10^5) := by
  decide +kernel

theorem outer_048 : outerTest BulkPrefix044To049Cut13Cell048.datum true (12371316/10^8) (12589802/10^8) (-17832/10^5) (-17559/10^5) := by
  decide +kernel

theorem outer_049 : outerTest BulkPrefix044To049Cut13Cell049.datum true (12589802/10^8) (12862909/10^8) (-17770/10^5) (-17424/10^5) := by
  decide +kernel

theorem outer_050 : outerTest BulkPrefix050To055Cut10Cell050.datum true (12862909/10^8) (13204292/10^8) (-17662/10^5) (-17284/10^5) := by
  decide +kernel

theorem outer_051 : outerTest BulkPrefix050To055Cut10Cell051.datum true (13204292/10^8) (13417656/10^8) (-17460/10^5) (-17262/10^5) := by
  decide +kernel

theorem outer_052 : outerTest BulkPrefix050To055Cut10Cell052.datum true (13417656/10^8) (13684361/10^8) (-17397/10^5) (-17129/10^5) := by
  decide +kernel

theorem outer_053 : outerTest BulkPrefix050To055Cut10Cell053.datum true (13684361/10^8) (14000000/10^8) (-17323/10^5) (-16963/10^5) := by
  decide +kernel

end FeigenbaumTangency.LanfordFlipBox
