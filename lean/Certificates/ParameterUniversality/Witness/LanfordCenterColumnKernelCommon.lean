import Witness.LanfordColumnIntervalReplay
namespace FeigenbaumTangency.LanfordPolyBox.CenterTrace
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
def b1 : LanfordPolyBox := [(1000000000000000, 1000000000000000)]
theorem b1_checked : ofRationals [1] = b1 := by decide +kernel
def b2 : LanfordPolyBox := [(-1000000000000000, -1000000000000000)]
theorem b2_checked : ofRationals [-1] = b2 := by decide +kernel
def b3 : LanfordPolyBox := [(1000000000000000, 1000000000000000), (2500000000000000, 2500000000000000)]
theorem b3_checked : ofRationals [1,5/2] = b3 := by decide +kernel
def b4 : LanfordPolyBox := [(159628440162571, 159628440162572), (399071100406427, 399071100406430)]
theorem b4_checked : b3.scale (LanfordInterval.embed (lanfordCenterRatScale*lanfordCenterRatScale)) = b4 := by decide +kernel
def b5 : LanfordPolyBox := [(-840371559837429, -840371559837428), (399071100406427, 399071100406430)]
theorem b5_checked : b4.add b2 = b5 := by decide +kernel
def b6 : LanfordPolyBox := [(-336148623934972, -336148623934971), (159628440162570, 159628440162572)]
theorem b6_checked : b5.scale (LanfordInterval.embed (2/5)) = b6 := by decide +kernel
def b7 : LanfordPolyBox := [(1057835068, 1057835069)]
theorem b7_checked : ofRationals [(lanfordCenterFactoredRat).getD 9 0] = b7 := by decide +kernel
def b8 : LanfordPolyBox := [(0, 0)]
theorem b8_checked : b6.mul ([] : LanfordPolyBox) = b8 := by decide +kernel
def b9 : LanfordPolyBox := [(1057835068, 1057835069)]
theorem b9_checked : b7.add b8 = b9 := by decide +kernel
theorem b9_horner : comp ((lanfordCenterFactoredRat).drop 9) b6 = b9 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 9 0]).add (b6.mul (comp ((lanfordCenterFactoredRat).drop 10) b6)) = b9
  rw [show comp ((lanfordCenterFactoredRat).drop 10) b6=([] : LanfordPolyBox) by rfl]
  rw [b7_checked, b8_checked, b9_checked]
def b10 : LanfordPolyBox := [(-39211605728, -39211605727)]
theorem b10_checked : ofRationals [(lanfordCenterFactoredRat).getD 8 0] = b10 := by decide +kernel
def b11 : LanfordPolyBox := [(-355589803, -355589802), (168860561, 168860563)]
theorem b11_checked : b6.mul b9 = b11 := by decide +kernel
def b12 : LanfordPolyBox := [(-39567195531, -39567195529), (168860561, 168860563)]
theorem b12_checked : b10.add b11 = b12 := by decide +kernel
theorem b12_horner : comp ((lanfordCenterFactoredRat).drop 8) b6 = b12 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 8 0]).add (b6.mul (comp ((lanfordCenterFactoredRat).drop 9) b6)) = b12
  rw [b9_horner, b10_checked, b11_checked, b12_checked]
def b13 : LanfordPolyBox := [(-72663581610, -72663581609)]
theorem b13_checked : ofRationals [(lanfordCenterFactoredRat).getD 7 0] = b13 := by decide +kernel
def b14 : LanfordPolyBox := [(13300458330, 13300458331), (-6372811951, -6372811949), (26954947, 26954949)]
theorem b14_checked : b6.mul b12 = b14 := by decide +kernel
def b15 : LanfordPolyBox := [(-59363123280, -59363123278), (-6372811951, -6372811949), (26954947, 26954949)]
theorem b15_checked : b13.add b14 = b15 := by decide +kernel
theorem b15_horner : comp ((lanfordCenterFactoredRat).drop 7) b6 = b15 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 7 0]).add (b6.mul (comp ((lanfordCenterFactoredRat).drop 8) b6)) = b15
  rw [b12_horner, b13_checked, b14_checked, b15_checked]
def b16 : LanfordPolyBox := [(601997757154, 601997757155)]
theorem b16_checked : ofRationals [(lanfordCenterFactoredRat).getD 6 0] = b16 := by decide +kernel
def b17 : LanfordPolyBox := [(19954832202, 19954832204), (-7333830806, -7333830804), (-1026342901, -1026342899), (4302776, 4302777)]
theorem b17_checked : b6.mul b15 = b17 := by decide +kernel
def b18 : LanfordPolyBox := [(621952589356, 621952589359), (-7333830806, -7333830804), (-1026342901, -1026342899), (4302776, 4302777)]
theorem b18_checked : b16.add b17 = b18 := by decide +kernel
theorem b18_horner : comp ((lanfordCenterFactoredRat).drop 6) b6 = b18 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 6 0]).add (b6.mul (comp ((lanfordCenterFactoredRat).drop 7) b6)) = b18
  rw [b15_horner, b16_checked, b17_checked, b18_checked]
def b19 : LanfordPolyBox := [(-924248803570, -924248803569)]
theorem b19_checked : ofRationals [(lanfordCenterFactoredRat).getD 5 0] = b19 := by decide +kernel
def b20 : LanfordPolyBox := [(-209068507066, -209068507064), (101746578826, 101746578829), (-825684219, -825684217), (-165279889, -165279888), (686845, 686846)]
theorem b20_checked : b6.mul b18 = b20 := by decide +kernel
def b21 : LanfordPolyBox := [(-1133317310636, -1133317310633), (101746578826, 101746578829), (-825684219, -825684217), (-165279889, -165279888), (686845, 686846)]
theorem b21_checked : b19.add b20 = b21 := by decide +kernel
theorem b21_horner : comp ((lanfordCenterFactoredRat).drop 5) b6 = b21 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 5 0]).add (b6.mul (comp ((lanfordCenterFactoredRat).drop 6) b6)) = b21
  rw [b18_horner, b19_checked, b20_checked, b21_checked]
def b22 : LanfordPolyBox := [(-6571964344295, -6571964344294)]
theorem b22_checked : ofRationals [(lanfordCenterFactoredRat).getD 4 0] = b22 := by decide +kernel
def b23 : LanfordPolyBox := [(380963054450, 380963054452), (-215111646970, -215111646968), (16519200283, 16519200285), (-76244078, -76244076), (-26614254, -26614252),
  (109639, 109641)]
theorem b23_checked : b6.mul b21 = b23 := by decide +kernel
def b24 : LanfordPolyBox := [(-6191001289845, -6191001289842), (-215111646970, -215111646968), (16519200283, 16519200285), (-76244078, -76244076), (-26614254, -26614252),
  (109639, 109641)]
theorem b24_checked : b22.add b23 = b24 := by decide +kernel
theorem b24_horner : comp ((lanfordCenterFactoredRat).drop 4) b6 = b24 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 4 0]).add (b6.mul (comp ((lanfordCenterFactoredRat).drop 5) b6)) = b24
  rw [b21_horner, b22_checked, b23_checked, b24_checked]
def b25 : LanfordPolyBox := [(46892245318664, 46892245318665)]
theorem b25_checked : ofRationals [(lanfordCenterFactoredRat).getD 3 0] = b25 := by decide +kernel
def b26 : LanfordPolyBox := [(2081096564360, 2081096564362), (-915950394822, -915950394820), (-39890843111, -39890843109), (2662563515, 2662563517), (-3224380, -3224378),
  (-4285248, -4285246), (17501, 17502)]
theorem b26_checked : b6.mul b24 = b26 := by decide +kernel
def b27 : LanfordPolyBox := [(48973341883024, 48973341883027), (-915950394822, -915950394820), (-39890843111, -39890843109), (2662563515, 2662563517), (-3224380, -3224378),
  (-4285248, -4285246), (17501, 17502)]
theorem b27_checked : b25.add b26 = b27 := by decide +kernel
theorem b27_horner : comp ((lanfordCenterFactoredRat).drop 3) b6 = b27 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 3 0]).add (b6.mul (comp ((lanfordCenterFactoredRat).drop 4) b6)) = b27
  rw [b24_horner, b25_checked, b26_checked, b27_checked]
def b28 : LanfordPolyBox := [(-105164413084871, -105164413084870)]
theorem b28_checked : ofRationals [(lanfordCenterFactoredRat).getD 2 0] = b28 := by decide +kernel
def b29 : LanfordPolyBox := [(-16462321483477, -16462321483475), (8125433639146, 8125433639149), (-132802480774, -132802480772), (-7262730125, -7262730123), (426104730, 426104732),
  (925776, 925778), (-689931, -689930), (2793, 2794)]
theorem b29_checked : b6.mul b27 = b29 := by decide +kernel
def b30 : LanfordPolyBox := [(-121626734568348, -121626734568345), (8125433639146, 8125433639149), (-132802480774, -132802480772), (-7262730125, -7262730123), (426104730, 426104732),
  (925776, 925778), (-689931, -689930), (2793, 2794)]
theorem b30_checked : b28.add b29 = b30 := by decide +kernel
theorem b30_horner : comp ((lanfordCenterFactoredRat).drop 2) b6 = b30 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 2 0]).add (b6.mul (comp ((lanfordCenterFactoredRat).drop 3) b6)) = b30
  rw [b27_horner, b28_checked, b29_checked, b30_checked]
def b31 : LanfordPolyBox := [(-370203364255710, -370203364255709)]
theorem b31_checked : ofRationals [(lanfordCenterFactoredRat).getD 1 0] = b31 := by decide +kernel
def b32 : LanfordPolyBox := [(40884659458853, 40884659458855), (-22146439257888, -22146439257885), (1341691668628, 1341691668630), (-18757696119, -18757696117), (-1302572801, -1302572799),
  (67707234, 67707236), (379699, 379700), (-111072, -111071), (445, 447)]
theorem b32_checked : b6.mul b30 = b32 := by decide +kernel
def b33 : LanfordPolyBox := [(-329318704796857, -329318704796854), (-22146439257888, -22146439257885), (1341691668628, 1341691668630), (-18757696119, -18757696117), (-1302572801, -1302572799),
  (67707234, 67707236), (379699, 379700), (-111072, -111071), (445, 447)]
theorem b33_checked : b31.add b32 = b33 := by decide +kernel
theorem b33_horner : comp ((lanfordCenterFactoredRat).drop 1) b6 = b33 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 1 0]).add (b6.mul (comp ((lanfordCenterFactoredRat).drop 2) b6)) = b33
  rw [b30_horner, b31_checked, b32_checked, b33_checked]
def b34 : LanfordPolyBox := [(1399535280247654, 1399535280247655)]
theorem b34_checked : ofRationals [(lanfordCenterFactoredRat).getD 0 0] = b34 := by decide +kernel
def b35 : LanfordPolyBox := [(110700029453509, 110700029453511), (-45124136081484, -45124136081481), (-3986209362047, -3986209362045), (220477521980, 220477521982), (-2556403719, -2556403717),
  (-230687359, -230687357), (10680364, 10680366), (97947, 97948), (-17881, -17879), (71, 72)]
theorem b35_checked : b6.mul b33 = b35 := by decide +kernel
def b36 : LanfordPolyBox := [(1510235309701163, 1510235309701166), (-45124136081484, -45124136081481), (-3986209362047, -3986209362045), (220477521980, 220477521982), (-2556403719, -2556403717),
  (-230687359, -230687357), (10680364, 10680366), (97947, 97948), (-17881, -17879), (71, 72)]
theorem b36_checked : b34.add b35 = b36 := by decide +kernel
theorem b36_horner : comp (lanfordCenterFactoredRat) b6 = b36 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 0 0]).add (b6.mul (comp ((lanfordCenterFactoredRat).drop 1) b6)) = b36
  rw [b33_horner, b34_checked, b35_checked, b36_checked]
def b37 : LanfordPolyBox := [(9520515612, 9520515613)]
theorem b37_checked : ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 8 0] = b37 := by decide +kernel
def b38 : LanfordPolyBox := [(9520515612, 9520515613)]
theorem b38_checked : b37.add b8 = b38 := by decide +kernel
theorem b38_horner : comp ((rationalDerivList lanfordCenterFactoredRat).drop 8) b6 = b38 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 8 0]).add (b6.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 9) b6)) = b38
  rw [show comp ((rationalDerivList lanfordCenterFactoredRat).drop 9) b6=([] : LanfordPolyBox) by rfl]
  rw [b37_checked, b8_checked, b38_checked]
def b39 : LanfordPolyBox := [(-313692845823, -313692845822)]
theorem b39_checked : ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 7 0] = b39 := by decide +kernel
def b40 : LanfordPolyBox := [(-3200308223, -3200308222), (1519745056, 1519745057)]
theorem b40_checked : b6.mul b38 = b40 := by decide +kernel
def b41 : LanfordPolyBox := [(-316893154046, -316893154044), (1519745056, 1519745057)]
theorem b41_checked : b39.add b40 = b41 := by decide +kernel
theorem b41_horner : comp ((rationalDerivList lanfordCenterFactoredRat).drop 7) b6 = b41 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 7 0]).add (b6.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 8) b6)) = b41
  rw [b38_horner, b39_checked, b40_checked, b41_checked]
def b42 : LanfordPolyBox := [(-508645071264, -508645071263)]
theorem b42_checked : ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 6 0] = b42 := by decide +kernel
def b43 : LanfordPolyBox := [(106523197666, 106523197667), (-51096020089, -51096020087), (242594532, 242594533)]
theorem b43_checked : b6.mul b41 = b43 := by decide +kernel
def b44 : LanfordPolyBox := [(-402121873598, -402121873596), (-51096020089, -51096020087), (242594532, 242594533)]
theorem b44_checked : b42.add b43 = b44 := by decide +kernel
theorem b44_horner : comp ((rationalDerivList lanfordCenterFactoredRat).drop 6) b6 = b44 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 6 0]).add (b6.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 7) b6)) = b44
  rw [b41_horner, b42_checked, b43_checked, b44_checked]
def b45 : LanfordPolyBox := [(3611986542927, 3611986542928)]
theorem b45_checked : ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 5 0] = b45 := by decide +kernel
def b46 : LanfordPolyBox := [(135172714463, 135172714465), (-47014230597, -47014230595), (-8237925804, -8237925803), (38724986, 38724987)]
theorem b46_checked : b6.mul b44 = b46 := by decide +kernel
def b47 : LanfordPolyBox := [(3747159257390, 3747159257393), (-47014230597, -47014230595), (-8237925804, -8237925803), (38724986, 38724987)]
theorem b47_checked : b45.add b46 = b47 := by decide +kernel
theorem b47_horner : comp ((rationalDerivList lanfordCenterFactoredRat).drop 5) b6 = b47 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 5 0]).add (b6.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 6) b6)) = b47
  rw [b44_horner, b45_checked, b46_checked, b47_checked]
def b48 : LanfordPolyBox := [(-4621244017848, -4621244017847)]
theorem b48_checked : ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 4 0] = b48 := by decide +kernel
def b49 : LanfordPolyBox := [(-1259602428038, -1259602428036), (613956956217, 613956956219), (-4735640873, -4735640872), (-1328024598, -1328024596), (6181609, 6181610)]
theorem b49_checked : b6.mul b47 = b49 := by decide +kernel
def b50 : LanfordPolyBox := [(-5880846445886, -5880846445883), (613956956217, 613956956219), (-4735640873, -4735640872), (-1328024598, -1328024596), (6181609, 6181610)]
theorem b50_checked : b48.add b49 = b50 := by decide +kernel
theorem b50_horner : comp ((rationalDerivList lanfordCenterFactoredRat).drop 4) b6 = b50 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 4 0]).add (b6.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 5) b6)) = b50
  rw [b47_horner, b48_checked, b49_checked, b50_checked]
def b51 : LanfordPolyBox := [(-26287857377180, -26287857377179)]
theorem b51_checked : ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 3 0] = b51 := by decide +kernel
def b52 : LanfordPolyBox := [(1976838440356, 1976838440358), (-1145131130981, -1145131130979), (99596870410, 99596870412), (-309529326, -309529324), (-214068435, -214068434),
  (986760, 986761)]
theorem b52_checked : b6.mul b50 = b52 := by decide +kernel
def b53 : LanfordPolyBox := [(-24311018936824, -24311018936821), (-1145131130981, -1145131130979), (99596870410, 99596870412), (-309529326, -309529324), (-214068435, -214068434),
  (986760, 986761)]
theorem b53_checked : b51.add b52 = b53 := by decide +kernel
theorem b53_horner : comp ((rationalDerivList lanfordCenterFactoredRat).drop 3) b6 = b53 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 3 0]).add (b6.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 4) b6)) = b53
  rw [b50_horner, b51_checked, b52_checked, b53_checked]
def b54 : LanfordPolyBox := [(140676735955992, 140676735955993)]
theorem b54_checked : ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 2 0] = b54 := by decide +kernel
def b55 : LanfordPolyBox := [(8172115562069, 8172115562071), (-3495795777745, -3495795777743), (-216274847158, -216274847156), (16002540924, 16002540926), (22549126, 22549127),
  (-34503109, -34503108), (157514, 157516)]
theorem b55_checked : b6.mul b53 = b55 := by decide +kernel
def b56 : LanfordPolyBox := [(148848851518061, 148848851518064), (-3495795777745, -3495795777743), (-216274847158, -216274847156), (16002540924, 16002540926), (22549126, 22549127),
  (-34503109, -34503108), (157514, 157516)]
theorem b56_checked : b54.add b55 = b56 := by decide +kernel
theorem b56_horner : comp ((rationalDerivList lanfordCenterFactoredRat).drop 2) b6 = b56 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 2 0]).add (b6.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 3) b6)) = b56
  rw [b53_horner, b54_checked, b55_checked, b56_checked]
def b57 : LanfordPolyBox := [(-210328826169742, -210328826169741)]
theorem b57_checked : ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 1 0] = b57 := by decide +kernel
def b58 : LanfordPolyBox := [(-50035336612099, -50035336612097), (24935616928064, 24935616928066), (-485327934866, -485327934864), (-39902848610, -39902848608), (2546880788, 2546880789),
  (15197654, 15197655), (-5560627, -5560625), (25143, 25145)]
theorem b58_checked : b6.mul b56 = b58 := by decide +kernel
def b59 : LanfordPolyBox := [(-260364162781841, -260364162781838), (24935616928064, 24935616928066), (-485327934866, -485327934864), (-39902848610, -39902848608), (2546880788, 2546880789),
  (15197654, 15197655), (-5560627, -5560625), (25143, 25145)]
theorem b59_checked : b57.add b58 = b59 := by decide +kernel
theorem b59_horner : comp ((rationalDerivList lanfordCenterFactoredRat).drop 1) b6 = b59 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 1 0]).add (b6.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 2) b6)) = b59
  rw [b56_horner, b57_checked, b58_checked, b59_checked]
def b60 : LanfordPolyBox := [(-370203364255710, -370203364255709)]
theorem b60_checked : ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 0 0] = b60 := by decide +kernel
def b61 : LanfordPolyBox := [(87521055041095, 87521055041097), (-49943598496439, -49943598496436), (4143575952179, 4143575952182), (-64058853560, -64058853558), (-7225759955, -7225759953),
  (401445936, 401445938), (4295174, 4295176), (-896087, -896085), (4013, 4014)]
theorem b61_checked : b6.mul b59 = b61 := by decide +kernel
def b62 : LanfordPolyBox := [(-282682309214615, -282682309214612), (-49943598496439, -49943598496436), (4143575952179, 4143575952182), (-64058853560, -64058853558), (-7225759955, -7225759953),
  (401445936, 401445938), (4295174, 4295176), (-896087, -896085), (4013, 4014)]
theorem b62_checked : b60.add b61 = b62 := by decide +kernel
theorem b62_horner : comp (rationalDerivList lanfordCenterFactoredRat) b6 = b62 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 0 0]).add (b6.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 1) b6)) = b62
  rw [b59_horner, b60_checked, b61_checked, b62_checked]
def b63 : LanfordPolyBox := [(241076506766033, 241076506766036), (595488171458713, 595488171458720), (-18644051023553, -18644051023550), (-1555586473638, -1555586473636), (87578132573, 87578132575),
  (-1057011109, -1057011107), (-90355769, -90355767), (4277859, 4277861), (36233, 36235), (-7125, -7123),
  (28, 29)]
theorem b63_checked : b4.mul b36 = b63 := by decide +kernel
def b64 : LanfordPolyBox := [(-241076506766036, -241076506766033), (-595488171458720, -595488171458713), (18644051023550, 18644051023553), (1555586473636, 1555586473638), (-87578132575, -87578132573),
  (1057011107, 1057011109), (90355767, 90355769), (-4277861, -4277859), (-36235, -36233), (7123, 7125),
  (-29, -28)]
theorem b64_checked : b63.neg = b64 := by decide +kernel
def b65 : LanfordPolyBox := [(758923493233964, 758923493233967), (-595488171458720, -595488171458713), (18644051023550, 18644051023553), (1555586473636, 1555586473638), (-87578132575, -87578132573),
  (1057011107, 1057011109), (90355767, 90355769), (-4277861, -4277859), (-36235, -36233), (7123, 7125),
  (-29, -28)]
theorem b65_checked : b1.add b64 = b65 := by decide +kernel
def b66 : LanfordPolyBox := [(575964868582442, 575964868582448), (-903859926525919, -903859926525904), (382904979008891, 382904979008905), (-19843481463999, -19843481463991), (-1637996255506, -1637996255500),
  (163912732346, 163912732353), (-1967502064, -1967502058), (-347161501, -347161495), (19367498, 19367504), (-9579, -9573),
  (-37900, -37895), (1126, 1128), (26, 27), (-3, -2), (0, 1),
  (0, 1), (-1, 0), (-1, 0), (0, 1), (-1, 0),
  (0, 1)]
theorem b66_checked : b65.mul b65 = b66 := by decide +kernel
def b67 : LanfordPolyBox := [(-424035131417558, -424035131417552), (-903859926525919, -903859926525904), (382904979008891, 382904979008905), (-19843481463999, -19843481463991), (-1637996255506, -1637996255500),
  (163912732346, 163912732353), (-1967502064, -1967502058), (-347161501, -347161495), (19367498, 19367504), (-9579, -9573),
  (-37900, -37895), (1126, 1128), (26, 27), (-3, -2), (0, 1),
  (0, 1), (-1, 0), (-1, 0), (0, 1), (-1, 0),
  (0, 1)]
theorem b67_checked : b66.add b2 = b67 := by decide +kernel
def b68 : LanfordPolyBox := [(-169614052567024, -169614052567020), (-361543970610368, -361543970610361), (153161991603556, 153161991603562), (-7937392585600, -7937392585596), (-655198502203, -655198502200),
  (65565092938, 65565092942), (-787000826, -787000823), (-138864601, -138864598), (7746999, 7747002), (-3832, -3829),
  (-15160, -15158), (450, 452), (10, 11), (-2, 0), (0, 1),
  (0, 1), (-1, 0), (-1, 0), (0, 1), (-1, 0),
  (0, 1)]
theorem b68_checked : b67.scale (LanfordInterval.embed (2/5)) = b68 := by decide +kernel
def b69 : LanfordPolyBox := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b69_checked : b68.mul ([] : LanfordPolyBox) = b69 := by decide +kernel
def b70 : LanfordPolyBox := [(1057835068, 1057835069), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b70_checked : b7.add b69 = b70 := by decide +kernel
theorem b70_horner : comp ((lanfordCenterFactoredRat).drop 9) b68 = b70 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 9 0]).add (b68.mul (comp ((lanfordCenterFactoredRat).drop 10) b68)) = b70
  rw [show comp ((lanfordCenterFactoredRat).drop 10) b68=([] : LanfordPolyBox) by rfl]
  rw [b7_checked, b69_checked, b70_checked]
def b71 : LanfordPolyBox := [(-179423694, -179423692), (-382453892, -382453890), (162020125, 162020126), (-8396453, -8396452), (-693092, -693091),
  (69357, 69358), (-833, -832), (-147, -146), (8, 9), (-1, 0),
  (-1, 0), (0, 1), (0, 1), (-1, 0), (0, 1),
  (0, 1), (-1, 0), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b71_checked : b68.mul b70 = b71 := by decide +kernel
def b72 : LanfordPolyBox := [(-39391029422, -39391029419), (-382453892, -382453890), (162020125, 162020126), (-8396453, -8396452), (-693092, -693091),
  (69357, 69358), (-833, -832), (-147, -146), (8, 9), (-1, 0),
  (-1, 0), (0, 1), (0, 1), (-1, 0), (0, 1),
  (0, 1), (-1, 0), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b72_checked : b10.add b71 = b72 := by decide +kernel
theorem b72_horner : comp ((lanfordCenterFactoredRat).drop 8) b68 = b72 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 8 0]).add (b68.mul (comp ((lanfordCenterFactoredRat).drop 9) b68)) = b72
  rw [b70_horner, b10_checked, b71_checked, b72_checked]
def b73 : LanfordPolyBox := [(6681272134, 6681272136), (14306458736, 14306458739), (-5922415510, -5922415508), (196931421, 196931423), (56813199, 56813201),
  (-4665310, -4665308), (-164675, -164673), (38344, 38346), (-1103, -1102), (-129, -128),
  (11, 12), (-1, 1), (-1, 0), (-1, 1), (-1, 1),
  (-1, 0), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b73_checked : b68.mul b72 = b73 := by decide +kernel
def b74 : LanfordPolyBox := [(-65982309476, -65982309473), (14306458736, 14306458739), (-5922415510, -5922415508), (196931421, 196931423), (56813199, 56813201),
  (-4665310, -4665308), (-164675, -164673), (38344, 38346), (-1103, -1102), (-129, -128),
  (11, 12), (-1, 1), (-1, 0), (-1, 1), (-1, 1),
  (-1, 0), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b74_checked : b13.add b73 = b74 := by decide +kernel
theorem b74_horner : comp ((lanfordCenterFactoredRat).drop 7) b68 = b74 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 7 0]).add (b68.mul (comp ((lanfordCenterFactoredRat).drop 8) b68)) = b74
  rw [b72_horner, b13_checked, b73_checked, b74_checked]
def b75 : LanfordPolyBox := [(11191526907, 11191526908), (21428929712, 21428929714), (-14273870933, -14273870930), (4822744488, 4822744490), (-1058249110, -1058249108),
  (43722070, 43722072), (13723435, 13723438), (-1631894, -1631892), (-24018, -24016), (15160, 15162),
  (-745, -743), (-55, -53), (6, 8), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b75_checked : b68.mul b74 = b75 := by decide +kernel
def b76 : LanfordPolyBox := [(613189284061, 613189284063), (21428929712, 21428929714), (-14273870933, -14273870930), (4822744488, 4822744490), (-1058249110, -1058249108),
  (43722070, 43722072), (13723435, 13723438), (-1631894, -1631892), (-24018, -24016), (15160, 15162),
  (-745, -743), (-55, -53), (6, 8), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b76_checked : b16.add b75 = b76 := by decide +kernel
theorem b76_horner : comp ((lanfordCenterFactoredRat).drop 6) b68 = b76 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 6 0]).add (b68.mul (comp ((lanfordCenterFactoredRat).drop 7) b68)) = b76
  rw [b74_horner, b16_checked, b75_checked, b76_checked]
def b77 : LanfordPolyBox := [(-104005519461, -104005519460), (-225329536107, -225329536105), (88590840736, 88590840738), (2757600210, 2757600213), (-4322205301, -4322205299),
  (1253309784, 1253309786), (-208224069, -208224067), (6213725, 6213728), (3371518, 3371521), (-452442, -452440),
  (-2164, -2161), (4909, 4911), (-333, -331), (-18, -16), (2, 5),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b77_checked : b68.mul b76 = b77 := by decide +kernel
def b78 : LanfordPolyBox := [(-1028254323031, -1028254323029), (-225329536107, -225329536105), (88590840736, 88590840738), (2757600210, 2757600213), (-4322205301, -4322205299),
  (1253309784, 1253309786), (-208224069, -208224067), (6213725, 6213728), (3371518, 3371521), (-452442, -452440),
  (-2164, -2161), (4909, 4911), (-333, -331), (-18, -16), (2, 5),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b78_checked : b19.add b77 = b78 := by decide +kernel
theorem b78_horner : comp ((lanfordCenterFactoredRat).drop 5) b68 = b78 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 5 0]).add (b68.mul (comp ((lanfordCenterFactoredRat).drop 6) b68)) = b78
  rw [b76_horner, b19_checked, b77_checked, b78_checked]
def b79 : LanfordPolyBox := [(174406382798, 174406382799), (409978206526, 409978206529), (-91049196330, -91049196327), (-58847474346, -58847474343), (15767102312, 15767102315),
  (1149485555, 1149485558), (-1173703698, -1173703695), (304816497, 304816499), (-41692111, -41692108), (341483, 341486),
  (853333, 853336), (-114196, -114193), (-307, -304), (1442, 1445), (-119, -116),
  (-6, -3), (0, 3), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b79_checked : b68.mul b78 = b79 := by decide +kernel
def b80 : LanfordPolyBox := [(-6397557961497, -6397557961495), (409978206526, 409978206529), (-91049196330, -91049196327), (-58847474346, -58847474343), (15767102312, 15767102315),
  (1149485555, 1149485558), (-1173703698, -1173703695), (304816497, 304816499), (-41692111, -41692108), (341483, 341486),
  (853333, 853336), (-114196, -114193), (-307, -304), (1442, 1445), (-119, -116),
  (-6, -3), (0, 3), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b80_checked : b22.add b79 = b80 := by decide +kernel
theorem b80_horner : comp ((lanfordCenterFactoredRat).drop 4) b68 = b80 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 4 0]).add (b68.mul (comp ((lanfordCenterFactoredRat).drop 5) b68)) = b80
  rw [b78_horner, b22_checked, b79_checked, b80_checked]
def b81 : LanfordPolyBox := [(1085115732381, 1085115732382), (2243460442535, 2243460442537), (-1112644644263, -1112644644260), (156472654322, 156472654325), (5593863587, 5593863590),
  (-14874046425, -14874046422), (2757073805, 2757073808), (456705017, 456705020), (-306247474, -306247471), (71360845, 71360848),
  (-8233767, -8233764), (-186149, -186146), (217514, 217517), (-27424, -27421), (-199, -196),
  (404, 407), (-38, -35), (-3, 0), (-1, 2), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b81_checked : b68.mul b80 = b81 := by decide +kernel
def b82 : LanfordPolyBox := [(47977361051045, 47977361051047), (2243460442535, 2243460442537), (-1112644644263, -1112644644260), (156472654322, 156472654325), (5593863587, 5593863590),
  (-14874046425, -14874046422), (2757073805, 2757073808), (456705017, 456705020), (-306247474, -306247471), (71360845, 71360848),
  (-8233767, -8233764), (-186149, -186146), (217514, 217517), (-27424, -27421), (-199, -196),
  (404, 407), (-38, -35), (-3, 0), (-1, 2), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b82_checked : b25.add b81 = b82 := by decide +kernel
theorem b82_horner : comp ((lanfordCenterFactoredRat).drop 3) b68 = b82 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 3 0]).add (b68.mul (comp ((lanfordCenterFactoredRat).drop 4) b68)) = b82
  rw [b80_horner, b25_checked, b81_checked, b82_checked]
def b83 : LanfordPolyBox := [(-8137634639340, -8137634639338), (-17726448031236, -17726448031233), (6725918741338, 6725918741341), (338527721127, 338527721130), (-277177333655, -277177333652),
  (34973308570, 34973308573), (5363103316, 5363103319), (-3580705527, -3580705524), (434694837, 434694840), (156844771, 156844774),
  (-77751178, -77751175), (16262684, 16262687), (-1566560, -1566557), (-104843, -104840), (55012, 55015),
  (-6353, -6350), (-115, -112), (110, 113), (-12, -9), (-2, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b83_checked : b68.mul b82 = b83 := by decide +kernel
def b84 : LanfordPolyBox := [(-113302047724211, -113302047724208), (-17726448031236, -17726448031233), (6725918741338, 6725918741341), (338527721127, 338527721130), (-277177333655, -277177333652),
  (34973308570, 34973308573), (5363103316, 5363103319), (-3580705527, -3580705524), (434694837, 434694840), (156844771, 156844774),
  (-77751178, -77751175), (16262684, 16262687), (-1566560, -1566557), (-104843, -104840), (55012, 55015),
  (-6353, -6350), (-115, -112), (110, 113), (-12, -9), (-2, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b84_checked : b28.add b83 = b84 := by decide +kernel
theorem b84_horner : comp ((lanfordCenterFactoredRat).drop 2) b68 = b84 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 2 0]).add (b68.mul (comp ((lanfordCenterFactoredRat).drop 3) b68)) = b84
  rw [b82_horner, b28_checked, b83_checked, b84_checked]
def b85 : LanfordPolyBox := [(19217619478644, 19217619478646), (43970326900690, 43970326900694), (-12085487211128, -12085487211124), (-4304829677417, -4304829677413), (1169712733305, 1169712733309),
  (96928834514, 96928834518), (-64173985702, -64173985699), (6473854216, 6473854220), (1964771140, 1964771144), (-817186347, -817186343),
  (50485753, 50485756), (48635887, 48635891), (-19298349, -19298345), (3620207, 3620210), (-279021, -279018),
  (-38403, -38400), (13708, 13711), (-1424, -1420), (-52, -48), (28, 32),
  (-4, -1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b85_checked : b68.mul b84 = b85 := by decide +kernel
def b86 : LanfordPolyBox := [(-350985744777066, -350985744777063), (43970326900690, 43970326900694), (-12085487211128, -12085487211124), (-4304829677417, -4304829677413), (1169712733305, 1169712733309),
  (96928834514, 96928834518), (-64173985702, -64173985699), (6473854216, 6473854220), (1964771140, 1964771144), (-817186347, -817186343),
  (50485753, 50485756), (48635887, 48635891), (-19298349, -19298345), (3620207, 3620210), (-279021, -279018),
  (-38403, -38400), (13708, 13711), (-1424, -1420), (-52, -48), (28, 32),
  (-4, -1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b86_checked : b31.add b85 = b86 := by decide +kernel
theorem b86_horner : comp ((lanfordCenterFactoredRat).drop 1) b68 = b86 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 1 0]).add (b68.mul (comp ((lanfordCenterFactoredRat).drop 2) b68)) = b86
  rw [b84_horner, b31_checked, b85_checked, b86_checked]
def b87 : LanfordPolyBox := [(59532114564891, 59532114564894), (119438794456010, 119438794456015), (-67605013808103, -67605013808097), (14620089128079, 14620089128085), (-612096205875, -612096205870),
  (-1054573814136, -1054573814131), (200242966845, 200242966850), (29707271786, 29707271790), (-14320167738, -14320167733), (947770479, 947770484),
  (584419036, 584419040), (-175981276, -175981272), (-908450, -908446), (14080468, 14080473), (-4692976, -4692972),
  (786910, 786913), (-43990, -43987), (-12073, -12069), (3354, 3358), (-308, -304),
  (-21, -17), (6, 9), (-2, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b87_checked : b68.mul b86 = b87 := by decide +kernel
def b88 : LanfordPolyBox := [(1459067394812545, 1459067394812549), (119438794456010, 119438794456015), (-67605013808103, -67605013808097), (14620089128079, 14620089128085), (-612096205875, -612096205870),
  (-1054573814136, -1054573814131), (200242966845, 200242966850), (29707271786, 29707271790), (-14320167738, -14320167733), (947770479, 947770484),
  (584419036, 584419040), (-175981276, -175981272), (-908450, -908446), (14080468, 14080473), (-4692976, -4692972),
  (786910, 786913), (-43990, -43987), (-12073, -12069), (3354, 3358), (-308, -304),
  (-21, -17), (6, 9), (-2, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b88_checked : b34.add b87 = b88 := by decide +kernel
theorem b88_horner : comp (lanfordCenterFactoredRat) b68 = b88 := by
  change (ofRationals [(lanfordCenterFactoredRat).getD 0 0]).add (b68.mul (comp ((lanfordCenterFactoredRat).drop 1) b68)) = b88
  rw [b86_horner, b34_checked, b87_checked, b88_checked]
def b89 : LanfordPolyBox := [(9520515612, 9520515613), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b89_checked : b37.add b69 = b89 := by decide +kernel
theorem b89_horner : comp ((rationalDerivList lanfordCenterFactoredRat).drop 8) b68 = b89 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 8 0]).add (b68.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 9) b68)) = b89
  rw [show comp ((rationalDerivList lanfordCenterFactoredRat).drop 9) b68=([] : LanfordPolyBox) by rfl]
  rw [b37_checked, b69_checked, b89_checked]
def b90 : LanfordPolyBox := [(-1614813236, -1614813235), (-3442085017, -3442085016), (1458181132, 1458181133), (-75568071, -75568070), (-6237828, -6237827),
  (624213, 624214), (-7493, -7492), (-1323, -1322), (73, 74), (-1, 0),
  (-1, 0), (0, 1), (0, 1), (-1, 0), (0, 1),
  (0, 1), (-1, 0), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b90_checked : b68.mul b89 = b90 := by decide +kernel
def b91 : LanfordPolyBox := [(-315307659059, -315307659057), (-3442085017, -3442085016), (1458181132, 1458181133), (-75568071, -75568070), (-6237828, -6237827),
  (624213, 624214), (-7493, -7492), (-1323, -1322), (73, 74), (-1, 0),
  (-1, 0), (0, 1), (0, 1), (-1, 0), (0, 1),
  (0, 1), (-1, 0), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b91_checked : b39.add b90 = b91 := by decide +kernel
theorem b91_horner : comp ((rationalDerivList lanfordCenterFactoredRat).drop 7) b68 = b91 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 7 0]).add (b68.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 8) b68)) = b91
  rw [b89_horner, b39_checked, b90_checked, b91_checked]
def b92 : LanfordPolyBox := [(53480609858, 53480609859), (114581409008, 114581409010), (-47296011957, -47296011955), (1461144888, 1461144890), (485627415, 485627417),
  (-39416867, -39416865), (-1512927, -1512925), (339662, 339664), (-9617, -9616), (-1157, -1155),
  (99, 100), (-1, 0), (-1, 0), (-1, 1), (-1, 1),
  (-1, 0), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b92_checked : b68.mul b91 = b92 := by decide +kernel
def b93 : LanfordPolyBox := [(-455164461406, -455164461404), (114581409008, 114581409010), (-47296011957, -47296011955), (1461144888, 1461144890), (485627415, 485627417),
  (-39416867, -39416865), (-1512927, -1512925), (339662, 339664), (-9617, -9616), (-1157, -1155),
  (99, 100), (-1, 0), (-1, 0), (-1, 1), (-1, 1),
  (-1, 0), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b93_checked : b42.add b92 = b93 := by decide +kernel
theorem b93_horner : comp ((rationalDerivList lanfordCenterFactoredRat).drop 6) b68 = b93 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 6 0]).add (b68.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 7) b68)) = b93
  rw [b91_horner, b42_checked, b92_checked, b93_checked]
def b94 : LanfordPolyBox := [(77202288883, 77202288884), (145127349525, 145127349527), (-103118044730, -103118044728), (38014093075, 38014093078), (-8465843299, -8465843297),
  (325392397, 325392399), (116148556, 116148558), (-13487681, -13487679), (-244626, -244624), (131677, 131679),
  (-6307, -6305), (-486, -484), (64, 65), (-2, 0), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b94_checked : b68.mul b93 = b94 := by decide +kernel
def b95 : LanfordPolyBox := [(3689188831810, 3689188831812), (145127349525, 145127349527), (-103118044730, -103118044728), (38014093075, 38014093078), (-8465843299, -8465843297),
  (325392397, 325392399), (116148556, 116148558), (-13487681, -13487679), (-244626, -244624), (131677, 131679),
  (-6307, -6305), (-486, -484), (64, 65), (-2, 0), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b95_checked : b45.add b94 = b95 := by decide +kernel
theorem b95_horner : comp ((rationalDerivList lanfordCenterFactoredRat).drop 5) b68 = b95 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 5 0]).add (b68.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 6) b68)) = b95
  rw [b93_horner, b45_checked, b94_checked, b95_checked]
def b96 : LanfordPolyBox := [(-625738268449, -625738268448), (-1358419616477, -1358419616475), (530063860148, 530063860150), (23779436759, 23779436762), (-31670689007, -31670689004),
  (9793180871, 9793180873), (-1661547607, -1661547605), (45035124, 45035126), (28253444, 28253446), (-3704357, -3704355),
  (-31187, -31184), (42137, 42139), (-2772, -2770), (-154, -152), (29, 31),
  (-2, 0), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b96_checked : b68.mul b95 = b96 := by decide +kernel
def b97 : LanfordPolyBox := [(-5246982286297, -5246982286295), (-1358419616477, -1358419616475), (530063860148, 530063860150), (23779436759, 23779436762), (-31670689007, -31670689004),
  (9793180871, 9793180873), (-1661547607, -1661547605), (45035124, 45035126), (28253444, 28253446), (-3704357, -3704355),
  (-31187, -31184), (42137, 42139), (-2772, -2770), (-154, -152), (29, 31),
  (-2, 0), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b97_checked : b48.add b96 = b97 := by decide +kernel
theorem b97_horner : comp ((rationalDerivList lanfordCenterFactoredRat).drop 4) b68 = b97 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 4 0]).add (b68.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 5) b68)) = b97
  rw [b95_horner, b48_checked, b96_checked, b97_checked]
def b98 : LanfordPolyBox := [(889961929325, 889961929327), (2127421865746, 2127421865748), (-402416114422, -402416114420), (-362085614910, -362085614908), (92180243148, 92180243151),
  (9770082115, 9770082118), (-8730568780, -8730568778), (2365380839, 2365380841), (-331252106, -331252103), (1903678, 1903680),
  (7071016, 7071019), (-929054, -929051), (-6005, -6002), (12279, 12281), (-973, -971),
  (-44, -41), (10, 13), (-2, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b98_checked : b68.mul b97 = b98 := by decide +kernel
def b99 : LanfordPolyBox := [(-25397895447855, -25397895447852), (2127421865746, 2127421865748), (-402416114422, -402416114420), (-362085614910, -362085614908), (92180243148, 92180243151),
  (9770082115, 9770082118), (-8730568780, -8730568778), (2365380839, 2365380841), (-331252106, -331252103), (1903678, 1903680),
  (7071016, 7071019), (-929054, -929051), (-6005, -6002), (12279, 12281), (-973, -971),
  (-44, -41), (10, 13), (-2, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b99_checked : b51.add b98 = b99 := by decide +kernel
theorem b99_horner : comp ((rationalDerivList lanfordCenterFactoredRat).drop 3) b68 = b99 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 3 0]).add (b68.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 4) b68)) = b99
  rw [b97_horner, b51_checked, b98_checked, b99_checked]
def b100 : LanfordPolyBox := [(4307839973583, 4307839973585), (8821615321194, 8821615321196), (-4590893369854, -4590893369851), (734339165321, 734339165324), (53394433281, 53394433284),
  (-90307072566, -90307072563), (15364173384, 15364173387), (3732723216, 3732723218), (-2298056463, -2298056461), (551023586, 551023589),
  (-65061971, -65061968), (-1623607, -1623604), (1783170, 1783173), (-221869, -221866), (-2467, -2464),
  (3421, 3423), (-300, -297), (-13, -10), (2, 5), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b100_checked : b68.mul b99 = b100 := by decide +kernel
def b101 : LanfordPolyBox := [(144984575929575, 144984575929578), (8821615321194, 8821615321196), (-4590893369854, -4590893369851), (734339165321, 734339165324), (53394433281, 53394433284),
  (-90307072566, -90307072563), (15364173384, 15364173387), (3732723216, 3732723218), (-2298056463, -2298056461), (551023586, 551023589),
  (-65061971, -65061968), (-1623607, -1623604), (1783170, 1783173), (-221869, -221866), (-2467, -2464),
  (3421, 3423), (-300, -297), (-13, -10), (2, 5), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b101_checked : b54.add b100 = b101 := by decide +kernel
theorem b101_horner : comp ((rationalDerivList lanfordCenterFactoredRat).drop 2) b68 = b101 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 2 0]).add (b68.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 3) b68)) = b101
  rw [b99_horner, b54_checked, b100_checked, b101_checked]
def b102 : LanfordPolyBox := [(-24591421483128, -24591421483126), (-53914569183656, -53914569183652), (19795404600111, 19795404600115), (1735592249540, 1735592249543), (-1142717016622, -1142717016618),
  (148651503253, 148651503256), (35865490878, 35865490882), (-21252586349, -21252586345), (2126923464, 2126923467), (1249944201, 1249944204),
  (-585956195, -585956191), (125065568, 125065571), (-12302805, -12302802), (-856803, -856800), (446798, 446802),
  (-51112, -51109), (-1123, -1120), (929, 932), (-85, -82), (-5, -2),
  (0, 3), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b102_checked : b68.mul b101 = b102 := by decide +kernel
def b103 : LanfordPolyBox := [(-234920247652870, -234920247652867), (-53914569183656, -53914569183652), (19795404600111, 19795404600115), (1735592249540, 1735592249543), (-1142717016622, -1142717016618),
  (148651503253, 148651503256), (35865490878, 35865490882), (-21252586349, -21252586345), (2126923464, 2126923467), (1249944201, 1249944204),
  (-585956195, -585956191), (125065568, 125065571), (-12302805, -12302802), (-856803, -856800), (446798, 446802),
  (-51112, -51109), (-1123, -1120), (929, 932), (-85, -82), (-5, -2),
  (0, 3), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b103_checked : b57.add b102 = b103 := by decide +kernel
theorem b103_horner : comp ((rationalDerivList lanfordCenterFactoredRat).drop 1) b68 = b103 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 1 0]).add (b68.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 2) b68)) = b103
  rw [b101_horner, b57_checked, b102_checked, b103_checked]
def b104 : LanfordPolyBox := [(39845775234450, 39845775234453), (94078667684831, 94078667684835), (-19845944378541, -19845944378535), (-13844298574704, -13844298574699), (3180092040109, 3180092040113),
  (516554108538, 516554108543), (-264944187895, -264944187890), (22711522200, 22711522205), (12488901659, 12488901664), (-4697601551, -4697601547),
  (128993331, 128993335), (381529728, 381529732), (-145642531, -145642527), (27732958, 27732962), (-2175587, -2175584),
  (-308256, -308252), (110465, 110469), (-11381, -11377), (-451, -448), (247, 250),
  (-24, -20), (-3, 0), (-1, 2), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b104_checked : b68.mul b103 = b104 := by decide +kernel
def b105 : LanfordPolyBox := [(-330357589021260, -330357589021256), (94078667684831, 94078667684835), (-19845944378541, -19845944378535), (-13844298574704, -13844298574699), (3180092040109, 3180092040113),
  (516554108538, 516554108543), (-264944187895, -264944187890), (22711522200, 22711522205), (12488901659, 12488901664), (-4697601551, -4697601547),
  (128993331, 128993335), (381529728, 381529732), (-145642531, -145642527), (27732958, 27732962), (-2175587, -2175584),
  (-308256, -308252), (110465, 110469), (-11381, -11377), (-451, -448), (247, 250),
  (-24, -20), (-3, 0), (-1, 2), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b105_checked : b60.add b104 = b105 := by decide +kernel
theorem b105_horner : comp (rationalDerivList lanfordCenterFactoredRat) b68 = b105 := by
  change (ofRationals [(rationalDerivList lanfordCenterFactoredRat).getD 0 0]).add (b68.mul (comp ((rationalDerivList lanfordCenterFactoredRat).drop 1) b68)) = b105
  rw [b103_horner, b60_checked, b104_checked, b105_checked]
def b106 : LanfordPolyBox := [(840371560306133, 840371560306145), (-1249999998719134, -1249999998719104), (411790117308398, 411790117308431), (86306852807024, 86306852807050), (-44213383422083, -44213383422060),
  (6928994947743, 6928994947766), (671475352270, 671475352290), (-591307194747, -591307194727), (66020155909, 66020155929), (22514914586, 22514914606),
  (-7098898471, -7098898453), (4206297, 4206310), (391797726, 391797737), (-74098771, -74098760), (-13065671, -13065660),
  (10492300, 10492310), (-2842090, -2842081), (404187, 404196), (-9549, -9540), (-9054, -9043),
  (1991, 2001), (-153, -145), (-20, -12), (2, 8), (-3, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-1, 2), (-2, 1),
  (-1, 2), (-2, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 0), (0, 1), (-1, 0),
  (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b106_checked : b66.mul b88 = b106 := by decide +kernel
def b107 : LanfordPolyBox := [(-840371560306145, -840371560306133), (1249999998719104, 1249999998719134), (-411790117308431, -411790117308398), (-86306852807050, -86306852807024), (44213383422060, 44213383422083),
  (-6928994947766, -6928994947743), (-671475352290, -671475352270), (591307194727, 591307194747), (-66020155929, -66020155909), (-22514914606, -22514914586),
  (7098898453, 7098898471), (-4206310, -4206297), (-391797737, -391797726), (74098760, 74098771), (13065660, 13065671),
  (-10492310, -10492300), (2842081, 2842090), (-404196, -404187), (9540, 9549), (9043, 9054),
  (-2001, -1991), (145, 153), (12, 20), (-8, -2), (-2, 3),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 1), (-1, 2),
  (-2, 1), (-1, 2), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (0, 1), (-1, 0), (0, 1),
  (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b107_checked : b106.neg = b107 := by decide +kernel
def b108 : LanfordPolyBox := [(159628439693855, 159628439693867), (1249999998719104, 1249999998719134), (-411790117308431, -411790117308398), (-86306852807050, -86306852807024), (44213383422060, 44213383422083),
  (-6928994947766, -6928994947743), (-671475352290, -671475352270), (591307194727, 591307194747), (-66020155929, -66020155909), (-22514914606, -22514914586),
  (7098898453, 7098898471), (-4206310, -4206297), (-391797737, -391797726), (74098760, 74098771), (13065660, 13065671),
  (-10492310, -10492300), (2842081, 2842090), (-404196, -404187), (9540, 9549), (9043, 9054),
  (-2001, -1991), (145, 153), (12, 20), (-8, -2), (-2, 3),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 2), (-2, 2),
  (-2, 2), (-2, 2), (-2, 2), (-2, 1), (-1, 2),
  (-2, 1), (-1, 2), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
  (-1, 1), (-1, 1), (0, 1), (-1, 0), (0, 1),
  (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem b108_checked : b1.add b107 = b108 := by decide +kernel
end FeigenbaumTangency.LanfordPolyBox.CenterTrace
