/- Frozen reference for family 066. Keep separate from the candidate import graph. -/
import NT.Combinatorics.MincNine.Replay.L1B089
import NT.Combinatorics.MincNine.Replay.L2B084

namespace Minc

set_option maxRecDepth 8192

theorem orderNineJoin0_8 : checkSlice remainingWires 0 8 = true :=
  checkSlice_extend _ 0 4 4 orderNineWindow0_4 orderNineWindow4_4

theorem orderNineJoin8_4 : checkSlice remainingWires 8 4 = true :=
  checkSlice_extend _ 8 2 2 orderNineWindow8_2 orderNineWindow10_2

theorem orderNineJoin0_12 : checkSlice remainingWires 0 12 = true :=
  checkSlice_extend _ 0 8 4 orderNineJoin0_8 orderNineJoin8_4

theorem orderNineJoin12_3 : checkSlice remainingWires 12 3 = true :=
  checkSlice_extend _ 12 2 1 orderNineWindow12_2 orderNineWindow14_1

theorem orderNineJoin15_3 : checkSlice remainingWires 15 3 = true :=
  checkSlice_extend _ 15 1 2 orderNineWindow15_1 orderNineWindow16_2

theorem orderNineJoin12_6 : checkSlice remainingWires 12 6 = true :=
  checkSlice_extend _ 12 3 3 orderNineJoin12_3 orderNineJoin15_3

theorem orderNineJoin0_18 : checkSlice remainingWires 0 18 = true :=
  checkSlice_extend _ 0 12 6 orderNineJoin0_12 orderNineJoin12_6

theorem orderNineJoin18_4 : checkSlice remainingWires 18 4 = true :=
  checkSlice_extend _ 18 1 3 orderNineWindow18_1 orderNineWindow19_3

theorem orderNineJoin22_5 : checkSlice remainingWires 22 5 = true :=
  checkSlice_extend _ 22 3 2 orderNineWindow22_3 orderNineWindow25_2

theorem orderNineJoin18_9 : checkSlice remainingWires 18 9 = true :=
  checkSlice_extend _ 18 4 5 orderNineJoin18_4 orderNineJoin22_5

theorem orderNineJoin27_4 : checkSlice remainingWires 27 4 = true :=
  checkSlice_extend _ 27 2 2 orderNineWindow27_2 orderNineWindow29_2

theorem orderNineJoin32_12 : checkSlice remainingWires 32 12 = true :=
  checkSlice_extend _ 32 4 8 orderNineWindow32_4 orderNineWindow36_8

theorem orderNineJoin31_13 : checkSlice remainingWires 31 13 = true :=
  checkSlice_extend _ 31 1 12 orderNineWindow31_1 orderNineJoin32_12

theorem orderNineJoin27_17 : checkSlice remainingWires 27 17 = true :=
  checkSlice_extend _ 27 4 13 orderNineJoin27_4 orderNineJoin31_13

theorem orderNineJoin18_26 : checkSlice remainingWires 18 26 = true :=
  checkSlice_extend _ 18 9 17 orderNineJoin18_9 orderNineJoin27_17

theorem orderNineJoin0_44 : checkSlice remainingWires 0 44 = true :=
  checkSlice_extend _ 0 18 26 orderNineJoin0_18 orderNineJoin18_26

theorem orderNineJoin44_6 : checkSlice remainingWires 44 6 = true :=
  checkSlice_extend _ 44 4 2 orderNineWindow44_4 orderNineWindow48_2

theorem orderNineJoin50_4 : checkSlice remainingWires 50 4 = true :=
  checkSlice_extend _ 50 2 2 orderNineWindow50_2 orderNineWindow52_2

theorem orderNineJoin44_10 : checkSlice remainingWires 44 10 = true :=
  checkSlice_extend _ 44 6 4 orderNineJoin44_6 orderNineJoin50_4

theorem orderNineJoin54_8 : checkSlice remainingWires 54 8 = true :=
  checkSlice_extend _ 54 4 4 orderNineWindow54_4 orderNineWindow58_4

theorem orderNineJoin62_4 : checkSlice remainingWires 62 4 = true :=
  checkSlice_extend _ 62 2 2 orderNineWindow62_2 orderNineWindow64_2

theorem orderNineJoin54_12 : checkSlice remainingWires 54 12 = true :=
  checkSlice_extend _ 54 8 4 orderNineJoin54_8 orderNineJoin62_4

theorem orderNineJoin44_22 : checkSlice remainingWires 44 22 = true :=
  checkSlice_extend _ 44 10 12 orderNineJoin44_10 orderNineJoin54_12

theorem orderNineJoin66_3 : checkSlice remainingWires 66 3 = true :=
  checkSlice_extend _ 66 2 1 orderNineWindow66_2 orderNineWindow68_1

theorem orderNineJoin69_3 : checkSlice remainingWires 69 3 = true :=
  checkSlice_extend _ 69 2 1 orderNineWindow69_2 orderNineWindow71_1

theorem orderNineJoin66_6 : checkSlice remainingWires 66 6 = true :=
  checkSlice_extend _ 66 3 3 orderNineJoin66_3 orderNineJoin69_3

theorem orderNineJoin72_6 : checkSlice remainingWires 72 6 = true :=
  checkSlice_extend _ 72 3 3 orderNineWindow72_3 orderNineWindow75_3

theorem orderNineJoin80_4 : checkSlice remainingWires 80 4 = true :=
  checkSlice_extend _ 80 2 2 orderNineWindow80_2 orderNineWindow82_2

theorem orderNineJoin78_6 : checkSlice remainingWires 78 6 = true :=
  checkSlice_extend _ 78 2 4 orderNineWindow78_2 orderNineJoin80_4

theorem orderNineJoin72_12 : checkSlice remainingWires 72 12 = true :=
  checkSlice_extend _ 72 6 6 orderNineJoin72_6 orderNineJoin78_6

theorem orderNineJoin66_18 : checkSlice remainingWires 66 18 = true :=
  checkSlice_extend _ 66 6 12 orderNineJoin66_6 orderNineJoin72_12

theorem orderNineJoin44_40 : checkSlice remainingWires 44 40 = true :=
  checkSlice_extend _ 44 22 18 orderNineJoin44_22 orderNineJoin66_18

theorem orderNineJoin0_84 : checkSlice remainingWires 0 84 = true :=
  checkSlice_extend _ 0 44 40 orderNineJoin0_44 orderNineJoin44_40

theorem orderNineJoin84_4 : checkSlice remainingWires 84 4 = true :=
  checkSlice_extend _ 84 1 3 orderNineWindow84_1 orderNineWindow85_3

theorem orderNineJoin88_5 : checkSlice remainingWires 88 5 = true :=
  checkSlice_extend _ 88 3 2 orderNineWindow88_3 orderNineWindow91_2

theorem orderNineJoin84_9 : checkSlice remainingWires 84 9 = true :=
  checkSlice_extend _ 84 4 5 orderNineJoin84_4 orderNineJoin88_5

theorem orderNineJoin93_3 : checkSlice remainingWires 93 3 = true :=
  checkSlice_extend _ 93 2 1 orderNineWindow93_2 orderNineWindow95_1

theorem orderNineJoin96_3 : checkSlice remainingWires 96 3 = true :=
  checkSlice_extend _ 96 1 2 orderNineWindow96_1 orderNineWindow97_2

theorem orderNineJoin93_6 : checkSlice remainingWires 93 6 = true :=
  checkSlice_extend _ 93 3 3 orderNineJoin93_3 orderNineJoin96_3

theorem orderNineJoin84_15 : checkSlice remainingWires 84 15 = true :=
  checkSlice_extend _ 84 9 6 orderNineJoin84_9 orderNineJoin93_6

theorem orderNineJoin99_3 : checkSlice remainingWires 99 3 = true :=
  checkSlice_extend _ 99 2 1 orderNineWindow99_2 orderNineWindow101_1

theorem orderNineJoin102_3 : checkSlice remainingWires 102 3 = true :=
  checkSlice_extend _ 102 2 1 orderNineWindow102_2 orderNineWindow104_1

theorem orderNineJoin99_6 : checkSlice remainingWires 99 6 = true :=
  checkSlice_extend _ 99 3 3 orderNineJoin99_3 orderNineJoin102_3

theorem orderNineJoin105_2 : checkSlice remainingWires 105 2 = true :=
  checkSlice_extend _ 105 1 1 orderNineWindow105_1 orderNineWindow106_1

theorem orderNineJoin108_3 : checkSlice remainingWires 108 3 = true :=
  checkSlice_extend _ 108 2 1 orderNineWindow108_2 orderNineWindow110_1

theorem orderNineJoin107_4 : checkSlice remainingWires 107 4 = true :=
  checkSlice_extend _ 107 1 3 orderNineWindow107_1 orderNineJoin108_3

theorem orderNineJoin105_6 : checkSlice remainingWires 105 6 = true :=
  checkSlice_extend _ 105 2 4 orderNineJoin105_2 orderNineJoin107_4

theorem orderNineJoin99_12 : checkSlice remainingWires 99 12 = true :=
  checkSlice_extend _ 99 6 6 orderNineJoin99_6 orderNineJoin105_6

theorem orderNineJoin84_27 : checkSlice remainingWires 84 27 = true :=
  checkSlice_extend _ 84 15 12 orderNineJoin84_15 orderNineJoin99_12

theorem orderNineJoin111_5 : checkSlice remainingWires 111 5 = true :=
  checkSlice_extend _ 111 3 2 orderNineWindow111_3 orderNineWindow114_2

theorem orderNineJoin116_3 : checkSlice remainingWires 116 3 = true :=
  checkSlice_extend _ 116 2 1 orderNineWindow116_2 orderNineWindow118_1

theorem orderNineJoin111_8 : checkSlice remainingWires 111 8 = true :=
  checkSlice_extend _ 111 5 3 orderNineJoin111_5 orderNineJoin116_3

theorem orderNineJoin119_2 : checkSlice remainingWires 119 2 = true :=
  checkSlice_extend _ 119 1 1 orderNineWindow119_1 orderNineWindow120_1

theorem orderNineJoin123_2 : checkSlice remainingWires 123 2 = true :=
  checkSlice_extend _ 123 1 1 orderNineWindow123_1 orderNineWindow124_1

theorem orderNineJoin121_4 : checkSlice remainingWires 121 4 = true :=
  checkSlice_extend _ 121 2 2 orderNineWindow121_2 orderNineJoin123_2

theorem orderNineJoin119_6 : checkSlice remainingWires 119 6 = true :=
  checkSlice_extend _ 119 2 4 orderNineJoin119_2 orderNineJoin121_4

theorem orderNineJoin111_14 : checkSlice remainingWires 111 14 = true :=
  checkSlice_extend _ 111 8 6 orderNineJoin111_8 orderNineJoin119_6

theorem orderNineJoin125_3 : checkSlice remainingWires 125 3 = true :=
  checkSlice_extend _ 125 1 2 orderNineWindow125_1 orderNineWindow126_2

theorem orderNineJoin128_2 : checkSlice remainingWires 128 2 = true :=
  checkSlice_extend _ 128 1 1 orderNineWindow128_1 orderNineWindow129_1

theorem orderNineJoin125_5 : checkSlice remainingWires 125 5 = true :=
  checkSlice_extend _ 125 3 2 orderNineJoin125_3 orderNineJoin128_2

theorem orderNineJoin130_2 : checkSlice remainingWires 130 2 = true :=
  checkSlice_extend _ 130 1 1 orderNineWindow130_1 orderNineWindow131_1

theorem orderNineJoin134_3 : checkSlice remainingWires 134 3 = true :=
  checkSlice_extend _ 134 2 1 orderNineWindow134_2 orderNineWindow136_1

theorem orderNineJoin132_5 : checkSlice remainingWires 132 5 = true :=
  checkSlice_extend _ 132 2 3 orderNineWindow132_2 orderNineJoin134_3

theorem orderNineJoin130_7 : checkSlice remainingWires 130 7 = true :=
  checkSlice_extend _ 130 2 5 orderNineJoin130_2 orderNineJoin132_5

theorem orderNineJoin125_12 : checkSlice remainingWires 125 12 = true :=
  checkSlice_extend _ 125 5 7 orderNineJoin125_5 orderNineJoin130_7

theorem orderNineJoin111_26 : checkSlice remainingWires 111 26 = true :=
  checkSlice_extend _ 111 14 12 orderNineJoin111_14 orderNineJoin125_12

theorem orderNineJoin84_53 : checkSlice remainingWires 84 53 = true :=
  checkSlice_extend _ 84 27 26 orderNineJoin84_27 orderNineJoin111_26

theorem orderNineJoin0_137 : checkSlice remainingWires 0 137 = true :=
  checkSlice_extend _ 0 84 53 orderNineJoin0_84 orderNineJoin84_53

theorem orderNineJoin137_3 : checkSlice remainingWires 137 3 = true :=
  checkSlice_extend _ 137 1 2 orderNineWindow137_1 orderNineWindow138_2

theorem orderNineJoin140_2 : checkSlice remainingWires 140 2 = true :=
  checkSlice_extend _ 140 1 1 orderNineWindow140_1 orderNineWindow141_1

theorem orderNineJoin137_5 : checkSlice remainingWires 137 5 = true :=
  checkSlice_extend _ 137 3 2 orderNineJoin137_3 orderNineJoin140_2

theorem orderNineJoin142_3 : checkSlice remainingWires 142 3 = true :=
  checkSlice_extend _ 142 1 2 orderNineWindow142_1 orderNineWindow143_2

theorem orderNineJoin145_3 : checkSlice remainingWires 145 3 = true :=
  checkSlice_extend _ 145 1 2 orderNineWindow145_1 orderNineWindow146_2

theorem orderNineJoin142_6 : checkSlice remainingWires 142 6 = true :=
  checkSlice_extend _ 142 3 3 orderNineJoin142_3 orderNineJoin145_3

theorem orderNineJoin137_11 : checkSlice remainingWires 137 11 = true :=
  checkSlice_extend _ 137 5 6 orderNineJoin137_5 orderNineJoin142_6

theorem orderNineJoin148_4 : checkSlice remainingWires 148 4 = true :=
  checkSlice_extend _ 148 3 1 orderNineWindow148_3 orderNineWindow151_1

theorem orderNineJoin152_3 : checkSlice remainingWires 152 3 = true :=
  checkSlice_extend _ 152 2 1 orderNineWindow152_2 orderNineWindow154_1

theorem orderNineJoin148_7 : checkSlice remainingWires 148 7 = true :=
  checkSlice_extend _ 148 4 3 orderNineJoin148_4 orderNineJoin152_3

theorem orderNineJoin155_5 : checkSlice remainingWires 155 5 = true :=
  checkSlice_extend _ 155 2 3 orderNineWindow155_2 orderNineWindow157_3

theorem orderNineJoin161_4 : checkSlice remainingWires 161 4 = true :=
  checkSlice_extend _ 161 2 2 orderNineWindow161_2 orderNineWindow163_2

theorem orderNineJoin160_5 : checkSlice remainingWires 160 5 = true :=
  checkSlice_extend _ 160 1 4 orderNineWindow160_1 orderNineJoin161_4

theorem orderNineJoin155_10 : checkSlice remainingWires 155 10 = true :=
  checkSlice_extend _ 155 5 5 orderNineJoin155_5 orderNineJoin160_5

theorem orderNineJoin148_17 : checkSlice remainingWires 148 17 = true :=
  checkSlice_extend _ 148 7 10 orderNineJoin148_7 orderNineJoin155_10

theorem orderNineJoin137_28 : checkSlice remainingWires 137 28 = true :=
  checkSlice_extend _ 137 11 17 orderNineJoin137_11 orderNineJoin148_17

theorem orderNineJoin165_7 : checkSlice remainingWires 165 7 = true :=
  checkSlice_extend _ 165 5 2 orderNineWindow165_5 orderNineWindow170_2

theorem orderNineJoin172_4 : checkSlice remainingWires 172 4 = true :=
  checkSlice_extend _ 172 2 2 orderNineWindow172_2 orderNineWindow174_2

theorem orderNineJoin165_11 : checkSlice remainingWires 165 11 = true :=
  checkSlice_extend _ 165 7 4 orderNineJoin165_7 orderNineJoin172_4

theorem orderNineJoin176_2 : checkSlice remainingWires 176 2 = true :=
  checkSlice_extend _ 176 1 1 orderNineWindow176_1 orderNineWindow177_1

theorem orderNineJoin178_3 : checkSlice remainingWires 178 3 = true :=
  checkSlice_extend _ 178 2 1 orderNineWindow178_2 orderNineWindow180_1

theorem orderNineJoin176_5 : checkSlice remainingWires 176 5 = true :=
  checkSlice_extend _ 176 2 3 orderNineJoin176_2 orderNineJoin178_3

theorem orderNineJoin165_16 : checkSlice remainingWires 165 16 = true :=
  checkSlice_extend _ 165 11 5 orderNineJoin165_11 orderNineJoin176_5

theorem orderNineJoin181_6 : checkSlice remainingWires 181 6 = true :=
  checkSlice_extend _ 181 3 3 orderNineWindow181_3 orderNineWindow184_3

theorem orderNineJoin187_4 : checkSlice remainingWires 187 4 = true :=
  checkSlice_extend _ 187 2 2 orderNineWindow187_2 orderNineWindow189_2

theorem orderNineJoin181_10 : checkSlice remainingWires 181 10 = true :=
  checkSlice_extend _ 181 6 4 orderNineJoin181_6 orderNineJoin187_4

theorem orderNineJoin191_3 : checkSlice remainingWires 191 3 = true :=
  checkSlice_extend _ 191 2 1 orderNineWindow191_2 orderNineWindow193_1

theorem orderNineJoin197_5 : checkSlice remainingWires 197 5 = true :=
  checkSlice_extend _ 197 3 2 orderNineWindow197_3 orderNineWindow200_2

theorem orderNineJoin194_8 : checkSlice remainingWires 194 8 = true :=
  checkSlice_extend _ 194 3 5 orderNineWindow194_3 orderNineJoin197_5

theorem orderNineJoin191_11 : checkSlice remainingWires 191 11 = true :=
  checkSlice_extend _ 191 3 8 orderNineJoin191_3 orderNineJoin194_8

theorem orderNineJoin181_21 : checkSlice remainingWires 181 21 = true :=
  checkSlice_extend _ 181 10 11 orderNineJoin181_10 orderNineJoin191_11

theorem orderNineJoin165_37 : checkSlice remainingWires 165 37 = true :=
  checkSlice_extend _ 165 16 21 orderNineJoin165_16 orderNineJoin181_21

theorem orderNineJoin137_65 : checkSlice remainingWires 137 65 = true :=
  checkSlice_extend _ 137 28 37 orderNineJoin137_28 orderNineJoin165_37

theorem orderNineJoin202_3 : checkSlice remainingWires 202 3 = true :=
  checkSlice_extend _ 202 2 1 orderNineWindow202_2 orderNineWindow204_1

theorem orderNineJoin205_3 : checkSlice remainingWires 205 3 = true :=
  checkSlice_extend _ 205 2 1 orderNineWindow205_2 orderNineWindow207_1

theorem orderNineJoin202_6 : checkSlice remainingWires 202 6 = true :=
  checkSlice_extend _ 202 3 3 orderNineJoin202_3 orderNineJoin205_3

theorem orderNineJoin208_2 : checkSlice remainingWires 208 2 = true :=
  checkSlice_extend _ 208 1 1 orderNineWindow208_1 orderNineWindow209_1

theorem orderNineJoin210_3 : checkSlice remainingWires 210 3 = true :=
  checkSlice_extend _ 210 1 2 orderNineWindow210_1 orderNineWindow211_2

theorem orderNineJoin208_5 : checkSlice remainingWires 208 5 = true :=
  checkSlice_extend _ 208 2 3 orderNineJoin208_2 orderNineJoin210_3

theorem orderNineJoin202_11 : checkSlice remainingWires 202 11 = true :=
  checkSlice_extend _ 202 6 5 orderNineJoin202_6 orderNineJoin208_5

theorem orderNineJoin213_4 : checkSlice remainingWires 213 4 = true :=
  checkSlice_extend _ 213 2 2 orderNineWindow213_2 orderNineWindow215_2

theorem orderNineJoin217_4 : checkSlice remainingWires 217 4 = true :=
  checkSlice_extend _ 217 1 3 orderNineWindow217_1 orderNineWindow218_3

theorem orderNineJoin213_8 : checkSlice remainingWires 213 8 = true :=
  checkSlice_extend _ 213 4 4 orderNineJoin213_4 orderNineJoin217_4

theorem orderNineJoin221_2 : checkSlice remainingWires 221 2 = true :=
  checkSlice_extend _ 221 1 1 orderNineWindow221_1 orderNineWindow222_1

theorem orderNineJoin229_18 : checkSlice remainingWires 229 18 = true :=
  checkSlice_extend _ 229 7 11 orderNineWindow229_7 orderNineWindow236_11

theorem orderNineJoin223_24 : checkSlice remainingWires 223 24 = true :=
  checkSlice_extend _ 223 6 18 orderNineWindow223_6 orderNineJoin229_18

theorem orderNineJoin221_26 : checkSlice remainingWires 221 26 = true :=
  checkSlice_extend _ 221 2 24 orderNineJoin221_2 orderNineJoin223_24

theorem orderNineJoin213_34 : checkSlice remainingWires 213 34 = true :=
  checkSlice_extend _ 213 8 26 orderNineJoin213_8 orderNineJoin221_26

theorem orderNineJoin202_45 : checkSlice remainingWires 202 45 = true :=
  checkSlice_extend _ 202 11 34 orderNineJoin202_11 orderNineJoin213_34

theorem orderNineJoin247_11 : checkSlice remainingWires 247 11 = true :=
  checkSlice_extend _ 247 5 6 orderNineWindow247_5 orderNineWindow252_6

theorem orderNineJoin258_7 : checkSlice remainingWires 258 7 = true :=
  checkSlice_extend _ 258 5 2 orderNineWindow258_5 orderNineWindow263_2

theorem orderNineJoin247_18 : checkSlice remainingWires 247 18 = true :=
  checkSlice_extend _ 247 11 7 orderNineJoin247_11 orderNineJoin258_7

theorem orderNineJoin265_8 : checkSlice remainingWires 265 8 = true :=
  checkSlice_extend _ 265 3 5 orderNineWindow265_3 orderNineWindow268_5

theorem orderNineJoin279_2 : checkSlice remainingWires 279 2 = true :=
  checkSlice_extend _ 279 1 1 orderNineWindow279_1 orderNineWindow280_1

theorem orderNineJoin273_8 : checkSlice remainingWires 273 8 = true :=
  checkSlice_extend _ 273 6 2 orderNineWindow273_6 orderNineJoin279_2

theorem orderNineJoin265_16 : checkSlice remainingWires 265 16 = true :=
  checkSlice_extend _ 265 8 8 orderNineJoin265_8 orderNineJoin273_8

theorem orderNineJoin247_34 : checkSlice remainingWires 247 34 = true :=
  checkSlice_extend _ 247 18 16 orderNineJoin247_18 orderNineJoin265_16

theorem orderNineJoin281_8 : checkSlice remainingWires 281 8 = true :=
  checkSlice_extend _ 281 1 7 orderNineWindow281_1 orderNineWindow282_7

theorem orderNineJoin289_5 : checkSlice remainingWires 289 5 = true :=
  checkSlice_extend _ 289 3 2 orderNineWindow289_3 orderNineWindow292_2

theorem orderNineJoin281_13 : checkSlice remainingWires 281 13 = true :=
  checkSlice_extend _ 281 8 5 orderNineJoin281_8 orderNineJoin289_5

theorem orderNineJoin294_2 : checkSlice remainingWires 294 2 = true :=
  checkSlice_extend _ 294 1 1 orderNineWindow294_1 orderNineWindow295_1

theorem orderNineJoin297_5 : checkSlice remainingWires 297 5 = true :=
  checkSlice_extend _ 297 2 3 orderNineWindow297_2 orderNineWindow299_3

theorem orderNineJoin296_6 : checkSlice remainingWires 296 6 = true :=
  checkSlice_extend _ 296 1 5 orderNineWindow296_1 orderNineJoin297_5

theorem orderNineJoin294_8 : checkSlice remainingWires 294 8 = true :=
  checkSlice_extend _ 294 2 6 orderNineJoin294_2 orderNineJoin296_6

theorem orderNineJoin281_21 : checkSlice remainingWires 281 21 = true :=
  checkSlice_extend _ 281 13 8 orderNineJoin281_13 orderNineJoin294_8

theorem orderNineJoin247_55 : checkSlice remainingWires 247 55 = true :=
  checkSlice_extend _ 247 34 21 orderNineJoin247_34 orderNineJoin281_21

theorem orderNineJoin202_100 : checkSlice remainingWires 202 100 = true :=
  checkSlice_extend _ 202 45 55 orderNineJoin202_45 orderNineJoin247_55

theorem orderNineJoin137_165 : checkSlice remainingWires 137 165 = true :=
  checkSlice_extend _ 137 65 100 orderNineJoin137_65 orderNineJoin202_100

theorem orderNineJoin0_302 : checkSlice remainingWires 0 302 = true :=
  checkSlice_extend _ 0 137 165 orderNineJoin0_137 orderNineJoin137_165

theorem order_nine_lower (A : Mat) (hA : Lines3 A) : 42 ≤ A.permanent :=
  lower_bound_of_remaining_slice (by rw [remaining_count]; exact orderNineJoin0_302) A hA

/-- The integer line-sum-three permanent minimum in order nine is 42,
and the same value is attained by a binary matrix. -/
theorem order_nine_minimum :
    (∀ A : Mat, Lines3 A → 42 ≤ A.permanent) ∧
      ∃ A : Mat, Lines3 A ∧ Binary A ∧ A.permanent = 42 :=
  ⟨order_nine_lower, upper_witness⟩

#print axioms order_nine_lower
#print axioms order_nine_minimum

end Minc
