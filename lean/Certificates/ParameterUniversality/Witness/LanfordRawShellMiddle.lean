import Witness.LanfordRawShellCheck

namespace FeigenbaumTangency.LanfordGrid

/-- Rounded candidate terminal tube for a trial cell about 0.22.
The checks below certify the terminal tube, not orbit entry into it. -/
def lanfordRawShellMiddleTube : ForwardGridTube :=
  ⟨[1182889956823475373424342487536660127833791070885785140814001936481474142, -222122611557112041896865469910139371649828716098608488943968976274148877, -49834758480756525083338917111988141814352978004616750525657739764991790, 15620061900597834452538634076335100513137096900437205880028040514548276, -1482551329931171015857900086244915130709729299813405095191879291719406, -189272725059783348338139282612475040129704416107894390980459327903252, 78358448356559474108117729169587676939202028690259179051586262976187, -4051245412505627869040967030507263503565953642154808628280667375378, -1862528608821189754986696320517862303070916150900621401299351842196, 321092473344804756784354418494363393319620771969074403027101400399, 17699374537561662658225032781706477032250637572031395534860520371, -12906686439859769069251687944631872002106525453978879735084155192, 1532064749571625933619620381185656114328156713066130094315136110, 147834397463568629528126708219145639107370177242244859029370102, -71922095091731162985906413553754433490552822641423325964466230, 7732820162932681777074080189430958484681883941524606846066041, 658678669376406758846537454628442014531218750479863232395892],527007437511898328672521242889966173140069570779924461100218020552649⟩

set_option maxRecDepth 16000 in
theorem lanfordRawShellMiddleTube_negative : lanfordRawShellMiddleTube.RawFourNegative := by
  constructor <;> decide +kernel

set_option maxRecDepth 16000 in
theorem lanfordRawShellMiddleTube_raw_upper :
    100*lanfordRawShellMiddleTube.rawFourBall.headUpper < -9*unit := by
  decide +kernel

theorem lanfordRawShellMiddleTube_raw_sign {q : WienerCoeffs}
    (hq : lanfordRawShellMiddleTube.Contains q) :
    let H := lanfordRealCoeffMap q
    H 1 ∈ Set.Ioo (-1:ℝ) 0 ∧ H (H 1) ∈ Set.Ioo (0:ℝ) 1 ∧
      (H^[4]) 0<0 :=
  lanfordRawShellMiddleTube.rawFourNegative_sound hq lanfordRawShellMiddleTube_negative

theorem lanfordRawShellMiddleTube_raw_strict_upper {q : WienerCoeffs}
    (hq : lanfordRawShellMiddleTube.Contains q) :
    ((lanfordRealCoeffMap q)^[4]) 0 < -(9:ℝ)/100 := by
  have hI := lanfordRawShellMiddleTube.rawFour_range hq lanfordRawShellMiddleTube_negative
  have hh : (100:ℝ)*(lanfordRawShellMiddleTube.rawFourBall.headUpper:ℝ) < -9*(unit:ℝ) := by
    exact_mod_cast lanfordRawShellMiddleTube_raw_upper
  refine hI.2.trans_lt ((div_lt_iff₀ unitR_pos).2 ?_)
  linarith only [hh]

#print axioms lanfordRawShellMiddleTube_negative
#print axioms lanfordRawShellMiddleTube_raw_upper
#print axioms lanfordRawShellMiddleTube_raw_sign
#print axioms lanfordRawShellMiddleTube_raw_strict_upper

end FeigenbaumTangency.LanfordGrid
