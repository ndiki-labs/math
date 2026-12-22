module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.EightEdgeEars.Part06
import all RamseyC11.EightEdgeEars.Part02
import all RamseyC11.EightEdgeEars.Part03
import all RamseyC11.EightEdgeEars.Part04
import all RamseyC11.EightEdgeEars.Part07
import all RamseyC11.EightEdgeEars.Part08
import all RamseyC11.EightEdgeEars.Part09
import all RamseyC11.EightEdgeEars.Part10

import all RamseyC11.EightEdgeEars.Part11Segment003


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys60 : List Nat := [17901558979223, 17901558979255, 19001070606999, 19001070607031, 20100582234775]

private def localRows60 : List LiftReceipt := [liftRows41[31]'(by decide), liftRows42[2]'(by decide), liftRows42[1]'(by decide), liftRows42[3]'(by decide), liftRows42[0]'(by decide)]

private theorem alignedRows60 :
    localRows60.map (fun row => row.record.core) = localKeys60 := by rfl

private def localPlan60 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[26]'(by decide), batch0[32]'(by decide), batch1[35]'(by decide), batch1[43]'(by decide),
  batch1[46]'(by decide), batch1[54]'(by decide), batch2[58]'(by decide), batch3[2]'(by decide), batch3[22]'(by decide), batch3[23]'(by decide),
  batch3[30]'(by decide), batch6[48]'(by decide), batch6[53]'(by decide), batch7[62]'(by decide), batch8[60]'(by decide), batch15[17]'(by decide),
  batch15[25]'(by decide), batch15[26]'(by decide), batch17[42]'(by decide), batch19[28]'(by decide), batch21[23]'(by decide), batch27[28]'(by decide),
  batch27[32]'(by decide), batch35[33]'(by decide), batch36[37]'(by decide), batch38[41]'(by decide), batch38[54]'(by decide), batch46[57]'(by decide),
  batch47[1]'(by decide), batch47[42]'(by decide), batch59[57]'(by decide), batch62[7]'(by decide), batch76[28]'(by decide), batch80[28]'(by decide),
  batch80[30]'(by decide), batch80[61]'(by decide), batch85[18]'(by decide), batch96[55]'(by decide)
]
  ears := #[]
  accepted := localKeys60.contains
  exactCore := true

private def localIndex60 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901626081935, 2, [0, 1, 3, 5, 6], 22⟩, ⟨17901558975135, 2, [0, 1, 2, 4, 9], 30⟩, ⟨17901558979215, 3, [1, 4, 9], 22⟩,
  ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558983311, 2, [0, 1, 2, 3, 9], 28⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩,
  ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901575752343, 3, [3, 6, 8], 26⟩, ⟨17901592529551, 3, [8, 9], 25⟩, ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17903706456759, 2, [0, 3, 4, 5, 9], 22⟩,
  ⟨17903706458767, 2, [3, 6, 7, 9], 22⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17910148907703, 3, [0, 1, 3, 9], 29⟩, ⟨17918738842295, 3, [0, 1, 3, 9], 25⟩, ⟨18451314786999, 3, [1, 3, 8], 23⟩,
  ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨20109172163223, 3, [3, 4, 6, 7], 21⟩, ⟨22299605484215, 3, [0, 1, 3, 9], 25⟩, ⟨24498628739735, 3, [0, 2, 7, 8], 21⟩, ⟨26697651995319, 2, [0, 1, 3, 8, 9], 14⟩, ⟨17901592529591, 3, [0, 3, 9], 27⟩,
  ⟨17901592533655, 3, [0, 3, 8, 9], 32⟩, ⟨17901626088087, 3, [0, 3, 4, 6], 30⟩, ⟨17910148913815, 3, [0, 3, 6, 9], 17⟩, ⟨17918738848407, 3, [0, 3, 7, 9], 23⟩, ⟨19009660537495, 3, [0, 3, 7, 8], 28⟩, ⟨21200093858359, 3, [0, 4, 8, 9], 29⟩,
  ⟨21200093858455, 3, [0, 2, 8], 21⟩, ⟨22299605490327, 3, [0, 3, 8, 9], 21⟩, ⟨26697652001431, 2, [0, 3, 4, 8, 9], 15⟩, ⟨20100582232759, 3, [3, 4, 8, 9], 31⟩
]

private theorem localIndexSound60 : checkSeedIndex localPlan60 localIndex60 = true :=
  index_of_summary_map localPlan60 (by decide +kernel)

private def localTags60 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4028841273231343519171710219449010006068234609431216160, 394623640789902218951208335079721380328553653691216756779, 394144712549266223664977872159859059162864203604317835297,
  2490341791983227017628437838015694817786872128740397087, 394815190949375119434894621470316116662326616488906063903, 394240494981826670512067175653327291588045373500300005415, 1819864762097626364566891652918542833072206256125513745,
  392995313124595073853375264666375936563079442981415616536, 438355365888
]

private theorem localCoverage60 :
    indexedCliqueCoverage localPlan60 localIndex60 17901558979207 34976319699903 localTags60 = true := by decide +kernel

theorem localCovered60 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901558979207 x) (upper : packedSubset x 34976319699903)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan60 localIndex60 localIndexSound60
    localCoverage60 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows60 kept (equal rfl ▸ correct) noClique

private def localKeys61 : List Nat := [17901558979151, 17901558979159, 17901558979191, 17901558979287, 17901558979319, 17901558979415, 17901558979447, 17901558987343, 19001070606935, 19001070606967, 19001070607063, 19001070607095, 19001070607191, 19001070607223]

private def localRows61 : List LiftReceipt := [liftRows42[8]'(by decide), liftRows42[4]'(by decide), liftRows42[6]'(by decide), liftRows42[14]'(by decide), liftRows42[16]'(by decide), liftRows42[10]'(by decide), liftRows42[12]'(by decide), liftRows42[9]'(by decide), liftRows42[5]'(by decide), liftRows42[7]'(by decide), liftRows42[15]'(by decide), liftRows42[17]'(by decide), liftRows42[11]'(by decide), liftRows42[13]'(by decide)]

private theorem alignedRows61 :
    localRows61.map (fun row => row.record.core) = localKeys61 := by rfl

private def localPlan61 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[50]'(by decide), batch1[8]'(by decide), batch1[14]'(by decide), batch1[28]'(by decide), batch1[34]'(by decide),
  batch1[46]'(by decide), batch1[47]'(by decide), batch1[52]'(by decide), batch1[53]'(by decide), batch2[58]'(by decide), batch2[59]'(by decide),
  batch2[62]'(by decide), batch3[22]'(by decide), batch3[23]'(by decide), batch3[24]'(by decide), batch3[25]'(by decide), batch3[30]'(by decide),
  batch6[48]'(by decide), batch6[49]'(by decide), batch6[52]'(by decide), batch6[55]'(by decide), batch6[57]'(by decide), batch6[59]'(by decide),
  batch7[60]'(by decide), batch7[61]'(by decide), batch8[60]'(by decide), batch8[61]'(by decide), batch9[0]'(by decide), batch15[17]'(by decide),
  batch15[18]'(by decide), batch15[20]'(by decide), batch15[23]'(by decide), batch15[24]'(by decide), batch17[42]'(by decide), batch17[43]'(by decide),
  batch17[44]'(by decide), batch19[28]'(by decide), batch19[29]'(by decide), batch19[31]'(by decide), batch21[23]'(by decide), batch21[24]'(by decide),
  batch21[26]'(by decide), batch27[28]'(by decide), batch27[29]'(by decide), batch33[28]'(by decide), batch36[37]'(by decide), batch36[38]'(by decide),
  batch36[39]'(by decide), batch38[54]'(by decide), batch38[55]'(by decide), batch41[4]'(by decide), batch41[5]'(by decide), batch46[57]'(by decide),
  batch46[61]'(by decide), batch59[51]'(by decide), batch59[56]'(by decide), batch78[30]'(by decide), batch78[37]'(by decide), batch78[38]'(by decide),
  batch80[30]'(by decide), batch80[34]'(by decide), batch80[53]'(by decide), batch80[55]'(by decide), batch84[34]'(by decide), batch96[58]'(by decide),
  batch96[60]'(by decide), batch97[50]'(by decide)
]
  ears := #[]
  accepted := localKeys61.contains
  exactCore := true

private def localIndex61 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17905853942287, 3, [3, 7, 9], 24⟩, ⟨18451314788879, 3, [1, 4, 8], 24⟩, ⟨19001070602767, 3, [2, 3, 8], 21⟩, ⟨26697651997199, 3, [6, 7, 8], 15⟩, ⟨17901558975071, 2, [0, 1, 4, 5, 6], 30⟩,
  ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981335, 3, [1, 4, 9], 33⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983255, 2, [0, 1, 2, 4, 9], 28⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩,
  ⟨17901559237191, 3, [0, 3, 5, 9], 44⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901559499351, 3, [0, 3, 5], 27⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901575750231, 3, [3, 5, 8], 26⟩, ⟨17901575752271, 2, [3, 4, 6, 8], 25⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩,
  ⟨17901592529487, 3, [3, 8, 9], 30⟩, ⟨17901592529495, 3, [0, 3, 5, 6], 26⟩, ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩, ⟨17901626083919, 2, [1, 2, 3, 4, 9], 23⟩, ⟨17903706456759, 2, [0, 3, 4, 5, 9], 22⟩,
  ⟨17903706456791, 2, [0, 2, 3, 7, 9], 22⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706458703, 2, [3, 6, 7, 9], 22⟩, ⟨17903706458711, 2, [0, 3, 7, 9], 22⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩,
  ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17910148907703, 3, [0, 1, 3, 9], 29⟩, ⟨17910148907735, 3, [0, 2, 3, 9], 29⟩, ⟨17910148909647, 2, [1, 2, 3, 4, 9], 20⟩, ⟨17918738842295, 3, [0, 1, 3, 9], 25⟩, ⟨17918738842199, 3, [0, 2, 3, 9], 25⟩,
  ⟨17918738844239, 2, [1, 2, 3, 4, 9], 19⟩, ⟨18451314786999, 3, [1, 3, 8], 23⟩, ⟨18451314786903, 3, [2, 3, 8], 28⟩, ⟨20100582230607, 3, [2, 3, 6], 16⟩, ⟨22299605484215, 3, [0, 1, 3, 9], 25⟩, ⟨22299605484247, 3, [0, 2, 3, 9], 25⟩,
  ⟨22299605486159, 2, [1, 2, 3, 4, 9], 15⟩, ⟨26697651995319, 2, [0, 1, 3, 8, 9], 14⟩, ⟨26697651995223, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17901558979279, 3, [1, 4, 9], 33⟩, ⟨17901558979407, 3, [1, 4, 5, 6], 37⟩, ⟨17901592529591, 3, [0, 3, 9], 27⟩,
  ⟨17901592531543, 3, [0, 3, 8, 9], 36⟩, ⟨17910148907639, 3, [0, 1, 3, 9], 35⟩, ⟨17910148911703, 3, [0, 3, 6, 9], 35⟩, ⟨20100582230631, 3, [1, 3, 8, 9], 29⟩, ⟨20100582232663, 3, [3, 8, 9], 17⟩, ⟨20100582234903, 3, [0, 4, 8, 9], 21⟩,
  ⟨21200093858455, 3, [0, 2, 8], 21⟩, ⟨21200093862423, 3, [0, 4, 8, 9], 20⟩, ⟨22299605486183, 3, [0, 3, 8, 9], 23⟩, ⟨22299605486167, 3, [0, 3, 7], 17⟩, ⟨23399117114135, 3, [0, 3, 9], 23⟩, ⟨20100582234711, 3, [0, 4, 8, 9], 29⟩,
  ⟨20100582238791, 3, [0, 1, 3, 6], 24⟩, ⟨26697652005447, 2, [1, 2, 3, 8, 9], 16⟩
]

private theorem localIndexSound61 : checkSeedIndex localPlan61 localIndex61 = true :=
  index_of_summary_map localPlan61 (by decide +kernel)

private def localTags61 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 398359119040663508699712499451667526407671383139471589407, 395773041675673587256864449638634172133770681223398101050, 2394559359065967566777465630673072269277178480910077985,
  397107975718409351310152943798386083455471902490544242714, 397592858207994176971892766781664340857564999808804524094, 1724076483106915375822709555366386435330989170261823524, 4022860717232131899340382847367440085295850725666455571,
  392420682834523907206893921591603282437735211573802106923, 2969248110027757063383897413356320810380369913236426784, 398646459123362456797135558022291320496913577270640181280, 392324862402051166478500517181295586864028373471826415619,
  2969248110027757063383897408405693854028420031537418245, 397976014246379077716772533659779443762690651598071332896, 395485668070561359304003566514478905951801978027017633833, 2490341791983227017628437842850189207320388275780784155,
  398263338069359390646065102762470632083695211944335114271, 395677259242867831872293365479090143268733030793468252217, 4405930526062884770784420281275342313824272013216911391, 3735507572652208823695905100241729135252973076922302469,
  4501768496800599021773932556776263867457400167803191336, 393953153529482857278727002492144693023220931062280425522, 3256601254607680139049144342970379946981235082937176075, 4118643150061587972077022385312855828581779796306427943,
  394048979807360034016148897385710908938836086102653206575, 1882735189865018298381
]

private theorem localCoverage61 :
    indexedCliqueCoverage localPlan61 localIndex61 17901558979143 34976319699967 localTags61 = true := by decide +kernel

theorem localCovered61 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901558979143 x) (upper : packedSubset x 34976319699967)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan61 localIndex61 localIndexSound61
    localCoverage61 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows61 kept (equal rfl ▸ correct) noClique

private def localKeys62 : List Nat := [17901558976023, 17901558976279, 20100582231575]

private def localRows62 : List LiftReceipt := [liftRows42[18]'(by decide), liftRows42[20]'(by decide), liftRows42[19]'(by decide)]

private theorem alignedRows62 :
    localRows62.map (fun row => row.record.core) = localKeys62 := by rfl

private def localPlan62 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[0]'(by decide), batch0[1]'(by decide), batch0[9]'(by decide), batch0[26]'(by decide), batch0[30]'(by decide), batch1[35]'(by decide),
  batch1[37]'(by decide), batch1[39]'(by decide), batch1[40]'(by decide), batch1[41]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide),
  batch1[51]'(by decide), batch1[54]'(by decide), batch1[56]'(by decide), batch1[57]'(by decide), batch2[61]'(by decide), batch3[0]'(by decide),
  batch3[23]'(by decide), batch3[25]'(by decide), batch3[26]'(by decide), batch6[53]'(by decide), batch6[54]'(by decide), batch6[55]'(by decide),
  batch6[56]'(by decide), batch7[63]'(by decide), batch8[0]'(by decide), batch9[3]'(by decide), batch15[26]'(by decide), batch15[28]'(by decide),
  batch15[29]'(by decide), batch17[39]'(by decide), batch19[34]'(by decide), batch21[28]'(by decide), batch27[32]'(by decide), batch27[33]'(by decide),
  batch30[25]'(by decide), batch36[42]'(by decide), batch38[59]'(by decide), batch41[3]'(by decide), batch47[37]'(by decide), batch47[38]'(by decide),
  batch78[33]'(by decide), batch80[57]'(by decide), batch89[2]'(by decide)
]
  ears := #[]
  accepted := localKeys62.contains
  exactCore := true

private def localIndex62 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975007, 3, [1, 4, 9], 26⟩, ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901558975135, 2, [0, 1, 2, 4, 9], 30⟩,
  ⟨17901558975263, 3, [1, 4, 9], 28⟩, ⟨17901558975375, 3, [0, 1, 9], 25⟩, ⟨17901558974007, 3, [0, 3, 4, 6], 32⟩, ⟨17901558976143, 3, [1, 4, 9], 25⟩, ⟨17901558976151, 3, [0, 2, 4, 9], 17⟩, ⟨17901558981519, 2, [0, 3, 4, 5, 6], 28⟩,
  ⟨17901558983199, 2, [0, 1, 2, 4, 9], 28⟩, ⟨17901558983311, 2, [0, 1, 2, 3, 9], 28⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901558984215, 3, [0, 1, 4, 6], 24⟩, ⟨17901559237151, 3, [1, 4, 9], 28⟩, ⟨17901559238167, 3, [1, 4, 9], 28⟩,
  ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559498263, 3, [3, 5, 9], 33⟩, ⟨17901575752343, 3, [3, 6, 8], 26⟩, ⟨17901575752463, 2, [1, 4, 6, 8, 9], 25⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩,
  ⟨17901575753239, 3, [4, 6, 8], 30⟩, ⟨17901592529679, 3, [3, 8, 9], 28⟩, ⟨17901592530455, 3, [6, 8, 9], 32⟩, ⟨17901626084887, 3, [0, 2, 4, 9], 17⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩,
  ⟨17903706459671, 3, [4, 6, 9], 28⟩, ⟨17905853941271, 3, [3, 7, 9], 24⟩, ⟨17910148910615, 3, [4, 6, 7], 22⟩, ⟨17918738845207, 2, [0, 3, 4, 6, 7], 19⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451314787863, 3, [0, 4, 8], 24⟩,
  ⟨19001070601751, 3, [2, 3, 8], 21⟩, ⟨22299605487127, 3, [4, 8, 9], 15⟩, ⟨26697651996183, 3, [6, 7, 8], 15⟩, ⟨17901558976407, 3, [0, 2, 4, 9], 37⟩, ⟨17901626082967, 2, [0, 2, 3, 4, 9], 24⟩, ⟨17901626083095, 3, [0, 1, 3], 25⟩,
  ⟨20100582229783, 3, [0, 4, 8, 9], 26⟩, ⟨22299605487127, 3, [4, 7, 8], 28⟩, ⟨17901559238423, 3, [1, 4, 6, 7], 44⟩
]

private theorem localIndexSound62 : checkSeedIndex localPlan62 localIndex62 = true :=
  index_of_summary_map localPlan62 (by decide +kernel)

private def localTags62 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925163302923, 4022860717232131899340382847367440085295850725666455571, 395485668070115345080566208638105077645787225913197264939, 395677231474023116973292679019469819904965921286320492576,
  2394559359065967588065883622191369441732198200286122017, 1819864762097626364779451147108487439715677081843273743, 1819864762097626364784643439009142771788862974845915136, 4118643150060188369397556847851211903877053527262560280,
  394815210039840233390642993255733840546272464574397939759, 396539216279166491301263051028638870096983804651966238743, 2394559359065967566777140790297240270102682377402650636, 395389884175763348492593960982045253583621773479934623770,
  1245159934552320852109423339417113873368994859936649247, 383128361178134424665174429868052143792587441276387346, 394432062770105551627660419901150773131907686588196782126, 29605079963075917120522698526716281884690
]

private theorem localCoverage62 :
    indexedCliqueCoverage localPlan62 localIndex62 17901558973959 34976319700991 localTags62 = true := by decide +kernel

theorem localCovered62 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901558973959 x) (upper : packedSubset x 34976319700991)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan62 localIndex62 localIndexSound62
    localCoverage62 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows62 kept (equal rfl ▸ correct) noClique

private def localKeys63 : List Nat := []

private def localRows63 : List LiftReceipt := []

private theorem alignedRows63 :
    localRows63.map (fun row => row.record.core) = localKeys63 := by rfl

private def localPlan63 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys63.contains
  exactCore := true

private def localIndex63 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound63 : checkSeedIndex localPlan63 localIndex63 = true :=
  index_of_summary_map localPlan63 (by decide +kernel)

private def localTags63 : Array Nat :=
  #[
  46
]

private theorem localCoverage63 :
    indexedCliqueCoverage localPlan63 localIndex63 17901559104007 34976319824423 localTags63 = true := by decide +kernel

theorem localCovered63 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559104007 x) (upper : packedSubset x 34976319824423)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan63 localIndex63 localIndexSound63
    localCoverage63 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows63 kept (equal rfl ▸ correct) noClique

private def localKeys64 : List Nat := [17901559104023, 17901559628311, 17901575881239, 17901592658455, 17901626212887, 17903706587671, 17903707111959, 17903723364887, 17903740142103, 17905854071319, 17905854595607, 17910149038615, 17910182593047, 17912296522263, 17912330076695, 17914444005911, 17918738973207, 17918739497495, 17920886456855, 17920886981143, 17923033940503, 17923034464791, 18451314917911, 18453462401559, 19001071256087, 20100582359575, 20117762228759, 22299605615127, 22299606139415, 22301753098775, 22303900582423, 22303901106711, 22316785484311, 22316786008599, 24498628870679, 26697652126231, 26697652650519, 26714831995415, 28896675381783, 28913855250967, 31095698637335, 31095699161623]

private def localRows64 : List LiftReceipt := [liftRows42[21]'(by decide), liftRows43[19]'(by decide), liftRows43[17]'(by decide), liftRows43[13]'(by decide), liftRows43[12]'(by decide), liftRows43[7]'(by decide), liftRows43[29]'(by decide), liftRows43[18]'(by decide), liftRows43[15]'(by decide), liftRows43[3]'(by decide), liftRows43[26]'(by decide), liftRows43[2]'(by decide), liftRows43[14]'(by decide), liftRows43[11]'(by decide), liftRows43[16]'(by decide), liftRows43[6]'(by decide), liftRows42[29]'(by decide), liftRows43[24]'(by decide), liftRows43[10]'(by decide), liftRows43[30]'(by decide), liftRows43[5]'(by decide), liftRows43[28]'(by decide), liftRows42[28]'(by decide), liftRows43[9]'(by decide), liftRows43[23]'(by decide), liftRows42[25]'(by decide), liftRows43[0]'(by decide), liftRows42[23]'(by decide), liftRows43[21]'(by decide), liftRows43[8]'(by decide), liftRows43[4]'(by decide), liftRows43[27]'(by decide), liftRows42[31]'(by decide), liftRows43[25]'(by decide), liftRows42[27]'(by decide), liftRows42[22]'(by decide), liftRows43[20]'(by decide), liftRows42[30]'(by decide), liftRows42[26]'(by decide), liftRows43[1]'(by decide), liftRows42[24]'(by decide), liftRows43[22]'(by decide)]

private theorem alignedRows64 :
    localRows64.map (fun row => row.record.core) = localKeys64 := by rfl

private def localPlan64 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch1[0]'(by decide), batch1[16]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide),
  batch1[33]'(by decide), batch7[30]'(by decide), batch8[31]'(by decide), batch8[57]'(by decide), batch9[29]'(by decide), batch9[60]'(by decide),
  batch10[4]'(by decide), batch16[57]'(by decide), batch17[3]'(by decide), batch18[30]'(by decide), batch18[42]'(by decide), batch18[53]'(by decide),
  batch19[21]'(by decide), batch20[28]'(by decide), batch20[39]'(by decide), batch21[57]'(by decide), batch22[2]'(by decide), batch22[29]'(by decide),
  batch28[4]'(by decide), batch28[32]'(by decide), batch28[42]'(by decide), batch28[52]'(by decide), batch29[27]'(by decide), batch29[37]'(by decide),
  batch29[52]'(by decide), batch30[1]'(by decide), batch31[16]'(by decide), batch31[18]'(by decide), batch31[25]'(by decide), batch31[33]'(by decide),
  batch32[22]'(by decide), batch32[30]'(by decide), batch32[41]'(by decide), batch32[48]'(by decide), batch33[15]'(by decide), batch33[56]'(by decide),
  batch34[20]'(by decide), batch34[24]'(by decide), batch34[32]'(by decide), batch35[7]'(by decide), batch35[21]'(by decide), batch35[38]'(by decide),
  batch36[16]'(by decide), batch36[25]'(by decide), batch37[13]'(by decide), batch37[19]'(by decide), batch37[40]'(by decide), batch37[60]'(by decide),
  batch38[2]'(by decide), batch38[25]'(by decide), batch38[33]'(by decide), batch38[34]'(by decide), batch39[30]'(by decide), batch39[37]'(by decide),
  batch39[41]'(by decide), batch40[4]'(by decide), batch40[33]'(by decide), batch40[42]'(by decide), batch56[51]'(by decide), batch59[42]'(by decide),
  batch62[1]'(by decide), batch64[10]'(by decide), batch81[59]'(by decide), batch83[4]'(by decide), batch84[61]'(by decide), batch88[63]'(by decide),
  batch98[0]'(by decide)
]
  ears := #[]
  accepted := localKeys64.contains
  exactCore := true

private def localIndex64 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨19001070731799, 3, [0, 3, 5, 7], 13⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩,
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901576405527, 3, [0, 4, 5, 9], 15⟩, ⟨17901593182743, 3, [0, 3, 5, 9], 17⟩, ⟨17901609435671, 2, [0, 4, 5, 8, 9], 24⟩, ⟨17901626737175, 3, [0, 8, 9], 30⟩, ⟨17901642990103, 2, [0, 4, 6, 8, 9], 23⟩,
  ⟨17901659767319, 3, [5, 6, 8, 9], 34⟩, ⟨17903740535319, 3, [0, 1, 5, 7], 23⟩, ⟨17903773696535, 3, [0, 8, 9], 26⟩, ⟨17905870848535, 2, [0, 1, 5, 6, 9], 21⟩, ⟨17905887625751, 3, [0, 3, 5, 9], 29⟩, ⟨17905921180183, 2, [0, 6, 7, 8, 9], 21⟩,
  ⟨17908001554967, 3, [0, 7, 9], 17⟩, ⟨17910165815831, 2, [0, 4, 6, 7, 9], 20⟩, ⟨17910216147479, 3, [6, 8, 9], 26⟩, ⟨17918755750423, 2, [0, 4, 5, 7, 9], 19⟩, ⟨17918806082071, 2, [0, 6, 7, 8, 9], 19⟩, ⟨17927328907799, 3, [5, 6, 7, 9], 23⟩,
  ⟨18451315442199, 3, [0, 2, 5, 9], 15⟩, ⟨18451331695127, 3, [0, 4, 8], 19⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18451382026775, 2, [0, 4, 6, 9], 18⟩, ⟨18453462794775, 3, [0, 5, 9], 19⟩, ⟨18455609885207, 3, [7, 8, 9], 21⟩,
  ⟨18459904852503, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18468494787095, 3, [0, 4, 5, 7], 30⟩, ⟨19001087509015, 3, [0, 8, 9], 17⟩, ⟨19001087902231, 2, [0, 2, 5, 6, 8], 17⟩, ⟨19001104286231, 3, [3, 5, 8, 9], 33⟩, ⟨18726259933719, 3, [0, 2, 5, 9], 22⟩,
  ⟨19003218215447, 3, [2, 5, 7], 19⟩, ⟨19005365699095, 3, [0, 3, 5, 7], 23⟩, ⟨19009660666391, 2, [3, 5, 6, 7, 9], 17⟩, ⟨19018250600983, 3, [0, 5, 7, 9], 25⟩, ⟨19550826545687, 2, [0, 5, 7, 8], 17⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩,
  ⟨20100599136791, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100649468439, 3, [6, 8, 9], 21⟩, ⟨20102729843223, 2, [0, 1, 4, 6, 7], 16⟩, ⟨19829999419927, 3, [0, 2, 6, 7], 18⟩, ⟨20109172294167, 3, [7, 8, 9], 25⟩,
  ⟨20650338173463, 3, [4, 7, 8], 18⟩, ⟨20925216080407, 3, [0, 5, 8], 17⟩, ⟨22299622392343, 2, [0, 4, 5, 8, 9], 15⟩, ⟨22299639169559, 3, [0, 5, 9], 15⟩, ⟨22301753491991, 3, [0, 1, 5, 7], 33⟩, ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩,
  ⟨22318932836887, 3, [0, 1, 5, 7], 21⟩, ⟨22849361429015, 3, [4, 5, 7], 19⟩, ⟨23399117242903, 3, [0, 5, 7], 15⟩, ⟨23399117636119, 3, [0, 2, 5, 7], 17⟩, ⟨26697668903447, 3, [0, 4, 8, 9], 15⟩, ⟨26697685680663, 3, [5, 8, 9], 18⟩,
  ⟨26697719235095, 2, [4, 5, 6, 8, 9], 14⟩, ⟨26714832388631, 2, [0, 2, 7, 8, 9], 14⟩, ⟨27247407940119, 3, [4, 5, 8], 14⟩, ⟨27797163754007, 2, [0, 2, 5, 8, 9], 14⟩, ⟨17903723889175, 3, [4, 5, 8], 25⟩, ⟨17908002079255, 3, [0, 1, 3, 7], 25⟩,
  ⟨17916591489559, 3, [0, 7, 9], 21⟩, ⟨17925181424151, 3, [0, 1, 3, 7], 25⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩, ⟨22321080320535, 3, [5, 7, 8, 9], 31⟩, ⟨24515808739863, 3, [0, 2, 8, 9], 17⟩, ⟨33294721892887, 3, [0, 2, 6, 8], 19⟩,
  ⟨26701946962455, 3, [0, 2, 5, 8], 22⟩
]

private theorem localIndexSound64 : checkSeedIndex localPlan64 localIndex64 = true :=
  index_of_summary_map localPlan64 (by decide +kernel)

private def localTags64 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 4501768496912104768078583815018445132130866592828293163, 4118643150060188390717454015556550823360223115343368263, 4501774342829449409473914780316325146847525303211655215,
  3735507663952855866501902026064071731540486831934996523, 3166792070294343197438388570422879371352680578301886504, 396730776760919821918150969993668317929932944930310127650, 395868808032585739574688545625689182395287498189623332901,
  395868808032228927651512055655424610902925124405259538461, 392702051038419920842372696095328944552568027514534301725, 397592804041155247048999088568590142370522638295661215787, 395773025599445472671877904464745956117563974484196855853,
  395773025599423171926679373841604420399291326122422308895, 2975292973081636828716290674927319999269945038765232158, 396539211986942074509871797332151423108793387930131431456, 3735507572652208823695905105180266538268471243172417571,
  3262540888473235629277225256407065939910174343680294952, 392420663834824229895404395227439746872347844189465608231, 398837956668108781746415245528149693078533334942256992272, 392702051038419920842372696095328944553711959386303369259,
  3160818821779622307883595418925974762800350295694708789, 394719415915311295511949878636064580009805736314008961058, 4501768496800599000376152045404177440928889944134586389, 2394559450188203883849964822934557077117894163608768516,
  4501774342829449409473914780316249477146173626132660250, 3837285177054770135374219661109003037012351934528421931, 4501768496800599000376152050363266859585172790238117929, 3831295851486814638445802001550092521555681700628598845,
  3741486667284981742106575475153164090626461104100474921, 3070977484430265447537784623253389711899477108425556008, 395773019753394321857869170403723553815886599137186152481, 395294107589209456073325873266925930208421355254834466844,
  395581409489619210668454709855746762757792576025531584512, 3256601254607680139049144347905290590983788937158397978, 393761559433749396230224729743428763381430877491078627367, 17631109845056
]

private theorem localCoverage64 :
    indexedCliqueCoverage localPlan64 localIndex64 17901559104023 34976319554071 localTags64 = true := by decide +kernel

theorem localCovered64 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559104023 x) (upper : packedSubset x 34976319554071)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan64 localIndex64 localIndexSound64
    localCoverage64 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows64 kept (equal rfl ▸ correct) noClique

private def localKeys65 : List Nat := [17901559366167, 17901559890455, 17901592920599, 17903706849815, 17903740404247, 17910149300759, 17910182855191, 17912296784407, 17912330338839, 17918739235351, 17918739759639, 18451315180055, 18453462663703, 22299605877271, 22299606401559, 22301753360919, 22316785746455, 22316786270743, 26697652388375, 26697652912663]

private def localRows65 : List LiftReceipt := [liftRows43[31]'(by decide), liftRows44[14]'(by decide), liftRows44[10]'(by decide), liftRows44[6]'(by decide), liftRows44[12]'(by decide), liftRows44[5]'(by decide), liftRows44[11]'(by decide), liftRows44[9]'(by decide), liftRows44[13]'(by decide), liftRows44[3]'(by decide), liftRows44[17]'(by decide), liftRows44[2]'(by decide), liftRows44[8]'(by decide), liftRows44[1]'(by decide), liftRows44[16]'(by decide), liftRows44[7]'(by decide), liftRows44[4]'(by decide), liftRows44[18]'(by decide), liftRows44[0]'(by decide), liftRows44[15]'(by decide)]

private theorem alignedRows65 :
    localRows65.map (fun row => row.record.core) = localKeys65 := by rfl

private def localPlan65 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch7[24]'(by decide),
  batch8[31]'(by decide), batch8[57]'(by decide), batch16[10]'(by decide), batch17[62]'(by decide), batch20[28]'(by decide), batch21[57]'(by decide),
  batch22[29]'(by decide), batch28[4]'(by decide), batch28[32]'(by decide), batch28[42]'(by decide), batch29[52]'(by decide), batch30[1]'(by decide),
  batch30[48]'(by decide), batch33[55]'(by decide), batch35[7]'(by decide), batch37[13]'(by decide), batch37[60]'(by decide), batch38[25]'(by decide),
  batch39[37]'(by decide), batch40[3]'(by decide), batch46[20]'(by decide), batch56[48]'(by decide), batch63[47]'(by decide), batch81[59]'(by decide),
  batch87[31]'(by decide), batch88[51]'(by decide), batch93[42]'(by decide), batch96[40]'(by decide)
]
  ears := #[]
  accepted := localKeys65.contains
  exactCore := true

private def localIndex65 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901576143383, 3, [1, 4, 5, 9], 15⟩,
  ⟨17901593182743, 3, [0, 3, 5, 9], 17⟩, ⟨17901609435671, 2, [0, 4, 5, 8, 9], 24⟩, ⟨17903707243031, 3, [0, 1, 5, 7], 19⟩, ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17910165815831, 2, [0, 4, 6, 7, 9], 20⟩, ⟨17918755750423, 2, [0, 4, 5, 7, 9], 19⟩,
  ⟨17927328907799, 3, [5, 6, 7, 9], 23⟩, ⟨18451315442199, 3, [0, 2, 5, 9], 15⟩, ⟨18451331695127, 3, [0, 4, 8], 19⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18459904852503, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18468494787095, 3, [0, 4, 5, 7], 30⟩,
  ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨20100582621719, 3, [4, 7, 8], 18⟩, ⟨20102729843223, 2, [0, 1, 4, 6, 7], 16⟩, ⟨22299622392343, 2, [0, 4, 5, 8, 9], 15⟩, ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩, ⟨22849361429015, 3, [4, 5, 7], 19⟩,
  ⟨26697685680663, 3, [5, 8, 9], 18⟩, ⟨26714832126487, 2, [0, 2, 7, 8, 9], 14⟩, ⟨17901576667671, 2, [0, 1, 4, 5, 9], 26⟩, ⟨17903723627031, 3, [1, 4, 5, 9], 28⟩, ⟨17920886718999, 3, [0, 1, 5, 7], 21⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩,
  ⟨27247407940119, 3, [0, 5, 8, 9], 17⟩, ⟨31095698899479, 3, [4, 5, 7, 8], 22⟩, ⟨17903740666391, 3, [0, 5, 9], 25⟩, ⟨18453462925847, 3, [0, 1, 8], 25⟩
]

private theorem localIndexSound65 : checkSeedIndex localPlan65 localIndex65 = true :=
  index_of_summary_map localPlan65 (by decide +kernel)

private def localTags65 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 4118643150060188390556489881461197785107376058502414379, 394713451435806399968968026568463800619932441755835564079, 4118643150060188369397556852783704548663610835232292907,
  3735507572652208844849645916212955394013461991901102127, 3837251561669662790120922045576297625370472632671600680, 3831295851488206733702335953500454397969211836561227817, 392324858017501651634234079145987402608532021296795090985,
  394617670464502281915320629879266831032091451416995889178, 4501768496800599000376152045404252428091686016349573149, 3831295851486814617344305825400246990439144412994211844, 3735507663306126088698030720887784083668674684127936553,
  393186876528794155716910932465645669453172867653215780904, 392797824702171250070533321608848378599179763391078666240, 2394559450143598650409174216335881890074535206233247765, 4501774342829449409473914780316249477146173626132660250,
  394527851049051666932189659011013261918092603982630289451, 394713451435807787980773851095295515876243555311934378003, 395006760289965664105971737259887448934235222366294773779, 392893604211951429707770940986758395428550920464834826241,
  1402665184423099722624946760357724122386451
]

private theorem localCoverage65 :
    indexedCliqueCoverage localPlan65 localIndex65 17901559366167 34976319816215 localTags65 = true := by decide +kernel

theorem localCovered65 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559366167 x) (upper : packedSubset x 34976319816215)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan65 localIndex65 localIndexSound65
    localCoverage65 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows65 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys66 : List Nat := [17901559112215, 17901559374359, 17901559636503, 17901575889431, 17918738981399, 26697652134423]

private def localRows66 : List LiftReceipt := [liftRows44[19]'(by decide), liftRows44[24]'(by decide), liftRows44[23]'(by decide), liftRows44[22]'(by decide), liftRows44[21]'(by decide), liftRows44[20]'(by decide)]

private theorem alignedRows66 :
    localRows66.map (fun row => row.record.core) = localKeys66 := by rfl

private def localPlan66 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[54]'(by decide), batch1[15]'(by decide), batch1[31]'(by decide),
  batch9[22]'(by decide), batch9[27]'(by decide), batch9[60]'(by decide), batch15[57]'(by decide), batch15[61]'(by decide), batch17[3]'(by decide),
  batch18[30]'(by decide), batch19[59]'(by decide), batch20[0]'(by decide), batch20[25]'(by decide), batch21[47]'(by decide), batch21[55]'(by decide),
  batch27[59]'(by decide), batch28[30]'(by decide), batch30[1]'(by decide), batch30[48]'(by decide), batch32[22]'(by decide), batch32[48]'(by decide),
  batch33[15]'(by decide), batch33[46]'(by decide), batch33[53]'(by decide), batch34[18]'(by decide), batch35[7]'(by decide), batch36[16]'(by decide),
  batch36[55]'(by decide), batch36[58]'(by decide), batch37[13]'(by decide), batch38[25]'(by decide), batch39[12]'(by decide), batch39[30]'(by decide),
  batch40[2]'(by decide), batch46[13]'(by decide), batch46[16]'(by decide), batch59[42]'(by decide), batch60[4]'(by decide), batch62[32]'(by decide),
  batch63[44]'(by decide), batch73[7]'(by decide), batch75[31]'(by decide), batch75[47]'(by decide), batch85[32]'(by decide), batch96[40]'(by decide)
]
  ears := #[]
  accepted := localKeys66.contains
  exactCore := true

private def localIndex66 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨19001070608919, 3, [0, 4, 8], 17⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩,
  ⟨17901626221079, 3, [0, 6, 8, 9], 22⟩, ⟨17901626614295, 2, [0, 4, 5, 6], 23⟩, ⟨17901642990103, 2, [0, 4, 6, 8, 9], 23⟩, ⟨17903706595863, 3, [0, 4, 9], 15⟩, ⟨17903706726935, 3, [0, 1, 4], 24⟩, ⟨17903773696535, 3, [0, 8, 9], 26⟩,
  ⟨17905870848535, 2, [0, 1, 5, 6, 9], 21⟩, ⟨17910149046807, 3, [4, 6, 7, 9], 20⟩, ⟨17910149177879, 3, [0, 4, 9], 24⟩, ⟨17910165692951, 3, [0, 1, 4, 6], 30⟩, ⟨17918739374615, 2, [0, 1, 3, 4, 5], 19⟩, ⟨17918755627543, 2, [1, 4, 5, 6, 7], 19⟩,
  ⟨18451314926103, 3, [0, 2, 4, 9], 15⟩, ⟨18451331572247, 3, [0, 4, 8], 23⟩, ⟨18468494787095, 3, [0, 4, 5, 7], 30⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19003218215447, 3, [2, 5, 7], 19⟩, ⟨19018250600983, 3, [0, 5, 7, 9], 25⟩,
  ⟨19550826545687, 2, [0, 5, 7, 8], 17⟩, ⟨20100582367767, 3, [0, 4, 8, 9], 17⟩, ⟨20100582498839, 3, [0, 4, 8], 21⟩, ⟨20100599013911, 3, [0, 1, 4], 19⟩, ⟨20102729843223, 2, [0, 1, 4, 6, 7], 16⟩, ⟨20650338173463, 3, [4, 7, 8], 18⟩,
  ⟨22299605623319, 3, [4, 5, 7, 8], 16⟩, ⟨22299606016535, 2, [0, 1, 3, 4, 5], 15⟩, ⟨22299622392343, 2, [0, 4, 5, 8, 9], 15⟩, ⟨22849361429015, 3, [4, 5, 7], 19⟩, ⟨26697652527639, 2, [0, 4, 5, 8], 14⟩, ⟨26697668903447, 3, [0, 4, 8, 9], 15⟩,
  ⟨26714831872535, 2, [0, 4, 7, 8], 14⟩, ⟨17901576151575, 2, [0, 1, 4, 5, 9], 26⟩, ⟨17901576413719, 2, [0, 4, 5, 6, 7], 26⟩, ⟨17908002079255, 3, [0, 1, 3, 7], 25⟩, ⟨17910149046807, 3, [0, 4, 7, 9], 21⟩, ⟨17918739243543, 2, [0, 4, 5, 7, 9], 20⟩,
  ⟨17920886465047, 3, [0, 4, 7], 24⟩, ⟨18453462409751, 3, [0, 4, 9], 19⟩, ⟨19001071133207, 2, [0, 5, 7, 8], 18⟩, ⟨19001087509015, 3, [0, 4, 8, 9], 24⟩, ⟨26697652396567, 2, [0, 4, 5, 8, 9], 15⟩, ⟨18453462925847, 3, [0, 1, 8], 25⟩
]

private theorem localIndexSound66 : checkSeedIndex localPlan66 localIndex66 = true :=
  index_of_summary_map localPlan66 (by decide +kernel)

private def localTags66 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 395198300219463713933887576230999038682671869389037043754, 394527843741923984360674389946123649169657232969210269721, 395198287065948977955760990647326618481357037247971266580,
  2490341882793252561566449867976971634841915266145062937, 395198325065103052965804635652897522972212438860979765279, 3927078284404074068174510355480730314417415020205641753, 393091110172506410632005158595529193502999313904124493866,
  4022860717232131899340382847367440085295850725666459648, 395581424104702487233962931162408311574128822222874148907, 3927078284404074068174510355480730093056204682188099615, 392995368661478891230217203319226074516990010102010019882,
  3831295851486814617343983044943342565509482891377512448, 4118643150060188390572067247404643967177486202919583785, 395868740801993973402100377287066924578239325497981800466, 168
]

private theorem localCoverage66 :
    indexedCliqueCoverage localPlan66 localIndex66 17901559112215 34976319824407 localTags66 = true := by decide +kernel

theorem localCovered66 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559112215 x) (upper : packedSubset x 34976319824407)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan66 localIndex66 localIndexSound66
    localCoverage66 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows66 kept (equal rfl ▸ correct) noClique

private def localKeys67 : List Nat := [17901559104055, 17901559112247, 17901559366199, 17901559628343, 17901559636535, 17901559890487, 17901575881271, 17901575889463, 17901592658487, 17901592920631, 17903706587703, 17903706849847, 17903723364919, 17903723373111, 17905854071351, 17910149038647, 17918738973239, 17918738981431, 17918739497527, 17920886456887, 22299605615159, 22299605877303, 22299606139447, 22316785484343, 22316786008631, 26697652126263, 26697652650551, 26714831995447]

private def localRows67 : List LiftReceipt := [liftRows44[25]'(by decide), liftRows45[16]'(by decide), liftRows45[11]'(by decide), liftRows45[6]'(by decide), liftRows45[20]'(by decide), liftRows45[15]'(by decide), liftRows45[4]'(by decide), liftRows45[18]'(by decide), liftRows45[3]'(by decide), liftRows45[14]'(by decide), liftRows45[1]'(by decide), liftRows45[13]'(by decide), liftRows45[5]'(by decide), liftRows45[19]'(by decide), liftRows45[0]'(by decide), liftRows44[31]'(by decide), liftRows44[28]'(by decide), liftRows45[17]'(by decide), liftRows45[9]'(by decide), liftRows45[2]'(by decide), liftRows44[27]'(by decide), liftRows45[12]'(by decide), liftRows45[8]'(by decide), liftRows44[30]'(by decide), liftRows45[10]'(by decide), liftRows44[26]'(by decide), liftRows45[7]'(by decide), liftRows44[29]'(by decide)]

private theorem alignedRows67 :
    localRows67.map (fun row => row.record.core) = localKeys67 := by rfl

private def localPlan67 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide),
  batch1[32]'(by decide), batch1[33]'(by decide), batch7[24]'(by decide), batch7[30]'(by decide), batch8[57]'(by decide), batch9[16]'(by decide),
  batch15[57]'(by decide), batch16[1]'(by decide), batch17[56]'(by decide), batch18[0]'(by decide), batch18[23]'(by decide), batch18[42]'(by decide),
  batch20[20]'(by decide), batch21[10]'(by decide), batch21[47]'(by decide), batch21[50]'(by decide), batch22[29]'(by decide), batch27[55]'(by decide),
  batch28[30]'(by decide), batch28[32]'(by decide), batch28[34]'(by decide), batch28[42]'(by decide), batch29[37]'(by decide), batch29[52]'(by decide),
  batch30[1]'(by decide), batch30[36]'(by decide), batch33[41]'(by decide), batch36[55]'(by decide), batch36[58]'(by decide), batch37[6]'(by decide),
  batch37[60]'(by decide), batch38[2]'(by decide), batch38[25]'(by decide), batch39[12]'(by decide), batch39[30]'(by decide), batch39[31]'(by decide),
  batch39[37]'(by decide), batch40[2]'(by decide), batch40[4]'(by decide), batch40[59]'(by decide), batch42[15]'(by decide), batch46[16]'(by decide),
  batch46[18]'(by decide), batch47[9]'(by decide), batch56[32]'(by decide), batch56[34]'(by decide), batch56[48]'(by decide), batch56[49]'(by decide),
  batch57[0]'(by decide), batch59[40]'(by decide), batch59[41]'(by decide), batch60[4]'(by decide), batch60[10]'(by decide), batch60[35]'(by decide),
  batch61[46]'(by decide), batch61[48]'(by decide), batch62[30]'(by decide), batch63[42]'(by decide), batch63[46]'(by decide), batch63[48]'(by decide),
  batch64[3]'(by decide), batch64[5]'(by decide), batch64[10]'(by decide), batch72[31]'(by decide), batch72[38]'(by decide), batch72[48]'(by decide),
  batch73[6]'(by decide), batch81[31]'(by decide), batch81[59]'(by decide), batch82[30]'(by decide), batch82[36]'(by decide), batch85[27]'(by decide),
  batch85[31]'(by decide), batch86[2]'(by decide), batch93[52]'(by decide), batch97[35]'(by decide)
]
  ears := #[]
  accepted := localKeys67.contains
  exactCore := true

private def localIndex67 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩,
  ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901576143383, 3, [1, 4, 5, 9], 15⟩, ⟨17901576405527, 3, [0, 4, 5, 9], 15⟩, ⟨17901609435671, 2, [0, 4, 5, 8, 9], 24⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩,
  ⟨17903706595863, 3, [0, 4, 9], 15⟩, ⟨17903706980919, 3, [0, 4, 5, 9], 19⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854464567, 3, [0, 3, 5, 7], 19⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17905887625751, 3, [0, 3, 5, 9], 29⟩,
  ⟨17910165684791, 3, [0, 1, 6, 9], 29⟩, ⟨17914443874871, 3, [0, 3, 4, 7], 21⟩, ⟨17918739374615, 2, [0, 1, 3, 4, 5], 19⟩, ⟨17918755619383, 3, [0, 4, 7], 26⟩, ⟨17927328907799, 3, [5, 6, 7, 9], 23⟩, ⟨18451314917943, 3, [1, 4, 5], 16⟩,
  ⟨18451331572247, 3, [0, 4, 8], 23⟩, ⟨18451331695127, 3, [0, 4, 8], 19⟩, ⟨18451332088343, 3, [0, 5, 8], 27⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18455609885207, 3, [7, 8, 9], 21⟩, ⟨18459904852503, 2, [0, 1, 7, 8, 9], 18⟩,
  ⟨18468494787095, 3, [0, 4, 5, 7], 30⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨22299605623319, 3, [4, 5, 7, 8], 16⟩, ⟨22299606016535, 2, [0, 1, 3, 4, 5], 15⟩, ⟨22299622261303, 3, [1, 4, 8], 21⟩,
  ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩, ⟨22318932836887, 3, [0, 1, 5, 7], 21⟩, ⟨22849361429015, 3, [4, 5, 7], 19⟩, ⟨26697652527639, 2, [0, 4, 5, 8], 14⟩, ⟨26697668903447, 3, [0, 4, 8, 9], 15⟩, ⟨26697669034519, 3, [0, 1, 4, 5], 16⟩,
  ⟨26697685680663, 3, [5, 8, 9], 18⟩, ⟨26714831872535, 2, [0, 4, 7, 8], 14⟩, ⟨26714832388631, 2, [0, 2, 7, 8, 9], 14⟩, ⟨31095698506295, 3, [0, 1, 7, 8], 22⟩, ⟨17901559374391, 2, [0, 1, 4, 5, 9], 28⟩, ⟨17901576413719, 2, [0, 4, 5, 6, 7], 26⟩,
  ⟨17901576536631, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901593182775, 3, [0, 3, 5, 9], 33⟩, ⟨17903706989111, 3, [1, 4, 5], 28⟩, ⟨17903707243063, 3, [0, 4, 5, 9], 25⟩, ⟨17903723627031, 3, [1, 4, 5, 9], 28⟩, ⟨17903723758135, 3, [1, 4, 5], 26⟩,
  ⟨17903740142135, 3, [0, 6, 7, 9], 33⟩, ⟨17908001554999, 3, [0, 7, 9], 19⟩, ⟨17908001948215, 3, [0, 5, 7, 9], 33⟩, ⟨17910149046807, 3, [0, 4, 7, 9], 21⟩, ⟨17910149300791, 3, [0, 4, 7, 9], 24⟩, ⟨17910182593079, 3, [0, 6, 7, 9], 40⟩,
  ⟨17912296399415, 3, [0, 1, 4, 9], 30⟩, ⟨17912296522295, 3, [0, 4, 7, 9], 24⟩, ⟨17918739235383, 3, [0, 4, 5, 7], 19⟩, ⟨17920886334007, 2, [0, 1, 4, 7, 9], 20⟩, ⟨17920886587959, 3, [0, 4, 5, 7], 23⟩, ⟨17920886850103, 3, [0, 5, 7, 9], 23⟩,
  ⟨17923033940535, 3, [0, 7, 9], 17⟩, ⟨17923034333751, 3, [0, 5, 7, 9], 35⟩, ⟨17925181424151, 3, [0, 1, 3, 7], 25⟩, ⟨18451314926135, 2, [0, 1, 4, 5, 9], 19⟩, ⟨18451315442231, 2, [0, 1, 4, 5, 7], 19⟩, ⟨18451331826231, 3, [1, 4, 8], 21⟩,
  ⟨18453462401591, 3, [1, 4, 5], 26⟩, ⟨22299606270519, 3, [0, 4, 5, 7], 19⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩, ⟨22301753098807, 3, [0, 4, 5, 7], 23⟩, ⟨22303900451383, 3, [0, 3, 5, 7], 39⟩, ⟨26697652134455, 2, [0, 1, 4, 8, 9], 15⟩,
  ⟨26697652388407, 2, [0, 1, 5, 8, 9], 15⟩, ⟨26697669296695, 2, [0, 1, 5, 6, 8], 15⟩, ⟨17905854079511, 2, [0, 1, 3, 4, 7], 23⟩, ⟨22316785492503, 2, [4, 5, 7, 8, 9], 17⟩
]

private theorem localIndexSound67 : checkSeedIndex localPlan67 localIndex67 = true :=
  index_of_summary_map localPlan67 (by decide +kernel)

private def localTags67 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 3927078375570913577107828758529406113365353735574388777, 4501768496912104768078583815011191448084861925640376343, 392989393952332275003314886162919627525648635767512109101,
  4118643150060188369397556847851287278425714873073668132, 395294101743669824838121673369346406687500902848082083887, 392797832009724038896020092784525838876544198709670514716, 395868748019182759414248866366730801752718682686545203275,
  393378524701180937246005099310790155632955451494744657952, 396341727947976406880973770284810928863662532929452441626, 2969248110029146457737738367092329943880856910346326090, 395389887098899037551025807116872623776682995348215496736,
  4022860717232131899340382847367515367609102814414442527, 393282670653635310493888319869448179688076735850415587371, 4118643150060188369397556847851211903877053527262560280, 4022860717232131920795277831882517217847544624612048943,
  3256601345306204339059664397582092002089968521985327147, 398550710303890117060326041412219027904526638616828379175, 3831295851486814617343983044943342566669458828229611523, 393857344789558426616852862657829954476009602459659534377,
  3735507572652208823695905100241729135252990635016917045, 3837270561480872071299167473825222172798766181740249128, 3070997946099907309042208953678170221271537305449529385, 395294101743871913091354494377769372733104086004516651041,
  3831295851486814617343983044943417681801475551202906184, 393665863229161131381125916809681468899656140786911281193, 4022860717232131899340382847367440085295850725933387830, 392420701833420777087684334692243038189085366825750364203,
  4022860717232131899340382847367440085295850725666459658, 395198319310774866132490003740731861647986357622377742379, 2969248110027757063383897413399842785517191234765852675, 395389884176720890461565603765739779920204945412071686176,
  395294101744005730493275621112280198650975058581015302175, 393468292962824014862454106873992027108160113337528029214, 2490341882793252561951006651752665229694719608551575557, 395677291304692411131964183653644968675980120385828945951,
  3927078284404074068174510355497655331233377971160944672, 393378458932492217713310043228389849799336259686421430314, 4022860717232131899340382847367440085295850725666459648, 393378508624930527041214790034791861595499232680871919659,
  17790026059776
]

private theorem localCoverage67 :
    indexedCliqueCoverage localPlan67 localIndex67 17901559104055 34976319824439 localTags67 = true := by decide +kernel

theorem localCovered67 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559104055 x) (upper : packedSubset x 34976319824439)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan67 localIndex67 localIndexSound67
    localCoverage67 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows67 kept (equal rfl ▸ correct) noClique

private def localKeys68 : List Nat := [17901559104031, 17901559112223, 17901559366175, 17901559374367, 17901559628319, 17901559636511, 17901559890463, 17901575881247, 17901575889439, 17903706587679, 17903706849823, 17903707120159, 17903723373087, 17905854071327, 17918738973215, 17920886456863, 18451314917919, 18451315180063, 22299605615135, 26697652126239, 26714831995423, 31095698637343]

private def localRows68 : List LiftReceipt := [liftRows45[21]'(by decide), liftRows46[5]'(by decide), liftRows46[1]'(by decide), liftRows46[10]'(by decide), liftRows46[0]'(by decide), liftRows46[8]'(by decide), liftRows46[4]'(by decide), liftRows45[31]'(by decide), liftRows46[6]'(by decide), liftRows45[29]'(by decide), liftRows46[3]'(by decide), liftRows46[9]'(by decide), liftRows46[7]'(by decide), liftRows45[28]'(by decide), liftRows45[26]'(by decide), liftRows45[30]'(by decide), liftRows45[25]'(by decide), liftRows46[2]'(by decide), liftRows45[23]'(by decide), liftRows45[22]'(by decide), liftRows45[27]'(by decide), liftRows45[24]'(by decide)]

private theorem alignedRows68 :
    localRows68.map (fun row => row.record.core) = localKeys68 := by rfl

private def localPlan68 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[54]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide),
  batch7[30]'(by decide), batch8[18]'(by decide), batch8[57]'(by decide), batch9[15]'(by decide), batch15[57]'(by decide), batch15[61]'(by decide),
  batch16[0]'(by decide), batch17[55]'(by decide), batch17[63]'(by decide), batch18[30]'(by decide), batch19[38]'(by decide), batch19[55]'(by decide),
  batch21[46]'(by decide), batch21[49]'(by decide), batch22[21]'(by decide), batch28[30]'(by decide), batch28[32]'(by decide), batch28[34]'(by decide),
  batch29[37]'(by decide), batch30[1]'(by decide), batch30[35]'(by decide), batch33[40]'(by decide), batch36[55]'(by decide), batch36[56]'(by decide),
  batch37[5]'(by decide), batch37[33]'(by decide), batch37[43]'(by decide), batch37[62]'(by decide), batch38[25]'(by decide), batch38[63]'(by decide),
  batch39[7]'(by decide), batch39[11]'(by decide), batch39[30]'(by decide), batch46[11]'(by decide), batch46[13]'(by decide), batch46[16]'(by decide),
  batch46[20]'(by decide), batch56[33]'(by decide), batch56[43]'(by decide), batch56[48]'(by decide), batch56[51]'(by decide), batch59[39]'(by decide),
  batch62[21]'(by decide), batch62[29]'(by decide), batch72[30]'(by decide), batch72[37]'(by decide), batch73[5]'(by decide), batch73[8]'(by decide),
  batch75[31]'(by decide), batch75[47]'(by decide), batch81[16]'(by decide), batch81[21]'(by decide), batch87[31]'(by decide), batch90[17]'(by decide),
  batch96[41]'(by decide)
]
  ears := #[]
  accepted := localKeys68.contains
  exactCore := true

private def localIndex68 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩,
  ⟨17901576405527, 3, [0, 4, 5, 9], 15⟩, ⟨17901592658463, 3, [1, 5, 9], 25⟩, ⟨17901609435671, 2, [0, 4, 5, 8, 9], 24⟩, ⟨17901626212895, 2, [0, 1, 6, 8, 9], 23⟩, ⟨17903706595863, 3, [0, 4, 9], 15⟩, ⟨17903706726935, 3, [0, 1, 4], 24⟩,
  ⟨17903706980895, 3, [1, 5, 9], 15⟩, ⟨17905854202399, 2, [0, 1, 4, 5, 7], 21⟩, ⟨17905854464543, 3, [1, 5, 9], 24⟩, ⟨17905870848535, 2, [0, 1, 5, 6, 9], 21⟩, ⟨17910148915743, 3, [0, 1, 2, 9], 22⟩, ⟨17910149038623, 3, [0, 1, 9], 24⟩,
  ⟨17918739366431, 2, [0, 1, 3, 4, 5], 19⟩, ⟨17918755619359, 2, [0, 1, 4, 7, 9], 19⟩, ⟨17923033809439, 3, [1, 7, 9], 24⟩, ⟨18451331572247, 3, [0, 4, 8], 23⟩, ⟨18451331695127, 3, [0, 4, 8], 19⟩, ⟨18451332088343, 3, [0, 5, 8], 27⟩,
  ⟨18455609885207, 3, [7, 8, 9], 21⟩, ⟨18468494787095, 3, [0, 4, 5, 7], 30⟩, ⟨19001070731807, 3, [1, 5, 9], 19⟩, ⟨20100582359583, 3, [1, 4, 8], 21⟩, ⟨22299605623319, 3, [4, 5, 7, 8], 16⟩, ⟨22299606008351, 2, [0, 1, 3, 4, 5], 15⟩,
  ⟨22299622261279, 3, [1, 4, 8], 25⟩, ⟨22301752967711, 3, [1, 4, 7], 19⟩, ⟨22303900451359, 2, [0, 1, 3, 4, 5], 15⟩, ⟨22316785353247, 2, [0, 1, 2, 7, 9], 15⟩, ⟨22849361429015, 3, [4, 5, 7], 19⟩, ⟨26697652003359, 2, [0, 1, 2, 8, 9], 14⟩,
  ⟨26697652257311, 2, [0, 1, 2, 8, 9], 14⟩, ⟨26697652519455, 2, [0, 1, 5, 8], 14⟩, ⟨26697668903447, 3, [0, 4, 8, 9], 15⟩, ⟨17901576143391, 3, [1, 4, 5, 9], 23⟩, ⟨17901576151575, 2, [0, 1, 4, 5, 9], 26⟩, ⟨17901576413719, 2, [0, 4, 5, 6, 7], 26⟩,
  ⟨17901576667671, 2, [0, 1, 4, 5, 9], 26⟩, ⟨17903707243039, 3, [0, 1, 5], 33⟩, ⟨17903723364895, 3, [1, 4, 9], 15⟩, ⟨17903723627031, 3, [1, 4, 5, 9], 28⟩, ⟨17903723889175, 3, [4, 5, 8], 25⟩, ⟨17908001554975, 3, [1, 7, 9], 33⟩,
  ⟨17918738981407, 2, [0, 1, 4, 7, 9], 20⟩, ⟨17918739235359, 2, [0, 1, 5, 7, 9], 20⟩, ⟨18451314926111, 2, [0, 1, 2, 4, 9], 19⟩, ⟨18451315442207, 2, [0, 1, 2, 5, 9], 19⟩, ⟨18453462401567, 3, [1, 4, 9], 17⟩, ⟨18453462532639, 3, [1, 2, 4, 9], 24⟩,
  ⟨19001071133207, 2, [0, 5, 7, 8], 18⟩, ⟨19001087509015, 3, [0, 4, 8, 9], 24⟩, ⟨22299605754399, 3, [0, 1, 4, 7], 22⟩, ⟨22299605877279, 3, [1, 4, 5, 7], 22⟩, ⟨27247407940119, 3, [0, 5, 8, 9], 17⟩, ⟨17901593182751, 2, [0, 1, 3, 5, 9], 26⟩,
  ⟨18451331695127, 3, [0, 4, 5], 24⟩
]

private theorem localIndexSound68 : checkSeedIndex localPlan68 localIndex68 = true :=
  index_of_summary_map localPlan68 (by decide +kernel)

private def localTags68 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 394905013378503839397370463696115302756961374953529606178, 3831295942653652765096236269872081774080619981904023578, 3256601345618413070401296636424489847555015357365878825,
  394240499366420786846683941881405978540690673768396750887, 395294060729856413761461568027864603091415000722207412241, 4118643150060188369397880737524152745514391458159398939, 2490341882949357097604637968677910931389543391946866735,
  395198329449607964958513390263952021121061497828777394207, 3927078284404074068174510355496446386966456309733003291, 393186895528360042849535989472053162292052386905208848426, 4022860717232131899340382847367440085295850725666459655,
  3160818912745747964001781140071193888891788754651381803, 397209712399874022597176956361451157366065908542444339234, 3735507572652208823695905100241804380672174068297043986, 392612214085174053373356770574709680095686394236795158568,
  3256601254607680139049144342970379948131359412785647630, 3927078375459408149765972247480534535980585190578192423, 3160818912723451982917346631979872512688425906249334826, 397401274342482259385036161836153902513292498414271397922,
  393091094096657429813035384733036878491768454159422001201, 4118643150060188369397556847851211903877053527262560280, 397975923633122840232436602201626597214689193914068631599, 3831295851486814617343983044943342565509482891107766314,
  392516430191424187454638416703878896763373937825669578793, 394910976395570452338157380512276733271386285281757954080, 3160818821779622307883594468179562959438409469946630170, 394336283260750481328198062063529400339164858124341805090,
  4501768496800599000376152045404177440928889944134389779, 2394559449987496496498455214325065731965311266374684676, 395671261148847580505441993460432668595829334563497115674, 3831295851486814617344306221542268542929686460337164317,
  393665782846883296440858705944132915318798688036401578025, 3735507572652208823695905100241729135252990768160182281, 393857410557778828118220802608793647421179382087312539688, 4991577414233234954058682011661
]

private theorem localCoverage68 :
    indexedCliqueCoverage localPlan68 localIndex68 17901559104015 34976319824447 localTags68 = true := by decide +kernel

theorem localCovered68 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559104015 x) (upper : packedSubset x 34976319824447)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan68 localIndex68 localIndexSound68
    localCoverage68 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows68 kept (equal rfl ▸ correct) noClique

private def localKeys69 : List Nat := []

private def localRows69 : List LiftReceipt := []

private theorem alignedRows69 :
    localRows69.map (fun row => row.record.core) = localKeys69 := by rfl

private def localPlan69 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys69.contains
  exactCore := true

private def localIndex69 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound69 : checkSeedIndex localPlan69 localIndex69 = true :=
  index_of_summary_map localPlan69 (by decide +kernel)

private def localTags69 : Array Nat :=
  #[
  46
]

private theorem localCoverage69 :
    indexedCliqueCoverage localPlan69 localIndex69 17901559104263 34976319824679 localTags69 = true := by decide +kernel

theorem localCovered69 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559104263 x) (upper : packedSubset x 34976319824679)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan69 localIndex69 localIndexSound69
    localCoverage69 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows69 kept (equal rfl ▸ correct) noClique

private def localKeys70 : List Nat := [17901559104279, 17901559366423, 17901592658711, 17901592920855, 17903706587927, 17903706850071, 17903740142359, 17903740404503, 17905854071575, 17910149038871, 17910149301015, 17910182593303, 17910182855447, 17912296522519, 17912296784663, 17912330076951, 17912330339095, 18451314918167, 18451315180311, 20100582359831, 22299605615383, 22299605877527]

private def localRows70 : List LiftReceipt := [liftRows46[11]'(by decide), liftRows46[23]'(by decide), liftRows46[19]'(by decide), liftRows46[29]'(by decide), liftRows46[17]'(by decide), liftRows46[27]'(by decide), liftRows46[21]'(by decide), liftRows46[31]'(by decide), liftRows46[16]'(by decide), liftRows46[15]'(by decide), liftRows46[26]'(by decide), liftRows46[20]'(by decide), liftRows46[30]'(by decide), liftRows46[18]'(by decide), liftRows46[28]'(by decide), liftRows46[22]'(by decide), liftRows47[0]'(by decide), liftRows46[14]'(by decide), liftRows46[25]'(by decide), liftRows46[13]'(by decide), liftRows46[12]'(by decide), liftRows46[24]'(by decide)]

private theorem alignedRows70 :
    localRows70.map (fun row => row.record.core) = localKeys70 := by rfl

private def localPlan70 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide),
  batch1[33]'(by decide), batch2[51]'(by decide), batch3[7]'(by decide), batch3[50]'(by decide), batch6[61]'(by decide), batch7[15]'(by decide),
  batch7[21]'(by decide), batch7[26]'(by decide), batch8[31]'(by decide), batch8[51]'(by decide), batch9[5]'(by decide), batch9[18]'(by decide),
  batch16[4]'(by decide), batch17[58]'(by decide), batch18[2]'(by decide), batch18[38]'(by decide), batch19[16]'(by decide), batch21[12]'(by decide),
  batch21[38]'(by decide), batch28[42]'(by decide), batch29[22]'(by decide), batch29[37]'(by decide), batch29[52]'(by decide), batch30[39]'(by decide),
  batch33[51]'(by decide), batch33[56]'(by decide), batch34[24]'(by decide), batch35[3]'(by decide), batch35[21]'(by decide), batch35[34]'(by decide),
  batch36[16]'(by decide), batch37[20]'(by decide), batch37[46]'(by decide), batch37[60]'(by decide), batch38[25]'(by decide), batch38[42]'(by decide),
  batch39[4]'(by decide), batch39[8]'(by decide), batch39[37]'(by decide), batch40[49]'(by decide), batch40[60]'(by decide), batch72[39]'(by decide),
  batch72[41]'(by decide), batch81[29]'(by decide), batch81[59]'(by decide), batch82[29]'(by decide), batch85[24]'(by decide), batch96[38]'(by decide),
  batch99[7]'(by decide)
]
  ears := #[]
  accepted := localKeys70.contains
  exactCore := true

private def localIndex70 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩,
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559112471, 3, [0, 3, 4, 9], 24⟩, ⟨17901559243543, 3, [0, 1, 4, 9], 37⟩, ⟨17901559628567, 3, [0, 3, 5, 9], 15⟩, ⟨17901575758615, 2, [0, 1, 4, 6, 9], 25⟩, ⟨17901575881495, 3, [0, 4, 8, 9], 23⟩,
  ⟨17901576012567, 3, [1, 5, 6, 9], 26⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩, ⟨17901593182743, 3, [0, 3, 5, 9], 17⟩, ⟨17901609304855, 3, [0, 6, 8, 9], 28⟩, ⟨17901626090263, 2, [0, 1, 3, 4, 9], 23⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩,
  ⟨17903706981143, 3, [0, 5, 7, 9], 25⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17908001424151, 3, [0, 3, 7, 9], 33⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩,
  ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18453462270743, 3, [0, 7, 9], 19⟩, ⟨18455609885207, 3, [7, 8, 9], 21⟩, ⟨18459904852503, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩,
  ⟨20100582490903, 3, [4, 7, 8], 18⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20102729712407, 2, [0, 1, 6, 7, 9], 16⟩, ⟨19829999419927, 3, [0, 2, 6, 7], 18⟩, ⟨20109172163351, 3, [0, 3, 6, 9], 26⟩,
  ⟨20650338173463, 3, [4, 7, 8], 18⟩, ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩, ⟨22849361429015, 3, [4, 5, 7], 19⟩, ⟨24498628739863, 3, [4, 5, 8], 15⟩,
  ⟨26697652126487, 3, [0, 5, 9], 14⟩, ⟨26697652257559, 3, [5, 8, 9], 16⟩, ⟨26697685680663, 3, [5, 8, 9], 18⟩, ⟨28896675250967, 3, [3, 6, 8], 15⟩, ⟨31095698506519, 3, [0, 5, 8], 24⟩, ⟨18176437535511, 3, [0, 1, 5], 19⟩,
  ⟨18451315573527, 3, [0, 8, 9], 21⟩, ⟨22299606139671, 3, [0, 3, 5, 7], 17⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩, ⟨22301752967959, 3, [5, 7, 9], 19⟩, ⟨26697652126487, 3, [0, 5, 8], 23⟩, ⟨18178584625943, 3, [0, 5, 9], 23⟩,
  ⟨20100616307223, 2, [0, 5, 6, 7, 8], 19⟩
]

private theorem localIndexSound70 : checkSeedIndex localPlan70 localIndex70 = true :=
  index_of_summary_map localPlan70 (by decide +kernel)

private def localTags70 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 396629070861888761063209570323854988948765052833419100201, 395773018291891305362512352369782793274424683145330229291, 395677235858059715698829628812390423192473543266419609629,
  392797832009724038896020092784525838876544216267497410589, 3927078284404074068174510355506117922652833688976494630, 3831295851488205372614407436908594452923081943155408938, 393953153529460556873805646413856131668568011199444811817,
  396533289890584642988268563663204717511614875319725391898, 4501768496800599000376152045404252446541244887071723570, 3831295851486814617344306776139406271901347182371344390, 3735507663328430236777346848849337685696272825387188265,
  394336249646168220886741454507472613764501357186997878824, 3160818821779622307883271851109057876569669060913598481, 392516441883414978210759489597797494477145885968683171874, 393659851982384374136950114500333550020360290098941661204,
  2394559359067359683228957022984236932714610241082036256, 396437508919280524934621166974007823187638704124588916762, 396156146470157332149501948174345203316786406476869468203, 396060311423292632852446577948809423115790427148963876894,
  4022860717232131899340382847367515422951023915468394526, 3927078284404074089395753798690283332339752316047392811, 2496293117884182580806781975527572298324544399554052138, 397113956183198512685975915066314071182000020011169611807,
  392893612981028156949667489473722733201664864722234445854, 3927078284404074068174510355501281831992186674423730215, 3831295851488198226679509800342326875981051305984196650, 392420653603621439352722300926863683899144263369952460841,
  4022860717232131899340382847367440085295850725666459660, 392420652142476606118475473215976437779109271513254658091, 397497071390013088316490355128025905698655787656283095066, 2394559359065967588045112929414888676142884227011645469,
  5998094287859628669004461122912602978783266013712391
]

private theorem localCoverage70 :
    indexedCliqueCoverage localPlan70 localIndex70 17901559104279 34976319824663 localTags70 = true := by decide +kernel

theorem localCovered70 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559104279 x) (upper : packedSubset x 34976319824663)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan70 localIndex70 localIndexSound70
    localCoverage70 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows70 kept (equal rfl ▸ correct) noClique

private def localKeys71 : List Nat := [17901559104311, 17901559366455, 17901592658743, 17901592920887, 17905854071607, 22299605615415]

private def localRows71 : List LiftReceipt := [liftRows47[1]'(by decide), liftRows47[5]'(by decide), liftRows47[4]'(by decide), liftRows47[6]'(by decide), liftRows47[3]'(by decide), liftRows47[2]'(by decide)]

private theorem alignedRows71 :
    localRows71.map (fun row => row.record.core) = localKeys71 := by rfl

private def localPlan71 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch7[15]'(by decide), batch7[26]'(by decide), batch8[51]'(by decide),
  batch9[16]'(by decide), batch15[20]'(by decide), batch17[56]'(by decide), batch18[2]'(by decide), batch18[38]'(by decide), batch21[12]'(by decide),
  batch21[38]'(by decide), batch28[42]'(by decide), batch29[37]'(by decide), batch30[36]'(by decide), batch33[41]'(by decide), batch37[46]'(by decide),
  batch39[8]'(by decide), batch39[37]'(by decide), batch40[59]'(by decide), batch41[52]'(by decide), batch42[28]'(by decide), batch42[34]'(by decide),
  batch47[9]'(by decide), batch59[63]'(by decide), batch72[28]'(by decide), batch81[14]'(by decide), batch81[52]'(by decide), batch85[24]'(by decide),
  batch90[6]'(by decide)
]
  ears := #[]
  accepted := localKeys71.contains
  exactCore := true

private def localIndex71 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901575881495, 3, [0, 4, 8, 9], 23⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩, ⟨17901609304855, 3, [0, 6, 8, 9], 28⟩,
  ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩,
  ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18455609885207, 3, [7, 8, 9], 21⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩,
  ⟨26697652257559, 3, [5, 8, 9], 16⟩, ⟨26697685680663, 3, [5, 8, 9], 18⟩, ⟨31095698506295, 3, [0, 1, 7, 8], 22⟩, ⟨17901559112503, 3, [0, 4, 5, 9], 32⟩, ⟨17901559628599, 3, [0, 3, 5, 9], 21⟩, ⟨17901559759671, 2, [0, 1, 3, 5, 9], 27⟩,
  ⟨17901593182775, 3, [0, 3, 5, 9], 33⟩, ⟨17910149038903, 3, [0, 1, 3, 9], 36⟩, ⟨18451314918199, 3, [1, 4, 5], 26⟩, ⟨22299605746487, 3, [0, 4, 5, 7], 31⟩, ⟨22299639038775, 3, [0, 3, 8, 9], 19⟩, ⟨26697652126487, 3, [0, 5, 8], 23⟩,
  ⟨17901576143639, 3, [0, 4, 8, 9], 32⟩
]

private theorem localIndexSound71 : checkSeedIndex localPlan71 localIndex71 = true :=
  index_of_summary_map localPlan71 (by decide +kernel)

private def localTags71 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 393474254518745805138958103037042487220492817359193112617, 393857365250758368539231095568838432798970770442680340505, 3735507572652208823695905105170594947241580154938331151,
  394719372069615442064004348771651695398308225399824908328, 2394559450098999201602468078217471598378243558971215882, 1825830703371765798784768482387978823507744561945313306, 4118643150060188369397556847851211903877053527262560280,
  2496291656114930862988047321666065399940929951045386287, 394910958767164501510415754326349516539755610780649652255, 6017094099064826375770093213123962783115261273640976
]

private theorem localCoverage71 :
    indexedCliqueCoverage localPlan71 localIndex71 17901559104311 34976319824695 localTags71 = true := by decide +kernel

theorem localCovered71 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559104311 x) (upper : packedSubset x 34976319824695)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan71 localIndex71 localIndexSound71
    localCoverage71 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows71 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys72 : List Nat := [17901559104287, 17901559366431]

private def localRows72 : List LiftReceipt := [liftRows47[7]'(by decide), liftRows47[8]'(by decide)]

private theorem alignedRows72 :
    localRows72.map (fun row => row.record.core) = localKeys72 := by rfl

private def localPlan72 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch2[51]'(by decide), batch3[7]'(by decide), batch6[61]'(by decide), batch7[26]'(by decide),
  batch8[18]'(by decide), batch9[5]'(by decide), batch9[15]'(by decide), batch15[35]'(by decide), batch16[4]'(by decide), batch17[55]'(by decide),
  batch17[63]'(by decide), batch19[55]'(by decide), batch21[38]'(by decide), batch30[35]'(by decide), batch33[40]'(by decide), batch39[7]'(by decide),
  batch42[27]'(by decide), batch42[33]'(by decide), batch46[2]'(by decide), batch56[25]'(by decide), batch58[35]'(by decide), batch72[27]'(by decide),
  batch81[5]'(by decide), batch85[24]'(by decide), batch90[17]'(by decide)
]
  ears := #[]
  accepted := localKeys72.contains
  exactCore := true

private def localIndex72 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17901559112471, 3, [0, 3, 4, 9], 24⟩, ⟨17901559243543, 3, [0, 1, 4, 9], 37⟩, ⟨17901575758615, 2, [0, 1, 4, 6, 9], 25⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩,
  ⟨17901592658463, 3, [1, 5, 9], 25⟩, ⟨17901626090263, 2, [0, 1, 3, 4, 9], 23⟩, ⟨17901626212895, 2, [0, 1, 6, 8, 9], 23⟩, ⟨17903706465047, 3, [0, 4, 5, 6], 28⟩, ⟨17903706981143, 3, [0, 5, 7, 9], 25⟩, ⟨17905854202399, 2, [0, 1, 4, 5, 7], 21⟩,
  ⟨17905854464543, 3, [1, 5, 9], 24⟩, ⟨17910149038623, 3, [0, 1, 9], 24⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨19001070731807, 3, [1, 5, 9], 19⟩, ⟨20100582359583, 3, [1, 4, 8], 21⟩, ⟨26697652257311, 2, [0, 1, 2, 8, 9], 14⟩,
  ⟨17901559628575, 3, [1, 3, 5, 9], 22⟩, ⟨17901559759647, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901575881503, 3, [1, 8, 9], 32⟩, ⟨17903706587935, 3, [1, 5, 9], 25⟩, ⟨17905854071583, 3, [1, 5, 9], 28⟩, ⟨18451314918175, 3, [1, 8, 9], 21⟩,
  ⟨22299605615391, 3, [1, 5, 7], 24⟩, ⟨26697652126487, 3, [0, 5, 8], 23⟩, ⟨17901593182751, 2, [0, 1, 3, 5, 9], 26⟩
]

private theorem localIndexSound72 : checkSeedIndex localPlan72 localIndex72 = true :=
  index_of_summary_map localPlan72 (by decide +kernel)

private def localTags72 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 394527829126595396556630793852617007150471902768889528354, 3065036388862362857053068826352781825219135255144632334, 3065036388862362857052744228569752290446133976940417042,
  393761582817842493016812797362704980017547255131825897505, 1730071654503003026469672282671684524651665531088015383, 2969248110027757084573983985477640680771779631718596627, 4996329700966057274716677804034
]

private theorem localCoverage72 :
    indexedCliqueCoverage localPlan72 localIndex72 17901559104271 34976319824703 localTags72 = true := by decide +kernel

theorem localCovered72 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559104271 x) (upper : packedSubset x 34976319824703)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan72 localIndex72 localIndexSound72
    localCoverage72 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows72 kept (equal rfl ▸ correct) noClique

private def localKeys73 : List Nat := [17901559104143, 17901559104151, 17901559104175, 17901559104183, 17901559104399, 17901559104407, 17901559104431, 17901559112343, 17901559628439, 17901592658575, 17901592658831, 17905854071447, 17905854595735, 17910149038743, 17914444006039, 17918738973335, 17918739497623, 17923033940631, 17923034464919, 22299605615247, 22299605615255, 22299605615503, 22299606139543, 22303900582551, 22303901106839, 26697652126359, 26697652650647]

private def localRows73 : List LiftReceipt := [liftRows47[27]'(by decide), liftRows47[9]'(by decide), liftRows47[30]'(by decide), liftRows47[26]'(by decide), liftRows48[0]'(by decide), liftRows47[31]'(by decide), liftRows48[3]'(by decide), liftRows47[25]'(by decide), liftRows47[18]'(by decide), liftRows47[29]'(by decide), liftRows48[2]'(by decide), liftRows47[14]'(by decide), liftRows47[22]'(by decide), liftRows47[13]'(by decide), liftRows47[17]'(by decide), liftRows47[12]'(by decide), liftRows47[21]'(by decide), liftRows47[16]'(by decide), liftRows47[24]'(by decide), liftRows47[28]'(by decide), liftRows47[11]'(by decide), liftRows48[1]'(by decide), liftRows47[20]'(by decide), liftRows47[15]'(by decide), liftRows47[23]'(by decide), liftRows47[10]'(by decide), liftRows47[19]'(by decide)]

private theorem alignedRows73 :
    localRows73.map (fun row => row.record.core) = localKeys73 := by rfl

private def localPlan73 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[9]'(by decide), batch0[26]'(by decide), batch0[30]'(by decide), batch0[32]'(by decide), batch0[51]'(by decide), batch0[54]'(by decide),
  batch0[57]'(by decide), batch1[7]'(by decide), batch1[27]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide), batch1[44]'(by decide),
  batch1[45]'(by decide), batch1[46]'(by decide), batch1[49]'(by decide), batch1[50]'(by decide), batch2[45]'(by decide), batch2[50]'(by decide),
  batch2[58]'(by decide), batch2[60]'(by decide), batch3[6]'(by decide), batch3[18]'(by decide), batch3[19]'(by decide), batch3[33]'(by decide),
  batch3[49]'(by decide), batch6[48]'(by decide), batch6[50]'(by decide), batch6[60]'(by decide), batch7[14]'(by decide), batch7[56]'(by decide),
  batch8[19]'(by decide), batch8[60]'(by decide), batch9[17]'(by decide), batch15[16]'(by decide), batch15[17]'(by decide), batch15[21]'(by decide),
  batch15[22]'(by decide), batch15[53]'(by decide), batch15[54]'(by decide), batch17[54]'(by decide), batch19[26]'(by decide), batch19[27]'(by decide),
  batch19[28]'(by decide), batch19[56]'(by decide), batch21[23]'(by decide), batch21[32]'(by decide), batch21[38]'(by decide), batch22[29]'(by decide),
  batch27[28]'(by decide), batch27[30]'(by decide), batch27[56]'(by decide), batch30[35]'(by decide), batch30[36]'(by decide), batch30[37]'(by decide),
  batch30[38]'(by decide), batch30[39]'(by decide), batch32[30]'(by decide), batch32[41]'(by decide), batch32[48]'(by decide), batch33[24]'(by decide),
  batch33[25]'(by decide), batch33[26]'(by decide), batch33[40]'(by decide), batch33[42]'(by decide), batch33[43]'(by decide), batch36[35]'(by decide),
  batch36[36]'(by decide), batch36[37]'(by decide), batch36[55]'(by decide), batch37[60]'(by decide), batch38[54]'(by decide), batch38[56]'(by decide),
  batch39[63]'(by decide), batch42[25]'(by decide), batch42[29]'(by decide), batch47[3]'(by decide), batch58[33]'(by decide), batch58[36]'(by decide),
  batch60[0]'(by decide), batch60[4]'(by decide), batch75[24]'(by decide), batch81[6]'(by decide), batch81[53]'(by decide), batch82[56]'(by decide),
  batch83[4]'(by decide), batch85[28]'(by decide), batch88[48]'(by decide), batch90[3]'(by decide), batch98[0]'(by decide)
]
  ears := #[]
  accepted := localKeys73.contains
  exactCore := true

private def localIndex73 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626081935, 2, [0, 1, 3, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩,
  ⟨17918738842255, 3, [1, 2, 3, 9], 25⟩, ⟨18451314786959, 3, [2, 3, 8], 28⟩, ⟨26697651995279, 2, [1, 2, 3, 8, 9], 13⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981279, 3, [1, 4, 9], 33⟩,
  ⟨17901558981295, 2, [1, 3, 4, 5, 6], 28⟩, ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981519, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559104159, 3, [3, 5, 9], 15⟩, ⟨17901559112335, 3, [1, 4, 9], 33⟩,
  ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559243415, 2, [3, 4, 5, 6, 7], 27⟩, ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901559497375, 2, [0, 1, 2, 3, 9], 26⟩, ⟨17901559505559, 2, [3, 4, 5, 6, 7], 26⟩,
  ⟨17901559628431, 3, [1, 3, 5, 9], 33⟩, ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575758471, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901575881367, 3, [0, 5, 9], 26⟩, ⟨17901592527519, 2, [0, 1, 2, 3, 9], 24⟩,
  ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17903706456735, 3, [3, 7, 9], 26⟩, ⟨17903706456759, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17903706456975, 2, [0, 1, 3, 7, 9], 22⟩,
  ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706587791, 2, [1, 3, 5, 7, 9], 22⟩, ⟨17903706587799, 3, [3, 4, 5, 9], 29⟩, ⟨17905854071439, 3, [1, 3, 5, 9], 41⟩, ⟨17910148907679, 2, [0, 1, 2, 3, 9], 20⟩, ⟨17910148907695, 3, [0, 1, 3, 9], 35⟩,
  ⟨17910148907703, 3, [0, 1, 3, 9], 29⟩, ⟨17910149038735, 3, [1, 3, 7, 9], 41⟩, ⟨17918738842295, 3, [0, 1, 3, 9], 25⟩, ⟨17918738850455, 2, [3, 4, 5, 6, 7], 19⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨17927328907799, 3, [5, 6, 7, 9], 23⟩,
  ⟨18451314786999, 3, [1, 3, 8], 23⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451314918039, 2, [0, 2, 3, 4, 5], 18⟩, ⟨19001070731807, 3, [1, 5, 9], 19⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨19001070731919, 2, [1, 2, 3, 5, 9], 17⟩,
  ⟨19001070731927, 3, [0, 3, 5], 17⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19005365699095, 3, [0, 3, 5, 7], 23⟩, ⟨19009660666391, 2, [3, 5, 6, 7, 9], 17⟩, ⟨19018250600983, 3, [0, 5, 7, 9], 25⟩, ⟨20100582228639, 3, [3, 8, 9], 17⟩,
  ⟨20100582228655, 3, [3, 4, 8], 17⟩, ⟨20100582228663, 3, [0, 4, 8], 17⟩, ⟨20100582359583, 3, [1, 4, 8], 21⟩, ⟨20100582359695, 3, [3, 8, 9], 26⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨22299605484191, 2, [0, 1, 2, 3, 9], 15⟩,
  ⟨22299605484207, 3, [0, 1, 3, 9], 29⟩, ⟨22299605484215, 3, [0, 1, 3, 9], 25⟩, ⟨22299605623319, 3, [4, 5, 7, 8], 16⟩, ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩, ⟨26697651995319, 2, [0, 1, 3, 8, 9], 14⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩,
  ⟨26714831864471, 2, [0, 2, 7, 8, 9], 14⟩, ⟨17901559628471, 3, [0, 3, 5, 9], 33⟩, ⟨17901559628695, 3, [0, 3, 5, 9], 27⟩, ⟨17901592658607, 2, [0, 1, 3, 5, 9], 25⟩, ⟨17905854071479, 3, [0, 3, 5, 9], 43⟩, ⟨17905854071703, 3, [0, 3, 5, 9], 31⟩,
  ⟨17910149038999, 3, [0, 3, 7, 9], 35⟩, ⟨17910149046807, 3, [0, 4, 7, 9], 21⟩, ⟨19001070731927, 3, [0, 3, 5, 7], 31⟩, ⟨22299605615511, 3, [0, 3, 5, 9], 27⟩, ⟨22299639038607, 3, [1, 3, 5], 21⟩, ⟨22316785484439, 3, [0, 2, 7, 9], 17⟩,
  ⟨22321080320535, 3, [5, 7, 8, 9], 31⟩, ⟨26697652134551, 2, [3, 4, 5, 8, 9], 15⟩, ⟨31095698637463, 3, [0, 7, 8], 19⟩, ⟨17901575881359, 2, [3, 5, 8, 9], 27⟩, ⟨26701946962455, 3, [0, 2, 5, 8], 22⟩
]

private theorem localIndexSound73 : checkSeedIndex localPlan73 localIndex73 = true :=
  index_of_summary_map localPlan73 (by decide +kernel)

private def localTags73 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501768496912104768078583815011191448084844346070859808, 400274770619781891052524633716671732646578682259602149462, 398933746408422723785480151439455583700207641738459353152,
  4501768496800599000376152045404177442086033723718438976, 4118643150060188369397882639035112159153834742151581705, 4118643150060188369397556852823599801699835022290714671, 2304770636065465327385476713401693183598109931831164975,
  4501768496800599000376152045404177440928872420400037913, 4118643150060188369397882639064126378824585842344525871, 3927078284404074068174832734932030088571810119221248047, 3831295943188880518205383056628974679911033067738431530,
  395389891482624818300543472903031768740225982377562341417, 3256601254607680139049144342970379946981252709484335134, 396635061649270561622699891156660319130811056549169463335, 2298771080231360433309107815000176861611396573270642767,
  4501768496800599000376152045404177440928872420400037913, 394719412992062707208536120109942123767626851736866721862, 2969248110027757063383897408405693854016615713625739337, 4501768587386228038517321900221600480219246975833407520,
  3065036388863749188751054026752356328452348588456873992, 397401328419269373766824500979137002483385822457274433569, 1724076574719769086915025858430452327739392496756985863, 4022860717232131899340382847367440085295850725666455571,
  392612241854061979687815170252033562264428112401591631915, 2490341791983227017628437837893593365342649146450972747, 397209760630275478389775987917354066411457504801682620447, 6040203670729209035312633815878175643114183914963734535,
  3065036388862362857052744223633632370134420816694345731, 397592891823356967897612797957197286321948804343371268129, 7476924086721261017220226197786792219646088467597627441, 3256601254607680139049144342970379946981235082668605444,
  397401328417617738096550189177456964203380462670699823143, 3735507572652208823695905105166968686299451763773018119, 396443435398962324813051963479406135878409980232092680232, 2394559359065967566777466026800586822598735547024478247,
  393085174923636393056962282852116521848472712294812287002, 394623715327333139256124149491027855483368973929566638146, 3160818821779622307883271846162057882137265992821903360, 392995386200814299841399007596993849206789899910610616354,
  114088718266158750002340569691390399070282199863302
]

private theorem localCoverage73 :
    indexedCliqueCoverage localPlan73 localIndex73 17901559104135 34976319824831 localTags73 = true := by decide +kernel

theorem localCovered73 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559104135 x) (upper : packedSubset x 34976319824831)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan73 localIndex73 localIndexSound73
    localCoverage73 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows73 kept (equal rfl ▸ correct) noClique

private def localKeys74 : List Nat := [17901559104215, 17901559104247]

private def localRows74 : List LiftReceipt := [liftRows48[4]'(by decide), liftRows48[5]'(by decide)]

private theorem alignedRows74 :
    localRows74.map (fun row => row.record.core) = localKeys74 := by rfl

private def localPlan74 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[46]'(by decide), batch1[47]'(by decide), batch2[58]'(by decide), batch2[59]'(by decide), batch6[48]'(by decide), batch6[49]'(by decide),
  batch8[19]'(by decide), batch8[60]'(by decide), batch8[61]'(by decide), batch15[17]'(by decide), batch15[18]'(by decide), batch19[28]'(by decide),
  batch19[29]'(by decide), batch21[23]'(by decide), batch21[24]'(by decide), batch27[28]'(by decide), batch27[29]'(by decide), batch30[36]'(by decide),
  batch33[27]'(by decide), batch33[41]'(by decide), batch36[37]'(by decide), batch36[38]'(by decide), batch38[54]'(by decide), batch38[55]'(by decide),
  batch42[25]'(by decide), batch42[26]'(by decide), batch58[33]'(by decide), batch58[34]'(by decide), batch75[24]'(by decide)
]
  ears := #[]
  accepted := localKeys74.contains
  exactCore := true

private def localIndex74 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981335, 3, [1, 4, 9], 33⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901575750231, 3, [3, 5, 8], 26⟩,
  ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩, ⟨17903706456759, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17903706456791, 2, [0, 2, 3, 7, 9], 22⟩, ⟨17910148907703, 3, [0, 1, 3, 9], 29⟩,
  ⟨17910148907735, 3, [0, 2, 3, 9], 29⟩, ⟨17918738842295, 3, [0, 1, 3, 9], 25⟩, ⟨17918738842199, 3, [0, 2, 3, 9], 25⟩, ⟨18451314786999, 3, [1, 3, 8], 23⟩, ⟨18451314786903, 3, [2, 3, 8], 28⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩,
  ⟨20100582228695, 3, [2, 3, 6], 17⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨22299605484215, 3, [0, 1, 3, 9], 25⟩, ⟨22299605484247, 3, [0, 2, 3, 9], 25⟩, ⟨26697651995319, 2, [0, 1, 3, 8, 9], 14⟩, ⟨26697651995223, 2, [0, 2, 3, 8, 9], 14⟩,
  ⟨17901559628471, 3, [0, 3, 5, 9], 33⟩, ⟨17901559628375, 3, [0, 3, 5, 9], 33⟩, ⟨17905854071479, 3, [0, 3, 5, 9], 43⟩, ⟨17905854071383, 3, [0, 3, 5, 9], 41⟩, ⟨19001070731927, 3, [0, 3, 5, 7], 31⟩
]

private theorem localIndexSound74 : checkSeedIndex localPlan74 localIndex74 = true :=
  index_of_summary_map localPlan74 (by decide +kernel)

private def localTags74 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377401466887, 394521889493198163861673233190069936708115280221859414042, 394719376453964246458315666713758440265120181533428289557, 3256601254607680139049144342970379946981235082936782851,
  393570019413576515063917884032659039465810976925645537319, 7183638615473130712833460463358989307339296912468217867, 71
]

private theorem localCoverage74 :
    indexedCliqueCoverage localPlan74 localIndex74 17901559104071 34976319824895 localTags74 = true := by decide +kernel

theorem localCovered74 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559104071 x) (upper : packedSubset x 34976319824895)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan74 localIndex74 localIndexSound74
    localCoverage74 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows74 kept (equal rfl ▸ correct) noClique

private def localKeys75 : List Nat := [17901559108119, 17901559108127, 17901559108151, 17901559116311, 17901559370263, 17901559370295, 17901575885335, 17901575885367, 17903706591767, 17903706591799, 17905854075415, 17905854075447, 17918738977303, 17918738977335, 17920886460951, 20100582363671, 22299605619223, 22299605619255, 26697652130327, 31095698641431]

private def localRows75 : List LiftReceipt := [liftRows48[6]'(by decide), liftRows48[25]'(by decide), liftRows48[18]'(by decide), liftRows48[17]'(by decide), liftRows48[16]'(by decide), liftRows48[24]'(by decide), liftRows48[15]'(by decide), liftRows48[23]'(by decide), liftRows48[13]'(by decide), liftRows48[22]'(by decide), liftRows48[12]'(by decide), liftRows48[21]'(by decide), liftRows48[11]'(by decide), liftRows48[20]'(by decide), liftRows48[14]'(by decide), liftRows48[10]'(by decide), liftRows48[8]'(by decide), liftRows48[19]'(by decide), liftRows48[7]'(by decide), liftRows48[9]'(by decide)]

private theorem alignedRows75 :
    localRows75.map (fun row => row.record.core) = localKeys75 := by rfl

private def localPlan75 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[15]'(by decide), batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide),
  batch1[32]'(by decide), batch1[58]'(by decide), batch3[9]'(by decide), batch3[27]'(by decide), batch3[28]'(by decide), batch3[36]'(by decide),
  batch3[54]'(by decide), batch7[28]'(by decide), batch8[18]'(by decide), batch8[21]'(by decide), batch9[15]'(by decide), batch9[16]'(by decide),
  batch9[21]'(by decide), batch9[26]'(by decide), batch9[60]'(by decide), batch16[6]'(by decide), batch17[3]'(by decide), batch17[56]'(by decide),
  batch17[60]'(by decide), batch18[23]'(by decide), batch18[27]'(by decide), batch18[51]'(by decide), batch19[18]'(by decide), batch19[38]'(by decide),
  batch19[55]'(by decide), batch19[58]'(by decide), batch21[29]'(by decide), batch21[45]'(by decide), batch21[49]'(by decide), batch21[50]'(by decide),
  batch21[54]'(by decide), batch22[2]'(by decide), batch22[23]'(by decide), batch27[34]'(by decide), batch27[58]'(by decide), batch30[35]'(by decide),
  batch30[36]'(by decide), batch30[41]'(by decide), batch33[40]'(by decide), batch33[41]'(by decide), batch33[46]'(by decide), batch33[52]'(by decide),
  batch34[20]'(by decide), batch34[32]'(by decide), batch35[5]'(by decide), batch35[19]'(by decide), batch35[21]'(by decide), batch36[43]'(by decide),
  batch36[48]'(by decide), batch37[6]'(by decide), batch37[10]'(by decide), batch37[48]'(by decide), batch38[2]'(by decide), batch38[60]'(by decide),
  batch38[61]'(by decide), batch38[63]'(by decide), batch39[9]'(by decide), batch39[28]'(by decide), batch41[54]'(by decide), batch42[14]'(by decide),
  batch46[3]'(by decide), batch46[5]'(by decide), batch46[12]'(by decide), batch47[49]'(by decide), batch56[22]'(by decide), batch56[23]'(by decide),
  batch56[26]'(by decide), batch56[27]'(by decide), batch56[31]'(by decide), batch56[42]'(by decide), batch56[44]'(by decide), batch58[38]'(by decide),
  batch58[46]'(by decide), batch62[9]'(by decide), batch62[10]'(by decide), batch62[23]'(by decide), batch63[38]'(by decide), batch63[39]'(by decide),
  batch79[11]'(by decide), batch81[23]'(by decide), batch82[30]'(by decide), batch82[31]'(by decide), batch82[51]'(by decide), batch82[58]'(by decide),
  batch85[29]'(by decide), batch86[56]'(by decide), batch88[22]'(by decide), batch93[41]'(by decide), batch93[52]'(by decide), batch97[57]'(by decide)
]
  ears := #[]
  accepted := localKeys75.contains
  exactCore := true

private def localIndex75 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559501335, 3, [0, 3, 5, 9], 21⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩,
  ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨17901558985271, 3, [0, 4, 9], 15⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩, ⟨17901559501343, 3, [1, 3, 5, 9], 24⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559509527, 3, [0, 3, 5, 9], 24⟩,
  ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901576278551, 2, [0, 4, 5, 8, 9], 25⟩, ⟨17901592658463, 3, [1, 5, 9], 25⟩, ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901626212895, 2, [0, 1, 6, 8, 9], 23⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩,
  ⟨17901626216983, 3, [6, 8, 9], 15⟩, ⟨17901626610199, 3, [0, 8, 9], 30⟩, ⟨17901642990103, 2, [0, 4, 6, 8, 9], 23⟩, ⟨17903706984983, 3, [0, 5, 7, 9], 31⟩, ⟨17903773696535, 3, [0, 8, 9], 26⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩,
  ⟨17905854206487, 2, [0, 4, 5, 7, 9], 21⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17905870721559, 2, [0, 1, 5, 6, 9], 21⟩, ⟨17905921053207, 3, [0, 6, 9], 35⟩, ⟨17908001427991, 3, [0, 7, 9], 23⟩, ⟨17910148915743, 3, [0, 1, 2, 9], 22⟩,
  ⟨17910149038623, 3, [0, 1, 9], 24⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨17918738846239, 3, [1, 7, 9], 15⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨17918755619359, 2, [0, 1, 4, 7, 9], 19⟩, ⟨17918755619383, 3, [0, 4, 7], 26⟩,
  ⟨17918755623447, 2, [0, 1, 5, 6, 7], 19⟩, ⟨17918806082071, 2, [0, 6, 7, 8, 9], 19⟩, ⟨17923033813527, 3, [0, 7, 9], 17⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨19001070731807, 3, [1, 5, 9], 19⟩,
  ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨19001070735895, 3, [0, 5, 9], 19⟩, ⟨20100582359583, 3, [1, 4, 8], 21⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20100582367767, 3, [0, 4, 8, 9], 17⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩,
  ⟨20100599136791, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100649468439, 3, [6, 8, 9], 21⟩, ⟨20102729716247, 3, [0, 4, 6], 24⟩, ⟨20104877199895, 3, [7, 8, 9], 17⟩, ⟨19829999419927, 3, [0, 2, 6, 7], 18⟩, ⟨22299605488159, 3, [1, 4, 9], 17⟩,
  ⟨22299605496343, 3, [0, 4, 7, 8], 20⟩, ⟨22299622261303, 3, [1, 4, 8], 21⟩, ⟨22299622265367, 3, [4, 8, 9], 16⟩, ⟨22303900455447, 2, [0, 5, 7, 8, 9], 15⟩, ⟨22318932836887, 3, [0, 1, 5, 7], 21⟩, ⟨26697651999263, 3, [1, 6, 8], 15⟩,
  ⟨26697651999287, 3, [0, 8, 9], 24⟩, ⟨26697652003359, 2, [0, 1, 2, 8, 9], 14⟩, ⟨26697652261399, 3, [4, 8, 9], 15⟩, ⟨26697668776471, 3, [0, 6, 8], 15⟩, ⟨17901559116319, 3, [1, 4, 9], 15⟩, ⟨17901559370271, 3, [1, 4, 5, 9], 32⟩,
  ⟨17901575885343, 3, [1, 4, 9], 15⟩, ⟨17901575893527, 3, [0, 4, 9], 24⟩, ⟨17901576147479, 3, [1, 4, 5, 9], 37⟩, ⟨17901626225175, 3, [0, 6, 8, 9], 31⟩, ⟨17903706468895, 3, [1, 4, 9], 24⟩, ⟨17903706468919, 3, [0, 4, 9], 24⟩,
  ⟨17903706591775, 3, [1, 4, 9], 19⟩, ⟨17903706599959, 3, [0, 4, 9], 24⟩, ⟨17903706853911, 3, [0, 4, 5, 9], 20⟩, ⟨17903723246103, 3, [0, 4, 9], 28⟩, ⟨17903723368983, 3, [4, 8, 9], 23⟩, ⟨17905854075423, 3, [0, 1, 9], 33⟩,
  ⟨17905854468631, 2, [0, 3, 5, 7, 9], 22⟩, ⟨17918738854431, 2, [0, 1, 4, 7, 9], 20⟩, ⟨17918738854455, 3, [0, 4, 7, 9], 31⟩, ⟨17918738985495, 3, [0, 4, 7, 9], 22⟩, ⟨17920886329887, 3, [0, 1, 9], 24⟩, ⟨17920886329911, 3, [0, 1, 7, 9], 27⟩,
  ⟨20117762232855, 3, [4, 7, 9], 17⟩, ⟨22299605881367, 3, [0, 5, 7, 8], 23⟩, ⟨22301753098807, 3, [0, 4, 5, 7], 23⟩, ⟨22301753102871, 3, [0, 5, 8, 9], 23⟩, ⟨22316785357367, 3, [0, 7, 9], 23⟩, ⟨22316785488407, 3, [4, 5, 7, 9], 27⟩,
  ⟨26697652138519, 3, [4, 8, 9], 17⟩, ⟨26714831999511, 3, [4, 8, 9], 17⟩, ⟨28896675385879, 3, [4, 6, 8], 17⟩, ⟨17903723368983, 3, [1, 4, 9], 28⟩, ⟨17905854079511, 2, [0, 1, 3, 4, 7], 23⟩, ⟨26697668907543, 3, [5, 8, 9], 25⟩
]

private theorem localIndexSound75 : checkSeedIndex localPlan75 localIndex75 = true :=
  index_of_summary_map localPlan75 (by decide +kernel)

private def localTags75 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 4501774342829451110916903403847890209171429301973811233, 4118643150060188369397881846737706417252899493870501930, 3927078284404074068174834794852165924552909679278882863,
  395958595293683207445786762070578966083731199242294460458, 4118643150060188369397556847851211905029992684454613044, 4501768496800599000376152050363266896477253833622618159, 3735507572652208823696229782210802156738966022296047621,
  394432065693645442075545353586439285574042087284040859688, 4118643150060188369397556847851211903877053527262564367, 393761588665008684174474260020978374855924057337092833327, 1825843856685799493867724302239093601293240945786552344,
  4118643150060188369397556847851211903877053527262560280, 3256601254609071574941418634548947303198113963760812079, 2394559359065967588039925940839615213177671927287844938, 400939214570574073456048811366261856414518750296003248154,
  2490341882815573043490468095271389312363436779261268022, 1251150721308296901978697418533863972804503143584108611, 3927078284404074068174510350563953649944489787382759442, 3831295942943567556969753608689206195844658884671897642,
  3256601345930628267216940429454527607181364565419622441, 3741501282412860138180319407109533242443143645047029799, 3256601254609073956959526169045977683577587424545013800, 400274722481461602238553184933600606220480708258684207143,
  3831295851486814617343983044943342566659888704789418015, 394719414453653549221468457555393018481518821159283064873, 3256601254607680139049144342970379948131922388506972253, 395485673916255699556178162534446293478582185650448498727,
  392516440421556530317851089458258793069506319417022550047, 3256601254607680139049144342970379946981252662242316303, 399987379567549248077444845728989150173334722368265256999, 392420650682223832615812491648138990096456068629559906335,
  2969248110027757063383897408405693854028138556829470730, 396539285062001640309819176893251523204671722365252599840, 396251928994442154489769124685231012168512964525822578729, 395006755907112401416276479534745698620613053080986849320,
  4022860717232131899340382847367440085295850725934239760, 393857476324817291485253199313334588892637383175513964587, 2298771080232771924530749155898280975925428917445857295, 398448903470638153652118734712230531954920998016722272281,
  2400512146513177944807094326199207294719813470823714877, 394336258323966602171437194139532205436088571896159731738, 1163300067596411408400
]

private theorem localCoverage75 :
    indexedCliqueCoverage localPlan75 localIndex75 17901559108103 34976319828543 localTags75 = true := by decide +kernel

theorem localCovered75 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559108103 x) (upper : packedSubset x 34976319828543)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan75 localIndex75 localIndexSound75
    localCoverage75 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows75 kept (equal rfl ▸ correct) noClique

private def localKeys76 : List Nat := [17901559108375, 17901559108383, 17901559108407, 17903706592023, 20100582363927, 22299605619479]

private def localRows76 : List LiftReceipt := [liftRows48[26]'(by decide), liftRows48[31]'(by decide), liftRows48[30]'(by decide), liftRows48[29]'(by decide), liftRows48[28]'(by decide), liftRows48[27]'(by decide)]

private theorem alignedRows76 :
    localRows76.map (fun row => row.record.core) = localKeys76 := by rfl

private def localPlan76 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch1[31]'(by decide), batch2[51]'(by decide), batch3[3]'(by decide), batch3[7]'(by decide),
  batch3[28]'(by decide), batch3[54]'(by decide), batch6[61]'(by decide), batch8[21]'(by decide), batch9[5]'(by decide), batch9[15]'(by decide),
  batch9[16]'(by decide), batch9[18]'(by decide), batch15[20]'(by decide), batch15[35]'(by decide), batch17[43]'(by decide), batch19[55]'(by decide),
  batch19[58]'(by decide), batch21[38]'(by decide), batch27[34]'(by decide), batch27[36]'(by decide), batch27[58]'(by decide), batch30[35]'(by decide),
  batch30[36]'(by decide), batch30[39]'(by decide), batch33[40]'(by decide), batch33[41]'(by decide), batch35[3]'(by decide), batch36[43]'(by decide),
  batch38[61]'(by decide), batch38[62]'(by decide), batch40[60]'(by decide), batch41[52]'(by decide), batch42[2]'(by decide), batch46[2]'(by decide),
  batch46[4]'(by decide), batch56[21]'(by decide), batch56[30]'(by decide), batch80[58]'(by decide), batch82[29]'(by decide), batch85[24]'(by decide)
]
  ears := #[]
  accepted := localKeys76.contains
  exactCore := true

private def localIndex76 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨17901559112471, 3, [0, 3, 4, 9], 24⟩, ⟨17901559239447, 3, [0, 4, 5, 9], 20⟩, ⟨17901559243543, 3, [0, 1, 4, 9], 37⟩,
  ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901575758615, 2, [0, 1, 4, 6, 9], 25⟩, ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901626090263, 2, [0, 1, 3, 4, 9], 23⟩, ⟨17901626212895, 2, [0, 1, 6, 8, 9], 23⟩,
  ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706465047, 3, [0, 4, 5, 6], 28⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17910149038623, 3, [0, 1, 9], 24⟩,
  ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451314791191, 3, [0, 4, 6], 19⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨19001070731807, 3, [1, 5, 9], 19⟩,
  ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨20100582359583, 3, [1, 4, 8], 21⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20102729712407, 2, [0, 1, 6, 7, 9], 16⟩, ⟨22299605488159, 3, [1, 4, 9], 17⟩,
  ⟨26697651999287, 3, [0, 8, 9], 24⟩, ⟨26697651999511, 3, [0, 6, 8], 15⟩, ⟨31095698506519, 3, [0, 5, 8], 24⟩, ⟨17901559112503, 3, [0, 4, 5, 9], 32⟩, ⟨17901559239455, 3, [1, 4, 5, 9], 32⟩, ⟨17901575881503, 3, [1, 8, 9], 32⟩,
  ⟨17901575885591, 3, [0, 4, 8, 9], 31⟩, ⟨17903706460959, 3, [1, 4, 9], 28⟩, ⟨17903706723095, 3, [0, 4, 7, 9], 33⟩, ⟨22299605488439, 3, [0, 3, 4, 7], 21⟩, ⟨22301752967959, 3, [5, 7, 9], 19⟩, ⟨26697652126487, 3, [0, 5, 8], 23⟩
]

private theorem localIndexSound76 : checkSeedIndex localPlan76 localIndex76 = true :=
  index_of_summary_map localPlan76 (by decide +kernel)

private def localTags76 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395383918234936616397999829445304556924324398268231581729, 3160818912790354558639536120443603868863617909329166378, 394432062770575266198793394585235982987135225963869569058,
  2969248110027757063383908980697062020408718943100997651, 392995364277107778604417397485835960713357555662447509536, 1251146248826947482944549246073832124510885716866301970, 3927078284404074068174510350563953649944489787382759442,
  393665801846404571193666729712066284378847013291552342058, 3256601254607680139049144342970379948130796578793918476, 395485625686567850914589312344514872227739745046472425511, 3160818821779622307883271846162057882137265992555626500,
  394432059847527386303686960378743006298415897536381780002, 2298771080232761355293765084440806459358763411083169811, 92166058563733675618200434966020669048234895343641
]

private theorem localCoverage76 :
    indexedCliqueCoverage localPlan76 localIndex76 17901559108359 34976319828799 localTags76 = true := by decide +kernel

theorem localCovered76 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559108359 x) (upper : packedSubset x 34976319828799)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan76 localIndex76 localIndexSound76
    localCoverage76 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows76 kept (equal rfl ▸ correct) noClique

private def localKeys77 : List Nat := [17901559108239, 17901559108247, 17901559108495, 17901559108503]

private def localRows77 : List LiftReceipt := [liftRows49[1]'(by decide), liftRows49[0]'(by decide), liftRows49[3]'(by decide), liftRows49[2]'(by decide)]

private theorem alignedRows77 :
    localRows77.map (fun row => row.record.core) = localKeys77 := by rfl

private def localPlan77 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[9]'(by decide), batch0[26]'(by decide), batch0[30]'(by decide), batch0[32]'(by decide), batch0[57]'(by decide), batch1[7]'(by decide),
  batch1[27]'(by decide), batch1[44]'(by decide), batch1[45]'(by decide), batch1[46]'(by decide), batch1[49]'(by decide), batch1[50]'(by decide),
  batch2[50]'(by decide), batch2[58]'(by decide), batch2[60]'(by decide), batch3[2]'(by decide), batch3[19]'(by decide), batch3[28]'(by decide),
  batch3[29]'(by decide), batch3[30]'(by decide), batch6[48]'(by decide), batch6[50]'(by decide), batch6[57]'(by decide), batch7[56]'(by decide),
  batch8[2]'(by decide), batch8[19]'(by decide), batch9[17]'(by decide), batch15[16]'(by decide), batch15[21]'(by decide), batch15[22]'(by decide),
  batch15[31]'(by decide), batch15[32]'(by decide), batch15[54]'(by decide), batch17[41]'(by decide), batch17[42]'(by decide), batch19[36]'(by decide),
  batch19[58]'(by decide), batch21[32]'(by decide), batch21[38]'(by decide), batch27[30]'(by decide), batch27[35]'(by decide), batch27[56]'(by decide),
  batch30[37]'(by decide), batch30[39]'(by decide), batch30[41]'(by decide), batch33[31]'(by decide), batch33[42]'(by decide), batch33[43]'(by decide),
  batch36[48]'(by decide), batch38[56]'(by decide), batch41[46]'(by decide), batch41[47]'(by decide), batch41[48]'(by decide), batch41[55]'(by decide),
  batch62[19]'(by decide), batch80[59]'(by decide), batch81[6]'(by decide), batch81[10]'(by decide), batch85[19]'(by decide), batch85[26]'(by decide),
  batch90[1]'(by decide)
]
  ears := #[]
  accepted := localKeys77.contains
  exactCore := true

private def localIndex77 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626081935, 2, [0, 1, 3, 5, 6], 22⟩, ⟨17918738842255, 3, [1, 2, 3, 9], 25⟩, ⟨18451314786959, 3, [2, 3, 8], 28⟩,
  ⟨26697651995279, 2, [1, 2, 3, 8, 9], 13⟩, ⟨17901558981279, 3, [1, 4, 9], 33⟩, ⟨17901558981295, 2, [1, 3, 4, 5, 6], 28⟩, ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981519, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩,
  ⟨17901559112335, 3, [1, 4, 9], 33⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559497375, 2, [0, 1, 2, 3, 9], 26⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901559501455, 2, [0, 1, 3, 5, 9], 26⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901592527519, 2, [0, 1, 2, 3, 9], 24⟩,
  ⟨17901592531599, 3, [1, 3, 8, 9], 36⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17903706456735, 3, [3, 7, 9], 26⟩, ⟨17903706456975, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩,
  ⟨17903706460815, 2, [1, 3, 7, 9], 22⟩, ⟨17903706460823, 3, [0, 7, 9], 23⟩, ⟨17903706587799, 3, [3, 4, 5, 9], 29⟩, ⟨17905853944463, 3, [3, 5, 9], 23⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17910148911759, 3, [1, 3, 6, 9], 35⟩,
  ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨17918738850455, 2, [3, 4, 5, 6, 7], 19⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451314791063, 3, [0, 4, 9], 19⟩, ⟨18451314918039, 2, [0, 2, 3, 4, 5], 18⟩,
  ⟨19001070731919, 2, [1, 2, 3, 5, 9], 17⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070735895, 3, [0, 5, 9], 19⟩, ⟨20100582232719, 3, [3, 8, 9], 17⟩, ⟨20100582359695, 3, [3, 8, 9], 26⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩,
  ⟨22299605496343, 3, [0, 4, 7, 8], 20⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨17901559108255, 3, [1, 4, 5, 9], 24⟩, ⟨17901559108271, 3, [3, 4, 5, 9], 25⟩, ⟨17901559108279, 3, [0, 4, 5, 9], 25⟩, ⟨17901559116439, 3, [0, 4, 9], 15⟩,
  ⟨17918738977431, 3, [3, 4, 5, 9], 17⟩, ⟨22299605488271, 3, [1, 3, 7], 23⟩, ⟨22299605615511, 3, [0, 3, 5, 9], 27⟩, ⟨22299605619351, 3, [3, 4, 5, 9], 17⟩, ⟨26697652007575, 2, [0, 3, 4, 8, 9], 15⟩, ⟨26697652130455, 2, [3, 4, 5, 8, 9], 15⟩,
  ⟨17901575754383, 2, [3, 6, 8, 9], 27⟩
]

private theorem localIndexSound77 : checkSeedIndex localPlan77 localIndex77 = true :=
  index_of_summary_map localPlan77 (by decide +kernel)

private def localTags77 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 396826633821920543794373039775581537041732314574392197152, 395294104666005470961835241518819455068859058416960147500, 3065036388862362857052744223633707966048514522094309402,
  396539276292747905688218346091228451786764390445793542177, 1724076574675174061872551595517084755934922275750744105, 1245159934552321213176554585070492407545456084926332947, 3927078284404074068174510350563953649944489787382759442,
  395198322233177402241436319954438568801517329577576955946, 397203724536253726098550194023255324887667105373967880195, 2490341791983227017628437837893593291555672825846829080, 478972085685111491739883851058636010601027308083154994,
  3831295851486814617343983044943342565509482891107762189, 395581450502965700594410403101329906712600040781478756393, 1724076483106915354918522402906379254898723374660980765, 4022860717232131899340382847367440085295850725666455571,
  392612228700413437196793136402203379601938390372618010667, 397203725997777665876068670142822806991186496804406169624, 2394559359065967566777140795203136731332758632893255683, 114088629063177924725670704273425296229312547979290
]

private theorem localCoverage77 :
    indexedCliqueCoverage localPlan77 localIndex77 17901559108231 34976319828927 localTags77 = true := by decide +kernel

theorem localCovered77 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559108231 x) (upper : packedSubset x 34976319828927)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan77 localIndex77 localIndexSound77
    localCoverage77 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows77 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys78 : List Nat := [17901559108311]

private def localRows78 : List LiftReceipt := [liftRows49[4]'(by decide)]

private theorem alignedRows78 :
    localRows78.map (fun row => row.record.core) = localKeys78 := by rfl

private def localPlan78 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[46]'(by decide), batch1[47]'(by decide), batch2[58]'(by decide), batch2[59]'(by decide), batch3[28]'(by decide), batch3[30]'(by decide),
  batch6[48]'(by decide), batch6[57]'(by decide), batch8[19]'(by decide), batch8[60]'(by decide), batch8[61]'(by decide), batch15[18]'(by decide),
  batch17[42]'(by decide), batch19[29]'(by decide), batch21[24]'(by decide), batch27[29]'(by decide), batch30[41]'(by decide), batch33[43]'(by decide),
  batch36[38]'(by decide), batch38[55]'(by decide), batch41[48]'(by decide)
]
  ears := #[]
  accepted := localKeys78.contains
  exactCore := true

private def localIndex78 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981335, 3, [1, 4, 9], 33⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩, ⟨17903706456791, 2, [0, 2, 3, 7, 9], 22⟩,
  ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17910148907735, 3, [0, 2, 3, 9], 29⟩, ⟨17918738842199, 3, [0, 2, 3, 9], 25⟩, ⟨18451314786903, 3, [2, 3, 8], 28⟩, ⟨19001070735895, 3, [0, 5, 9], 19⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩,
  ⟨22299605484247, 3, [0, 2, 3, 9], 25⟩, ⟨26697651995223, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17901559108279, 3, [0, 4, 5, 9], 25⟩
]

private theorem localIndexSound78 : checkSeedIndex localPlan78 localIndex78 = true :=
  index_of_summary_map localPlan78 (by decide +kernel)

private def localTags78 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377401466887, 394138765607981691647083646433282359412210595441313513498, 392803759950929762218140555533787523620940108224940544018, 392899542383757821729522983285988706279986811386502123523,
  5625290208779343693139014717444
]

private theorem localCoverage78 :
    indexedCliqueCoverage localPlan78 localIndex78 17901559108167 34976319828991 localTags78 = true := by decide +kernel

theorem localCovered78 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559108167 x) (upper : packedSubset x 34976319828991)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan78 localIndex78 localIndexSound78
    localCoverage78 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows78 kept (equal rfl ▸ correct) noClique

private def localKeys79 : List Nat := [17901559106063, 17901559106071, 17901559106103, 17901559106319, 17901559106327, 17901559114263, 17901559368215, 17901559368247, 17901559368471, 17901559376407, 17901592660503, 17901592660759, 17901592922647, 17901592922903, 17905854073367, 17905854073623, 17910149040663, 17910149040919, 22299605617175, 22299605617431]

private def localRows79 : List LiftReceipt := [liftRows49[16]'(by decide), liftRows49[5]'(by decide), liftRows49[14]'(by decide), liftRows49[24]'(by decide), liftRows49[17]'(by decide), liftRows49[12]'(by decide), liftRows49[10]'(by decide), liftRows49[15]'(by decide), liftRows49[22]'(by decide), liftRows49[13]'(by decide), liftRows49[9]'(by decide), liftRows49[21]'(by decide), liftRows49[11]'(by decide), liftRows49[23]'(by decide), liftRows49[8]'(by decide), liftRows49[20]'(by decide), liftRows49[7]'(by decide), liftRows49[19]'(by decide), liftRows49[6]'(by decide), liftRows49[18]'(by decide)]

private theorem alignedRows79 :
    localRows79.map (fun row => row.record.core) = localKeys79 := by rfl

private def localPlan79 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[0]'(by decide), batch0[1]'(by decide), batch0[11]'(by decide), batch0[30]'(by decide), batch0[34]'(by decide), batch0[50]'(by decide),
  batch0[51]'(by decide), batch1[0]'(by decide), batch1[8]'(by decide), batch1[14]'(by decide), batch1[28]'(by decide), batch1[32]'(by decide),
  batch1[33]'(by decide), batch1[51]'(by decide), batch1[52]'(by decide), batch1[55]'(by decide), batch1[56]'(by decide), batch2[52]'(by decide),
  batch2[61]'(by decide), batch3[22]'(by decide), batch3[23]'(by decide), batch3[25]'(by decide), batch3[35]'(by decide), batch3[51]'(by decide),
  batch6[54]'(by decide), batch6[55]'(by decide), batch6[63]'(by decide), batch7[16]'(by decide), batch7[17]'(by decide), batch7[63]'(by decide),
  batch8[20]'(by decide), batch8[63]'(by decide), batch9[1]'(by decide), batch9[18]'(by decide), batch9[19]'(by decide), batch9[20]'(by decide),
  batch15[20]'(by decide), batch15[27]'(by decide), batch15[28]'(by decide), batch15[55]'(by decide), batch15[56]'(by decide), batch17[56]'(by decide),
  batch17[58]'(by decide), batch17[59]'(by decide), batch18[38]'(by decide), batch18[39]'(by decide), batch19[33]'(by decide), batch19[57]'(by decide),
  batch20[0]'(by decide), batch21[12]'(by decide), batch21[13]'(by decide), batch21[25]'(by decide), batch21[27]'(by decide), batch21[38]'(by decide),
  batch21[39]'(by decide), batch21[40]'(by decide), batch22[22]'(by decide), batch22[29]'(by decide), batch27[31]'(by decide), batch27[40]'(by decide),
  batch27[57]'(by decide), batch28[38]'(by decide), batch28[42]'(by decide), batch29[37]'(by decide), batch29[47]'(by decide), batch29[62]'(by decide),
  batch30[36]'(by decide), batch30[39]'(by decide), batch30[40]'(by decide), batch33[29]'(by decide), batch33[41]'(by decide), batch33[44]'(by decide),
  batch33[45]'(by decide), batch36[54]'(by decide), batch36[55]'(by decide), batch37[46]'(by decide), batch37[47]'(by decide), batch37[60]'(by decide),
  batch39[5]'(by decide), batch39[8]'(by decide), batch39[34]'(by decide), batch40[60]'(by decide), batch41[39]'(by decide), batch41[40]'(by decide),
  batch47[4]'(by decide), batch58[26]'(by decide), batch59[63]'(by decide), batch60[1]'(by decide), batch60[4]'(by decide), batch60[7]'(by decide),
  batch60[11]'(by decide), batch60[32]'(by decide), batch60[36]'(by decide), batch62[22]'(by decide), batch62[31]'(by decide), batch72[29]'(by decide),
  batch81[7]'(by decide), batch81[9]'(by decide), batch81[15]'(by decide), batch81[22]'(by decide), batch81[56]'(by decide), batch81[59]'(by decide),
  batch82[57]'(by decide), batch85[17]'(by decide), batch85[24]'(by decide), batch85[25]'(by decide), batch99[6]'(by decide)
]
  ears := #[]
  accepted := localKeys79.contains
  exactCore := true

private def localIndex79 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975007, 3, [1, 4, 9], 26⟩, ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901559237135, 3, [1, 4, 9], 24⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853942287, 3, [3, 7, 9], 24⟩,
  ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨18451314788879, 3, [1, 4, 8], 24⟩, ⟨19001070602767, 3, [2, 3, 8], 21⟩, ⟨26697651997199, 3, [6, 7, 8], 15⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩,
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983199, 2, [0, 1, 2, 4, 9], 28⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983439, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559114255, 3, [0, 1, 4, 9], 33⟩,
  ⟨17901559237151, 3, [1, 4, 9], 28⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559507479, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩,
  ⟨17901575752463, 2, [1, 4, 6, 8, 9], 25⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575760407, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901575883279, 2, [1, 4, 6, 9], 25⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901592529679, 3, [3, 8, 9], 28⟩,
  ⟨17901592660495, 3, [5, 8, 9], 29⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901626084111, 3, [0, 1, 3], 25⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626214927, 3, [4, 8, 9], 32⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩,
  ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706458895, 2, [0, 1, 6, 7, 9], 22⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706589711, 2, [0, 1, 6, 7, 9], 22⟩, ⟨17903706589719, 3, [0, 4, 7, 9], 36⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩,
  ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17905887496727, 3, [0, 3, 9], 23⟩, ⟨17910148909839, 3, [0, 3, 6], 22⟩, ⟨17910149040655, 3, [7, 8, 9], 21⟩,
  ⟨17910149177879, 3, [0, 4, 9], 24⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17914443876887, 3, [3, 6, 7, 9], 21⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨17918738844431, 2, [0, 1, 3, 7, 9], 19⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩,
  ⟨17918738975247, 2, [1, 3, 4, 7, 9], 19⟩, ⟨17918738975255, 3, [0, 3, 7, 9], 15⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩, ⟨17927328907799, 3, [5, 6, 7, 9], 23⟩, ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩, ⟨18451314797079, 3, [0, 2, 4], 19⟩,
  ⟨18451314919959, 3, [4, 7, 8], 18⟩, ⟨18451348343319, 3, [6, 7, 8], 20⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18455609885207, 3, [7, 8, 9], 21⟩, ⟨18459904723479, 3, [4, 6, 7], 21⟩, ⟨18468494658071, 3, [0, 7, 8], 28⟩,
  ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩, ⟨20100582230799, 3, [1, 4, 8, 9], 26⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20100582361615, 3, [4, 8, 9], 21⟩,
  ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨22299605617167, 3, [8, 9], 15⟩, ⟨22299605623319, 3, [4, 5, 7, 8], 16⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900453399, 3, [3, 5, 9], 19⟩, ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩,
  ⟨26697652128279, 3, [0, 7, 8], 14⟩, ⟨26697652257559, 3, [5, 8, 9], 16⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨31095698506519, 3, [0, 5, 8], 24⟩, ⟨17901559106335, 3, [1, 4, 6, 7], 44⟩, ⟨17901559106359, 3, [0, 4, 5, 9], 20⟩,
  ⟨17901592660535, 3, [0, 5, 8, 9], 32⟩, ⟨17905853942327, 3, [0, 3, 7, 9], 45⟩, ⟨17910149038903, 3, [0, 1, 3, 9], 36⟩, ⟨17910149040695, 3, [0, 6, 7, 9], 36⟩, ⟨17910149046807, 3, [0, 4, 7, 9], 21⟩, ⟨17910149171991, 3, [0, 4, 7, 9], 36⟩,
  ⟨17910149302807, 3, [0, 4, 7, 9], 36⟩, ⟨17910182464279, 3, [0, 3, 6, 9], 22⟩, ⟨17910182595095, 3, [0, 6, 7, 9], 36⟩, ⟨17918738983447, 2, [0, 3, 4, 7, 9], 20⟩, ⟨17918739237399, 3, [0, 5, 7, 9], 21⟩, ⟨18451314919959, 3, [0, 4, 7, 8], 37⟩,
  ⟨22299605617207, 3, [0, 3, 7, 8], 27⟩, ⟨22299605617167, 3, [7, 8], 25⟩, ⟨22299605748503, 3, [0, 4, 5, 7], 27⟩, ⟨22299605879319, 3, [0, 4, 5, 7], 20⟩, ⟨22299639040791, 3, [0, 3, 9], 25⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩,
  ⟨22316785486359, 3, [3, 7, 8, 9], 17⟩, ⟨26697651997463, 3, [0, 8, 9], 15⟩, ⟨26697652126487, 3, [0, 5, 8], 23⟩, ⟨26697652128279, 3, [0, 3, 8, 9], 21⟩, ⟨20100616178183, 3, [3, 8, 9], 23⟩
]

private theorem localIndexSound79 : checkSeedIndex localPlan79 localIndex79 = true :=
  index_of_summary_map localPlan79 (by decide +kernel)

private def localTags79 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501768588947280202414465520129100759304632281252036640, 398838056142791911446877611254440991879589607457589563497, 398838056142234378184798529718300087051710755207257395265,
  399604214669053187491914846467518676684323842095146668096, 3256601254607680139049469658776842617483176900768829512, 392995400815964480004078830497711610526974664876459819047, 3065036388862362857052744228591512992100285402726600796,
  398838056142725026225426327074690974947547510314832625697, 3735507572652208823695905105168177704353912863271555167, 400945142512961756010385415557757501409077935915074650152, 3065036388862362857052744223633708113625000309252689963,
  398838056142167507595463061496152581990731301277183115297, 2394559359067362745816988794752918426049126624900485179, 402375929140135844260759761704215271274161318223050375194, 394432064231519372649765469543820951170725167465897660515,
  3831295851486814617343983044943342565509482891107762189, 400466354576349141359541756887011152836818963450978500649, 3160818821779622307883271846162133459604897541602086952, 397880237660027297051804962068329861380049083366197624866,
  1245159934552322914619543842501177212167740431464337459, 3927078284404074068174510350563953649944489787382759442, 396060310053136245415497468254734577364895422381434798122, 393953150606524185128019618545258632106304358388445614114,
  383128271127729396412884145986146785615249689605902337, 3256601254607680139049144342970379946981235082668605486, 398742275171018081225232749675384525474609438082615214119, 399221187333508106729285381791548370707982514580943605855,
  402280148168831726207112365015018376950185164710564859971, 3160818821779622329192783786325028232450673974492794955, 398167582035485891395046791848178931667591080649393897506, 2969248110027757063384222169610183166048360065125781511,
  399221218026536640606548215819412750874193367576157945888, 3256601254607680139049467202701386676084818284164091971, 392995402277443828159368116499587060796836097362017910823, 2394559359065967566777466185282299311786906595745206361,
  400370491760618830785080732741498920016325076384128892954, 400268736079231438663918879630888949502882059561246855193, 478910794184602641147183566910762737743570626250215482, 3831295851486814617343983044943342565509482891107762189,
  392803816950474850231514598976236387584952090462379442217, 395102539799634335933807530649554279298652442922156298277, 77071649960594970513432
]

private theorem localCoverage79 :
    indexedCliqueCoverage localPlan79 localIndex79 17901559106055 34976319826751 localTags79 = true := by decide +kernel

theorem localCovered79 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559106055 x) (upper : packedSubset x 34976319826751)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan79 localIndex79 localIndexSound79
    localCoverage79 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows79 kept (equal rfl ▸ correct) noClique

private def localKeys80 : List Nat := [17901559106199, 17901559106455]

private def localRows80 : List LiftReceipt := [liftRows49[25]'(by decide), liftRows49[26]'(by decide)]

private theorem alignedRows80 :
    localRows80.map (fun row => row.record.core) = localKeys80 := by rfl

private def localPlan80 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[26]'(by decide), batch1[35]'(by decide), batch1[50]'(by decide), batch1[54]'(by decide),
  batch2[47]'(by decide), batch2[60]'(by decide), batch3[18]'(by decide), batch3[23]'(by decide), batch3[25]'(by decide), batch3[51]'(by decide),
  batch6[50]'(by decide), batch6[53]'(by decide), batch8[19]'(by decide), batch9[17]'(by decide), batch15[22]'(by decide), batch15[26]'(by decide),
  batch21[38]'(by decide), batch22[22]'(by decide), batch27[30]'(by decide), batch27[32]'(by decide), batch30[39]'(by decide), batch30[40]'(by decide),
  batch33[43]'(by decide), batch38[56]'(by decide), batch41[37]'(by decide), batch41[42]'(by decide), batch58[28]'(by decide), batch58[37]'(by decide),
  batch59[53]'(by decide), batch60[3]'(by decide), batch62[18]'(by decide), batch80[56]'(by decide), batch81[8]'(by decide), batch85[25]'(by decide)
]
  ears := #[]
  accepted := localKeys80.contains
  exactCore := true

private def localIndex80 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901558975135, 2, [0, 1, 2, 4, 9], 30⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558983311, 2, [0, 1, 2, 3, 9], 28⟩,
  ⟨17901559106191, 3, [0, 1, 9], 25⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩,
  ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575752343, 3, [3, 6, 8], 26⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩,
  ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩,
  ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨17901559106231, 3, [0, 4, 5, 9], 31⟩, ⟨17901559106447, 3, [0, 1, 6, 7], 33⟩, ⟨17905853942679, 3, [0, 3, 5, 9], 41⟩, ⟨17905854073495, 3, [0, 3, 7], 17⟩,
  ⟨17910148909975, 3, [0, 3, 4, 7], 35⟩, ⟨17910149040791, 3, [3, 6, 7, 9], 35⟩, ⟨17918738975383, 3, [0, 3, 7, 9], 23⟩, ⟨22299605486487, 3, [0, 3, 9], 19⟩, ⟨22299605617303, 3, [3, 5, 8, 9], 17⟩, ⟨26697652128279, 3, [0, 3, 8, 9], 21⟩
]

private theorem localIndexSound80 : checkSeedIndex localPlan80 localIndex80 = true :=
  index_of_summary_map localPlan80 (by decide +kernel)

private def localTags80 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 394623637866852952064951062283904957877227364323661250592, 394527842280398654189373521165111186666145033908401803287, 389148197330825727621600681615942777677990359880372245,
  392612187777743159496378055185721894980631378574594342917, 3065036388862362857052744223633632370134420816694345731, 394432061309185127468613630792343431187095305452941082657, 394815155963789028606833793228043548302011578317515395092,
  4123
]

private theorem localCoverage80 :
    indexedCliqueCoverage localPlan80 localIndex80 17901559106183 34976319826879 localTags80 = true := by decide +kernel

theorem localCovered80 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559106183 x) (upper : packedSubset x 34976319826879)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan80 localIndex80 localIndexSound80
    localCoverage80 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows80 kept (equal rfl ▸ correct) noClique

private def localKeys81 : List Nat := [17901559106135, 17901559106263, 17901559106391]

private def localRows81 : List LiftReceipt := [liftRows49[27]'(by decide), liftRows49[29]'(by decide), liftRows49[28]'(by decide)]

private theorem alignedRows81 :
    localRows81.map (fun row => row.record.core) = localKeys81 := by rfl

private def localPlan81 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[50]'(by decide), batch1[8]'(by decide), batch1[14]'(by decide), batch1[34]'(by decide), batch1[47]'(by decide),
  batch1[53]'(by decide), batch2[46]'(by decide), batch2[52]'(by decide), batch2[59]'(by decide), batch2[62]'(by decide), batch3[23]'(by decide),
  batch3[24]'(by decide), batch3[25]'(by decide), batch3[51]'(by decide), batch6[49]'(by decide), batch6[52]'(by decide), batch6[55]'(by decide),
  batch7[17]'(by decide), batch7[60]'(by decide), batch7[61]'(by decide), batch8[61]'(by decide), batch9[0]'(by decide), batch15[18]'(by decide),
  batch15[23]'(by decide), batch15[24]'(by decide), batch19[29]'(by decide), batch19[31]'(by decide), batch21[24]'(by decide), batch21[26]'(by decide),
  batch27[29]'(by decide), batch30[39]'(by decide), batch30[40]'(by decide), batch33[43]'(by decide), batch33[45]'(by decide), batch36[38]'(by decide),
  batch38[55]'(by decide), batch41[36]'(by decide), batch41[38]'(by decide), batch41[41]'(by decide), batch58[27]'(by decide), batch58[34]'(by decide),
  batch60[2]'(by decide), batch80[55]'(by decide)
]
  ears := #[]
  accepted := localKeys81.contains
  exactCore := true

private def localIndex81 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17905853942287, 3, [3, 7, 9], 24⟩, ⟨18451314788879, 3, [1, 4, 8], 24⟩, ⟨19001070602767, 3, [2, 3, 8], 21⟩, ⟨17901558975071, 2, [0, 1, 4, 5, 6], 30⟩, ⟨17901558981335, 3, [1, 4, 9], 33⟩,
  ⟨17901558983255, 2, [0, 1, 2, 4, 9], 28⟩, ⟨17901559106127, 3, [3, 6, 7], 17⟩, ⟨17901559114255, 3, [0, 1, 4, 9], 33⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901559237191, 3, [0, 3, 5, 9], 44⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩,
  ⟨17901559499351, 3, [0, 3, 5], 27⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩, ⟨17901575750231, 3, [3, 5, 8], 26⟩, ⟨17901575752271, 2, [3, 4, 6, 8], 25⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩,
  ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901592529487, 3, [3, 8, 9], 30⟩, ⟨17901592529495, 3, [0, 3, 5, 6], 26⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩, ⟨17901626083919, 2, [1, 2, 3, 4, 9], 23⟩, ⟨17903706456791, 2, [0, 2, 3, 7, 9], 22⟩,
  ⟨17903706458703, 2, [3, 6, 7, 9], 22⟩, ⟨17903706458711, 2, [0, 3, 7, 9], 22⟩, ⟨17910148907735, 3, [0, 2, 3, 9], 29⟩, ⟨17910148909647, 2, [1, 2, 3, 4, 9], 20⟩, ⟨17918738842199, 3, [0, 2, 3, 9], 25⟩, ⟨17918738844239, 2, [1, 2, 3, 4, 9], 19⟩,
  ⟨18451314786903, 3, [2, 3, 8], 28⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨22299605484247, 3, [0, 2, 3, 9], 25⟩,
  ⟨26697651995223, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17901559106167, 3, [3, 4, 5, 9], 31⟩, ⟨17901559106255, 3, [1, 4, 9], 33⟩, ⟨17901559106383, 3, [1, 4, 5, 9], 42⟩, ⟨17905853942487, 3, [0, 3, 5, 9], 45⟩, ⟨17905854071383, 3, [0, 3, 5, 9], 41⟩,
  ⟨17910149038679, 3, [0, 3, 7, 9], 41⟩, ⟨22299605486167, 3, [0, 3, 7], 17⟩
]

private theorem localIndexSound81 : checkSeedIndex localPlan81 localIndex81 = true :=
  index_of_summary_map localPlan81 (by decide +kernel)

private def localTags81 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 396443479153558224994123710816141981900185684053686485023, 393186891143810529706510040878959960561097900728323674146, 3065036388862362857052744223633632370134420636576321542,
  394432061308471504323999892557899924521007056569545916449, 1245159935487556992208526057242035517550256689639329811, 3927078284404074068174510350563953649944489787382759442, 394719429068826024003719009152386916689237051065445842986,
  4405930526062884770716922719725057765431864374271938581, 3735507572652208823695905100241729135252973076922302469, 394815191040341249174391146607227007842115086423243161640, 103858808937553149207420828486491864438314928377896
]

private theorem localCoverage81 :
    indexedCliqueCoverage localPlan81 localIndex81 17901559106119 34976319826943 localTags81 = true := by decide +kernel

theorem localCovered81 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559106119 x) (upper : packedSubset x 34976319826943)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan81 localIndex81 localIndexSound81
    localCoverage81 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows81 kept (equal rfl ▸ correct) noClique

private def localKeys82 : List Nat := [17901559110167, 17901559110199, 17901559110231, 17901559110295, 17901559110423, 17901559110487, 17901559372311, 17901559372343]

private def localRows82 : List LiftReceipt := [liftRows49[30]'(by decide), liftRows50[0]'(by decide), liftRows50[4]'(by decide), liftRows50[3]'(by decide), liftRows50[2]'(by decide), liftRows50[5]'(by decide), liftRows49[31]'(by decide), liftRows50[1]'(by decide)]

private theorem alignedRows82 :
    localRows82.map (fun row => row.record.core) = localKeys82 := by rfl

private def localPlan82 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[30]'(by decide), batch0[34]'(by decide), batch0[50]'(by decide), batch1[8]'(by decide), batch1[14]'(by decide),
  batch1[34]'(by decide), batch1[46]'(by decide), batch1[52]'(by decide), batch1[53]'(by decide), batch1[55]'(by decide), batch1[56]'(by decide),
  batch1[60]'(by decide), batch2[46]'(by decide), batch2[49]'(by decide), batch2[52]'(by decide), batch2[59]'(by decide), batch2[62]'(by decide),
  batch3[2]'(by decide), batch3[3]'(by decide), batch3[4]'(by decide), batch3[9]'(by decide), batch3[22]'(by decide), batch3[23]'(by decide),
  batch3[25]'(by decide), batch3[30]'(by decide), batch3[31]'(by decide), batch6[52]'(by decide), batch6[54]'(by decide), batch6[55]'(by decide),
  batch6[57]'(by decide), batch6[58]'(by decide), batch6[59]'(by decide), batch7[60]'(by decide), batch7[61]'(by decide), batch8[4]'(by decide),
  batch8[19]'(by decide), batch8[21]'(by decide), batch8[61]'(by decide), batch8[63]'(by decide), batch9[0]'(by decide), batch9[16]'(by decide),
  batch9[17]'(by decide), batch9[18]'(by decide), batch9[19]'(by decide), batch9[20]'(by decide), batch15[20]'(by decide), batch15[23]'(by decide),
  batch15[24]'(by decide), batch15[26]'(by decide), batch15[28]'(by decide), batch15[33]'(by decide), batch15[56]'(by decide), batch17[42]'(by decide),
  batch17[43]'(by decide), batch17[44]'(by decide), batch19[31]'(by decide), batch19[37]'(by decide), batch19[58]'(by decide), batch21[24]'(by decide),
  batch21[25]'(by decide), batch21[26]'(by decide), batch21[30]'(by decide), batch21[38]'(by decide), batch21[45]'(by decide), batch27[29]'(by decide),
  batch27[31]'(by decide), batch27[32]'(by decide), batch27[37]'(by decide), batch30[36]'(by decide), batch30[39]'(by decide), batch30[40]'(by decide),
  batch33[41]'(by decide), batch33[43]'(by decide), batch33[44]'(by decide), batch33[45]'(by decide), batch36[45]'(by decide), batch36[48]'(by decide),
  batch38[55]'(by decide), batch38[61]'(by decide), batch41[4]'(by decide), batch41[5]'(by decide), batch41[36]'(by decide), batch41[37]'(by decide),
  batch41[39]'(by decide), batch41[40]'(by decide), batch41[49]'(by decide), batch41[50]'(by decide), batch41[51]'(by decide), batch62[7]'(by decide),
  batch62[11]'(by decide), batch62[20]'(by decide), batch78[38]'(by decide), batch80[55]'(by decide), batch80[61]'(by decide), batch80[62]'(by decide),
  batch81[7]'(by decide), batch81[11]'(by decide), batch85[18]'(by decide), batch85[24]'(by decide), batch85[25]'(by decide), batch89[1]'(by decide),
  batch89[3]'(by decide)
]
  ears := #[]
  accepted := localKeys82.contains
  exactCore := true

private def localIndex82 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853942287, 3, [3, 7, 9], 24⟩, ⟨18451314788879, 3, [1, 4, 8], 24⟩, ⟨19001070602767, 3, [2, 3, 8], 21⟩,
  ⟨17901558975071, 2, [0, 1, 4, 5, 6], 30⟩, ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983255, 2, [0, 1, 2, 4, 9], 28⟩, ⟨17901558983439, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩,
  ⟨17901558987287, 3, [0, 4, 6], 15⟩, ⟨17901559106127, 3, [3, 6, 7], 17⟩, ⟨17901559110159, 3, [4, 6, 7], 15⟩, ⟨17901559114255, 3, [0, 1, 4, 9], 33⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901559237191, 3, [0, 3, 5, 9], 44⟩,
  ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559239447, 3, [0, 4, 5, 9], 20⟩, ⟨17901559241231, 3, [1, 4, 9], 28⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩,
  ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901575752271, 2, [3, 4, 6, 8], 25⟩, ⟨17901575752463, 2, [1, 4, 6, 8, 9], 25⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩,
  ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901575756303, 3, [4, 6, 8], 30⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901592529487, 3, [3, 8, 9], 30⟩, ⟨17901592529495, 3, [0, 3, 5, 6], 26⟩, ⟨17901592533519, 2, [0, 1, 3, 6, 8], 24⟩,
  ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901626083919, 2, [1, 2, 3, 4, 9], 23⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩,
  ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626214927, 3, [4, 8, 9], 32⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706458703, 2, [3, 6, 7, 9], 22⟩,
  ⟨17903706458711, 2, [0, 3, 7, 9], 22⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706462735, 3, [4, 6, 9], 28⟩, ⟨17903706589719, 3, [0, 4, 7, 9], 36⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩,
  ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17910148909647, 2, [1, 2, 3, 4, 9], 20⟩, ⟨17910148913679, 3, [4, 6, 7], 24⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨17918738842199, 3, [0, 2, 3, 9], 25⟩,
  ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨17918738844239, 2, [1, 2, 3, 4, 9], 19⟩, ⟨17918738848271, 3, [4, 6, 7], 26⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18451314786903, 3, [2, 3, 8], 28⟩,
  ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩,
  ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨20100582361615, 3, [4, 8, 9], 21⟩, ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨22299605490191, 3, [4, 8, 9], 17⟩, ⟨22299605496343, 3, [0, 4, 7, 8], 20⟩,
  ⟨26697651995223, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩, ⟨17901558979279, 3, [1, 4, 9], 33⟩, ⟨17901558979407, 3, [1, 4, 5, 6], 37⟩, ⟨17901559106167, 3, [3, 4, 5, 9], 31⟩, ⟨17901559106231, 3, [0, 4, 5, 9], 31⟩,
  ⟨17901559106335, 3, [1, 4, 6, 7], 44⟩, ⟨17901559106359, 3, [0, 4, 5, 9], 20⟩, ⟨17901559110175, 3, [1, 4, 6, 7], 42⟩, ⟨17901559110287, 3, [1, 4, 6, 7], 33⟩, ⟨17901559110415, 3, [1, 4, 6, 7], 26⟩, ⟨17918738848407, 3, [0, 3, 7, 9], 23⟩,
  ⟨17918738856471, 2, [0, 3, 4, 6, 7], 20⟩, ⟨17918738979351, 3, [0, 3, 7, 9], 25⟩, ⟨20100582234903, 3, [0, 4, 8, 9], 21⟩, ⟨22299605486167, 3, [0, 3, 7], 17⟩, ⟨22299605490327, 3, [0, 3, 8, 9], 21⟩, ⟨22299605490455, 3, [0, 3, 7, 8], 17⟩,
  ⟨22299605617207, 3, [0, 3, 7, 8], 27⟩, ⟨22299605621271, 3, [0, 3, 7, 8], 20⟩, ⟨26697652001431, 2, [0, 3, 4, 8, 9], 15⟩, ⟨26697652126487, 3, [0, 5, 8], 23⟩, ⟨26697652128279, 3, [0, 3, 8, 9], 21⟩, ⟨17901559110359, 3, [0, 4, 5, 9], 31⟩,
  ⟨17901559241231, 3, [0, 1, 4], 39⟩
]

private theorem localIndexSound82 : checkSeedIndex localPlan82 localIndex82 = true :=
  index_of_summary_map localPlan82 (by decide +kernel)

private def localTags82 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 401897024283615253992522778258230799654280462247367999514, 394815196886503908138161958981059198507966394587058737249, 4022860717232131899340382847367440085295850725666455571,
  392516482805639239305989432295062303368470248713077325867, 3256601254607680139049144342970379946981252730959433765, 400945231664784643029451262223955528151576808081597136935, 2298771080231360433314300349549243842687928157225816122,
  4501768496800599000376152045404177440928872420400037913, 395389890021881406986950136955779553129555581947432931407, 3927078284404074068174510350563953649944489787382763542, 397305535755416956897238731750209493280412581779630391338,
  2394559359065967566777140790246541018487857385922957314, 399412747814659305294652098855672268113216978140381773850, 393761588663826746380384741420442035975124085342881452037, 2490341791983227017628437837893518433516408451177517056,
  401424181735975515630672185486524947872776824524533399583, 1825859933516026691776086156210669718292894576881832011, 397880233275477757345346552743530450396763239152210214936, 2394559359065967566777465789145113591720327330000932918,
  396730848466090611244451434674002163436585404684943949850, 3256601254607680139049144342970379948135300148358352937, 395102547107143923211962920009462732973662903671458365479, 402094537551901452141179485898574447876153267202864713750,
  2298771080231360411963252728277938890506191541628833802, 4501768496800599000376152045404177440928872420400037913, 395198326617838434763490531886628137741973412971806593122, 478972085685111491453983000457113650500219901433745433,
  3831295851486814617343983044943342565509482891107762189, 397592883053856525497526003616375563769073103060949663785, 1724076483106915376206939364445265484114617175091056688, 393564071011080256083302717811136655696384101345710833683,
  393953154991029098141773107466252526791038019629809471562, 2394559359065967566777140790297240270102699961263067151, 399789842914924656812280051095899124526804695954365546522, 394623630559390757656161073278379365052467626839820210273,
  401992743871917493452915949455504801655590137936684322832, 1882743352643642589197
]

private theorem localCoverage82 :
    indexedCliqueCoverage localPlan82 localIndex82 17901559110151 34976319831039 localTags82 = true := by decide +kernel

theorem localCovered82 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559110151 x) (upper : packedSubset x 34976319831039)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan82 localIndex82 localIndexSound82
    localCoverage82 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows82 kept (equal rfl ▸ correct) noClique

private def localKeys83 : List Nat := []

private def localRows83 : List LiftReceipt := []

private theorem alignedRows83 :
    localRows83.map (fun row => row.record.core) = localKeys83 := by rfl

private def localPlan83 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[0]'(by decide), batch1[40]'(by decide), batch1[51]'(by decide), batch1[56]'(by decide), batch2[48]'(by decide), batch2[61]'(by decide),
  batch3[0]'(by decide), batch3[23]'(by decide), batch3[25]'(by decide), batch3[26]'(by decide), batch6[55]'(by decide), batch6[56]'(by decide),
  batch8[0]'(by decide), batch9[20]'(by decide), batch15[29]'(by decide), batch17[39]'(by decide), batch19[34]'(by decide), batch21[28]'(by decide),
  batch27[33]'(by decide), batch30[25]'(by decide), batch33[45]'(by decide), batch41[3]'(by decide), batch41[39]'(by decide), batch41[42]'(by decide),
  batch41[43]'(by decide), batch41[44]'(by decide), batch41[45]'(by decide), batch41[53]'(by decide), batch80[57]'(by decide), batch89[2]'(by decide)
]
  ears := #[]
  accepted := localKeys83.contains
  exactCore := true

private def localIndex83 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975007, 3, [1, 4, 9], 26⟩, ⟨17901558974007, 3, [0, 3, 4, 6], 32⟩, ⟨17901558983199, 2, [0, 1, 2, 4, 9], 28⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559107095, 3, [4, 6, 7], 15⟩, ⟨17901559237151, 3, [1, 4, 9], 28⟩,
  ⟨17901559238167, 3, [1, 4, 9], 28⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559498263, 3, [3, 5, 9], 33⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575753239, 3, [4, 6, 8], 30⟩,
  ⟨17901592530455, 3, [6, 8, 9], 32⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩, ⟨17903706459671, 3, [4, 6, 9], 28⟩, ⟨17905853941271, 3, [3, 7, 9], 24⟩, ⟨17910148910615, 3, [4, 6, 7], 22⟩, ⟨17918738845207, 2, [0, 3, 4, 6, 7], 19⟩,
  ⟨18451314787863, 3, [0, 4, 8], 24⟩, ⟨19001070601751, 3, [2, 3, 8], 21⟩, ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨17901558976407, 3, [0, 2, 4, 9], 37⟩, ⟨17901559106335, 3, [1, 4, 6, 7], 44⟩, ⟨17901559106447, 3, [0, 1, 6, 7], 33⟩,
  ⟨17901559107215, 3, [1, 4, 6, 7], 33⟩, ⟨17901559107223, 3, [0, 4, 6, 7], 31⟩, ⟨17901559107351, 3, [0, 4, 6, 7], 26⟩, ⟨17901559113239, 3, [0, 1, 4, 9], 33⟩, ⟨22299605487127, 3, [4, 7, 8], 28⟩, ⟨17901559238423, 3, [1, 4, 6, 7], 44⟩
]

private theorem localIndexSound83 : checkSeedIndex localPlan83 localIndex83 = true :=
  index_of_summary_map localPlan83 (by decide +kernel)

private def localTags83 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925163302923, 4022860717232131899340382847367440085295850725666455571, 393378453086374162281682416991206210735711938298142003204, 392318893538130563965329062510852824252428379377526771721,
  1245159935487556992208206213152383265610451804641234955, 394426105598022421949545834500345387782395030053118476306, 676486816185176000012081069175567330481089922468085768, 373668642861
]

private theorem localCoverage83 :
    indexedCliqueCoverage localPlan83 localIndex83 17901559105031 34976319832063 localTags83 = true := by decide +kernel

theorem localCovered83 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559105031 x) (upper : packedSubset x 34976319832063)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan83 localIndex83 localIndexSound83
    localCoverage83 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows83 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys84 : List Nat := []

private def localRows84 : List LiftReceipt := []

private theorem alignedRows84 :
    localRows84.map (fun row => row.record.core) = localKeys84 := by rfl

private def localPlan84 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys84.contains
  exactCore := true

private def localIndex84 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound84 : checkSeedIndex localPlan84 localIndex84 = true :=
  index_of_summary_map localPlan84 (by decide +kernel)

private def localTags84 : Array Nat :=
  #[
  46
]

private theorem localCoverage84 :
    indexedCliqueCoverage localPlan84 localIndex84 17901559038471 34976319758887 localTags84 = true := by decide +kernel

theorem localCovered84 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559038471 x) (upper : packedSubset x 34976319758887)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan84 localIndex84 localIndexSound84
    localCoverage84 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows84 kept (equal rfl ▸ correct) noClique

private def localKeys85 : List Nat := [17901559038487, 17901559562775, 17901575815703, 17901576339991, 17901592592919, 17901626147351, 17905854005783, 17905854530071, 17905887560215, 17910148973079, 17910182527511, 17918738907671, 17918739431959, 17920886391319, 17923033874967, 17923034399255, 18451314852375, 19001070666263, 19001071190551, 19001104220695, 19009660600855, 19009694155287, 19018250535447, 19018251059735, 19550826480151, 20100582294039, 21200093921815, 22299605549591, 22299606073879, 22299639104023, 22308195484183, 22308229038615, 22316785418775, 22316785943063, 22849361363479, 23399117177367, 23399150731799, 23407707111959, 23407740666391, 23948872991255, 26697652060695, 26697652584983, 26714831929879, 28896675316247, 31095698571799]

private def localRows85 : List LiftReceipt := [liftRows50[6]'(by decide), liftRows51[9]'(by decide), liftRows51[8]'(by decide), liftRows51[18]'(by decide), liftRows50[31]'(by decide), liftRows50[30]'(by decide), liftRows50[27]'(by decide), liftRows51[16]'(by decide), liftRows51[7]'(by decide), liftRows50[23]'(by decide), liftRows51[3]'(by decide), liftRows50[19]'(by decide), liftRows51[13]'(by decide), liftRows50[29]'(by decide), liftRows50[28]'(by decide), liftRows51[17]'(by decide), liftRows50[15]'(by decide), liftRows50[12]'(by decide), liftRows51[12]'(by decide), liftRows51[1]'(by decide), liftRows50[25]'(by decide), liftRows51[5]'(by decide), liftRows50[22]'(by decide), liftRows51[15]'(by decide), liftRows50[17]'(by decide), liftRows50[10]'(by decide), liftRows50[14]'(by decide), liftRows50[8]'(by decide), liftRows51[11]'(by decide), liftRows51[0]'(by decide), liftRows50[24]'(by decide), liftRows51[4]'(by decide), liftRows50[21]'(by decide), liftRows51[14]'(by decide), liftRows50[16]'(by decide), liftRows50[13]'(by decide), liftRows51[2]'(by decide), liftRows50[26]'(by decide), liftRows51[6]'(by decide), liftRows50[18]'(by decide), liftRows50[7]'(by decide), liftRows51[10]'(by decide), liftRows50[20]'(by decide), liftRows50[11]'(by decide), liftRows50[9]'(by decide)]

private theorem alignedRows85 :
    localRows85.map (fun row => row.record.core) = localKeys85 := by rfl

private def localPlan85 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[48]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide),
  batch1[33]'(by decide), batch8[30]'(by decide), batch8[56]'(by decide), batch9[28]'(by decide), batch9[59]'(by decide), batch10[3]'(by decide),
  batch16[9]'(by decide), batch16[48]'(by decide), batch16[56]'(by decide), batch17[2]'(by decide), batch18[29]'(by decide), batch18[32]'(by decide),
  batch18[52]'(by decide), batch19[20]'(by decide), batch20[27]'(by decide), batch20[38]'(by decide), batch21[5]'(by decide), batch21[16]'(by decide),
  batch21[56]'(by decide), batch22[1]'(by decide), batch22[28]'(by decide), batch28[3]'(by decide), batch28[31]'(by decide), batch28[41]'(by decide),
  batch28[51]'(by decide), batch29[26]'(by decide), batch29[36]'(by decide), batch29[51]'(by decide), batch30[0]'(by decide), batch31[15]'(by decide),
  batch31[32]'(by decide), batch32[21]'(by decide), batch32[29]'(by decide), batch32[53]'(by decide), batch33[23]'(by decide), batch33[56]'(by decide),
  batch34[19]'(by decide), batch34[24]'(by decide), batch34[31]'(by decide), batch35[6]'(by decide), batch35[20]'(by decide), batch35[37]'(by decide),
  batch35[50]'(by decide), batch36[15]'(by decide), batch36[34]'(by decide), batch37[12]'(by decide), batch37[39]'(by decide), batch37[50]'(by decide),
  batch38[2]'(by decide), batch38[34]'(by decide), batch38[37]'(by decide), batch38[46]'(by decide), batch39[29]'(by decide), batch39[36]'(by decide),
  batch39[40]'(by decide), batch40[4]'(by decide), batch40[32]'(by decide), batch40[41]'(by decide), batch76[18]'(by decide), batch76[20]'(by decide),
  batch76[52]'(by decide), batch84[60]'(by decide), batch85[13]'(by decide), batch86[1]'(by decide), batch88[52]'(by decide), batch98[24]'(by decide)
]
  ears := #[]
  accepted := localKeys85.contains
  exactCore := true

private def localIndex85 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17903706522135, 3, [0, 5, 7, 9], 13⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩,
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901593117207, 3, [3, 5, 6, 7], 23⟩, ⟨17901609370135, 3, [3, 4, 5], 25⟩, ⟨17901626671639, 2, [3, 5, 6, 7, 8], 23⟩, ⟨17901642924567, 3, [4, 5, 6], 25⟩, ⟨17901659701783, 3, [3, 6, 8], 26⟩,
  ⟨17903707046423, 3, [0, 5, 7, 9], 25⟩, ⟨17903723299351, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17903740076567, 2, [3, 5, 6, 7, 9], 22⟩, ⟨17903773630983, 3, [0, 1, 3, 7], 22⟩, ⟨17905870782999, 3, [5, 6, 9], 21⟩, ⟨17905871241751, 3, [0, 5, 9], 26⟩,
  ⟨17905921114647, 2, [0, 3, 5, 6, 9], 21⟩, ⟨17908001489431, 3, [0, 5, 7, 9], 23⟩, ⟨17910165750295, 3, [4, 6, 9], 21⟩, ⟨17910216081943, 3, [0, 3, 4], 22⟩, ⟨17912296456727, 3, [4, 5, 7, 9], 21⟩, ⟨17914443940375, 3, [0, 3, 7, 9], 29⟩,
  ⟨17918755684887, 2, [0, 4, 5, 7, 9], 19⟩, ⟨17918806016535, 3, [3, 4, 7], 19⟩, ⟨17927328842263, 3, [0, 3, 7, 9], 17⟩, ⟨18451315376663, 3, [0, 5, 7, 8], 30⟩, ⟨18451331629591, 3, [4, 5, 8], 18⟩, ⟨18451348406807, 2, [0, 2, 3, 6, 7], 18⟩,
  ⟨18451381961239, 2, [0, 3, 6, 8], 18⟩, ⟨18453462336023, 2, [0, 5, 7, 9], 18⟩, ⟨18455609819671, 3, [0, 5, 9], 23⟩, ⟨18459904786967, 3, [3, 4, 7], 23⟩, ⟨18468494721559, 3, [0, 2, 5, 7], 15⟩, ⟨19001087443479, 2, [0, 2, 5, 6, 8], 17⟩,
  ⟨19001137775127, 3, [3, 7, 8], 18⟩, ⟨19003218149911, 3, [2, 5, 7], 19⟩, ⟨19005365633559, 3, [0, 3, 5], 17⟩, ⟨19026840404503, 3, [0, 2, 7, 9], 23⟩, ⟨19568006283799, 3, [0, 5, 7], 19⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩,
  ⟨20100599071255, 2, [0, 2, 3, 4, 8], 16⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100649402903, 2, [0, 3, 4, 6, 8], 16⟩, ⟨20102729777687, 3, [0, 7, 9], 17⟩, ⟨20104877261335, 2, [0, 2, 3, 6, 7], 16⟩, ⟨20109172228631, 2, [0, 3, 4, 7, 8], 16⟩,
  ⟨20117762163223, 3, [0, 3, 7, 8], 15⟩, ⟨20650338107927, 3, [0, 7, 8], 24⟩, ⟨21217273725463, 3, [0, 5, 7], 19⟩, ⟨22299622326807, 3, [4, 5, 8], 18⟩, ⟨22301753033239, 3, [5, 7, 8], 15⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩,
  ⟨22318932836887, 3, [0, 1, 5, 7], 21⟩, ⟨23399117636119, 3, [0, 2, 5, 7], 17⟩, ⟨23416296981015, 3, [0, 2, 7, 9], 17⟩, ⟨24498628805143, 3, [2, 3, 7, 8], 15⟩, ⟨26697668837911, 3, [4, 5, 8], 14⟩, ⟨26697685615127, 3, [3, 6, 7, 8], 16⟩,
  ⟨26697719169559, 3, [3, 6, 7, 8], 17⟩, ⟨26714832388631, 2, [0, 2, 7, 8, 9], 14⟩, ⟨27247407874583, 3, [0, 2, 5, 8], 15⟩, ⟨27797163688471, 3, [0, 3, 8], 15⟩, ⟨19005366157847, 3, [0, 2, 5, 9], 25⟩, ⟨19005399187991, 3, [0, 3, 5], 21⟩,
  ⟨19022545502743, 3, [0, 2, 5, 9], 25⟩, ⟨24515808674327, 2, [0, 2, 7, 8, 9], 16⟩, ⟨25598140432919, 3, [2, 7, 8], 21⟩, ⟨26697668837911, 3, [0, 5, 6, 8], 17⟩, ⟨31095699096087, 2, [0, 3, 5, 7, 8], 15⟩, ⟨32195210134039, 3, [0, 2, 8], 24⟩
]

private theorem localIndexSound85 : checkSeedIndex localPlan85 localIndex85 = true :=
  index_of_summary_map localPlan85 (by decide +kernel)

private def localTags85 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 3933089440816826457188020824499543111484625304761073707, 398838042896705384269687745807136519635459067894387376170, 4022860808778092562445438845333175363222308850508562472,
  4118643150060188369397882559825007659560334146847834155, 4501768496800599021784317224760082200602541360092741679, 396156155260599563004746508371787597855011449457968943167, 396826559193725577302706477183408579797820666277708365858,
  3831295942809764786987579348524918984305100619432722473, 392797832009724038896020092784525838876544216306152837146, 397401243560048648272607213393881110936326162839726067765, 4118643150060188369397556847851211905027740850282696750,
  4501768496800599000376152050352386453418850203585482752, 3735507572652208823696229069146459029961010483106811908, 394336281799315748274631988964113588794009384773243961384, 4118643150060188369397556847851211903877053527530344466,
  4124654306428335865153990555369446229700552454684999727, 4501768496800599000376152045404252428095626773400322095, 4501768587341626548120260653938604658021541274484150278, 4501768496800599000376152045404177442073367259571228678,
  2969248110029146457530046968051003613786926698877751301, 396347720196367828795520016484346533405880692301608583200, 2969248110027757084594753965200658948252632602363301923, 4501768496912104768078583815011191448084844346070859808,
  3831295942675958274356942416322149931118600779066839110, 4118643150061582527636711426160719560388628097715011625, 4022860717232131899340382852281799027265762565686100015, 4118643150060188369397880816797045313346602166284910635,
  393186883745203795172845085623819651392151518696794030127, 4501768496800599000376152045404177440928872420400037913, 5998094265562966864068715681916088659452786279387205
]

private theorem localCoverage85 :
    indexedCliqueCoverage localPlan85 localIndex85 17901559038487 34976319488535 localTags85 = true := by decide +kernel

theorem localCovered85 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559038487 x) (upper : packedSubset x 34976319488535)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan85 localIndex85 localIndexSound85
    localCoverage85 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows85 kept (equal rfl ▸ correct) noClique

private def localKeys86 : List Nat := [17901559300631, 17901559824919, 17901576077847, 17905854267927, 17918739169815, 17918739694103, 17923034137111, 19001070928407, 22299605811735, 22299606336023, 22316785680919, 22316786205207, 23399117439511]

private def localRows86 : List LiftReceipt := [liftRows51[19]'(by decide), liftRows51[28]'(by decide), liftRows51[27]'(by decide), liftRows51[25]'(by decide), liftRows51[23]'(by decide), liftRows51[30]'(by decide), liftRows51[26]'(by decide), liftRows51[21]'(by decide), liftRows51[20]'(by decide), liftRows51[29]'(by decide), liftRows51[24]'(by decide), liftRows51[31]'(by decide), liftRows51[22]'(by decide)]

private theorem alignedRows86 :
    localRows86.map (fun row => row.record.core) = localKeys86 := by rfl

private def localPlan86 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch1[32]'(by decide), batch8[26]'(by decide), batch15[63]'(by decide), batch16[9]'(by decide),
  batch18[4]'(by decide), batch18[31]'(by decide), batch20[2]'(by decide), batch21[56]'(by decide), batch28[1]'(by decide), batch28[3]'(by decide),
  batch29[36]'(by decide), batch30[50]'(by decide), batch31[15]'(by decide), batch32[31]'(by decide), batch32[49]'(by decide), batch33[54]'(by decide),
  batch37[12]'(by decide), batch37[50]'(by decide), batch39[10]'(by decide), batch40[3]'(by decide), batch46[19]'(by decide)
]
  ears := #[]
  accepted := localKeys86.contains
  exactCore := true

private def localIndex86 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨17901592855063, 3, [3, 5, 6, 7], 27⟩, ⟨17903706784279, 3, [4, 5, 7, 9], 23⟩, ⟨17903707046423, 3, [0, 5, 7, 9], 25⟩,
  ⟨17905854726679, 3, [3, 4, 5, 7], 31⟩, ⟨17905870979607, 2, [0, 5, 6, 7, 9], 21⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨17918755684887, 2, [0, 4, 5, 7, 9], 19⟩, ⟨18451315114519, 3, [5, 7, 8], 19⟩, ⟨18451315376663, 3, [0, 5, 7, 8], 30⟩,
  ⟨18455609819671, 3, [0, 5, 9], 23⟩, ⟨19001071387159, 3, [0, 2, 5, 7], 21⟩, ⟨19001087443479, 2, [0, 2, 5, 6, 8], 17⟩, ⟨19005365830167, 3, [5, 7, 8], 19⟩, ⟨19018250732055, 3, [0, 2, 7, 9], 21⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩,
  ⟨22299622326807, 3, [4, 5, 8], 18⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩, ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩, ⟨26714832126487, 2, [0, 2, 7, 8, 9], 14⟩, ⟨17901576602135, 3, [0, 1, 3, 5], 19⟩
]

private theorem localIndexSound86 : checkSeedIndex localPlan86 localIndex86 = true :=
  index_of_summary_map localPlan86 (by decide +kernel)

private def localTags86 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 394234546579285809700731365823713965141213133534875549739, 394234546579285809700731043122479328852477070227371130923, 3927078284404074068174832972568159823803757042305269803,
  4022860717232131920483738752701692966137003141921177642, 2400515069159618224441954151170675126600402649591250987, 394234546579285809700731043122479253736186766636449988634, 2394559450054395669495628737564695064465221834694004754,
  394234546579285809700731043122479253736186766636449988634, 4501768496800599000376152050326998568477203784834940971, 392612187777720860452549821505466398497209866124887003156, 392899532153246357371908133426079585467736228248241700889,
  17605339385861
]

private theorem localCoverage86 :
    indexedCliqueCoverage localPlan86 localIndex86 17901559300631 34976319750679 localTags86 = true := by decide +kernel

theorem localCovered86 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559300631 x) (upper : packedSubset x 34976319750679)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan86 localIndex86 localIndexSound86
    localCoverage86 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows86 kept (equal rfl ▸ correct) noClique

private def localKeys87 : List Nat := [17901559046679, 17901559308823, 17901559570967, 17901575823895, 17901576348183, 17918738915863, 17918739178007, 22299605557783, 22316785426967, 26697652068887]

private def localRows87 : List LiftReceipt := [liftRows52[0]'(by decide), liftRows52[8]'(by decide), liftRows52[6]'(by decide), liftRows52[5]'(by decide), liftRows52[7]'(by decide), liftRows52[3]'(by decide), liftRows52[9]'(by decide), liftRows52[2]'(by decide), liftRows52[4]'(by decide), liftRows52[1]'(by decide)]

private theorem alignedRows87 :
    localRows87.map (fun row => row.record.core) = localKeys87 := by rfl

private def localPlan87 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[54]'(by decide), batch1[15]'(by decide), batch9[13]'(by decide),
  batch15[51]'(by decide), batch18[31]'(by decide), batch18[32]'(by decide), batch19[53]'(by decide), batch21[47]'(by decide), batch21[55]'(by decide),
  batch27[53]'(by decide), batch31[15]'(by decide), batch32[49]'(by decide), batch33[38]'(by decide), batch33[53]'(by decide), batch33[56]'(by decide),
  batch34[18]'(by decide), batch36[58]'(by decide), batch37[11]'(by decide), batch38[45]'(by decide), batch39[10]'(by decide), batch39[12]'(by decide),
  batch40[2]'(by decide), batch46[10]'(by decide), batch75[22]'(by decide), batch79[10]'(by decide), batch81[20]'(by decide), batch86[1]'(by decide),
  batch88[47]'(by decide)
]
  ears := #[]
  accepted := localKeys87.contains
  exactCore := true

private def localIndex87 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨19001070608919, 3, [0, 4, 8], 17⟩, ⟨17901626155543, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨17903706530327, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17905870979607, 2, [0, 5, 6, 7, 9], 21⟩, ⟨17905871241751, 3, [0, 5, 9], 26⟩, ⟨17910148981271, 3, [0, 4, 7], 23⟩, ⟨17918739374615, 2, [0, 1, 3, 4, 5], 19⟩, ⟨17918755627543, 2, [1, 4, 5, 6, 7], 19⟩,
  ⟨18451314860567, 3, [0, 4, 7, 8], 30⟩, ⟨19001087443479, 2, [0, 2, 5, 6, 8], 17⟩, ⟨19018250732055, 3, [0, 2, 7, 9], 21⟩, ⟨20100582302231, 3, [0, 3, 4, 8], 15⟩, ⟨20100582498839, 3, [0, 4, 8], 21⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩,
  ⟨20100599013911, 3, [0, 1, 4], 19⟩, ⟨22299606016535, 2, [0, 1, 3, 4, 5], 15⟩, ⟨22299622269463, 3, [0, 7, 8], 16⟩, ⟨24498628747799, 3, [0, 2, 7, 8], 16⟩, ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩, ⟨26697652527639, 2, [0, 4, 5, 8], 14⟩,
  ⟨26714831872535, 2, [0, 4, 7, 8], 14⟩, ⟨17901576086039, 3, [0, 1, 4, 6], 19⟩, ⟨19001070674455, 2, [0, 3, 4, 8], 18⟩, ⟨20117762171415, 2, [0, 4, 6, 7], 17⟩, ⟨22299605819927, 3, [4, 5, 7, 8], 22⟩, ⟨26697668837911, 3, [0, 5, 6, 8], 17⟩,
  ⟨31095698579991, 2, [0, 3, 4, 7, 8], 15⟩
]

private theorem localIndexSound87 : checkSeedIndex localPlan87 localIndex87 = true :=
  index_of_summary_map localPlan87 (by decide +kernel)

private def localTags87 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 393474222365843587968849625143895686637796619337964650538, 394815189578704418658741914474402011390426908069242339367, 3256601254607680139049144347893201185210875314558275596,
  393378453086374163642837847184303283932394737844590477351, 3256601254607680139049144342970455155506103488809668617, 393282672115359954936483788902780380569373831859670614055, 3735507572652208823695905100241804251543839618063536131,
  392612202392915642105232086654448662086231234296702107688, 3256601254607680139049144342970379948129107595789471752, 3741461821511830412285817610571352429303410681277055015, 392516419960109887060953754801840582556649013597463707688,
  393474252966434145666946034552135484412035973757509111814, 13315283138131015334780000079883
]

private theorem localCoverage87 :
    indexedCliqueCoverage localPlan87 localIndex87 17901559046679 34976319758871 localTags87 = true := by decide +kernel

theorem localCovered87 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559046679 x) (upper : packedSubset x 34976319758871)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan87 localIndex87 localIndexSound87
    localCoverage87 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows87 kept (equal rfl ▸ correct) noClique

private def localKeys88 : List Nat := [17901559038519, 17901559300663, 17905854005815, 22299605549623]

private def localRows88 : List LiftReceipt := [liftRows52[10]'(by decide), liftRows52[13]'(by decide), liftRows52[12]'(by decide), liftRows52[11]'(by decide)]

private theorem alignedRows88 :
    localRows88.map (fun row => row.record.core) = localKeys88 := by rfl

private def localPlan88 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch1[32]'(by decide), batch2[29]'(by decide), batch3[39]'(by decide), batch7[3]'(by decide),
  batch8[8]'(by decide), batch9[7]'(by decide), batch15[39]'(by decide), batch17[56]'(by decide), batch19[45]'(by decide), batch21[35]'(by decide),
  batch27[43]'(by decide), batch28[3]'(by decide), batch30[28]'(by decide), batch33[34]'(by decide), batch37[50]'(by decide), batch39[1]'(by decide),
  batch42[9]'(by decide), batch42[18]'(by decide), batch42[35]'(by decide), batch46[9]'(by decide), batch46[15]'(by decide), batch58[44]'(by decide),
  batch62[28]'(by decide), batch64[2]'(by decide), batch81[17]'(by decide), batch81[26]'(by decide)
]
  ears := #[]
  accepted := localKeys88.contains
  exactCore := true

private def localIndex88 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨17901559046711, 3, [0, 4, 5, 9], 26⟩, ⟨17901559562807, 3, [0, 3, 5, 7], 15⟩, ⟨17901575815735, 3, [4, 5, 8, 9], 25⟩,
  ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17910148973111, 3, [0, 7, 9], 21⟩, ⟨17918738907703, 3, [0, 5, 7, 9], 17⟩,
  ⟨18451314852407, 3, [0, 5, 8, 9], 19⟩, ⟨18451315376663, 3, [0, 5, 7, 8], 30⟩, ⟨19001070666295, 3, [0, 5, 7], 25⟩, ⟨20100582294071, 2, [0, 3, 4, 7, 8], 16⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩, ⟨26697652060727, 3, [0, 7, 8], 17⟩,
  ⟨17901559308855, 2, [0, 1, 4, 5, 9], 28⟩, ⟨17901559570999, 2, [0, 3, 4, 5, 7], 27⟩, ⟨17901559824951, 2, [0, 3, 4, 5, 7], 27⟩, ⟨17901576077879, 3, [4, 5, 8], 28⟩, ⟨17901576340023, 3, [0, 5, 7], 28⟩, ⟨17905854530103, 3, [0, 3, 5, 7], 33⟩,
  ⟨17918739169847, 3, [0, 5, 7, 9], 23⟩, ⟨17923033874999, 3, [0, 5, 7, 9], 43⟩, ⟨22299605811767, 3, [0, 4, 5, 7], 32⟩, ⟨22299606073911, 3, [0, 3, 5, 7], 29⟩
]

private theorem localIndexSound88 : checkSeedIndex localPlan88 localIndex88 = true :=
  index_of_summary_map localPlan88 (by decide +kernel)

private def localTags88 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 3741461821244221129563645408636221047596172999043711017, 4118643150060188369397556847851287057060000840939143208, 392803758489405823461469181598190597191623468934532038703,
  392702043730867132016885924919651484275203592195942187032, 392420644834856920161571174116794334479473581147636568091, 3160818821779622307883271846162133514938936982529118231, 393474236980726160570931176911633449457899322497852440610,
  394144687612080930435325599422964479210352811530542256152, 4114
]

private theorem localCoverage88 :
    indexedCliqueCoverage localPlan88 localIndex88 17901559038519 34976319758903 localTags88 = true := by decide +kernel

theorem localCovered88 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559038519 x) (upper : packedSubset x 34976319758903)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan88 localIndex88 localIndexSound88
    localCoverage88 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows88 kept (equal rfl ▸ correct) noClique

private def localKeys89 : List Nat := [17901559038479, 17901559038495, 17901559038511, 17901559300623, 17901559300639, 17903706522127, 17905854005775, 19001070666255, 22299605549583, 22299605811727]

private def localRows89 : List LiftReceipt := [liftRows52[14]'(by decide), liftRows52[22]'(by decide), liftRows52[21]'(by decide), liftRows52[19]'(by decide), liftRows52[23]'(by decide), liftRows52[18]'(by decide), liftRows52[17]'(by decide), liftRows52[16]'(by decide), liftRows52[15]'(by decide), liftRows52[20]'(by decide)]

private theorem alignedRows89 :
    localRows89.map (fun row => row.record.core) = localKeys89 := by rfl

private def localPlan89 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[8]'(by decide), batch0[16]'(by decide), batch0[28]'(by decide), batch0[30]'(by decide), batch0[31]'(by decide), batch0[33]'(by decide),
  batch0[51]'(by decide), batch0[53]'(by decide), batch0[59]'(by decide), batch1[10]'(by decide), batch1[18]'(by decide), batch1[29]'(by decide),
  batch2[28]'(by decide), batch3[10]'(by decide), batch3[17]'(by decide), batch3[37]'(by decide), batch3[38]'(by decide), batch3[47]'(by decide),
  batch3[55]'(by decide), batch7[1]'(by decide), batch7[2]'(by decide), batch7[12]'(by decide), batch7[23]'(by decide), batch7[29]'(by decide),
  batch8[5]'(by decide), batch8[6]'(by decide), batch8[7]'(by decide), batch8[25]'(by decide), batch8[29]'(by decide), batch8[55]'(by decide),
  batch15[37]'(by decide), batch15[38]'(by decide), batch15[50]'(by decide), batch15[62]'(by decide), batch16[8]'(by decide), batch16[47]'(by decide),
  batch16[55]'(by decide), batch17[45]'(by decide), batch17[46]'(by decide), batch17[47]'(by decide), batch17[61]'(by decide), batch18[28]'(by decide),
  batch18[41]'(by decide), batch19[19]'(by decide), batch19[38]'(by decide), batch19[43]'(by decide), batch19[44]'(by decide), batch19[52]'(by decide),
  batch20[1]'(by decide), batch20[26]'(by decide), batch20[33]'(by decide), batch21[4]'(by decide), batch21[15]'(by decide), batch27[41]'(by decide),
  batch27[42]'(by decide), batch27[52]'(by decide), batch28[0]'(by decide), batch28[40]'(by decide), batch29[25]'(by decide), batch29[35]'(by decide),
  batch29[50]'(by decide), batch30[26]'(by decide), batch30[27]'(by decide), batch30[47]'(by decide), batch31[24]'(by decide), batch32[20]'(by decide),
  batch32[28]'(by decide), batch32[40]'(by decide), batch33[14]'(by decide), batch36[49]'(by decide), batch36[50]'(by decide), batch37[38]'(by decide),
  batch37[49]'(by decide), batch38[24]'(by decide), batch38[32]'(by decide), batch42[8]'(by decide)
]
  ears := #[]
  accepted := localKeys89.contains
  exactCore := true

private def localIndex89 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559046671, 3, [1, 4, 7], 17⟩, ⟨17901559562767, 3, [1, 3, 5, 7], 21⟩, ⟨17901575815695, 3, [1, 5, 9], 19⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901592592911, 3, [1, 3, 9], 15⟩, ⟨17901626147343, 3, [9], 29⟩,
  ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910148973071, 3, [1, 3, 9], 15⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩, ⟨18451314852367, 3, [1, 7, 8], 14⟩, ⟨20100582294031, 3, [2, 3, 8], 19⟩, ⟨26697652060687, 3, [1, 5, 8], 17⟩,
  ⟨17901559046703, 2, [0, 1, 4, 5, 9], 28⟩, ⟨17901559300655, 3, [1, 4, 5, 7], 19⟩, ⟨17901559308815, 3, [0, 1, 4, 7], 24⟩, ⟨17901559562783, 3, [1, 3, 5, 7], 24⟩, ⟨17901559562799, 2, [1, 3, 4, 5, 7], 26⟩, ⟨17901559570959, 3, [1, 3, 5, 7], 24⟩,
  ⟨17901559824911, 2, [0, 1, 3, 5, 7], 26⟩, ⟨17901575815711, 3, [0, 2, 5, 9], 26⟩, ⟨17901575815727, 3, [4, 5, 8], 32⟩, ⟨17901575823887, 3, [1, 4, 7], 28⟩, ⟨17901576077839, 3, [1, 2, 5, 9], 26⟩, ⟨17901576339983, 3, [1, 5, 7], 28⟩,
  ⟨17901592535567, 2, [0, 1, 3, 4, 6], 24⟩, ⟨17901592592927, 2, [0, 1, 3, 5], 24⟩, ⟨17901592592943, 3, [1, 3, 9], 31⟩, ⟨17901592855055, 3, [3, 5, 9], 25⟩, ⟨17901593117199, 3, [3, 5, 9], 25⟩, ⟨17901609370127, 2, [4, 5, 8, 9], 24⟩,
  ⟨17903706522143, 2, [1, 4, 5, 7, 9], 22⟩, ⟨17903706522159, 2, [1, 4, 5, 7, 9], 22⟩, ⟨17903706530319, 2, [1, 4, 5, 7, 9], 22⟩, ⟨17903706784271, 3, [4, 5, 7, 9], 29⟩, ⟨17903707046415, 3, [1, 5, 7, 9], 31⟩, ⟨17903723299343, 2, [1, 4, 5, 7], 22⟩,
  ⟨17903740076559, 2, [3, 5, 7, 9], 22⟩, ⟨17905853948431, 3, [0, 1, 4, 7], 22⟩, ⟨17905854005791, 3, [7, 8, 9], 30⟩, ⟨17905854005807, 2, [0, 1, 5, 7, 9], 21⟩, ⟨17905854267919, 3, [5, 7, 9], 21⟩, ⟨17905870782991, 2, [5, 7, 8, 9], 21⟩,
  ⟨17905887560207, 3, [3, 5, 9], 25⟩, ⟨17908001489423, 3, [5, 7, 9], 23⟩, ⟨17910148915743, 3, [0, 1, 2, 9], 22⟩, ⟨17910148973087, 2, [1, 3, 4, 7, 9], 20⟩, ⟨17910148973103, 2, [1, 3, 4, 7, 9], 20⟩, ⟨17910148981263, 2, [1, 4, 7, 9], 20⟩,
  ⟨17910149235215, 2, [0, 1, 5, 7, 9], 20⟩, ⟨17910165750287, 2, [4, 7, 8, 9], 20⟩, ⟨17910182527503, 3, [3, 7, 9], 23⟩, ⟨17912296456719, 2, [0, 1, 3, 7, 9], 20⟩, ⟨17914443940367, 3, [3, 7, 9], 25⟩, ⟨18451314852383, 3, [1, 7, 8], 21⟩,
  ⟨18451314852399, 3, [0, 7, 8], 18⟩, ⟨18451314860559, 2, [1, 4, 5, 9], 18⟩, ⟨18451315114511, 3, [5, 7, 8], 32⟩, ⟨18451348406799, 2, [2, 3, 5, 9], 18⟩, ⟨18453462336015, 2, [1, 5, 7, 9], 18⟩, ⟨18455609819663, 2, [1, 5, 7, 9], 18⟩,
  ⟨18459904786959, 2, [1, 7, 8, 9], 18⟩, ⟨19001070666271, 2, [1, 3, 5, 7], 17⟩, ⟨19001070666287, 2, [1, 3, 5, 7], 17⟩, ⟨19001070928399, 3, [5, 7, 8], 19⟩, ⟨19001104220687, 2, [1, 2, 3, 5, 9], 17⟩, ⟨19003218149903, 2, [1, 2, 5, 7, 9], 17⟩,
  ⟨19005365633551, 3, [3, 5, 7], 23⟩, ⟨19009660600847, 2, [3, 5, 7, 9], 17⟩, ⟨19550826480143, 2, [1, 5, 7, 8], 17⟩, ⟨22299605549599, 3, [5, 7, 8], 32⟩, ⟨22299605549615, 3, [1, 4, 5, 7], 28⟩, ⟨22301753033231, 3, [5, 7, 8], 19⟩,
  ⟨22303900516879, 3, [5, 7, 8], 15⟩, ⟨22849361363471, 3, [5, 7, 8], 32⟩, ⟨23399117177359, 3, [5, 7, 8], 15⟩, ⟨17901559308831, 2, [0, 1, 2, 5, 9], 28⟩
]

private theorem localIndexSound89 : checkSeedIndex localPlan89 localIndex89 = true :=
  index_of_summary_map localPlan89 (by decide +kernel)

private def localTags89 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 3933020840780897410785517268428042043880109150784978983, 393282761266579334142517303025225632243782635712099844138, 3166770148438815457847056283441188452151950910119481412,
  397976018629993362226275639361809215689593907853591511074, 393372517837548747217904472919707204820401225880491528200, 3160818821779622329047399870429282651707846602936422471, 395773021214851359080824392133281391824395171977748742178,
  395102500339827451513183247524472195161297300108760125445, 2394559359067363086109740467863566926820934243631824920, 393372517837548747217904472919707204820401225880221712410, 394910938397174613575203834162346953453235026456434638891,
  3735507572652208823695905100241729135252973077191069718, 393947171511915106772977474194846591225392704590727024640, 1819864762099024606168488194332763404843431528949420056, 4118643150060188369397556847851211903877053527262560280,
  394815157425825893690866624712209036703995917035469733935, 393091111543086521415241216938391030476559219571460935700, 1819864762097626385876078752641607968185768064911347758, 4118643150060188369397556847851211903877053527262560280,
  394719376454499474551733138182072399426477600843550621743, 3065036388862362857052744228586677233475947508484542483, 398167498729825630991415212359391449164774543849668345889, 2298771080232755931290658445210034510255620047413710901,
  393091170095099369672198043080016407546315261765307990041, 392612195085472968292177323336736267716716413664276910124, 270856294421
]

private theorem localCoverage89 :
    indexedCliqueCoverage localPlan89 localIndex89 17901559038479 34976319758911 localTags89 = true := by decide +kernel

theorem localCovered89 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559038479 x) (upper : packedSubset x 34976319758911)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan89 localIndex89 localIndexSound89
    localCoverage89 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows89 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys90 : List Nat := [17901559038735, 17901559038743, 17901559038775, 17901559300887, 17901559563031, 17901592593175, 17905854006039, 17905854006071, 17910148973335, 17910182527767, 17918738907927, 17918739432215, 17923033875223, 19001070666519, 19009694155543, 22299605549847, 22308195484439, 22308229038871, 23399117177623, 23399150732055, 23407707112215, 23407740666647]

private def localRows90 : List LiftReceipt := [liftRows53[13]'(by decide), liftRows52[24]'(by decide), liftRows53[11]'(by decide), liftRows53[10]'(by decide), liftRows53[8]'(by decide), liftRows53[2]'(by decide), liftRows53[0]'(by decide), liftRows53[12]'(by decide), liftRows52[29]'(by decide), liftRows53[4]'(by decide), liftRows52[28]'(by decide), liftRows53[9]'(by decide), liftRows53[1]'(by decide), liftRows52[26]'(by decide), liftRows53[6]'(by decide), liftRows52[25]'(by decide), liftRows52[30]'(by decide), liftRows53[5]'(by decide), liftRows52[27]'(by decide), liftRows53[3]'(by decide), liftRows52[31]'(by decide), liftRows53[7]'(by decide)]

private theorem alignedRows90 :
    localRows90.map (fun row => row.record.core) = localKeys90 := by rfl

private def localPlan90 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[33]'(by decide), batch0[34]'(by decide), batch0[54]'(by decide), batch0[59]'(by decide), batch1[0]'(by decide), batch1[18]'(by decide),
  batch1[29]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide), batch2[33]'(by decide),
  batch2[34]'(by decide), batch3[12]'(by decide), batch3[43]'(by decide), batch7[6]'(by decide), batch7[7]'(by decide), batch8[8]'(by decide),
  batch8[11]'(by decide), batch8[26]'(by decide), batch9[7]'(by decide), batch9[9]'(by decide), batch9[28]'(by decide), batch10[3]'(by decide),
  batch15[20]'(by decide), batch15[43]'(by decide), batch15[44]'(by decide), batch17[50]'(by decide), batch17[56]'(by decide), batch17[58]'(by decide),
  batch18[2]'(by decide), batch18[38]'(by decide), batch19[45]'(by decide), batch19[48]'(by decide), batch20[2]'(by decide), batch21[12]'(by decide),
  batch21[44]'(by decide), batch27[43]'(by decide), batch27[46]'(by decide), batch27[47]'(by decide), batch30[28]'(by decide), batch30[30]'(by decide),
  batch30[46]'(by decide), batch33[34]'(by decide), batch33[35]'(by decide), batch33[51]'(by decide), batch33[56]'(by decide), batch34[24]'(by decide),
  batch35[20]'(by decide), batch35[34]'(by decide), batch35[48]'(by decide), batch36[52]'(by decide), batch37[46]'(by decide), batch37[63]'(by decide),
  batch39[1]'(by decide), batch39[2]'(by decide), batch42[3]'(by decide), batch42[17]'(by decide), batch42[34]'(by decide), batch42[36]'(by decide),
  batch47[8]'(by decide), batch62[12]'(by decide), batch64[23]'(by decide), batch75[32]'(by decide), batch75[52]'(by decide), batch76[16]'(by decide),
  batch76[33]'(by decide), batch76[45]'(by decide), batch78[40]'(by decide), batch80[63]'(by decide), batch81[19]'(by decide), batch81[28]'(by decide),
  batch81[58]'(by decide)
]
  ears := #[]
  accepted := localKeys90.contains
  exactCore := true

private def localIndex90 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626147343, 3, [9], 29⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨20100582294031, 3, [2, 3, 8], 19⟩,
  ⟨26697652060687, 3, [1, 5, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559038751, 3, [1, 3, 5, 9], 33⟩, ⟨17901559038767, 2, [0, 1, 3, 5, 9], 29⟩, ⟨17901559046927, 3, [1, 5, 9], 28⟩,
  ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559300879, 3, [1, 3, 5, 9], 27⟩, ⟨17901559563023, 3, [1, 3, 5, 9], 23⟩, ⟨17901575815951, 3, [4, 5, 9], 39⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩,
  ⟨17901592593167, 3, [3, 5, 9], 25⟩, ⟨17901592855063, 3, [3, 5, 6, 7], 27⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901626147607, 3, [4, 5, 6], 23⟩, ⟨17901626671639, 2, [3, 5, 6, 7, 8], 23⟩, ⟨17901659701783, 3, [3, 6, 8], 26⟩,
  ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706522383, 2, [1, 3, 5, 7, 9], 22⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17905854006031, 3, [1, 3, 5, 9], 37⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩,
  ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17910148973111, 3, [0, 7, 9], 21⟩, ⟨17910148973327, 3, [5, 7, 9], 31⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩,
  ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩, ⟨18451314852407, 3, [0, 5, 8, 9], 19⟩, ⟨18176436945679, 3, [1, 5, 9], 24⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨19001070666295, 3, [0, 5, 7], 25⟩, ⟨19001070666511, 3, [3, 5, 7], 23⟩,
  ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨20100582294071, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100582294295, 3, [3, 8, 9], 16⟩, ⟨20100582490903, 3, [4, 7, 8], 18⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩,
  ⟨20104877261335, 2, [0, 2, 3, 6, 7], 16⟩, ⟨20109172163351, 3, [0, 3, 6, 9], 26⟩, ⟨20117762097943, 3, [0, 7, 9], 23⟩, ⟨22299605549839, 3, [0, 1, 3, 7], 19⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22316785353495, 3, [0, 3, 7, 9], 19⟩,
  ⟨26697652060727, 3, [0, 7, 8], 17⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨17901559300919, 3, [0, 4, 5, 7], 21⟩, ⟨17901559563063, 3, [0, 3, 5, 9], 23⟩, ⟨17901559759671, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559825175, 3, [0, 3, 5, 9], 23⟩,
  ⟨17901593117463, 3, [3, 5, 6, 7], 31⟩, ⟨17918738907959, 3, [0, 5, 7, 9], 35⟩, ⟨17927328842519, 3, [0, 3, 7, 9], 43⟩, ⟨19001071190807, 3, [0, 3, 5], 17⟩, ⟨19001104220951, 3, [0, 3, 5], 15⟩, ⟨19005365633815, 3, [0, 3, 5, 9], 41⟩,
  ⟨19009660601111, 3, [0, 3, 9], 15⟩, ⟨19018250535703, 3, [3, 7, 8, 9], 25⟩, ⟨20100582294295, 3, [0, 3, 9], 23⟩, ⟨22299605549879, 3, [0, 5, 7], 15⟩, ⟨22299605811991, 3, [0, 5, 7], 15⟩, ⟨22299606074135, 3, [0, 3, 5, 7], 25⟩,
  ⟨22299639104279, 3, [0, 3, 7], 15⟩
]

private theorem localIndexSound90 : checkSeedIndex localPlan90 localIndex90 = true :=
  index_of_summary_map localPlan90 (by decide +kernel)

private def localTags90 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 397586880574931339798666759399356249496766914118807584801, 3741501282992682894845888056559104776797031094943289388, 3735507664131271355892899859186703049438572358062899240,
  4022860808778074187197625114590866346734317559591010344, 3735507572653612850051333545501516703668900343108993067, 3831295942943575383479769051927573419217726182737379368, 394336283260928890352483702845608439312755688039206486057,
  397586880574929941578389927244370555075352758466226618394, 397586880574931339820022676378509995534067755011510108203, 4124579769844831989105162162487514837863935876474015791, 397018124059337088071817491562889103533596126595022061615,
  3160818821779622307883271851110266913073987870924214311, 398353119667765220277032505307333523993270665957060575266, 398742243017359035598663975192993944656072710471763300420, 2969248110027757063384221773511682795495621547859775527,
  399023589390096626036475223989881499696882872733755572256, 2304753097800498610550937877105753952233716528152645687, 1819864762099022564448324788252855456949699477799305241, 4118643150060188369397556847851211903877053527262560280,
  3256601345952936498601581432754371038827027175705018415, 398167541112726402887172128472098711789292935587593453607, 394240499367110717491093826070873092371673436537553948707, 395006761752537735164699539096554491844792008930401194001,
  2298771080231360411963249405656621428692273730783612952, 4501768496800599000376152045404177440928872420400037913, 393761585740310552537276959908750174170393568161163317254, 393180894602481054223261156588759766057843578011454603288,
  63
]

private theorem localCoverage90 :
    indexedCliqueCoverage localPlan90 localIndex90 17901559038727 34976319759167 localTags90 = true := by decide +kernel

theorem localCovered90 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559038727 x) (upper : packedSubset x 34976319759167)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan90 localIndex90 localIndexSound90
    localCoverage90 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows90 kept (equal rfl ▸ correct) noClique

private def localKeys91 : List Nat := [17901559038615, 17901559046807, 17901559562903, 17901592593047, 17905854005911, 17905854530199, 17905887560343, 17910148973207, 17910182527639, 17918738907799, 17918739432087, 17923033875095, 17923034399383, 19001070666391, 19001071190679, 19001104220823, 19009660600983, 19009694155415, 19018250535575, 19018251059863, 20100582294167, 22299605549719, 22299639104151, 22308195484311, 22308229038743, 22316785418903, 23399117177495, 23399150731927, 23407707112087, 23407740666519, 26697652060823]

private def localRows91 : List LiftReceipt := [liftRows53[14]'(by decide), liftRows54[12]'(by decide), liftRows54[6]'(by decide), liftRows53[29]'(by decide), liftRows53[27]'(by decide), liftRows54[10]'(by decide), liftRows54[5]'(by decide), liftRows53[23]'(by decide), liftRows54[1]'(by decide), liftRows53[20]'(by decide), liftRows54[8]'(by decide), liftRows53[28]'(by decide), liftRows54[11]'(by decide), liftRows53[18]'(by decide), liftRows54[7]'(by decide), liftRows53[31]'(by decide), liftRows53[25]'(by decide), liftRows54[3]'(by decide), liftRows53[22]'(by decide), liftRows54[9]'(by decide), liftRows53[17]'(by decide), liftRows53[16]'(by decide), liftRows53[30]'(by decide), liftRows53[24]'(by decide), liftRows54[2]'(by decide), liftRows53[21]'(by decide), liftRows53[19]'(by decide), liftRows54[0]'(by decide), liftRows53[26]'(by decide), liftRows54[4]'(by decide), liftRows53[15]'(by decide)]

private theorem alignedRows91 :
    localRows91.map (fun row => row.record.core) = localKeys91 := by rfl

private def localPlan91 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[5]'(by decide), batch0[9]'(by decide), batch0[10]'(by decide), batch0[26]'(by decide), batch0[30]'(by decide), batch0[32]'(by decide),
  batch0[34]'(by decide), batch0[51]'(by decide), batch0[54]'(by decide), batch0[57]'(by decide), batch1[0]'(by decide), batch1[32]'(by decide),
  batch1[33]'(by decide), batch2[0]'(by decide), batch2[1]'(by decide), batch2[2]'(by decide), batch2[32]'(by decide), batch3[6]'(by decide),
  batch3[33]'(by decide), batch3[42]'(by decide), batch6[60]'(by decide), batch7[5]'(by decide), batch7[20]'(by decide), batch7[25]'(by decide),
  batch8[10]'(by decide), batch8[24]'(by decide), batch8[30]'(by decide), batch9[8]'(by decide), batch15[41]'(by decide), batch15[42]'(by decide),
  batch17[49]'(by decide), batch17[57]'(by decide), batch19[47]'(by decide), batch19[53]'(by decide), batch19[63]'(by decide), batch21[16]'(by decide),
  batch21[32]'(by decide), batch21[43]'(by decide), batch22[28]'(by decide), batch27[45]'(by decide), batch30[45]'(by decide), batch32[53]'(by decide),
  batch33[50]'(by decide), batch33[56]'(by decide), batch34[24]'(by decide), batch35[17]'(by decide), batch35[33]'(by decide), batch36[34]'(by decide),
  batch37[50]'(by decide), batch38[34]'(by decide), batch38[37]'(by decide), batch38[41]'(by decide), batch39[36]'(by decide), batch39[63]'(by decide),
  batch40[41]'(by decide), batch40[63]'(by decide), batch75[21]'(by decide), batch76[15]'(by decide), batch78[42]'(by decide), batch79[9]'(by decide),
  batch80[35]'(by decide), batch81[2]'(by decide), batch81[18]'(by decide), batch81[27]'(by decide), batch85[22]'(by decide), batch85[34]'(by decide),
  batch88[20]'(by decide), batch88[44]'(by decide), batch97[0]'(by decide)
]
  ears := #[]
  accepted := localKeys91.contains
  exactCore := true

private def localIndex91 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038607, 3, [3, 5, 9], 18⟩, ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901559235223, 3, [3, 4, 5, 7], 15⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626081935, 2, [0, 1, 3, 5, 6], 22⟩,
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918738842255, 3, [1, 2, 3, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩,
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559038623, 3, [1, 4, 5], 30⟩, ⟨17901559038639, 2, [0, 1, 3, 5, 9], 29⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559046799, 2, [1, 4, 5, 9], 28⟩, ⟨17901559243415, 2, [3, 4, 5, 6, 7], 27⟩,
  ⟨17901559505559, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901559562895, 2, [0, 1, 3, 5, 7], 26⟩, ⟨17901575758471, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901575815831, 3, [3, 4, 5], 25⟩, ⟨17901576012423, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩,
  ⟨17901592593039, 3, [3, 5, 9], 25⟩, ⟨17901592789655, 3, [3, 5, 6, 7], 27⟩, ⟨17901593117207, 3, [3, 5, 6, 7], 23⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17903706522255, 2, [2, 3, 5, 7, 9], 22⟩, ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩,
  ⟨17905854005903, 2, [0, 1, 3, 5, 7], 21⟩, ⟨17905854202519, 3, [3, 4, 5, 7], 37⟩, ⟨17910148973199, 2, [3, 5, 7, 9], 20⟩, ⟨17910148981271, 3, [0, 4, 7], 23⟩, ⟨17910149169815, 2, [3, 4, 5, 7, 9], 20⟩, ⟨17914443940375, 3, [0, 3, 7, 9], 29⟩,
  ⟨17918738850455, 2, [3, 4, 5, 6, 7], 19⟩, ⟨17918739104407, 3, [3, 4, 5, 7], 19⟩, ⟨17927328842263, 3, [0, 3, 7, 9], 17⟩, ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨19001070862999, 3, [3, 5, 7, 8], 19⟩, ⟨19026840404503, 3, [0, 2, 7, 9], 23⟩,
  ⟨20100582490775, 2, [0, 5, 7, 8], 16⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20104877195927, 3, [0, 6, 7], 23⟩, ⟨20109172163223, 3, [3, 4, 6, 7], 21⟩, ⟨21217273725463, 3, [0, 5, 7], 19⟩,
  ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩, ⟨23399117636119, 3, [0, 2, 5, 7], 17⟩, ⟨23416296981015, 3, [0, 2, 7, 9], 17⟩, ⟨24498628739735, 3, [0, 2, 7, 8], 21⟩, ⟨26697685615127, 3, [3, 6, 7, 8], 16⟩, ⟨26714831864471, 2, [0, 2, 7, 8, 9], 14⟩,
  ⟨27797163688471, 3, [0, 3, 8], 15⟩, ⟨31095732060695, 3, [0, 7, 8], 19⟩, ⟨19001070674567, 3, [0, 3, 7, 8], 30⟩, ⟨19005365633687, 3, [0, 2, 5, 9], 25⟩, ⟨20100582302359, 2, [0, 3, 4, 5, 6], 17⟩, ⟨20117762163351, 3, [0, 3, 7], 17⟩,
  ⟨21200093921943, 3, [2, 3, 8], 19⟩, ⟨22299605557911, 3, [3, 4, 7, 8], 21⟩, ⟨22299605746327, 3, [3, 4, 5, 7], 19⟩, ⟨22299606074007, 3, [0, 3, 5, 7], 23⟩, ⟨26697652069015, 2, [3, 4, 6, 7, 8], 15⟩, ⟨26697652585111, 3, [3, 5, 7, 8], 17⟩,
  ⟨28896675316375, 3, [0, 3, 8], 15⟩, ⟨31095698571927, 3, [0, 3, 7, 8], 21⟩, ⟨20117762621975, 2, [3, 4, 5, 7, 8], 18⟩
]

private theorem localIndexSound91 : checkSeedIndex localPlan91 localIndex91 = true :=
  index_of_summary_map localPlan91 (by decide +kernel)

private def localTags91 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 398736252230579359923601676138264927695092068483705471009, 4501768588412062317649730564732319282699503715050258474, 4501768588389761572451199941590707802488440857533616195,
  3735507664131264550245561435456002144460727815864258613, 4022860808711173312731500928924948748693260718844739624, 395958595293683207445781570011357694948457054848758513707, 393372517837548747217904472919707204820401243502741622830,
  396922408855606649887710303724768609698032220755247042608, 3735507572652208823695905105195982795288612504625287213, 4022860808666585433629116520228772879916846433549484072, 3831295851488200608728771591380017174053431519667486763,
  4118643150061583548229389642907902492823996461119832105, 3831295851486814638497725603969202856580549507724083247, 395102544184319052129784335922022930957591740383404621865, 3927078284404074068174510350563953649944489787651330075,
  397018207364930415912192718863138959552597877206037495850, 3933105609036897191767922379260960375366666677521944636, 3831295851486814638487341010253343069081661274808057898, 3927078284405469587553841729858266064286291332952621097,
  2496331117149755191807208251580105469600972726761881642, 3160818821779622307883271846162133533391592125240049695, 395862811490698760455184091922478826324861078566624231458, 2394559359065967567426503767972963203736602158731235367,
  398448909316667004061216497447142603991138299222454894618, 394048931577315385021394225251974704396806600925426356285, 3065036388862362857052744223633632370134420636574879761, 392420653603621439012315318485168692149744293175432970273,
  17648289976336
]

private theorem localCoverage91 :
    indexedCliqueCoverage localPlan91 localIndex91 17901559038599 34976319759039 localTags91 = true := by decide +kernel

theorem localCovered91 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559038599 x) (upper : packedSubset x 34976319759039)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan91 localIndex91 localIndexSound91
    localCoverage91 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows91 kept (equal rfl ▸ correct) noClique

private def localKeys92 : List Nat := [17901559038871, 17901559563159, 17901592593303, 17910148973463, 17910182527895, 17918738908055, 17918739432343, 19001070666647, 19001104221079, 19009660601239, 19009694155671, 22299605549975, 22299639104407, 22308195484567, 22308229038999, 23399117177751, 23399150732183, 23407707112343, 23407740666775]

private def localRows92 : List LiftReceipt := [liftRows54[13]'(by decide), liftRows54[30]'(by decide), liftRows54[22]'(by decide), liftRows54[18]'(by decide), liftRows54[26]'(by decide), liftRows54[17]'(by decide), liftRows54[31]'(by decide), liftRows54[15]'(by decide), liftRows54[24]'(by decide), liftRows54[20]'(by decide), liftRows54[28]'(by decide), liftRows54[14]'(by decide), liftRows54[23]'(by decide), liftRows54[19]'(by decide), liftRows54[27]'(by decide), liftRows54[16]'(by decide), liftRows54[25]'(by decide), liftRows54[21]'(by decide), liftRows54[29]'(by decide)]

private theorem alignedRows92 :
    localRows92.map (fun row => row.record.core) = localKeys92 := by rfl

private def localPlan92 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[5]'(by decide), batch0[9]'(by decide), batch0[26]'(by decide), batch0[32]'(by decide), batch0[54]'(by decide), batch0[57]'(by decide),
  batch1[0]'(by decide), batch1[7]'(by decide), batch1[33]'(by decide), batch1[49]'(by decide), batch1[50]'(by decide), batch2[1]'(by decide),
  batch2[2]'(by decide), batch2[60]'(by decide), batch3[42]'(by decide), batch6[50]'(by decide), batch8[10]'(by decide), batch9[8]'(by decide),
  batch15[21]'(by decide), batch15[22]'(by decide), batch17[49]'(by decide), batch18[2]'(by decide), batch18[38]'(by decide), batch19[47]'(by decide),
  batch27[30]'(by decide), batch34[24]'(by decide), batch35[33]'(by decide), batch35[48]'(by decide), batch37[63]'(by decide), batch38[56]'(by decide),
  batch39[2]'(by decide), batch41[7]'(by decide), batch47[8]'(by decide), batch58[29]'(by decide), batch64[15]'(by decide), batch75[32]'(by decide),
  batch76[42]'(by decide), batch78[40]'(by decide), batch81[25]'(by decide)
]
  ears := #[]
  accepted := localKeys92.contains
  exactCore := true

private def localIndex92 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038607, 3, [3, 5, 9], 18⟩, ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901626081935, 2, [0, 1, 3, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918738842255, 3, [1, 2, 3, 9], 25⟩,
  ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨18451314786959, 3, [2, 3, 8], 28⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981519, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559038639, 2, [0, 1, 3, 5, 9], 29⟩,
  ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559562895, 2, [0, 1, 3, 5, 7], 26⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901592593039, 3, [3, 5, 9], 25⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩,
  ⟨17903706456975, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17905854005903, 2, [0, 1, 3, 5, 7], 21⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17910148973199, 2, [3, 5, 7, 9], 20⟩,
  ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20109172163223, 3, [3, 4, 6, 7], 21⟩, ⟨20117762097943, 3, [0, 7, 9], 23⟩, ⟨22316785353495, 3, [0, 3, 7, 9], 19⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩,
  ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨17901559038623, 3, [1, 2, 5, 9], 42⟩, ⟨17901593117463, 3, [3, 5, 6, 7], 31⟩, ⟨17905854006167, 3, [0, 3, 5, 9], 27⟩, ⟨17927328777111, 3, [0, 3, 7, 9], 35⟩, ⟨19001071190807, 3, [0, 3, 5], 17⟩,
  ⟨19018250470295, 3, [3, 7, 8, 9], 25⟩, ⟨20100582294295, 3, [0, 3, 9], 23⟩, ⟨22299606008727, 3, [0, 3, 5, 7], 27⟩
]

private theorem localIndexSound92 : checkSeedIndex localPlan92 localIndex92 = true :=
  index_of_summary_map localPlan92 (by decide +kernel)

private def localTags92 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395096575321024261556492905535836947025646669819285733409, 3741479359776790982806125739467524647049863464753893413, 3735507663796749629042141154489503947361394937945456680,
  4022860808265157047631420782335544826463405244953460776, 393953149145156353629551906897778872561364523732083605547, 395096575321022872183557613325251302651972307392678264858, 395192356292328379610140302225033841350771557943615619115,
  4124579769844831989105162162487514837863935885062967333, 394815161719342372837927367711360534082144189016688820271, 3160818821779622307883271851109057876571938436000649240, 4022860808510475474460452166154570909216182173727916066,
  395006754353484992873092333052394738027712102899586043939, 393474231134675006013894613319797575581421273016330096667, 3256601254607680139049144342970379946981235082668605444, 392420646296090948890332876090084500920941281327311749159,
  17725599191049
]

private theorem localCoverage92 :
    indexedCliqueCoverage localPlan92 localIndex92 17901559038855 34976319759295 localTags92 = true := by decide +kernel

theorem localCovered92 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559038855 x) (upper : packedSubset x 34976319759295)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan92 localIndex92 localIndexSound92
    localCoverage92 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows92 kept (equal rfl ▸ correct) noClique

private def localKeys93 : List Nat := [17901559038543]

private def localRows93 : List LiftReceipt := [liftRows55[0]'(by decide)]

private theorem alignedRows93 :
    localRows93.map (fun row => row.record.core) = localKeys93 := by rfl

private def localPlan93 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[4]'(by decide), batch0[33]'(by decide), batch0[59]'(by decide), batch1[18]'(by decide), batch1[29]'(by decide), batch1[47]'(by decide),
  batch1[61]'(by decide), batch1[62]'(by decide), batch1[63]'(by decide), batch2[3]'(by decide), batch2[6]'(by decide), batch2[7]'(by decide),
  batch2[30]'(by decide), batch2[31]'(by decide), batch2[59]'(by decide), batch3[11]'(by decide), batch3[40]'(by decide), batch3[41]'(by decide),
  batch6[49]'(by decide), batch7[4]'(by decide), batch8[5]'(by decide), batch8[9]'(by decide), batch15[40]'(by decide), batch17[48]'(by decide),
  batch19[46]'(by decide), batch27[44]'(by decide), batch30[29]'(by decide), batch36[51]'(by decide), batch41[6]'(by decide)
]
  ears := #[]
  accepted := localKeys93.contains
  exactCore := true

private def localIndex93 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038551, 3, [0, 2, 3, 9], 25⟩, ⟨17901626147343, 3, [9], 29⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩, ⟨20100582294031, 3, [2, 3, 8], 19⟩, ⟨26697652060687, 3, [1, 5, 8], 17⟩, ⟨17901558981335, 3, [1, 4, 9], 33⟩,
  ⟨17901559038559, 3, [1, 4, 5], 30⟩, ⟨17901559038575, 2, [0, 1, 3, 5, 9], 29⟩, ⟨17901559038583, 3, [0, 3, 5, 9], 47⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038799, 3, [1, 3, 5, 9], 35⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩,
  ⟨17901559046735, 3, [1, 4, 5, 9], 24⟩, ⟨17901559046743, 2, [1, 4, 5, 9], 28⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901559300687, 2, [0, 1, 3, 5, 7], 27⟩, ⟨17901559562831, 3, [1, 3, 5, 7], 33⟩, ⟨17901559562839, 3, [0, 1, 3, 5], 37⟩,
  ⟨17901575750231, 3, [3, 5, 8], 26⟩, ⟨17901575815759, 2, [0, 4, 5, 9], 25⟩, ⟨17901592535567, 2, [0, 1, 3, 4, 6], 24⟩, ⟨17901592592975, 2, [1, 2, 3, 5, 9], 24⟩, ⟨17903706522191, 2, [1, 3, 5, 7, 9], 22⟩, ⟨17905854005839, 3, [1, 2, 5, 9], 29⟩,
  ⟨17910148973135, 2, [0, 1, 3, 7, 9], 20⟩, ⟨18451314852431, 2, [1, 5, 7, 8], 18⟩, ⟨19001070666319, 3, [3, 5, 7], 23⟩, ⟨22299605549647, 3, [1, 3, 5, 7], 33⟩, ⟨17901559038559, 3, [1, 4, 5, 7], 46⟩
]

private theorem localIndexSound93 : checkSeedIndex localPlan93 localIndex93 = true :=
  index_of_summary_map localPlan93 (by decide +kernel)

private def localTags93 : Array Nat :=
  #[
  393665803307503401293142830613939526523408050892856360967, 3065036388862362857052744223633632370134420636574421005, 394815154502733404117121046193192574400553931222735257633, 1819864853487477749171863155052012229378289500843806745,
  4405930526064277886560941799313876465811844424764293144, 1819864762097626364784643439009141757222442494408790027, 24181362755148253212459071760432065675288
]

private theorem localCoverage93 :
    indexedCliqueCoverage localPlan93 localIndex93 17901559038535 34976319759359 localTags93 = true := by decide +kernel

theorem localCovered93 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559038535 x) (upper : packedSubset x 34976319759359)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan93 localIndex93 localIndexSound93
    localCoverage93 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows93 kept (equal rfl ▸ correct) noClique

private def localKeys94 : List Nat := [17901559042575, 17901559042583, 17901559042711, 17901559042831, 17901559042839, 17901559042967, 17910148977175, 17910148977303, 17910148977431, 17910148977559, 17918738911767, 22299605553679, 22299605553687, 22299605553815, 22299605553943, 22299605554071, 22308195488279, 22308195488407, 22308195488535, 22308195488663, 26697652064791]

private def localRows94 : List LiftReceipt := [liftRows55[7]'(by decide), liftRows55[1]'(by decide), liftRows55[14]'(by decide), liftRows55[13]'(by decide), liftRows55[9]'(by decide), liftRows55[18]'(by decide), liftRows55[5]'(by decide), liftRows55[16]'(by decide), liftRows55[11]'(by decide), liftRows55[20]'(by decide), liftRows55[4]'(by decide), liftRows55[8]'(by decide), liftRows55[3]'(by decide), liftRows55[15]'(by decide), liftRows55[10]'(by decide), liftRows55[19]'(by decide), liftRows55[6]'(by decide), liftRows55[17]'(by decide), liftRows55[12]'(by decide), liftRows55[21]'(by decide), liftRows55[2]'(by decide)]

private theorem alignedRows94 :
    localRows94.map (fun row => row.record.core) = localKeys94 := by rfl

private def localPlan94 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[33]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[59]'(by decide), batch1[18]'(by decide),
  batch1[29]'(by decide), batch1[33]'(by decide), batch1[50]'(by decide), batch2[2]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide),
  batch2[22]'(by decide), batch2[23]'(by decide), batch2[24]'(by decide), batch2[27]'(by decide), batch2[28]'(by decide), batch2[34]'(by decide),
  batch2[38]'(by decide), batch2[39]'(by decide), batch2[60]'(by decide), batch3[2]'(by decide), batch3[9]'(by decide), batch3[15]'(by decide),
  batch3[16]'(by decide), batch3[28]'(by decide), batch3[30]'(by decide), batch3[38]'(by decide), batch3[45]'(by decide), batch3[46]'(by decide),
  batch3[54]'(by decide), batch6[50]'(by decide), batch6[57]'(by decide), batch7[2]'(by decide), batch7[6]'(by decide), batch7[7]'(by decide),
  batch7[10]'(by decide), batch7[11]'(by decide), batch8[7]'(by decide), batch8[8]'(by decide), batch8[11]'(by decide), batch8[15]'(by decide),
  batch8[16]'(by decide), batch9[7]'(by decide), batch9[8]'(by decide), batch9[12]'(by decide), batch9[26]'(by decide), batch15[22]'(by decide),
  batch15[32]'(by decide), batch15[38]'(by decide), batch15[39]'(by decide), batch15[42]'(by decide), batch15[43]'(by decide), batch15[44]'(by decide),
  batch15[48]'(by decide), batch15[49]'(by decide), batch17[42]'(by decide), batch17[43]'(by decide), batch17[47]'(by decide), batch17[50]'(by decide),
  batch17[52]'(by decide), batch17[53]'(by decide), batch19[44]'(by decide), batch19[45]'(by decide), batch19[48]'(by decide), batch19[51]'(by decide),
  batch19[53]'(by decide), batch20[2]'(by decide), batch21[32]'(by decide), batch21[45]'(by decide), batch27[30]'(by decide), batch27[34]'(by decide),
  batch27[35]'(by decide), batch27[36]'(by decide), batch27[45]'(by decide), batch27[46]'(by decide), batch27[47]'(by decide), batch27[50]'(by decide),
  batch27[51]'(by decide), batch30[27]'(by decide), batch30[28]'(by decide), batch30[30]'(by decide), batch30[32]'(by decide), batch30[33]'(by decide),
  batch33[34]'(by decide), batch33[37]'(by decide), batch36[50]'(by decide), batch36[52]'(by decide), batch38[56]'(by decide), batch38[62]'(by decide),
  batch39[2]'(by decide), batch41[7]'(by decide), batch41[12]'(by decide), batch41[17]'(by decide), batch41[18]'(by decide), batch41[19]'(by decide),
  batch42[5]'(by decide), batch42[6]'(by decide), batch42[7]'(by decide), batch42[19]'(by decide), batch62[6]'(by decide), batch62[13]'(by decide),
  batch62[14]'(by decide), batch62[15]'(by decide), batch62[17]'(by decide), batch64[25]'(by decide), batch76[31]'(by decide), batch82[55]'(by decide),
  batch85[20]'(by decide), batch86[55]'(by decide), batch88[40]'(by decide), batch88[46]'(by decide)
]
  ears := #[]
  accepted := localKeys94.contains
  exactCore := true

private def localIndex94 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626147343, 3, [9], 29⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩, ⟨20100582294031, 3, [2, 3, 8], 19⟩,
  ⟨26697652060687, 3, [1, 5, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038751, 3, [1, 3, 5, 9], 33⟩, ⟨17901559038767, 2, [0, 1, 3, 5, 9], 29⟩,
  ⟨17901559042591, 3, [1, 5, 9], 26⟩, ⟨17901559042607, 3, [1, 4, 5, 9], 15⟩, ⟨17901559042615, 3, [0, 4, 5, 9], 17⟩, ⟨17901559042703, 3, [3, 5, 6, 7], 43⟩, ⟨17901559046703, 2, [0, 1, 4, 5, 9], 28⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩,
  ⟨17901559050767, 3, [1, 4, 9], 28⟩, ⟨17901559050775, 3, [0, 4, 9], 17⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩, ⟨17901559304719, 3, [1, 4, 5, 9], 22⟩,
  ⟨17901559304727, 3, [0, 4, 5, 7], 17⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901559562799, 2, [1, 3, 4, 5, 7], 26⟩, ⟨17901559566863, 3, [1, 3, 5, 9], 29⟩, ⟨17901559566871, 3, [0, 3, 5, 9], 23⟩,
  ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901575815727, 3, [4, 5, 8], 32⟩, ⟨17901575815951, 3, [4, 5, 9], 39⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩,
  ⟨17901575819791, 3, [4, 5, 9], 39⟩, ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901592592943, 3, [1, 3, 9], 31⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901592593167, 3, [3, 5, 9], 25⟩, ⟨17901592597007, 2, [1, 3, 5, 9], 24⟩,
  ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626151447, 3, [0, 3, 4, 9], 24⟩, ⟨17901626610199, 3, [0, 8, 9], 30⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩,
  ⟨17903706460823, 3, [0, 7, 9], 23⟩, ⟨17903706522159, 2, [1, 4, 5, 7, 9], 22⟩, ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩, ⟨17903706522383, 2, [1, 3, 5, 7, 9], 22⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩,
  ⟨17903706526223, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17903706526231, 3, [0, 7, 9], 23⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905854005807, 2, [0, 1, 5, 7, 9], 21⟩, ⟨17905854006031, 3, [1, 3, 5, 9], 37⟩,
  ⟨17905854009871, 2, [0, 1, 3, 7, 9], 21⟩, ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩, ⟨17910148973103, 2, [1, 3, 4, 7, 9], 20⟩, ⟨17910148973111, 3, [0, 7, 9], 21⟩, ⟨17910148973327, 3, [5, 7, 9], 31⟩, ⟨17910148977167, 3, [1, 6, 7, 9], 35⟩,
  ⟨17910148981271, 3, [0, 4, 7], 23⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨17918738850455, 2, [3, 4, 5, 6, 7], 19⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩,
  ⟨18451314791063, 3, [0, 4, 9], 19⟩, ⟨18451314791191, 3, [0, 4, 6], 19⟩, ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18176436945679, 3, [1, 5, 9], 24⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18176436949519, 3, [0, 4, 7], 24⟩,
  ⟨18451314856471, 3, [0, 4, 9], 19⟩, ⟨19001070666287, 2, [1, 3, 5, 7], 17⟩, ⟨19001070666295, 3, [0, 5, 7], 25⟩, ⟨19001070666511, 3, [3, 5, 7], 23⟩, ⟨19001070670351, 2, [1, 3, 5, 9], 17⟩, ⟨19001070670359, 3, [0, 3, 8], 19⟩,
  ⟨20100582294071, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨22299605549615, 3, [1, 4, 5, 7], 28⟩, ⟨22299605549839, 3, [0, 1, 3, 7], 19⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨26697651999511, 3, [0, 6, 8], 15⟩,
  ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨17901559038623, 3, [1, 2, 5, 9], 42⟩, ⟨17901559042871, 3, [0, 4, 5, 9], 25⟩, ⟨17901559050783, 3, [1, 2, 5, 9], 33⟩, ⟨17901559050807, 3, [0, 4, 5], 30⟩, ⟨17901559046927, 3, [1, 3, 5, 9], 35⟩,
  ⟨17901559304735, 3, [1, 4, 5], 30⟩, ⟨17901559304975, 2, [1, 3, 4, 5, 9], 28⟩, ⟨17901559304983, 3, [0, 4, 5, 9], 25⟩, ⟨17901559575063, 3, [0, 3, 5, 9], 33⟩, ⟨17918738846615, 3, [0, 5, 6, 7], 25⟩, ⟨17918738911799, 3, [0, 5, 7, 9], 39⟩,
  ⟨17918738911895, 3, [0, 3, 7, 9], 25⟩, ⟨17918738912023, 3, [0, 3, 7, 9], 23⟩, ⟨17918738919959, 2, [0, 3, 4, 7, 9], 20⟩, ⟨17927328846359, 3, [0, 3, 7, 9], 31⟩, ⟨19009660539671, 3, [0, 3, 8, 9], 23⟩, ⟨22316785422871, 3, [0, 3, 7, 9], 27⟩,
  ⟨26697652064919, 3, [0, 3, 9], 15⟩, ⟨26714831933975, 3, [0, 8, 9], 19⟩, ⟨31095698510487, 3, [3, 8, 9], 17⟩, ⟨31095698575895, 3, [0, 6, 8], 19⟩
]

private theorem localIndexSound94 : checkSeedIndex localPlan94 localIndex94 = true :=
  index_of_summary_map localPlan94 (by decide +kernel)

private def localTags94 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 4118650457702180515966009813121184877653174290246271007, 402759053025352316475349348461002924940753481234675335215, 392989393952332275003314886162919627525662146789735993451,
  395868802186043989401771153426749401145158514440049459243, 2969248110027757063384223437281335354569588197754994712, 397592887438539844812988817608067753284720530903714037792, 3160818821779622307883271846162057883294990301659795458,
  392324910632519523166854418285198578017995856440096915490, 3160818821779622307883271846162057882137283658028093477, 396060365590265368607666103926962438943106936703726059554, 3831295851486814617343983044943342565509482891376660517,
  395868797800580143664113744405235493697928842622991728681, 3065036388862362857052744223633632370134420636580057113, 392893612981029538496108342502723717916578761400477941793, 1825865779678682592688864865556045445519300292619931653,
  1251165336659193298982910778943274794082901544339570712, 3927078284404074068174510350563953649944489787382759442, 395964523235870180890045311315062599252046620449089323050, 392420697449897099563911901744355618626871944428629200929,
  401232615499783888952780097009945082604635016124910604326, 2969248110027757063383897408405693854028420031537414207, 4501768589192588399598302374685993660303764257817821216, 4501768496800599000376152045404254291229163288840704090,
  396347711427247898305087944481245378099520910596888006663, 2298771171955729099764111762467496311118137680966717475, 401130744359722566298093458280334037353195304982426026009, 394719420299749288935685965602025235104874009309810462759,
  3160818821779622307883271846162057882137265992552943633, 399508536093272312426394648658308614838571159002110427170, 484907337208958238941746522654940423819007868404764676, 2394559359065967566777140790297240270102682377402650634,
  402663272054048198421701951771805954246089831808459800602, 4022860717232131899340712837664505704451998335516999723, 396922413332683359566328817822639844448754194934506913835, 3065036388862362857052744223633708076730949332139380780,
  397688675717374451967787132186265618781277765991881900065, 383128363096003254377566863493909788957975295589879859, 3256601254607680139049144342970379946981235082668605486, 400274789711561360601718746524005972283850907359304482855,
  4501768587363927293318791277080064761946598614600257606, 394240502289535570338780246113408235145890622802633232391, 77237674580268599021576
]

private theorem localCoverage94 :
    indexedCliqueCoverage localPlan94 localIndex94 17901559042567 34976319763391 localTags94 = true := by decide +kernel

theorem localCovered94 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559042567 x) (upper : packedSubset x 34976319763391)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan94 localIndex94 localIndexSound94
    localCoverage94 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows94 kept (equal rfl ▸ correct) noClique

private def localKeys95 : List Nat := []

private def localRows95 : List LiftReceipt := []

private theorem alignedRows95 :
    localRows95.map (fun row => row.record.core) = localKeys95 := by rfl

private def localPlan95 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[3]'(by decide), batch2[7]'(by decide), batch2[25]'(by decide), batch2[26]'(by decide), batch41[6]'(by decide), batch41[13]'(by decide)
]
  ears := #[]
  accepted := localKeys95.contains
  exactCore := true

private def localIndex95 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559042639, 3, [1, 3, 5, 9], 33⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559038559, 3, [1, 4, 5, 7], 46⟩, ⟨17901559042895, 3, [1, 5, 6, 7], 35⟩
]

private theorem localIndexSound95 : checkSeedIndex localPlan95 localIndex95 = true :=
  index_of_summary_map localPlan95 (by decide +kernel)

private def localTags95 : Array Nat :=
  #[
  4405930526064277205969921083065038220671411556064952327, 24181316024075483316497067930253114281985
]

private theorem localCoverage95 :
    indexedCliqueCoverage localPlan95 localIndex95 17901559042631 34976319763455 localTags95 = true := by decide +kernel

theorem localCovered95 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559042631 x) (upper : packedSubset x 34976319763455)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan95 localIndex95 localIndexSound95
    localCoverage95 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows95 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys96 : List Nat := [17901559040535, 17901559040663, 17901559040791, 17901559048727, 17901559302679, 17905854007831, 17905854008087, 17910148975127, 17918738909719, 17918738909847, 17918738909975, 17918738917911, 17918739171863, 19001070668311, 20100582296087, 22299605551639, 22299605551767, 22299605551895, 22299605813783, 22316785420823, 22316785420951, 26697652062743, 26697652062871]

private def localRows96 : List LiftReceipt := [liftRows55[22]'(by decide), liftRows56[8]'(by decide), liftRows56[4]'(by decide), liftRows56[2]'(by decide), liftRows55[31]'(by decide), liftRows55[30]'(by decide), liftRows56[7]'(by decide), liftRows55[29]'(by decide), liftRows55[27]'(by decide), liftRows56[11]'(by decide), liftRows56[6]'(by decide), liftRows56[3]'(by decide), liftRows56[1]'(by decide), liftRows55[26]'(by decide), liftRows55[25]'(by decide), liftRows55[24]'(by decide), liftRows56[10]'(by decide), liftRows56[5]'(by decide), liftRows56[0]'(by decide), liftRows55[28]'(by decide), liftRows56[12]'(by decide), liftRows55[23]'(by decide), liftRows56[9]'(by decide)]

private theorem alignedRows96 :
    localRows96.map (fun row => row.record.core) = localKeys96 := by rfl

private def localPlan96 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[7]'(by decide), batch0[14]'(by decide), batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide),
  batch0[54]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide), batch2[2]'(by decide),
  batch2[3]'(by decide), batch2[7]'(by decide), batch2[16]'(by decide), batch2[17]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide),
  batch2[20]'(by decide), batch2[21]'(by decide), batch2[37]'(by decide), batch2[63]'(by decide), batch3[14]'(by decide), batch3[22]'(by decide),
  batch3[23]'(by decide), batch3[25]'(by decide), batch3[35]'(by decide), batch6[53]'(by decide), batch6[55]'(by decide), batch6[63]'(by decide),
  batch7[9]'(by decide), batch7[20]'(by decide), batch7[22]'(by decide), batch7[27]'(by decide), batch8[8]'(by decide), batch8[14]'(by decide),
  batch8[63]'(by decide), batch9[8]'(by decide), batch9[11]'(by decide), batch9[13]'(by decide), batch9[25]'(by decide), batch15[26]'(by decide),
  batch15[28]'(by decide), batch15[39]'(by decide), batch15[47]'(by decide), batch17[56]'(by decide), batch17[57]'(by decide), batch17[58]'(by decide),
  batch17[59]'(by decide), batch18[3]'(by decide), batch18[50]'(by decide), batch19[45]'(by decide), batch19[53]'(by decide), batch19[63]'(by decide),
  batch20[2]'(by decide), batch20[38]'(by decide), batch21[12]'(by decide), batch21[13]'(by decide), batch21[25]'(by decide), batch22[22]'(by decide),
  batch27[31]'(by decide), batch27[32]'(by decide), batch27[40]'(by decide), batch27[47]'(by decide), batch27[49]'(by decide), batch30[28]'(by decide),
  batch30[50]'(by decide), batch31[32]'(by decide), batch32[26]'(by decide), batch32[47]'(by decide), batch33[34]'(by decide), batch33[54]'(by decide),
  batch35[18]'(by decide), batch35[37]'(by decide), batch35[48]'(by decide), batch35[49]'(by decide), batch37[46]'(by decide), batch37[47]'(by decide),
  batch37[63]'(by decide), batch39[2]'(by decide), batch39[10]'(by decide), batch39[63]'(by decide), batch40[1]'(by decide), batch40[41]'(by decide),
  batch41[9]'(by decide), batch41[10]'(by decide), batch42[4]'(by decide), batch46[0]'(by decide), batch47[48]'(by decide), batch58[26]'(by decide),
  batch58[30]'(by decide), batch59[61]'(by decide), batch59[62]'(by decide), batch62[50]'(by decide), batch64[24]'(by decide), batch75[19]'(by decide),
  batch75[20]'(by decide), batch75[22]'(by decide), batch75[27]'(by decide), batch76[34]'(by decide), batch78[40]'(by decide), batch78[41]'(by decide),
  batch78[43]'(by decide), batch80[36]'(by decide), batch81[3]'(by decide), batch82[44]'(by decide), batch82[61]'(by decide), batch84[37]'(by decide),
  batch84[54]'(by decide), batch85[23]'(by decide), batch88[21]'(by decide), batch88[39]'(by decide), batch88[45]'(by decide)
]
  ears := #[]
  accepted := localKeys96.contains
  exactCore := true

private def localIndex96 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901559040527, 3, [1, 4, 9], 25⟩, ⟨17901559499287, 3, [0, 3, 4, 5], 19⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩,
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040543, 3, [1, 5, 9], 33⟩, ⟨17901559040567, 3, [0, 4, 5, 9], 17⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559048719, 3, [1, 4, 9], 33⟩, ⟨17901559237271, 3, [0, 3, 4, 5], 19⟩, ⟨17901559302671, 3, [1, 5, 9], 33⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559507479, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901575752343, 3, [3, 6, 8], 26⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575760407, 2, [0, 1, 3, 4, 6], 25⟩,
  ⟨17901575817751, 3, [4, 5, 6], 25⟩, ⟨17901576012423, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576276487, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩,
  ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626149399, 3, [3, 6, 7, 8], 17⟩, ⟨17901626155543, 2, [3, 4, 6, 7, 8], 23⟩, ⟨17901626608151, 2, [3, 5, 6, 7, 8], 23⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩,
  ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854202519, 3, [3, 4, 5, 7], 37⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩,
  ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905854466583, 3, [0, 3, 5, 9], 41⟩, ⟨17905921051159, 3, [0, 6, 9], 24⟩, ⟨17910148973111, 3, [0, 7, 9], 21⟩, ⟨17910148981271, 3, [0, 4, 7], 23⟩, ⟨17910149169815, 2, [3, 4, 5, 7, 9], 20⟩,
  ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨17910216081943, 3, [0, 3, 4], 22⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17914443876887, 3, [3, 6, 7, 9], 21⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩,
  ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451314797079, 3, [0, 2, 4], 19⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451314854423, 3, [0, 7, 8], 22⟩, ⟨19001070666295, 3, [0, 5, 7], 25⟩,
  ⟨19001071387159, 3, [0, 2, 5, 7], 21⟩, ⟨19001137775127, 3, [3, 7, 8], 18⟩, ⟨19005365570071, 3, [0, 3, 9], 23⟩, ⟨19018250471959, 3, [0, 7, 8, 9], 21⟩, ⟨20100582294071, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩,
  ⟨20104877197847, 3, [3, 6, 7], 18⟩, ⟨20109172228631, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20117762097943, 3, [0, 7, 9], 23⟩, ⟨20117762099735, 3, [0, 3, 4, 7], 21⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900453399, 3, [3, 5, 9], 19⟩,
  ⟨22316785353495, 3, [0, 3, 7, 9], 19⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩, ⟨26714831864471, 2, [0, 2, 7, 8, 9], 14⟩, ⟨26714831866391, 2, [0, 2, 7, 8, 9], 14⟩, ⟨27797163688471, 3, [0, 3, 8], 15⟩,
  ⟨17901559040823, 3, [0, 4, 5, 9], 25⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901559302935, 3, [0, 4, 5, 7], 21⟩, ⟨17901575817767, 3, [0, 4, 9], 26⟩, ⟨17901626147607, 3, [0, 5, 6], 30⟩, ⟨17905853942327, 3, [0, 3, 7, 9], 45⟩,
  ⟨17905854007959, 3, [0, 3, 5, 9], 29⟩, ⟨17910148975255, 3, [0, 3, 4, 7], 32⟩, ⟨17910148975383, 3, [0, 3, 4, 7], 25⟩, ⟨17918806016535, 3, [0, 4, 7], 21⟩, ⟨17927328844311, 3, [0, 3, 7, 9], 23⟩, ⟨19001070668439, 3, [0, 3, 4, 5], 21⟩,
  ⟨19001070668567, 3, [0, 3, 9], 23⟩, ⟨19001070674455, 2, [0, 3, 4, 8], 18⟩, ⟨19001070930455, 3, [0, 5, 7, 8], 23⟩, ⟨19009660602903, 3, [0, 3, 8], 19⟩, ⟨20100582294295, 3, [0, 3, 9], 23⟩, ⟨20100582296215, 3, [0, 2, 3], 21⟩,
  ⟨20100582304279, 2, [0, 2, 3, 4, 6], 17⟩, ⟨21200093923863, 3, [0, 4, 8], 17⟩, ⟨22299605559831, 3, [3, 4, 7, 8], 21⟩, ⟨22308195486231, 3, [0, 3, 4, 7], 20⟩, ⟨22316785617431, 3, [0, 4, 5, 7], 19⟩, ⟨23399117179415, 3, [0, 3, 7, 8], 20⟩,
  ⟨24498628807191, 3, [2, 3, 7, 8], 24⟩, ⟨26697652070935, 2, [3, 4, 6, 7, 8], 15⟩, ⟨28896675318295, 2, [0, 2, 3, 6, 8], 15⟩, ⟨31095698508439, 3, [0, 2, 7, 8], 17⟩, ⟨31095698573847, 3, [0, 3, 7, 8], 21⟩
]

private theorem localIndexSound96 : checkSeedIndex localPlan96 localIndex96 = true :=
  index_of_summary_map localPlan96 (by decide +kernel)

private def localTags96 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 4501774342829449409473914780316249477146173626132660250, 4501768496800599021997206308112112845749875039127142443, 4124687920965994475921109235165135843968756594596581459,
  4501768496800599000376152045404253571805018479901409327, 4022860717232131899340382852394229811033246157358305288, 3065036480609033310868083873329381751787797542115147819, 395677243166550531682440999822538108905125738145246216225,
  398454829859712008753387902775626258298638493601662242846, 3065036388862362857052744228603602379425047602504208390, 399981404857534299646910849652740194180536379791424749601, 399125448747267921945322695382836053998754019711295557703,
  2969248110027757084719371070498677852085988182357708869, 392899624229120648611392736904728487213335182203246673952, 3065036388862362857052744223633708279647667297475891248, 401615748155705074795410497971407424276208736186369441825,
  398454927872468423814530262470034810735659069350917640254, 2298771080231360412737227899172095210254526580198281268, 397880228890905941755917931272298047582814664036206641177, 2969248110027757063384222328141461613839323380506497075,
  397497102082574708189071940494757218921277059747916349472, 1819864762097626364566891890621164668993718963126603821, 1724076483106929646393377962411308580791075987848171521, 4022860717232131899340382847367440085295850725666455571,
  3927078284405477754533151767450586557829952807365443627, 3735507572653623058646957882903371988249001982601920554, 397688665486751484883722734140708520323251054831253127208, 3160818821779622307883271846162133570285361773409734698,
  1819864762099021883930322331197307679270057780023005270, 392708091424307891010870102969928562785412978395760361496, 1724076483106929646393377957452295219216908293236330530, 4022860717232131899340382847367440085295850725666455571,
  3927078284405477073963225707981972943944195445009350699, 400945265279099292146528487047698937484541546668369838122, 3160818821779622307883271846162060539625292482314833961, 396251931917445418943296391223744227547633897934833516578,
  394049026484513188850768768150774580974241954436126806020, 393857359313787064918463863948623764173452074225062379527, 5630165881651216188824807997448
]

private theorem localCoverage96 :
    indexedCliqueCoverage localPlan96 localIndex96 17901559040519 34976319761407 localTags96 = true := by decide +kernel

theorem localCovered96 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559040519 x) (upper : packedSubset x 34976319761407)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan96 localIndex96 localIndexSound96
    localCoverage96 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows96 kept (equal rfl ▸ correct) noClique

private def localKeys97 : List Nat := [17901559044631, 17910148979223]

private def localRows97 : List LiftReceipt := [liftRows56[13]'(by decide), liftRows56[14]'(by decide)]

private theorem alignedRows97 :
    localRows97.map (fun row => row.record.core) = localKeys97 := by rfl

private def localPlan97 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[7]'(by decide), batch0[34]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide),
  batch2[2]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch2[16]'(by decide), batch2[17]'(by decide), batch2[18]'(by decide),
  batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide), batch2[37]'(by decide), batch3[4]'(by decide), batch3[9]'(by decide),
  batch3[16]'(by decide), batch3[22]'(by decide), batch3[23]'(by decide), batch3[25]'(by decide), batch3[31]'(by decide), batch6[55]'(by decide),
  batch6[58]'(by decide), batch6[59]'(by decide), batch8[8]'(by decide), batch8[14]'(by decide), batch8[63]'(by decide), batch9[7]'(by decide),
  batch9[12]'(by decide), batch15[20]'(by decide), batch15[28]'(by decide), batch15[39]'(by decide), batch15[47]'(by decide), batch17[43]'(by decide),
  batch17[44]'(by decide), batch20[2]'(by decide), batch21[25]'(by decide), batch21[45]'(by decide), batch27[31]'(by decide), batch27[37]'(by decide),
  batch30[28]'(by decide), batch30[33]'(by decide), batch33[34]'(by decide), batch33[37]'(by decide), batch41[9]'(by decide), batch41[14]'(by decide),
  batch41[15]'(by decide), batch41[21]'(by decide), batch42[7]'(by decide), batch47[43]'(by decide), batch59[62]'(by decide), batch62[16]'(by decide),
  batch81[1]'(by decide), batch85[21]'(by decide), batch93[59]'(by decide)
]
  ears := #[]
  accepted := localKeys97.contains
  exactCore := true

private def localIndex97 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901559040527, 3, [1, 4, 9], 25⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩,
  ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040543, 3, [1, 5, 9], 33⟩, ⟨17901559040567, 3, [0, 4, 5, 9], 17⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩,
  ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559048719, 3, [1, 4, 9], 33⟩, ⟨17901559241231, 3, [1, 4, 9], 28⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩,
  ⟨17901559304727, 3, [0, 4, 5, 7], 17⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩,
  ⟨17901575756303, 3, [4, 6, 8], 30⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩,
  ⟨17901626151447, 3, [0, 3, 4, 9], 24⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩,
  ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩,
  ⟨19001070666295, 3, [0, 5, 7], 25⟩, ⟨19001070670359, 3, [0, 3, 8], 19⟩, ⟨20100582294071, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨17901559040823, 3, [0, 4, 5, 9], 25⟩, ⟨17901559044759, 3, [0, 3, 5, 6], 29⟩,
  ⟨17901559044887, 3, [0, 3, 4, 9], 21⟩, ⟨17901559052823, 3, [0, 4, 6], 26⟩, ⟨17901559304983, 3, [0, 4, 5, 9], 25⟩, ⟨17901626088215, 3, [0, 3, 4, 9], 31⟩, ⟨17910148975383, 3, [0, 3, 4, 7], 25⟩, ⟨17918738913815, 3, [0, 3, 7, 9], 29⟩,
  ⟨22299605555735, 3, [0, 3, 7, 8], 20⟩, ⟨26697652066839, 2, [0, 3, 4, 8, 9], 15⟩, ⟨17910148973111, 3, [0, 3, 7, 9], 47⟩
]

private theorem localIndexSound97 : checkSeedIndex localPlan97 localIndex97 = true :=
  index_of_summary_map localPlan97 (by decide +kernel)

private def localTags97 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 397586880574929941578389927244370555075352758466226618394, 4501768496800599000376152045404253368882952232307068982, 394432062770552962050937671904190722844956700094701637635,
  394042975867600846351539701257121127316264957321393209363, 1730076039119427592492175918821043241773420071520768045, 2490341791983227017628437842859860816794023514764476435, 395964580234277926814645948974889813526955938659012968479,
  2969248110027757063384222011153858008389661565055668280, 396156145099934042476967309295550345136297795077451874336, 1245159934552319511795874395361937301195546347283222566, 383128361267337065187315704409494647484963764242153490,
  396916393314532880629849536942206051489044847093581414446, 397107945026473547822421598214827908365676793474268205108, 396724821141257075607831686696838335279077831456159633410, 392516452113902745644577276236565855150561429909703102493,
  396820583112593900941904720894641381528687960470584758299, 293345392748349107800700254924997114581639839495880810, 149164668363181870960713190775730590146906389610500
]

private theorem localCoverage97 :
    indexedCliqueCoverage localPlan97 localIndex97 17901559044615 34976319765503 localTags97 = true := by decide +kernel

theorem localCovered97 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559044615 x) (upper : packedSubset x 34976319765503)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan97 localIndex97 localIndexSound97
    localCoverage97 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows97 kept (equal rfl ▸ correct) noClique

private def localKeys98 : List Nat := [17901559039503, 17901559043599, 17901559301647]

private def localRows98 : List LiftReceipt := [liftRows56[15]'(by decide), liftRows56[17]'(by decide), liftRows56[16]'(by decide)]

private theorem alignedRows98 :
    localRows98.map (fun row => row.record.core) = localKeys98 := by rfl

private def localPlan98 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[6]'(by decide), batch0[30]'(by decide), batch0[33]'(by decide), batch0[51]'(by decide), batch0[59]'(by decide), batch1[18]'(by decide),
  batch1[29]'(by decide), batch1[40]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch2[8]'(by decide), batch2[9]'(by decide),
  batch2[10]'(by decide), batch2[11]'(by decide), batch2[12]'(by decide), batch2[13]'(by decide), batch2[14]'(by decide), batch2[15]'(by decide),
  batch2[28]'(by decide), batch2[35]'(by decide), batch2[36]'(by decide), batch3[2]'(by decide), batch3[6]'(by decide), batch3[9]'(by decide),
  batch3[13]'(by decide), batch3[15]'(by decide), batch3[26]'(by decide), batch3[38]'(by decide), batch3[44]'(by decide), batch6[57]'(by decide),
  batch6[60]'(by decide), batch7[2]'(by decide), batch7[8]'(by decide), batch7[10]'(by decide), batch7[11]'(by decide), batch7[12]'(by decide),
  batch8[5]'(by decide), batch8[7]'(by decide), batch8[12]'(by decide), batch8[13]'(by decide), batch9[8]'(by decide), batch9[10]'(by decide),
  batch15[38]'(by decide), batch15[42]'(by decide), batch15[45]'(by decide), batch15[46]'(by decide), batch17[39]'(by decide), batch17[47]'(by decide),
  batch17[51]'(by decide), batch17[52]'(by decide), batch19[44]'(by decide), batch19[49]'(by decide), batch19[50]'(by decide), batch21[32]'(by decide),
  batch21[36]'(by decide), batch27[33]'(by decide), batch27[48]'(by decide), batch30[25]'(by decide), batch30[31]'(by decide), batch33[36]'(by decide),
  batch36[53]'(by decide), batch41[8]'(by decide), batch41[20]'(by decide), batch58[39]'(by decide), batch81[0]'(by decide)
]
  ears := #[]
  accepted := localKeys98.contains
  exactCore := true

private def localIndex98 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559039511, 3, [3, 6, 7], 15⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626147343, 3, [9], 29⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩, ⟨20100582294031, 3, [2, 3, 8], 19⟩,
  ⟨26697652060687, 3, [1, 5, 8], 17⟩, ⟨17901558974007, 3, [0, 3, 4, 6], 32⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039519, 3, [1, 5, 9], 33⟩, ⟨17901559039535, 3, [1, 3, 4, 9], 22⟩,
  ⟨17901559039567, 2, [1, 2, 3, 5, 9], 30⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039631, 3, [3, 5, 6, 7], 43⟩, ⟨17901559039639, 3, [0, 3, 9], 19⟩, ⟨17901559039759, 3, [3, 5, 6, 7], 39⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩,
  ⟨17901559046703, 2, [0, 1, 4, 5, 9], 28⟩, ⟨17901559047695, 3, [1, 2, 4, 9], 24⟩, ⟨17901559047703, 3, [0, 4, 9], 19⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559243415, 2, [3, 4, 5, 6, 7], 27⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩,
  ⟨17901559301655, 3, [1, 4, 9], 33⟩, ⟨17901559304719, 3, [1, 4, 5, 9], 22⟩, ⟨17901559498263, 3, [3, 5, 9], 33⟩, ⟨17901559562799, 2, [1, 3, 4, 5, 7], 26⟩, ⟨17901559563791, 2, [1, 2, 3, 5, 9], 26⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩,
  ⟨17901575758471, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901575815727, 3, [4, 5, 8], 32⟩, ⟨17901575816711, 3, [4, 6, 8], 26⟩, ⟨17901575819791, 3, [4, 5, 9], 39⟩, ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901575823887, 3, [1, 4, 7], 28⟩,
  ⟨17901592535567, 2, [0, 1, 3, 4, 6], 24⟩, ⟨17901592592943, 3, [1, 3, 9], 31⟩, ⟨17901592593935, 3, [3, 5, 8, 9], 33⟩, ⟨17901592593943, 2, [0, 2, 3, 6, 9], 24⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626148375, 2, [0, 2, 3, 4, 9], 23⟩,
  ⟨17903706522159, 2, [1, 4, 5, 7, 9], 22⟩, ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩, ⟨17903706523151, 2, [1, 3, 7, 9], 22⟩, ⟨17903706523159, 2, [3, 6, 7, 9], 22⟩, ⟨17905853941271, 3, [3, 7, 9], 24⟩, ⟨17905854005807, 2, [0, 1, 5, 7, 9], 21⟩,
  ⟨17905854006799, 3, [5, 7, 9], 21⟩, ⟨17905854009871, 2, [0, 1, 3, 7, 9], 21⟩, ⟨17910148973103, 2, [1, 3, 4, 7, 9], 20⟩, ⟨17910148974095, 3, [1, 3, 9], 23⟩, ⟨17910148974103, 3, [3, 6, 7], 26⟩, ⟨17918738850455, 2, [3, 4, 5, 6, 7], 19⟩,
  ⟨17918738908695, 2, [0, 3, 4, 7, 9], 19⟩, ⟨18451314787863, 3, [0, 4, 8], 24⟩, ⟨18451314853391, 3, [5, 8, 9], 19⟩, ⟨19001070601751, 3, [2, 3, 8], 21⟩, ⟨19001070667279, 2, [1, 3, 5, 7], 17⟩, ⟨20100582295063, 2, [0, 3, 4, 6], 16⟩,
  ⟨22299605550607, 3, [1, 3, 4, 7], 26⟩, ⟨17901559039823, 3, [1, 2, 5, 9], 35⟩, ⟨17901559051791, 3, [1, 2, 5, 9], 33⟩, ⟨17905854006799, 3, [1, 5, 7], 26⟩, ⟨22299605550615, 3, [3, 4, 9], 17⟩
]

private theorem localIndexSound98 : checkSeedIndex localPlan98 localIndex98 = true :=
  index_of_summary_map localPlan98 (by decide +kernel)

private def localTags98 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 397784446456649252984229757655670202920181082390628270105, 1819864853688187858849809258026703800573345115185483831, 396634992958069182801630650117709003175359554121505505304,
  2298771080231360411963249405650576172407716892976943145, 4501768496800599000376152045404177440928872420400037913, 395389891482557914023212140103045275139134719660998266886, 3927078284404074068174510350563953649944489787382763548,
  396539299676840986843028718091392161814770281782612525098, 395006758829089834631508514864546625539960016369489416194, 1819864762099028009064850510460404133909432815192637459, 2298771171777319395023095934664802016263519300346249240,
  394048941808428969860758459469796804590327904404879573017, 4405930526062884770566344442081957102302942269366538250, 393755622723020923275895223509995416366222079672649056261, 2298771080232757973021206603488800346089086775352102966,
  396730845542975831154975975243392047156296619936020299801, 383128361289642553014219309635937042789227078265344043, 389129196470100534957939570439148218098328828424290350, 393564078317785603660370324266225107186269787128706240524,
  1819864762097626364784643439009141756063592405929496584, 392318919845650659802296338162863906979298907415396286488, 394815196886548508267393205752517955431783632029668282432, 394234534887072001284132888211484607092383274267380420632,
  389120518292613047371571932520293352005655749058760759, 3735507572652208823695905100241729135252973076922302469, 397209680247484732796263980763422179381976692250542407720, 3065036388862362857052744228597557694986179105159647281,
  2298771080231360433527184679206706412323395591881166873, 1825864318065540174669017208514547907906860321013891097, 395868743725911591207742775324526379868421362661430198296, 772248787856490755404628508901072492596474426848645151,
  3065036388862362857052744223633632370134420816694345731, 395102550030994625170424280483150857846004399152465838113, 3735507572652208823695905100241729135252973077191266330, 394815192501196167616847535947429566851495522826504306728,
  393282674946528760849612737271985880551137299337788723221, 287354608179225293945661824436631860276764062161305607, 1864276342397108879364
]

private theorem localCoverage98 :
    indexedCliqueCoverage localPlan98 localIndex98 17901559039495 34976319764479 localTags98 = true := by decide +kernel

theorem localCovered98 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559039495 x) (upper : packedSubset x 34976319764479)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan98 localIndex98 localIndexSound98
    localCoverage98 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows98 kept (equal rfl ▸ correct) noClique

private def localKeys99 : List Nat := []

private def localRows99 : List LiftReceipt := []

private theorem alignedRows99 :
    localRows99.map (fun row => row.record.core) = localKeys99 := by rfl

private def localPlan99 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[7]'(by decide), batch1[40]'(by decide), batch2[7]'(by decide), batch2[8]'(by decide),
  batch2[11]'(by decide), batch2[15]'(by decide), batch2[18]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide), batch2[37]'(by decide),
  batch3[0]'(by decide), batch3[14]'(by decide), batch3[23]'(by decide), batch3[26]'(by decide), batch6[56]'(by decide), batch7[8]'(by decide),
  batch8[0]'(by decide), batch9[10]'(by decide), batch15[29]'(by decide), batch17[39]'(by decide), batch19[34]'(by decide), batch21[28]'(by decide),
  batch27[33]'(by decide), batch30[25]'(by decide), batch33[36]'(by decide), batch41[11]'(by decide), batch41[16]'(by decide), batch80[57]'(by decide)
]
  ears := #[]
  accepted := localKeys99.contains
  exactCore := true

private def localIndex99 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901559039511, 3, [3, 6, 7], 15⟩, ⟨17901559040527, 3, [1, 4, 9], 25⟩, ⟨17901558974007, 3, [0, 3, 4, 6], 32⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039519, 3, [1, 5, 9], 33⟩,
  ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559048719, 3, [1, 4, 9], 33⟩,
  ⟨17901559238167, 3, [1, 4, 9], 28⟩, ⟨17901559302671, 3, [1, 5, 9], 33⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901559498263, 3, [3, 5, 9], 33⟩, ⟨17901575753239, 3, [4, 6, 8], 30⟩, ⟨17901575816711, 3, [4, 6, 8], 26⟩,
  ⟨17901592530455, 3, [6, 8, 9], 32⟩, ⟨17901626148375, 2, [0, 2, 3, 4, 9], 23⟩, ⟨17903706459671, 3, [4, 6, 9], 28⟩, ⟨17905853941271, 3, [3, 7, 9], 24⟩, ⟨17910148910615, 3, [4, 6, 7], 22⟩, ⟨17918738845207, 2, [0, 3, 4, 6, 7], 19⟩,
  ⟨18451314787863, 3, [0, 4, 8], 24⟩, ⟨19001070601751, 3, [2, 3, 8], 21⟩, ⟨20100582295063, 2, [0, 3, 4, 6], 16⟩, ⟨17901559041687, 3, [0, 2, 4, 9], 33⟩, ⟨17901559049751, 3, [0, 2, 4, 9], 35⟩, ⟨22299605487127, 3, [4, 7, 8], 28⟩
]

private theorem localIndexSound99 : checkSeedIndex localPlan99 localIndex99 = true :=
  index_of_summary_map localPlan99 (by decide +kernel)

private def localTags99 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 395102494402631761254890248328651062427116691337474867225, 393474238442250095924784397348987689361491576360783122458, 393570017952074871926967524671622607844511482823693242396,
  4405930526062884770566343729079193560664233653011746827, 4405930526062884749283119069305872964786469918411919387, 29605080284667976824498628182524794769414
]

private theorem localCoverage99 :
    indexedCliqueCoverage localPlan99 localIndex99 17901559041543 34976319766527 localTags99 = true := by decide +kernel

theorem localCovered99 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559041543 x) (upper : packedSubset x 34976319766527)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan99 localIndex99 localIndexSound99
    localCoverage99 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows99 kept (equal rfl ▸ correct) noClique

private def localKeys100 : List Nat := [17901559169559, 17901559169591, 17901559431703, 17905854136855, 17905854136887, 22299605680663, 22299605680695, 22299605942807]

private def localRows100 : List LiftReceipt := [liftRows56[18]'(by decide), liftRows56[23]'(by decide), liftRows56[21]'(by decide), liftRows56[20]'(by decide), liftRows56[25]'(by decide), liftRows56[19]'(by decide), liftRows56[24]'(by decide), liftRows56[22]'(by decide)]

private theorem alignedRows100 :
    localRows100.map (fun row => row.record.core) = localKeys100 := by rfl

private def localPlan100 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[54]'(by decide), batch1[32]'(by decide), batch2[29]'(by decide),
  batch2[57]'(by decide), batch3[39]'(by decide), batch3[52]'(by decide), batch7[3]'(by decide), batch7[19]'(by decide), batch8[8]'(by decide),
  batch8[23]'(by decide), batch9[7]'(by decide), batch9[13]'(by decide), batch9[23]'(by decide), batch15[39]'(by decide), batch15[51]'(by decide),
  batch15[59]'(by decide), batch17[62]'(by decide), batch19[45]'(by decide), batch19[53]'(by decide), batch19[61]'(by decide), batch21[35]'(by decide),
  batch21[41]'(by decide), batch27[43]'(by decide), batch27[53]'(by decide), batch27[61]'(by decide), batch30[28]'(by decide), batch30[43]'(by decide),
  batch33[34]'(by decide), batch33[46]'(by decide), batch33[47]'(by decide), batch36[55]'(by decide), batch37[50]'(by decide), batch39[1]'(by decide),
  batch39[6]'(by decide), batch39[10]'(by decide), batch42[9]'(by decide), batch42[18]'(by decide), batch42[32]'(by decide), batch42[38]'(by decide),
  batch46[6]'(by decide), batch46[14]'(by decide), batch46[15]'(by decide), batch46[17]'(by decide), batch58[44]'(by decide), batch58[48]'(by decide),
  batch62[27]'(by decide), batch62[33]'(by decide), batch62[35]'(by decide), batch64[2]'(by decide), batch64[4]'(by decide), batch81[20]'(by decide),
  batch81[26]'(by decide), batch81[30]'(by decide), batch82[59]'(by decide)
]
  ears := #[]
  accepted := localKeys100.contains
  exactCore := true

private def localIndex100 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨17901559046711, 3, [0, 4, 5, 9], 26⟩,
  ⟨17901559177751, 3, [0, 4, 7], 15⟩, ⟨17901559562807, 3, [0, 3, 5, 7], 15⟩, ⟨17901559693847, 3, [0, 3, 5, 7], 15⟩, ⟨17901575815735, 3, [4, 5, 8, 9], 25⟩, ⟨17901575946775, 3, [4, 5, 8, 9], 25⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩,
  ⟨17901592723991, 3, [0, 3, 5, 9], 37⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901626155543, 2, [3, 4, 6, 7, 8], 23⟩, ⟨17901626278423, 3, [4, 5, 6, 9], 35⟩, ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706530327, 2, [0, 4, 5, 7, 9], 22⟩,
  ⟨17903706653207, 3, [0, 5, 7, 9], 25⟩, ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17910148973111, 3, [0, 7, 9], 21⟩, ⟨17910148981271, 3, [0, 4, 7], 23⟩, ⟨17910149104151, 3, [0, 3, 7, 9], 37⟩, ⟨17918738907703, 3, [0, 5, 7, 9], 17⟩,
  ⟨17918739038743, 3, [0, 5, 7, 9], 15⟩, ⟨18451314852407, 3, [0, 5, 8, 9], 19⟩, ⟨18451314860567, 3, [0, 4, 7, 8], 30⟩, ⟨18451314983447, 3, [0, 5, 8, 9], 21⟩, ⟨19001070666295, 3, [0, 5, 7], 25⟩, ⟨19001070797335, 3, [0, 3, 5, 7], 25⟩,
  ⟨20100582294071, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100582367767, 3, [0, 4, 8, 9], 17⟩, ⟨20100582425111, 3, [4, 7, 8], 18⟩, ⟨22299605623319, 3, [4, 5, 7, 8], 16⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩, ⟨26697652060727, 3, [0, 7, 8], 17⟩,
  ⟨26697652191767, 3, [0, 5, 8], 15⟩, ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩, ⟨17901559308855, 2, [0, 1, 4, 5, 9], 28⟩, ⟨17901559570999, 2, [0, 3, 4, 5, 7], 27⟩, ⟨17901559702039, 3, [0, 3, 5, 7], 22⟩, ⟨17901559955991, 3, [0, 3, 5, 7], 21⟩,
  ⟨17901575954967, 3, [0, 4, 7], 28⟩, ⟨17901576208919, 3, [4, 5, 8], 28⟩, ⟨17901576340023, 3, [0, 5, 7], 28⟩, ⟨17901576471063, 3, [0, 5, 7], 28⟩, ⟨17905854530103, 3, [0, 3, 5, 7], 33⟩, ⟨17905854661143, 3, [0, 3, 5, 7], 25⟩,
  ⟨17918739046935, 2, [0, 4, 5, 7, 9], 20⟩, ⟨17918739300887, 3, [0, 5, 7, 9], 23⟩, ⟨17918739563031, 3, [0, 5, 7, 9], 17⟩, ⟨17923033874999, 3, [0, 5, 7, 9], 43⟩, ⟨17923034006039, 3, [0, 5, 7, 9], 25⟩, ⟨22299605819927, 3, [4, 5, 7, 8], 22⟩,
  ⟨22299606073911, 3, [0, 3, 5, 7], 29⟩, ⟨22299606204951, 3, [0, 3, 5, 7], 23⟩, ⟨22316785549847, 3, [0, 5, 7, 9], 21⟩
]

private theorem localIndexSound100 : checkSeedIndex localPlan100 localIndex100 = true :=
  index_of_summary_map localPlan100 (by decide +kernel)

private def localTags100 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 395389888469212926425238841861756191255524602918514130978, 394432065693600838883819532974905068777298079307494264861, 395102539800349346090637578529634156172598553360730292257,
  3065036388862362857053068034078410366619811185792651291, 3741483744103298056083244176263986222637842352511778849, 396635006110758778957386585823456634300736062955161452584, 4022860717232131899340382847367440085295850725666455571,
  394144715472626311270781338370619194679403549261107757099, 392612247608589475326799852958501319388897368092966981650, 3065036388862362857052744223633708482555378170930008083, 396922369486006270607347137515547798728806625193710714913,
  396150144082575996423151887625999109834335890419254169621, 3160818821779622307883271846162133883872129636925247535, 394815192501887495141641598281776773354019988619397627938, 2298771080231360412809921322807124139614850075164217392,
  4501768496800599000376152045404177440928872420400037913, 395198307526949599502916079072279707832970658535929745443, 395671261148847580505441993460432668595829352104411729948, 393378448610793005877317112113593424353828967064419569698,
  4118643150060188369397556847851211903877053527262560280, 397497050838270733875939366044583113427934004133444653063, 1819864764619017660892064713633707482231079990038630430, 76260003917516828377112
]

private theorem localCoverage100 :
    indexedCliqueCoverage localPlan100 localIndex100 17901559169543 34976319889975 localTags100 = true := by decide +kernel

theorem localCovered100 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559169543 x) (upper : packedSubset x 34976319889975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan100 localIndex100 localIndexSound100
    localCoverage100 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows100 kept (equal rfl ▸ correct) noClique

private def localKeys101 : List Nat := [17901559169551, 17901559431695, 17905854136847, 22299605680655, 22299605942799]

private def localRows101 : List LiftReceipt := [liftRows56[26]'(by decide), liftRows56[29]'(by decide), liftRows56[28]'(by decide), liftRows56[27]'(by decide), liftRows56[30]'(by decide)]

private theorem alignedRows101 :
    localRows101.map (fun row => row.record.core) = localKeys101 := by rfl

private def localPlan101 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[8]'(by decide), batch0[16]'(by decide), batch0[30]'(by decide), batch0[33]'(by decide), batch0[59]'(by decide), batch1[18]'(by decide),
  batch1[29]'(by decide), batch2[28]'(by decide), batch2[53]'(by decide), batch2[54]'(by decide), batch3[10]'(by decide), batch3[17]'(by decide),
  batch3[37]'(by decide), batch3[38]'(by decide), batch3[47]'(by decide), batch3[55]'(by decide), batch7[1]'(by decide), batch7[2]'(by decide),
  batch7[12]'(by decide), batch7[18]'(by decide), batch8[5]'(by decide), batch8[6]'(by decide), batch8[7]'(by decide), batch8[22]'(by decide),
  batch15[37]'(by decide), batch15[38]'(by decide), batch15[50]'(by decide), batch15[58]'(by decide), batch17[45]'(by decide), batch17[46]'(by decide),
  batch17[47]'(by decide), batch19[38]'(by decide), batch19[43]'(by decide), batch19[44]'(by decide), batch19[52]'(by decide), batch19[60]'(by decide),
  batch27[41]'(by decide), batch27[52]'(by decide), batch27[60]'(by decide), batch30[26]'(by decide), batch30[27]'(by decide), batch30[42]'(by decide),
  batch30[47]'(by decide), batch32[28]'(by decide), batch36[49]'(by decide), batch42[8]'(by decide), batch58[41]'(by decide), batch58[47]'(by decide),
  batch75[25]'(by decide), batch82[37]'(by decide)
]
  ears := #[]
  accepted := localKeys101.contains
  exactCore := true

private def localIndex101 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559046671, 3, [1, 4, 7], 17⟩, ⟨17901559562767, 3, [1, 3, 5, 7], 21⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626147343, 3, [9], 29⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩, ⟨20100582294031, 3, [2, 3, 8], 19⟩,
  ⟨26697652060687, 3, [1, 5, 8], 17⟩, ⟨17901559046703, 2, [0, 1, 4, 5, 9], 28⟩, ⟨17901559169567, 3, [1, 5, 7], 15⟩, ⟨17901559169583, 3, [1, 4, 5, 7], 16⟩, ⟨17901559300655, 3, [1, 4, 5, 7], 19⟩, ⟨17901559308815, 3, [0, 1, 4, 7], 24⟩,
  ⟨17901559562783, 3, [1, 3, 5, 7], 24⟩, ⟨17901559562799, 2, [1, 3, 4, 5, 7], 26⟩, ⟨17901559570959, 3, [1, 3, 5, 7], 24⟩, ⟨17901559824911, 2, [0, 1, 3, 5, 7], 26⟩, ⟨17901575815711, 3, [0, 2, 5, 9], 26⟩, ⟨17901575815727, 3, [4, 5, 8], 32⟩,
  ⟨17901575823887, 3, [1, 4, 7], 28⟩, ⟨17901575946767, 3, [4, 5, 8], 32⟩, ⟨17901592535567, 2, [0, 1, 3, 4, 6], 24⟩, ⟨17901592592927, 2, [0, 1, 3, 5], 24⟩, ⟨17901592592943, 3, [1, 3, 9], 31⟩, ⟨17901592723983, 3, [3, 5, 9], 25⟩,
  ⟨17903706522143, 2, [1, 4, 5, 7, 9], 22⟩, ⟨17903706522159, 2, [1, 4, 5, 7, 9], 22⟩, ⟨17903706530319, 2, [1, 4, 5, 7, 9], 22⟩, ⟨17903706653199, 3, [1, 5, 7, 9], 31⟩, ⟨17905853948431, 3, [0, 1, 4, 7], 22⟩, ⟨17905854005791, 3, [7, 8, 9], 30⟩,
  ⟨17905854005807, 2, [0, 1, 5, 7, 9], 21⟩, ⟨17910148915743, 3, [0, 1, 2, 9], 22⟩, ⟨17910148973087, 2, [1, 3, 4, 7, 9], 20⟩, ⟨17910148973103, 2, [1, 3, 4, 7, 9], 20⟩, ⟨17910148981263, 2, [1, 4, 7, 9], 20⟩, ⟨17910149104143, 2, [0, 1, 3, 7, 9], 20⟩,
  ⟨18451314852383, 3, [1, 7, 8], 21⟩, ⟨18451314860559, 2, [1, 4, 5, 9], 18⟩, ⟨18451314983439, 3, [5, 7, 8], 32⟩, ⟨19001070666271, 2, [1, 3, 5, 7], 17⟩, ⟨19001070666287, 2, [1, 3, 5, 7], 17⟩, ⟨19001070797327, 3, [1, 5, 7], 17⟩,
  ⟨19001070928399, 3, [5, 7, 8], 19⟩, ⟨19005365633551, 3, [3, 5, 7], 23⟩, ⟨22299605549599, 3, [5, 7, 8], 32⟩, ⟨17901559308831, 2, [0, 1, 2, 5, 9], 28⟩, ⟨17905854333455, 3, [1, 5, 7, 9], 33⟩, ⟨17905854530063, 3, [1, 2, 5, 9], 29⟩,
  ⟨19001070797327, 3, [1, 3, 5, 7], 31⟩, ⟨22303900516879, 3, [3, 5, 7], 21⟩
]

private theorem localIndexSound101 : checkSeedIndex localPlan101 localIndex101 = true :=
  index_of_summary_map localPlan101 (by decide +kernel)

private def localTags101 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 396251871994828754770015111688634538306177296374874767399, 392893612981028156949667489473722733200520387509876953126, 2394559450411215419161367177151282577005543967078813745,
  2394559359067361724954311141352252275608579115317133338, 392893612981028156949667489473722733200520369904539336730, 394527811588821064269243928608875913327011713689737691179, 3735507572652208823695905100241729135252973077190873107,
  2304756020826074698120038670265718925260908188623962152, 392612203763384247801309677411732835396095620557072629785, 3160818821779622307883271846162057882137283627958013972, 394719412992107298490264866288943493996977066634746724386,
  3256601254607680139049144342970379948132766822027366403, 392995330662748533100986499448944077745366327697215193127, 3735507572652208823695905100241729135252973076922302469, 394623630559279242360505636099974999715703504254769102888,
  2298771171598910030434644434268144369742980326748393475, 393085169077607542647864520117204449812255411089079664665, 394144714010098838639898910739568509336508936493172789254, 3831295851486814617343983044943342565509482891107766287,
  394048905270263611299096068101131630888891054241771159593, 92166951937656935027289577278563285500342809722904
]

private theorem localCoverage101 :
    indexedCliqueCoverage localPlan101 localIndex101 17901559169551 34976319889983 localTags101 = true := by decide +kernel

theorem localCovered101 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559169551 x) (upper : packedSubset x 34976319889983)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan101 localIndex101 localIndexSound101
    localCoverage101 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows101 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys102 : List Nat := [17901559169807, 17901559169815, 17901559169847, 17901559431959, 17905854137111, 17905854137143, 22299605680919, 22299605680951, 22299605943063]

private def localRows102 : List LiftReceipt := [liftRows57[7]'(by decide), liftRows56[31]'(by decide), liftRows57[4]'(by decide), liftRows57[2]'(by decide), liftRows57[1]'(by decide), liftRows57[6]'(by decide), liftRows57[0]'(by decide), liftRows57[5]'(by decide), liftRows57[3]'(by decide)]

private theorem alignedRows102 :
    localRows102.map (fun row => row.record.core) = localKeys102 := by rfl

private def localPlan102 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[33]'(by decide), batch0[34]'(by decide), batch0[54]'(by decide), batch0[59]'(by decide), batch1[18]'(by decide), batch1[29]'(by decide),
  batch2[4]'(by decide), batch2[5]'(by decide), batch2[34]'(by decide), batch3[12]'(by decide), batch3[43]'(by decide), batch3[55]'(by decide),
  batch7[6]'(by decide), batch7[7]'(by decide), batch8[8]'(by decide), batch8[11]'(by decide), batch8[23]'(by decide), batch9[7]'(by decide),
  batch9[18]'(by decide), batch15[20]'(by decide), batch15[43]'(by decide), batch15[44]'(by decide), batch17[50]'(by decide), batch17[58]'(by decide),
  batch18[2]'(by decide), batch19[48]'(by decide), batch19[61]'(by decide), batch21[38]'(by decide), batch27[46]'(by decide), batch27[47]'(by decide),
  batch30[28]'(by decide), batch30[30]'(by decide), batch30[39]'(by decide), batch33[34]'(by decide), batch33[47]'(by decide), batch36[52]'(by decide),
  batch37[46]'(by decide), batch39[1]'(by decide), batch39[2]'(by decide), batch41[19]'(by decide), batch42[17]'(by decide), batch42[31]'(by decide),
  batch42[36]'(by decide), batch90[18]'(by decide)
]
  ears := #[]
  accepted := localKeys102.contains
  exactCore := true

private def localIndex102 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626147343, 3, [9], 29⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩, ⟨20100582294031, 3, [2, 3, 8], 19⟩, ⟨26697652060687, 3, [1, 5, 8], 17⟩,
  ⟨17901559038751, 3, [1, 3, 5, 9], 33⟩, ⟨17901559038767, 2, [0, 1, 3, 5, 9], 29⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559300879, 3, [1, 3, 5, 9], 27⟩, ⟨17901559563023, 3, [1, 3, 5, 9], 23⟩, ⟨17901559824911, 2, [0, 1, 3, 5, 7], 26⟩,
  ⟨17901575815951, 3, [4, 5, 9], 39⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901592593167, 3, [3, 5, 9], 25⟩, ⟨17901592723991, 3, [0, 3, 5, 9], 37⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩,
  ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706522383, 2, [1, 3, 5, 7, 9], 22⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17905854006031, 3, [1, 3, 5, 9], 37⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩,
  ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17910148973327, 3, [5, 7, 9], 31⟩, ⟨17910149104151, 3, [0, 3, 7, 9], 37⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18176436945679, 3, [1, 5, 9], 24⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩,
  ⟨19001070666295, 3, [0, 5, 7], 25⟩, ⟨19001070666511, 3, [3, 5, 7], 23⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨20100582294071, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100582425111, 3, [4, 7, 8], 18⟩, ⟨22299605549839, 3, [0, 1, 3, 7], 19⟩,
  ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨26697652060727, 3, [0, 7, 8], 17⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨17901559046927, 3, [1, 3, 5, 9], 35⟩, ⟨17901559563063, 3, [0, 3, 5, 9], 23⟩, ⟨17901559694103, 3, [0, 3, 5, 9], 17⟩,
  ⟨17901559825175, 3, [0, 3, 5, 9], 23⟩, ⟨17901593117199, 3, [1, 3, 5, 9], 51⟩
]

private theorem localIndexSound102 : checkSeedIndex localPlan102 localIndex102 = true :=
  index_of_summary_map localPlan102 (by decide +kernel)

private def localTags102 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395958604062761327101860778027055167111803677461427912737, 4118643150060188369397556847851287352212128209368518690, 393570020875100453820615220883584431212697416906058367023,
  395581457719195543673757869684948287173454219093799927832, 2394559359067359683223764726126911436733782529150881824, 395958604062759934666384183528023351567757848148906541082, 393857341866555150934173963607204157521947795608856100907,
  393570020874721341152224624583076948275993529030402379789, 3735507572652208823695905100241729135252973076922306568, 395102536877323781912951319895037964951846667769505972264, 395773013815931035949494852195448554348635505343931748379,
  2490341791984618793756348061768667084096112373624868897, 478910794049440783532039096272714818808193283558211615, 3831295851486814617343983044943342565509482891107762189, 394432062770017743485592623681018372410331866888193835049,
  396443426630242395861639444365489438475705621346410041364, 21459087918133934172612475655764585943052
]

private theorem localCoverage102 :
    indexedCliqueCoverage localPlan102 localIndex102 17901559169799 34976319890239 localTags102 = true := by decide +kernel

theorem localCovered102 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559169799 x) (upper : packedSubset x 34976319890239)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan102 localIndex102 localIndexSound102
    localCoverage102 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows102 kept (equal rfl ▸ correct) noClique

private def localKeys103 : List Nat := [17901559169687, 17905854136983]

private def localRows103 : List LiftReceipt := [liftRows57[8]'(by decide), liftRows57[9]'(by decide)]

private theorem alignedRows103 :
    localRows103.map (fun row => row.record.core) = localKeys103 := by rfl

private def localPlan103 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[5]'(by decide), batch0[9]'(by decide), batch0[26]'(by decide), batch0[30]'(by decide), batch0[32]'(by decide), batch0[57]'(by decide),
  batch1[7]'(by decide), batch1[49]'(by decide), batch1[50]'(by decide), batch2[1]'(by decide), batch2[2]'(by decide), batch2[32]'(by decide),
  batch3[6]'(by decide), batch3[18]'(by decide), batch3[33]'(by decide), batch3[42]'(by decide), batch6[60]'(by decide), batch7[6]'(by decide),
  batch7[14]'(by decide), batch8[10]'(by decide), batch8[19]'(by decide), batch9[8]'(by decide), batch15[21]'(by decide), batch15[41]'(by decide),
  batch15[42]'(by decide), batch17[49]'(by decide), batch19[47]'(by decide), batch19[61]'(by decide), batch27[45]'(by decide), batch30[30]'(by decide),
  batch30[43]'(by decide), batch33[43]'(by decide), batch37[50]'(by decide), batch39[6]'(by decide), batch41[7]'(by decide), batch41[57]'(by decide),
  batch41[63]'(by decide), batch42[30]'(by decide), batch62[24]'(by decide), batch81[12]'(by decide), batch90[15]'(by decide), batch93[52]'(by decide),
  batch98[0]'(by decide)
]
  ears := #[]
  accepted := localKeys103.contains
  exactCore := true

private def localIndex103 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038607, 3, [3, 5, 9], 18⟩, ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626081935, 2, [0, 1, 3, 5, 6], 22⟩, ⟨17918738842255, 3, [1, 2, 3, 9], 25⟩,
  ⟨18451314786959, 3, [2, 3, 8], 28⟩, ⟨17901558981519, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559038639, 2, [0, 1, 3, 5, 9], 29⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559046799, 2, [1, 4, 5, 9], 28⟩,
  ⟨17901559243415, 2, [3, 4, 5, 6, 7], 27⟩, ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901559505559, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901559562895, 2, [0, 1, 3, 5, 7], 26⟩, ⟨17901575758471, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901575815951, 3, [4, 5, 9], 39⟩,
  ⟨17901575881367, 3, [0, 5, 9], 26⟩, ⟨17901592593039, 3, [3, 5, 9], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17903706456975, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17903706522255, 2, [2, 3, 5, 7, 9], 22⟩,
  ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩, ⟨17905854005903, 2, [0, 1, 3, 5, 7], 21⟩, ⟨17910148973199, 2, [3, 5, 7, 9], 20⟩, ⟨17910149104151, 3, [0, 3, 7, 9], 37⟩, ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨19001070666511, 3, [3, 5, 7], 23⟩,
  ⟨19001070797335, 3, [0, 3, 5, 7], 25⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩, ⟨26697652191767, 3, [0, 5, 8], 15⟩, ⟨17901559038623, 3, [1, 2, 5, 9], 42⟩, ⟨17901559169943, 3, [0, 3, 5, 9], 29⟩,
  ⟨17901559177879, 3, [0, 4, 5, 9], 22⟩, ⟨17901559693975, 3, [0, 3, 5, 7], 27⟩, ⟨17918739038871, 3, [0, 3, 5, 7], 27⟩, ⟨22299605680791, 3, [0, 3, 5, 7], 27⟩, ⟨17901592593039, 3, [3, 5, 6, 7], 43⟩, ⟨17905854079511, 2, [0, 1, 3, 4, 7], 23⟩,
  ⟨26701946962455, 3, [0, 2, 5, 8], 22⟩
]

private theorem localIndexSound103 : checkSeedIndex localPlan103 localIndex103 = true :=
  index_of_summary_map localPlan103 (by decide +kernel)

private def localTags103 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 395294111973445363604600368880424310289930364246267330592, 4501768496800599000376152045404177442080404172642717726, 395868767109447163260345254484256442460568230077904457770,
  394336280338059419119582629814966605012554751400161185805, 2394559359065967566777140790246541055378530706264166403, 394527843741834770852181977777562908372417215628329287706, 478972085685111512856955333189402911675860466357440516,
  2490341791983227017628437837893517659907785323500994573, 394719407145476328981612336022355253169811387407243673631, 1405387490087158243412097507274037192298518
]

private theorem localCoverage103 :
    indexedCliqueCoverage localPlan103 localIndex103 17901559169671 34976319890367 localTags103 = true := by decide +kernel

theorem localCovered103 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559169671 x) (upper : packedSubset x 34976319890367)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan103 localIndex103 localIndexSound103
    localCoverage103 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows103 kept (equal rfl ▸ correct) noClique

private def localKeys104 : List Nat := []

private def localRows104 : List LiftReceipt := []

private theorem alignedRows104 :
    localRows104.map (fun row => row.record.core) = localKeys104 := by rfl

private def localPlan104 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[62]'(by decide), batch1[63]'(by decide), batch2[3]'(by decide), batch2[6]'(by decide), batch2[7]'(by decide), batch2[55]'(by decide),
  batch2[56]'(by decide), batch3[11]'(by decide), batch3[40]'(by decide), batch7[4]'(by decide), batch41[6]'(by decide), batch41[56]'(by decide),
  batch41[62]'(by decide)
]
  ears := #[]
  accepted := localKeys104.contains
  exactCore := true

private def localIndex104 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038575, 2, [0, 1, 3, 5, 9], 29⟩, ⟨17901559038583, 3, [0, 3, 5, 9], 47⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038799, 3, [1, 3, 5, 9], 35⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559169615, 3, [1, 3, 5, 7], 25⟩,
  ⟨17901559169623, 3, [0, 2, 3, 9], 29⟩, ⟨17901559300687, 2, [0, 1, 3, 5, 7], 27⟩, ⟨17901559562831, 3, [1, 3, 5, 7], 33⟩, ⟨17901575815759, 2, [0, 4, 5, 9], 25⟩, ⟨17901559038559, 3, [1, 4, 5, 7], 46⟩, ⟨17901559169751, 3, [0, 3, 5, 9], 41⟩,
  ⟨17901559177807, 3, [1, 4, 5, 7], 33⟩
]

private theorem localIndexSound104 : checkSeedIndex localPlan104 localIndex104 = true :=
  index_of_summary_map localPlan104 (by decide +kernel)

private def localTags104 : Array Nat :=
  #[
  1724076483106915375786363076254323372163687201586544647, 4405930526064279247654063167362618447823735168714670099, 103858006101857605476362314819471078406836728369156
]

private theorem localCoverage104 :
    indexedCliqueCoverage localPlan104 localIndex104 17901559169607 34976319890431 localTags104 = true := by decide +kernel

theorem localCovered104 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559169607 x) (upper : packedSubset x 34976319890431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan104 localIndex104 localIndexSound104
    localCoverage104 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows104 kept (equal rfl ▸ correct) noClique

private def localKeys105 : List Nat := [17901559173647, 17901559173655, 17901559173903, 17901559173911, 22299605684751, 22299605684759]

private def localRows105 : List LiftReceipt := [liftRows57[12]'(by decide), liftRows57[10]'(by decide), liftRows57[15]'(by decide), liftRows57[14]'(by decide), liftRows57[13]'(by decide), liftRows57[11]'(by decide)]

private theorem alignedRows105 :
    localRows105.map (fun row => row.record.core) = localKeys105 := by rfl

private def localPlan105 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[33]'(by decide), batch0[34]'(by decide), batch0[59]'(by decide), batch1[18]'(by decide), batch1[29]'(by decide), batch2[3]'(by decide),
  batch2[4]'(by decide), batch2[5]'(by decide), batch2[7]'(by decide), batch2[22]'(by decide), batch2[24]'(by decide), batch2[25]'(by decide),
  batch2[26]'(by decide), batch2[27]'(by decide), batch2[28]'(by decide), batch2[34]'(by decide), batch2[38]'(by decide), batch3[9]'(by decide),
  batch3[15]'(by decide), batch3[16]'(by decide), batch3[28]'(by decide), batch3[38]'(by decide), batch3[45]'(by decide), batch3[46]'(by decide),
  batch3[54]'(by decide), batch7[2]'(by decide), batch7[6]'(by decide), batch7[7]'(by decide), batch7[10]'(by decide), batch7[11]'(by decide),
  batch8[7]'(by decide), batch8[8]'(by decide), batch8[15]'(by decide), batch8[16]'(by decide), batch9[7]'(by decide), batch9[12]'(by decide),
  batch9[18]'(by decide), batch9[23]'(by decide), batch15[38]'(by decide), batch15[39]'(by decide), batch15[43]'(by decide), batch15[44]'(by decide),
  batch15[48]'(by decide), batch15[49]'(by decide), batch15[59]'(by decide), batch17[43]'(by decide), batch17[47]'(by decide), batch17[50]'(by decide),
  batch17[52]'(by decide), batch17[53]'(by decide), batch19[44]'(by decide), batch19[48]'(by decide), batch19[51]'(by decide), batch19[58]'(by decide),
  batch21[38]'(by decide), batch21[45]'(by decide), batch27[34]'(by decide), batch27[46]'(by decide), batch27[47]'(by decide), batch27[50]'(by decide),
  batch27[51]'(by decide), batch27[58]'(by decide), batch30[28]'(by decide), batch30[30]'(by decide), batch30[32]'(by decide), batch30[33]'(by decide),
  batch33[34]'(by decide), batch33[37]'(by decide), batch36[52]'(by decide), batch39[2]'(by decide), batch39[6]'(by decide), batch41[6]'(by decide),
  batch41[7]'(by decide), batch41[12]'(by decide), batch41[13]'(by decide), batch41[17]'(by decide), batch41[18]'(by decide), batch41[19]'(by decide),
  batch41[60]'(by decide), batch41[61]'(by decide), batch42[0]'(by decide), batch42[5]'(by decide), batch42[6]'(by decide), batch42[7]'(by decide),
  batch42[19]'(by decide), batch62[13]'(by decide), batch62[26]'(by decide), batch88[46]'(by decide), batch89[4]'(by decide), batch97[24]'(by decide)
]
  ears := #[]
  accepted := localKeys105.contains
  exactCore := true

private def localIndex105 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626147343, 3, [9], 29⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩, ⟨20100582294031, 3, [2, 3, 8], 19⟩, ⟨26697652060687, 3, [1, 5, 8], 17⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩,
  ⟨17901559038751, 3, [1, 3, 5, 9], 33⟩, ⟨17901559038767, 2, [0, 1, 3, 5, 9], 29⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559042591, 3, [1, 5, 9], 26⟩, ⟨17901559042615, 3, [0, 4, 5, 9], 17⟩, ⟨17901559042639, 3, [1, 3, 5, 9], 33⟩,
  ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042703, 3, [3, 5, 6, 7], 43⟩, ⟨17901559046703, 2, [0, 1, 4, 5, 9], 28⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559050767, 3, [1, 4, 9], 28⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩,
  ⟨17901559304719, 3, [1, 4, 5, 9], 22⟩, ⟨17901559304727, 3, [0, 4, 5, 7], 17⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559562799, 2, [1, 3, 4, 5, 7], 26⟩, ⟨17901559566863, 3, [1, 3, 5, 9], 29⟩, ⟨17901559566871, 3, [0, 3, 5, 9], 23⟩,
  ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901575815727, 3, [4, 5, 8], 32⟩, ⟨17901575815951, 3, [4, 5, 9], 39⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901575819791, 3, [4, 5, 9], 39⟩, ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩,
  ⟨17901592592943, 3, [1, 3, 9], 31⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901592597007, 2, [1, 3, 5, 9], 24⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901626151447, 3, [0, 3, 4, 9], 24⟩,
  ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626278423, 3, [4, 5, 6, 9], 35⟩, ⟨17903706522159, 2, [1, 4, 5, 7, 9], 22⟩, ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706522383, 2, [1, 3, 5, 7, 9], 22⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩,
  ⟨17903706526223, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17903706526231, 3, [0, 7, 9], 23⟩, ⟨17903706653207, 3, [0, 5, 7, 9], 25⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905854005807, 2, [0, 1, 5, 7, 9], 21⟩, ⟨17905854006031, 3, [1, 3, 5, 9], 37⟩,
  ⟨17905854009871, 2, [0, 1, 3, 7, 9], 21⟩, ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩, ⟨17910148973103, 2, [1, 3, 4, 7, 9], 20⟩, ⟨17910148973327, 3, [5, 7, 9], 31⟩, ⟨17910148977167, 3, [1, 6, 7, 9], 35⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩,
  ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18176436945679, 3, [1, 5, 9], 24⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18176436949519, 3, [0, 4, 7], 24⟩,
  ⟨18451314856471, 3, [0, 4, 9], 19⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨19001070666295, 3, [0, 5, 7], 25⟩, ⟨19001070666511, 3, [3, 5, 7], 23⟩, ⟨19001070670351, 2, [1, 3, 5, 9], 17⟩, ⟨19001070670359, 3, [0, 3, 8], 19⟩,
  ⟨20100582294071, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨22299605549839, 3, [0, 1, 3, 7], 19⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26697652191767, 3, [0, 5, 8], 15⟩, ⟨17901559038559, 3, [1, 4, 5, 7], 46⟩,
  ⟨17901559038623, 3, [1, 2, 5, 9], 42⟩, ⟨17901559042871, 3, [0, 4, 5, 9], 25⟩, ⟨17901559042895, 3, [1, 5, 6, 7], 35⟩, ⟨17901559050783, 3, [1, 2, 5, 9], 33⟩, ⟨17901559050807, 3, [0, 4, 5], 30⟩, ⟨17901559046927, 3, [1, 3, 5, 9], 35⟩,
  ⟨17901559173679, 3, [1, 4, 5, 9], 19⟩, ⟨17901559173783, 3, [0, 3, 5, 9], 33⟩, ⟨17901559181847, 3, [0, 4, 9], 26⟩, ⟨17901559304735, 3, [1, 4, 5], 30⟩, ⟨17901559304975, 2, [1, 3, 4, 5, 9], 28⟩, ⟨17901559304983, 3, [0, 4, 5, 9], 25⟩,
  ⟨17901559575063, 3, [0, 3, 5, 9], 33⟩, ⟨17918738911799, 3, [0, 5, 7, 9], 39⟩, ⟨17918739042839, 3, [0, 5, 7, 9], 33⟩, ⟨31095698575895, 3, [0, 6, 8], 19⟩, ⟨17901559247375, 3, [0, 1, 4, 9], 33⟩, ⟨22299605685015, 3, [0, 5, 7], 19⟩
]

private theorem localIndexSound105 : checkSeedIndex localPlan105 localIndex105 = true :=
  index_of_summary_map localPlan105 (by decide +kernel)

private def localTags105 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 399023595144491712383100877582323969934995326393273745434, 395485668070271452338728336592029015229629569648485662763, 2298771171821921565984894350384581199157280042110160925,
  398550705919519010219404358638413197889434928067794042905, 2298771080232757973036783573246628235882325124008316989, 3065036388862362857052744223633632371290737776686600272, 397018189919103446833700794991123098588059314109756342305,
  1819864762097626364566897194080812105620787292534870055, 4118643150060188369397556847851211903877053527262560280, 396347715811730490836839525804932651896769416668012347439, 396922357702714828044658726180008366641202128015683751936,
  2298771080231360433662183441820767419916809955195228202, 396730842618835219849501659441645608085921365183163924505, 3160818821779622307883271846162133496497541032160792614, 1724076483108312575288787897073146325002721029386276882,
  478972085685111491739889238671610082646921863943946259, 3831295851486814617343983044943342565509482891107762189, 396635066033195652198537069728724189163725760093603102761, 395485618380106411251487633566576362668336300792740057129,
  395294104666829199612003834678366693780615626439995691035, 2490341791983227017628437837893517659909175613003665435, 398837956668108781746415245528149693078533334942256988191, 400178916664272833212262384087400487890380005375647617027,
  393564017027733258617639668128987350609921909407571447885, 383128269899792572504973654441450820883377355235725384, 287354698920956805110923701136299362692408276893302830, 1310873175756597231620
]

private theorem localCoverage105 :
    indexedCliqueCoverage localPlan105 localIndex105 17901559173639 34976319894527 localTags105 = true := by decide +kernel

theorem localCovered105 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559173639 x) (upper : packedSubset x 34976319894527)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan105 localIndex105 localIndexSound105
    localCoverage105 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows105 kept (equal rfl ▸ correct) noClique

private def localKeys106 : List Nat := [17901559171607, 17901559171863, 17901559433751, 17905854138903, 17905854139159, 22299605682711, 22299605682967]

private def localRows106 : List LiftReceipt := [liftRows57[16]'(by decide), liftRows57[20]'(by decide), liftRows57[19]'(by decide), liftRows57[18]'(by decide), liftRows57[22]'(by decide), liftRows57[17]'(by decide), liftRows57[21]'(by decide)]

private theorem alignedRows106 :
    localRows106.map (fun row => row.record.core) = localKeys106 := by rfl

private def localPlan106 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[7]'(by decide), batch0[30]'(by decide), batch0[34]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide),
  batch2[2]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch2[16]'(by decide), batch2[17]'(by decide), batch2[18]'(by decide),
  batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide), batch2[37]'(by decide), batch2[57]'(by decide), batch3[14]'(by decide),
  batch3[18]'(by decide), batch3[22]'(by decide), batch3[23]'(by decide), batch3[25]'(by decide), batch3[35]'(by decide), batch3[51]'(by decide),
  batch6[55]'(by decide), batch6[63]'(by decide), batch7[16]'(by decide), batch7[17]'(by decide), batch8[8]'(by decide), batch8[14]'(by decide),
  batch8[63]'(by decide), batch9[7]'(by decide), batch9[8]'(by decide), batch9[13]'(by decide), batch9[18]'(by decide), batch9[20]'(by decide),
  batch15[26]'(by decide), batch15[28]'(by decide), batch15[39]'(by decide), batch15[47]'(by decide), batch17[58]'(by decide), batch17[59]'(by decide),
  batch19[53]'(by decide), batch19[61]'(by decide), batch21[25]'(by decide), batch21[38]'(by decide), batch22[22]'(by decide), batch27[31]'(by decide),
  batch27[47]'(by decide), batch27[49]'(by decide), batch30[28]'(by decide), batch30[39]'(by decide), batch30[40]'(by decide), batch33[34]'(by decide),
  batch33[45]'(by decide), batch35[20]'(by decide), batch37[46]'(by decide), batch37[47]'(by decide), batch39[2]'(by decide), batch39[6]'(by decide),
  batch39[10]'(by decide), batch41[9]'(by decide), batch41[10]'(by decide), batch41[59]'(by decide), batch42[4]'(by decide), batch58[26]'(by decide),
  batch58[30]'(by decide), batch62[22]'(by decide), batch62[25]'(by decide), batch62[31]'(by decide), batch81[3]'(by decide), batch81[22]'(by decide),
  batch85[23]'(by decide), batch85[25]'(by decide), batch93[52]'(by decide)
]
  ears := #[]
  accepted := localKeys106.contains
  exactCore := true

private def localIndex106 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901559040527, 3, [1, 4, 9], 25⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩,
  ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040543, 3, [1, 5, 9], 33⟩, ⟨17901559040567, 3, [0, 4, 5, 9], 17⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩,
  ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559048719, 3, [1, 4, 9], 33⟩, ⟨17901559177751, 3, [0, 4, 7], 15⟩, ⟨17901559302671, 3, [1, 5, 9], 33⟩,
  ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559507479, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩,
  ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575760407, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901575883279, 2, [1, 4, 6, 9], 25⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩,
  ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626155543, 2, [3, 4, 6, 7, 8], 23⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩,
  ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩,
  ⟨17910148981271, 3, [0, 4, 7], 23⟩, ⟨17910149104151, 3, [0, 3, 7, 9], 37⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩, ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩,
  ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451314854423, 3, [0, 7, 8], 22⟩, ⟨19001070666295, 3, [0, 5, 7], 25⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩, ⟨20100582294071, 2, [0, 3, 4, 7, 8], 16⟩,
  ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨20104877261335, 2, [0, 2, 3, 6, 7], 16⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900453399, 3, [3, 5, 9], 19⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26697652191767, 3, [0, 5, 8], 15⟩,
  ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩, ⟨17901559040823, 3, [0, 4, 5, 9], 25⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901559171735, 3, [0, 3, 5, 9], 21⟩, ⟨17901559302935, 3, [0, 4, 5, 7], 21⟩, ⟨17905853942327, 3, [0, 3, 7, 9], 45⟩,
  ⟨17905854007959, 3, [0, 3, 5, 9], 29⟩, ⟨17918738983447, 2, [0, 3, 4, 7, 9], 20⟩, ⟨17918739040791, 3, [0, 3, 7, 9], 17⟩, ⟨17918739237399, 3, [0, 5, 7, 9], 21⟩, ⟨22299605559831, 3, [3, 4, 7, 8], 21⟩, ⟨22299605879319, 3, [0, 4, 5, 7], 20⟩,
  ⟨26697652070935, 2, [3, 4, 6, 7, 8], 15⟩, ⟨26697652128279, 3, [0, 3, 8, 9], 21⟩, ⟨17905854079511, 2, [0, 1, 3, 4, 7], 23⟩
]

private theorem localIndexSound106 : checkSeedIndex localPlan106 localIndex106 = true :=
  index_of_summary_map localPlan106 (by decide +kernel)

private def localTags106 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 397497116605822112681084920680327558845882058899561582651, 399310938058404066544043067649914652906923857618383474740,
  1825858471969785148175632092343693175151130720343560249, 4118643150060188369397556847851211903877053527262560280, 395102497416913379832140385141775530989974665802096050223, 3735507572652208823695905100241729135252973077191397403,
  396347743580194714902491764843602756570415802107342422056, 2394559359065967566777152600216276779357763006536028234, 396826623591276659212978375947985878909539733622195421210, 478910793960237802769071414837191983859058020625092652,
  293342469478848772769503646836505844431235272311701517, 3160818821779622307883271846162057882137265992555692036, 397497101990939544885460000036041952349054472561275371554, 4501768496800599000376152045404177442084907802336170035,
  394336280337791809517929463386508991900049733662845440058, 396156146561457983934749393810743186974443430478781874195, 2490341791983227017628437842845353688511622330349457445, 4405930526062884770587112678925635229678232789544013885,
  396443518613790218752559921007443412105010953858210136069, 383128361356542066880490962634385509894214224252768322, 383128361311942617865767797746056986412431812868309038, 219226830348744414840545650916978609043002576338990
]

private theorem localCoverage106 :
    indexedCliqueCoverage localPlan106 localIndex106 17901559171591 34976319896575 localTags106 = true := by decide +kernel

theorem localCovered106 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559171591 x) (upper : packedSubset x 34976319896575)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan106 localIndex106 localIndexSound106
    localCoverage106 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows106 kept (equal rfl ▸ correct) noClique

private def localKeys107 : List Nat := [17901559170575, 17901559174671, 17901559432719]

private def localRows107 : List LiftReceipt := [liftRows57[23]'(by decide), liftRows57[25]'(by decide), liftRows57[24]'(by decide)]

private theorem alignedRows107 :
    localRows107.map (fun row => row.record.core) = localKeys107 := by rfl

private def localPlan107 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[7]'(by decide), batch0[33]'(by decide), batch0[59]'(by decide), batch1[18]'(by decide),
  batch1[29]'(by decide), batch1[40]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch2[8]'(by decide), batch2[9]'(by decide),
  batch2[10]'(by decide), batch2[11]'(by decide), batch2[12]'(by decide), batch2[14]'(by decide), batch2[15]'(by decide), batch2[18]'(by decide),
  batch2[20]'(by decide), batch2[21]'(by decide), batch2[28]'(by decide), batch2[35]'(by decide), batch2[37]'(by decide), batch3[13]'(by decide),
  batch3[14]'(by decide), batch3[15]'(by decide), batch3[23]'(by decide), batch3[26]'(by decide), batch3[38]'(by decide), batch3[44]'(by decide),
  batch6[56]'(by decide), batch7[2]'(by decide), batch7[8]'(by decide), batch7[10]'(by decide), batch7[11]'(by decide), batch7[12]'(by decide),
  batch7[16]'(by decide), batch7[18]'(by decide), batch8[0]'(by decide), batch8[5]'(by decide), batch8[7]'(by decide), batch8[12]'(by decide),
  batch8[13]'(by decide), batch9[10]'(by decide), batch15[29]'(by decide), batch15[38]'(by decide), batch15[45]'(by decide), batch15[46]'(by decide),
  batch17[39]'(by decide), batch17[47]'(by decide), batch17[52]'(by decide), batch19[34]'(by decide), batch19[44]'(by decide), batch19[49]'(by decide),
  batch19[50]'(by decide), batch21[28]'(by decide), batch21[36]'(by decide), batch27[33]'(by decide), batch27[48]'(by decide), batch27[50]'(by decide),
  batch27[60]'(by decide), batch30[25]'(by decide), batch30[31]'(by decide), batch33[36]'(by decide), batch36[53]'(by decide), batch41[3]'(by decide),
  batch41[7]'(by decide), batch41[8]'(by decide), batch41[11]'(by decide), batch41[16]'(by decide), batch41[20]'(by decide), batch41[53]'(by decide),
  batch41[58]'(by decide), batch58[39]'(by decide), batch80[57]'(by decide), batch81[0]'(by decide), batch85[25]'(by decide), batch97[51]'(by decide),
  batch98[26]'(by decide), batch98[27]'(by decide), batch99[15]'(by decide)
]
  ears := #[]
  accepted := localKeys107.contains
  exactCore := true

private def localIndex107 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901559039511, 3, [3, 6, 7], 15⟩, ⟨17901559040527, 3, [1, 4, 9], 25⟩, ⟨17901626147343, 3, [9], 29⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩, ⟨20100582294031, 3, [2, 3, 8], 19⟩,
  ⟨26697652060687, 3, [1, 5, 8], 17⟩, ⟨17901558974007, 3, [0, 3, 4, 6], 32⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039519, 3, [1, 5, 9], 33⟩, ⟨17901559039535, 3, [1, 3, 4, 9], 22⟩,
  ⟨17901559039567, 2, [1, 2, 3, 5, 9], 30⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039631, 3, [3, 5, 6, 7], 43⟩, ⟨17901559039759, 3, [3, 5, 6, 7], 39⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩,
  ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559046703, 2, [0, 1, 4, 5, 9], 28⟩, ⟨17901559047695, 3, [1, 2, 4, 9], 24⟩, ⟨17901559048719, 3, [1, 4, 9], 33⟩, ⟨17901559301655, 3, [1, 4, 9], 33⟩,
  ⟨17901559302671, 3, [1, 5, 9], 33⟩, ⟨17901559304719, 3, [1, 4, 5, 9], 22⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901559498263, 3, [3, 5, 9], 33⟩, ⟨17901559562799, 2, [1, 3, 4, 5, 7], 26⟩, ⟨17901559563791, 2, [1, 2, 3, 5, 9], 26⟩,
  ⟨17901575753239, 3, [4, 6, 8], 30⟩, ⟨17901575815727, 3, [4, 5, 8], 32⟩, ⟨17901575816711, 3, [4, 6, 8], 26⟩, ⟨17901575819791, 3, [4, 5, 9], 39⟩, ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901575823887, 3, [1, 4, 7], 28⟩,
  ⟨17901575883279, 2, [1, 4, 6, 9], 25⟩, ⟨17901575946767, 3, [4, 5, 8], 32⟩, ⟨17901592530455, 3, [6, 8, 9], 32⟩, ⟨17901592535567, 2, [0, 1, 3, 4, 6], 24⟩, ⟨17901592592943, 3, [1, 3, 9], 31⟩, ⟨17901592593935, 3, [3, 5, 8, 9], 33⟩,
  ⟨17901592593943, 2, [0, 2, 3, 6, 9], 24⟩, ⟨17901626148375, 2, [0, 2, 3, 4, 9], 23⟩, ⟨17903706459671, 3, [4, 6, 9], 28⟩, ⟨17903706522159, 2, [1, 4, 5, 7, 9], 22⟩, ⟨17903706523151, 2, [1, 3, 7, 9], 22⟩, ⟨17903706523159, 2, [3, 6, 7, 9], 22⟩,
  ⟨17905853941271, 3, [3, 7, 9], 24⟩, ⟨17905854005807, 2, [0, 1, 5, 7, 9], 21⟩, ⟨17905854009871, 2, [0, 1, 3, 7, 9], 21⟩, ⟨17910148910615, 3, [4, 6, 7], 22⟩, ⟨17910148973103, 2, [1, 3, 4, 7, 9], 20⟩, ⟨17910148974095, 3, [1, 3, 9], 23⟩,
  ⟨17910148974103, 3, [3, 6, 7], 26⟩, ⟨17918738845207, 2, [0, 3, 4, 6, 7], 19⟩, ⟨17918738908695, 2, [0, 3, 4, 7, 9], 19⟩, ⟨18451314787863, 3, [0, 4, 8], 24⟩, ⟨18451314853391, 3, [5, 8, 9], 19⟩, ⟨18176436949519, 3, [0, 4, 7], 24⟩,
  ⟨18451314983439, 3, [5, 7, 8], 32⟩, ⟨19001070601751, 3, [2, 3, 8], 21⟩, ⟨19001070667279, 2, [1, 3, 5, 7], 17⟩, ⟨20100582295063, 2, [0, 3, 4, 6], 16⟩, ⟨22299605550607, 3, [1, 3, 4, 7], 26⟩, ⟨17901558976407, 3, [0, 2, 4, 9], 37⟩,
  ⟨17901559038623, 3, [1, 2, 5, 9], 42⟩, ⟨17901559039823, 3, [1, 2, 5, 9], 35⟩, ⟨17901559041687, 3, [0, 2, 4, 9], 33⟩, ⟨17901559049751, 3, [0, 2, 4, 9], 35⟩, ⟨17901559051791, 3, [1, 2, 5, 9], 33⟩, ⟨17901559113239, 3, [0, 1, 4, 9], 33⟩,
  ⟨17901559170711, 3, [0, 4, 5, 9], 42⟩, ⟨17905854006799, 3, [1, 5, 7], 26⟩, ⟨22299605487127, 3, [4, 7, 8], 28⟩, ⟨22299605550615, 3, [3, 4, 9], 17⟩, ⟨26697652128279, 3, [0, 3, 8, 9], 21⟩, ⟨26697652195863, 3, [0, 5, 9], 17⟩,
  ⟨17901559040783, 3, [0, 5, 6, 7], 41⟩, ⟨17901559042767, 3, [1, 2, 5, 9], 39⟩, ⟨17918739170823, 3, [1, 3, 7, 9], 33⟩
]

private theorem localIndexSound107 : checkSeedIndex localPlan107 localIndex107 = true :=
  index_of_summary_map localPlan107 (by decide +kernel)

private def localTags107 : Array Nat :=
  #[
  1819864762097626364784643439009141756063592405925625867, 392414700816954777855943734852060801303275078610532761624, 394910977857919529237211312905192196409645979725507530827, 2969248110027757063383897408405693854016615687859408919,
  392803843256477107361980683228604411380263898810371080224, 2298771171821921225723293368553475589097605572740124734, 4501768496800599000376152045404177440928872420400037913, 395868800723605717710050950205022403345916537619584389126,
  1825867241158018497838900578417182269425159928336748573, 1724076574987389939258120180361433122019398484013678616, 395294113434279371716856666488112093432040284875386257427, 396635060187144485369822961655000935001130264470018527260,
  393755578968936547777427032254418641780138096279071232003, 4405930526064279247726430171081652814014831515679592458, 393468236054957291380889250312449097846934421755784335376, 393091111543354120489284365282730172207127969358720208906,
  2298771080231360411963252728277938890506173618462261319, 392414702278478716272332743292826189544422212723124338713, 395581459272087031028105462845544101195382108037516562509, 2490341791983227017628437837893517659906941169153019931,
  398454835705895584193631495178731781215194689473576173599, 1825867241113417688006575159695951068569659854768967685, 396251869072718904754892081540150202826409800637840162840, 3160818821779622307883271846162057882137283864181936161,
  2490341791983227038948334688692251686393729852695121931, 395294113434279371716856669741476620302292245784976949279, 287354697493711494163781267932310489658413110793605148, 393659797998881271454897350461147747567590092157790060548,
  766395473666572515525056656106346790943244411220725826, 383128269899792550894309531554943095594582924167741443, 3256601254607680139049144342970379946981235082668605486, 397592881592399488976470989786789345180830372585319956519,
  478910794028514438865426142152285018445131134981378099, 392324877017290549281271515567422239715923984567812358157, 394049001638985354225418833377306886532241468701955788810, 393953140285091182972110935480477926690578722060381716483,
  11884344137590743521149717839875
]

private theorem localCoverage107 :
    indexedCliqueCoverage localPlan107 localIndex107 17901559170567 34976319897599 localTags107 = true := by decide +kernel

theorem localCovered107 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559170567 x) (upper : packedSubset x 34976319897599)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan107 localIndex107 localIndexSound107
    localCoverage107 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows107 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys108 : List Nat := []

private def localRows108 : List LiftReceipt := []

private theorem alignedRows108 :
    localRows108.map (fun row => row.record.core) = localKeys108 := by rfl

private def localPlan108 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys108.contains
  exactCore := true

private def localIndex108 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound108 : checkSeedIndex localPlan108 localIndex108 = true :=
  index_of_summary_map localPlan108 (by decide +kernel)

private def localTags108 : Array Nat :=
  #[
  45
]

private theorem localCoverage108 :
    indexedCliqueCoverage localPlan108 localIndex108 17901559005703 34976319864831 localTags108 = true := by decide +kernel

theorem localCovered108 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559005703 x) (upper : packedSubset x 34976319864831)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan108 localIndex108 localIndexSound108
    localCoverage108 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows108 kept (equal rfl ▸ correct) noClique

private def localKeys109 : List Nat := [17901559071255, 17901559071263, 17901559075351, 17901559333399, 17905854038551, 22299605582359, 22299605586455, 22299605844503]

private def localRows109 : List LiftReceipt := [liftRows57[26]'(by decide), liftRows57[31]'(by decide), liftRows58[0]'(by decide), liftRows57[29]'(by decide), liftRows57[28]'(by decide), liftRows57[27]'(by decide), liftRows58[1]'(by decide), liftRows57[30]'(by decide)]

private theorem alignedRows109 :
    localRows109.map (fun row => row.record.core) = localKeys109 := by rfl

private def localPlan109 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[8]'(by decide), batch0[30]'(by decide), batch0[33]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[59]'(by decide),
  batch1[18]'(by decide), batch1[29]'(by decide), batch1[32]'(by decide), batch2[2]'(by decide), batch2[3]'(by decide), batch2[4]'(by decide),
  batch2[22]'(by decide), batch2[26]'(by decide), batch2[27]'(by decide), batch2[34]'(by decide), batch2[40]'(by decide), batch2[41]'(by decide),
  batch2[42]'(by decide), batch2[43]'(by decide), batch2[44]'(by decide), batch3[9]'(by decide), batch3[28]'(by decide), batch3[37]'(by decide),
  batch3[45]'(by decide), batch3[48]'(by decide), batch3[54]'(by decide), batch7[1]'(by decide), batch7[7]'(by decide), batch7[10]'(by decide),
  batch7[11]'(by decide), batch7[12]'(by decide), batch7[13]'(by decide), batch7[29]'(by decide), batch8[6]'(by decide), batch8[8]'(by decide),
  batch8[16]'(by decide), batch8[17]'(by decide), batch9[7]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[14]'(by decide),
  batch15[37]'(by decide), batch15[39]'(by decide), batch15[44]'(by decide), batch15[49]'(by decide), batch15[51]'(by decide), batch15[52]'(by decide),
  batch17[46]'(by decide), batch17[53]'(by decide), batch17[56]'(by decide), batch19[38]'(by decide), batch19[43]'(by decide), batch19[45]'(by decide),
  batch19[53]'(by decide), batch19[54]'(by decide), batch21[37]'(by decide), batch27[41]'(by decide), batch27[51]'(by decide), batch27[53]'(by decide),
  batch27[54]'(by decide), batch30[26]'(by decide), batch30[33]'(by decide), batch30[34]'(by decide), batch33[37]'(by decide), batch33[39]'(by decide),
  batch36[49]'(by decide), batch37[50]'(by decide), batch39[3]'(by decide), batch41[7]'(by decide), batch41[17]'(by decide), batch41[18]'(by decide),
  batch41[22]'(by decide), batch41[23]'(by decide), batch41[24]'(by decide), batch41[25]'(by decide), batch41[29]'(by decide), batch41[30]'(by decide),
  batch41[31]'(by decide), batch41[32]'(by decide), batch41[33]'(by decide), batch41[35]'(by decide), batch42[5]'(by decide), batch42[8]'(by decide),
  batch42[10]'(by decide), batch42[11]'(by decide), batch42[12]'(by decide), batch42[13]'(by decide), batch42[20]'(by decide), batch42[21]'(by decide),
  batch42[23]'(by decide), batch42[24]'(by decide), batch42[37]'(by decide), batch46[9]'(by decide), batch58[31]'(by decide), batch58[40]'(by decide),
  batch58[45]'(by decide), batch75[22]'(by decide), batch75[23]'(by decide), batch90[5]'(by decide)
]
  ears := #[]
  accepted := localKeys109.contains
  exactCore := true

private def localIndex109 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559046671, 3, [1, 4, 7], 17⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626147343, 3, [9], 29⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩,
  ⟨20100582294031, 3, [2, 3, 8], 19⟩, ⟨26697652060687, 3, [1, 5, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038751, 3, [1, 3, 5, 9], 33⟩,
  ⟨17901559042591, 3, [1, 5, 9], 26⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042703, 3, [3, 5, 6, 7], 43⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559071287, 3, [0, 4, 5, 7], 20⟩, ⟨17901559071375, 3, [2, 3, 5, 9], 39⟩,
  ⟨17901559071383, 3, [0, 3, 5, 7], 25⟩, ⟨17901559071511, 3, [0, 3, 5, 9], 23⟩, ⟨17901559013911, 3, [0, 4, 7], 17⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559562783, 3, [1, 3, 5, 7], 24⟩,
  ⟨17901559566863, 3, [1, 3, 5, 9], 29⟩, ⟨17901559530007, 3, [0, 3, 5, 7], 21⟩, ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901575815711, 3, [0, 2, 5, 9], 26⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901575819791, 3, [4, 5, 9], 39⟩,
  ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901575823887, 3, [1, 4, 7], 28⟩, ⟨17901575848471, 3, [0, 2, 5, 9], 26⟩, ⟨17901576339983, 3, [1, 5, 7], 28⟩, ⟨17901592592927, 2, [0, 1, 3, 5], 24⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩,
  ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩, ⟨17901592625687, 2, [0, 2, 3, 5, 9], 24⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901626151447, 3, [0, 3, 4, 9], 24⟩, ⟨17901626155543, 2, [3, 4, 6, 7, 8], 23⟩, ⟨17901626114583, 3, [9], 29⟩,
  ⟨17903706522143, 2, [1, 4, 5, 7, 9], 22⟩, ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903706526231, 3, [0, 7, 9], 23⟩, ⟨17903706530327, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17903706554903, 3, [0, 5, 7, 9], 31⟩,
  ⟨17905854005791, 3, [7, 8, 9], 30⟩, ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17910148915743, 3, [0, 1, 2, 9], 22⟩, ⟨17910148973087, 2, [1, 3, 4, 7, 9], 20⟩, ⟨17910148973111, 3, [0, 7, 9], 21⟩,
  ⟨17910148981271, 3, [0, 4, 7], 23⟩, ⟨17910149005847, 3, [5, 7, 9], 23⟩, ⟨17918738874903, 3, [0, 5, 7, 9], 21⟩, ⟨18451314852383, 3, [1, 7, 8], 21⟩, ⟨18451314856471, 3, [0, 4, 9], 19⟩, ⟨18451314860567, 3, [0, 4, 7, 8], 30⟩,
  ⟨18451314885143, 3, [5, 7, 8], 32⟩, ⟨19001070666271, 2, [1, 3, 5, 7], 17⟩, ⟨19001070670359, 3, [0, 3, 8], 19⟩, ⟨19001070699031, 3, [0, 5, 7], 17⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨20100582261271, 3, [2, 3, 8], 19⟩,
  ⟨22299605549599, 3, [5, 7, 8], 32⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩, ⟨26697652027927, 3, [0, 5, 8], 17⟩, ⟨17901559038623, 3, [1, 2, 5, 9], 42⟩, ⟨17901559050783, 3, [1, 2, 5, 9], 33⟩, ⟨17901559050807, 3, [0, 4, 5], 30⟩,
  ⟨17901559071319, 3, [2, 3, 5, 9], 39⟩, ⟨17901559006007, 2, [0, 1, 3, 5, 9], 30⟩, ⟨17901559071631, 3, [1, 2, 5, 9], 33⟩, ⟨17901559006103, 3, [0, 3, 5, 9], 35⟩, ⟨17901559075383, 3, [0, 4, 5, 9], 23⟩, ⟨17901559009943, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901559075607, 3, [0, 3, 5, 9], 29⟩, ⟨17901559013943, 2, [0, 1, 4, 5, 9], 29⟩, ⟨17901559079575, 3, [0, 4, 5, 7], 33⟩, ⟨17901559018007, 3, [0, 4, 9], 28⟩, ⟨17901559304735, 3, [1, 4, 5], 30⟩, ⟨17901559308831, 2, [0, 1, 2, 5, 9], 28⟩,
  ⟨17901559267991, 2, [0, 1, 3, 5, 7], 28⟩, ⟨17901559333655, 2, [0, 1, 3, 5, 7], 28⟩, ⟨17901559337495, 3, [0, 4, 5, 9], 23⟩, ⟨17901559276055, 3, [0, 1, 4, 7], 24⟩, ⟨17901559530039, 2, [0, 3, 4, 5, 7], 27⟩, ⟨17901559530135, 3, [0, 3, 5, 7], 33⟩,
  ⟨17901559534103, 3, [0, 3, 5, 9], 29⟩, ⟨17901559538199, 3, [0, 3, 5, 7], 24⟩, ⟨17901559792151, 2, [0, 1, 3, 5, 7], 27⟩, ⟨17901576077879, 3, [4, 5, 8], 28⟩, ⟨17905853973047, 2, [0, 1, 5, 7, 9], 22⟩, ⟨17905854235159, 3, [0, 5, 7, 9], 45⟩,
  ⟨17905854497303, 3, [0, 2, 5, 9], 29⟩, ⟨19001070674455, 2, [0, 3, 4, 8], 18⟩, ⟨19001070699031, 3, [0, 3, 5, 7], 31⟩, ⟨17901575791127, 3, [1, 4, 7], 28⟩
]

private theorem localIndexSound109 : checkSeedIndex localPlan109 localIndex109 = true :=
  index_of_summary_map localPlan109 (by decide +kernel)

private def localTags109 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 3735507572653610468163035017103718997783245087088250948, 397592880130875562810205651808037384441874712049243193384,
  396826690819726169258538995888428485337998387474342678575, 3735507572652208823695905100241729135252990729507901481, 398071846370576414472525409600369300752098942879571443752, 2394559359065967588455306837335147296428698380940021816,
  397497099159549143670843377553498093684559559198188175386, 401807162485220686663612948659524638360658374815598383108, 1819864762099049787468637676483816939056656080814211091, 395677234397384615751438390472752304557744204996048125976,
  397688602550189099983025012630896456176264495905814089760, 1245159935465256268672264583185882462995477187341193271, 3927078284404074068174510350563953649944489787382759442, 396347715811730491857676241736350113011141804169995419690,
  1724237340256698978898764753142158828286154126884212738, 392318918384126721385886560851577029484693875808936656915, 2394559450678816875326471285783134791015167242601828358, 4405930526062903486475563957741060822887470536731852826,
  2304770636221573606217513536199321978701134505538551813, 389216977222291002004425797018952748896213431758749721, 1819864762097626364784643439009141756079372618281844781, 383128362605387540574626996328378606993389813566144536,
  6806449981264784136832594305121122225986698083375448110, 2394559359065967566777140790297240270102682377398976518, 398832033201883476275806084203930181287042984003000795162, 395773016830234957313689642937511876823582085780964573227,
  395198326616968705020354122875820921984898131806339600414, 399598257587911104957275037498776133632640611528446447642, 399598259049524246354458168432107740452318269172101812267, 1724076483106929306111340947551226474081669360820883505,
  478972085685111491739888842532006474038618160679616531, 383128269899811628000465966295310762074756676106190861, 4310154032192300526317250146598080262614633022678171694, 5630163463725789983271620378632
]

private theorem localCoverage109 :
    indexedCliqueCoverage localPlan109 localIndex109 17901559071239 34976319796223 localTags109 = true := by decide +kernel

theorem localCovered109 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559071239 x) (upper : packedSubset x 34976319796223)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan109 localIndex109 localIndexSound109
    localCoverage109 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows109 kept (equal rfl ▸ correct) noClique

private def localKeys110 : List Nat := [17901559073303, 17901559077399, 17901559335447]

private def localRows110 : List LiftReceipt := [liftRows58[2]'(by decide), liftRows58[4]'(by decide), liftRows58[3]'(by decide)]

private theorem alignedRows110 :
    localRows110.map (fun row => row.record.core) = localKeys110 := by rfl

private def localPlan110 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[7]'(by decide), batch0[30]'(by decide), batch0[34]'(by decide), batch1[52]'(by decide), batch2[3]'(by decide),
  batch2[7]'(by decide), batch2[16]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide),
  batch2[37]'(by decide), batch3[14]'(by decide), batch3[22]'(by decide), batch3[23]'(by decide), batch3[31]'(by decide), batch3[35]'(by decide),
  batch6[58]'(by decide), batch6[59]'(by decide), batch6[63]'(by decide), batch7[13]'(by decide), batch7[22]'(by decide), batch8[4]'(by decide),
  batch8[8]'(by decide), batch8[14]'(by decide), batch8[63]'(by decide), batch9[7]'(by decide), batch9[13]'(by decide), batch9[14]'(by decide),
  batch15[39]'(by decide), batch15[47]'(by decide), batch17[44]'(by decide), batch17[56]'(by decide), batch17[59]'(by decide), batch19[54]'(by decide),
  batch20[2]'(by decide), batch21[37]'(by decide), batch27[37]'(by decide), batch27[49]'(by decide), batch30[33]'(by decide), batch33[37]'(by decide),
  batch33[39]'(by decide), batch39[3]'(by decide), batch41[5]'(by decide), batch41[10]'(by decide), batch41[26]'(by decide), batch41[27]'(by decide),
  batch41[28]'(by decide), batch41[34]'(by decide), batch42[12]'(by decide), batch42[22]'(by decide), batch46[1]'(by decide), batch58[32]'(by decide),
  batch75[23]'(by decide), batch81[1]'(by decide), batch81[4]'(by decide), batch89[0]'(by decide), batch90[2]'(by decide), batch98[25]'(by decide)
]
  ears := #[]
  accepted := localKeys110.contains
  exactCore := true

private def localIndex110 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901559040527, 3, [1, 4, 9], 25⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩,
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040543, 3, [1, 5, 9], 33⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩,
  ⟨17901559048719, 3, [1, 4, 9], 33⟩, ⟨17901559302671, 3, [1, 5, 9], 33⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559507479, 2, [3, 4, 5, 6, 7], 26⟩,
  ⟨17901575756303, 3, [4, 6, 8], 30⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901575760407, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901575848471, 3, [0, 2, 5, 9], 26⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901592533519, 2, [0, 1, 3, 6, 8], 24⟩,
  ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901626155543, 2, [3, 4, 6, 7, 8], 23⟩, ⟨17901626114583, 3, [9], 29⟩,
  ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17910149005847, 3, [5, 7, 9], 23⟩,
  ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨17918738874903, 3, [0, 5, 7, 9], 21⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨18451314854423, 3, [0, 7, 8], 22⟩, ⟨19001070670359, 3, [0, 3, 8], 19⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩,
  ⟨20100582261271, 3, [2, 3, 8], 19⟩, ⟨26697652027927, 3, [0, 5, 8], 17⟩, ⟨17901558979407, 3, [1, 4, 5, 6], 37⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901559073335, 3, [0, 4, 5, 9], 23⟩, ⟨17901559007895, 2, [0, 2, 3, 5, 9], 31⟩,
  ⟨17901559008023, 3, [3, 5, 6, 7], 39⟩, ⟨17901559015959, 3, [0, 2, 4, 9], 24⟩, ⟨17901559337495, 3, [0, 4, 5, 9], 23⟩, ⟨17901559532055, 2, [0, 2, 3, 5, 9], 27⟩, ⟨17901575784967, 3, [4, 6, 8], 26⟩, ⟨17905853975063, 3, [0, 5, 7], 26⟩,
  ⟨19001070699031, 3, [0, 3, 5, 7], 31⟩, ⟨22299605555735, 3, [0, 3, 7, 8], 20⟩, ⟨22299605518871, 3, [0, 3, 4, 7], 26⟩, ⟨17901559020055, 3, [0, 2, 5, 9], 33⟩, ⟨17901575850503, 2, [0, 2, 3, 6, 9], 27⟩, ⟨17901559007887, 3, [1, 2, 4, 9], 41⟩
]

private theorem localIndexSound110 : checkSeedIndex localPlan110 localIndex110 = true :=
  index_of_summary_map localPlan110 (by decide +kernel)

private def localTags110 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 394336281799293445828068356943280019781573948888701210667, 3927078284404074068174510350563953649944489787382763571,
  395294104665983168855481282282214097684678968435041566762, 392516447729464734186047086514150904850228600753085812739, 395198341141264245897671737873712989839816754209116721172, 395485684055198902505229485545230267837481858783782637594,
  2298771080231360411963249405646949210480306334090858526, 393378505609823781231829016918534498187994319000746332161, 676467817199108583038879376652674701699159884652806152, 772245864630222912137745355957592027860501609878585352,
  4405930526062884749282794308193412893282037105481220099, 3735507572652208823695905100241729135252973076922302469, 395677232935771456319232700955242536044678148674793570344, 3065036388862362857052744228583050345339471538105028640,
  2298771080231360433501222244159156901726695640178626610, 1825845318276641507007749581420556230968962270749130777, 394719373531496197848186372583039300539551824986559283224, 394527808574427934479721570046263678256777480694263582739,
  772250250071766203184786138955381253463849454875381778, 393180954432569131445780408707723840532392692928217350147, 397975935233857591901689923617004646515589252994803372040, 102
]

private theorem localCoverage110 :
    indexedCliqueCoverage localPlan110 localIndex110 17901559073287 34976319798271 localTags110 = true := by decide +kernel

theorem localCovered110 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559073287 x) (upper : packedSubset x 34976319798271)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan110 localIndex110 localIndexSound110
    localCoverage110 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows110 kept (equal rfl ▸ correct) noClique

private def localKeys111 : List Nat := []

private def localRows111 : List LiftReceipt := []

private theorem alignedRows111 :
    localRows111.map (fun row => row.record.core) = localKeys111 := by rfl

private def localPlan111 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys111.contains
  exactCore := true

private def localIndex111 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound111 : checkSeedIndex localPlan111 localIndex111 = true :=
  index_of_summary_map localPlan111 (by decide +kernel)

private def localTags111 : Array Nat :=
  #[
  631363141643
]

private theorem localCoverage111 :
    indexedCliqueCoverage localPlan111 localIndex111 17901559072263 34976319799295 localTags111 = true := by decide +kernel

theorem localCovered111 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559072263 x) (upper : packedSubset x 34976319799295)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan111 localIndex111 localIndexSound111
    localCoverage111 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows111 kept (equal rfl ▸ correct) noClique

private def localKeys112 : List Nat := []

private def localRows112 : List LiftReceipt := []

private theorem alignedRows112 :
    localRows112.map (fun row => row.record.core) = localKeys112 := by rfl

private def localPlan112 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys112.contains
  exactCore := true

private def localIndex112 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound112 : checkSeedIndex localPlan112 localIndex112 = true :=
  index_of_summary_map localPlan112 (by decide +kernel)

private def localTags112 : Array Nat :=
  #[
  119
]

private theorem localCoverage112 :
    indexedCliqueCoverage localPlan112 localIndex112 17901559202311 34976319930367 localTags112 = true := by decide +kernel

theorem localCovered112 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901559202311 x) (upper : packedSubset x 34976319930367)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan112 localIndex112 localIndexSound112
    localCoverage112 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows112 kept (equal rfl ▸ correct) noClique

private def localKeys113 : List Nat := []

private def localRows113 : List LiftReceipt := []

private theorem alignedRows113 :
    localRows113.map (fun row => row.record.core) = localKeys113 := by rfl

private def localPlan113 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys113.contains
  exactCore := true

private def localIndex113 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound113 : checkSeedIndex localPlan113 localIndex113 = true :=
  index_of_summary_map localPlan113 (by decide +kernel)

private def localTags113 : Array Nat :=
  #[
  46
]

private theorem localCoverage113 :
    indexedCliqueCoverage localPlan113 localIndex113 17901567361543 34976328081959 localTags113 = true := by decide +kernel

theorem localCovered113 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567361543 x) (upper : packedSubset x 34976328081959)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan113 localIndex113 localIndexSound113
    localCoverage113 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows113 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys114 : List Nat := [17901567361559, 17901567885847, 17901584138775, 17901600915991, 17901601440279, 17901634470423, 17901668024855, 17903714845207, 17903731622423, 17903748399639, 17905862328855, 17910157296151, 17910190850583, 17912304779799, 17912338334231, 18451323175447, 18451339952663, 19001078989335, 19001112543767, 19003226472983, 19003260027415, 19009668923927, 19009702478359, 19011816407575, 19011849962007, 20100590617111, 22299613872663, 22299614396951, 22299630649879, 22299647427095, 22301761356311, 22301794910743, 22308203807255, 22308237361687, 22310351290903, 22310384845335, 22849369686551, 22849386463767, 23399125500439, 23399159054871, 23401272984087, 23401306538519, 23407715435031, 23407748989463, 23409862918679, 23409896473111, 26697660383767, 26697660908055, 26697677160983, 26697693938199, 26697727492631, 26697761047063, 27797172011543, 27797205565975, 31095706894871, 31095707419159]

private def localRows114 : List LiftReceipt := [liftRows58[5]'(by decide), liftRows59[24]'(by decide), liftRows59[18]'(by decide), liftRows58[30]'(by decide), liftRows59[28]'(by decide), liftRows58[28]'(by decide), liftRows59[16]'(by decide), liftRows58[20]'(by decide), liftRows59[23]'(by decide), liftRows59[8]'(by decide), liftRows58[19]'(by decide), liftRows58[15]'(by decide), liftRows59[4]'(by decide), liftRows58[24]'(by decide), liftRows59[12]'(by decide), liftRows58[13]'(by decide), liftRows59[21]'(by decide), liftRows58[10]'(by decide), liftRows59[1]'(by decide), liftRows58[22]'(by decide), liftRows59[10]'(by decide), liftRows58[17]'(by decide), liftRows59[6]'(by decide), liftRows58[26]'(by decide), liftRows59[14]'(by decide), liftRows58[9]'(by decide), liftRows58[7]'(by decide), liftRows59[26]'(by decide), liftRows59[20]'(by decide), liftRows59[0]'(by decide), liftRows58[21]'(by decide), liftRows59[9]'(by decide), liftRows58[16]'(by decide), liftRows59[5]'(by decide), liftRows58[25]'(by decide), liftRows59[13]'(by decide), liftRows58[14]'(by decide), liftRows59[22]'(by decide), liftRows58[12]'(by decide), liftRows59[3]'(by decide), liftRows58[23]'(by decide), liftRows59[11]'(by decide), liftRows58[18]'(by decide), liftRows59[7]'(by decide), liftRows58[27]'(by decide), liftRows59[15]'(by decide), liftRows58[6]'(by decide), liftRows59[25]'(by decide), liftRows59[19]'(by decide), liftRows58[31]'(by decide), liftRows58[29]'(by decide), liftRows59[17]'(by decide), liftRows58[11]'(by decide), liftRows59[2]'(by decide), liftRows58[8]'(by decide), liftRows59[27]'(by decide)]

private theorem alignedRows114 :
    localRows114.map (fun row => row.record.core) = localKeys114 := by rfl

private def localPlan114 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch0[62]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide),
  batch1[33]'(by decide), batch7[55]'(by decide), batch8[59]'(by decide), batch9[52]'(by decide), batch9[62]'(by decide), batch16[40]'(by decide),
  batch17[7]'(by decide), batch18[20]'(by decide), batch18[34]'(by decide), batch18[45]'(by decide), batch18[55]'(by decide), batch19[24]'(by decide),
  batch20[31]'(by decide), batch20[41]'(by decide), batch21[19]'(by decide), batch22[3]'(by decide), batch22[19]'(by decide), batch28[25]'(by decide),
  batch28[45]'(by decide), batch28[55]'(by decide), batch29[29]'(by decide), batch29[41]'(by decide), batch29[55]'(by decide), batch31[7]'(by decide),
  batch31[21]'(by decide), batch31[36]'(by decide), batch32[33]'(by decide), batch33[17]'(by decide), batch33[56]'(by decide), batch34[23]'(by decide),
  batch34[24]'(by decide), batch34[33]'(by decide), batch35[10]'(by decide), batch35[24]'(by decide), batch35[41]'(by decide), batch36[17]'(by decide),
  batch36[27]'(by decide), batch37[20]'(by decide), batch37[21]'(by decide), batch37[41]'(by decide), batch37[53]'(by decide), batch38[48]'(by decide),
  batch40[34]'(by decide), batch40[52]'(by decide), batch40[62]'(by decide), batch40[63]'(by decide), batch41[2]'(by decide), batch47[34]'(by decide),
  batch48[18]'(by decide), batch57[4]'(by decide), batch63[50]'(by decide), batch75[63]'(by decide), batch86[11]'(by decide)
]
  ears := #[]
  accepted := localKeys114.contains
  exactCore := true

private def localIndex114 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918747230743, 3, [0, 7, 8, 9], 19⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩,
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901584663063, 3, [0, 5, 8, 9], 21⟩, ⟨17901617693207, 3, [0, 6, 8, 9], 15⟩, ⟨17901634994711, 3, [5, 6, 8, 9], 17⟩, ⟨17901651247639, 3, [0, 6, 8, 9], 22⟩, ⟨17903715369495, 3, [0, 4, 5, 9], 33⟩,
  ⟨17903781954071, 3, [0, 6, 8, 9], 28⟩, ⟨17905862853143, 3, [0, 3, 5, 9], 33⟩, ⟨17905879106071, 3, [0, 5, 6, 9], 37⟩, ⟨17905895883287, 3, [0, 5, 8, 9], 23⟩, ⟨17905929437719, 3, [0, 6, 9], 24⟩, ⟨17908009812503, 3, [0, 7, 9], 23⟩,
  ⟨17910174073367, 3, [0, 4, 8, 9], 34⟩, ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩, ⟨17914452263447, 3, [0, 5, 9], 25⟩, ⟨17918806475287, 2, [5, 6, 7, 8, 9], 19⟩, ⟨17920903102999, 3, [0, 4, 7], 26⟩, ⟨18451323699735, 3, [0, 5, 9], 28⟩,
  ⟨18451356729879, 3, [0, 6, 9], 20⟩, ⟨18451390284311, 3, [0, 6, 9], 24⟩, ⟨18453470659095, 3, [1, 4, 8, 9], 28⟩, ⟨18455618142743, 3, [5, 6, 9], 18⟩, ⟨18459913110039, 3, [4, 8, 9], 20⟩, ⟨19001079513623, 3, [0, 5, 8, 9], 27⟩,
  ⟨19001095766551, 2, [0, 2, 6, 8, 9], 17⟩, ⟨19001146098199, 3, [3, 6, 8], 17⟩, ⟨19005373956631, 2, [0, 3, 5, 8, 9], 17⟩, ⟨19550834803223, 2, [0, 1, 3, 6, 8], 17⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100607394327, 3, [6, 8, 9], 21⟩,
  ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100657725975, 3, [0, 6, 8, 9], 20⟩, ⟨20102738100759, 2, [0, 4, 6, 8, 9], 16⟩, ⟨19830007677463, 3, [0, 2, 6, 7], 18⟩, ⟨20109180551703, 3, [4, 6, 9], 16⟩, ⟨20650346430999, 3, [6, 8, 9], 21⟩,
  ⟨21200102244887, 3, [6, 8, 9], 27⟩, ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩, ⟨22299655815703, 2, [0, 2, 8, 9], 15⟩, ⟨22301769744919, 3, [4, 7, 8], 16⟩, ⟨22303908839959, 3, [0, 5, 9], 15⟩, ⟨24223759221271, 2, [0, 2, 6, 8, 9], 15⟩,
  ⟨27247416197655, 3, [0, 4, 8], 15⟩, ⟨28896683639319, 2, [0, 2, 6, 8, 9], 14⟩, ⟨31095715283479, 3, [0, 4, 8], 21⟩, ⟨31095732060695, 3, [0, 7, 8], 19⟩, ⟨32195210134039, 3, [0, 5, 8], 15⟩, ⟨17901618217495, 2, [0, 5, 6, 8, 9], 25⟩,
  ⟨17901651771927, 2, [0, 5, 6, 8, 9], 24⟩, ⟨17903765176855, 3, [0, 6, 8, 9], 34⟩, ⟨17920894714391, 3, [0, 7, 8, 9], 31⟩, ⟨19001146098199, 3, [0, 6, 8, 9], 28⟩, ⟨26697694462487, 3, [5, 6, 8, 9], 17⟩
]

private theorem localIndexSound114 : checkSeedIndex localPlan114 localIndex114 = true :=
  index_of_summary_map localPlan114 (by decide +kernel)

private def localTags114 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 3933074917188906971737332421664589429967414196943388715, 4118643150060188390681107615662979201101711129621233706, 3927078284404074089276329386395239452319503077537218607,
  4501768496800599021644121882002843084661462094255423530, 3927078284404074068174832417992783368318689428124667910, 3160818912879551754674960203450923335549178880853737514, 395964527528985240158063685979549795794212025216956563490,
  3262540888473236990203868522240724826511282666339958825, 3933061762670637459677512055015470472045757831546667047, 2975221359256098396452744561529490621504118323472433194, 395868745096179486113577690019202896458648072136102576160,
  3735507572652208823695905105177848668182216345942298655, 4022860808488179131758504609200218884121457864263401512, 3831295851488197546109584216225687771860830310103973931, 4118643150061580825939300494248985709375489586741510185,
  3256601254609068512249539024146967116259295821266550831, 3933058839667362797871675647645805039479718519681581095, 3735507663306129151332793159435070126147023958203629610, 4022860808488163138487259329992212452413000616241594408,
  3065036479962292984398782700553381677395315074930769963, 397784412842178498650788778760906503785327405285035343905, 3735507572652208823695905100241804472907583308179836952, 3837269100046138677403675739268077070657154165154316328,
  394048903809364097831768227830812922014825672048242196521, 396634994328114066512525121676621123627081397454118064142, 3065036388863752251151839147604069984608334816242176035, 392516441883035867584146167135916592097550299640855920673,
  2969248110027757084615523469543746274499615192641310738, 4501768496912104768078583815011191448084844346070859808, 3256601254607680160239231395389540919016371763330285615, 3065036388863751910885371179730294061624629653945188391,
  395102542723553345834478004275954670091847229241632620577, 393570007630552685527067741817903137249588422002367139863, 17820091289611
]

private theorem localCoverage114 :
    indexedCliqueCoverage localPlan114 localIndex114 17901567361559 34976327811607 localTags114 = true := by decide +kernel

theorem localCovered114 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567361559 x) (upper : packedSubset x 34976327811607)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan114 localIndex114 localIndexSound114
    localCoverage114 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows114 kept (equal rfl ▸ correct) noClique

private def localKeys115 : List Nat := [17901567623703, 17901568147991, 17901601178135, 17903715107351, 17903748661783, 17910157558295, 17910191112727, 17912305041943, 17912338596375, 19001079251479, 19001112805911, 19003226735127, 19003260289559, 19009669186071, 19009702740503, 19011816669719, 19011850224151, 22299614134807, 22299647689239, 22301761618455, 22301795172887, 22308204069399, 22308237623831, 22310351553047, 22310385107479, 23399125762583, 23399159317015, 23401273246231, 23401306800663, 23407715697175, 23407749251607, 23409863180823, 23409896735255, 26697660645911, 26697694200343, 31095707157015]

private def localRows115 : List LiftReceipt := [liftRows59[29]'(by decide), liftRows61[0]'(by decide), liftRows60[15]'(by decide), liftRows60[7]'(by decide), liftRows60[24]'(by decide), liftRows60[3]'(by decide), liftRows60[20]'(by decide), liftRows60[11]'(by decide), liftRows60[28]'(by decide), liftRows60[1]'(by decide), liftRows60[18]'(by decide), liftRows60[9]'(by decide), liftRows60[26]'(by decide), liftRows60[5]'(by decide), liftRows60[22]'(by decide), liftRows60[13]'(by decide), liftRows60[30]'(by decide), liftRows59[31]'(by decide), liftRows60[17]'(by decide), liftRows60[8]'(by decide), liftRows60[25]'(by decide), liftRows60[4]'(by decide), liftRows60[21]'(by decide), liftRows60[12]'(by decide), liftRows60[29]'(by decide), liftRows60[2]'(by decide), liftRows60[19]'(by decide), liftRows60[10]'(by decide), liftRows60[27]'(by decide), liftRows60[6]'(by decide), liftRows60[23]'(by decide), liftRows60[14]'(by decide), liftRows60[31]'(by decide), liftRows59[30]'(by decide), liftRows60[16]'(by decide), liftRows60[0]'(by decide)]

private theorem alignedRows115 :
    localRows115.map (fun row => row.record.core) = localKeys115 := by rfl

private def localPlan115 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch0[62]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide),
  batch7[54]'(by decide), batch8[59]'(by decide), batch16[40]'(by decide), batch18[4]'(by decide), batch18[19]'(by decide), batch18[31]'(by decide),
  batch18[43]'(by decide), batch19[22]'(by decide), batch20[29]'(by decide), batch21[58]'(by decide), batch22[30]'(by decide), batch28[24]'(by decide),
  batch29[29]'(by decide), batch30[50]'(by decide), batch31[17]'(by decide), batch33[56]'(by decide), batch34[12]'(by decide), batch37[14]'(by decide),
  batch39[31]'(by decide), batch40[43]'(by decide), batch40[63]'(by decide), batch46[50]'(by decide), batch47[28]'(by decide), batch56[59]'(by decide),
  batch62[43]'(by decide), batch81[51]'(by decide), batch85[61]'(by decide)
]
  ears := #[]
  accepted := localKeys115.contains
  exactCore := true

private def localIndex115 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918747230743, 3, [0, 7, 8, 9], 19⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17901584400919, 3, [0, 4, 8, 9], 14⟩, ⟨17901617693207, 3, [0, 6, 8, 9], 15⟩, ⟨17903715369495, 3, [0, 4, 5, 9], 33⟩, ⟨17905854726679, 3, [3, 4, 5, 7], 31⟩, ⟨17905862590999, 3, [5, 7, 9], 21⟩, ⟨17905870979607, 2, [0, 5, 6, 7, 9], 21⟩,
  ⟨17905887756823, 3, [5, 7, 8, 9], 39⟩, ⟨17908001686039, 3, [4, 5, 7, 9], 31⟩, ⟨17910165946903, 2, [0, 1, 4, 6, 7], 20⟩, ⟨17918755881495, 2, [0, 1, 5, 6, 7], 19⟩, ⟨17927329038871, 3, [0, 1, 5, 7], 25⟩, ⟨18451323437591, 3, [0, 4, 9], 20⟩,
  ⟨18453470659095, 3, [1, 4, 8, 9], 28⟩, ⟨19001071387159, 3, [0, 2, 5, 7], 21⟩, ⟨19001087640087, 2, [0, 2, 8, 9], 17⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩, ⟨22299622523415, 3, [0, 4, 8], 17⟩,
  ⟨26697669034519, 3, [0, 1, 4, 5], 16⟩, ⟨27797163885079, 3, [4, 7, 8], 16⟩, ⟨31095732060695, 3, [0, 7, 8], 19⟩, ⟨17901584925207, 2, [0, 4, 5, 8, 9], 26⟩, ⟨17901601702423, 3, [0, 5, 8, 9], 19⟩, ⟨17903731884567, 3, [0, 4, 8, 9], 33⟩,
  ⟨17918747492887, 3, [0, 5, 7, 9], 23⟩, ⟨22299614659095, 3, [0, 5, 8, 9], 19⟩, ⟨26697661170199, 3, [4, 5, 8, 9], 22⟩
]

private theorem localIndexSound115 : checkSeedIndex localPlan115 localIndex115 = true :=
  index_of_summary_map localPlan115 (by decide +kernel)

private def localTags115 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 394713451435806399968968349660920130172403733890176319531, 4118643150060188369397556852765570642923491748832280619, 4124575385339919996396407556363091112081403841339523119,
  3927078284404074068174510355490401739421076140195119151, 4501768496800599021550660380092891158818675023288139818, 4022860717232131899340707133170312632066681163578281988, 392702051038419920842373019192685125715802248244896923691,
  3160818821779622329021436009249420847959117600117424171, 394432064141155372558525160265824149990385616902959857698, 3262543811275799500819289117208919975839064283503263785, 3933038378666740910429351498427845244054429291675910183,
  3070995021870087237439048246846262397451492320468467754, 392702051038421301708248815282453002341877204146668568609, 392612212623650115276091196343096001666619864680053149718, 394432033449620988630608257156084319326876305750705504290,
  393474220904275050805402893294468699823899139733904293929, 4118643150060188369397556847851211903877053527262564352, 2496291656605548278145706765824965790801071059148214278, 394527842279908038475580966050054976139127778548023033887,
  2969248110027757084553217095665050209709300398626705430, 394336290568368783675704525735835169601631846685936255008, 3256601254607680139049466885752468235671704705592004627, 1403005466788119185188067791144394403086375
]

private theorem localCoverage115 :
    indexedCliqueCoverage localPlan115 localIndex115 17901567623703 34976328073751 localTags115 = true := by decide +kernel

theorem localCovered115 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567623703 x) (upper : packedSubset x 34976328073751)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan115 localIndex115 localIndexSound115
    localCoverage115 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows115 kept (equal rfl ▸ correct) noClique

private def localKeys116 : List Nat := [17901567369751, 17901567631895, 17901584146967, 17901634478615, 22299613880855, 26697660391959, 26697677169175, 26697727500823, 31095706903063]

private def localRows116 : List LiftReceipt := [liftRows61[1]'(by decide), liftRows61[9]'(by decide), liftRows61[7]'(by decide), liftRows61[5]'(by decide), liftRows61[3]'(by decide), liftRows61[2]'(by decide), liftRows61[8]'(by decide), liftRows61[6]'(by decide), liftRows61[4]'(by decide)]

private theorem alignedRows116 :
    localRows116.map (fun row => row.record.core) = localKeys116 := by rfl

private def localPlan116 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide), batch1[24]'(by decide),
  batch6[31]'(by decide), batch9[62]'(by decide), batch15[61]'(by decide), batch16[37]'(by decide), batch18[34]'(by decide), batch20[0]'(by decide),
  batch20[16]'(by decide), batch20[25]'(by decide), batch20[41]'(by decide), batch21[55]'(by decide), batch28[20]'(by decide), batch28[24]'(by decide),
  batch28[30]'(by decide), batch28[55]'(by decide), batch31[21]'(by decide), batch33[53]'(by decide), batch34[9]'(by decide), batch37[11]'(by decide),
  batch46[46]'(by decide), batch62[39]'(by decide), batch75[26]'(by decide), batch75[46]'(by decide), batch81[46]'(by decide), batch85[58]'(by decide)
]
  ears := #[]
  accepted := localKeys116.contains
  exactCore := true

private def localIndex116 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17918747230743, 3, [0, 7, 8, 9], 19⟩, ⟨19001070608919, 3, [0, 4, 8], 17⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩,
  ⟨17901567894039, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901651247639, 3, [0, 6, 8, 9], 22⟩, ⟨17903706726935, 3, [0, 1, 4], 24⟩, ⟨17903714853399, 3, [0, 4, 9], 26⟩, ⟨17905879106071, 3, [0, 5, 6, 9], 37⟩, ⟨17910149177879, 3, [0, 4, 9], 24⟩,
  ⟨17910157304343, 3, [0, 4, 6, 9], 20⟩, ⟨17910165692951, 3, [0, 1, 4, 6], 30⟩, ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩, ⟨17918755627543, 2, [1, 4, 5, 6, 7], 19⟩, ⟨18451323183639, 3, [1, 4, 8], 18⟩, ⟨18451323437591, 3, [0, 4, 9], 20⟩,
  ⟨18451331572247, 3, [0, 4, 8], 23⟩, ⟨18451390284311, 3, [0, 6, 9], 24⟩, ⟨19001095766551, 2, [0, 2, 6, 8, 9], 17⟩, ⟨20100582498839, 3, [0, 4, 8], 21⟩, ⟨20100590625303, 3, [0, 6, 8, 9], 20⟩, ⟨22299622269463, 3, [0, 7, 8], 16⟩,
  ⟨17901584409111, 2, [0, 1, 4, 5, 6], 26⟩, ⟨17918747238935, 2, [4, 5, 6, 7, 9], 20⟩, ⟨19001070871063, 2, [0, 1, 4, 8], 18⟩, ⟨19001078997527, 2, [0, 4, 6, 8], 18⟩, ⟨22299614142999, 3, [0, 4, 8, 9], 21⟩, ⟨26697660654103, 3, [0, 4, 8, 9], 22⟩
]

private theorem localIndexSound116 : checkSeedIndex localPlan116 localIndex116 = true :=
  index_of_summary_map localPlan116 (by decide +kernel)

private def localTags116 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 393474220904230443190011496517893138962686935097179570218, 4501768496800599000376152045404177440928872420667363330, 2490341882793251880981270010368605988276911191336747055,
  394521889493287367182754914979662449404526965666518925343, 393186888220627459348713728142102170400124705783510470678, 3831295851486814617343983044943342565509482891375415296, 392516422883403072431239512486861142174059391979497324585,
  75669703884853083181064
]

private theorem localCoverage116 :
    indexedCliqueCoverage localPlan116 localIndex116 17901567369751 34976328081943 localTags116 = true := by decide +kernel

theorem localCovered116 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567369751 x) (upper : packedSubset x 34976328081943)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan116 localIndex116 localIndexSound116
    localCoverage116 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows116 kept (equal rfl ▸ correct) noClique

private def localKeys117 : List Nat := [17901567361591, 17901567885879, 17901584138807, 17901600916023, 17901634470455, 17903714845239, 17903731622455, 17903748399671, 17905862328887, 17910157296183, 17910190850615, 17912304779831, 17912338334263, 18451323175479, 18451339952695, 19001078989367, 19001112543799, 19003226473015, 19003260027447, 19009668923959, 19009702478391, 19011816407607, 19011849962039, 22299613872695, 22299647427127, 22301761356343, 22301794910775, 22308203807287, 22308237361719, 22310351290935, 22310384845367, 23399125500471, 23399159054903, 23401272984119, 23401306538551, 23407715435063, 23407748989495, 23409862918711, 23409896473143]

private def localRows117 : List LiftReceipt := [liftRows61[10]'(by decide), liftRows62[16]'(by decide), liftRows62[13]'(by decide), liftRows61[29]'(by decide), liftRows61[28]'(by decide), liftRows61[20]'(by decide), liftRows62[15]'(by decide), liftRows62[5]'(by decide), liftRows61[19]'(by decide), liftRows61[15]'(by decide), liftRows62[1]'(by decide), liftRows61[24]'(by decide), liftRows62[9]'(by decide), liftRows61[14]'(by decide), liftRows62[14]'(by decide), liftRows61[12]'(by decide), liftRows61[31]'(by decide), liftRows61[22]'(by decide), liftRows62[7]'(by decide), liftRows61[17]'(by decide), liftRows62[3]'(by decide), liftRows61[26]'(by decide), liftRows62[11]'(by decide), liftRows61[11]'(by decide), liftRows61[30]'(by decide), liftRows61[21]'(by decide), liftRows62[6]'(by decide), liftRows61[16]'(by decide), liftRows62[2]'(by decide), liftRows61[25]'(by decide), liftRows62[10]'(by decide), liftRows61[13]'(by decide), liftRows62[0]'(by decide), liftRows61[23]'(by decide), liftRows62[8]'(by decide), liftRows61[18]'(by decide), liftRows62[4]'(by decide), liftRows61[27]'(by decide), liftRows62[12]'(by decide)]

private theorem alignedRows117 :
    localRows117.map (fun row => row.record.core) = localKeys117 := by rfl

private def localPlan117 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch0[62]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide),
  batch1[33]'(by decide), batch8[59]'(by decide), batch9[24]'(by decide), batch9[62]'(by decide), batch16[40]'(by decide), batch17[7]'(by decide),
  batch18[20]'(by decide), batch18[23]'(by decide), batch18[45]'(by decide), batch18[48]'(by decide), batch19[24]'(by decide), batch20[20]'(by decide),
  batch20[41]'(by decide), batch21[10]'(by decide), batch21[50]'(by decide), batch28[25]'(by decide), batch28[45]'(by decide), batch28[55]'(by decide),
  batch29[29]'(by decide), batch29[55]'(by decide), batch31[7]'(by decide), batch31[10]'(by decide), batch31[28]'(by decide), batch32[33]'(by decide),
  batch33[17]'(by decide), batch33[56]'(by decide), batch34[2]'(by decide), batch34[23]'(by decide), batch34[24]'(by decide), batch34[27]'(by decide),
  batch35[10]'(by decide), batch35[15]'(by decide), batch35[31]'(by decide), batch36[17]'(by decide), batch36[27]'(by decide), batch37[6]'(by decide),
  batch39[23]'(by decide), batch40[59]'(by decide), batch46[48]'(by decide), batch47[23]'(by decide), batch48[22]'(by decide), batch57[4]'(by decide),
  batch62[44]'(by decide), batch62[46]'(by decide), batch63[50]'(by decide), batch64[6]'(by decide), batch64[26]'(by decide), batch73[18]'(by decide),
  batch81[48]'(by decide), batch82[36]'(by decide), batch84[8]'(by decide)
]
  ears := #[]
  accepted := localKeys117.contains
  exactCore := true

private def localIndex117 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918747230743, 3, [0, 7, 8, 9], 19⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩,
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901617693207, 3, [0, 6, 8, 9], 15⟩, ⟨17901626606135, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901651247639, 3, [0, 6, 8, 9], 22⟩, ⟨17903715369495, 3, [0, 4, 5, 9], 33⟩, ⟨17903781954071, 3, [0, 6, 8, 9], 28⟩,
  ⟨17905862853143, 3, [0, 3, 5, 9], 33⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17905895883287, 3, [0, 5, 8, 9], 23⟩, ⟨17905921049143, 3, [0, 6, 9], 24⟩, ⟨17908009812503, 3, [0, 7, 9], 23⟩, ⟨17910165684791, 3, [0, 1, 6, 9], 29⟩,
  ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩, ⟨17914443874871, 3, [0, 3, 4, 7], 21⟩, ⟨17918755619383, 3, [0, 4, 7], 26⟩, ⟨18451323699735, 3, [0, 5, 9], 28⟩, ⟨18451356729879, 3, [0, 6, 9], 20⟩, ⟨18451390284311, 3, [0, 6, 9], 24⟩,
  ⟨18453470659095, 3, [1, 4, 8, 9], 28⟩, ⟨18459913110039, 3, [4, 8, 9], 20⟩, ⟨19001079513623, 3, [0, 5, 8, 9], 27⟩, ⟨19001087377975, 3, [0, 8, 9], 19⟩, ⟨19001137709623, 3, [0, 6, 8], 26⟩, ⟨19005373956631, 2, [0, 3, 5, 8, 9], 17⟩,
  ⟨19550834803223, 2, [0, 1, 3, 6, 8], 17⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100590617143, 3, [6, 8, 9], 16⟩, ⟨20100607394327, 3, [6, 8, 9], 21⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100649337399, 3, [0, 4, 6], 24⟩,
  ⟨20102738100759, 2, [0, 4, 6, 8, 9], 16⟩, ⟨20104877195831, 3, [3, 6, 7], 24⟩, ⟨20109172163127, 3, [4, 6, 7], 19⟩, ⟨20650346430999, 3, [6, 8, 9], 21⟩, ⟨21200102244887, 3, [6, 8, 9], 27⟩, ⟨22299622261303, 3, [1, 4, 8], 21⟩,
  ⟨26697660383799, 3, [0, 1, 8, 9], 17⟩, ⟨31095698506295, 3, [0, 1, 7, 8], 22⟩, ⟨17901584663095, 2, [0, 1, 5, 6, 9], 26⟩, ⟨17901601440311, 3, [0, 5, 8, 9], 19⟩, ⟨17901668024887, 3, [0, 6, 8, 9], 22⟩, ⟨17903765176855, 3, [0, 6, 8, 9], 34⟩,
  ⟨17918747755063, 3, [0, 5, 7, 9], 23⟩, ⟨17918805951031, 3, [6, 7, 8, 9], 30⟩, ⟨17920894714391, 3, [0, 7, 8, 9], 31⟩, ⟨17923042198039, 3, [0, 7, 8, 9], 37⟩, ⟨17927337165335, 3, [0, 7, 8, 9], 39⟩, ⟨18455618142743, 3, [0, 5, 6, 9], 37⟩,
  ⟨22299614396983, 3, [0, 5, 8, 9], 19⟩, ⟨22303900451383, 3, [0, 3, 5, 7], 39⟩, ⟨22574491779639, 3, [1, 4, 8], 21⟩
]

private theorem localIndexSound117 : checkSeedIndex localPlan117 localIndex117 = true :=
  index_of_summary_map localPlan117 (by decide +kernel)

private def localTags117 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 396341727947976406880974094174494674350685485667370074155, 396060384589606849365915927464915442524158123817896443947, 4501768587341626548120260653938529043673950253087789086,
  394719424683516897831453065383083708759898205898733391878, 395868821184671848355372582826599999582681551789839421492, 4118643150060188369397556847851211905026615031979380765, 4124573923838282665493489352695183338826244920143249455,
  4501768496800599000376152045404253313537934906506870831, 4501768587297025057723199407655533092348473085551906820, 3927078284404074068174510350564029024500750936090873862, 393378457470990589910308206276442597874294152945994498090,
  396341727947976406880973770284810928863662532929452441626, 396341727947977800677579832467596598262358042228865040427, 4124576846841557327299325755117849405297896556017881122, 395964530451988514819879906980636530882035143088162603055,
  4501768496800599000376152045404177440928889939838504982, 4501768587297025057723199407655533055454984938132803588, 392702051038419920842372696095328944553712240844100341803, 392893612981029538496108342502723717917730574455630921771,
  2969248110029146457530048785383173538329015959221178404, 395485676839257581080487774274461585834902581201959190560, 393953150606524186149069544751017107678587639939461550107, 396251870442897594297935534919833546331176712673572163597,
  2496307732766746293162073354203706224538699253411418145, 396251926070411635397486634121926062863793213867265359903, 393953134438794733488970350276625592705816130972242612257, 3927078284404074068174510350563953649944489787650674701,
  393282672114780146110085752086526869562906397906926501930, 393474216519413326549442973032716304336603972965840326664, 17781433569290
]

private theorem localCoverage117 :
    indexedCliqueCoverage localPlan117 localIndex117 17901567361591 34976327811639 localTags117 = true := by decide +kernel

theorem localCovered117 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567361591 x) (upper : packedSubset x 34976327811639)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan117 localIndex117 localIndexSound117
    localCoverage117 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows117 kept (equal rfl ▸ correct) noClique

private def localKeys118 : List Nat := [17901567623735, 17901584400951, 17901601178167, 17901617955383, 17903715107383, 17903748661815, 17910157558327, 17910191112759, 17912305041975, 17912338596407, 19001079251511, 19001112805943, 19003226735159, 19003260289591, 19009669186103, 19009702740535, 19011816669751, 19011850224183, 22299614134839, 22299647689271, 22301761618487, 22301795172919, 22308204069431, 22308237623863, 22310351553079, 22310385107511, 23399125762615, 23399159317047, 23401273246263, 23401306800695, 23407715697207, 23407749251639, 23409863180855, 23409896735287]

private def localRows118 : List LiftReceipt := [liftRows62[17]'(by decide), liftRows63[17]'(by decide), liftRows63[1]'(by decide), liftRows63[18]'(by decide), liftRows62[25]'(by decide), liftRows63[9]'(by decide), liftRows62[21]'(by decide), liftRows63[5]'(by decide), liftRows62[29]'(by decide), liftRows63[13]'(by decide), liftRows62[19]'(by decide), liftRows63[3]'(by decide), liftRows62[27]'(by decide), liftRows63[11]'(by decide), liftRows62[23]'(by decide), liftRows63[7]'(by decide), liftRows62[31]'(by decide), liftRows63[15]'(by decide), liftRows62[18]'(by decide), liftRows63[2]'(by decide), liftRows62[26]'(by decide), liftRows63[10]'(by decide), liftRows62[22]'(by decide), liftRows63[6]'(by decide), liftRows62[30]'(by decide), liftRows63[14]'(by decide), liftRows62[20]'(by decide), liftRows63[4]'(by decide), liftRows62[28]'(by decide), liftRows63[12]'(by decide), liftRows62[24]'(by decide), liftRows63[8]'(by decide), liftRows63[0]'(by decide), liftRows63[16]'(by decide)]

private theorem alignedRows118 :
    localRows118.map (fun row => row.record.core) = localKeys118 := by rfl

private def localPlan118 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch16[40]'(by decide),
  batch17[56]'(by decide), batch20[20]'(by decide), batch21[50]'(by decide), batch22[30]'(by decide), batch28[24]'(by decide), batch28[25]'(by decide),
  batch29[29]'(by decide), batch30[50]'(by decide), batch31[10]'(by decide), batch31[17]'(by decide), batch33[49]'(by decide), batch34[12]'(by decide),
  batch37[6]'(by decide), batch39[23]'(by decide), batch40[59]'(by decide), batch45[28]'(by decide), batch46[18]'(by decide), batch56[59]'(by decide),
  batch62[43]'(by decide), batch72[48]'(by decide), batch96[43]'(by decide), batch99[21]'(by decide)
]
  ears := #[]
  accepted := localKeys118.contains
  exactCore := true

private def localIndex118 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17903715369495, 3, [0, 4, 5, 9], 33⟩,
  ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17910165684791, 3, [0, 1, 6, 9], 29⟩, ⟨17918755619383, 3, [0, 4, 7], 26⟩, ⟨17927329038871, 3, [0, 1, 5, 7], 25⟩, ⟨18451323437591, 3, [0, 4, 9], 20⟩, ⟨18451323699735, 3, [0, 5, 9], 28⟩,
  ⟨18453470659095, 3, [1, 4, 8, 9], 28⟩, ⟨19001071387159, 3, [0, 2, 5, 7], 21⟩, ⟨19001087377975, 3, [0, 8, 9], 19⟩, ⟨19001087640087, 2, [0, 2, 8, 9], 17⟩, ⟨20100582490679, 3, [1, 4, 8], 17⟩, ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩,
  ⟨22299622261303, 3, [1, 4, 8], 21⟩, ⟨26697660383799, 3, [0, 1, 8, 9], 17⟩, ⟨31095698506295, 3, [0, 1, 7, 8], 22⟩, ⟨17901568148023, 3, [0, 4, 5, 9], 19⟩, ⟨17901576536631, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17903731884567, 3, [0, 4, 8, 9], 33⟩,
  ⟨17918747492887, 3, [0, 5, 7, 9], 23⟩, ⟨18451331826231, 3, [1, 4, 8], 21⟩, ⟨18459904983575, 3, [0, 4, 7], 22⟩, ⟨27799311106583, 3, [0, 6, 8], 19⟩
]

private theorem localIndexSound118 : checkSeedIndex localPlan118 localIndex118 = true :=
  index_of_summary_map localPlan118 (by decide +kernel)

private def localTags118 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 394138765607981691647083969055287699377153010112725450795, 4118643150060188369397556852792166881826397674055598123, 4124573923838282665493489352672213748253566965823832111,
  3927078284404074068174510355485565907013438761217556527, 4501768496800599021524698816572054506411403473121378346, 4022860717232131899340706657792874973514136429171249155, 392702051038419920842373018796544313144480560272882204715,
  3160818821779622329021435454643820675136324293360549931, 393953149054123320995090013014565528149385682403017031714, 3262542349618055252083668165689810838322821517955170345, 3933031071136253510716229777633983430102345056963264551,
  3070986252837965569338349126521064899444921359114371114, 394234546579287190226324795388664848062121335837083959329, 392516424344726304800242353994164289683468845278133030929, 393953127131598761031468355506415014990712430119090585634,
  392899533614814898980007384315202434691174891009237188649, 4118643150060188369397556847851211903877053527262564352, 2496291656471742105506341789668090179622892859320107055, 394048930025427439027589184123577467623970070024421376031,
  2969248110027757084553216620290030365897711734905311249, 2496291656070328691901638059619838641153902808053907488, 392899532153090252155472011484816008826738336898815623199, 17686943764485
]

private theorem localCoverage118 :
    indexedCliqueCoverage localPlan118 localIndex118 17901567623735 34976328073783 localTags118 = true := by decide +kernel

theorem localCovered118 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567623735 x) (upper : packedSubset x 34976328073783)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan118 localIndex118 localIndexSound118
    localCoverage118 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows118 kept (equal rfl ▸ correct) noClique

private def localKeys119 : List Nat := [17901567369783, 17901584146999, 17901634478647, 22299613880887]

private def localRows119 : List LiftReceipt := [liftRows63[19]'(by decide), liftRows63[22]'(by decide), liftRows63[21]'(by decide), liftRows63[20]'(by decide)]

private theorem alignedRows119 :
    localRows119.map (fun row => row.record.core) = localKeys119 := by rfl

private def localPlan119 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch1[24]'(by decide), batch6[31]'(by decide), batch9[62]'(by decide),
  batch15[61]'(by decide), batch16[37]'(by decide), batch17[56]'(by decide), batch18[23]'(by decide), batch18[48]'(by decide), batch20[20]'(by decide),
  batch20[41]'(by decide), batch21[50]'(by decide), batch28[30]'(by decide), batch28[55]'(by decide), batch31[10]'(by decide), batch31[28]'(by decide),
  batch34[9]'(by decide), batch37[6]'(by decide), batch39[23]'(by decide), batch45[4]'(by decide), batch46[8]'(by decide), batch60[22]'(by decide),
  batch62[39]'(by decide), batch72[44]'(by decide), batch75[46]'(by decide)
]
  ears := #[]
  accepted := localKeys119.contains
  exactCore := true

private def localIndex119 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨17901567894039, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901651247639, 3, [0, 6, 8, 9], 22⟩,
  ⟨17903706726935, 3, [0, 1, 4], 24⟩, ⟨17903714853399, 3, [0, 4, 9], 26⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17905921049143, 3, [0, 6, 9], 24⟩, ⟨17910165684791, 3, [0, 1, 6, 9], 29⟩,
  ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩, ⟨17918755619383, 3, [0, 4, 7], 26⟩, ⟨18451331572247, 3, [0, 4, 8], 23⟩, ⟨18451390284311, 3, [0, 6, 9], 24⟩, ⟨19001087377975, 3, [0, 8, 9], 19⟩, ⟨19001137709623, 3, [0, 6, 8], 26⟩,
  ⟨20100590625303, 3, [0, 6, 8, 9], 20⟩, ⟨22299622261303, 3, [1, 4, 8], 21⟩, ⟨26697660383799, 3, [0, 1, 8, 9], 17⟩, ⟨17901567631927, 3, [0, 1, 4, 9], 22⟩, ⟨17901576020535, 2, [0, 1, 4, 5, 6], 26⟩, ⟨17910157304375, 3, [0, 4, 6, 9], 34⟩,
  ⟨17918747238935, 2, [4, 5, 6, 7, 9], 20⟩, ⟨18451323183639, 3, [0, 4, 8], 23⟩, ⟨19001078997527, 2, [0, 4, 6, 8], 18⟩
]

private theorem localIndexSound119 : checkSeedIndex localPlan119 localIndex119 = true :=
  index_of_summary_map localPlan119 (by decide +kernel)

private def localTags119 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 394527842280310839922072543437319612459284297595971371050, 4501768496800599000376152045404177440928872420667232258, 2490341882793251200458074384902423654417859420386168852,
  394144712458233194412139499016459194664229260875490394143, 393378442764963475843474294157573559512297694667362799634, 393091123235055017891471613223187091830999272508180860937, 75632809833755710656518
]

private theorem localCoverage119 :
    indexedCliqueCoverage localPlan119 localIndex119 17901567369783 34976328081975 localTags119 = true := by decide +kernel

theorem localCovered119 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567369783 x) (upper : packedSubset x 34976328081975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan119 localIndex119 localIndexSound119
    localCoverage119 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows119 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys120 : List Nat := [17901567361567, 17901567623711, 17901584138783, 17901600915999, 17901601178143, 18451323175455, 18451339952671, 22299613872671, 22299614134815, 26697660383775, 26697677160991, 31095706894879]

private def localRows120 : List LiftReceipt := [liftRows63[23]'(by decide), liftRows64[0]'(by decide), liftRows63[29]'(by decide), liftRows63[28]'(by decide), liftRows64[2]'(by decide), liftRows63[27]'(by decide), liftRows63[31]'(by decide), liftRows63[25]'(by decide), liftRows64[1]'(by decide), liftRows63[24]'(by decide), liftRows63[30]'(by decide), liftRows63[26]'(by decide)]

private theorem alignedRows120 :
    localRows120.map (fun row => row.record.core) = localKeys120 := by rfl

private def localPlan120 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[62]'(by decide), batch1[0]'(by decide), batch6[6]'(by decide),
  batch6[27]'(by decide), batch9[47]'(by decide), batch9[63]'(by decide), batch15[61]'(by decide), batch16[32]'(by decide), batch16[37]'(by decide),
  batch16[51]'(by decide), batch17[7]'(by decide), batch17[55]'(by decide), batch18[14]'(by decide), batch18[34]'(by decide), batch18[35]'(by decide),
  batch18[47]'(by decide), batch19[24]'(by decide), batch19[38]'(by decide), batch20[13]'(by decide), batch20[19]'(by decide), batch20[35]'(by decide),
  batch21[49]'(by decide), batch28[24]'(by decide), batch28[45]'(by decide), batch28[55]'(by decide), batch29[29]'(by decide), batch30[44]'(by decide),
  batch31[0]'(by decide), batch31[9]'(by decide), batch31[22]'(by decide), batch31[27]'(by decide), batch33[17]'(by decide), batch33[48]'(by decide),
  batch34[1]'(by decide), batch37[5]'(by decide), batch37[17]'(by decide), batch39[7]'(by decide), batch39[33]'(by decide), batch40[34]'(by decide),
  batch45[3]'(by decide), batch46[39]'(by decide), batch46[44]'(by decide), batch46[46]'(by decide), batch47[33]'(by decide), batch48[16]'(by decide),
  batch56[39]'(by decide), batch56[56]'(by decide), batch60[24]'(by decide), batch60[40]'(by decide), batch61[49]'(by decide), batch62[39]'(by decide),
  batch62[41]'(by decide), batch72[44]'(by decide), batch75[42]'(by decide), batch84[7]'(by decide), batch97[30]'(by decide), batch98[8]'(by decide)
]
  ears := #[]
  accepted := localKeys120.contains
  exactCore := true

private def localIndex120 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17918747230743, 3, [0, 7, 8, 9], 19⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901567369759, 3, [0, 1, 8, 9], 17⟩,
  ⟨17901567885855, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901634470431, 3, [0, 1, 8, 9], 17⟩, ⟨17901659636255, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17903706726935, 3, [0, 1, 4], 24⟩, ⟨17903714845215, 3, [1, 4, 9], 17⟩, ⟨17903714853399, 3, [0, 4, 9], 26⟩,
  ⟨17903740011039, 3, [1, 6, 9], 21⟩, ⟨17903781954071, 3, [0, 6, 8, 9], 28⟩, ⟨17905854202399, 2, [0, 1, 4, 5, 7], 21⟩, ⟨17905862328863, 3, [1, 5, 9], 21⟩, ⟨17905879106071, 3, [0, 5, 6, 9], 37⟩, ⟨17905887494687, 3, [1, 5, 9], 26⟩,
  ⟨17905921049119, 3, [1, 6, 9], 26⟩, ⟨17908009812503, 3, [0, 7, 9], 23⟩, ⟨17910148915743, 3, [0, 1, 2, 9], 22⟩, ⟨17910157296159, 3, [1, 4, 9], 19⟩, ⟨17910165684767, 3, [0, 1, 6], 23⟩, ⟨17910216016415, 3, [0, 1, 2, 9], 22⟩,
  ⟨17918755619359, 2, [0, 1, 4, 7, 9], 19⟩, ⟨18451323437591, 3, [0, 4, 9], 20⟩, ⟨18451356729879, 3, [0, 6, 9], 20⟩, ⟨18451390284311, 3, [0, 6, 9], 24⟩, ⟨18453470659095, 3, [1, 4, 8, 9], 28⟩, ⟨19001070862879, 3, [1, 7, 8], 25⟩,
  ⟨19001078989343, 3, [1, 8, 9], 17⟩, ⟨19001087377951, 3, [1, 6, 8], 19⟩, ⟨19001104155167, 3, [1, 5, 8], 21⟩, ⟨19001137709599, 3, [1, 6, 8], 26⟩, ⟨19550834803223, 2, [0, 1, 3, 6, 8], 17⟩, ⟨20100582490655, 3, [1, 4, 8], 21⟩,
  ⟨20100590617119, 2, [0, 1, 6, 8, 9], 16⟩, ⟨22299622261279, 3, [1, 4, 8], 25⟩, ⟨22299639038495, 3, [1, 8, 9], 16⟩, ⟨26697652257311, 2, [0, 1, 2, 8, 9], 14⟩, ⟨26697685549599, 2, [0, 1, 2, 8, 9], 14⟩, ⟨27247416197655, 3, [0, 4, 8], 15⟩,
  ⟨17901567631903, 3, [0, 1, 4, 9], 22⟩, ⟨17901584146975, 3, [0, 1, 8, 9], 21⟩, ⟨17901584400927, 3, [1, 4, 8, 9], 21⟩, ⟨17901584409111, 2, [0, 1, 4, 5, 6], 26⟩, ⟨17901617693215, 3, [1, 6, 8, 9], 22⟩, ⟨17901651247647, 2, [0, 1, 6, 8, 9], 24⟩,
  ⟨17903715107359, 3, [1, 4, 9], 21⟩, ⟨17903731622431, 3, [1, 4, 8, 9], 32⟩, ⟨17910157558303, 3, [1, 4, 9], 25⟩, ⟨17910190850591, 3, [1, 6, 9], 23⟩, ⟨17912304779807, 3, [1, 4, 9], 25⟩, ⟨17918747238935, 2, [4, 5, 6, 7, 9], 20⟩,
  ⟨17918747230751, 2, [0, 1, 7, 8, 9], 20⟩, ⟨18451323183639, 3, [0, 4, 8], 23⟩, ⟨19001078989343, 3, [1, 6, 9], 21⟩, ⟨22574491779615, 3, [1, 4, 8], 25⟩, ⟨22299639038495, 3, [1, 7, 8], 21⟩, ⟨27247416197655, 3, [0, 1, 8], 19⟩
]

private theorem localIndexSound120 : checkSeedIndex localPlan120 localIndex120 = true :=
  index_of_summary_map localPlan120 (by decide +kernel)

private def localTags120 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 395767042120240901880197033898887351672746915709757882402, 3262543811654916933308731849557539148798512000496308254, 397497058237436366544236351784629684584526495377161326613,
  397497056775421811052920128485874139957848723587817738292, 4022860717232131899340382847367440085295868266580938775, 3160818912812666533078291077825750563223941502945132587, 3831295851486814617343983044943342566657918379953950732,
  4118643150060188390623991087508166841690825258804314153, 2969248201863628115819480575072206614697532375980245039, 3065036388862362857052744228570960884235895779160358944, 396054385034065445495790541637190524899154456088332599329,
  392420646297161395527785885034739800804542980141447188515, 396054385034064052720031580217220245891734019344043016218, 392707986196368411869749035154574365697052152381688713274, 397018132919134639876172600979542589970311873189766893618,
  1730052654558019899555128576689540122703757850516787201, 397688586473804895855988682407023939736419265822703747091, 3927078284404074068174510350564028932253519751482249271, 2969248110029142714408433551033249569923190494828171269,
  2394559359067357301164121827425733458955800514889056288, 92166082217781805855100204370528736165186991226906
]

private theorem localCoverage120 :
    indexedCliqueCoverage localPlan120 localIndex120 17901567361551 34976328081983 localTags120 = true := by decide +kernel

theorem localCovered120 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567361551 x) (upper : packedSubset x 34976328081983)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan120 localIndex120 localIndexSound120
    localCoverage120 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows120 kept (equal rfl ▸ correct) noClique

private def localKeys121 : List Nat := [17901567361815, 17901567361823, 17901567361847, 17901567623959, 17901567886103, 17901567886135, 17901584139031, 17901584139039, 17901584139063, 17901600916247, 17901600916255, 17901600916279, 17905862329111, 17905862329143, 17910157296407, 18451323175703, 18451339952919, 19001112544023, 22299613872919, 22299613872951, 22308203807511, 26697660384023, 26697660384031, 26697677161239, 26697693938455]

private def localRows121 : List LiftReceipt := [liftRows64[3]'(by decide), liftRows64[24]'(by decide), liftRows64[18]'(by decide), liftRows64[17]'(by decide), liftRows64[16]'(by decide), liftRows64[23]'(by decide), liftRows64[13]'(by decide), liftRows64[27]'(by decide), liftRows64[22]'(by decide), liftRows64[10]'(by decide), liftRows64[26]'(by decide), liftRows64[21]'(by decide), liftRows64[9]'(by decide), liftRows64[20]'(by decide), liftRows64[7]'(by decide), liftRows64[6]'(by decide), liftRows64[15]'(by decide), liftRows64[12]'(by decide), liftRows64[5]'(by decide), liftRows64[19]'(by decide), liftRows64[8]'(by decide), liftRows64[4]'(by decide), liftRows64[25]'(by decide), liftRows64[14]'(by decide), liftRows64[11]'(by decide)]

private theorem alignedRows121 :
    localRows121.map (fun row => row.record.core) = localKeys121 := by rfl

private def localPlan121 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch0[62]'(by decide), batch1[0]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide),
  batch6[9]'(by decide), batch6[27]'(by decide), batch7[21]'(by decide), batch7[26]'(by decide), batch8[51]'(by decide), batch9[24]'(by decide),
  batch9[48]'(by decide), batch9[55]'(by decide), batch9[63]'(by decide), batch15[20]'(by decide), batch16[4]'(by decide), batch16[35]'(by decide),
  batch17[58]'(by decide), batch18[2]'(by decide), batch18[14]'(by decide), batch18[23]'(by decide), batch18[25]'(by decide), batch18[35]'(by decide),
  batch18[38]'(by decide), batch18[48]'(by decide), batch20[19]'(by decide), batch20[20]'(by decide), batch20[22]'(by decide), batch20[36]'(by decide),
  batch21[9]'(by decide), batch21[12]'(by decide), batch21[44]'(by decide), batch21[49]'(by decide), batch21[50]'(by decide), batch21[52]'(by decide),
  batch28[24]'(by decide), batch28[25]'(by decide), batch28[45]'(by decide), batch29[55]'(by decide), batch30[46]'(by decide), batch31[3]'(by decide),
  batch31[7]'(by decide), batch31[9]'(by decide), batch31[10]'(by decide), batch31[12]'(by decide), batch31[22]'(by decide), batch32[33]'(by decide),
  batch33[17]'(by decide), batch33[51]'(by decide), batch33[56]'(by decide), batch34[1]'(by decide), batch34[5]'(by decide), batch37[5]'(by decide),
  batch37[6]'(by decide), batch37[8]'(by decide), batch37[46]'(by decide), batch39[8]'(by decide), batch39[23]'(by decide), batch39[33]'(by decide),
  batch40[34]'(by decide), batch40[60]'(by decide), batch42[34]'(by decide), batch44[62]'(by decide), batch44[63]'(by decide), batch45[29]'(by decide),
  batch47[21]'(by decide), batch47[25]'(by decide), batch47[61]'(by decide), batch48[5]'(by decide), batch60[18]'(by decide), batch60[19]'(by decide),
  batch60[25]'(by decide), batch60[42]'(by decide), batch62[36]'(by decide), batch72[42]'(by decide), batch72[43]'(by decide), batch73[18]'(by decide),
  batch75[42]'(by decide), batch75[43]'(by decide), batch76[36]'(by decide), batch81[24]'(by decide), batch81[39]'(by decide), batch81[45]'(by decide),
  batch81[49]'(by decide), batch81[52]'(by decide), batch81[63]'(by decide), batch84[9]'(by decide), batch84[40]'(by decide), batch85[60]'(by decide),
  batch85[62]'(by decide), batch87[59]'(by decide), batch90[10]'(by decide), batch90[23]'(by decide), batch98[8]'(by decide)
]
  ears := #[]
  accepted := localKeys121.contains
  exactCore := true

private def localIndex121 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918747230743, 3, [0, 7, 8, 9], 19⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17901567370007, 3, [0, 4, 6, 9], 33⟩, ⟨17901567885855, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901576012567, 3, [1, 5, 6, 9], 26⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩, ⟨17901609304855, 3, [0, 6, 8, 9], 28⟩, ⟨17901626606135, 2, [0, 3, 4, 5, 6], 23⟩,
  ⟨17901634470679, 3, [0, 6, 8, 9], 22⟩, ⟨17901642859287, 3, [0, 6, 8, 9], 30⟩, ⟨17901659636255, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706981143, 3, [0, 5, 7, 9], 25⟩, ⟨17903714845463, 3, [0, 7, 8, 9], 33⟩,
  ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905862328863, 3, [1, 5, 9], 21⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17905870717719, 3, [0, 5, 6, 9], 37⟩, ⟨17905887494687, 3, [1, 5, 9], 26⟩,
  ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17905921049143, 3, [0, 6, 9], 24⟩, ⟨17910165684767, 3, [0, 1, 6], 23⟩, ⟨17910165684791, 3, [0, 1, 6, 9], 29⟩, ⟨17910165685015, 2, [0, 1, 4, 6, 9], 20⟩, ⟨17910216016663, 3, [0, 6, 9], 24⟩,
  ⟨17914443874847, 3, [1, 7, 9], 24⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩, ⟨17918755619359, 2, [0, 1, 4, 7, 9], 19⟩, ⟨17918755619383, 3, [0, 4, 7], 26⟩, ⟨17918755619607, 2, [0, 5, 6, 7, 9], 19⟩,
  ⟨18451323437591, 3, [0, 4, 9], 20⟩, ⟨18451323699735, 3, [0, 5, 9], 28⟩, ⟨18451356729879, 3, [0, 6, 9], 20⟩, ⟨18459913110039, 3, [4, 8, 9], 20⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨19001078989591, 3, [0, 3, 5, 8], 14⟩,
  ⟨19001079513623, 3, [0, 5, 8, 9], 27⟩, ⟨19001087377951, 3, [1, 6, 8], 19⟩, ⟨19001087377975, 3, [0, 8, 9], 19⟩, ⟨19001087378199, 2, [0, 2, 6, 8, 9], 17⟩, ⟨19001104155167, 3, [1, 5, 8], 21⟩, ⟨19005373956631, 2, [0, 3, 5, 8, 9], 17⟩,
  ⟨19550834803223, 2, [0, 1, 3, 6, 8], 17⟩, ⟨20100582490903, 3, [4, 7, 8], 18⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100590617119, 2, [0, 1, 6, 8, 9], 16⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨22299622261279, 3, [1, 4, 8], 25⟩,
  ⟨22299622261303, 3, [1, 4, 8], 21⟩, ⟨22299622261527, 3, [4, 5, 8], 23⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨26697652257559, 3, [5, 8, 9], 16⟩, ⟨26697660383799, 3, [0, 1, 8, 9], 17⟩, ⟨26697685549599, 2, [0, 1, 2, 8, 9], 14⟩,
  ⟨27247416197655, 3, [0, 4, 8], 15⟩, ⟨31095698506519, 3, [0, 5, 8], 24⟩, ⟨17901559759671, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901567623967, 3, [1, 8, 9], 32⟩, ⟨17901567623991, 3, [0, 4, 5, 9], 24⟩, ⟨17901568148247, 3, [0, 3, 5, 9], 29⟩,
  ⟨17901601178391, 3, [0, 5, 8, 9], 20⟩, ⟨17901601440535, 3, [0, 5, 8, 9], 19⟩, ⟨17901634470687, 2, [0, 1, 6, 8, 9], 24⟩, ⟨17901634994967, 2, [0, 5, 6, 8, 9], 24⟩, ⟨17910157296415, 3, [1, 8, 9], 26⟩, ⟨17910157296439, 3, [0, 3, 4, 9], 28⟩,
  ⟨17910157558551, 3, [0, 7, 8, 9], 40⟩, ⟨17910190850839, 3, [0, 3, 6, 9], 22⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨18451323175711, 3, [1, 4, 5], 21⟩, ⟨18451323175735, 3, [1, 8, 9], 26⟩, ⟨18455618142743, 3, [0, 5, 6, 9], 37⟩,
  ⟨19001078989343, 3, [1, 6, 9], 21⟩, ⟨19001078989623, 3, [0, 3, 8, 9], 19⟩, ⟨19009668924183, 3, [0, 3, 8, 9], 25⟩, ⟨22299606008631, 3, [0, 3, 5, 7], 21⟩, ⟨22299613872927, 3, [1, 5, 8], 21⟩, ⟨22299614135063, 3, [0, 5, 8, 9], 27⟩,
  ⟨22299614397207, 3, [0, 5, 8, 9], 27⟩, ⟨22299639038775, 3, [0, 3, 8, 9], 19⟩, ⟨22299647427351, 3, [0, 3, 8, 9], 23⟩, ⟨22574491779863, 3, [4, 5, 8], 23⟩, ⟨23399125500695, 3, [0, 3, 8, 9], 23⟩, ⟨26697660908311, 2, [0, 3, 5, 8, 9], 15⟩,
  ⟨26697668772639, 2, [0, 1, 3, 4, 8], 15⟩, ⟨27797172011799, 3, [3, 6, 8, 9], 26⟩, ⟨17901584401175, 3, [0, 4, 8, 9], 32⟩, ⟨17901601440567, 2, [0, 3, 5, 6, 9], 26⟩, ⟨27247416197655, 3, [0, 1, 8], 19⟩
]

private theorem localIndexSound121 : checkSeedIndex localPlan121 localIndex121 = true :=
  index_of_summary_map localPlan121 (by decide +kernel)

private def localTags121 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 398161566402754651601717296003083561751235041312886620193, 4118643150060188390733033441467206405076846089301725236, 4118643150060188369397556852765571214781002549686960175,
  3735507572653616933439739052889383725523281884439969839, 395294163126985296792827465828507804018713931800214306856, 3927078284404074068174510350563953651095177032823148561, 400562141302225354500622269659240580918568379784037597226,
  2400535530717761442963123504492927321804185381978378292, 4501774342829449409473914780316249477146173626132660250, 396635064571716327841636455600915081469317987670554841143, 3160818821779622307883271851103013173686326045336932387,
  395868802186155502996097502442930262217752272173344948258, 398736240538365549805560532603738716689934472893584969802, 2969248110027757063384221218925425417339355163976208421, 397018233763526749014746645203497904876497871295899303968,
  3256601254607680139049466885763348734088917763487961128, 1819864762099020523008544937179284481740501680279195714, 4118643150060188369397556847851211903877053527262560280, 3256601346822669985217548374866365814156459395794993199,
  399412747815396627106948045122780859069306366169820168231, 3256601254607680139049468074195457742766236157629894687, 392612243316455650570175544999204371834195596351432556583, 2490341883127768163334925023350544960634943647189045319,
  397497101990939544864109274878374139222149999630703656991, 2490341791984617772904054843640834707903028253663432756, 400083188216150732312588985486690285969506621899388485663, 2298771171375927078821295127918295506522570734571229236,
  392899621306697192665322129862523098265002948671768756249, 3160818821779622307883271846162057882137265992555626500, 399508531709793232990351704345713716379699724889759350818, 3256601254607680139049472273278399925410148722313400394,
  392612243315719725638326090703247787699202339094523281447, 3831295851486814617343983044943342566659607229812379718, 394432064232188419165785017149104877788093429125384634409, 4996333328831875989290787606545
]

private theorem localCoverage121 :
    indexedCliqueCoverage localPlan121 localIndex121 17901567361799 34976328082239 localTags121 = true := by decide +kernel

theorem localCovered121 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567361799 x) (upper : packedSubset x 34976328082239)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan121 localIndex121 localIndexSound121
    localCoverage121 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows121 kept (equal rfl ▸ correct) noClique

private def localKeys122 : List Nat := [17901567361687, 17901567361943, 17901567885975, 17901600916119, 17901600916375, 17901601440407, 17901634470551, 17901668024983, 17910157296279, 22299613872791, 22299613873047, 22299614397079, 22308203807383, 22308203807639, 26697660383895, 26697660908183, 26697693938327, 26697727492759, 26697761047191]

private def localRows122 : List LiftReceipt := [liftRows64[28]'(by decide), liftRows65[11]'(by decide), liftRows65[7]'(by decide), liftRows65[3]'(by decide), liftRows65[14]'(by decide), liftRows65[10]'(by decide), liftRows65[1]'(by decide), liftRows65[5]'(by decide), liftRows64[31]'(by decide), liftRows64[30]'(by decide), liftRows65[12]'(by decide), liftRows65[9]'(by decide), liftRows65[0]'(by decide), liftRows65[13]'(by decide), liftRows64[29]'(by decide), liftRows65[8]'(by decide), liftRows65[4]'(by decide), liftRows65[2]'(by decide), liftRows65[6]'(by decide)]

private theorem alignedRows122 :
    localRows122.map (fun row => row.record.core) = localKeys122 := by rfl

private def localPlan122 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[9]'(by decide), batch0[25]'(by decide), batch0[26]'(by decide), batch0[30]'(by decide), batch0[32]'(by decide), batch0[54]'(by decide),
  batch0[57]'(by decide), batch0[62]'(by decide), batch1[0]'(by decide), batch1[7]'(by decide), batch1[24]'(by decide), batch1[27]'(by decide),
  batch1[33]'(by decide), batch1[45]'(by decide), batch1[46]'(by decide), batch1[49]'(by decide), batch1[50]'(by decide), batch2[58]'(by decide),
  batch2[60]'(by decide), batch3[6]'(by decide), batch3[33]'(by decide), batch5[58]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide),
  batch6[7]'(by decide), batch6[8]'(by decide), batch6[24]'(by decide), batch6[28]'(by decide), batch6[48]'(by decide), batch6[50]'(by decide),
  batch6[60]'(by decide), batch7[25]'(by decide), batch7[49]'(by decide), batch8[60]'(by decide), batch9[48]'(by decide), batch9[52]'(by decide),
  batch15[17]'(by decide), batch15[21]'(by decide), batch15[22]'(by decide), batch16[33]'(by decide), batch16[34]'(by decide), batch18[2]'(by decide),
  batch18[15]'(by decide), batch18[16]'(by decide), batch19[27]'(by decide), batch19[28]'(by decide), batch20[14]'(by decide), batch20[36]'(by decide),
  batch20[41]'(by decide), batch21[23]'(by decide), batch21[61]'(by decide), batch27[28]'(by decide), batch27[30]'(by decide), batch28[2]'(by decide),
  batch28[17]'(by decide), batch31[1]'(by decide), batch31[2]'(by decide), batch33[56]'(by decide), batch34[3]'(by decide), batch34[4]'(by decide),
  batch37[20]'(by decide), batch38[56]'(by decide), batch45[18]'(by decide), batch45[19]'(by decide), batch45[21]'(by decide), batch47[24]'(by decide),
  batch48[5]'(by decide), batch60[20]'(by decide), batch60[41]'(by decide), batch62[36]'(by decide), batch62[42]'(by decide), batch81[40]'(by decide),
  batch81[62]'(by decide), batch86[11]'(by decide), batch88[54]'(by decide), batch90[7]'(by decide), batch90[8]'(by decide), batch90[21]'(by decide)
]
  ears := #[]
  accepted := localKeys122.contains
  exactCore := true

private def localIndex122 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901567361679, 3, [1, 3, 8, 9], 15⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626081935, 2, [0, 1, 3, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩,
  ⟨17918738842255, 3, [1, 2, 3, 9], 25⟩, ⟨17918747230743, 3, [0, 7, 8, 9], 19⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨18451314786959, 3, [2, 3, 8], 28⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26697651995279, 2, [1, 2, 3, 8, 9], 13⟩,
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981295, 2, [1, 3, 4, 5, 6], 28⟩, ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981519, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩,
  ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559243415, 2, [3, 4, 5, 6, 7], 27⟩, ⟨17901559505559, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901567361695, 2, [0, 1, 3, 8, 9], 29⟩, ⟨17901567361711, 3, [1, 3, 8, 9], 19⟩, ⟨17901567361719, 3, [0, 1, 3, 9], 19⟩,
  ⟨17901567369871, 2, [0, 1, 3, 4], 28⟩, ⟨17901567369879, 3, [3, 4, 5, 6], 22⟩, ⟨17901567623831, 3, [3, 4, 5, 9], 29⟩, ⟨17901567885967, 3, [1, 3, 5, 9], 23⟩, ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩,
  ⟨17901575758471, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901584138903, 3, [0, 1, 3, 6], 26⟩, ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901634470679, 3, [0, 6, 8, 9], 22⟩, ⟨17901634994711, 3, [5, 6, 8, 9], 17⟩,
  ⟨17903706456759, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17903706456975, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903714845327, 2, [1, 3, 7, 9], 22⟩, ⟨17903714845335, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩,
  ⟨17905862328975, 3, [1, 3, 8, 9], 28⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩, ⟨17910148907695, 3, [0, 1, 3, 9], 35⟩, ⟨17910148907703, 3, [0, 1, 3, 9], 29⟩, ⟨17910157296271, 3, [1, 3, 9], 23⟩, ⟨17910216016663, 3, [0, 6, 9], 24⟩,
  ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩, ⟨17918738842295, 3, [0, 1, 3, 9], 25⟩, ⟨17918805951127, 2, [3, 4, 5, 6, 7], 19⟩, ⟨18451314786999, 3, [1, 3, 8], 23⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451315311255, 2, [0, 2, 3, 4, 5], 18⟩,
  ⟨18451323175575, 3, [0, 8, 9], 26⟩, ⟨19001078989455, 3, [1, 3, 8, 9], 22⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100590617231, 2, [1, 3, 6, 8, 9], 16⟩, ⟨20100590617239, 3, [0, 6, 8, 9], 20⟩,
  ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨17901567885999, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901567886007, 3, [0, 3, 5, 9], 23⟩, ⟨17901567886231, 3, [0, 3, 5, 9], 23⟩, ⟨17901601440399, 2, [1, 3, 5, 8, 9], 25⟩,
  ⟨17901634994967, 2, [0, 5, 6, 8, 9], 24⟩, ⟨17910157296535, 3, [0, 3, 9], 15⟩, ⟨17910190850711, 3, [0, 3, 6, 9], 32⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨17918747230871, 3, [0, 7, 8, 9], 29⟩, ⟨22299613872783, 3, [1, 3, 8, 9], 28⟩,
  ⟨22299647427223, 3, [0, 3, 5, 8], 32⟩, ⟨26697694462487, 3, [5, 6, 8, 9], 17⟩, ⟨31095706894999, 3, [0, 2, 8, 9], 21⟩, ⟨17901576274703, 3, [1, 5, 8, 9], 30⟩, ⟨17901584138895, 2, [1, 3, 6, 8, 9], 27⟩, ⟨17901601440439, 2, [0, 3, 5, 6, 9], 26⟩
]

private theorem localIndexSound122 : checkSeedIndex localPlan122 localIndex122 = true :=
  index_of_summary_map localPlan122 (by decide +kernel)

private def localTags122 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501768496912104768078583815011191448084844346070859808, 4501768496800599000376152045404252520336384072200425546, 3065036480519825566177938960772501003061797773323735052,
  397688665485568144424298215118451511963769224706889220129, 3831295851486814617343983044943418401232657157249437750, 396443526012086140414477441751765653100581438738752208937, 4501774342829449409473914780316249477146173626132664360,
  2490341791984625259256321337888662294163254773555073034, 4118650457702180515966009813121184877653174290246271007, 3160818821781020889772749197491235449859319763066028079, 396156146560565949384221659910599958488428572661611167778,
  399310938058404066544043067649914652906923839978683170842, 1730081885258476404615198667042515217825394307708424252, 396156146561010564345152879901453785018706758426699497491, 3065036388862362857052744223633632371291300451762180099,
  3160818821779622329192783627861449501426417583756804129, 2394559450611925528943159058804077547163143088999170082, 1245159934552322914609159248775645611127829366470279194, 3927078284404074068174510350563953649944489787382759442,
  3065036388863749529043805779096003767336436639582523393, 392899543846285306291789877058138034009761829796813340705, 392516501804023176032383649470098234709891332429010571310, 3256601254607680139049144342970379946981235082938290176,
  3735507572652208823695905105168177685906887117011030038, 484910258093650196869329403564502286594912379902431254, 2490341791983227017628437837893518433516408450907574293, 4124657229431610526959826957783648800863960172997902367,
  4118643150060188369397556852846569318483284778878304303, 2975252050500587290047602619275222831406941958904221763, 3927078284404074068174510350563953651101088140746686496, 395964584619362645932569692813848920485979116177080385578,
  2969248110027757084703794417654709074294653900619251743, 394048944732212770944997735923591147983773104131598061632, 3065036388862362857052744223633632370134420636310573072, 392899543846285306291789877058138034009761829796813340705,
  3927078284404074068174510350563953651091517965769248814, 395868802186066273472863701525830111670400882516540719146, 392324954477791650886059054833622700271863378558694068228, 3735507572652208823695905100241729135252973076922306575,
  3256601254607680139049467202700177750252537079168307222, 398263376158788273315334270982943645689117514450195709991, 1440004870250206924800
]

private theorem localCoverage122 :
    indexedCliqueCoverage localPlan122 localIndex122 17901567361671 34976328082367 localTags122 = true := by decide +kernel

theorem localCovered122 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567361671 x) (upper : packedSubset x 34976328082367)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan122 localIndex122 localIndexSound122
    localCoverage122 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows122 kept (equal rfl ▸ correct) noClique

private def localKeys123 : List Nat := []

private def localRows123 : List LiftReceipt := []

private theorem alignedRows123 :
    localRows123.map (fun row => row.record.core) = localKeys123 := by rfl

private def localPlan123 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[0]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch2[58]'(by decide), batch2[59]'(by decide), batch5[60]'(by decide),
  batch5[61]'(by decide), batch6[48]'(by decide), batch6[49]'(by decide), batch7[25]'(by decide), batch8[60]'(by decide), batch8[61]'(by decide),
  batch15[17]'(by decide), batch15[18]'(by decide), batch18[16]'(by decide), batch19[28]'(by decide), batch19[29]'(by decide), batch21[23]'(by decide),
  batch21[24]'(by decide), batch27[28]'(by decide), batch27[29]'(by decide), batch31[2]'(by decide), batch45[20]'(by decide), batch89[44]'(by decide),
  batch90[22]'(by decide)
]
  ears := #[]
  accepted := localKeys123.contains
  exactCore := true

private def localIndex123 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981335, 3, [1, 4, 9], 33⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901567361719, 3, [0, 1, 3, 9], 19⟩,
  ⟨17901567361751, 3, [0, 3, 8, 9], 19⟩, ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901575750231, 3, [3, 5, 8], 26⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩,
  ⟨17903706456759, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17903706456791, 2, [0, 2, 3, 7, 9], 22⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩, ⟨17910148907703, 3, [0, 1, 3, 9], 29⟩, ⟨17910148907735, 3, [0, 2, 3, 9], 29⟩, ⟨17918738842295, 3, [0, 1, 3, 9], 25⟩,
  ⟨17918738842199, 3, [0, 2, 3, 9], 25⟩, ⟨18451314786999, 3, [1, 3, 8], 23⟩, ⟨18451314786903, 3, [2, 3, 8], 28⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨17901567885911, 3, [0, 3, 5, 9], 23⟩, ⟨17901567885943, 2, [0, 1, 3, 5, 9], 28⟩,
  ⟨17901601440343, 2, [0, 3, 5, 8, 9], 26⟩
]

private theorem localIndexSound123 : checkSeedIndex localPlan123 localIndex123 = true :=
  index_of_summary_map localPlan123 (by decide +kernel)

private def localTags123 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377401466887, 2496307732766748015758802630297128280950896921931612186, 393378454547898101038270715523930760383999635904434012191, 392516412652534801573641278450661334306901637839187349512,
  392797820317510230479421937873531192232740706340333289485, 3735507572652208823695905105175430742754603478000144403, 392612221392325422660099115246526800164786575799296000040, 1309739940049905258497
]

private theorem localCoverage123 :
    indexedCliqueCoverage localPlan123 localIndex123 17901567361607 34976328082431 localTags123 = true := by decide +kernel

theorem localCovered123 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567361607 x) (upper : packedSubset x 34976328082431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan123 localIndex123 localIndexSound123
    localCoverage123 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows123 kept (equal rfl ▸ correct) noClique

private def localKeys124 : List Nat := []

private def localRows124 : List LiftReceipt := []

private theorem alignedRows124 :
    localRows124.map (fun row => row.record.core) = localKeys124 := by rfl

private def localPlan124 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys124.contains
  exactCore := true

private def localIndex124 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound124 : checkSeedIndex localPlan124 localIndex124 = true :=
  index_of_summary_map localPlan124 (by decide +kernel)

private def localTags124 : Array Nat :=
  #[
  46
]

private theorem localCoverage124 :
    indexedCliqueCoverage localPlan124 localIndex124 17901567365639 34976328086055 localTags124 = true := by decide +kernel

theorem localCovered124 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567365639 x) (upper : packedSubset x 34976328086055)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan124 localIndex124 localIndexSound124
    localCoverage124 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows124 kept (equal rfl ▸ correct) noClique

private def localKeys125 : List Nat := [17901567365655, 17901567373847, 17901567627799, 17901584142871, 17901600920087, 17901601182231, 17901634474519, 17903714849303, 17903715111447, 17903748403735, 17903748665879, 17910157300247, 17910157562391, 17910190854679, 17910191116823, 17912304783895, 17912305046039, 17912338338327, 17912338600471, 19001078993431, 19001079255575, 19001112547863, 19001112810007, 19003226477079, 19003226739223, 19003260031511, 19003260293655, 19009668928023, 19009669190167, 19009702482455, 19009702744599, 19011816411671, 19011816673815, 19011849966103, 19011850228247, 22299613876759, 22299614138903, 22299647431191, 22299647693335, 22301761360407, 22301761622551, 22301794914839, 22301795176983, 22308203811351, 22308204073495, 22308237365783, 22308237627927, 22310351294999, 22310351557143, 22310384849431, 22310385111575, 23399125504535, 23399125766679, 23399159058967, 23399159321111, 23401272988183, 23401273250327, 23401306542615, 23401306804759, 23407715439127, 23407715701271, 23407748993559, 23407749255703, 23409862922775, 23409863184919, 23409896477207, 23409896739351, 26697660387863, 31095706898967]

private def localRows125 : List LiftReceipt := [liftRows65[15]'(by decide), liftRows67[19]'(by decide), liftRows66[19]'(by decide), liftRows66[18]'(by decide), liftRows66[2]'(by decide), liftRows67[3]'(by decide), liftRows66[1]'(by decide), liftRows65[25]'(by decide), liftRows66[27]'(by decide), liftRows66[10]'(by decide), liftRows67[11]'(by decide), liftRows65[21]'(by decide), liftRows66[23]'(by decide), liftRows66[6]'(by decide), liftRows67[7]'(by decide), liftRows65[29]'(by decide), liftRows66[31]'(by decide), liftRows66[14]'(by decide), liftRows67[15]'(by decide), liftRows65[19]'(by decide), liftRows66[21]'(by decide), liftRows66[4]'(by decide), liftRows67[5]'(by decide), liftRows65[27]'(by decide), liftRows66[29]'(by decide), liftRows66[12]'(by decide), liftRows67[13]'(by decide), liftRows65[23]'(by decide), liftRows66[25]'(by decide), liftRows66[8]'(by decide), liftRows67[9]'(by decide), liftRows65[31]'(by decide), liftRows67[1]'(by decide), liftRows66[16]'(by decide), liftRows67[17]'(by decide), liftRows65[17]'(by decide), liftRows66[20]'(by decide), liftRows66[3]'(by decide), liftRows67[4]'(by decide), liftRows65[26]'(by decide), liftRows66[28]'(by decide), liftRows66[11]'(by decide), liftRows67[12]'(by decide), liftRows65[22]'(by decide), liftRows66[24]'(by decide), liftRows66[7]'(by decide), liftRows67[8]'(by decide), liftRows65[30]'(by decide), liftRows67[0]'(by decide), liftRows66[15]'(by decide), liftRows67[16]'(by decide), liftRows65[20]'(by decide), liftRows66[22]'(by decide), liftRows66[5]'(by decide), liftRows67[6]'(by decide), liftRows65[28]'(by decide), liftRows66[30]'(by decide), liftRows66[13]'(by decide), liftRows67[14]'(by decide), liftRows65[24]'(by decide), liftRows66[26]'(by decide), liftRows66[9]'(by decide), liftRows67[10]'(by decide), liftRows66[0]'(by decide), liftRows67[2]'(by decide), liftRows66[17]'(by decide), liftRows67[18]'(by decide), liftRows65[16]'(by decide), liftRows65[18]'(by decide)]

private theorem alignedRows125 :
    localRows125.map (fun row => row.record.core) = localKeys125 := by rfl

private def localPlan125 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[62]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide),
  batch1[31]'(by decide), batch1[33]'(by decide), batch3[9]'(by decide), batch3[54]'(by decide), batch6[30]'(by decide), batch8[54]'(by decide),
  batch10[2]'(by decide), batch16[37]'(by decide), batch17[7]'(by decide), batch17[60]'(by decide), batch18[17]'(by decide), batch20[16]'(by decide),
  batch20[24]'(by decide), batch20[41]'(by decide), batch21[45]'(by decide), batch21[54]'(by decide), batch27[63]'(by decide), batch28[19]'(by decide),
  batch28[39]'(by decide), batch31[14]'(by decide), batch31[31]'(by decide), batch33[52]'(by decide), batch34[8]'(by decide), batch34[9]'(by decide),
  batch34[23]'(by decide), batch34[24]'(by decide), batch34[33]'(by decide), batch35[5]'(by decide), batch36[27]'(by decide), batch36[48]'(by decide),
  batch37[10]'(by decide), batch39[9]'(by decide), batch39[28]'(by decide), batch39[35]'(by decide), batch40[40]'(by decide), batch40[43]'(by decide),
  batch40[63]'(by decide), batch46[40]'(by decide), batch46[45]'(by decide), batch48[3]'(by decide), batch48[17]'(by decide), batch56[57]'(by decide),
  batch62[38]'(by decide), batch75[18]'(by decide), batch78[52]'(by decide), batch85[51]'(by decide), batch86[25]'(by decide), batch98[18]'(by decide),
  batch98[21]'(by decide)
]
  ears := #[]
  accepted := localKeys125.contains
  exactCore := true

private def localIndex125 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17918747230743, 3, [0, 7, 8, 9], 19⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩,
  ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩, ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901567889943, 3, [0, 3, 5, 9], 33⟩, ⟨17901609308695, 3, [0, 6, 8, 9], 26⟩,
  ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17903714853399, 3, [0, 4, 9], 26⟩, ⟨17903781954071, 3, [0, 6, 8, 9], 28⟩, ⟨17905854206487, 2, [0, 4, 5, 7, 9], 21⟩, ⟨17905862332951, 3, [0, 5, 9], 25⟩, ⟨17910157304343, 3, [0, 4, 6, 9], 20⟩,
  ⟨17910165688855, 3, [0, 4, 6, 9], 30⟩, ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨17918755623447, 2, [0, 1, 5, 6, 7], 19⟩, ⟨18451315053079, 2, [0, 1, 4, 5, 6], 18⟩, ⟨18451323179543, 3, [4, 8, 9], 20⟩,
  ⟨18451348345367, 2, [0, 4, 6, 8, 9], 18⟩, ⟨19001087382039, 3, [0, 8, 9], 26⟩, ⟨19001137713687, 3, [0, 6, 8], 24⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100590621207, 3, [4, 6, 9], 16⟩, ⟨20100590625303, 3, [0, 6, 8, 9], 20⟩,
  ⟨20100607394327, 3, [6, 8, 9], 21⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100657725975, 3, [0, 6, 8, 9], 20⟩, ⟨20102729716247, 3, [0, 4, 6], 24⟩, ⟨21200102244887, 3, [6, 8, 9], 27⟩, ⟨22299605496343, 3, [0, 4, 7, 8], 20⟩,
  ⟨22299622265367, 3, [4, 8, 9], 16⟩, ⟨26697652261399, 3, [4, 8, 9], 15⟩, ⟨26697668776471, 3, [0, 6, 8], 15⟩, ⟨26697685553687, 3, [6, 8, 9], 16⟩, ⟨27797163627031, 3, [3, 6, 8], 15⟩, ⟨27797163885079, 3, [4, 7, 8], 16⟩,
  ⟨31095732060695, 3, [0, 7, 8], 19⟩, ⟨17901584151063, 3, [0, 4, 8, 9], 34⟩, ⟨17901584405015, 3, [0, 4, 8, 9], 25⟩, ⟨17901634482711, 3, [0, 4, 6, 9], 21⟩, ⟨17901651251735, 3, [0, 6, 8, 9], 35⟩, ⟨17903731626519, 3, [0, 4, 8, 9], 28⟩,
  ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩, ⟨19001070613015, 3, [0, 4, 8], 28⟩, ⟨20100590621207, 3, [4, 6, 8, 9], 31⟩, ⟨26697660396055, 2, [0, 4, 6, 8, 9], 15⟩, ⟨26697727496727, 3, [0, 6, 8], 15⟩, ⟨27797163627031, 3, [0, 6, 8], 24⟩,
  ⟨26697652261399, 3, [0, 8, 9], 26⟩
]

private theorem localIndexSound125 : checkSeedIndex localPlan125 localIndex125 = true :=
  index_of_summary_map localPlan125 (by decide +kernel)

private def localTags125 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061578082625601365382477167140248625376526377, 3927078284404074089286713187822221576429606099080445999, 4501768496800599021696044929816353875211386126068285482,
  3735507572652208844885994846445012476811141232565358599, 4022860808421261583456401302446950075983499653609488424, 3831295851488213539375636965736046518163195429479448619, 4118643150061579805092199731433595319251667291436875817,
  3160818821781012723021906005322980618738029464245370927, 394527845203470212654514604580764373063800274965536112674, 3927078284404074068174510350563953651094332625340534832, 4501768496800599021597393824805392606737116888474255402,
  4022860717232131899340705073245340982142984218984779815, 392989393952332275003315209973332898093568644072610922539, 3831295851486814617344306379999802589507192963648651307, 4118643150061579124527465889556668392502452427900452905,
  3927078284404074089291905484679547275324337155427663919, 4501768496800599021607775883221261805526086213494833194, 2969248110029146797822796977398045403198335858726604807, 395198326617747837284236870695880596408468375890863128608,
  2394559359067358662350704697438829231609291714153877529, 395862823091455816612736786838826457243781676953770065946, 397395318632323098927418829127823972362719347670300688427, 4124578308343194658202243958802682121580916289259835419,
  394910941229144853560666653900014060862208810063858434095, 4501768496800599000376152045404177440928889944134651926, 4501768587341626548120260653938604362873636095131324422, 392893612981028156949667489473722733201669649783953494069,
  392989393952333656890038106112859075705078819812040179755, 3831295851486814617343983044943417681801756862968107035, 4118643150061577763584920892710068942373675001094733865, 3927078284404074089291905405444131206142311786838556719,
  4501768496800599021576622102070052839755184710496223274, 3735507572652208844880799063546117966604933475160756231, 4022860808287469362430426717382420447833477028229218344, 3831295851488198566946299672259665545972039226238107691,
  4118643150061577763403190502661349385079297270866378793, 396533257827957227373274366742708958723268253542691307567, 3735507572652208823695905100241729135252973077190479883, 3262609578983293050281599350566789179427519085805109288,
  392324863863597404959626843816989577916665884329791983633, 17626814877739
]

private theorem localCoverage125 :
    indexedCliqueCoverage localPlan125 localIndex125 17901567365655 34976328086039 localTags125 = true := by decide +kernel

theorem localCovered125 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567365655 x) (upper : packedSubset x 34976328086039)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan125 localIndex125 localIndexSound125
    localCoverage125 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows125 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys126 : List Nat := [17901567365687, 17901567627831, 17901600920119, 17901601182263, 17903714849335, 17903715111479, 17903748403767, 17903748665911, 17910157300279, 17910157562423, 17910190854711, 17910191116855, 17912304783927, 17912305046071, 17912338338359, 17912338600503, 19001078993463, 19001079255607, 19001112547895, 19001112810039, 19003226477111, 19003226739255, 19003260031543, 19003260293687, 19009668928055, 19009669190199, 19009702482487, 19009702744631, 19011816411703, 19011816673847, 19011849966135, 19011850228279, 22299613876791, 22299614138935, 22299647431223, 22299647693367, 22301761360439, 22301761622583, 22301794914871, 22301795177015, 22308203811383, 22308204073527, 22308237365815, 22308237627959, 22310351295031, 22310351557175, 22310384849463, 22310385111607, 23399125504567, 23399125766711, 23399159058999, 23399159321143, 23401272988215, 23401273250359, 23401306542647, 23401306804791, 23407715439159, 23407715701303, 23407748993591, 23407749255735, 23409862922807, 23409863184951, 23409896477239, 23409896739383]

private def localRows126 : List LiftReceipt := [liftRows67[20]'(by decide), liftRows68[20]'(by decide), liftRows68[4]'(by decide), liftRows69[4]'(by decide), liftRows67[28]'(by decide), liftRows68[28]'(by decide), liftRows68[12]'(by decide), liftRows69[12]'(by decide), liftRows67[24]'(by decide), liftRows68[24]'(by decide), liftRows68[8]'(by decide), liftRows69[8]'(by decide), liftRows68[0]'(by decide), liftRows69[0]'(by decide), liftRows68[16]'(by decide), liftRows69[16]'(by decide), liftRows67[22]'(by decide), liftRows68[22]'(by decide), liftRows68[6]'(by decide), liftRows69[6]'(by decide), liftRows67[30]'(by decide), liftRows68[30]'(by decide), liftRows68[14]'(by decide), liftRows69[14]'(by decide), liftRows67[26]'(by decide), liftRows68[26]'(by decide), liftRows68[10]'(by decide), liftRows69[10]'(by decide), liftRows68[2]'(by decide), liftRows69[2]'(by decide), liftRows68[18]'(by decide), liftRows69[18]'(by decide), liftRows67[21]'(by decide), liftRows68[21]'(by decide), liftRows68[5]'(by decide), liftRows69[5]'(by decide), liftRows67[29]'(by decide), liftRows68[29]'(by decide), liftRows68[13]'(by decide), liftRows69[13]'(by decide), liftRows67[25]'(by decide), liftRows68[25]'(by decide), liftRows68[9]'(by decide), liftRows69[9]'(by decide), liftRows68[1]'(by decide), liftRows69[1]'(by decide), liftRows68[17]'(by decide), liftRows69[17]'(by decide), liftRows67[23]'(by decide), liftRows68[23]'(by decide), liftRows68[7]'(by decide), liftRows69[7]'(by decide), liftRows67[31]'(by decide), liftRows68[31]'(by decide), liftRows68[15]'(by decide), liftRows69[15]'(by decide), liftRows67[27]'(by decide), liftRows68[27]'(by decide), liftRows68[11]'(by decide), liftRows69[11]'(by decide), liftRows68[3]'(by decide), liftRows69[3]'(by decide), liftRows68[19]'(by decide), liftRows69[19]'(by decide)]

private theorem alignedRows126 :
    localRows126.map (fun row => row.record.core) = localKeys126 := by rfl

private def localPlan126 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch3[28]'(by decide), batch8[54]'(by decide),
  batch10[2]'(by decide), batch17[56]'(by decide), batch18[17]'(by decide), batch20[20]'(by decide), batch21[45]'(by decide), batch21[50]'(by decide),
  batch27[34]'(by decide), batch27[63]'(by decide), batch28[39]'(by decide), batch31[10]'(by decide), batch33[52]'(by decide), batch34[23]'(by decide),
  batch34[24]'(by decide), batch35[5]'(by decide), batch35[31]'(by decide), batch36[27]'(by decide), batch37[6]'(by decide), batch38[61]'(by decide),
  batch44[18]'(by decide), batch46[38]'(by decide), batch46[45]'(by decide), batch48[0]'(by decide), batch56[57]'(by decide), batch62[38]'(by decide),
  batch78[52]'(by decide)
]
  ears := #[]
  accepted := localKeys126.contains
  exactCore := true

private def localIndex126 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901609308695, 3, [0, 6, 8, 9], 26⟩,
  ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905862332951, 3, [0, 5, 9], 25⟩, ⟨17910165684791, 3, [0, 1, 6, 9], 29⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨17918755619383, 3, [0, 4, 7], 26⟩,
  ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451315053079, 2, [0, 1, 4, 5, 6], 18⟩, ⟨18451348345367, 2, [0, 4, 6, 8, 9], 18⟩, ⟨19001087377975, 3, [0, 8, 9], 19⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100607394327, 3, [6, 8, 9], 21⟩,
  ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20102729716247, 3, [0, 4, 6], 24⟩, ⟨20109172163127, 3, [4, 6, 7], 19⟩, ⟨21200102244887, 3, [6, 8, 9], 27⟩, ⟨22299622261303, 3, [1, 4, 8], 21⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩,
  ⟨17901567373879, 3, [0, 1, 4, 9], 30⟩, ⟨17901584142903, 3, [0, 4, 8, 9], 16⟩, ⟨17901584405015, 3, [0, 4, 8, 9], 25⟩, ⟨17901634474551, 3, [0, 6, 8, 9], 30⟩, ⟨17903731626519, 3, [0, 4, 8, 9], 28⟩, ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩,
  ⟨20100590621207, 3, [4, 6, 8, 9], 31⟩
]

private theorem localIndexSound126 : checkSeedIndex localPlan126 localIndex126 = true :=
  index_of_summary_map localPlan126 (by decide +kernel)

private def localTags126 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061578784333368015213297312407512686791360553, 3927078284404074089421712034618622848806373084097871919, 4501768496800599021540275707147658989296994962109038634,
  3735507572652208844844454966228347642489179131834208259, 4022860808109049789547504894706760463389534348754092072, 3831295851488207073953549093287634149364541135436841003, 4118643150061575041123485947719502275334595462856048681,
  2969248201417599260339323420637772720656430904180408367, 4501768587720739216495281247344636254308972398423113760, 393474247211414641177062320901166796324525407446953496599, 392606270067117183314319051672317644554526425519763886081,
  392420643373511383942588842141550645135544190088767934484, 4124571000835008003687652940378518540165800472977870856, 394144716842738106426017248395132786972984242904596152367, 4501768587274724312524668784513921888856005168569847820,
  393665806230573587718580663824796954889171991424362811395, 3927078284404074068174510350563953649944507302527111169, 392803789181408523059594413555491524308410547544230789162, 3927078284404074068174510350563953649944489787382763524,
  4501768496800599021519508104276769964075254347205378090, 4022860717232131899340705548601017607006739729125937175, 392606270067115802788725622028118047380420436855027073067, 3831295851486814617344305666953593313126591019235606571,
  4118643150061574020380231122074808437781383094135816233, 3927078284404074089323058394300416494766220507969159215, 4501768496800599021519506519713519678782872976792158250, 3065036388863748167748182060527940605684679534222970883,
  394521889493199551192914323875024800301541998057857613857, 392420643373399887022243527444636414328065389500096385040, 393857344698793005646912848316674753122824708771692347426, 392995313124639680107662834206059033707690808908140118057,
  4501768587720739216495281247344636254308972398423113760, 393570020875210572576195126571939527067086480362427125783, 392606270067117183314319051672317644554526425519763886081, 392420644834901517547499107229527799260463967937170575376,
  6021478180252451867073707488971656395559404870569991
]

private theorem localCoverage126 :
    indexedCliqueCoverage localPlan126 localIndex126 17901567365687 34976328086071 localTags126 = true := by decide +kernel

theorem localCovered126 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567365687 x) (upper : packedSubset x 34976328086071)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan126 localIndex126 localIndexSound126
    localCoverage126 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows126 kept (equal rfl ▸ correct) noClique

private def localKeys127 : List Nat := [17901567365663, 17901584142879]

private def localRows127 : List LiftReceipt := [liftRows69[20]'(by decide), liftRows69[21]'(by decide)]

private theorem alignedRows127 :
    localRows127.map (fun row => row.record.core) = localKeys127 := by rfl

private def localPlan127 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch3[54]'(by decide), batch6[27]'(by decide), batch8[1]'(by decide), batch8[54]'(by decide),
  batch9[63]'(by decide), batch17[55]'(by decide), batch18[17]'(by decide), batch20[13]'(by decide), batch20[19]'(by decide), batch21[49]'(by decide),
  batch28[19]'(by decide), batch31[9]'(by decide), batch34[1]'(by decide), batch36[43]'(by decide), batch38[60]'(by decide), batch44[17]'(by decide),
  batch45[1]'(by decide), batch47[63]'(by decide), batch56[37]'(by decide), batch56[56]'(by decide), batch56[62]'(by decide), batch60[8]'(by decide),
  batch60[33]'(by decide), batch61[44]'(by decide), batch62[38]'(by decide), batch75[42]'(by decide), batch90[11]'(by decide), batch93[38]'(by decide),
  batch97[58]'(by decide)
]
  ears := #[]
  accepted := localKeys127.contains
  exactCore := true

private def localIndex127 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901567885855, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901592531487, 3, [1, 8, 9], 19⟩, ⟨17901609308695, 3, [0, 6, 8, 9], 26⟩,
  ⟨17901659636255, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17905854202399, 2, [0, 1, 4, 5, 7], 21⟩, ⟨17905862332951, 3, [0, 5, 9], 25⟩, ⟨17910157296159, 3, [1, 4, 9], 19⟩, ⟨17910165684767, 3, [0, 1, 6], 23⟩, ⟨17918755619359, 2, [0, 1, 4, 7, 9], 19⟩,
  ⟨18451323179543, 3, [4, 8, 9], 20⟩, ⟨19001087377951, 3, [1, 6, 8], 19⟩, ⟨20100590617119, 2, [0, 1, 6, 8, 9], 16⟩, ⟨22299605488159, 3, [1, 4, 9], 17⟩, ⟨26697651999263, 3, [1, 6, 8], 15⟩, ⟨17901567373855, 2, [0, 1, 4, 6, 9], 29⟩,
  ⟨17901567627807, 3, [1, 4, 9], 21⟩, ⟨17901634474527, 2, [0, 1, 6, 8, 9], 24⟩, ⟨17903714849311, 3, [1, 4, 9], 21⟩, ⟨17903731622431, 3, [1, 4, 8, 9], 32⟩, ⟨17903740015135, 3, [1, 6, 9], 25⟩, ⟨17910149173791, 3, [1, 4, 9], 25⟩,
  ⟨17910182466079, 3, [1, 6, 9], 23⟩, ⟨17912296395295, 3, [1, 4, 9], 23⟩, ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩, ⟨19001078989343, 3, [1, 6, 9], 21⟩, ⟨17901584405023, 3, [1, 4, 8, 9], 36⟩, ⟨17903715111455, 3, [1, 4, 9], 25⟩,
  ⟨26697660387871, 3, [0, 1, 9], 28⟩
]

private theorem localIndexSound127 : checkSeedIndex localPlan127 localIndex127 = true :=
  index_of_summary_map localPlan127 (by decide +kernel)

private def localTags127 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 393474255980225141384359354509213106126556717417689972770, 393091129172137811286478561747615581135899359135857250330, 393091127710213846468570706081577077410077894330757550099,
  4022860717232131899340382847367440085295850725933715478, 394144714010210337601844964034131702184568780199769866283, 392995345277785817080627944703508193867818559880049135621, 394432036463434277245618979606359595545021637897316470813,
  1163302600823958933504
]

private theorem localCoverage127 :
    indexedCliqueCoverage localPlan127 localIndex127 17901567365647 34976328086079 localTags127 = true := by decide +kernel

theorem localCovered127 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567365647 x) (upper : packedSubset x 34976328086079)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan127 localIndex127 localIndexSound127
    localCoverage127 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows127 kept (equal rfl ▸ correct) noClique

private def localKeys128 : List Nat := [17901567365911, 17901567365943, 17901584143127, 17901600920343, 17910157300503, 22299613877015, 22308203811607, 26697677165335]

private def localRows128 : List LiftReceipt := [liftRows69[22]'(by decide), liftRows69[29]'(by decide), liftRows69[27]'(by decide), liftRows69[26]'(by decide), liftRows69[24]'(by decide), liftRows69[23]'(by decide), liftRows69[25]'(by decide), liftRows69[28]'(by decide)]

private theorem alignedRows128 :
    localRows128.map (fun row => row.record.core) = localKeys128 := by rfl

private def localPlan128 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[0]'(by decide), batch1[33]'(by decide), batch3[28]'(by decide), batch6[9]'(by decide), batch6[27]'(by decide), batch6[30]'(by decide),
  batch8[51]'(by decide), batch9[55]'(by decide), batch10[2]'(by decide), batch15[20]'(by decide), batch16[35]'(by decide), batch17[43]'(by decide),
  batch20[22]'(by decide), batch21[52]'(by decide), batch27[34]'(by decide), batch27[36]'(by decide), batch28[19]'(by decide), batch31[12]'(by decide),
  batch34[5]'(by decide), batch37[8]'(by decide), batch38[61]'(by decide), batch38[62]'(by decide), batch39[35]'(by decide), batch40[60]'(by decide),
  batch42[2]'(by decide), batch44[12]'(by decide), batch45[2]'(by decide), batch45[63]'(by decide), batch46[62]'(by decide), batch46[63]'(by decide),
  batch47[61]'(by decide), batch48[0]'(by decide), batch48[2]'(by decide), batch60[19]'(by decide), batch60[34]'(by decide), batch62[5]'(by decide),
  batch62[36]'(by decide), batch75[43]'(by decide), batch75[45]'(by decide), batch80[58]'(by decide), batch81[57]'(by decide)
]
  ears := #[]
  accepted := localKeys128.contains
  exactCore := true

private def localIndex128 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901567370007, 3, [0, 4, 6, 9], 33⟩, ⟨17901567885855, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901567889943, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901609304855, 3, [0, 6, 8, 9], 28⟩, ⟨17901642859287, 3, [0, 6, 8, 9], 30⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903714845463, 3, [0, 7, 8, 9], 33⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩,
  ⟨17910165685015, 2, [0, 1, 4, 6, 9], 20⟩, ⟨17918755619607, 2, [0, 5, 6, 7, 9], 19⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451314791191, 3, [0, 4, 6], 19⟩, ⟨18451323179543, 3, [4, 8, 9], 20⟩, ⟨19001087378199, 2, [0, 2, 6, 8, 9], 17⟩,
  ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨22299622261527, 3, [4, 5, 8], 23⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩, ⟨26697651999511, 3, [0, 6, 8], 15⟩, ⟨26697685553687, 3, [6, 8, 9], 16⟩, ⟨31095698506519, 3, [0, 5, 8], 24⟩,
  ⟨17901559239455, 3, [1, 4, 5, 9], 32⟩, ⟨17901567365919, 3, [1, 3, 4, 9], 24⟩, ⟨17901567628055, 3, [0, 4, 5, 9], 32⟩, ⟨17901575754551, 3, [0, 4, 8, 9], 26⟩, ⟨17901592531743, 3, [1, 8, 9], 30⟩, ⟨17901592531767, 3, [0, 3, 6, 9], 17⟩,
  ⟨17901634470687, 2, [0, 1, 6, 8, 9], 24⟩, ⟨17901634474551, 3, [0, 6, 8, 9], 30⟩, ⟨17901634474775, 3, [0, 6, 8, 9], 35⟩, ⟨17910157296439, 3, [0, 3, 4, 9], 28⟩, ⟨17910182466327, 3, [0, 3, 6, 9], 22⟩, ⟨17918738846519, 3, [0, 3, 4, 9], 21⟩,
  ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨19001078989623, 3, [0, 3, 8, 9], 19⟩, ⟨19001078993687, 3, [0, 3, 8, 9], 21⟩, ⟨22299605488439, 3, [0, 3, 4, 7], 21⟩, ⟨22299639042839, 3, [0, 3, 8, 9], 25⟩
]

private theorem localIndexSound128 : checkSeedIndex localPlan128 localIndex128 = true :=
  index_of_summary_map localPlan128 (by decide +kernel)

private def localTags128 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394521889493199550512349590033147873374792783194321190945, 392414708124507566681430506027738261581793297377834438674, 2969248201529103666803250936241025553121415720499871787,
  394048960807748158040903293269992623893524026388859912224, 3160818821779622307883595102006071335295004537349214246, 393857365250514444610736662675528278676243761233727520802, 1819864762099019501958944359203801641758972223649746957,
  4118643150060188369397556847851211903877053527262560280, 2496336962710290632264213842095851176485223998422253615, 395964548081174998173849158377236395180944512585505439775, 392612225776718829565763309863945455198663993561280679950,
  395006755905839860357920501885242965466467895243166253060, 92166015308400301327474644564599456283356290482201
]

private theorem localCoverage128 :
    indexedCliqueCoverage localPlan128 localIndex128 17901567365895 34976328086335 localTags128 = true := by decide +kernel

theorem localCovered128 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567365895 x) (upper : packedSubset x 34976328086335)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan128 localIndex128 localIndexSound128
    localCoverage128 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows128 kept (equal rfl ▸ correct) noClique

private def localKeys129 : List Nat := [17901567365783, 17901567366039, 17910157300375, 17910157300631, 22299613876887, 22299613877143, 22308203811479, 22308203811735]

private def localRows129 : List LiftReceipt := [liftRows69[30]'(by decide), liftRows70[2]'(by decide), liftRows70[0]'(by decide), liftRows70[4]'(by decide), liftRows69[31]'(by decide), liftRows70[3]'(by decide), liftRows70[1]'(by decide), liftRows70[5]'(by decide)]

private theorem alignedRows129 :
    localRows129.map (fun row => row.record.core) = localKeys129 := by rfl

private def localPlan129 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[33]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide), batch3[2]'(by decide), batch3[30]'(by decide), batch6[4]'(by decide),
  batch6[50]'(by decide), batch6[57]'(by decide), batch8[3]'(by decide), batch10[2]'(by decide), batch15[22]'(by decide), batch15[32]'(by decide),
  batch16[34]'(by decide), batch17[42]'(by decide), batch20[41]'(by decide), batch27[30]'(by decide), batch27[35]'(by decide), batch28[17]'(by decide),
  batch31[2]'(by decide), batch34[4]'(by decide), batch38[56]'(by decide), batch44[9]'(by decide), batch44[10]'(by decide), batch44[19]'(by decide),
  batch47[0]'(by decide), batch47[41]'(by decide), batch48[1]'(by decide), batch62[6]'(by decide), batch62[38]'(by decide), batch85[49]'(by decide),
  batch88[40]'(by decide)
]
  ears := #[]
  accepted := localKeys129.contains
  exactCore := true

private def localIndex129 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901567365775, 3, [1, 3, 8, 9], 36⟩,
  ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901592531607, 3, [0, 3, 6, 9], 24⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706460823, 3, [0, 7, 9], 23⟩,
  ⟨17903714845335, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451314791063, 3, [0, 4, 9], 19⟩, ⟨18451323175575, 3, [0, 8, 9], 26⟩,
  ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨20100590617239, 3, [0, 6, 8, 9], 20⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨17901567365791, 3, [0, 1, 9], 37⟩, ⟨17901567365815, 3, [0, 3, 4, 9], 33⟩, ⟨17901567373975, 2, [0, 3, 4, 6, 9], 29⟩,
  ⟨17901592531863, 3, [0, 3, 6, 9], 29⟩, ⟨17901626086295, 3, [0, 3, 5, 6], 26⟩, ⟨17901634474647, 3, [0, 3, 6, 9], 21⟩, ⟨17918738846615, 3, [0, 5, 6, 7], 25⟩, ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩, ⟨26697660387991, 3, [0, 6, 8], 15⟩,
  ⟨31095698510487, 3, [3, 8, 9], 17⟩
]

private theorem localIndexSound129 : checkSeedIndex localPlan129 localIndex129 = true :=
  index_of_summary_map localPlan129 (by decide +kernel)

private def localTags129 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501768587854543687686464986193850563944862567458996256, 4501768496800599000376152045404252907707313407774625822, 3065036479873093746731463861967645564719503972909125632,
  394527811588308133858530414953644993453469701979216936993, 2298771080231360411963252728277938891662771881362329622, 4501768496800599000376152045404177440928872420400037913, 3927078284404074089411327678582413886241826386857365524,
  393570036951551561204068280269777387020984450669114753066, 6017093696248769000000823830622183687068987780829194
]

private theorem localCoverage129 :
    indexedCliqueCoverage localPlan129 localIndex129 17901567365767 34976328086463 localTags129 = true := by decide +kernel

theorem localCovered129 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567365767 x) (upper : packedSubset x 34976328086463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan129 localIndex129 localIndexSound129
    localCoverage129 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows129 kept (equal rfl ▸ correct) noClique

private def localKeys130 : List Nat := []

private def localRows130 : List LiftReceipt := []

private theorem alignedRows130 :
    localRows130.map (fun row => row.record.core) = localKeys130 := by rfl

private def localPlan130 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch44[9]'(by decide), batch44[11]'(by decide)
]
  ears := #[]
  accepted := localKeys130.contains
  exactCore := true

private def localIndex130 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567365791, 3, [0, 1, 9], 37⟩, ⟨17901567365719, 3, [0, 3, 8, 9], 36⟩
]

private theorem localIndexSound130 : checkSeedIndex localPlan130 localIndex130 = true :=
  index_of_summary_map localPlan130 (by decide +kernel)

private def localTags130 : Array Nat :=
  #[
  103857960118140016230076855851665714755160324767751
]

private theorem localCoverage130 :
    indexedCliqueCoverage localPlan130 localIndex130 17901567365703 34976328086527 localTags130 = true := by decide +kernel

theorem localCovered130 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567365703 x) (upper : packedSubset x 34976328086527)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan130 localIndex130 localIndexSound130
    localCoverage130 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows130 kept (equal rfl ▸ correct) noClique

private def localKeys131 : List Nat := []

private def localRows131 : List LiftReceipt := []

private theorem alignedRows131 :
    localRows131.map (fun row => row.record.core) = localKeys131 := by rfl

private def localPlan131 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys131.contains
  exactCore := true

private def localIndex131 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound131 : checkSeedIndex localPlan131 localIndex131 = true :=
  index_of_summary_map localPlan131 (by decide +kernel)

private def localTags131 : Array Nat :=
  #[
  46
]

private theorem localCoverage131 :
    indexedCliqueCoverage localPlan131 localIndex131 17901567363591 34976328084007 localTags131 = true := by decide +kernel

theorem localCovered131 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567363591 x) (upper : packedSubset x 34976328084007)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan131 localIndex131 localIndexSound131
    localCoverage131 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows131 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys132 : List Nat := [17901567363607, 17901567371799, 17901567625751, 17901600918039, 17901601180183, 17901634472471, 17901634480663, 17903714847255, 17903715109399, 17903748401687, 17903748663831, 17905862330903, 17910157298199, 17910157560343, 17910190852631, 17910191114775, 17912304781847, 17912305043991, 17912338336279, 17912338598423, 19001078991383, 19001079253527, 19001112545815, 19001112807959, 19003226475031, 19003226737175, 19003260029463, 19003260291607, 19009668925975, 19009669188119, 19009702480407, 19009702742551, 19011816409623, 19011816671767, 19011849964055, 19011850226199, 22299613874711, 22299614136855, 22299647429143, 22299647691287, 22301761358359, 22301761620503, 22301794912791, 22301795174935, 22308203809303, 22308204071447, 22308237363735, 22308237625879, 22310351292951, 22310351555095, 22310384847383, 22310385109527, 23399125502487, 23399125764631, 23399159056919, 23399159319063, 23401272986135, 23401273248279, 23401306540567, 23401306802711, 23407715437079, 23407715699223, 23407748991511, 23407749253655, 23409862920727, 23409863182871, 23409896475159, 23409896737303, 26697660385815, 26697660394007, 26697727494679, 26697727502871]

private def localRows132 : List LiftReceipt := [liftRows70[6]'(by decide), liftRows72[10]'(by decide), liftRows71[10]'(by decide), liftRows70[26]'(by decide), liftRows71[26]'(by decide), liftRows70[24]'(by decide), liftRows72[12]'(by decide), liftRows70[16]'(by decide), liftRows71[18]'(by decide), liftRows71[2]'(by decide), liftRows72[2]'(by decide), liftRows70[15]'(by decide), liftRows70[11]'(by decide), liftRows71[14]'(by decide), liftRows70[30]'(by decide), liftRows71[30]'(by decide), liftRows70[20]'(by decide), liftRows71[22]'(by decide), liftRows71[6]'(by decide), liftRows72[6]'(by decide), liftRows70[9]'(by decide), liftRows71[12]'(by decide), liftRows70[28]'(by decide), liftRows71[28]'(by decide), liftRows70[18]'(by decide), liftRows71[20]'(by decide), liftRows71[4]'(by decide), liftRows72[4]'(by decide), liftRows70[13]'(by decide), liftRows71[16]'(by decide), liftRows71[0]'(by decide), liftRows72[0]'(by decide), liftRows70[22]'(by decide), liftRows71[24]'(by decide), liftRows71[8]'(by decide), liftRows72[8]'(by decide), liftRows70[8]'(by decide), liftRows71[11]'(by decide), liftRows70[27]'(by decide), liftRows71[27]'(by decide), liftRows70[17]'(by decide), liftRows71[19]'(by decide), liftRows71[3]'(by decide), liftRows72[3]'(by decide), liftRows70[12]'(by decide), liftRows71[15]'(by decide), liftRows70[31]'(by decide), liftRows71[31]'(by decide), liftRows70[21]'(by decide), liftRows71[23]'(by decide), liftRows71[7]'(by decide), liftRows72[7]'(by decide), liftRows70[10]'(by decide), liftRows71[13]'(by decide), liftRows70[29]'(by decide), liftRows71[29]'(by decide), liftRows70[19]'(by decide), liftRows71[21]'(by decide), liftRows71[5]'(by decide), liftRows72[5]'(by decide), liftRows70[14]'(by decide), liftRows71[17]'(by decide), liftRows71[1]'(by decide), liftRows72[1]'(by decide), liftRows70[23]'(by decide), liftRows71[25]'(by decide), liftRows71[9]'(by decide), liftRows72[9]'(by decide), liftRows70[7]'(by decide), liftRows72[11]'(by decide), liftRows70[25]'(by decide), liftRows72[13]'(by decide)]

private theorem alignedRows132 :
    localRows132.map (fun row => row.record.core) = localKeys132 := by rfl

private def localPlan132 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[62]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide),
  batch1[31]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide), batch3[35]'(by decide), batch6[29]'(by decide), batch6[63]'(by decide),
  batch7[22]'(by decide), batch7[51]'(by decide), batch10[1]'(by decide), batch15[61]'(by decide), batch16[37]'(by decide), batch17[1]'(by decide),
  batch17[59]'(by decide), batch18[39]'(by decide), batch18[50]'(by decide), batch19[17]'(by decide), batch20[0]'(by decide), batch20[41]'(by decide),
  batch21[13]'(by decide), batch22[17]'(by decide), batch22[22]'(by decide), batch22[30]'(by decide), batch27[40]'(by decide), batch28[18]'(by decide),
  batch32[26]'(by decide), batch34[7]'(by decide), batch34[12]'(by decide), batch37[47]'(by decide), batch39[34]'(by decide), batch40[43]'(by decide),
  batch45[5]'(by decide), batch60[23]'(by decide), batch62[37]'(by decide), batch75[46]'(by decide), batch75[57]'(by decide), batch81[42]'(by decide),
  batch85[57]'(by decide), batch87[54]'(by decide), batch88[55]'(by decide)
]
  ears := #[]
  accepted := localKeys132.contains
  exactCore := true

private def localIndex132 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17918747230743, 3, [0, 7, 8, 9], 19⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩,
  ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559507479, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901567887895, 3, [3, 5, 6, 9], 29⟩, ⟨17901575760407, 2, [0, 1, 3, 4, 6], 25⟩,
  ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901584140823, 3, [0, 6, 8, 9], 26⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17903706726935, 3, [0, 1, 4], 24⟩, ⟨17903714853399, 3, [0, 4, 9], 26⟩, ⟨17903773567511, 3, [0, 4, 6, 9], 33⟩,
  ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905887496727, 3, [0, 3, 9], 23⟩, ⟨17905921051159, 3, [0, 6, 9], 24⟩, ⟨17908001425943, 2, [0, 3, 4, 7, 9], 21⟩, ⟨17910149177879, 3, [0, 4, 9], 24⟩, ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩,
  ⟨17914443876887, 3, [3, 6, 7, 9], 21⟩, ⟨17920886327831, 3, [0, 4, 7, 9], 31⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩, ⟨17927329038871, 3, [0, 1, 5, 7], 25⟩, ⟨18451314797079, 3, [0, 2, 4], 19⟩, ⟨18451323177495, 3, [6, 8, 9], 25⟩,
  ⟨19005365570071, 3, [0, 3, 9], 23⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩, ⟨22303900453399, 3, [3, 5, 9], 19⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨27797163885079, 3, [4, 7, 8], 16⟩,
  ⟨17901567633943, 3, [0, 1, 4, 5], 21⟩, ⟨17910157306391, 3, [0, 4, 6, 9], 34⟩, ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨19001078997527, 2, [0, 4, 6, 8], 18⟩, ⟨19001137711639, 3, [0, 3, 6, 8], 33⟩, ⟨22299613882903, 3, [3, 4, 8], 19⟩,
  ⟨26697660647959, 3, [4, 8, 9], 19⟩, ⟨27797163624983, 3, [0, 3, 8], 26⟩, ⟨31095706896919, 3, [0, 3, 8], 15⟩
]

private theorem localIndexSound132 : checkSeedIndex localPlan132 localIndex132 = true :=
  index_of_summary_map localPlan132 (by decide +kernel)

private def localTags132 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061579124724773170180917040839392396179013673, 3927078284404074089286713663187569700089347035724709935, 4501768496800599021597391368732354664533925764333764650,
  3927078284404074068174835349436005119005173157573890056, 3160818912968763242538640154729725773369316884985085994, 395294063652859688444348130156258270614201927155524763682, 3262575964579432785503313427249142620649996610938994729,
  3933051532203777633754146033961037923138592150118727719, 2975227204571325639720723060599510873966119885646528554, 395294062191358052453499146291391195947357084277148811296, 3735507572652208823695905105183893371068391845474930728,
  4022860808376669620965613842474705536876420636999221288, 3831295851488198566982646067172387989872185959716421675, 4118643150061579124537850483273738084653001567977996329, 3256601254609069873389391697752658604131889510263291951,
  3933051532203777633754146033961037923138592150118727719, 3735507663350732343115729902962660169353396114682478634, 4022860808376660773624073898040805566187417794133950504, 393570017952119474119223254650865214436453781107110772779,
  3927078284404074068174510350563953649944489787382763530, 4501768496800599021597394062489880149530974094036238378, 4022860717232131899340707767010120022048150174527328291, 393085174923636393056962606662531001343364429901217071147,
  3831295851486814617344306538483933022566624643376939051, 4118643150061579124527465889556668392502452427900452905, 3927078284404074089400944194075335889470273881255575599, 4501768496800599021597391368732354664533362814380343338,
  3065036388863748508087665435352067976754588876093984776, 395575480177544853526141723586513735962400562953809166369, 392708011133174590729619322452328685532031405329320841247, 395294066575862963106164351157345005702025027460048289826,
  394048908193846707717930907666913567093635609133251690537, 4501768587341626548120260653938529043673950252821446688, 395102538338846329595281084380429007552857359829149093922, 393085174923637775283967869722994433491280318654287319044,
  392708011133196882627476313131038739131254280106310963231, 3160818821779622307883271846162057883289360694748712978, 395006769059489799708162593788443490853970040204359565346, 4022860717232131899340382847367440086445974974177284134,
  392324868248191521294223166732955635564113965997374767147, 394048934501030891753419941297536841644181093877725859851, 75725040457899514597391
]

private theorem localCoverage132 :
    indexedCliqueCoverage localPlan132 localIndex132 17901567363607 34976328083991 localTags132 = true := by decide +kernel

theorem localCovered132 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567363607 x) (upper : packedSubset x 34976328083991)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan132 localIndex132 localIndexSound132
    localCoverage132 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows132 kept (equal rfl ▸ correct) noClique

private def localKeys133 : List Nat := [17901567363639, 17901567625783, 17901600918071, 17901601180215, 17903714847287, 17903715109431, 17903748401719, 17903748663863, 17910157298231, 17910157560375, 17910190852663, 17910191114807, 17912304781879, 17912305044023, 17912338336311, 17912338598455, 19001078991415, 19001079253559, 19001112545847, 19001112807991, 19003226475063, 19003226737207, 19003260029495, 19003260291639, 19009668926007, 19009669188151, 19009702480439, 19009702742583, 19011816409655, 19011816671799, 19011849964087, 19011850226231, 22299613874743, 22299614136887, 22299647429175, 22299647691319, 22301761358391, 22301761620535, 22301794912823, 22301795174967, 22308203809335, 22308204071479, 22308237363767, 22308237625911, 22310351292983, 22310351555127, 22310384847415, 22310385109559, 23399125502519, 23399125764663, 23399159056951, 23399159319095, 23401272986167, 23401273248311, 23401306540599, 23401306802743, 23407715437111, 23407715699255, 23407748991543, 23407749253687, 23409862920759, 23409863182903, 23409896475191, 23409896737335]

private def localRows133 : List LiftReceipt := [liftRows72[14]'(by decide), liftRows73[14]'(by decide), liftRows72[30]'(by decide), liftRows73[30]'(by decide), liftRows72[22]'(by decide), liftRows73[22]'(by decide), liftRows73[6]'(by decide), liftRows74[6]'(by decide), liftRows72[18]'(by decide), liftRows73[18]'(by decide), liftRows73[2]'(by decide), liftRows74[2]'(by decide), liftRows72[26]'(by decide), liftRows73[26]'(by decide), liftRows73[10]'(by decide), liftRows74[10]'(by decide), liftRows72[16]'(by decide), liftRows73[16]'(by decide), liftRows73[0]'(by decide), liftRows74[0]'(by decide), liftRows72[24]'(by decide), liftRows73[24]'(by decide), liftRows73[8]'(by decide), liftRows74[8]'(by decide), liftRows72[20]'(by decide), liftRows73[20]'(by decide), liftRows73[4]'(by decide), liftRows74[4]'(by decide), liftRows72[28]'(by decide), liftRows73[28]'(by decide), liftRows73[12]'(by decide), liftRows74[12]'(by decide), liftRows72[15]'(by decide), liftRows73[15]'(by decide), liftRows72[31]'(by decide), liftRows73[31]'(by decide), liftRows72[23]'(by decide), liftRows73[23]'(by decide), liftRows73[7]'(by decide), liftRows74[7]'(by decide), liftRows72[19]'(by decide), liftRows73[19]'(by decide), liftRows73[3]'(by decide), liftRows74[3]'(by decide), liftRows72[27]'(by decide), liftRows73[27]'(by decide), liftRows73[11]'(by decide), liftRows74[11]'(by decide), liftRows72[17]'(by decide), liftRows73[17]'(by decide), liftRows73[1]'(by decide), liftRows74[1]'(by decide), liftRows72[25]'(by decide), liftRows73[25]'(by decide), liftRows73[9]'(by decide), liftRows74[9]'(by decide), liftRows72[21]'(by decide), liftRows73[21]'(by decide), liftRows73[5]'(by decide), liftRows74[5]'(by decide), liftRows72[29]'(by decide), liftRows73[29]'(by decide), liftRows73[13]'(by decide), liftRows74[13]'(by decide)]

private theorem alignedRows133 :
    localRows133.map (fun row => row.record.core) = localKeys133 := by rfl

private def localPlan133 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide), batch3[22]'(by decide),
  batch7[22]'(by decide), batch7[51]'(by decide), batch8[63]'(by decide), batch17[56]'(by decide), batch18[39]'(by decide), batch19[17]'(by decide),
  batch21[25]'(by decide), batch27[31]'(by decide), batch34[7]'(by decide), batch34[12]'(by decide), batch35[4]'(by decide), batch39[23]'(by decide),
  batch39[34]'(by decide), batch40[59]'(by decide), batch58[26]'(by decide), batch85[57]'(by decide)
]
  ears := #[]
  accepted := localKeys133.contains
  exactCore := true

private def localIndex133 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901584140823, 3, [0, 6, 8, 9], 26⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905887496727, 3, [0, 3, 9], 23⟩, ⟨17908001425943, 2, [0, 3, 4, 7, 9], 21⟩,
  ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩, ⟨20102729714199, 2, [0, 1, 4, 6, 7], 16⟩, ⟨26697660383799, 3, [0, 1, 8, 9], 17⟩,
  ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨31095698506295, 3, [0, 1, 7, 8], 22⟩, ⟨17905853942327, 3, [0, 3, 7, 9], 45⟩, ⟨26697660647959, 3, [4, 8, 9], 19⟩
]

private theorem localIndexSound133 : checkSeedIndex localPlan133 localIndex133 = true :=
  index_of_summary_map localPlan133 (by decide +kernel)

private def localTags133 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061573339784343499046672821962146358267346985, 3927078284404074089333443067243230701967925393564434479, 4501768496800599021509121925996450023525811984133718058,
  3735507572652208844906761181653211646676956184455090179, 4022860807997546063554851778999081872026292541224189992, 3831295851488201289158503338046641825024598807287889963, 4118643150061573339711651343027184958461558304014991401,
  2969248200993886122326073376391010279081180340945092655, 4501768587586934745304097508495421944673082229387231264, 393570017952095794188396636573493207957571173681768304657, 392606270067117183314319051672317644554526425519763886081,
  392420644834856916057102045983244727823918671214158614542, 4124571000835008003687652940378518540165800472977870858, 393665804678709329503239712446431477633545636146129797167, 4501768587274724312524668784513921888856005168569847821,
  393570020874764557672224512524545562416346761261428379651, 3160818821779622307883271846162133201344569208738615297, 393665803217207692172331601945888110089634068513084080162, 3262556964701329775856149012288819901325122222745583657,
  3933026686609040772808944464209787048716300134115704871, 3070990637565880590346063026987128210000356771476733994, 394138765607983071832395031778529490274770557210179272737, 393474235519202220091741280299447741466403336594095935502,
  393665782756184769539618054938280964474872366381419397154, 393186891143765926514607360904047518771381760081902829609, 4501768496800599000376152045404177440928872420400041984, 4501768587609235490502628131637032742341121174699446289,
  392606270067115802788725299406132050229735788135331008530, 392606270067117183314319051672317644555672046112544325675, 4118643150060188369397556847851211905023800067461287951, 4124594384861205298134344204256245257011415293289955375,
  4501768496800599000376152045404252409644378979801628719, 4501768587274724312524668784513996986693917701168631811, 1395178998310263425997334986008718262341635
]

private theorem localCoverage133 :
    indexedCliqueCoverage localPlan133 localIndex133 17901567363639 34976328084023 localTags133 = true := by decide +kernel

theorem localCovered133 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567363639 x) (upper : packedSubset x 34976328084023)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan133 localIndex133 localIndexSound133
    localCoverage133 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows133 kept (equal rfl ▸ correct) noClique

private def localKeys134 : List Nat := [17901567363599]

private def localRows134 : List LiftReceipt := [liftRows74[14]'(by decide)]

private theorem alignedRows134 :
    localRows134.map (fun row => row.record.core) = localKeys134 := by rfl

private def localPlan134 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[50]'(by decide), batch1[8]'(by decide), batch1[14]'(by decide), batch1[28]'(by decide), batch3[23]'(by decide),
  batch5[62]'(by decide), batch6[10]'(by decide), batch6[25]'(by decide), batch7[50]'(by decide), batch8[47]'(by decide), batch9[49]'(by decide),
  batch16[36]'(by decide), batch20[15]'(by decide), batch21[48]'(by decide), batch34[6]'(by decide), batch37[4]'(by decide)
]
  ears := #[]
  accepted := localKeys134.contains
  exactCore := true

private def localIndex134 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17905853942287, 3, [3, 7, 9], 24⟩, ⟨18451314788879, 3, [1, 4, 8], 24⟩, ⟨19001070602767, 3, [2, 3, 8], 21⟩, ⟨26697651997199, 3, [6, 7, 8], 15⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩,
  ⟨17901567363615, 3, [1, 4, 9], 30⟩, ⟨17901567371791, 2, [0, 1, 3, 4, 6], 28⟩, ⟨17901567625743, 3, [1, 4, 9], 28⟩, ⟨17901584140815, 2, [1, 4, 6, 8, 9], 25⟩, ⟨17901600918031, 3, [6, 8, 9], 28⟩, ⟨17901634472463, 3, [4, 6, 8, 9], 25⟩,
  ⟨17903714847247, 2, [0, 1, 4, 6, 9], 22⟩, ⟨17910157298191, 3, [4, 8, 9], 20⟩, ⟨17918747230735, 3, [1, 7, 8, 9], 19⟩, ⟨20100590619151, 3, [6, 8, 9], 20⟩, ⟨22299613874703, 3, [4, 8, 9], 26⟩
]

private theorem localIndexSound134 : checkSeedIndex localPlan134 localIndex134 = true :=
  index_of_summary_map localPlan134 (by decide +kernel)

private def localTags134 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 393665781385047136021897677052676690001520187136394395687, 5995171061579896812891740513814282271492754550886413
]

private theorem localCoverage134 :
    indexedCliqueCoverage localPlan134 localIndex134 17901567363599 34976328084031 localTags134 = true := by decide +kernel

theorem localCovered134 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567363599 x) (upper : packedSubset x 34976328084031)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan134 localIndex134 localIndexSound134
    localCoverage134 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows134 kept (equal rfl ▸ correct) noClique

private def localKeys135 : List Nat := [17901567363863, 17901600918295, 17905862331159, 17910157298455]

private def localRows135 : List LiftReceipt := [liftRows74[15]'(by decide), liftRows74[18]'(by decide), liftRows74[17]'(by decide), liftRows74[16]'(by decide)]

private theorem alignedRows135 :
    localRows135.map (fun row => row.record.core) = localKeys135 := by rfl

private def localPlan135 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide), batch3[22]'(by decide),
  batch3[25]'(by decide), batch6[2]'(by decide), batch6[55]'(by decide), batch8[63]'(by decide), batch10[1]'(by decide), batch15[20]'(by decide),
  batch15[28]'(by decide), batch17[58]'(by decide), batch18[38]'(by decide), batch21[12]'(by decide), batch21[44]'(by decide), batch22[22]'(by decide),
  batch28[18]'(by decide), batch32[26]'(by decide), batch34[5]'(by decide), batch37[46]'(by decide), batch39[34]'(by decide), batch44[2]'(by decide),
  batch44[3]'(by decide), batch45[0]'(by decide), batch47[62]'(by decide), batch60[7]'(by decide), batch60[32]'(by decide), batch62[36]'(by decide),
  batch75[44]'(by decide), batch81[41]'(by decide), batch85[17]'(by decide), batch89[38]'(by decide), batch98[0]'(by decide)
]
  ears := #[]
  accepted := localKeys135.contains
  exactCore := true

private def localIndex135 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901567363855, 3, [1, 3, 6, 9], 30⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩,
  ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩,
  ⟨18451323177495, 3, [6, 8, 9], 25⟩, ⟨19005365570071, 3, [0, 3, 9], 23⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨17901567363615, 3, [1, 4, 8, 9], 46⟩,
  ⟨17901567363895, 3, [0, 3, 6, 9], 24⟩, ⟨17901567626007, 3, [0, 4, 5, 9], 20⟩, ⟨17901634472727, 3, [0, 6, 8, 9], 26⟩, ⟨17910149171991, 3, [0, 4, 7, 9], 36⟩, ⟨17910182464279, 3, [0, 3, 6, 9], 22⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩,
  ⟨19001078991639, 3, [0, 3, 9], 25⟩, ⟨22299613874967, 3, [0, 3, 8, 9], 17⟩, ⟨26697651997463, 3, [0, 8, 9], 15⟩, ⟨17901567626023, 3, [0, 3, 4, 9], 32⟩, ⟨26701946962455, 3, [0, 2, 5, 8], 22⟩
]

private theorem localIndexSound135 : checkSeedIndex localPlan135 localIndex135 = true :=
  index_of_summary_map localPlan135 (by decide +kernel)

private def localTags135 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395198303233566923465760638691465427720849551689668231201, 394240509596395643266101210352392203729476224645888544786, 395575480177543462451794596771235774271853180947929370654,
  3160818821779622329156435648341954926215832442447859733, 394048946192688571614692697510464808908663595611609038882, 2969248110027757063384220981167193288867415292429209601, 3065036388863748167774143782522027248101141998599208992,
  392899542383557112321677745065538892174943849944155553825, 394617647080098354540935095576632813603087292012644077572, 1401644373341677967516559286980106394406923
]

private theorem localCoverage135 :
    indexedCliqueCoverage localPlan135 localIndex135 17901567363847 34976328084287 localTags135 = true := by decide +kernel

theorem localCovered135 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567363847 x) (upper : packedSubset x 34976328084287)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan135 localIndex135 localIndexSound135
    localCoverage135 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows135 kept (equal rfl ▸ correct) noClique

private def localKeys136 : List Nat := [17901567363735, 17901600918167, 17901634472599, 22299613874839]

private def localRows136 : List LiftReceipt := [liftRows74[19]'(by decide), liftRows74[22]'(by decide), liftRows74[21]'(by decide), liftRows74[20]'(by decide)]

private theorem alignedRows136 :
    localRows136.map (fun row => row.record.core) = localKeys136 := by rfl

private def localPlan136 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[0]'(by decide), batch1[24]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide), batch3[25]'(by decide), batch6[1]'(by decide),
  batch6[24]'(by decide), batch6[29]'(by decide), batch6[50]'(by decide), batch6[53]'(by decide), batch10[1]'(by decide), batch15[22]'(by decide),
  batch15[26]'(by decide), batch18[16]'(by decide), batch20[41]'(by decide), batch21[61]'(by decide), batch27[32]'(by decide), batch31[2]'(by decide),
  batch34[4]'(by decide), batch39[34]'(by decide), batch44[0]'(by decide), batch44[5]'(by decide), batch46[59]'(by decide), batch47[36]'(by decide),
  batch60[21]'(by decide), batch62[37]'(by decide), batch81[62]'(by decide), batch85[48]'(by decide)
]
  ears := #[]
  accepted := localKeys136.contains
  exactCore := true

private def localIndex136 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩,
  ⟨17901567623831, 3, [3, 4, 5, 9], 29⟩, ⟨17901567887895, 3, [3, 5, 6, 9], 29⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575752343, 3, [3, 6, 8], 26⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩,
  ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩, ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩, ⟨17918805951127, 2, [3, 4, 5, 6, 7], 19⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩,
  ⟨20100590617239, 3, [0, 6, 8, 9], 20⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨17901567363767, 3, [0, 3, 6, 9], 47⟩, ⟨17901567363991, 3, [0, 3, 4, 5], 23⟩, ⟨17901592529815, 3, [0, 3, 5, 6], 27⟩, ⟨17901626084247, 2, [0, 3, 4, 5, 6], 24⟩,
  ⟨17910157298327, 3, [0, 3, 6, 9], 24⟩, ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨22299647427223, 3, [0, 3, 5, 8], 32⟩, ⟨26697660385943, 3, [0, 2, 8, 9], 16⟩
]

private theorem localIndexSound136 : checkSeedIndex localPlan136 localIndex136 = true :=
  index_of_summary_map localPlan136 (by decide +kernel)

private def localTags136 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501768587809942197289403739910779127399565844447035424, 3256601254607680160244423692277090409035540752504066075, 393761582817686388161734575449627848213051340077547388967,
  4022860717232131899340382847367440085295868262285643790, 393282672115070047630780805058515928631055854296024154155, 1724076483106929646393377962400428616220711074136526857, 392612193623816618201587718078684649963050021948969451539,
  17613930631170
]

private theorem localCoverage136 :
    indexedCliqueCoverage localPlan136 localIndex136 17901567363719 34976328084415 localTags136 = true := by decide +kernel

theorem localCovered136 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567363719 x) (upper : packedSubset x 34976328084415)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan136 localIndex136 localIndexSound136
    localCoverage136 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows136 kept (equal rfl ▸ correct) noClique

private def localKeys137 : List Nat := []

private def localRows137 : List LiftReceipt := []

private theorem alignedRows137 :
    localRows137.map (fun row => row.record.core) = localKeys137 := by rfl

private def localPlan137 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[34]'(by decide), batch1[53]'(by decide), batch2[59]'(by decide), batch3[24]'(by decide), batch3[25]'(by decide), batch5[63]'(by decide),
  batch6[0]'(by decide), batch6[1]'(by decide), batch6[49]'(by decide), batch6[55]'(by decide), batch7[61]'(by decide), batch8[61]'(by decide),
  batch43[63]'(by decide), batch44[1]'(by decide), batch44[4]'(by decide)
]
  ears := #[]
  accepted := localKeys137.contains
  exactCore := true

private def localIndex137 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975071, 2, [0, 1, 4, 5, 6], 30⟩, ⟨17901558983255, 2, [0, 1, 2, 4, 9], 28⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901559499351, 3, [0, 3, 5], 27⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901567363663, 2, [1, 3, 4, 8, 9], 30⟩,
  ⟨17901567363671, 3, [0, 3, 8, 9], 24⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨17901575750231, 3, [3, 5, 8], 26⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901592529495, 3, [0, 3, 5, 6], 26⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩,
  ⟨17901567363703, 3, [0, 3, 8, 9], 41⟩, ⟨17901567363799, 3, [0, 3, 8, 9], 33⟩, ⟨17901567363919, 3, [1, 4, 8, 9], 42⟩
]

private theorem localIndexSound137 : checkSeedIndex localPlan137 localIndex137 = true :=
  index_of_summary_map localPlan137 (by decide +kernel)

private def localTags137 : Array Nat :=
  #[
  392893580827568413684417343004434782960390199827176620039, 4405930526064275844856030289897743911347723725053628426, 392707981902673520656952138520592443842426927253105213445, 103858117606264162863319899424989191989446624481282
]

private theorem localCoverage137 :
    indexedCliqueCoverage localPlan137 localIndex137 17901567363655 34976328084479 localTags137 = true := by decide +kernel

theorem localCovered137 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567363655 x) (upper : packedSubset x 34976328084479)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan137 localIndex137 localIndexSound137
    localCoverage137 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows137 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys138 : List Nat := []

private def localRows138 : List LiftReceipt := []

private theorem alignedRows138 :
    localRows138.map (fun row => row.record.core) = localKeys138 := by rfl

private def localPlan138 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys138.contains
  exactCore := true

private def localIndex138 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound138 : checkSeedIndex localPlan138 localIndex138 = true :=
  index_of_summary_map localPlan138 (by decide +kernel)

private def localTags138 : Array Nat :=
  #[
  46
]

private theorem localCoverage138 :
    indexedCliqueCoverage localPlan138 localIndex138 17901567367687 34976328088103 localTags138 = true := by decide +kernel

theorem localCovered138 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567367687 x) (upper : packedSubset x 34976328088103)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan138 localIndex138 localIndexSound138
    localCoverage138 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows138 kept (equal rfl ▸ correct) noClique

private def localKeys139 : List Nat := [17901567367703, 17901567629847, 17901600922135, 17901601184279, 17901634476567, 17903714851351, 17903715113495, 17903748405783, 17903748667927, 17910157302295, 17910157564439, 17910190856727, 17910191118871, 17912304785943, 17912305048087, 17912338340375, 17912338602519, 19001078995479, 19001079257623, 19001112549911, 19001112812055, 19003226479127, 19003226741271, 19003260033559, 19003260295703, 19009668930071, 19009669192215, 19009702484503, 19009702746647, 19011816413719, 19011816675863, 19011849968151, 19011850230295, 22299613878807, 22299614140951, 22299647433239, 22299647695383, 22301761362455, 22301761624599, 22301794916887, 22301795179031, 22308203813399, 22308204075543, 22308237367831, 22308237629975, 22310351297047, 22310351559191, 22310384851479, 22310385113623, 23399125506583, 23399125768727, 23399159061015, 23399159323159, 23401272990231, 23401273252375, 23401306544663, 23401306806807, 23407715441175, 23407715703319, 23407748995607, 23407749257751, 23409862924823, 23409863186967, 23409896479255, 23409896741399]

private def localRows139 : List LiftReceipt := [liftRows74[23]'(by decide), liftRows75[24]'(by decide), liftRows75[8]'(by decide), liftRows76[8]'(by decide), liftRows75[7]'(by decide), liftRows74[31]'(by decide), liftRows76[0]'(by decide), liftRows75[16]'(by decide), liftRows76[16]'(by decide), liftRows74[27]'(by decide), liftRows75[28]'(by decide), liftRows75[12]'(by decide), liftRows76[12]'(by decide), liftRows75[3]'(by decide), liftRows76[4]'(by decide), liftRows75[20]'(by decide), liftRows76[20]'(by decide), liftRows74[25]'(by decide), liftRows75[26]'(by decide), liftRows75[10]'(by decide), liftRows76[10]'(by decide), liftRows75[1]'(by decide), liftRows76[2]'(by decide), liftRows75[18]'(by decide), liftRows76[18]'(by decide), liftRows74[29]'(by decide), liftRows75[30]'(by decide), liftRows75[14]'(by decide), liftRows76[14]'(by decide), liftRows75[5]'(by decide), liftRows76[6]'(by decide), liftRows75[22]'(by decide), liftRows76[22]'(by decide), liftRows74[24]'(by decide), liftRows75[25]'(by decide), liftRows75[9]'(by decide), liftRows76[9]'(by decide), liftRows75[0]'(by decide), liftRows76[1]'(by decide), liftRows75[17]'(by decide), liftRows76[17]'(by decide), liftRows74[28]'(by decide), liftRows75[29]'(by decide), liftRows75[13]'(by decide), liftRows76[13]'(by decide), liftRows75[4]'(by decide), liftRows76[5]'(by decide), liftRows75[21]'(by decide), liftRows76[21]'(by decide), liftRows74[26]'(by decide), liftRows75[27]'(by decide), liftRows75[11]'(by decide), liftRows76[11]'(by decide), liftRows75[2]'(by decide), liftRows76[3]'(by decide), liftRows75[19]'(by decide), liftRows76[19]'(by decide), liftRows74[30]'(by decide), liftRows75[31]'(by decide), liftRows75[15]'(by decide), liftRows76[15]'(by decide), liftRows75[6]'(by decide), liftRows76[7]'(by decide), liftRows75[23]'(by decide), liftRows76[23]'(by decide)]

private theorem alignedRows139 :
    localRows139.map (fun row => row.record.core) = localKeys139 := by rfl

private def localPlan139 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch3[31]'(by decide),
  batch6[59]'(by decide), batch10[1]'(by decide), batch17[1]'(by decide), batch17[44]'(by decide), batch20[41]'(by decide), batch21[45]'(by decide),
  batch22[17]'(by decide), batch27[37]'(by decide), batch31[31]'(by decide), batch33[52]'(by decide), batch34[7]'(by decide), batch35[4]'(by decide),
  batch39[34]'(by decide), batch44[20]'(by decide), batch62[37]'(by decide), batch85[50]'(by decide), batch85[57]'(by decide), batch86[17]'(by decide),
  batch87[54]'(by decide), batch88[41]'(by decide)
]
  ears := #[]
  accepted := localKeys139.contains
  exactCore := true

private def localIndex139 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17903773567511, 3, [0, 4, 6, 9], 33⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩,
  ⟨17920886327831, 3, [0, 4, 7, 9], 31⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨19001137713687, 3, [0, 6, 8], 24⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨20102729714199, 2, [0, 1, 4, 6, 7], 16⟩,
  ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨17901567375895, 3, [0, 4, 6, 9], 30⟩, ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨26697660389911, 3, [0, 6, 8], 15⟩, ⟨26697660647959, 3, [4, 8, 9], 19⟩, ⟨26697719110167, 3, [0, 4, 6, 8], 21⟩,
  ⟨27797163624983, 3, [0, 3, 8], 26⟩, ⟨31095698512407, 3, [6, 7, 8], 16⟩
]

private theorem localIndexSound139 : checkSeedIndex localPlan139 localIndex139 = true :=
  index_of_summary_map localPlan139 (by decide +kernel)

private def localTags139 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061574020390615715791878443526581487275737129, 3927078284404074089374981442113927303762607138514927663, 4501768496800599021519506598941682193047492045312819242,
  3735507572652208844849646550034628693771591095581085700, 4022860808042147894234279946221825697765811325179068456, 3831295851488201289158503496509011482651347144544288811, 4118643150061574020281577481762646731286047737590186025,
  3160818821781010340858414079544305643571622721477673007, 393570017952052571203031451902599965344928746670033141794, 3927078284404074068174510350563953651092643745414909972, 4501768496800599021519507708135957392752159004602073130,
  4022860717232131899340704835548763904445908641521537042, 392702051038419920842373018717316150630216222683633221675, 3831295851486814617344305825399038027725478621755670571, 4118643150061574020354269637782134318085474686199267369,
  3927078284404074089276327801801765468140063266002042927, 4501768496800599021519506598941682193047492045312819242, 1825832164471990056406886350369908634146475363101511684, 4118643150060188369397556847851211903877053527262560280,
  4124600230867754621746017018996785121750084841033302063, 4501768496800599000376152045404252594111819716897407023, 4501768587297025057723199407655532704966847537651322884, 4022860717232131899340382847367515238479923939250212868,
  394426108521894045808026159043653846612276029923395567659, 4118643150060188369397556852776450901511076778844553259, 4124573923838282665493489352669795896614337707474419759, 3256601254607680139049466885753677198388185117480976431,
  3933028148445189281689823203440093253054109115797209127, 3735507663283824662919189281135480130259220383622955050, 4022860808019847489318116244019962368687385024616005672, 3160818912634243557418429845953392161011178955714002987,
  393761585650013447556887109135628371957521789860482318370, 3262540888183319476201223395835588676404727016636153897, 3933028148132978848910393370264317997536305745098178599, 392324858017256342416187563444695465290054111394395783210,
  17674059190278
]

private theorem localCoverage139 :
    indexedCliqueCoverage localPlan139 localIndex139 17901567367703 34976328088087 localTags139 = true := by decide +kernel

theorem localCovered139 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567367703 x) (upper : packedSubset x 34976328088087)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan139 localIndex139 localIndexSound139
    localCoverage139 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows139 kept (equal rfl ▸ correct) noClique

private def localKeys140 : List Nat := [17901567367735, 17901567629879, 17901600922167, 17901601184311, 17903714851383, 17903715113527, 17903748405815, 17903748667959, 17910157302327, 17910157564471, 17910190856759, 17910191118903, 17912304785975, 17912305048119, 17912338340407, 17912338602551, 19001078995511, 19001079257655, 19001112549943, 19001112812087, 19003226479159, 19003226741303, 19003260033591, 19003260295735, 19009668930103, 19009669192247, 19009702484535, 19009702746679, 19011816413751, 19011816675895, 19011849968183, 19011850230327, 22299613878839, 22299614140983, 22299647433271, 22299647695415, 22301761362487, 22301761624631, 22301794916919, 22301795179063, 22308203813431, 22308204075575, 22308237367863, 22308237630007, 22310351297079, 22310351559223, 22310384851511, 22310385113655, 23399125506615, 23399125768759, 23399159061047, 23399159323191, 23401272990263, 23401273252407, 23401306544695, 23401306806839, 23407715441207, 23407715703351, 23407748995639, 23407749257783, 23409862924855, 23409863186999, 23409896479287, 23409896741431]

private def localRows140 : List LiftReceipt := [liftRows76[24]'(by decide), liftRows77[24]'(by decide), liftRows77[8]'(by decide), liftRows78[8]'(by decide), liftRows77[0]'(by decide), liftRows78[0]'(by decide), liftRows77[16]'(by decide), liftRows78[16]'(by decide), liftRows76[28]'(by decide), liftRows77[28]'(by decide), liftRows77[12]'(by decide), liftRows78[12]'(by decide), liftRows77[4]'(by decide), liftRows78[4]'(by decide), liftRows77[20]'(by decide), liftRows78[20]'(by decide), liftRows76[26]'(by decide), liftRows77[26]'(by decide), liftRows77[10]'(by decide), liftRows78[10]'(by decide), liftRows77[2]'(by decide), liftRows78[2]'(by decide), liftRows77[18]'(by decide), liftRows78[18]'(by decide), liftRows76[30]'(by decide), liftRows77[30]'(by decide), liftRows77[14]'(by decide), liftRows78[14]'(by decide), liftRows77[6]'(by decide), liftRows78[6]'(by decide), liftRows77[22]'(by decide), liftRows78[22]'(by decide), liftRows76[25]'(by decide), liftRows77[25]'(by decide), liftRows77[9]'(by decide), liftRows78[9]'(by decide), liftRows77[1]'(by decide), liftRows78[1]'(by decide), liftRows77[17]'(by decide), liftRows78[17]'(by decide), liftRows76[29]'(by decide), liftRows77[29]'(by decide), liftRows77[13]'(by decide), liftRows78[13]'(by decide), liftRows77[5]'(by decide), liftRows78[5]'(by decide), liftRows77[21]'(by decide), liftRows78[21]'(by decide), liftRows76[27]'(by decide), liftRows77[27]'(by decide), liftRows77[11]'(by decide), liftRows78[11]'(by decide), liftRows77[3]'(by decide), liftRows78[3]'(by decide), liftRows77[19]'(by decide), liftRows78[19]'(by decide), liftRows76[31]'(by decide), liftRows77[31]'(by decide), liftRows77[15]'(by decide), liftRows78[15]'(by decide), liftRows77[7]'(by decide), liftRows78[7]'(by decide), liftRows77[23]'(by decide), liftRows78[23]'(by decide)]

private theorem alignedRows140 :
    localRows140.map (fun row => row.record.core) = localKeys140 := by rfl

private def localPlan140 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide), batch3[22]'(by decide),
  batch6[59]'(by decide), batch8[63]'(by decide), batch10[2]'(by decide), batch17[44]'(by decide), batch21[25]'(by decide), batch27[31]'(by decide),
  batch33[52]'(by decide), batch34[7]'(by decide), batch35[4]'(by decide), batch36[27]'(by decide), batch38[61]'(by decide)
]
  ears := #[]
  accepted := localKeys140.contains
  exactCore := true

private def localIndex140 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩,
  ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨20102729714199, 2, [0, 1, 4, 6, 7], 16⟩, ⟨21200102244887, 3, [6, 8, 9], 27⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩
]

private theorem localIndexSound140 : checkSeedIndex localPlan140 localIndex140 = true :=
  index_of_summary_map localPlan140 (by decide +kernel)

private def localTags140 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061572999496784281249674512512264356460363817, 3927078284404074089323058315068627073915830510933770287, 4501768496800599021503929629137915195897281487804497962,
  3735507572652208844849645757750585644148472205686804483, 4022860807975250082309458048996034640998148224473169960, 3831295851488200608583384823220855951295141530154500139, 4118643150061572999429284422088721513533694945956331561,
  2969248200971584696552424159199152950273580936156348463, 4501768587564634000105566885353886226400433867881250848, 393378454547941319259801863665903352642526177319006834704, 392606270067117183314319051672317644554526425519763886081,
  392420641911875942140494740199016598109625280263799509005, 4124591461857930636328507791966176568128075656033472521, 393665801755706054841423491445344742545722535837311172655, 4501768587274724312524668784513921888856005168569847819,
  393378456009153046903123882738782108335828379559290343427, 3160818821779622307883271846162133201344287733761773569, 393474239813097818734128698066950953897770175970549366818, 3262554041653452943072940626183551604132235761634902057,
  3933023763605766111003108056840121616150260822250618919, 3070990637521278419373883345110060191448784192269910058, 393851422694070722435405978604077295790086547669524807713, 393282670653546106811396488504579780930117762727767773196,
  393474220813576533432323261559887175826920023991146446882, 393186888220718049341557362487579391512146601751721148457, 4501768496800599000376152045404177440928872420400041984, 4501768587564634000105566885353961268901773354314960912,
  392606270067115802788725299406132050229735788126740942864, 392606270067117183314319051672317644555671483162590904363, 4118643150060188369397556847851211905023800067461156876, 4124591461857930636328507796884161935912658575656222767,
  4501768496800599000376152045404252409643816016963174447, 4501768587274724312524668784513996931353685480039976963, 1395178998310263425997334986008709672210435
]

private theorem localCoverage140 :
    indexedCliqueCoverage localPlan140 localIndex140 17901567367735 34976328088119 localTags140 = true := by decide +kernel

theorem localCovered140 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567367735 x) (upper : packedSubset x 34976328088119)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan140 localIndex140 localIndexSound140
    localCoverage140 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows140 kept (equal rfl ▸ correct) noClique

private def localKeys141 : List Nat := []

private def localRows141 : List LiftReceipt := []

private theorem alignedRows141 :
    localRows141.map (fun row => row.record.core) = localKeys141 := by rfl

private def localPlan141 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch3[4]'(by decide), batch3[23]'(by decide), batch6[5]'(by decide), batch6[10]'(by decide), batch6[58]'(by decide),
  batch44[2]'(by decide)
]
  ears := #[]
  accepted := localKeys141.contains
  exactCore := true

private def localIndex141 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901559241231, 3, [1, 4, 9], 28⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901567367695, 3, [1, 4, 8, 9], 25⟩, ⟨17901567371791, 2, [0, 1, 3, 4, 6], 28⟩, ⟨17901575756303, 3, [4, 6, 8], 30⟩,
  ⟨17901567363615, 3, [1, 4, 8, 9], 46⟩
]

private theorem localIndexSound141 : checkSeedIndex localPlan141 localIndex141 = true :=
  index_of_summary_map localPlan141 (by decide +kernel)

private def localTags141 : Array Nat :=
  #[
  392324850709748152018515013248106887083246713567434833924, 4102
]

private theorem localCoverage141 :
    indexedCliqueCoverage localPlan141 localIndex141 17901567367695 34976328088127 localTags141 = true := by decide +kernel

theorem localCovered141 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567367695 x) (upper : packedSubset x 34976328088127)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan141 localIndex141 localIndexSound141
    localCoverage141 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows141 kept (equal rfl ▸ correct) noClique

private def localKeys142 : List Nat := [17901567367959, 17910157302551]

private def localRows142 : List LiftReceipt := [liftRows78[24]'(by decide), liftRows78[25]'(by decide)]

private theorem alignedRows142 :
    localRows142.map (fun row => row.record.core) = localKeys142 := by rfl

private def localPlan142 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[0]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide), batch3[22]'(by decide), batch3[25]'(by decide),
  batch6[55]'(by decide), batch10[2]'(by decide), batch15[20]'(by decide), batch15[28]'(by decide), batch17[43]'(by decide), batch27[37]'(by decide),
  batch34[5]'(by decide), batch44[3]'(by decide), batch44[15]'(by decide), batch45[2]'(by decide), batch47[2]'(by decide), batch47[43]'(by decide),
  batch60[32]'(by decide), batch62[8]'(by decide), batch75[44]'(by decide), batch80[62]'(by decide), batch97[54]'(by decide)
]
  ears := #[]
  accepted := localKeys142.contains
  exactCore := true

private def localIndex142 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩,
  ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩,
  ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨17901567363895, 3, [0, 3, 6, 9], 24⟩, ⟨17901567367951, 3, [1, 4, 8, 9], 33⟩, ⟨17901567628055, 3, [0, 4, 5, 9], 32⟩, ⟨17901592533783, 3, [0, 3, 8, 9], 18⟩, ⟨17901626088215, 3, [0, 3, 4, 9], 31⟩,
  ⟨17910182464279, 3, [0, 3, 6, 9], 22⟩, ⟨17918738848535, 3, [0, 3, 7, 9], 37⟩, ⟨19001078991639, 3, [0, 3, 9], 25⟩, ⟨22299605490455, 3, [0, 3, 7, 8], 17⟩, ⟨26697660389911, 3, [0, 6, 8, 9], 30⟩
]

private theorem localIndexSound142 : checkSeedIndex localPlan142 localIndex142 = true :=
  index_of_summary_map localPlan142 (by decide +kernel)

private def localTags142 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394240481828289633427254350729217830934351124558101217313, 394330321794990601167032132569590749035327472651012870155, 3160818821779622329109704738924609342559489875856068609,
  392324871080163146228992367566725295100790516439503536162, 2394559359065967566777465155308932702498511447241854986, 392995323355084238146423496408280569503730178832019161114, 75817271645057696665606
]

private theorem localCoverage142 :
    indexedCliqueCoverage localPlan142 localIndex142 17901567367943 34976328088383 localTags142 = true := by decide +kernel

theorem localCovered142 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567367943 x) (upper : packedSubset x 34976328088383)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan142 localIndex142 localIndexSound142
    localCoverage142 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows142 kept (equal rfl ▸ correct) noClique

private def localKeys143 : List Nat := []

private def localRows143 : List LiftReceipt := []

private theorem alignedRows143 :
    localRows143.map (fun row => row.record.core) = localKeys143 := by rfl

private def localPlan143 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch3[2]'(by decide), batch3[30]'(by decide), batch6[1]'(by decide), batch6[57]'(by decide), batch44[0]'(by decide), batch44[14]'(by decide),
  batch44[19]'(by decide), batch47[1]'(by decide), batch47[42]'(by decide)
]
  ears := #[]
  accepted := localKeys143.contains
  exactCore := true

private def localIndex143 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901567363767, 3, [0, 3, 6, 9], 47⟩, ⟨17901567367831, 3, [0, 3, 6, 9], 24⟩,
  ⟨17901567373975, 2, [0, 3, 4, 6, 9], 29⟩, ⟨17901592533655, 3, [0, 3, 8, 9], 32⟩, ⟨17901626088087, 3, [0, 3, 4, 6], 30⟩
]

private theorem localIndexSound143 : checkSeedIndex localPlan143 localIndex143 = true :=
  index_of_summary_map localPlan143 (by decide +kernel)

private def localTags143 : Array Nat :=
  #[
  392797801317788235408288422439765592437045184236991217672, 34730079783302424394640788220901589454856
]

private theorem localCoverage143 :
    indexedCliqueCoverage localPlan143 localIndex143 17901567367815 34976328088511 localTags143 = true := by decide +kernel

theorem localCovered143 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567367815 x) (upper : packedSubset x 34976328088511)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan143 localIndex143 localIndexSound143
    localCoverage143 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows143 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys144 : List Nat := []

private def localRows144 : List LiftReceipt := []

private theorem alignedRows144 :
    localRows144.map (fun row => row.record.core) = localKeys144 := by rfl

private def localPlan144 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[1]'(by decide), batch41[5]'(by decide), batch44[1]'(by decide), batch44[11]'(by decide), batch44[13]'(by decide)
]
  ears := #[]
  accepted := localKeys144.contains
  exactCore := true

private def localIndex144 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨17901558979407, 3, [1, 4, 5, 6], 37⟩, ⟨17901567363799, 3, [0, 3, 8, 9], 33⟩, ⟨17901567365719, 3, [0, 3, 8, 9], 36⟩, ⟨17901567367759, 3, [1, 4, 8, 9], 34⟩
]

private theorem localIndexSound144 : checkSeedIndex localPlan144 localIndex144 = true :=
  index_of_summary_map localPlan144 (by decide +kernel)

private def localTags144 : Array Nat :=
  #[
  392420630129208920804723730623067147018332653807716532231, 8086224412206874117568930709512
]

private theorem localCoverage144 :
    indexedCliqueCoverage localPlan144 localIndex144 17901567367751 34976328088575 localTags144 = true := by decide +kernel

theorem localCovered144 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567367751 x) (upper : packedSubset x 34976328088575)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan144 localIndex144 localIndexSound144
    localCoverage144 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows144 kept (equal rfl ▸ correct) noClique

private def localKeys145 : List Nat := []

private def localRows145 : List LiftReceipt := []

private theorem alignedRows145 :
    localRows145.map (fun row => row.record.core) = localKeys145 := by rfl

private def localPlan145 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[40]'(by decide), batch3[0]'(by decide), batch6[1]'(by decide), batch6[3]'(by decide), batch41[3]'(by decide), batch44[2]'(by decide),
  batch44[6]'(by decide), batch44[7]'(by decide), batch44[8]'(by decide), batch44[16]'(by decide)
]
  ears := #[]
  accepted := localKeys145.contains
  exactCore := true

private def localIndex145 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558974007, 3, [0, 3, 4, 6], 32⟩, ⟨17901559238167, 3, [1, 4, 9], 28⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨17901567364631, 3, [0, 4, 8, 9], 27⟩, ⟨17901558976407, 3, [0, 2, 4, 9], 37⟩, ⟨17901567363615, 3, [1, 4, 8, 9], 46⟩,
  ⟨17901567362711, 2, [0, 3, 4, 8, 9], 31⟩, ⟨17901567364879, 3, [1, 4, 8, 9], 35⟩, ⟨17901567362839, 3, [1, 3, 6, 9], 38⟩, ⟨17901567370775, 2, [0, 1, 3, 4, 6], 29⟩
]

private theorem localIndexSound145 : checkSeedIndex localPlan145 localIndex145 = true :=
  index_of_summary_map localPlan145 (by decide +kernel)

private def localTags145 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925163302923, 392995323264541815781122701850999853011539972304605876227, 676456124271679382675778198361376359382995759957999624, 373668642861
]

private theorem localCoverage145 :
    indexedCliqueCoverage localPlan145 localIndex145 17901567362567 34976328089599 localTags145 = true := by decide +kernel

theorem localCovered145 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567362567 x) (upper : packedSubset x 34976328089599)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan145 localIndex145 localIndexSound145
    localCoverage145 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows145 kept (equal rfl ▸ correct) noClique

private def localKeys146 : List Nat := [17901567492631, 17901567492663, 17901567500823, 17901567754775, 17901567754807, 17901568016919, 17901568016951, 17901568279063, 17901584269847, 17901584269879, 17901601047063, 17903714976279, 17903714976311, 17905862459927, 17905862459959, 22299614003735, 22299614003767, 22299614265879, 22299614265911, 22299614528023, 26697660514839, 26697661039127]

private def localRows146 : List LiftReceipt := [liftRows78[26]'(by decide), liftRows79[8]'(by decide), liftRows79[7]'(by decide), liftRows79[4]'(by decide), liftRows79[14]'(by decide), liftRows79[1]'(by decide), liftRows79[13]'(by decide), liftRows79[6]'(by decide), liftRows79[0]'(by decide), liftRows79[12]'(by decide), liftRows78[31]'(by decide), liftRows78[30]'(by decide), liftRows79[11]'(by decide), liftRows78[29]'(by decide), liftRows79[10]'(by decide), liftRows78[28]'(by decide), liftRows79[9]'(by decide), liftRows79[5]'(by decide), liftRows79[15]'(by decide), liftRows79[3]'(by decide), liftRows78[27]'(by decide), liftRows79[2]'(by decide)]

private theorem alignedRows146 :
    localRows146.map (fun row => row.record.core) = localKeys146 := by rfl

private def localPlan146 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[54]'(by decide), batch0[62]'(by decide), batch1[0]'(by decide),
  batch1[31]'(by decide), batch1[32]'(by decide), batch6[31]'(by decide), batch8[57]'(by decide), batch9[16]'(by decide), batch9[29]'(by decide),
  batch9[51]'(by decide), batch9[60]'(by decide), batch10[4]'(by decide), batch15[61]'(by decide), batch16[37]'(by decide), batch16[40]'(by decide),
  batch17[3]'(by decide), batch17[56]'(by decide), batch17[62]'(by decide), batch18[20]'(by decide), batch18[23]'(by decide), batch18[30]'(by decide),
  batch18[42]'(by decide), batch18[53]'(by decide), batch19[24]'(by decide), batch20[0]'(by decide), batch20[18]'(by decide), batch21[50]'(by decide),
  batch21[57]'(by decide), batch22[2]'(by decide), batch28[23]'(by decide), batch30[36]'(by decide), batch30[48]'(by decide), batch31[6]'(by decide),
  batch33[41]'(by decide), batch33[46]'(by decide), batch33[55]'(by decide), batch33[56]'(by decide), batch34[11]'(by decide), batch36[55]'(by decide),
  batch37[6]'(by decide), batch37[13]'(by decide), batch39[23]'(by decide), batch39[30]'(by decide), batch39[37]'(by decide), batch42[15]'(by decide),
  batch44[54]'(by decide), batch45[16]'(by decide), batch45[28]'(by decide), batch46[13]'(by decide), batch46[18]'(by decide), batch46[20]'(by decide),
  batch46[43]'(by decide), batch46[47]'(by decide), batch46[48]'(by decide), batch46[49]'(by decide), batch47[9]'(by decide), batch47[19]'(by decide),
  batch47[22]'(by decide), batch47[27]'(by decide), batch48[4]'(by decide), batch56[40]'(by decide), batch56[58]'(by decide), batch57[0]'(by decide),
  batch57[1]'(by decide), batch62[39]'(by decide), batch62[43]'(by decide), batch62[44]'(by decide), batch63[50]'(by decide), batch64[6]'(by decide),
  batch81[48]'(by decide), batch81[51]'(by decide), batch81[59]'(by decide), batch82[30]'(by decide), batch82[32]'(by decide), batch82[36]'(by decide),
  batch82[38]'(by decide), batch85[56]'(by decide), batch85[59]'(by decide), batch90[20]'(by decide), batch93[52]'(by decide)
]
  ears := #[]
  accepted := localKeys146.contains
  exactCore := true

private def localIndex146 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918747230743, 3, [0, 7, 8, 9], 19⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩,
  ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨17901567894039, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901609435671, 2, [0, 4, 5, 8, 9], 24⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17901626737175, 3, [0, 8, 9], 30⟩,
  ⟨17901634601495, 3, [4, 5, 6, 9], 17⟩, ⟨17901642990103, 2, [0, 4, 6, 8, 9], 23⟩, ⟨17901659767319, 3, [5, 6, 8, 9], 34⟩, ⟨17903706726935, 3, [0, 1, 4], 24⟩, ⟨17903714853399, 3, [0, 4, 9], 26⟩, ⟨17903715369495, 3, [0, 4, 5, 9], 33⟩,
  ⟨17903773696535, 3, [0, 8, 9], 26⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17905862853143, 3, [0, 3, 5, 9], 33⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17905870848535, 2, [0, 1, 5, 6, 9], 21⟩,
  ⟨17905887625751, 3, [0, 3, 5, 9], 29⟩, ⟨17905921180183, 2, [0, 6, 7, 8, 9], 21⟩, ⟨17908009812503, 3, [0, 7, 9], 23⟩, ⟨17910149177879, 3, [0, 4, 9], 24⟩, ⟨17910157427223, 3, [0, 7, 8, 9], 28⟩, ⟨17918755619383, 3, [0, 4, 7], 26⟩,
  ⟨17918755750423, 2, [0, 4, 5, 7, 9], 19⟩, ⟨17918806082071, 2, [0, 6, 7, 8, 9], 19⟩, ⟨18451323306519, 3, [0, 4, 5], 22⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19001079120407, 2, [0, 3, 5, 7, 8], 17⟩,
  ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20100582367767, 3, [0, 4, 8, 9], 17⟩, ⟨20100582621719, 3, [4, 7, 8], 18⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100590748183, 3, [6, 8, 9], 21⟩, ⟨22299605623319, 3, [4, 5, 7, 8], 16⟩,
  ⟨22299622261303, 3, [1, 4, 8], 21⟩, ⟨22299622392343, 2, [0, 4, 5, 8, 9], 15⟩, ⟨26697660383799, 3, [0, 1, 8, 9], 17⟩, ⟨26697668903447, 3, [0, 4, 8, 9], 15⟩, ⟨26697685680663, 3, [5, 8, 9], 18⟩, ⟨17901559374391, 2, [0, 1, 4, 5, 9], 28⟩,
  ⟨17901567500855, 3, [0, 1, 4, 9], 22⟩, ⟨17901567762967, 3, [0, 4, 5, 9], 21⟩, ⟨17901568148023, 3, [0, 4, 5, 9], 19⟩, ⟨17901576151575, 2, [0, 1, 4, 5, 9], 26⟩, ⟨17901576536631, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901576667671, 2, [0, 1, 4, 5, 9], 26⟩,
  ⟨17901584278039, 2, [0, 1, 4, 6, 9], 26⟩, ⟨17901584531991, 3, [1, 4, 5, 9], 24⟩, ⟨17901584663095, 2, [0, 1, 5, 6, 9], 26⟩, ⟨17901584794135, 2, [0, 4, 5, 8, 9], 26⟩, ⟨17901593182775, 3, [0, 3, 5, 9], 33⟩, ⟨17901601047095, 3, [0, 5, 8, 9], 20⟩,
  ⟨17901601309207, 3, [0, 5, 8, 9], 20⟩, ⟨17901601571351, 3, [0, 5, 8, 9], 29⟩, ⟨17901634609687, 3, [0, 6, 8, 9], 31⟩, ⟨17903715238423, 3, [0, 4, 5, 9], 20⟩, ⟨17903731753495, 3, [0, 4, 8, 9], 33⟩, ⟨17903740142135, 3, [0, 6, 7, 9], 33⟩,
  ⟨17903748530711, 3, [0, 7, 8, 9], 33⟩, ⟨17918747238935, 2, [4, 5, 6, 7, 9], 20⟩, ⟨17918747492887, 3, [0, 5, 7, 9], 23⟩, ⟨17918747755063, 3, [0, 5, 7, 9], 23⟩, ⟨17920894714391, 3, [0, 7, 8, 9], 31⟩, ⟨17923042198039, 3, [0, 7, 8, 9], 37⟩,
  ⟨22299614396983, 3, [0, 5, 8, 9], 19⟩, ⟨22299614659095, 3, [0, 5, 8, 9], 19⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩, ⟨22301753098807, 3, [0, 4, 5, 7], 23⟩, ⟨22301761487383, 3, [0, 5, 8, 9], 23⟩, ⟨22303900451383, 3, [0, 3, 5, 7], 39⟩,
  ⟨22303908839959, 3, [0, 5, 8, 9], 35⟩, ⟨26697660523031, 2, [4, 5, 6, 8, 9], 15⟩, ⟨26697660776983, 3, [4, 5, 8, 9], 21⟩, ⟨17901601309239, 3, [0, 5, 8, 9], 24⟩, ⟨17905854079511, 2, [0, 1, 3, 4, 7], 23⟩
]

private theorem localIndexSound146 : checkSeedIndex localPlan146 localIndex146 = true :=
  index_of_summary_map localPlan146 (by decide +kernel)

private def localTags146 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 396151202210118241704955627068221324813312536546476752930, 4501768496800599000376152045404177442080685501590802467, 3831295851486814617344307330818750956614402521248436231,
  394815191041233278982342756522794750633932699807282495529, 394719410069059431865952663307694056462149311444740472863, 4501768496800599000376152045404177440928872420400042002, 2490341883105481709969844867900386587392641343924342830,
  396443492307072960972249974649305476346732860957079371807, 2490341791984617432621691804884752313565810148721758248, 4118650457702180515966009813121184877653174290246271007, 393378460394060751154767484955371540333849430490663354415,
  3831295851486814617343983044943342565509482891378757693, 398837997681209961773925518766025031100773982128885596201, 2969248200837783968560742410191089327281680785817735196, 397586849882995524082250736448861738884343446955479859232,
  3927078284404074068174510350563953649944489787650543617, 393953150605988980174140920727855314032578519302016794666, 3256601254607680139049144342970379946981252846925451265, 398742216709928144124992113255407969100252543147722670119,
  2969248110027757063384221139679128720644996441881841692, 1724076574519079734404348093427938428543152974297366560, 4022860717232131899340382847367440085295850725666455571, 395389841700983515928210833153753741935687060604456992811,
  395773072367273480644332080920989318029565099123952128028, 4118643150060188369397556847851211905029148392667746337, 2969248201038492717041719702514615440674547859672399919, 2969248110029146117512487266157410502318128281986072608,
  395773021214716174062729943792020172959659411166313119776, 2969248110027757084599946262120849103364225450148630561, 395773065059765293989817489902565154448150000844289409056, 2394559359067374315583618160709167249507073110197669921,
  396533289890584642988268563663204717511614875319725391898, 3256601254609069873514009912257041911663846918370295851, 392420720834434822923577992904630572656074963423896469543, 395485689901383860512729877721312842517703212851529253116,
  2394559359065967588247617022882458490900664647074189344, 6055092807132418650490382113021933869751608920703002
]

private theorem localCoverage146 :
    indexedCliqueCoverage localPlan146 localIndex146 17901567492615 34976328213047 localTags146 = true := by decide +kernel

theorem localCovered146 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567492615 x) (upper : packedSubset x 34976328213047)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan146 localIndex146 localIndexSound146
    localCoverage146 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows146 kept (equal rfl ▸ correct) noClique

private def localKeys147 : List Nat := [17901567492639, 22299614003743, 26697660514847]

private def localRows147 : List LiftReceipt := [liftRows79[16]'(by decide), liftRows79[18]'(by decide), liftRows79[17]'(by decide)]

private theorem alignedRows147 :
    localRows147.map (fun row => row.record.core) = localKeys147 := by rfl

private def localPlan147 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch6[27]'(by decide), batch8[18]'(by decide), batch8[57]'(by decide), batch9[15]'(by decide),
  batch16[37]'(by decide), batch17[55]'(by decide), batch19[24]'(by decide), batch19[55]'(by decide), batch28[23]'(by decide), batch30[35]'(by decide),
  batch33[40]'(by decide), batch44[53]'(by decide), batch45[13]'(by decide), batch46[41]'(by decide), batch46[43]'(by decide), batch56[38]'(by decide),
  batch56[56]'(by decide), batch58[51]'(by decide), batch62[41]'(by decide), batch89[42]'(by decide), batch90[12]'(by decide), batch90[19]'(by decide),
  batch93[39]'(by decide)
]
  ears := #[]
  accepted := localKeys147.contains
  exactCore := true

private def localIndex147 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17901567885855, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901592658463, 3, [1, 5, 9], 25⟩, ⟨17901609435671, 2, [0, 4, 5, 8, 9], 24⟩, ⟨17901626212895, 2, [0, 1, 6, 8, 9], 23⟩,
  ⟨17903714853399, 3, [0, 4, 9], 26⟩, ⟨17905854202399, 2, [0, 1, 4, 5, 7], 21⟩, ⟨17908009812503, 3, [0, 7, 9], 23⟩, ⟨17910149038623, 3, [0, 1, 9], 24⟩, ⟨18451323306519, 3, [0, 4, 5], 22⟩, ⟨19001070731807, 3, [1, 5, 9], 19⟩,
  ⟨20100582359583, 3, [1, 4, 8], 21⟩, ⟨17901567500831, 3, [0, 1, 4, 9], 22⟩, ⟨17901567754783, 3, [1, 4, 5, 9], 21⟩, ⟨17901584269855, 3, [1, 4, 8, 9], 23⟩, ⟨17901584278039, 2, [0, 1, 4, 6, 9], 26⟩, ⟨17903714976287, 3, [1, 4, 9], 21⟩,
  ⟨17903731622431, 3, [1, 4, 8, 9], 32⟩, ⟨17905862459935, 3, [1, 5, 9], 30⟩, ⟨17918747230751, 2, [0, 1, 7, 8, 9], 20⟩, ⟨17901567762975, 2, [0, 1, 4, 5, 9], 29⟩, ⟨17901584531999, 3, [1, 4, 8, 9], 32⟩, ⟨17901601047071, 3, [1, 8, 9], 26⟩,
  ⟨17903715238431, 3, [1, 4, 5, 9], 36⟩
]

private theorem localIndexSound147 : checkSeedIndex localPlan147 localIndex147 = true :=
  index_of_summary_map localPlan147 (by decide +kernel)

private def localTags147 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 393469335013602936202828519770708283741979743082655449122, 392612195085318251108788389748545778941305796768001822731, 2490341791983227038813332831167646155921009087910379545,
  1730046809019777377703559202770708572240032898343763999, 393857340404696695895257970585148646485685297892300423187, 270852755458
]

private theorem localCoverage147 :
    indexedCliqueCoverage localPlan147 localIndex147 17901567492623 34976328213055 localTags147 = true := by decide +kernel

theorem localCovered147 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567492623 x) (upper : packedSubset x 34976328213055)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan147 localIndex147 localIndexSound147
    localCoverage147 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows147 kept (equal rfl ▸ correct) noClique

private def localKeys148 : List Nat := [17901567492887, 17901567492919, 17901567755031, 17901601047319, 17905862460183, 17905862460215, 22299614003991]

private def localRows148 : List LiftReceipt := [liftRows79[19]'(by decide), liftRows79[24]'(by decide), liftRows79[23]'(by decide), liftRows79[22]'(by decide), liftRows79[21]'(by decide), liftRows79[25]'(by decide), liftRows79[20]'(by decide)]

private theorem alignedRows148 :
    localRows148.map (fun row => row.record.core) = localKeys148 := by rfl

private def localPlan148 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch6[9]'(by decide), batch6[27]'(by decide), batch7[15]'(by decide), batch7[26]'(by decide),
  batch8[51]'(by decide), batch9[16]'(by decide), batch9[18]'(by decide), batch15[20]'(by decide), batch16[4]'(by decide), batch16[35]'(by decide),
  batch17[56]'(by decide), batch17[58]'(by decide), batch18[23]'(by decide), batch18[38]'(by decide), batch20[18]'(by decide), batch21[38]'(by decide),
  batch28[23]'(by decide), batch30[36]'(by decide), batch30[39]'(by decide), batch33[41]'(by decide), batch33[51]'(by decide), batch34[5]'(by decide),
  batch37[46]'(by decide), batch39[8]'(by decide), batch39[23]'(by decide), batch39[37]'(by decide), batch40[60]'(by decide), batch42[34]'(by decide),
  batch44[44]'(by decide), batch44[62]'(by decide), batch44[63]'(by decide), batch45[26]'(by decide), batch45[29]'(by decide), batch46[2]'(by decide),
  batch47[19]'(by decide), batch47[21]'(by decide), batch47[27]'(by decide), batch81[45]'(by decide), batch81[59]'(by decide), batch85[24]'(by decide),
  batch89[47]'(by decide), batch90[6]'(by decide), batch90[19]'(by decide), batch97[26]'(by decide)
]
  ears := #[]
  accepted := localKeys148.contains
  exactCore := true

private def localIndex148 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901567370007, 3, [0, 4, 6, 9], 33⟩, ⟨17901567885855, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901575881495, 3, [0, 4, 8, 9], 23⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩,
  ⟨17901609304855, 3, [0, 6, 8, 9], 28⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706981143, 3, [0, 5, 7, 9], 25⟩, ⟨17903714845463, 3, [0, 7, 8, 9], 33⟩,
  ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17910157427223, 3, [0, 7, 8, 9], 28⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩,
  ⟨18451323306519, 3, [0, 4, 5], 22⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20100582490903, 3, [4, 7, 8], 18⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩,
  ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨26697652257559, 3, [5, 8, 9], 16⟩, ⟨26697660383799, 3, [0, 1, 8, 9], 17⟩, ⟨26697685680663, 3, [5, 8, 9], 18⟩, ⟨31095698506519, 3, [0, 5, 8], 24⟩, ⟨17901559759671, 2, [0, 1, 3, 5, 9], 27⟩,
  ⟨17901567492895, 3, [1, 5, 9], 25⟩, ⟨17901567623967, 3, [1, 8, 9], 32⟩, ⟨17901567623991, 3, [0, 4, 5, 9], 24⟩, ⟨17901568017175, 3, [0, 3, 5, 9], 23⟩, ⟨17901568148247, 3, [0, 3, 5, 9], 29⟩, ⟨17901575881503, 3, [1, 8, 9], 32⟩,
  ⟨17901601047095, 3, [0, 5, 8, 9], 20⟩, ⟨17901601178391, 3, [0, 5, 8, 9], 20⟩, ⟨17901601571351, 3, [0, 5, 8, 9], 29⟩, ⟨22299614135063, 3, [0, 5, 8, 9], 27⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩, ⟨26697652126487, 3, [0, 5, 8], 23⟩,
  ⟨17901568017207, 3, [0, 3, 5, 9], 33⟩, ⟨17901576143639, 3, [0, 4, 8, 9], 32⟩, ⟨17901601047071, 3, [1, 8, 9], 26⟩, ⟨22299614004023, 3, [0, 5, 8, 9], 27⟩
]

private theorem localIndexSound148 : checkSeedIndex localPlan148 localIndex148 = true :=
  index_of_summary_map localPlan148 (by decide +kernel)

private def localTags148 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395000794349720147586233911897901614262165787805367795745, 4118643150060188369397556847851287167741872675260469271, 2969248200993886122346842880742635664671944085948923951,
  394527865664380252035132929831684774104768124172072189984, 393378441303417234980448959480054246053141938235660963860, 1825832165185614243047428039067175480954666198793326600, 4118643150060188369397556847851211903877053527262560280,
  2496291656204135545147274143328853398247966293217574959, 392324860940527227041150177050693408168930973898218930207, 3160818821779622307883271846162057882137283572124487723, 394048930116192866483933033973645812545581653787928887330,
  394623626083763608665793991684552662581808234787035418641, 3256601254607680139049467440350814890473394553629118485, 3065036388862362878232446840817436545032170988586139687, 395383894850529910596789583179093633183233927581944123396,
  392516449190833952016177083954138100621379494324966789129, 392612238931170204987726633361134149431549502762697687044, 270851510303
]

private theorem localCoverage148 :
    indexedCliqueCoverage localPlan148 localIndex148 17901567492871 34976328213311 localTags148 = true := by decide +kernel

theorem localCovered148 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567492871 x) (upper : packedSubset x 34976328213311)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan148 localIndex148 localIndexSound148
    localCoverage148 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows148 kept (equal rfl ▸ correct) noClique

private def localKeys149 : List Nat := [17901567492759, 17901568017047, 22299614003863, 22299614528151]

private def localRows149 : List LiftReceipt := [liftRows79[26]'(by decide), liftRows79[28]'(by decide), liftRows79[27]'(by decide), liftRows79[29]'(by decide)]

private theorem alignedRows149 :
    localRows149.map (fun row => row.record.core) = localKeys149 := by rfl

private def localPlan149 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[9]'(by decide), batch0[26]'(by decide), batch0[32]'(by decide), batch0[54]'(by decide), batch1[49]'(by decide), batch2[50]'(by decide),
  batch3[18]'(by decide), batch3[49]'(by decide), batch6[22]'(by decide), batch7[14]'(by decide), batch7[25]'(by decide), batch8[19]'(by decide),
  batch9[17]'(by decide), batch15[21]'(by decide), batch15[53]'(by decide), batch15[54]'(by decide), batch17[54]'(by decide), batch18[16]'(by decide),
  batch19[56]'(by decide), batch20[18]'(by decide), batch27[56]'(by decide), batch31[2]'(by decide), batch33[43]'(by decide), batch44[40]'(by decide),
  batch44[41]'(by decide), batch44[42]'(by decide), batch44[45]'(by decide), batch44[55]'(by decide), batch47[20]'(by decide), batch62[42]'(by decide),
  batch85[55]'(by decide), batch90[3]'(by decide)
]
  ears := #[]
  accepted := localKeys149.contains
  exactCore := true

private def localIndex149 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901626081935, 2, [0, 1, 3, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17901558981519, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559112335, 3, [1, 4, 9], 33⟩,
  ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901559628431, 3, [1, 3, 5, 9], 33⟩, ⟨17901567492751, 3, [1, 3, 8, 9], 21⟩, ⟨17901575881367, 3, [0, 5, 9], 26⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17903706456975, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17903706587791, 2, [1, 3, 5, 7, 9], 22⟩, ⟨17903706587799, 3, [3, 4, 5, 9], 29⟩, ⟨17905854071439, 3, [1, 3, 5, 9], 41⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩,
  ⟨17910149038735, 3, [1, 3, 7, 9], 41⟩, ⟨17910157427223, 3, [0, 7, 8, 9], 28⟩, ⟨18451314918039, 2, [0, 2, 3, 4, 5], 18⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨17901567492767, 3, [0, 1, 9], 37⟩,
  ⟨17901567492783, 3, [1, 3, 8, 9], 35⟩, ⟨17901567492791, 3, [0, 3, 5, 9], 45⟩, ⟨17901567493015, 3, [0, 3, 5, 9], 35⟩, ⟨17901567500951, 2, [3, 4, 5, 6, 9], 29⟩, ⟨17901601047183, 3, [3, 5, 8, 9], 25⟩, ⟨17918747230871, 3, [0, 7, 8, 9], 29⟩,
  ⟨26697660514967, 3, [0, 8, 9], 19⟩, ⟨17901575881359, 2, [3, 5, 8, 9], 27⟩
]

private theorem localIndexSound149 : checkSeedIndex localPlan149 localIndex149 = true :=
  index_of_summary_map localPlan149 (by decide +kernel)

private def localTags149 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501768587876844432884995609335386282217510928964976672, 2304742867110635075691185380302769997679411143537725470, 4501768496800599000376152045404177440928872420400037913,
  393474238442272391565799347126637621405432371040226054174, 2394559359065967566777140790246541332083913902197968907, 392803749720395997094168563450720663608067612816172843034, 2298771080231360411963249405673470609785906883749941272,
  395000763748615275910515041945874814253115703027532693529, 326345782246264422461343610638338
]

private theorem localCoverage149 :
    indexedCliqueCoverage localPlan149 localIndex149 17901567492743 34976328213439 localTags149 = true := by decide +kernel

theorem localCovered149 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567492743 x) (upper : packedSubset x 34976328213439)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan149 localIndex149 localIndexSound149
    localCoverage149 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows149 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys150 : List Nat := []

private def localRows150 : List LiftReceipt := []

private theorem alignedRows150 :
    localRows150.map (fun row => row.record.core) = localKeys150 := by rfl

private def localPlan150 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch44[40]'(by decide), batch44[43]'(by decide)
]
  ears := #[]
  accepted := localKeys150.contains
  exactCore := true

private def localIndex150 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567492767, 3, [0, 1, 9], 37⟩, ⟨17901567492823, 3, [0, 3, 8, 9], 41⟩
]

private theorem localIndexSound150 : checkSeedIndex localPlan150 localIndex150 = true :=
  index_of_summary_map localPlan150 (by decide +kernel)

private def localTags150 : Array Nat :=
  #[
  103857960118140016230076855851665714755160324767751
]

private theorem localCoverage150 :
    indexedCliqueCoverage localPlan150 localIndex150 17901567492679 34976328213503 localTags150 = true := by decide +kernel

theorem localCovered150 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567492679 x) (upper : packedSubset x 34976328213503)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan150 localIndex150 localIndexSound150
    localCoverage150 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows150 kept (equal rfl ▸ correct) noClique

private def localKeys151 : List Nat := [17901567496727, 17901567496759, 17901567496983, 17903714980375, 17903714980407, 22299614007831, 22299614007863, 22299614008087, 26697660518935]

private def localRows151 : List LiftReceipt := [liftRows79[30]'(by decide), liftRows80[2]'(by decide), liftRows80[5]'(by decide), liftRows80[1]'(by decide), liftRows80[4]'(by decide), liftRows80[0]'(by decide), liftRows80[3]'(by decide), liftRows80[6]'(by decide), liftRows79[31]'(by decide)]

private theorem alignedRows151 :
    localRows151.map (fun row => row.record.core) = localKeys151 := by rfl

private def localPlan151 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch1[31]'(by decide), batch3[2]'(by decide), batch3[9]'(by decide), batch3[28]'(by decide),
  batch3[30]'(by decide), batch3[54]'(by decide), batch6[4]'(by decide), batch6[9]'(by decide), batch6[27]'(by decide), batch6[30]'(by decide),
  batch6[57]'(by decide), batch8[19]'(by decide), batch8[21]'(by decide), batch9[15]'(by decide), batch9[16]'(by decide), batch9[17]'(by decide),
  batch9[18]'(by decide), batch9[60]'(by decide), batch15[54]'(by decide), batch16[35]'(by decide), batch16[37]'(by decide), batch17[42]'(by decide),
  batch17[43]'(by decide), batch17[56]'(by decide), batch17[60]'(by decide), batch18[17]'(by decide), batch19[55]'(by decide), batch19[58]'(by decide),
  batch21[38]'(by decide), batch21[45]'(by decide), batch27[34]'(by decide), batch27[56]'(by decide), batch27[58]'(by decide), batch30[35]'(by decide),
  batch30[36]'(by decide), batch30[39]'(by decide), batch30[41]'(by decide), batch33[40]'(by decide), batch33[41]'(by decide), batch34[5]'(by decide),
  batch34[11]'(by decide), batch38[61]'(by decide), batch40[60]'(by decide), batch42[14]'(by decide), batch44[9]'(by decide), batch44[10]'(by decide),
  batch44[11]'(by decide), batch44[17]'(by decide), batch44[18]'(by decide), batch44[19]'(by decide), batch44[45]'(by decide), batch44[50]'(by decide),
  batch44[51]'(by decide), batch44[57]'(by decide), batch45[2]'(by decide), batch45[15]'(by decide), batch46[4]'(by decide), batch46[12]'(by decide),
  batch46[40]'(by decide), batch46[42]'(by decide), batch47[49]'(by decide), batch56[57]'(by decide), batch62[38]'(by decide), batch82[30]'(by decide),
  batch82[31]'(by decide), batch85[24]'(by decide), batch89[29]'(by decide), batch89[30]'(by decide), batch89[31]'(by decide), batch90[9]'(by decide),
  batch93[37]'(by decide), batch93[40]'(by decide)
]
  ears := #[]
  accepted := localKeys151.contains
  exactCore := true

private def localIndex151 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901567365775, 3, [1, 3, 8, 9], 36⟩, ⟨17901567370007, 3, [0, 4, 6, 9], 33⟩, ⟨17901567885855, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901567889943, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901626212895, 2, [0, 1, 6, 8, 9], 23⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩,
  ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901642990103, 2, [0, 4, 6, 8, 9], 23⟩, ⟨17903706587799, 3, [3, 4, 5, 9], 29⟩, ⟨17903714845463, 3, [0, 7, 8, 9], 33⟩, ⟨17903714853399, 3, [0, 4, 9], 26⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩,
  ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854206487, 2, [0, 4, 5, 7, 9], 21⟩, ⟨17905862332951, 3, [0, 5, 9], 25⟩, ⟨17910149038623, 3, [0, 1, 9], 24⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩,
  ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451314918039, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨19001070731807, 3, [1, 5, 9], 19⟩,
  ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070735895, 3, [0, 5, 9], 19⟩, ⟨20100582359583, 3, [1, 4, 8], 21⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩,
  ⟨20100590748183, 3, [6, 8, 9], 21⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩, ⟨31095698506519, 3, [0, 5, 8], 24⟩, ⟨17901559370271, 3, [1, 4, 5, 9], 32⟩, ⟨17901567365791, 3, [0, 1, 9], 37⟩, ⟨17901567365815, 3, [0, 3, 4, 9], 33⟩,
  ⟨17901567365719, 3, [0, 3, 8, 9], 36⟩, ⟨17901567373855, 2, [0, 1, 4, 6, 9], 29⟩, ⟨17901567373879, 3, [0, 1, 4, 9], 30⟩, ⟨17901567373975, 2, [0, 3, 4, 6, 9], 29⟩, ⟨17901567493015, 3, [0, 3, 5, 9], 35⟩, ⟨17901567496735, 3, [1, 6, 9], 17⟩,
  ⟨17901567496855, 3, [3, 4, 5, 9], 19⟩, ⟨17901567504919, 3, [0, 4, 6, 9], 22⟩, ⟨17901567628055, 3, [0, 4, 5, 9], 32⟩, ⟨17901567758871, 3, [0, 4, 5, 9], 20⟩, ⟨17901575885591, 3, [0, 4, 8, 9], 31⟩, ⟨17901576147479, 3, [1, 4, 5, 9], 37⟩,
  ⟨17901584151063, 3, [0, 4, 8, 9], 34⟩, ⟨17901584273943, 3, [0, 4, 8, 9], 24⟩, ⟨17901626225175, 3, [0, 6, 8, 9], 31⟩, ⟨17903731626519, 3, [0, 4, 8, 9], 28⟩, ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩, ⟨22301753098807, 3, [0, 4, 5, 7], 23⟩,
  ⟨22301753102871, 3, [0, 5, 8, 9], 23⟩, ⟨26697652126487, 3, [0, 5, 8], 23⟩, ⟨17901567496911, 3, [1, 5, 6, 9], 43⟩, ⟨17901567496991, 3, [1, 5, 6, 9], 34⟩, ⟨17901567497015, 3, [0, 5, 6, 9], 26⟩, ⟨17901584273951, 3, [1, 4, 8, 9], 32⟩,
  ⟨17903714980383, 3, [1, 8, 9], 25⟩, ⟨17903715242519, 3, [0, 4, 5, 9], 28⟩
]

private theorem localIndexSound151 : checkSeedIndex localPlan151 localIndex151 = true :=
  index_of_summary_map localPlan151 (by decide +kernel)

private def localTags151 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 4501774342829449409473914780316249477146173626132660250, 3256601254609072595778137259713052333106510437257510955, 398454876719085968562992987390198733124940318822883655719,
  2298771171420501686952911634483134822098661716589744157, 392420732525222773722185942432088916103752377723906555929, 394911011380888930161471369243212396339020212692615630862, 2490341791983227017628437842844144578234699938690633750,
  4124630922402138570707299291456659907769606366212128799, 3735507572652208844943108606603373731421454400309887023, 395102586568357150099401269392322109633738977960991981608, 1825832164650399080816822403068922213121551450711789595,
  395102538338803125304261506801472193830817386896387801112, 1724076483106929306111339283739262470546798354906026009, 397395309863244978229198585379012428655430949151169839123, 396635003189004344665402848595529214219628483289649713191,
  2490341791983227017628437837893518433516408450907574321, 4124665998441434512377336179892645098562078108593160223, 397880161660782491572931851054815474695044642792763293743, 392803834487647090961127303567571557540816161274603245579,
  1724076483106929646393377957452296140411305899476979768, 398454875257939748316410426735486212484737951539486261267, 393085112170500440022299227908007334908883177676438179869, 287354606928988745582800925442823066684722953045872686,
  1310890908834748825604
]

private theorem localCoverage151 :
    indexedCliqueCoverage localPlan151 localIndex151 17901567496711 34976328217599 localTags151 = true := by decide +kernel

theorem localCovered151 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567496711 x) (upper : packedSubset x 34976328217599)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan151 localIndex151 localIndexSound151
    localCoverage151 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows151 kept (equal rfl ▸ correct) noClique

private def localKeys152 : List Nat := [17901567494679, 17901567494935, 17901601049111, 17901601049367, 17905862461975, 17905862462231, 22299614005783]

private def localRows152 : List LiftReceipt := [liftRows80[7]'(by decide), liftRows80[11]'(by decide), liftRows80[10]'(by decide), liftRows80[13]'(by decide), liftRows80[9]'(by decide), liftRows80[12]'(by decide), liftRows80[8]'(by decide)]

private theorem alignedRows152 :
    localRows152.map (fun row => row.record.core) = localKeys152 := by rfl

private def localPlan152 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide), batch3[18]'(by decide), batch3[22]'(by decide),
  batch3[25]'(by decide), batch3[31]'(by decide), batch3[51]'(by decide), batch6[1]'(by decide), batch6[23]'(by decide), batch6[55]'(by decide),
  batch6[59]'(by decide), batch7[17]'(by decide), batch8[19]'(by decide), batch8[21]'(by decide), batch8[63]'(by decide), batch9[16]'(by decide),
  batch9[18]'(by decide), batch9[20]'(by decide), batch15[28]'(by decide), batch15[56]'(by decide), batch17[43]'(by decide), batch17[44]'(by decide),
  batch17[58]'(by decide), batch17[59]'(by decide), batch18[38]'(by decide), batch18[39]'(by decide), batch19[58]'(by decide), batch20[18]'(by decide),
  batch21[38]'(by decide), batch22[22]'(by decide), batch27[37]'(by decide), batch28[18]'(by decide), batch30[39]'(by decide), batch30[40]'(by decide),
  batch33[45]'(by decide), batch34[5]'(by decide), batch37[46]'(by decide), batch37[47]'(by decide), batch39[34]'(by decide), batch41[5]'(by decide),
  batch41[37]'(by decide), batch44[1]'(by decide), batch44[11]'(by decide), batch44[13]'(by decide), batch44[20]'(by decide), batch44[45]'(by decide),
  batch44[46]'(by decide), batch44[47]'(by decide), batch44[48]'(by decide), batch44[52]'(by decide), batch44[55]'(by decide), batch44[56]'(by decide),
  batch45[0]'(by decide), batch45[2]'(by decide), batch45[14]'(by decide), batch47[4]'(by decide), batch47[22]'(by decide), batch62[20]'(by decide),
  batch62[31]'(by decide), batch62[37]'(by decide), batch81[41]'(by decide), batch81[56]'(by decide), batch81[59]'(by decide), batch85[24]'(by decide),
  batch85[25]'(by decide), batch89[28]'(by decide), batch89[32]'(by decide), batch89[33]'(by decide), batch89[41]'(by decide)
]
  ears := #[]
  accepted := localKeys152.contains
  exactCore := true

private def localIndex152 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩,
  ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩,
  ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706589719, 3, [0, 4, 7, 9], 36⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩,
  ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17905887496727, 3, [0, 3, 9], 23⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨17910157427223, 3, [0, 7, 8, 9], 28⟩,
  ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨18451323177495, 3, [6, 8, 9], 25⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩,
  ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900453399, 3, [3, 5, 9], 19⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨17901558979407, 3, [1, 4, 5, 6], 37⟩,
  ⟨17901559106231, 3, [0, 4, 5, 9], 31⟩, ⟨17901567363799, 3, [0, 3, 8, 9], 33⟩, ⟨17901567365719, 3, [0, 3, 8, 9], 36⟩, ⟨17901567367759, 3, [1, 4, 8, 9], 34⟩, ⟨17901567375895, 3, [0, 4, 6, 9], 30⟩, ⟨17901567493015, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901567494711, 3, [0, 3, 4, 9], 24⟩, ⟨17901567494743, 3, [3, 5, 6, 9], 33⟩, ⟨17901567494807, 3, [3, 5, 6, 9], 25⟩, ⟨17901567498775, 3, [0, 3, 4, 9], 17⟩, ⟨17901567500951, 2, [3, 4, 5, 6, 9], 29⟩, ⟨17901567502871, 3, [4, 5, 6, 9], 30⟩,
  ⟨17901567626007, 3, [0, 4, 5, 9], 20⟩, ⟨17901567628055, 3, [0, 4, 5, 9], 32⟩, ⟨17901567756823, 3, [0, 4, 5, 9], 17⟩, ⟨17901592660535, 3, [0, 5, 8, 9], 32⟩, ⟨17901601309207, 3, [0, 5, 8, 9], 20⟩, ⟨17918738979351, 3, [0, 3, 7, 9], 25⟩,
  ⟨17918739237399, 3, [0, 5, 7, 9], 21⟩, ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨22299613874967, 3, [0, 3, 8, 9], 17⟩, ⟨22299639040791, 3, [0, 3, 9], 25⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩, ⟨26697652126487, 3, [0, 5, 8], 23⟩,
  ⟨26697652128279, 3, [0, 3, 8, 9], 21⟩, ⟨17901567494967, 3, [0, 5, 6, 9], 32⟩, ⟨17901567498903, 3, [0, 3, 6, 9], 35⟩, ⟨17901567499031, 3, [0, 3, 6, 9], 20⟩, ⟨17901567760919, 3, [0, 4, 5, 9], 24⟩
]

private theorem localIndexSound152 : checkSeedIndex localPlan152 localIndex152 = true :=
  index_of_summary_map localPlan152 (by decide +kernel)

private def localTags152 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 3735507572653601620847454417802104745143638612652003394, 395102538338825418584500361125636708822365807094677438504,
  4118643150060188369397556847851211903877053527530606613, 393570025259672270090629343720342532167244133413868273711, 3927078284404074068174510350563953649944489787382763528, 3065036388863748167820875404989209531228205486222610488,
  393091111633673538146090739471561758811464248422918389793, 392803768721032324760172058384931627867620968067421245493, 392516414114125653114599312906294453269148141836767330323, 2969248110027757063383897408405693854028420031537418250,
  395773050445217236329957450951689077369045419876589568032, 4501768496800599000376152045404177442080967088236728354, 3065036388863754292898288001936875529157765258480586817, 395581451965024856874311750218932011885287177643404427297,
  2490341791983227038834102573214639138837086363331924001, 392324874094287275640281625507954319994473076383840993311, 395102494493776298317223584993296993461270109518127104026, 4405930526062884770566348487668796359334968655422427160,
  397305461217718399767722125974110900692171093852226912261, 4405930526062884749283119069354229997571055085400166442, 396437507456909145269792220901544005710858290879047274545, 1819864762097626364784643439009141756063592405929496585,
  395773034276820153090081845100190402984236758043398307864, 2298771171331298025573282789968891161660195523346305059, 1724076575366493079586675922992462596828766369880866841, 1825832164605797249898545416200596660024694816911130643,
  392803767258594050686273115544955175706426433188818124824, 2490341791983227017628437837893518433516408451172536322, 394048931577716798775255337667066854299154135585594015775, 398832031739512096610977138131488199240836659160906665999,
  4405930526064279247882202399386555335888740198507745289, 34730303055152336251675538136714504114220
]

private theorem localCoverage152 :
    indexedCliqueCoverage localPlan152 localIndex152 17901567494663 34976328219647 localTags152 = true := by decide +kernel

theorem localCovered152 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567494663 x) (upper : packedSubset x 34976328219647)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan152 localIndex152 localIndexSound152
    localCoverage152 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows152 kept (equal rfl ▸ correct) noClique

private def localKeys153 : List Nat := []

private def localRows153 : List LiftReceipt := []

private theorem alignedRows153 :
    localRows153.map (fun row => row.record.core) = localKeys153 := by rfl

private def localPlan153 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[1]'(by decide), batch6[23]'(by decide), batch41[3]'(by decide), batch44[6]'(by decide), batch44[7]'(by decide), batch44[8]'(by decide),
  batch44[49]'(by decide)
]
  ears := #[]
  accepted := localKeys153.contains
  exactCore := true

private def localIndex153 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨17901558976407, 3, [0, 2, 4, 9], 37⟩, ⟨17901567362711, 2, [0, 3, 4, 8, 9], 31⟩, ⟨17901567364879, 3, [1, 4, 8, 9], 35⟩, ⟨17901567362839, 3, [1, 3, 6, 9], 38⟩,
  ⟨17901567493655, 3, [0, 4, 8, 9], 33⟩
]

private theorem localIndexSound153 : checkSeedIndex localPlan153 localIndex153 = true :=
  index_of_summary_map localPlan153 (by decide +kernel)

private def localTags153 : Array Nat :=
  #[
  293330777598171327580334479227455642088513916623454219, 383128361066631358140628654742992916193065570505981956, 6892969823227244690178020868142
]

private theorem localCoverage153 :
    indexedCliqueCoverage localPlan153 localIndex153 17901567493639 34976328220671 localTags153 = true := by decide +kernel

theorem localCovered153 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567493639 x) (upper : packedSubset x 34976328220671)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan153 localIndex153 localIndexSound153
    localCoverage153 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows153 kept (equal rfl ▸ correct) noClique

private def localKeys154 : List Nat := [17901567427087, 17901567427095, 17901567427127, 17901567427351, 17901567427383, 17901567689239, 17901567689495, 17901600981527, 17905862394391, 17905862394423, 17905862394647, 17905862394679, 17910157361687, 17910157361943, 22299613938191, 22299613938199, 22299613938455, 22308203872791, 22308203873047, 26697660449303, 31095706960407]

private def localRows154 : List LiftReceipt := [liftRows80[25]'(by decide), liftRows80[14]'(by decide), liftRows80[23]'(by decide), liftRows80[27]'(by decide), liftRows81[1]'(by decide), liftRows80[22]'(by decide), liftRows81[0]'(by decide), liftRows80[21]'(by decide), liftRows80[20]'(by decide), liftRows80[24]'(by decide), liftRows80[31]'(by decide), liftRows81[2]'(by decide), liftRows80[18]'(by decide), liftRows80[29]'(by decide), liftRows80[26]'(by decide), liftRows80[16]'(by decide), liftRows80[28]'(by decide), liftRows80[19]'(by decide), liftRows80[30]'(by decide), liftRows80[15]'(by decide), liftRows80[17]'(by decide)]

private theorem alignedRows154 :
    localRows154.map (fun row => row.record.core) = localKeys154 := by rfl

private def localPlan154 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[33]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[54]'(by decide), batch0[59]'(by decide),
  batch0[62]'(by decide), batch1[0]'(by decide), batch1[18]'(by decide), batch1[29]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide),
  batch2[5]'(by decide), batch2[28]'(by decide), batch2[34]'(by decide), batch3[38]'(by decide), batch3[55]'(by decide), batch6[11]'(by decide),
  batch6[12]'(by decide), batch6[16]'(by decide), batch6[20]'(by decide), batch6[21]'(by decide), batch6[26]'(by decide), batch6[31]'(by decide),
  batch6[32]'(by decide), batch6[33]'(by decide), batch7[2]'(by decide), batch7[6]'(by decide), batch7[7]'(by decide), batch7[52]'(by decide),
  batch7[53]'(by decide), batch8[7]'(by decide), batch8[8]'(by decide), batch8[11]'(by decide), batch8[26]'(by decide), batch8[48]'(by decide),
  batch9[7]'(by decide), batch9[13]'(by decide), batch9[28]'(by decide), batch9[50]'(by decide), batch15[20]'(by decide), batch15[39]'(by decide),
  batch15[43]'(by decide), batch15[44]'(by decide), batch15[51]'(by decide), batch15[63]'(by decide), batch16[9]'(by decide), batch16[38]'(by decide),
  batch16[39]'(by decide), batch17[50]'(by decide), batch17[58]'(by decide), batch18[4]'(by decide), batch18[18]'(by decide), batch18[20]'(by decide),
  batch18[38]'(by decide), batch18[45]'(by decide), batch19[45]'(by decide), batch20[2]'(by decide), batch20[17]'(by decide), batch21[12]'(by decide),
  batch21[16]'(by decide), batch21[44]'(by decide), batch27[43]'(by decide), batch27[47]'(by decide), batch28[1]'(by decide), batch28[3]'(by decide),
  batch28[21]'(by decide), batch28[22]'(by decide), batch28[41]'(by decide), batch29[36]'(by decide), batch29[51]'(by decide), batch30[28]'(by decide),
  batch30[46]'(by decide), batch31[4]'(by decide), batch31[5]'(by decide), batch33[34]'(by decide), batch33[51]'(by decide), batch33[54]'(by decide),
  batch33[56]'(by decide), batch34[5]'(by decide), batch34[10]'(by decide), batch37[46]'(by decide), batch37[50]'(by decide), batch39[1]'(by decide),
  batch39[2]'(by decide), batch39[10]'(by decide), batch39[36]'(by decide), batch42[35]'(by decide), batch44[30]'(by decide), batch45[6]'(by decide),
  batch45[7]'(by decide), batch45[8]'(by decide), batch45[11]'(by decide), batch45[22]'(by decide), batch45[24]'(by decide), batch45[29]'(by decide),
  batch45[30]'(by decide), batch47[8]'(by decide), batch47[18]'(by decide), batch47[26]'(by decide), batch58[53]'(by decide), batch60[19]'(by decide),
  batch60[42]'(by decide), batch60[43]'(by decide), batch62[12]'(by decide), batch62[36]'(by decide), batch62[40]'(by decide), batch81[43]'(by decide),
  batch81[45]'(by decide), batch81[47]'(by decide), batch81[50]'(by decide), batch82[0]'(by decide), batch89[39]'(by decide), batch89[45]'(by decide)
]
  ears := #[]
  accepted := localKeys154.contains
  exactCore := true

private def localIndex154 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626147343, 3, [9], 29⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩,
  ⟨17918747230743, 3, [0, 7, 8, 9], 19⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨20100582294031, 3, [2, 3, 8], 19⟩, ⟨26697652060687, 3, [1, 5, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17901559038767, 2, [0, 1, 3, 5, 9], 29⟩, ⟨17901559046703, 2, [0, 1, 4, 5, 9], 28⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559562799, 2, [1, 3, 4, 5, 7], 26⟩, ⟨17901559824911, 2, [0, 1, 3, 5, 7], 26⟩, ⟨17901567427103, 3, [5, 8, 9], 32⟩,
  ⟨17901567427119, 3, [1, 5, 8, 9], 24⟩, ⟨17901567427343, 3, [0, 1, 3, 9], 21⟩, ⟨17901567435279, 2, [1, 4, 5, 9], 28⟩, ⟨17901567435287, 3, [0, 3, 4, 9], 21⟩, ⟨17901567689231, 3, [1, 5, 8, 9], 26⟩, ⟨17901567894039, 2, [0, 1, 3, 4, 5], 26⟩,
  ⟨17901567951375, 3, [1, 5, 8, 9], 39⟩, ⟨17901567951383, 3, [0, 3, 5, 9], 15⟩, ⟨17901575815727, 3, [4, 5, 8], 32⟩, ⟨17901575815951, 3, [4, 5, 9], 39⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901584204303, 3, [4, 5, 9], 39⟩,
  ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩, ⟨17901592592943, 3, [1, 3, 9], 31⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901592593167, 3, [3, 5, 9], 25⟩, ⟨17901592855063, 3, [3, 5, 6, 7], 27⟩, ⟨17901600981519, 3, [3, 5, 8, 9], 39⟩,
  ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901626155543, 2, [3, 4, 6, 7, 8], 23⟩, ⟨17901626671639, 2, [3, 5, 6, 7, 8], 23⟩, ⟨17901634535959, 3, [3, 6, 8, 9], 25⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩,
  ⟨17903706522383, 2, [1, 3, 5, 7, 9], 22⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903706530327, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17903706784279, 3, [4, 5, 7, 9], 23⟩, ⟨17903707046423, 3, [0, 5, 7, 9], 25⟩, ⟨17903714910735, 2, [1, 5, 7, 9], 22⟩,
  ⟨17903714910743, 3, [0, 7, 9], 31⟩, ⟨17905854006031, 3, [1, 3, 5, 9], 37⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854726679, 3, [3, 4, 5, 7], 31⟩, ⟨17905862394383, 3, [3, 5, 9], 21⟩, ⟨17905862853143, 3, [0, 3, 5, 9], 33⟩,
  ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17905895883287, 3, [0, 5, 8, 9], 23⟩, ⟨17910148973111, 3, [0, 7, 9], 21⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨17910157361679, 3, [1, 7, 8, 9], 35⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩,
  ⟨17914443940375, 3, [0, 3, 7, 9], 29⟩, ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩, ⟨18451314852407, 3, [0, 5, 8, 9], 19⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451315114519, 3, [5, 7, 8], 19⟩, ⟨18451315376663, 3, [0, 5, 7, 8], 30⟩,
  ⟨18451323240975, 3, [5, 8, 9], 32⟩, ⟨18451323240983, 3, [4, 5, 8], 18⟩, ⟨18451348406807, 2, [0, 2, 3, 6, 7], 18⟩, ⟨18455609819671, 3, [0, 5, 9], 23⟩, ⟨18459904786967, 3, [3, 4, 7], 23⟩, ⟨19001070666295, 3, [0, 5, 7], 25⟩,
  ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨19001079054863, 2, [1, 3, 5, 9], 17⟩, ⟨19001079054871, 3, [0, 3, 8, 9], 36⟩, ⟨20100582294071, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100582490903, 3, [4, 7, 8], 18⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩,
  ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨20100590682647, 2, [0, 3, 4, 6, 8], 16⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩, ⟨26697652060727, 3, [0, 7, 8], 17⟩,
  ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩, ⟨26697685615127, 3, [3, 6, 7, 8], 16⟩, ⟨17901559824951, 2, [0, 3, 4, 5, 7], 27⟩, ⟨17901567435319, 2, [0, 1, 3, 4, 9], 29⟩, ⟨17901567689263, 3, [1, 5, 8, 9], 31⟩,
  ⟨17901567689271, 3, [0, 4, 5, 9], 26⟩, ⟨17901567689487, 2, [0, 1, 3, 5, 9], 28⟩, ⟨17901567697431, 3, [0, 4, 5, 9], 35⟩, ⟨17901567951415, 3, [0, 3, 5, 9], 23⟩, ⟨17901567951639, 3, [0, 3, 5, 9], 25⟩, ⟨17901568148247, 3, [0, 3, 5, 9], 29⟩,
  ⟨17901568213527, 3, [0, 3, 5, 9], 21⟩, ⟨17901593117463, 3, [3, 5, 6, 7], 31⟩, ⟨17901600981783, 3, [0, 3, 9], 17⟩, ⟨17901601505815, 3, [0, 5, 8, 9], 27⟩, ⟨17905862590999, 3, [0, 7, 9], 27⟩, ⟨17910157296439, 3, [0, 3, 4, 9], 28⟩,
  ⟨17910190850839, 3, [0, 3, 6, 9], 22⟩, ⟨17910190916119, 3, [0, 3, 6, 9], 36⟩, ⟨17918738907959, 3, [0, 5, 7, 9], 35⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨17918747296279, 3, [0, 7, 8, 9], 29⟩, ⟨22299613938231, 3, [0, 5, 8, 9], 28⟩,
  ⟨22299614135063, 3, [0, 5, 8, 9], 27⟩, ⟨22299614200343, 3, [0, 5, 8, 9], 20⟩, ⟨22299614462487, 3, [0, 5, 8, 9], 27⟩, ⟨22299647492631, 3, [0, 3, 9], 16⟩, ⟨17901567689527, 3, [0, 4, 5, 9], 33⟩, ⟨17901567951671, 3, [0, 3, 5, 9], 35⟩
]

private theorem localIndexSound154 : checkSeedIndex localPlan154 localIndex154 = true :=
  index_of_summary_map localPlan154 (by decide +kernel)

private def localTags154 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501768496912104768078583815011191448084844346070859808, 4501768496800599000376152045404252501893299250498895919, 3831295851486814638996188558495435429584537606691688459,
  396922419178779110169276047457476119161931768248249483305, 4501768496800599000376152045404177440928872420400042023, 2304773559269452140584232947380804774219941708620042326, 402860788154304619541999417042035487859979029885910384665,
  2298771171844244769824834210815908191876756650142077006, 4501768496800599000376152045404177440928872420400037913, 395198323693943128932858040742986715792873666123511173205, 395581400812088441388485336512156905264638164869209194520,
  395868805108110621174219673422358259276854134427245219870, 3065036388862362857052744223633632371311848137946959872, 399125403441320690854453444477822245620264906261186871329, 400268747771445247080517034541883596146685569625586536510,
  2394559450656526679057853225710496186885362610321690706, 400657833214232373280425834427921601972439001423939567642, 3160818821779622307883271846162057882137265992552943704, 393091105697369885203182337806359803794484640124171124770,
  394426067690769728111294431122509443510194952654024740937, 400849373232890197931284502196544344837178531063262351376, 2490341791983227017628437837893518433516408451172995085, 4124690843969269137726945642534801275373412259446390815,
  4118643150060188369397556852890090850908662875454439471, 3735507572653627482317728251250252975444878049866874927, 397976075629739158307929709577588890018265591768066621480, 399891684733474183949357058308843996580514043263365615659,
  401615736370584942244915022781141943881395188754123001930, 3927078284404074068174510350563953649944489787382763548, 396443499706149407354965830173923927512862117881742819370, 2969248110027757063383897408405769579079574083248197634,
  399508574094052933726410792212733071165759651510984179744, 4501768496800599000376152045404177442101233604389441607, 403148135543844122693277535476961666263735768985262690387, 3065036388862362857052744223633632370134420636574814320,
  6011247847203903229091575560667357742193793077153811
]

private theorem localCoverage154 :
    indexedCliqueCoverage localPlan154 localIndex154 17901567427079 34976328147775 localTags154 = true := by decide +kernel

theorem localCovered154 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567427079 x) (upper : packedSubset x 34976328147775)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan154 localIndex154 localIndexSound154
    localCoverage154 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows154 kept (equal rfl ▸ correct) noClique

private def localKeys155 : List Nat := [17901567427223, 17901567427479, 17901600981655, 17910157361815, 17910157362071, 22299613938327, 22299613938583, 22308203872919, 22308203873175]

private def localRows155 : List LiftReceipt := [liftRows81[3]'(by decide), liftRows81[8]'(by decide), liftRows81[7]'(by decide), liftRows81[5]'(by decide), liftRows81[10]'(by decide), liftRows81[4]'(by decide), liftRows81[9]'(by decide), liftRows81[6]'(by decide), liftRows81[11]'(by decide)]

private theorem alignedRows155 :
    localRows155.map (fun row => row.record.core) = localKeys155 := by rfl

private def localPlan155 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[0]'(by decide), batch1[33]'(by decide), batch1[50]'(by decide), batch2[2]'(by decide), batch2[60]'(by decide), batch6[11]'(by decide),
  batch6[15]'(by decide), batch6[24]'(by decide), batch6[50]'(by decide), batch7[49]'(by decide), batch9[8]'(by decide), batch15[22]'(by decide),
  batch15[42]'(by decide), batch18[16]'(by decide), batch27[30]'(by decide), batch27[45]'(by decide), batch31[2]'(by decide), batch34[4]'(by decide),
  batch38[56]'(by decide), batch39[36]'(by decide), batch44[31]'(by decide), batch45[23]'(by decide), batch47[18]'(by decide), batch60[41]'(by decide),
  batch62[36]'(by decide), batch62[40]'(by decide), batch81[62]'(by decide), batch85[52]'(by decide), batch89[46]'(by decide)
]
  ears := #[]
  accepted := localKeys155.contains
  exactCore := true

private def localIndex155 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901567427103, 3, [5, 8, 9], 32⟩,
  ⟨17901567427215, 3, [3, 5, 8, 9], 46⟩, ⟨17901567623831, 3, [3, 4, 5, 9], 29⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901584138903, 3, [0, 1, 3, 6], 26⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩,
  ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨20100590617239, 3, [0, 6, 8, 9], 20⟩,
  ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨26697685615127, 3, [3, 6, 7, 8], 16⟩, ⟨17901567435415, 3, [3, 4, 6, 9], 34⟩, ⟨17901567951511, 3, [0, 3, 5, 9], 27⟩, ⟨17901600981783, 3, [0, 3, 9], 17⟩, ⟨17910190850711, 3, [0, 3, 6, 9], 32⟩,
  ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨17918747296279, 3, [0, 7, 8, 9], 29⟩, ⟨22299647427223, 3, [0, 3, 5, 8], 32⟩, ⟨26697660449431, 3, [3, 8, 9], 23⟩, ⟨17901567951767, 3, [0, 3, 5, 9], 37⟩
]

private theorem localIndexSound155 : checkSeedIndex localPlan155 localIndex155 = true :=
  index_of_summary_map localPlan155 (by decide +kernel)

private def localTags155 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501768587809942197289403739910779127399565844447035424, 4501768496800599000376152045404252852366799703079194651, 2496306271242809599421717316586786792493520481841516545,
  394815177795860383456768357637152622215779439585513177119, 394240474520781442370144844754783904693140441457908256785, 2298771080231360411963252728277938891658268286029926403, 4501768496800599000376152045404177440928872420400037913,
  3927078284404074089395750708776229000558616948603818002, 393570032567024347785585876679215519086121086552136941610, 394426101214341256982539065325195582106774673708666195979, 392708009671160028113454441201212367853113135182768050202,
  75651252056654786793474
]

private theorem localCoverage155 :
    indexedCliqueCoverage localPlan155 localIndex155 17901567427207 34976328147903 localTags155 = true := by decide +kernel

theorem localCovered155 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567427207 x) (upper : packedSubset x 34976328147903)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan155 localIndex155 localIndexSound155
    localCoverage155 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows155 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys156 : List Nat := []

private def localRows156 : List LiftReceipt := []

private theorem alignedRows156 :
    localRows156.map (fun row => row.record.core) = localKeys156 := by rfl

private def localPlan156 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[3]'(by decide), batch2[7]'(by decide), batch6[11]'(by decide), batch6[13]'(by decide), batch6[14]'(by decide), batch44[21]'(by decide)
]
  ears := #[]
  accepted := localKeys156.contains
  exactCore := true

private def localIndex156 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901567427103, 3, [5, 8, 9], 32⟩, ⟨17901567427151, 3, [1, 3, 5, 9], 33⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567427407, 3, [1, 5, 8, 9], 47⟩
]

private theorem localIndexSound156 : checkSeedIndex localPlan156 localIndex156 = true :=
  index_of_summary_map localPlan156 (by decide +kernel)

private def localTags156 : Array Nat :=
  #[
  4405930526064276525410379538047855047370341818032455687, 24181316024154711479011332267846658232321
]

private theorem localCoverage156 :
    indexedCliqueCoverage localPlan156 localIndex156 17901567427143 34976328147967 localTags156 = true := by decide +kernel

theorem localCovered156 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567427143 x) (upper : packedSubset x 34976328147967)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan156 localIndex156 localIndexSound156
    localCoverage156 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows156 kept (equal rfl ▸ correct) noClique

private def localKeys157 : List Nat := [17901567431183, 17901567431191, 17901567431319, 17901567431447, 17901567431575, 17910157365783, 17910157365911, 17910157366039, 17910157366167, 22299613942287, 22299613942295, 22299613942423, 22299613942551, 22299613942679, 22308203876887, 22308203877015, 22308203877143, 22308203877271]

private def localRows157 : List LiftReceipt := [liftRows81[16]'(by decide), liftRows81[12]'(by decide), liftRows81[22]'(by decide), liftRows81[18]'(by decide), liftRows81[26]'(by decide), liftRows81[14]'(by decide), liftRows81[24]'(by decide), liftRows81[20]'(by decide), liftRows81[28]'(by decide), liftRows81[17]'(by decide), liftRows81[13]'(by decide), liftRows81[23]'(by decide), liftRows81[19]'(by decide), liftRows81[27]'(by decide), liftRows81[15]'(by decide), liftRows81[25]'(by decide), liftRows81[21]'(by decide), liftRows81[29]'(by decide)]

private theorem alignedRows157 :
    localRows157.map (fun row => row.record.core) = localKeys157 := by rfl

private def localPlan157 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[33]'(by decide), batch0[59]'(by decide), batch1[18]'(by decide), batch1[29]'(by decide), batch1[33]'(by decide), batch1[50]'(by decide),
  batch2[2]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch2[26]'(by decide), batch2[27]'(by decide), batch2[28]'(by decide),
  batch2[34]'(by decide), batch2[60]'(by decide), batch3[2]'(by decide), batch3[30]'(by decide), batch3[38]'(by decide), batch3[45]'(by decide),
  batch6[11]'(by decide), batch6[20]'(by decide), batch6[30]'(by decide), batch6[50]'(by decide), batch6[57]'(by decide), batch7[7]'(by decide),
  batch7[10]'(by decide), batch7[11]'(by decide), batch8[15]'(by decide), batch8[16]'(by decide), batch9[8]'(by decide), batch9[12]'(by decide),
  batch9[50]'(by decide), batch15[22]'(by decide), batch15[42]'(by decide), batch15[44]'(by decide), batch15[48]'(by decide), batch15[49]'(by decide),
  batch17[42]'(by decide), batch17[43]'(by decide), batch17[52]'(by decide), batch17[53]'(by decide), batch19[51]'(by decide), batch27[30]'(by decide),
  batch27[45]'(by decide), batch27[47]'(by decide), batch27[50]'(by decide), batch27[51]'(by decide), batch28[19]'(by decide), batch30[32]'(by decide),
  batch30[33]'(by decide), batch31[2]'(by decide), batch31[5]'(by decide), batch33[37]'(by decide), batch38[56]'(by decide), batch39[2]'(by decide),
  batch41[7]'(by decide), batch41[13]'(by decide), batch41[18]'(by decide), batch44[19]'(by decide), batch44[25]'(by decide), batch44[26]'(by decide),
  batch44[27]'(by decide), batch44[28]'(by decide), batch44[33]'(by decide), batch45[2]'(by decide), batch45[6]'(by decide), batch45[9]'(by decide),
  batch45[10]'(by decide), batch62[6]'(by decide), batch62[14]'(by decide), batch62[15]'(by decide), batch62[38]'(by decide), batch85[52]'(by decide),
  batch85[54]'(by decide), batch88[46]'(by decide), batch89[24]'(by decide)
]
  ears := #[]
  accepted := localKeys157.contains
  exactCore := true

private def localIndex157 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626147343, 3, [9], 29⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩, ⟨20100582294031, 3, [2, 3, 8], 19⟩, ⟨26697652060687, 3, [1, 5, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩,
  ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042703, 3, [3, 5, 6, 7], 43⟩, ⟨17901559046703, 2, [0, 1, 4, 5, 9], 28⟩,
  ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901559562799, 2, [1, 3, 4, 5, 7], 26⟩, ⟨17901559566863, 3, [1, 3, 5, 9], 29⟩,
  ⟨17901567427103, 3, [5, 8, 9], 32⟩, ⟨17901567435279, 2, [1, 4, 5, 9], 28⟩, ⟨17901567889943, 3, [0, 3, 5, 9], 33⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩,
  ⟨17901575819791, 3, [4, 5, 9], 39⟩, ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901592597007, 2, [1, 3, 5, 9], 24⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626151447, 3, [0, 3, 4, 9], 24⟩,
  ⟨17901634535959, 3, [3, 6, 8, 9], 25⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903706526223, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17903706526231, 3, [0, 7, 9], 23⟩,
  ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905854009871, 2, [0, 1, 3, 7, 9], 21⟩, ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩, ⟨17910148977167, 3, [1, 6, 7, 9], 35⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩,
  ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18176436949519, 3, [0, 4, 7], 24⟩, ⟨18451314856471, 3, [0, 4, 9], 19⟩, ⟨18451323179543, 3, [4, 8, 9], 20⟩, ⟨19001070670351, 2, [1, 3, 5, 9], 17⟩,
  ⟨19001070670359, 3, [0, 3, 8], 19⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨19001079054871, 3, [0, 3, 8, 9], 36⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩,
  ⟨17901559038623, 3, [1, 2, 5, 9], 42⟩, ⟨17901559042895, 3, [1, 5, 6, 7], 35⟩, ⟨17901559050807, 3, [0, 4, 5], 30⟩, ⟨17901567373975, 2, [0, 3, 4, 6, 9], 29⟩, ⟨17901567431215, 3, [1, 5, 8, 9], 27⟩, ⟨17901567431223, 3, [0, 4, 5, 9], 29⟩,
  ⟨17901567431247, 3, [1, 5, 8, 9], 43⟩, ⟨17901567431439, 3, [3, 4, 5, 9], 33⟩, ⟨17901567439383, 3, [0, 4, 6, 9], 32⟩, ⟨17901567628055, 3, [0, 4, 5, 9], 32⟩, ⟨17901567689263, 3, [1, 5, 8, 9], 31⟩, ⟨17901567693327, 3, [1, 5, 8, 9], 34⟩,
  ⟨17901567693335, 3, [0, 4, 5, 9], 29⟩, ⟨17918738846615, 3, [0, 5, 6, 7], 25⟩, ⟨17918738911895, 3, [0, 3, 7, 9], 25⟩, ⟨17918738912023, 3, [0, 3, 7, 9], 23⟩, ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩, ⟨26697660449431, 3, [3, 8, 9], 23⟩,
  ⟨26697660453399, 3, [0, 6, 8], 15⟩, ⟨31095698575895, 3, [0, 6, 8], 19⟩, ⟨17901567431479, 3, [0, 5, 6, 9], 31⟩
]

private theorem localIndexSound157 : checkSeedIndex localPlan157 localIndex157 = true :=
  index_of_summary_map localPlan157 (by decide +kernel)

private def localTags157 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 399215157087099948490395670960717758582947668783546695706, 4022860717232131899340710302330663605217987466437263403, 395677235859488356869122064589822070871593990136752177195,
  1245159934552337206686320689255344414011606519609233437, 3927078284404074068174510350563953649944489787382759442, 396156085178366909527929877551697254885861818656470269994, 397874182566238921997052245228885936802302615236225667110,
  2298771080231360411963252728277938891661927482474369040, 4501768496800599000376152045404177440928872420400037913, 3927078284404074089629406365065695410935097760093507637, 395868841646543594144289118099645420361092428996924866602,
  772260480873122936858134930504622313656169810012016673, 3065036388862362857052744223633632370134420816694345731, 399119376115797234101542977161521974094379372149282570273, 392702051038419920842372696095328944553730818278463377459,
  394432065693578538138517159905583822997820909909879750699, 1245159935487556992208527166448324343795301379501592591, 3927078284404074068174510350563953649944489787382759442, 3262637347915815751124828389164349249246809548403703850,
  397018186994292414930331461166972601381931598198763683879, 389119056389557879125680484321955968216265158778097706, 4405930526064296261818818056261009537620544415660904458, 24181352370628862035376053669288685801480
]

private theorem localCoverage157 :
    indexedCliqueCoverage localPlan157 localIndex157 17901567431175 34976328152063 localTags157 = true := by decide +kernel

theorem localCovered157 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567431175 x) (upper : packedSubset x 34976328152063)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan157 localIndex157 localIndexSound157
    localCoverage157 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows157 kept (equal rfl ▸ correct) noClique

private def localKeys158 : List Nat := [17901567429143, 17901567429399, 17901567433239, 17901567691287, 17905862396439, 17905862396695, 17910157363735, 17910157367831]

private def localRows158 : List LiftReceipt := [liftRows81[30]'(by decide), liftRows82[2]'(by decide), liftRows82[4]'(by decide), liftRows82[1]'(by decide), liftRows82[0]'(by decide), liftRows82[3]'(by decide), liftRows81[31]'(by decide), liftRows82[5]'(by decide)]

private theorem alignedRows158 :
    localRows158.map (fun row => row.record.core) = localKeys158 := by rfl

private def localPlan158 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide), batch2[2]'(by decide), batch2[3]'(by decide),
  batch2[7]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide), batch3[22]'(by decide),
  batch3[25]'(by decide), batch3[31]'(by decide), batch6[19]'(by decide), batch6[24]'(by decide), batch6[29]'(by decide), batch6[55]'(by decide),
  batch6[59]'(by decide), batch7[22]'(by decide), batch7[51]'(by decide), batch7[53]'(by decide), batch8[14]'(by decide), batch9[8]'(by decide),
  batch9[50]'(by decide), batch15[28]'(by decide), batch15[47]'(by decide), batch17[43]'(by decide), batch17[44]'(by decide), batch17[59]'(by decide),
  batch20[2]'(by decide), batch21[12]'(by decide), batch21[16]'(by decide), batch22[22]'(by decide), batch27[37]'(by decide), batch27[47]'(by decide),
  batch27[49]'(by decide), batch30[33]'(by decide), batch31[5]'(by decide), batch33[37]'(by decide), batch33[54]'(by decide), batch34[5]'(by decide),
  batch34[7]'(by decide), batch37[46]'(by decide), batch37[47]'(by decide), batch39[2]'(by decide), batch39[10]'(by decide), batch41[10]'(by decide),
  batch44[20]'(by decide), batch44[23]'(by decide), batch44[24]'(by decide), batch44[31]'(by decide), batch44[32]'(by decide), batch45[2]'(by decide),
  batch45[10]'(by decide), batch47[43]'(by decide), batch59[62]'(by decide), batch62[16]'(by decide), batch62[36]'(by decide), batch62[37]'(by decide),
  batch81[1]'(by decide), batch81[41]'(by decide), batch81[44]'(by decide), batch85[21]'(by decide), batch85[53]'(by decide), batch89[23]'(by decide),
  batch89[25]'(by decide), batch89[26]'(by decide), batch89[40]'(by decide)
]
  ears := #[]
  accepted := localKeys158.contains
  exactCore := true

private def localIndex158 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩,
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17901567623831, 3, [3, 4, 5, 9], 29⟩, ⟨17901567887895, 3, [3, 5, 6, 9], 29⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩,
  ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901584140823, 3, [0, 6, 8, 9], 26⟩, ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩,
  ⟨17901634535959, 3, [3, 6, 8, 9], 25⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩,
  ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17914443940375, 3, [0, 3, 7, 9], 29⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩,
  ⟨18451314854423, 3, [0, 7, 8], 22⟩, ⟨19001070670359, 3, [0, 3, 8], 19⟩, ⟨19001079054871, 3, [0, 3, 8, 9], 36⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩,
  ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900453399, 3, [3, 5, 9], 19⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩,
  ⟨17901567375895, 3, [0, 4, 6, 9], 30⟩, ⟨17901567429175, 3, [0, 4, 5, 9], 29⟩, ⟨17901567429271, 3, [0, 3, 4, 5], 24⟩, ⟨17901567435415, 3, [3, 4, 6, 9], 34⟩, ⟨17901567437335, 3, [3, 4, 6, 9], 29⟩, ⟨17901567628055, 3, [0, 4, 5, 9], 32⟩,
  ⟨17901567693335, 3, [0, 4, 5, 9], 29⟩, ⟨17901626088215, 3, [0, 3, 4, 9], 31⟩, ⟨17910148975383, 3, [0, 3, 4, 7], 25⟩, ⟨17918738913815, 3, [0, 3, 7, 9], 29⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩,
  ⟨22299605555735, 3, [0, 3, 7, 8], 20⟩, ⟨22299613874967, 3, [0, 3, 8, 9], 17⟩, ⟨22299613940247, 3, [0, 3, 8, 9], 17⟩, ⟨26697652066839, 2, [0, 3, 4, 8, 9], 15⟩, ⟨26697660451351, 3, [3, 8, 9], 23⟩, ⟨17901567429431, 3, [0, 5, 6, 9], 37⟩,
  ⟨17901567433367, 3, [0, 3, 6, 9], 36⟩, ⟨17901567433495, 3, [0, 3, 6, 9], 23⟩, ⟨17901567691543, 3, [0, 4, 5, 9], 29⟩
]

private theorem localIndexSound158 : checkSeedIndex localPlan158 localIndex158 = true :=
  index_of_summary_map localPlan158 (by decide +kernel)

private def localTags158 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 4118643150060188369397556852834479765134166685183250496, 3927078284404074068174837013235880528430361348271046703,
  394623626174774340235985522116952509745795227114340548650, 3735507572652208823695905100241729135252990660787310614, 395198360232242285159892931159906615369409890089081307176, 293349777031648465993216638747816871609674099238506525,
  3160818821779622307883271846162057882137265992555692036, 395677234397340003031681360398163129166942703136633454626, 396443492307072960972249974649305476346732860957349384250, 392612287160010608658751579735500258481485788331448340521,
  2394559359065967566777140790297240270102682377667612737, 383128361267338426503705995837604022733391590467960858, 383128361222738275942177621426060259823408622590689326, 670475569723398789340893010102199864424074048212172846,
  2969248110027757063383897408405693854028420031537414152, 396060390436081714338696743365627023471862597427121946656, 398071704513170925324527317403520040337874924108901388325, 396922410407695299525724473441854053084584610526000451623,
  478972085685111512753108841421569643546807519918817293, 397592834823588870390470981276456712052823345014464708621, 398640469796903860503682344753091992741244524588101079062, 4405930526064278226848178949663911151137820035351187465,
  34730142091176735984019801875554258259974
]

private theorem localCoverage158 :
    indexedCliqueCoverage localPlan158 localIndex158 17901567429127 34976328154111 localTags158 = true := by decide +kernel

theorem localCovered158 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567429127 x) (upper : packedSubset x 34976328154111)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan158 localIndex158 localIndexSound158
    localCoverage158 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows158 kept (equal rfl ▸ correct) noClique

private def localKeys159 : List Nat := []

private def localRows159 : List LiftReceipt := []

private theorem alignedRows159 :
    localRows159.map (fun row => row.record.core) = localKeys159 := by rfl

private def localPlan159 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[3]'(by decide), batch2[7]'(by decide), batch2[8]'(by decide), batch2[10]'(by decide), batch2[11]'(by decide), batch2[12]'(by decide),
  batch2[14]'(by decide), batch2[15]'(by decide), batch2[18]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide), batch3[44]'(by decide),
  batch6[17]'(by decide), batch6[18]'(by decide), batch6[19]'(by decide), batch6[20]'(by decide), batch7[52]'(by decide), batch41[7]'(by decide),
  batch41[8]'(by decide), batch44[22]'(by decide), batch44[27]'(by decide), batch44[29]'(by decide)
]
  ears := #[]
  accepted := localKeys159.contains
  exactCore := true

private def localIndex159 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039519, 3, [1, 5, 9], 33⟩, ⟨17901559039567, 2, [1, 2, 3, 5, 9], 30⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039631, 3, [3, 5, 6, 7], 43⟩,
  ⟨17901559039759, 3, [3, 5, 6, 7], 39⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559563791, 2, [1, 2, 3, 5, 9], 26⟩,
  ⟨17901567428111, 3, [1, 3, 8, 9], 26⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17901567435279, 2, [1, 4, 5, 9], 28⟩, ⟨17901584204303, 3, [4, 5, 9], 39⟩, ⟨17901559038623, 3, [1, 2, 5, 9], 42⟩,
  ⟨17901559039823, 3, [1, 2, 5, 9], 35⟩, ⟨17901567428143, 3, [1, 3, 8, 9], 34⟩, ⟨17901567431247, 3, [1, 5, 8, 9], 43⟩, ⟨17901567432207, 3, [1, 3, 8, 9], 29⟩
]

private theorem localIndexSound159 : checkSeedIndex localPlan159 localIndex159 = true :=
  index_of_summary_map localPlan159 (by decide +kernel)

private def localTags159 : Array Nat :=
  #[
  1245159934552322553209394579105182725462374431169708043, 392516434575193161584731426672698183435076737312872398866, 393564078317785603660370319591759891293605540240239624195, 766258092334255067085931602661566384949949844557201412,
  394048903718375653054923637773588359291222520219572633603, 383128269899792550894314210846188701901505957231525896, 4405930526064276525493781677868409503252502187399249966, 392516414022581079081177832241493302064521748985275486215,
  4405930526062884749283119703128754453654145276425011203, 574703368098132181281658863903186026430443936598462468, 393282664716952532611161974432872241200089795414861545479, 676473662492034060297572250861653029097577804892143624,
  9488323022203286053475700179276293123793236126815420424, 87
]

private theorem localCoverage159 :
    indexedCliqueCoverage localPlan159 localIndex159 17901567428103 34976328155135 localTags159 = true := by decide +kernel

theorem localCovered159 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567428103 x) (upper : packedSubset x 34976328155135)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan159 localIndex159 localIndexSound159
    localCoverage159 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows159 kept (equal rfl ▸ correct) noClique

private def localKeys160 : List Nat := [17901567558159, 17901567558167, 17901567558199, 17901567558423, 17901567558455, 17901567820311, 17901567820567, 17905862525463, 17905862525495, 17905862525719, 17905862525751, 22299614069263, 22299614069271]

private def localRows160 : List LiftReceipt := [liftRows82[12]'(by decide), liftRows82[6]'(by decide), liftRows82[10]'(by decide), liftRows82[14]'(by decide), liftRows82[17]'(by decide), liftRows82[9]'(by decide), liftRows82[16]'(by decide), liftRows82[8]'(by decide), liftRows82[11]'(by decide), liftRows82[15]'(by decide), liftRows82[18]'(by decide), liftRows82[13]'(by decide), liftRows82[7]'(by decide)]

private theorem alignedRows160 :
    localRows160.map (fun row => row.record.core) = localKeys160 := by rfl

private def localPlan160 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[33]'(by decide), batch0[34]'(by decide), batch0[54]'(by decide), batch0[59]'(by decide), batch1[18]'(by decide), batch1[29]'(by decide),
  batch2[2]'(by decide), batch2[3]'(by decide), batch2[5]'(by decide), batch2[7]'(by decide), batch2[28]'(by decide), batch2[34]'(by decide),
  batch3[18]'(by decide), batch6[11]'(by decide), batch6[13]'(by decide), batch6[14]'(by decide), batch6[15]'(by decide), batch6[16]'(by decide),
  batch6[20]'(by decide), batch6[32]'(by decide), batch7[6]'(by decide), batch7[7]'(by decide), batch7[18]'(by decide), batch7[53]'(by decide),
  batch8[8]'(by decide), batch8[22]'(by decide), batch8[23]'(by decide), batch8[48]'(by decide), batch9[7]'(by decide), batch9[18]'(by decide),
  batch9[23]'(by decide), batch15[20]'(by decide), batch15[39]'(by decide), batch15[43]'(by decide), batch15[44]'(by decide), batch15[58]'(by decide),
  batch15[59]'(by decide), batch17[50]'(by decide), batch17[58]'(by decide), batch17[62]'(by decide), batch18[20]'(by decide), batch19[48]'(by decide),
  batch19[60]'(by decide), batch19[61]'(by decide), batch21[38]'(by decide), batch27[47]'(by decide), batch27[60]'(by decide), batch27[61]'(by decide),
  batch30[28]'(by decide), batch30[39]'(by decide), batch30[43]'(by decide), batch31[4]'(by decide), batch33[34]'(by decide), batch33[47]'(by decide),
  batch33[54]'(by decide), batch34[5]'(by decide), batch37[46]'(by decide), batch37[50]'(by decide), batch39[1]'(by decide), batch39[2]'(by decide),
  batch39[6]'(by decide), batch39[10]'(by decide), batch41[7]'(by decide), batch44[21]'(by decide), batch44[30]'(by decide), batch44[31]'(by decide),
  batch44[45]'(by decide), batch44[58]'(by decide), batch44[59]'(by decide), batch44[61]'(by decide), batch45[6]'(by decide), batch45[8]'(by decide),
  batch45[17]'(by decide), batch45[22]'(by decide), batch45[24]'(by decide), batch45[27]'(by decide), batch45[29]'(by decide), batch46[15]'(by decide),
  batch58[52]'(by decide), batch62[33]'(by decide), batch62[40]'(by decide), batch81[43]'(by decide), batch81[45]'(by decide), batch81[47]'(by decide),
  batch89[39]'(by decide), batch89[45]'(by decide), batch89[48]'(by decide), batch89[49]'(by decide), batch97[27]'(by decide), batch98[0]'(by decide)
]
  ears := #[]
  accepted := localKeys160.contains
  exactCore := true

private def localIndex160 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626147343, 3, [9], 29⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩, ⟨20100582294031, 3, [2, 3, 8], 19⟩, ⟨26697652060687, 3, [1, 5, 8], 17⟩,
  ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038767, 2, [0, 1, 3, 5, 9], 29⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559046703, 2, [0, 1, 4, 5, 9], 28⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩,
  ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901567427103, 3, [5, 8, 9], 32⟩, ⟨17901567427151, 3, [1, 3, 5, 9], 33⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567427215, 3, [3, 5, 8, 9], 46⟩, ⟨17901567427343, 3, [0, 1, 3, 9], 21⟩,
  ⟨17901567435279, 2, [1, 4, 5, 9], 28⟩, ⟨17901567951375, 3, [1, 5, 8, 9], 39⟩, ⟨17901575815951, 3, [4, 5, 9], 39⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901575946767, 3, [4, 5, 8], 32⟩, ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩,
  ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901592723983, 3, [3, 5, 9], 25⟩, ⟨17901592723991, 3, [0, 3, 5, 9], 37⟩, ⟨17901600981519, 3, [3, 5, 8, 9], 39⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩,
  ⟨17901626278423, 3, [4, 5, 6, 9], 35⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706522383, 2, [1, 3, 5, 7, 9], 22⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903706653199, 3, [1, 5, 7, 9], 31⟩,
  ⟨17903706653207, 3, [0, 5, 7, 9], 25⟩, ⟨17905854006031, 3, [1, 3, 5, 9], 37⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17905862853143, 3, [0, 3, 5, 9], 33⟩, ⟨17910148973327, 3, [5, 7, 9], 31⟩,
  ⟨17910149104143, 2, [0, 1, 3, 7, 9], 20⟩, ⟨17910149104151, 3, [0, 3, 7, 9], 37⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451314983439, 3, [5, 7, 8], 32⟩, ⟨18451314983447, 3, [0, 5, 8, 9], 21⟩,
  ⟨19001070666295, 3, [0, 5, 7], 25⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070797335, 3, [0, 3, 5, 7], 25⟩, ⟨19001079054863, 2, [1, 3, 5, 9], 17⟩, ⟨20100582294071, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100582425111, 3, [4, 7, 8], 18⟩,
  ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩, ⟨26697652060727, 3, [0, 7, 8], 17⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩,
  ⟨26697652191767, 3, [0, 5, 8], 15⟩, ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩, ⟨17901559038623, 3, [1, 2, 5, 9], 42⟩, ⟨17901567427407, 3, [1, 5, 8, 9], 47⟩, ⟨17901567435319, 2, [0, 1, 3, 4, 9], 29⟩, ⟨17901567435415, 3, [3, 4, 6, 9], 34⟩,
  ⟨17901567493015, 3, [0, 3, 5, 9], 35⟩, ⟨17901567558191, 3, [1, 5, 8, 9], 28⟩, ⟨17901567558295, 3, [0, 3, 5, 9], 27⟩, ⟨17901567566359, 3, [4, 5, 6, 9], 31⟩, ⟨17901567689263, 3, [1, 5, 8, 9], 31⟩, ⟨17901567689487, 2, [0, 1, 3, 5, 9], 28⟩,
  ⟨17901567820303, 3, [1, 5, 8, 9], 31⟩, ⟨17901567951415, 3, [0, 3, 5, 9], 23⟩, ⟨17901567951639, 3, [0, 3, 5, 9], 25⟩, ⟨17901568082455, 3, [0, 3, 5, 9], 17⟩, ⟨17901568148247, 3, [0, 3, 5, 9], 29⟩, ⟨17901576340023, 3, [0, 5, 7], 28⟩,
  ⟨17905862394383, 3, [1, 5, 9], 26⟩, ⟨17918739300887, 3, [0, 5, 7, 9], 23⟩, ⟨17918747296279, 3, [0, 7, 8, 9], 29⟩, ⟨22299613938231, 3, [0, 5, 8, 9], 28⟩, ⟨22299614135063, 3, [0, 5, 8, 9], 27⟩, ⟨22299614200343, 3, [0, 5, 8, 9], 20⟩,
  ⟨17901567689527, 3, [0, 4, 5, 9], 33⟩, ⟨17901567951671, 3, [0, 3, 5, 9], 35⟩, ⟨17901568082583, 3, [0, 3, 5, 9], 29⟩, ⟨17901568344599, 3, [0, 3, 5, 9], 29⟩, ⟨22299614069527, 3, [0, 5, 8, 9], 29⟩, ⟨26701946962455, 3, [0, 2, 5, 8], 22⟩
]

private theorem localIndexSound160 : checkSeedIndex localPlan160 localIndex160 = true :=
  index_of_summary_map localPlan160 (by decide +kernel)

private def localTags160 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 398065785431450531846626910690355026695233614441908994074, 3831295851486814638669074648656724881110400068540629035, 395773022677022032038659191998349660791656728013801390121,
  3831295851486814617343983044943342565509500500742639646, 394527845203425621712808931279554162408877215207551336489, 4022860717232131899340382847367440085295850725666455571, 392420678449952106930561233351627783907816928091460010027,
  3065036388862362857052744223633632371305374488360063002, 396922407486208489127575232716401008434849473493238677537, 397874223488842295739332117311961238047281289691338379311, 2394559450500418740367664408269744984017695152413085753,
  389203734839082685453923476829430933806987841302888474, 3735507572652208823695905100241729135252973076922302469, 396730844080381440274125216347592603217263082427562655784, 1724076574742094332418014968666691755893078293360545795,
  2298771080231360411963252728277938891660520103296241731, 4501768496800599000376152045404177440928872420400037913, 3927078284404074068174835745594951835887055687120326715, 395102542723553341091782455720547951456639053748348059690,
  2394559359067362405534623933793752623246532869713367066, 397970004460146413792979514001158132371257443246772518938, 399604229374946477010898249134170945144074926209159794770, 3735507572652208823695905100241729135252973076922306571,
  396443490936871970003438068949504219747454886141485449256, 396922407485650970837894334058801078941407871887357378593, 478910794117722524216974378648310330149195052516905005, 395868800723916529901103842422600476761925401179155726349,
  383128269901188410441776746245918268015476349268398113, 393851359940019058662338519775965452526124750520585617454, 383128269899792572453050923540589847583412214351204365, 287354698675648948209453767517868855157571881872064558,
  1310873738719435554820
]

private theorem localCoverage160 :
    indexedCliqueCoverage localPlan160 localIndex160 17901567558151 34976328279039 localTags160 = true := by decide +kernel

theorem localCovered160 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567558151 x) (upper : packedSubset x 34976328279039)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan160 localIndex160 localIndexSound160
    localCoverage160 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows160 kept (equal rfl ▸ correct) noClique

private def localKeys161 : List Nat := [17901567562255, 17901567562263, 22299614073359, 22299614073367]

private def localRows161 : List LiftReceipt := [liftRows82[21]'(by decide), liftRows82[19]'(by decide), liftRows82[22]'(by decide), liftRows82[20]'(by decide)]

private theorem alignedRows161 :
    localRows161.map (fun row => row.record.core) = localKeys161 := by rfl

private def localPlan161 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[33]'(by decide), batch0[59]'(by decide), batch1[18]'(by decide), batch1[29]'(by decide), batch2[7]'(by decide), batch2[26]'(by decide),
  batch2[27]'(by decide), batch2[34]'(by decide), batch3[45]'(by decide), batch6[11]'(by decide), batch6[20]'(by decide), batch6[30]'(by decide),
  batch7[7]'(by decide), batch7[10]'(by decide), batch7[11]'(by decide), batch8[15]'(by decide), batch8[16]'(by decide), batch9[23]'(by decide),
  batch15[48]'(by decide), batch15[59]'(by decide), batch17[52]'(by decide), batch17[53]'(by decide), batch19[51]'(by decide), batch19[58]'(by decide),
  batch27[50]'(by decide), batch27[58]'(by decide), batch30[32]'(by decide), batch30[33]'(by decide), batch33[37]'(by decide), batch41[7]'(by decide),
  batch41[13]'(by decide), batch41[61]'(by decide), batch44[26]'(by decide), batch44[27]'(by decide), batch44[28]'(by decide), batch44[30]'(by decide),
  batch44[33]'(by decide), batch45[2]'(by decide), batch45[9]'(by decide), batch45[10]'(by decide), batch62[26]'(by decide), batch88[46]'(by decide),
  batch89[30]'(by decide), batch89[35]'(by decide), batch89[36]'(by decide), batch97[51]'(by decide), batch98[29]'(by decide)
]
  ears := #[]
  accepted := localKeys161.contains
  exactCore := true

private def localIndex161 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626147343, 3, [9], 29⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩, ⟨20100582294031, 3, [2, 3, 8], 19⟩, ⟨26697652060687, 3, [1, 5, 8], 17⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901559042703, 3, [3, 5, 6, 7], 43⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559566863, 3, [1, 3, 5, 9], 29⟩, ⟨17901567427103, 3, [5, 8, 9], 32⟩, ⟨17901567435279, 2, [1, 4, 5, 9], 28⟩, ⟨17901567889943, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901575819791, 3, [4, 5, 9], 39⟩, ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901592597007, 2, [1, 3, 5, 9], 24⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩, ⟨17901626278423, 3, [4, 5, 6, 9], 35⟩,
  ⟨17903706526223, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17903706653207, 3, [0, 5, 7, 9], 25⟩, ⟨17905854009871, 2, [0, 1, 3, 7, 9], 21⟩, ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩, ⟨17910148977167, 3, [1, 6, 7, 9], 35⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩,
  ⟨18176436949519, 3, [0, 4, 7], 24⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨19001070670351, 2, [1, 3, 5, 9], 17⟩, ⟨19001070670359, 3, [0, 3, 8], 19⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨17901559038623, 3, [1, 2, 5, 9], 42⟩,
  ⟨17901559042895, 3, [1, 5, 6, 7], 35⟩, ⟨17901559173783, 3, [0, 3, 5, 9], 33⟩, ⟨17901567431223, 3, [0, 4, 5, 9], 29⟩, ⟨17901567431247, 3, [1, 5, 8, 9], 43⟩, ⟨17901567431439, 3, [3, 4, 5, 9], 33⟩, ⟨17901567435319, 2, [0, 1, 3, 4, 9], 29⟩,
  ⟨17901567439383, 3, [0, 4, 6, 9], 32⟩, ⟨17901567628055, 3, [0, 4, 5, 9], 32⟩, ⟨17901567693327, 3, [1, 5, 8, 9], 34⟩, ⟨17901567693335, 3, [0, 4, 5, 9], 29⟩, ⟨17918739042839, 3, [0, 5, 7, 9], 33⟩, ⟨31095698575895, 3, [0, 6, 8], 19⟩,
  ⟨17901567496991, 3, [1, 5, 6, 9], 34⟩, ⟨17901567562287, 3, [1, 5, 8, 9], 31⟩, ⟨17901567562519, 3, [0, 5, 6, 9], 27⟩, ⟨26697652195863, 3, [0, 5, 9], 17⟩, ⟨17901567431479, 3, [0, 4, 5, 9], 37⟩
]

private theorem localIndexSound161 : checkSeedIndex localPlan161 localIndex161 = true :=
  index_of_summary_map localPlan161 (by decide +kernel)

private def localTags161 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 396629070861888761041915960352401611835591046514861867034, 393857365250536746057643283917387155026218528022090154027, 1245159934552330039837177325394507936803455230947299342,
  3927078284404074068174510350563953649944489787382759442, 394432027694446762512376419343614709957971013846761668650, 383128361267351697303133563475817435520255684743663636, 396730779775045324368728769610124388041424010221246021678,
  293371699644002322410476857532552885012450895953264644, 392797830547352659231190821955799771733845677621835071492, 395485624133943973183245936883129138228708630341659856929, 71
]

private theorem localCoverage161 :
    indexedCliqueCoverage localPlan161 localIndex161 17901567562247 34976328283135 localTags161 = true := by decide +kernel

theorem localCovered161 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567562247 x) (upper : packedSubset x 34976328283135)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan161 localIndex161 localIndexSound161
    localCoverage161 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows161 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys162 : List Nat := [17901567560215, 17901567560471, 17905862527511, 17905862527767]

private def localRows162 : List LiftReceipt := [liftRows82[23]'(by decide), liftRows82[25]'(by decide), liftRows82[24]'(by decide), liftRows82[26]'(by decide)]

private theorem alignedRows162 :
    localRows162.map (fun row => row.record.core) = localKeys162 := by rfl

private def localPlan162 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide), batch2[7]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide),
  batch2[20]'(by decide), batch2[21]'(by decide), batch3[25]'(by decide), batch3[51]'(by decide), batch6[19]'(by decide), batch6[55]'(by decide),
  batch7[17]'(by decide), batch8[14]'(by decide), batch9[18]'(by decide), batch9[20]'(by decide), batch15[28]'(by decide), batch15[47]'(by decide),
  batch17[59]'(by decide), batch19[61]'(by decide), batch21[38]'(by decide), batch22[22]'(by decide), batch27[47]'(by decide), batch27[49]'(by decide),
  batch30[39]'(by decide), batch30[40]'(by decide), batch30[43]'(by decide), batch33[45]'(by decide), batch34[5]'(by decide), batch34[7]'(by decide),
  batch37[46]'(by decide), batch37[47]'(by decide), batch39[2]'(by decide), batch41[10]'(by decide), batch44[23]'(by decide), batch44[56]'(by decide),
  batch62[37]'(by decide), batch81[44]'(by decide), batch85[25]'(by decide), batch89[23]'(by decide), batch89[34]'(by decide), batch89[40]'(by decide),
  batch89[43]'(by decide), batch97[27]'(by decide)
]
  ears := #[]
  accepted := localKeys162.contains
  exactCore := true

private def localIndex162 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩,
  ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩,
  ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17910149104151, 3, [0, 3, 7, 9], 37⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451314854423, 3, [0, 7, 8], 22⟩,
  ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩, ⟨19001070797335, 3, [0, 3, 5, 7], 25⟩, ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩,
  ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900453399, 3, [3, 5, 9], 19⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901567429175, 3, [0, 4, 5, 9], 29⟩, ⟨17901567502871, 3, [4, 5, 6, 9], 30⟩,
  ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨22299613940247, 3, [0, 3, 8, 9], 17⟩, ⟨26697652128279, 3, [0, 3, 8, 9], 21⟩, ⟨17901567429431, 3, [0, 5, 6, 9], 37⟩, ⟨17901567560343, 3, [0, 3, 5, 9], 33⟩, ⟨17901567691543, 3, [0, 4, 5, 9], 29⟩,
  ⟨17901567822359, 3, [0, 4, 5, 9], 22⟩, ⟨22299614069527, 3, [0, 5, 8, 9], 29⟩
]

private theorem localIndexSound162 : checkSeedIndex localPlan162 localIndex162 = true :=
  index_of_summary_map localPlan162 (by decide +kernel)

private def localTags162 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 3927078284404074068174833844109379681150911275944185894, 393761584279232628003995886119000821279609862512226009130,
  394144744610957001516061118189336461287639449954151043085, 392414823674280053282233834611062841843863331128271245330, 2969248110027757063383897408405693854028420031537418250, 395006774905517258022071321004431422464861280923082096672,
  4501768496800599000376152045404177442078152295519227928, 393091108710960170789842501254477344269169175925366853664, 392899589061290092316368363403754331904183156354698510355, 392707975966124549627471432891439637494236735064642945027,
  6806449979770634208531042554638304015098719088945659907, 150
]

private theorem localCoverage162 :
    indexedCliqueCoverage localPlan162 localIndex162 17901567560199 34976328285183 localTags162 = true := by decide +kernel

theorem localCovered162 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567560199 x) (upper : packedSubset x 34976328285183)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan162 localIndex162 localIndexSound162
    localCoverage162 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows162 kept (equal rfl ▸ correct) noClique

private def localKeys163 : List Nat := []

private def localRows163 : List LiftReceipt := []

private theorem alignedRows163 :
    localRows163.map (fun row => row.record.core) = localKeys163 := by rfl

private def localPlan163 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[8]'(by decide), batch2[10]'(by decide), batch2[11]'(by decide), batch2[12]'(by decide), batch2[14]'(by decide),
  batch2[15]'(by decide), batch2[26]'(by decide), batch6[18]'(by decide), batch6[19]'(by decide), batch41[7]'(by decide), batch41[8]'(by decide),
  batch44[27]'(by decide), batch44[60]'(by decide), batch89[30]'(by decide), batch89[37]'(by decide), batch98[28]'(by decide)
]
  ears := #[]
  accepted := localKeys163.contains
  exactCore := true

private def localIndex163 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039519, 3, [1, 5, 9], 33⟩, ⟨17901559039567, 2, [1, 2, 3, 5, 9], 30⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039631, 3, [3, 5, 6, 7], 43⟩, ⟨17901559039759, 3, [3, 5, 6, 7], 39⟩,
  ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17901559038623, 3, [1, 2, 5, 9], 42⟩, ⟨17901559039823, 3, [1, 2, 5, 9], 35⟩,
  ⟨17901567431247, 3, [1, 5, 8, 9], 43⟩, ⟨17901567559183, 3, [1, 3, 8, 9], 31⟩, ⟨17901567496991, 3, [1, 5, 6, 9], 34⟩, ⟨17901567563279, 3, [1, 3, 8, 9], 34⟩, ⟨17901567427279, 3, [1, 5, 8, 9], 47⟩
]

private theorem localIndexSound163 : checkSeedIndex localPlan163 localIndex163 = true :=
  index_of_summary_map localPlan163 (by decide +kernel)

private def localTags163 : Array Nat :=
  #[
  392420644743290057973341946577082752152785166156849479691, 393085173461265013392133336066546048233640450566861881347, 766258092512660688391809746083551182020866894085750788, 393378435457745189348488942666295894867022068499989397507,
  383128269899792550894314210865531496568595950317273096, 393665785678230494023534757907163792064102925140618641454, 393085173461265013413411368825553365945699341099100995592, 766395473711170943598566850342605025954224337506795524,
  383128269899792550894309531554941859661041135767519235, 4405930526062884770561151511448821247300040767406866478, 4405930526062884749283119069307081890606084547586625544, 51042869400766323349502214329803037282307
]

private theorem localCoverage163 :
    indexedCliqueCoverage localPlan163 localIndex163 17901567559175 34976328286207 localTags163 = true := by decide +kernel

theorem localCovered163 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567559175 x) (upper : packedSubset x 34976328286207)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan163 localIndex163 localIndexSound163
    localCoverage163 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows163 kept (equal rfl ▸ correct) noClique

private def localKeys164 : List Nat := [17901567459863, 17901567463959, 22299613970967, 22299613975063]

private def localRows164 : List LiftReceipt := [liftRows82[27]'(by decide), liftRows82[29]'(by decide), liftRows82[28]'(by decide), liftRows82[30]'(by decide)]

private theorem alignedRows164 :
    localRows164.map (fun row => row.record.core) = localKeys164 := by rfl

private def localPlan164 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[3]'(by decide), batch2[7]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide),
  batch2[26]'(by decide), batch2[27]'(by decide), batch2[41]'(by decide), batch6[11]'(by decide), batch6[14]'(by decide), batch6[19]'(by decide),
  batch6[30]'(by decide), batch7[11]'(by decide), batch7[13]'(by decide), batch8[16]'(by decide), batch8[17]'(by decide), batch9[14]'(by decide),
  batch15[52]'(by decide), batch17[53]'(by decide), batch19[54]'(by decide), batch21[37]'(by decide), batch27[54]'(by decide), batch30[33]'(by decide),
  batch31[5]'(by decide), batch33[37]'(by decide), batch33[39]'(by decide), batch39[3]'(by decide), batch41[7]'(by decide), batch41[10]'(by decide),
  batch41[24]'(by decide), batch41[25]'(by decide), batch41[27]'(by decide), batch41[28]'(by decide), batch41[30]'(by decide), batch44[27]'(by decide),
  batch44[33]'(by decide), batch44[34]'(by decide), batch44[35]'(by decide), batch44[36]'(by decide), batch44[37]'(by decide), batch44[38]'(by decide),
  batch44[39]'(by decide), batch45[10]'(by decide), batch45[12]'(by decide), batch45[25]'(by decide), batch58[50]'(by decide), batch89[27]'(by decide)
]
  ears := #[]
  accepted := localKeys164.contains
  exactCore := true

private def localIndex164 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩,
  ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042703, 3, [3, 5, 6, 7], 43⟩, ⟨17901559071375, 3, [2, 3, 5, 9], 39⟩, ⟨17901567427103, 3, [5, 8, 9], 32⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩,
  ⟨17901567889943, 3, [0, 3, 5, 9], 33⟩, ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901575848471, 3, [0, 2, 5, 9], 26⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩, ⟨17901592625687, 2, [0, 2, 3, 5, 9], 24⟩, ⟨17901626114583, 3, [9], 29⟩,
  ⟨17903706554903, 3, [0, 5, 7, 9], 31⟩, ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩, ⟨17910149005847, 3, [5, 7, 9], 23⟩, ⟨17918738874903, 3, [0, 5, 7, 9], 21⟩, ⟨18451314885143, 3, [5, 7, 8], 32⟩, ⟨19001070670359, 3, [0, 3, 8], 19⟩,
  ⟨19001079054871, 3, [0, 3, 8, 9], 36⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨20100582261271, 3, [2, 3, 8], 19⟩, ⟨26697652027927, 3, [0, 5, 8], 17⟩, ⟨17901559038623, 3, [1, 2, 5, 9], 42⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩,
  ⟨17901559071631, 3, [1, 2, 5, 9], 33⟩, ⟨17901559006103, 3, [0, 3, 5, 9], 35⟩, ⟨17901559007895, 2, [0, 2, 3, 5, 9], 31⟩, ⟨17901559008023, 3, [3, 5, 6, 7], 39⟩, ⟨17901559009943, 3, [0, 3, 5, 9], 33⟩, ⟨17901567431247, 3, [1, 5, 8, 9], 43⟩,
  ⟨17901567439383, 3, [0, 4, 6, 9], 32⟩, ⟨17901567459895, 3, [0, 5, 8, 9], 36⟩, ⟨17901567394455, 3, [0, 3, 5, 9], 33⟩, ⟨17901567460111, 3, [1, 5, 8, 9], 46⟩, ⟨17901567460119, 3, [0, 5, 8, 9], 46⟩, ⟨17901567461911, 3, [0, 3, 8, 9], 31⟩,
  ⟨17901567402519, 2, [0, 4, 5, 9], 29⟩, ⟨17901567693335, 3, [0, 4, 5, 9], 29⟩, ⟨17901567722007, 3, [0, 5, 8, 9], 31⟩, ⟨17901567918615, 3, [0, 5, 8, 9], 39⟩, ⟨17905862361623, 3, [0, 5, 9], 26⟩, ⟨17901567466007, 3, [0, 3, 8, 9], 34⟩
]

private theorem localIndexSound164 : checkSeedIndex localPlan164 localIndex164 = true :=
  index_of_summary_map localPlan164 (by decide +kernel)

private def localTags164 : Array Nat :=
  #[
  4405930526062884749282794308122010821588872357925945360, 3735507572652208823695905100241729135252973076922302469, 394432061309029022932788650277163234466464592327984349224, 389164363765453258370920755026567955762641124814229525,
  395958602600388555001555239753165366672266693453567033389, 287354606928988745499725998004702093812286826176053252, 478972085685111491453983000340980918782239163521302532, 3831295851486814617343983044943342565509482891107762189,
  394336277414654727322338893776663405944205158596538400809, 4310149646862247711502948762032541909699049708338745364, 389159888004484483919221852811081595669338741859880969, 383128269899805481629771486656195025328855756213850119,
  396245945514300909162497102761908326498830780444952625198, 392708015426668757561850224395879463562506408801090080779, 392516411100513038858370803105676183432163971536307617795, 6806451441227670049036899512040065313282623145622372355,
  395479697743867964754601481759195946238859676805589565446, 383128269899792551393094474168050568222332509972074507, 4405930526062884770571535550568753302706738613847261230, 9428329052123046104100441362435
]

private theorem localCoverage164 :
    indexedCliqueCoverage localPlan164 localIndex164 17901567394311 34976328318975 localTags164 = true := by decide +kernel

theorem localCovered164 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901567394311 x) (upper : packedSubset x 34976328318975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan164 localIndex164 localIndexSound164
    localCoverage164 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows164 kept (equal rfl ▸ correct) noClique

private def localKeys165 : List Nat := []

private def localRows165 : List LiftReceipt := []

private theorem alignedRows165 :
    localRows165.map (fun row => row.record.core) = localKeys165 := by rfl

private def localPlan165 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys165.contains
  exactCore := true

private def localIndex165 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound165 : checkSeedIndex localPlan165 localIndex165 = true :=
  index_of_summary_map localPlan165 (by decide +kernel)

private def localTags165 : Array Nat :=
  #[
  46
]

private theorem localCoverage165 :
    indexedCliqueCoverage localPlan165 localIndex165 17901563167239 34976323887655 localTags165 = true := by decide +kernel

theorem localCovered165 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563167239 x) (upper : packedSubset x 34976323887655)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan165 localIndex165 localIndexSound165
    localCoverage165 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows165 kept (equal rfl ▸ correct) noClique

private def localKeys166 : List Nat := [17901563167255, 17901579944471, 17901596721687, 17901613498903, 17901630276119, 17901647053335, 17901663830551, 17903710650903, 17903727428119, 17903744205335, 17905858134551, 17910153101847, 17910186656279, 17912300585495, 17912334139927, 19001074795031, 19001108349463, 19001141903895, 19003222278679, 19003255833111, 19009664729623, 19009698284055, 19011812213271, 19011845767703, 20100586422807, 20100653531671, 21200098050583, 22299609678359, 22299643232791, 22301757162007, 22301790716439, 22308199612951, 22308233167383, 22310347096599, 22310380651031, 23399121306135, 23399154860567, 23401268789783, 23401302344215, 23407711240727, 23407744795159, 23409858724375, 23409892278807, 24498632933911, 26697656189463, 26697672966679, 26697689743895, 26697723298327, 27797167817239]

private def localRows166 : List LiftReceipt := [liftRows82[31]'(by decide), liftRows84[11]'(by decide), liftRows83[25]'(by decide), liftRows84[15]'(by decide), liftRows83[21]'(by decide), liftRows84[14]'(by decide), liftRows84[10]'(by decide), liftRows83[13]'(by decide), liftRows84[13]'(by decide), liftRows84[2]'(by decide), liftRows83[12]'(by decide), liftRows83[8]'(by decide), liftRows83[30]'(by decide), liftRows83[17]'(by decide), liftRows84[6]'(by decide), liftRows83[4]'(by decide), liftRows83[28]'(by decide), liftRows83[24]'(by decide), liftRows83[15]'(by decide), liftRows84[4]'(by decide), liftRows83[10]'(by decide), liftRows84[0]'(by decide), liftRows83[19]'(by decide), liftRows84[8]'(by decide), liftRows83[2]'(by decide), liftRows83[23]'(by decide), liftRows83[7]'(by decide), liftRows83[1]'(by decide), liftRows83[27]'(by decide), liftRows83[14]'(by decide), liftRows84[3]'(by decide), liftRows83[9]'(by decide), liftRows83[31]'(by decide), liftRows83[18]'(by decide), liftRows84[7]'(by decide), liftRows83[6]'(by decide), liftRows83[29]'(by decide), liftRows83[16]'(by decide), liftRows84[5]'(by decide), liftRows83[11]'(by decide), liftRows84[1]'(by decide), liftRows83[20]'(by decide), liftRows84[9]'(by decide), liftRows83[3]'(by decide), liftRows83[0]'(by decide), liftRows84[12]'(by decide), liftRows83[26]'(by decide), liftRows83[22]'(by decide), liftRows83[5]'(by decide)]

private theorem alignedRows166 :
    localRows166.map (fun row => row.record.core) = localKeys166 := by rfl

private def localPlan166 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch1[12]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide),
  batch16[59]'(by decide), batch17[6]'(by decide), batch18[33]'(by decide), batch18[44]'(by decide), batch18[54]'(by decide), batch19[23]'(by decide),
  batch20[30]'(by decide), batch20[34]'(by decide), batch20[40]'(by decide), batch21[18]'(by decide), batch28[35]'(by decide), batch28[44]'(by decide),
  batch28[54]'(by decide), batch29[28]'(by decide), batch29[40]'(by decide), batch29[54]'(by decide), batch31[20]'(by decide), batch32[32]'(by decide),
  batch34[22]'(by decide), batch34[24]'(by decide), batch34[34]'(by decide), batch35[9]'(by decide), batch35[23]'(by decide), batch35[40]'(by decide),
  batch37[16]'(by decide), batch37[52]'(by decide), batch40[51]'(by decide), batch40[61]'(by decide), batch48[24]'(by decide), batch76[1]'(by decide),
  batch80[41]'(by decide), batch85[14]'(by decide), batch86[14]'(by decide), batch86[28]'(by decide), batch86[31]'(by decide), batch88[0]'(by decide),
  batch88[2]'(by decide)
]
  ears := #[]
  accepted := localKeys166.contains
  exactCore := true

private def localIndex166 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨18451318981143, 3, [0, 6, 8], 17⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17903756788247, 3, [0, 6, 9], 18⟩, ⟨17903777759767, 3, [0, 6, 9], 24⟩, ⟨17905874911767, 3, [5, 6, 9], 24⟩, ⟨17905891688983, 3, [0, 3, 5], 21⟩, ⟨17905925243415, 3, [0, 3, 6], 35⟩, ⟨17908005618199, 3, [0, 6, 7, 9], 31⟩,
  ⟨17910169879063, 3, [0, 6, 9], 21⟩, ⟨17910199239191, 2, [0, 1, 3, 4, 6], 20⟩, ⟨17910220210711, 3, [0, 3, 4, 6], 30⟩, ⟨17914448069143, 2, [0, 3, 5, 6, 9], 20⟩, ⟨18451335758359, 3, [0, 6, 8], 26⟩, ⟨18451352535575, 3, [5, 6, 8], 20⟩,
  ⟨18451386090007, 3, [0, 6, 8], 35⟩, ⟨18453466464791, 3, [0, 6, 8], 28⟩, ⟨18455613948439, 2, [0, 2, 6, 7, 8], 18⟩, ⟨18459908915735, 2, [0, 2, 6, 8, 9], 18⟩, ⟨19001091572247, 3, [0, 6, 8], 24⟩, ⟨19005369762327, 3, [0, 3, 5], 23⟩,
  ⟨20100603200023, 3, [3, 4, 8], 14⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100666114583, 3, [6, 7, 8], 19⟩, ⟨20102733906455, 3, [4, 6, 9], 28⟩, ⟨20104881390103, 2, [0, 2, 3, 6, 7], 16⟩, ⟨20109176357399, 3, [0, 3, 4, 6], 26⟩,
  ⟨22299626455575, 2, [0, 2, 3, 4, 8], 15⟩, ⟨22303904645655, 2, [0, 3, 5, 7, 8], 15⟩, ⟨28896679445015, 3, [0, 3, 8], 15⟩, ⟨31095702700567, 3, [0, 3, 8], 17⟩, ⟨17901680607767, 3, [0, 1, 3, 6], 19⟩, ⟨19001175458327, 3, [5, 6, 8], 18⟩,
  ⟨21200165159447, 3, [0, 3, 8], 19⟩, ⟨25598144561687, 3, [2, 7, 8], 21⟩, ⟨26697706521111, 3, [0, 6, 8], 15⟩, ⟨26697740075543, 3, [0, 6, 8], 15⟩, ⟨26697756852759, 3, [0, 6, 8], 15⟩, ⟨27797201371671, 3, [0, 3, 8], 15⟩,
  ⟨27797234926103, 3, [0, 6, 8], 15⟩
]

private theorem localIndexSound166 : checkSeedIndex localPlan166 localIndex166 = true :=
  index_of_summary_map localPlan166 (by decide +kernel)

private def localTags166 : Array Nat :=
  #[
  4118643150060188369397556847851211903877053527262560280, 395383918234936616738282196366243095797990749366664495151, 395383918234935226365725913505134334512273925298589401129, 4124575385339919996396407551433016689014876891494027301,
  395102500248749815006145226277321114422338052158197661743, 395294060729856413761461568027864603091415000722473750549, 4022860717232131899340382847367515349157292186829000732, 392606270067115802788725622899627835037328150384010526763,
  4118643150060188369397556852763152828179157918296244267, 4124572462336645334590571148999470271719949527928733743, 3831295851486814617343983049877043933203440381204824111, 3933009149236114412730992667338368481856496203838652457,
  2496301886693296456468461196432975762256194547097468970, 4118650457702180515966009813121184877653174290246271007, 394719417285579188057024271910616106976985015594436853807, 4501768587319325802921730030796993325401301891581743121,
  393953157913540367355337424519236030623872594855467749381, 392606270067115802788725299406132050228591856319396909056, 392606270067117183314319051672317644555675142337288142891, 4124572462336645334590571144063351256448837579629989913,
  394910938306141578898840048305210256119128648758086271023, 4118643150060188369397556847851211903877071055290896401, 2490341882949357437715657746396291099992121910086860847, 395192356292416193558286691804040709672360164032474251295,
  3160818912611946555258435573224000205124618837090304042, 393857372558223341736183252303332483370038947642394214434, 4118643150060188369397556847851211903877071042406780928, 2969248200971584356280440960470389688522715573084684335,
  394719412992217423030582378027787128490889401979585495072, 394432034910966519362880113178014440572250075403012542486, 392324868248502343353656816701412105209146566165718372368, 17622519779341
]

private theorem localCoverage166 :
    indexedCliqueCoverage localPlan166 localIndex166 17901563167255 34976323093015 localTags166 = true := by decide +kernel

theorem localCovered166 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563167255 x) (upper : packedSubset x 34976323093015)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan166 localIndex166 localIndexSound166
    localCoverage166 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows166 kept (equal rfl ▸ correct) noClique

private def localKeys167 : List Nat := [17901563691543, 17901580468759, 17901597245975, 17901630800407, 17903711175191, 19001075319319, 26697656713751]

private def localRows167 : List LiftReceipt := [liftRows84[16]'(by decide), liftRows84[22]'(by decide), liftRows84[21]'(by decide), liftRows84[20]'(by decide), liftRows84[19]'(by decide), liftRows84[18]'(by decide), liftRows84[17]'(by decide)]

private theorem alignedRows167 :
    localRows167.map (fun row => row.record.core) = localKeys167 := by rfl

private def localPlan167 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch0[61]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide), batch16[57]'(by decide), batch17[4]'(by decide),
  batch18[12]'(by decide), batch18[32]'(by decide), batch18[54]'(by decide), batch19[23]'(by decide), batch28[15]'(by decide), batch31[18]'(by decide),
  batch32[32]'(by decide), batch33[56]'(by decide), batch34[34]'(by decide), batch37[2]'(by decide), batch47[32]'(by decide), batch48[14]'(by decide),
  batch56[55]'(by decide), batch58[59]'(by decide), batch75[55]'(by decide), batch75[62]'(by decide), batch76[12]'(by decide), batch86[4]'(by decide),
  batch86[10]'(by decide), batch86[24]'(by decide), batch87[58]'(by decide)
]
  ears := #[]
  accepted := localKeys167.contains
  exactCore := true

private def localIndex167 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨17903740535319, 3, [0, 1, 5, 7], 23⟩, ⟨17903774089751, 3, [0, 6, 9], 26⟩,
  ⟨17905858658839, 3, [0, 3, 5], 17⟩, ⟨17905871241751, 3, [0, 5, 9], 26⟩, ⟨17905925243415, 3, [0, 3, 6], 35⟩, ⟨17908005618199, 3, [0, 6, 7, 9], 31⟩, ⟨18451319505431, 2, [0, 2, 5, 6, 8], 18⟩, ⟨19001087902231, 2, [0, 2, 5, 6, 8], 17⟩,
  ⟨19005369762327, 3, [0, 3, 5], 23⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100666114583, 3, [6, 7, 8], 19⟩, ⟨22299610202647, 3, [0, 5, 7, 8], 27⟩, ⟨17901614023191, 3, [0, 1, 3, 5], 19⟩, ⟨17901647577623, 3, [3, 4, 6, 8], 15⟩,
  ⟨17903727952407, 3, [0, 5], 25⟩, ⟨17905891688983, 3, [0, 3, 5, 6], 41⟩, ⟨19001108873751, 3, [0, 3, 5, 6], 27⟩, ⟨19001142428183, 3, [5, 6, 8], 28⟩, ⟨19003222802951, 3, [0, 1, 5, 7], 21⟩, ⟨26697673490967, 3, [5, 6, 8], 17⟩,
  ⟨26697690268183, 2, [0, 3, 5, 6, 8], 15⟩, ⟨26697723822615, 2, [0, 3, 5, 6, 8], 15⟩, ⟨27797168341527, 3, [0, 5, 8], 15⟩
]

private theorem localIndexSound167 : checkSeedIndex localPlan167 localIndex167 = true :=
  index_of_summary_map localPlan167 (by decide +kernel)

private def localTags167 : Array Nat :=
  #[
  4118643150060188369397556847851211903877053527262560280, 393282673576616287111621585985838359955880310990049312815, 3070977483805835394178477220410305804197702844932952065, 394432045232265695928895907074616432184833055231674810401,
  4022860717232131899340382847367440086444004640748015626, 2496298963645415540317618312656851435022908087256154155, 393761594419023271521161585074410948233456654718674665503, 3065036388862362858423833929371091978997192827876937741,
  393378454547920404144421881912219863888587320720537813025, 3927078284404074068174510350564029061382135556429910026, 392803759950751353194005815884123578066955523905607630890, 394048912577704887891421973234902404869598242201652887578,
  288
]

private theorem localCoverage167 :
    indexedCliqueCoverage localPlan167 localIndex167 17901563691543 34976323617303 localTags167 = true := by decide +kernel

theorem localCovered167 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563691543 x) (upper : packedSubset x 34976323617303)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan167 localIndex167 localIndexSound167
    localCoverage167 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows167 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys168 : List Nat := [17901563429399, 17901580206615, 17901596983831, 17901613761047, 17903710913047, 17903744467479, 17910153363991, 17910186918423, 17912300847639, 17912334402071, 19001075057175, 19001108611607, 19003222540823, 19003256095255, 19009664991767, 19009698546199, 19011812475415, 19011846029847, 22299609940503, 22299643494935, 22301757424151, 22301790978583, 22308199875095, 22308233429527, 22310347358743, 22310380913175, 23399121568279, 23399155122711, 23401269051927, 23401302606359, 23407711502871, 23407745057303, 23409858986519, 23409892540951]

private def localRows168 : List LiftReceipt := [liftRows84[23]'(by decide), liftRows85[23]'(by decide), liftRows85[7]'(by decide), liftRows85[24]'(by decide), liftRows84[31]'(by decide), liftRows85[15]'(by decide), liftRows84[27]'(by decide), liftRows85[11]'(by decide), liftRows85[3]'(by decide), liftRows85[19]'(by decide), liftRows84[25]'(by decide), liftRows85[9]'(by decide), liftRows85[1]'(by decide), liftRows85[17]'(by decide), liftRows84[29]'(by decide), liftRows85[13]'(by decide), liftRows85[5]'(by decide), liftRows85[21]'(by decide), liftRows84[24]'(by decide), liftRows85[8]'(by decide), liftRows85[0]'(by decide), liftRows85[16]'(by decide), liftRows84[28]'(by decide), liftRows85[12]'(by decide), liftRows85[4]'(by decide), liftRows85[20]'(by decide), liftRows84[26]'(by decide), liftRows85[10]'(by decide), liftRows85[2]'(by decide), liftRows85[18]'(by decide), liftRows84[30]'(by decide), liftRows85[14]'(by decide), liftRows85[6]'(by decide), liftRows85[22]'(by decide)]

private theorem alignedRows168 :
    localRows168.map (fun row => row.record.core) = localKeys168 := by rfl

private def localPlan168 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide),
  batch5[43]'(by decide), batch16[59]'(by decide), batch18[4]'(by decide), batch18[11]'(by decide), batch20[29]'(by decide), batch28[14]'(by decide),
  batch28[15]'(by decide), batch28[35]'(by decide), batch28[44]'(by decide), batch29[28]'(by decide), batch30[50]'(by decide), batch31[17]'(by decide),
  batch33[56]'(by decide), batch33[63]'(by decide), batch34[21]'(by decide), batch34[24]'(by decide), batch35[8]'(by decide), batch35[39]'(by decide),
  batch36[26]'(by decide), batch37[2]'(by decide), batch37[14]'(by decide), batch39[22]'(by decide), batch46[35]'(by decide), batch47[16]'(by decide),
  batch56[36]'(by decide), batch56[52]'(by decide), batch56[54]'(by decide), batch93[43]'(by decide)
]
  ears := #[]
  accepted := localKeys168.contains
  exactCore := true

private def localIndex168 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17901563953687, 3, [0, 1, 3, 5], 15⟩, ⟨17903756788247, 3, [0, 6, 9], 18⟩, ⟨17905854726679, 3, [3, 4, 5, 7], 31⟩, ⟨17905858396695, 2, [3, 5, 7, 8, 9], 21⟩, ⟨17910165946903, 2, [0, 1, 4, 6, 7], 20⟩, ⟨18451319243287, 3, [0, 6, 8], 19⟩,
  ⟨18451319505431, 2, [0, 2, 5, 6, 8], 18⟩, ⟨18451335758359, 3, [0, 6, 8], 26⟩, ⟨18451352535575, 3, [5, 6, 8], 20⟩, ⟨18453466464791, 3, [0, 6, 8], 28⟩, ⟨19001071387159, 3, [0, 2, 5, 7], 21⟩, ⟨19001087640087, 2, [0, 2, 8, 9], 17⟩,
  ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100586684951, 3, [4, 7, 8], 16⟩, ⟨20100599267863, 3, [4, 7, 8], 19⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20102729974295, 2, [0, 1, 4, 8], 16⟩, ⟨20109172425239, 2, [0, 1, 4, 8], 16⟩,
  ⟨21200094118423, 3, [4, 7, 8], 20⟩, ⟨22299610202647, 3, [0, 5, 7, 8], 27⟩, ⟨22299622523415, 3, [0, 4, 8], 17⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨17901580730903, 3, [0, 1, 5], 17⟩, ⟨17901597508119, 3, [0, 1, 3, 5], 21⟩,
  ⟨17903711437319, 3, [0, 1, 5, 7], 23⟩, ⟨17903724020247, 3, [0, 1, 5], 28⟩, ⟨17903727690247, 3, [0, 4, 9], 18⟩, ⟨17903744729623, 3, [0, 1, 5, 7], 33⟩
]

private theorem localIndexSound168 : checkSeedIndex localPlan168 localIndex168 = true :=
  index_of_summary_map localPlan168 (by decide +kernel)

private def localTags168 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 394905013378414636076263142806557012918312309522206490667, 4118643150060188369397556852765570532243590265118326827, 4124575385339919996396407556364300037901018470514229295,
  3927078284404074068174510355489192555345355633521393711, 4501768496800599021550660380092891158818675023288139818, 4022860717232131899340704914774508677747540769299435524, 392702051038419920842373019192685125715802248244896923691,
  3160818821779622329021435692319845792533674270076633131, 394336284631352891856944483775700045796582768401657036834, 3262542349640357358448012550594944351067565670514950185, 3933036917165103579526433294743012527771409635743367207,
  3070990637342873478689854546693372967834493192189444138, 392702051038421301708248815282453002341877204146668568609, 392516427267841085570017411963783072657169241948887257109, 394432033449620988630608257156084319326876305750705504290,
  393186877990295794408865111357453409697152681063976927273, 4118643150060188369397556847851211903877053527262564352, 3256601254609066470596874130334666701793626424170184751, 3065036388863748167758566654231712021589705562266271783,
  393953150606501883340939994011505805600923047186523095073, 394240474429882221671995097110907454285311900639035527181, 3160818821779622307883271851090923841701233052309327889, 392420628758272007626362518261598489634284202130969919522,
  392324893093451739490931281578925046912196406504798949384, 393857369635240977745031540902852059813754450930831065113, 20921186740053794628895689019404
]

private theorem localCoverage168 :
    indexedCliqueCoverage localPlan168 localIndex168 17901563429399 34976323879447 localTags168 = true := by decide +kernel

theorem localCovered168 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563429399 x) (upper : packedSubset x 34976323879447)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan168 localIndex168 localIndexSound168
    localCoverage168 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows168 kept (equal rfl ▸ correct) noClique

private def localKeys169 : List Nat := [17901563175447, 17901563437591, 17901563699735, 17901579952663, 17901630284311, 26697656197655]

private def localRows169 : List LiftReceipt := [liftRows85[25]'(by decide), liftRows85[30]'(by decide), liftRows85[29]'(by decide), liftRows85[28]'(by decide), liftRows85[27]'(by decide), liftRows85[26]'(by decide)]

private theorem alignedRows169 :
    localRows169.map (fun row => row.record.core) = localKeys169 := by rfl

private def localPlan169 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[54]'(by decide), batch0[61]'(by decide), batch1[15]'(by decide),
  batch1[24]'(by decide), batch9[27]'(by decide), batch15[61]'(by decide), batch16[23]'(by decide), batch20[0]'(by decide), batch20[8]'(by decide),
  batch28[10]'(by decide), batch31[20]'(by decide), batch33[53]'(by decide), batch33[56]'(by decide), batch33[61]'(by decide), batch34[18]'(by decide),
  batch36[58]'(by decide), batch36[63]'(by decide), batch39[12]'(by decide), batch39[22]'(by decide), batch46[31]'(by decide), batch46[33]'(by decide),
  batch48[13]'(by decide), batch75[26]'(by decide), batch75[31]'(by decide), batch75[40]'(by decide), batch78[60]'(by decide), batch86[3]'(by decide),
  batch86[23]'(by decide)
]
  ears := #[]
  accepted := localKeys169.contains
  exactCore := true

private def localIndex169 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨19001070608919, 3, [0, 4, 8], 17⟩,
  ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨17901626614295, 2, [0, 4, 5, 6], 23⟩, ⟨17903706726935, 3, [0, 1, 4], 24⟩, ⟨17903710659095, 3, [0, 4, 9], 24⟩, ⟨17910149177879, 3, [0, 4, 9], 24⟩, ⟨17910153110039, 3, [0, 4, 6], 26⟩,
  ⟨18451318989335, 2, [0, 2, 4, 6, 8], 18⟩, ⟨19001091572247, 3, [0, 6, 8], 24⟩, ⟨20100582498839, 3, [0, 4, 8], 21⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100586430999, 3, [0, 4, 6], 15⟩, ⟨20100599013911, 3, [0, 1, 4], 19⟩,
  ⟨22299606016535, 2, [0, 1, 3, 4, 5], 15⟩, ⟨22299609686551, 3, [0, 7, 8], 16⟩, ⟨26697652527639, 2, [0, 4, 5, 8], 14⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨17901580214807, 3, [0, 1, 4, 6], 28⟩, ⟨17901580476951, 3, [5, 6, 8], 23⟩,
  ⟨17901647061527, 3, [0, 1, 4, 6], 26⟩, ⟨19001070871063, 2, [0, 1, 4, 8], 18⟩, ⟨19001071133207, 2, [0, 5, 7, 8], 18⟩, ⟨19001074803223, 2, [0, 2, 4, 6, 8], 18⟩, ⟨20100653539863, 3, [0, 4, 6], 24⟩, ⟨26697672974871, 3, [0, 4, 6, 8], 22⟩,
  ⟨26697723306519, 3, [0, 4, 6, 8], 22⟩
]

private theorem localIndexSound169 : checkSeedIndex localPlan169 localIndex169 = true :=
  index_of_summary_map localPlan169 (by decide +kernel)

private def localTags169 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 393378441394338759826740007632652444432968318810311032874, 4501768496800599000376152045404177440928872420667363330, 2490341882793251880981269772658730874144782707839078430,
  394144725611747930390265762849622689110776437778883280927, 2490341791984614370137500424308138206755736176485535761, 394048931486929076358492102327262300340253089680353919007, 2969248110029142714387663650523886043933289142334132239,
  3256601254607680139049144342970379948129107604379602967, 392707986287512944848553777223185763488591658844953247783, 13315309734480598705177545019402
]

private theorem localCoverage169 :
    indexedCliqueCoverage localPlan169 localIndex169 17901563175447 34976323887639 localTags169 = true := by decide +kernel

theorem localCovered169 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563175447 x) (upper : packedSubset x 34976323887639)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan169 localIndex169 localIndexSound169
    localCoverage169 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows169 kept (equal rfl ▸ correct) noClique

private def localKeys170 : List Nat := [17901563167287, 17901563175479, 17901563429431, 17901596721719, 17901596983863, 17903710650935, 17903710913079, 17903744205367, 17903744467511, 17910153101879, 17910153364023, 17910186656311, 17910186918455, 17912300585527, 17912300847671, 17912334139959, 17912334402103, 19001074795063, 19001075057207, 19001108349495, 19001108611639, 19003222278711, 19003222540855, 19003255833143, 19003256095287, 19009664729655, 19009664991799, 19009698284087, 19009698546231, 19011812213303, 19011812475447, 19011845767735, 19011846029879, 22299609678391, 22299609940535, 22299643232823, 22299643494967, 22301757162039, 22301757424183, 22301790716471, 22301790978615, 22308199612983, 22308199875127, 22308233167415, 22308233429559, 22310347096631, 22310347358775, 22310380651063, 22310380913207, 23399121306167, 23399121568311, 23399154860599, 23399155122743, 23401268789815, 23401269051959, 23401302344247, 23401302606391, 23407711240759, 23407711502903, 23407744795191, 23407745057335, 23409858724407, 23409858986551, 23409892278839, 23409892540983]

private def localRows170 : List LiftReceipt := [liftRows85[31]'(by decide), liftRows87[31]'(by decide), liftRows86[31]'(by decide), liftRows86[15]'(by decide), liftRows87[15]'(by decide), liftRows86[7]'(by decide), liftRows87[7]'(by decide), liftRows86[23]'(by decide), liftRows87[23]'(by decide), liftRows86[3]'(by decide), liftRows87[3]'(by decide), liftRows86[19]'(by decide), liftRows87[19]'(by decide), liftRows86[11]'(by decide), liftRows87[11]'(by decide), liftRows86[27]'(by decide), liftRows87[27]'(by decide), liftRows86[1]'(by decide), liftRows87[1]'(by decide), liftRows86[17]'(by decide), liftRows87[17]'(by decide), liftRows86[9]'(by decide), liftRows87[9]'(by decide), liftRows86[25]'(by decide), liftRows87[25]'(by decide), liftRows86[5]'(by decide), liftRows87[5]'(by decide), liftRows86[21]'(by decide), liftRows87[21]'(by decide), liftRows86[13]'(by decide), liftRows87[13]'(by decide), liftRows86[29]'(by decide), liftRows87[29]'(by decide), liftRows86[0]'(by decide), liftRows87[0]'(by decide), liftRows86[16]'(by decide), liftRows87[16]'(by decide), liftRows86[8]'(by decide), liftRows87[8]'(by decide), liftRows86[24]'(by decide), liftRows87[24]'(by decide), liftRows86[4]'(by decide), liftRows87[4]'(by decide), liftRows86[20]'(by decide), liftRows87[20]'(by decide), liftRows86[12]'(by decide), liftRows87[12]'(by decide), liftRows86[28]'(by decide), liftRows87[28]'(by decide), liftRows86[2]'(by decide), liftRows87[2]'(by decide), liftRows86[18]'(by decide), liftRows87[18]'(by decide), liftRows86[10]'(by decide), liftRows87[10]'(by decide), liftRows86[26]'(by decide), liftRows87[26]'(by decide), liftRows86[6]'(by decide), liftRows87[6]'(by decide), liftRows86[22]'(by decide), liftRows87[22]'(by decide), liftRows86[14]'(by decide), liftRows87[14]'(by decide), liftRows86[30]'(by decide), liftRows87[30]'(by decide)]

private theorem alignedRows170 :
    localRows170.map (fun row => row.record.core) = localKeys170 := by rfl

private def localPlan170 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide),
  batch1[33]'(by decide), batch5[28]'(by decide), batch7[33]'(by decide), batch9[24]'(by decide), batch9[32]'(by decide), batch16[23]'(by decide),
  batch17[56]'(by decide), batch18[5]'(by decide), batch18[23]'(by decide), batch19[23]'(by decide), batch20[8]'(by decide), batch20[20]'(by decide),
  batch22[30]'(by decide), batch28[5]'(by decide), batch31[10]'(by decide), batch33[49]'(by decide), batch33[57]'(by decide), batch35[8]'(by decide),
  batch36[63]'(by decide), batch37[6]'(by decide), batch39[14]'(by decide), batch39[22]'(by decide), batch40[59]'(by decide), batch43[31]'(by decide),
  batch43[41]'(by decide), batch43[50]'(by decide), batch46[24]'(by decide), batch46[29]'(by decide), batch46[32]'(by decide), batch47[13]'(by decide),
  batch47[31]'(by decide), batch56[35]'(by decide), batch56[53]'(by decide), batch58[49]'(by decide), batch75[38]'(by decide)
]
  ears := #[]
  accepted := localKeys170.contains
  exactCore := true

private def localIndex170 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩,
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901563691575, 3, [0, 5, 6, 9], 21⟩, ⟨17901579944503, 3, [6, 8, 9], 14⟩, ⟨17901626606135, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17903710659095, 3, [0, 4, 9], 24⟩,
  ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905858134583, 3, [0, 3, 5], 21⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17908005618199, 3, [0, 6, 7, 9], 31⟩, ⟨17910153110039, 3, [0, 4, 6], 26⟩, ⟨17910165684791, 3, [0, 1, 6, 9], 29⟩,
  ⟨17927329038871, 3, [0, 1, 5, 7], 25⟩, ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨19001087377975, 3, [0, 8, 9], 19⟩, ⟨20100582490679, 3, [1, 4, 8], 17⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20102729974295, 2, [0, 1, 4, 8], 16⟩,
  ⟨22299609686551, 3, [0, 7, 8], 16⟩, ⟨22299622261303, 3, [1, 4, 8], 21⟩, ⟨26697656189495, 3, [6, 8, 9], 17⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨31095698506295, 3, [0, 1, 7, 8], 22⟩, ⟨17901563437623, 3, [0, 4, 8, 9], 41⟩,
  ⟨17901563699767, 2, [0, 4, 5, 8, 9], 27⟩, ⟨17901563953719, 3, [0, 5, 8, 9], 39⟩, ⟨17901579952695, 3, [0, 6, 8, 9], 30⟩, ⟨17901580206647, 3, [4, 8, 9], 28⟩, ⟨17901580468791, 2, [0, 5, 6, 8, 9], 26⟩, ⟨17901597246007, 3, [0, 5, 8, 9], 27⟩,
  ⟨17901613498935, 3, [6, 8, 9], 28⟩, ⟨17903711175207, 3, [0, 5, 6, 9], 33⟩, ⟨17903727428151, 3, [0, 6, 7, 8], 20⟩, ⟨17905858134583, 3, [0, 3, 8, 9], 39⟩, ⟨19001074803239, 3, [1, 4, 6, 8], 21⟩
]

private theorem localIndexSound170 : checkSeedIndex localPlan170 localIndex170 = true :=
  index_of_summary_map localPlan170 (by decide +kernel)

private def localTags170 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061576062090009538281194143636476942761984041, 3927078284404074089286712870895063911474790184649359407, 4501768496800599021550660538549216187347913160329461802,
  3735507572652208844870414390597258927390689157909778438, 4022860808175953045990197526950384785790145616100786216, 3831295851488198226648355464560054773064410852139925547, 4118643150061576061980971304251962376055710971947778089,
  2969248201038488973805872110079768667951307139857055791, 4501768587787641452090873116769243409126917482941055008, 394144715472112007119092608036338984006252583333991419930, 392893612981029538496108342502723717916578761400477945859,
  392612215546653383132249694331698815683332984614903418902, 4124575385339919996396407551433016689014859440775499815, 394432067064158647241380568137694006629014305848626053167, 4501768587319325802921730030796993325401301891581939731,
  394144715471665992215121993988945019355512864232992804870, 3927078284404074068174510350563953649944507319707439108, 3070997945185567568055600787827384867148993419807490090, 2969248110027757084740138277240843066113060187723137057,
  2969248110027757063384223199588384666958755807457902624, 4501768587787641452090873116769243409126917482941055008, 394144715472112007119092608036338984006252583333991354394, 392893612981029538496108342502723717916578761400477945859,
  392612215546653383132249694331698815683332984614903418902, 4124575385339919996396407551433016689014859440775499788, 394432065602657009910477649934009173912731286192693510191, 4501768587319325802921730030796993325401301891581939731,
  394144715471665992215121993988945019355512864232992804870, 4022860717232131899340382847367440085295868215040938002, 394809232407110518022615746355043397211309536474232193067, 4118643150060188369397556852766779605636594534016024619,
  4124576846841557327299325760047923846811167570981683247, 3927078284404074068174510355492819369699939463983398959, 4501768496800599021550662202340628986898721149775708202, 4022860717232131899340705073240505112839606914249330715,
  392893612981028156949667812571081332215393819902109220907, 1819864853844295457055128724766999795535013937998135339, 4118643150060188369397556847851211903877053527262560280, 392324859478980983455974943972020915142028015037872472111,
  17717010501664
]

private theorem localCoverage170 :
    indexedCliqueCoverage localPlan170 localIndex170 17901563167287 34976323887671 localTags170 = true := by decide +kernel

theorem localCovered170 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563167287 x) (upper : packedSubset x 34976323887671)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan170 localIndex170 localIndexSound170
    localCoverage170 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows170 kept (equal rfl ▸ correct) noClique

private def localKeys171 : List Nat := [17901563167247, 17901563167263, 17901563429391, 17901579944463, 17901596721679, 17901596983823, 17901630276111, 26697656189455]

private def localRows171 : List LiftReceipt := [liftRows88[0]'(by decide), liftRows88[7]'(by decide), liftRows88[5]'(by decide), liftRows88[4]'(by decide), liftRows88[3]'(by decide), liftRows88[6]'(by decide), liftRows88[2]'(by decide), liftRows88[1]'(by decide)]

private theorem alignedRows171 :
    localRows171.map (fun row => row.record.core) = localKeys171 := by rfl

private def localPlan171 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[17]'(by decide), batch0[21]'(by decide), batch0[24]'(by decide), batch0[49]'(by decide), batch0[52]'(by decide), batch0[55]'(by decide),
  batch0[60]'(by decide), batch1[11]'(by decide), batch1[17]'(by decide), batch1[20]'(by decide), batch1[23]'(by decide), batch4[28]'(by decide),
  batch4[29]'(by decide), batch5[13]'(by decide), batch5[14]'(by decide), batch5[22]'(by decide), batch5[26]'(by decide), batch5[27]'(by decide),
  batch5[37]'(by decide), batch5[42]'(by decide), batch7[31]'(by decide), batch7[32]'(by decide), batch7[42]'(by decide), batch7[47]'(by decide),
  batch7[48]'(by decide), batch8[5]'(by decide), batch8[32]'(by decide), batch8[33]'(by decide), batch8[45]'(by decide), batch8[58]'(by decide),
  batch9[30]'(by decide), batch9[31]'(by decide), batch9[39]'(by decide), batch9[44]'(by decide), batch9[45]'(by decide), batch9[61]'(by decide),
  batch10[5]'(by decide), batch16[11]'(by decide), batch16[12]'(by decide), batch16[29]'(by decide), batch16[30]'(by decide), batch16[50]'(by decide),
  batch16[58]'(by decide), batch17[5]'(by decide), batch20[19]'(by decide), batch30[51]'(by decide), batch30[52]'(by decide), batch30[62]'(by decide),
  batch31[19]'(by decide), batch31[35]'(by decide), batch39[13]'(by decide), batch39[21]'(by decide), batch39[32]'(by decide), batch39[38]'(by decide),
  batch39[42]'(by decide), batch60[38]'(by decide)
]
  ears := #[]
  accepted := localKeys171.contains
  exactCore := true

private def localIndex171 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563167279, 3, [0, 8, 9], 16⟩, ⟨17901563175439, 3, [1, 3, 4, 8], 22⟩, ⟨17901563691535, 3, [5, 6, 9], 17⟩, ⟨17903710650895, 3, [1, 6, 9], 21⟩, ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17910153101839, 3, [2, 6, 9], 20⟩,
  ⟨17918743036431, 3, [8, 9], 22⟩, ⟨18451318981135, 3, [1, 4, 8], 24⟩, ⟨19001074795023, 3, [0, 3, 8], 16⟩, ⟨20100586422799, 3, [6, 8, 9], 21⟩, ⟨22299609678351, 3, [2, 3, 8], 24⟩, ⟨17901563175455, 3, [1, 3, 4, 8], 31⟩,
  ⟨17901563175471, 2, [0, 1, 3, 4, 8], 28⟩, ⟨17901563429407, 3, [4, 8, 9], 32⟩, ⟨17901563429423, 3, [4, 8, 9], 28⟩, ⟨17901563437583, 2, [0, 1, 4, 8], 27⟩, ⟨17901563691551, 2, [1, 5, 8, 9], 26⟩, ⟨17901563691567, 2, [1, 5, 8, 9], 26⟩,
  ⟨17901563699727, 2, [4, 5, 8, 9], 26⟩, ⟨17901563953679, 2, [1, 2, 5, 6, 9], 26⟩, ⟨17901579944479, 3, [1, 6, 8], 15⟩, ⟨17901579944495, 3, [1, 6, 8, 9], 28⟩, ⟨17901579952655, 3, [1, 6, 8, 9], 35⟩, ⟨17901580206607, 3, [4, 8, 9], 28⟩,
  ⟨17901580468751, 2, [1, 5, 6, 8], 25⟩, ⟨17901592535567, 2, [0, 1, 3, 4, 6], 24⟩, ⟨17901596721695, 3, [6, 8, 9], 32⟩, ⟨17901596721711, 3, [6, 8, 9], 28⟩, ⟨17901597245967, 3, [5, 8, 9], 26⟩, ⟨17901613498895, 3, [6, 8, 9], 28⟩,
  ⟨17901630276127, 3, [6, 8, 9], 30⟩, ⟨17901630276143, 3, [1, 6, 8, 9], 38⟩, ⟨17901630284303, 2, [0, 1, 3, 4, 8], 23⟩, ⟨17901626343951, 2, [0, 1, 4, 5, 6], 23⟩, ⟨17901630800399, 2, [1, 5, 6, 8, 9], 23⟩, ⟨17901647053327, 3, [6, 8, 9], 26⟩,
  ⟨17901663830543, 3, [6, 8, 9], 26⟩, ⟨17903710650911, 3, [1, 4, 8], 26⟩, ⟨17903710650927, 3, [1, 8, 9], 30⟩, ⟨17903710913039, 3, [1, 8, 9], 30⟩, ⟨17903711175183, 2, [1, 2, 5, 6, 9], 22⟩, ⟨17903727428111, 3, [1, 6, 8], 26⟩,
  ⟨17903744205327, 3, [1, 8, 9], 30⟩, ⟨17903777759759, 2, [0, 2, 4, 6, 9], 22⟩, ⟨17910165684767, 3, [0, 1, 6], 23⟩, ⟨19001074795039, 2, [1, 2, 6, 8], 17⟩, ⟨19001074795055, 2, [0, 1, 6, 8, 9], 17⟩, ⟨19001075057167, 3, [2, 8, 9], 30⟩,
  ⟨19001091572239, 2, [1, 2, 6, 8, 9], 17⟩, ⟨19001141903887, 3, [6, 8, 9], 26⟩, ⟨26697656189471, 3, [1, 6, 8], 17⟩, ⟨26697656451599, 2, [1, 2, 6, 8, 9], 14⟩, ⟨26697672966671, 3, [1, 6, 8], 17⟩, ⟨26697689743887, 3, [6, 8, 9], 26⟩,
  ⟨26697723298319, 2, [1, 2, 6, 8, 9], 14⟩, ⟨17910186656271, 3, [2, 6, 9], 22⟩
]

private theorem localIndexSound171 : checkSeedIndex localPlan171 localIndex171 = true :=
  index_of_summary_map localPlan171 (by decide +kernel)

private def localTags171 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 392899540922233879931500071254708717523110063460279910439, 4118643150060188369397556847851211903877071020931420165, 2969248201774409822261730107160173150706712234528473135,
  393186888221653298732143626274063200755699995161340739616, 2969248110029154964734602798220103953895956610489516073, 393186888221630997986945095650921665037427346799834759200, 2969248110027757084703794179967802886644271394291388464,
  395006761752182307191037095043177500787728670581728542752, 3927078284404074068174510350563953649944489787382763544, 396060308590697960452697462387795684390646869697229422634, 4501768496800599000376152045404177440928872420400042017,
  394144716933771140761766364056047982721925943307784556595, 1251160951931269090252638749607263104436074477417332754, 392318916922602781608368085043970437373318686065789435922, 393474236980770760359968649777658400438427973603585101870,
  3735507572652208823695905100241729135252973076922302469, 392803758489405836051911564187678637025769476251156283432, 3831295851486814617343983044943342566662984985368399876, 395198328078492642075193409813201676915009236973130481705,
  1163300912021342523418
]

private theorem localCoverage171 :
    indexedCliqueCoverage localPlan171 localIndex171 17901563167247 34976323887679 localTags171 = true := by decide +kernel

theorem localCovered171 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563167247 x) (upper : packedSubset x 34976323887679)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan171 localIndex171 localIndexSound171
    localCoverage171 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows171 kept (equal rfl ▸ correct) noClique

private def localKeys172 : List Nat := [17901563167511, 17901563167543, 17901563429655, 17901563691799, 17901579944727, 17901596721943, 17901596721975, 17901596984087, 17901597246231, 17901630276375, 17901630800663, 17901663830807, 19001074795287, 19001075319575, 19001108349719]

private def localRows172 : List LiftReceipt := [liftRows88[8]'(by decide), liftRows88[21]'(by decide), liftRows88[19]'(by decide), liftRows88[15]'(by decide), liftRows88[14]'(by decide), liftRows88[11]'(by decide), liftRows88[22]'(by decide), liftRows88[20]'(by decide), liftRows88[18]'(by decide), liftRows88[10]'(by decide), liftRows88[17]'(by decide), liftRows88[13]'(by decide), liftRows88[9]'(by decide), liftRows88[16]'(by decide), liftRows88[12]'(by decide)]

private theorem alignedRows172 :
    localRows172.map (fun row => row.record.core) = localKeys172 := by rfl

private def localPlan172 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[19]'(by decide), batch0[34]'(by decide), batch0[52]'(by decide), batch0[54]'(by decide), batch0[55]'(by decide), batch0[60]'(by decide),
  batch0[61]'(by decide), batch1[11]'(by decide), batch1[20]'(by decide), batch1[23]'(by decide), batch1[24]'(by decide), batch4[0]'(by decide),
  batch4[1]'(by decide), batch4[33]'(by decide), batch4[34]'(by decide), batch5[17]'(by decide), batch5[28]'(by decide), batch5[32]'(by decide),
  batch7[21]'(by decide), batch7[26]'(by decide), batch7[36]'(by decide), batch8[51]'(by decide), batch9[24]'(by decide), batch9[32]'(by decide),
  batch9[34]'(by decide), batch9[55]'(by decide), batch15[20]'(by decide), batch16[4]'(by decide), batch16[17]'(by decide), batch16[18]'(by decide),
  batch17[58]'(by decide), batch18[2]'(by decide), batch18[7]'(by decide), batch20[6]'(by decide), batch20[22]'(by decide), batch20[36]'(by decide),
  batch28[5]'(by decide), batch28[7]'(by decide), batch30[46]'(by decide), batch30[55]'(by decide), batch31[12]'(by decide), batch33[51]'(by decide),
  batch33[56]'(by decide), batch33[57]'(by decide), batch33[59]'(by decide), batch34[24]'(by decide), batch34[28]'(by decide), batch36[61]'(by decide),
  batch39[8]'(by decide), batch39[14]'(by decide), batch39[16]'(by decide), batch42[34]'(by decide), batch43[29]'(by decide), batch43[51]'(by decide),
  batch46[21]'(by decide), batch47[13]'(by decide), batch60[12]'(by decide), batch60[16]'(by decide), batch60[38]'(by decide), batch60[39]'(by decide),
  batch75[33]'(by decide), batch75[55]'(by decide), batch75[61]'(by decide), batch86[10]'(by decide), batch86[19]'(by decide), batch86[30]'(by decide),
  batch87[56]'(by decide), batch87[62]'(by decide), batch96[61]'(by decide)
]
  ears := #[]
  accepted := localKeys172.contains
  exactCore := true

private def localIndex172 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563167503, 3, [1, 3, 8, 9], 15⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17910153101839, 3, [2, 6, 9], 20⟩, ⟨17918743036431, 3, [8, 9], 22⟩,
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨18451318981135, 3, [1, 4, 8], 24⟩, ⟨20100586422799, 3, [6, 8, 9], 21⟩, ⟨22299609678351, 3, [2, 3, 8], 24⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨17901563167519, 3, [1, 3, 8, 9], 33⟩,
  ⟨17901563167535, 3, [0, 3, 8, 9], 30⟩, ⟨17901563175695, 2, [1, 6, 8, 9], 28⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17901563429647, 3, [5, 8, 9], 30⟩, ⟨17901563691575, 3, [0, 5, 6, 9], 21⟩, ⟨17901563691791, 2, [1, 3, 5, 8, 9], 26⟩,
  ⟨17901576012567, 3, [1, 5, 6, 9], 26⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩, ⟨17901579944719, 3, [1, 6, 8, 9], 33⟩, ⟨17901609304855, 3, [0, 6, 8, 9], 28⟩, ⟨17901626606135, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩,
  ⟨17901630276367, 2, [1, 3, 6, 8, 9], 23⟩, ⟨17901642859287, 3, [0, 6, 8, 9], 30⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706981143, 3, [0, 5, 7, 9], 25⟩, ⟨17903710651151, 2, [0, 1, 8, 9], 22⟩, ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩,
  ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17910153102103, 3, [0, 3, 6, 9], 20⟩, ⟨17910165685015, 2, [0, 1, 4, 6, 9], 20⟩, ⟨17910216016663, 3, [0, 6, 9], 24⟩,
  ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨19001074795279, 3, [3, 8, 9], 24⟩, ⟨19001087378199, 2, [0, 2, 6, 8, 9], 17⟩, ⟨20100582490903, 3, [4, 7, 8], 18⟩,
  ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100586423063, 3, [0, 3, 8], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100649337623, 3, [0, 6, 8], 24⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩,
  ⟨26697652257559, 3, [5, 8, 9], 16⟩, ⟨26697656189495, 3, [6, 8, 9], 17⟩, ⟨26697656189719, 3, [0, 6, 8], 15⟩, ⟨17901559759671, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901563429687, 3, [0, 5, 8, 9], 24⟩, ⟨17901563953943, 3, [0, 3, 5, 9], 39⟩,
  ⟨17901579944759, 3, [6, 8, 9], 28⟩, ⟨17901597246007, 3, [0, 5, 8, 9], 27⟩, ⟨17910153102135, 3, [0, 3, 8, 9], 28⟩, ⟨17910153364247, 3, [0, 6, 7, 9], 40⟩, ⟨17910186656271, 3, [2, 6, 9], 22⟩, ⟨17910186656535, 3, [0, 3, 6, 9], 22⟩,
  ⟨19001074795319, 3, [0, 3, 8, 9], 19⟩, ⟨19001108873751, 3, [0, 3, 5, 6], 27⟩, ⟨19001141904151, 3, [3, 6, 8], 19⟩, ⟨26697690268183, 2, [0, 3, 5, 6, 8], 15⟩, ⟨26697719628567, 2, [0, 3, 5, 6, 8], 15⟩, ⟨26697752658711, 3, [0, 5, 6, 8], 21⟩,
  ⟨27797164147479, 3, [0, 3, 8, 9], 17⟩, ⟨27797197177623, 3, [0, 3, 8, 9], 17⟩, ⟨20100586947095, 2, [0, 2, 5, 6, 7], 18⟩
]

private theorem localIndexSound172 : checkSeedIndex localPlan172 localIndex172 = true :=
  index_of_summary_map localPlan172 (by decide +kernel)

private def localTags172 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 3933070532640788306074294757745013302087998855471824929, 2975238896740530864333445616924327719935537515474911274, 396539222217230528374206918526529894940048041906599428128,
  3735507572652208823695905105198400702268073842368122942, 4501768496800599021664894322747032487258259744889569320, 3256601254607680160332694244249582302947259182841008195, 392899584768487252349473806113341896163294392043046436903,
  3927078284404074068174510350563953649944507401312931875, 395102539800349346792418361621307813351937823604109672490, 3927078284404074068174510350563953649944489787651330073, 396826646883823817135800843688428794399956812538518896682,
  3831295851486814617343983049896387318161837043176771652, 395294059358785689986852852090762063091534546118885638185, 4501768496800599000376152045404177440928872420400042011, 1825852540439877307613513648245235562290035231548182591,
  4118643150060188369397556847851211903877053527262560280, 2496293118107192074636864519228318119288438956842025007, 396826620576794345179548316017147551791486604705422901279, 1251159491210156480044209309868138247948780628313772073,
  3927078284404074068174510350563953649944489787382759442, 394815196886927609025838654550534422713845899242230186026, 4501768496800599000376152045404177440928872420400042007, 2304808634951928672746281053434873556409242059394715697,
  394144763701578222729945327642533715501128917411327246361, 397497018776223150545714320573527610537790258025302851603, 3065036388862362857052744223633632370134420636574814259, 392516412652445592808192302218012878975159743587658367009,
  392318919845650659802296338162863906979298907415664660508, 393761584279254929770067477087809579552949653569060474889, 1163300894394796478477
]

private theorem localCoverage172 :
    indexedCliqueCoverage localPlan172 localIndex172 17901563167495 34976323887935 localTags172 = true := by decide +kernel

theorem localCovered172 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563167495 x) (upper : packedSubset x 34976323887935)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan172 localIndex172 localIndexSound172
    localCoverage172 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows172 kept (equal rfl ▸ correct) noClique

private def localKeys173 : List Nat := [17901563167383, 17901563167639, 17901563175575, 17901563691671, 17901563691927, 17901596721815, 17901630276247, 17905858134679, 19001074795159, 19001074795415, 19001075319447, 19001075319703, 20100586422935, 26697656189591]

private def localRows173 : List LiftReceipt := [liftRows88[23]'(by decide), liftRows89[1]'(by decide), liftRows89[0]'(by decide), liftRows88[30]'(by decide), liftRows89[3]'(by decide), liftRows88[29]'(by decide), liftRows88[28]'(by decide), liftRows88[27]'(by decide), liftRows88[26]'(by decide), liftRows89[2]'(by decide), liftRows88[31]'(by decide), liftRows89[4]'(by decide), liftRows88[25]'(by decide), liftRows88[24]'(by decide)]

private theorem alignedRows173 :
    localRows173.map (fun row => row.record.core) = localKeys173 := by rfl

private def localPlan173 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[9]'(by decide), batch0[18]'(by decide), batch0[26]'(by decide), batch0[30]'(by decide), batch0[32]'(by decide), batch0[51]'(by decide),
  batch0[52]'(by decide), batch0[54]'(by decide), batch0[61]'(by decide), batch1[24]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide),
  batch1[46]'(by decide), batch1[50]'(by decide), batch2[58]'(by decide), batch2[60]'(by decide), batch3[6]'(by decide), batch3[33]'(by decide),
  batch3[59]'(by decide), batch3[60]'(by decide), batch3[61]'(by decide), batch4[3]'(by decide), batch4[32]'(by decide), batch5[16]'(by decide),
  batch5[31]'(by decide), batch6[48]'(by decide), batch6[50]'(by decide), batch6[60]'(by decide), batch7[25]'(by decide), batch7[35]'(by decide),
  batch8[36]'(by decide), batch8[50]'(by decide), batch8[60]'(by decide), batch9[54]'(by decide), batch15[17]'(by decide), batch15[22]'(by decide),
  batch16[15]'(by decide), batch16[16]'(by decide), batch18[2]'(by decide), batch18[7]'(by decide), batch18[12]'(by decide), batch18[24]'(by decide),
  batch18[54]'(by decide), batch19[28]'(by decide), batch20[5]'(by decide), batch20[8]'(by decide), batch20[21]'(by decide), batch20[40]'(by decide),
  batch21[18]'(by decide), batch27[28]'(by decide), batch27[30]'(by decide), batch28[2]'(by decide), batch28[6]'(by decide), batch28[36]'(by decide),
  batch31[11]'(by decide), batch32[32]'(by decide), batch33[56]'(by decide), batch33[59]'(by decide), batch33[61]'(by decide), batch34[14]'(by decide),
  batch34[24]'(by decide), batch35[17]'(by decide), batch35[33]'(by decide), batch36[60]'(by decide), batch36[61]'(by decide), batch36[63]'(by decide),
  batch37[2]'(by decide), batch37[7]'(by decide), batch37[52]'(by decide), batch38[41]'(by decide), batch38[56]'(by decide), batch40[51]'(by decide),
  batch43[40]'(by decide), batch47[11]'(by decide), batch47[13]'(by decide), batch47[14]'(by decide), batch47[51]'(by decide), batch47[55]'(by decide),
  batch47[58]'(by decide), batch48[21]'(by decide), batch58[49]'(by decide), batch58[59]'(by decide), batch60[13]'(by decide), batch75[39]'(by decide),
  batch75[54]'(by decide), batch75[60]'(by decide), batch76[35]'(by decide), batch78[59]'(by decide), batch80[37]'(by decide), batch81[61]'(by decide),
  batch82[46]'(by decide), batch84[38]'(by decide), batch85[39]'(by decide), batch85[46]'(by decide), batch86[9]'(by decide), batch86[20]'(by decide),
  batch87[57]'(by decide), batch96[61]'(by decide)
]
  ears := #[]
  accepted := localKeys173.contains
  exactCore := true

private def localIndex173 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901563167375, 3, [3, 5, 6], 20⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626081935, 2, [0, 1, 3, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩,
  ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559243415, 2, [3, 4, 5, 6, 7], 27⟩, ⟨17901559505559, 2, [3, 4, 5, 6, 7], 26⟩,
  ⟨17901563167391, 3, [1, 8, 9], 33⟩, ⟨17901563167407, 3, [0, 3, 8, 9], 41⟩, ⟨17901563167415, 3, [0, 3, 8, 9], 19⟩, ⟨17901563167631, 3, [1, 3, 5, 6], 35⟩, ⟨17901563175567, 2, [4, 6, 8, 9], 28⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩,
  ⟨17901563691663, 2, [1, 3, 5, 8, 9], 26⟩, ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575758471, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901579944599, 3, [5, 6, 8], 15⟩,
  ⟨17901596721807, 3, [1, 3, 8, 9], 28⟩, ⟨17901609304727, 3, [3, 5, 6, 8], 31⟩, ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901642859159, 2, [3, 4, 5, 6, 8], 23⟩, ⟨17903706456759, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩,
  ⟨17903710651023, 2, [3, 7, 8, 9], 22⟩, ⟨17903710651031, 3, [0, 3, 5, 9], 33⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858658839, 3, [0, 3, 5], 17⟩, ⟨17905870717591, 3, [5, 6, 9], 24⟩,
  ⟨17905925243415, 3, [0, 3, 6], 35⟩, ⟨17910148907703, 3, [0, 1, 3, 9], 29⟩, ⟨17910153101975, 3, [0, 3, 6], 15⟩, ⟨17910153110039, 3, [0, 4, 6], 26⟩, ⟨17910165684887, 3, [0, 6, 9], 24⟩, ⟨17910220210711, 3, [0, 3, 4, 6], 30⟩,
  ⟨17914448069143, 2, [0, 3, 5, 6, 9], 20⟩, ⟨18451314786999, 3, [1, 3, 8], 23⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451315311255, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451318981271, 3, [0, 6, 8], 19⟩, ⟨18451348341399, 2, [0, 2, 3, 5, 6], 18⟩,
  ⟨19001087378071, 2, [0, 2, 5, 6, 8], 17⟩, ⟨19005369762327, 3, [0, 3, 5], 23⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100586423063, 3, [0, 3, 8], 17⟩, ⟨20100586430999, 3, [0, 4, 6], 15⟩, ⟨20100599005847, 3, [2, 8, 9], 21⟩,
  ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20104877195927, 3, [0, 6, 7], 23⟩, ⟨20109172163223, 3, [3, 4, 6, 7], 21⟩, ⟨22299609678487, 3, [0, 3, 8], 15⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22299609686551, 3, [0, 7, 8], 16⟩,
  ⟨22299610202647, 3, [0, 5, 7, 8], 27⟩, ⟨22299622261399, 2, [0, 3, 4, 5, 8], 15⟩, ⟨22303904645655, 2, [0, 3, 5, 7, 8], 15⟩, ⟨24498628739735, 3, [0, 2, 7, 8], 21⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨28896679445015, 3, [0, 3, 8], 15⟩,
  ⟨17901563691703, 3, [0, 3, 5, 9], 25⟩, ⟨17901596722071, 3, [0, 3, 5, 6], 19⟩, ⟨17901597246007, 3, [0, 5, 8, 9], 27⟩, ⟨17901597246103, 3, [0, 3, 5, 6], 27⟩, ⟨17901630276503, 3, [0, 3, 5, 6], 31⟩, ⟨17901630284439, 3, [3, 4, 6], 24⟩,
  ⟨17901630800535, 3, [5, 6, 8], 24⟩, ⟨17901663830679, 3, [3, 5, 6, 8], 26⟩, ⟨17905858134583, 3, [0, 3, 8, 9], 39⟩, ⟨17905891688983, 3, [0, 3, 5, 6], 41⟩, ⟨17910153102231, 3, [0, 3, 9], 23⟩, ⟨19001074803335, 2, [0, 2, 3, 6, 8], 18⟩,
  ⟨19001108349591, 3, [0, 3, 5, 6], 24⟩, ⟨19001141904023, 3, [0, 3, 5, 6], 22⟩, ⟨19009664729751, 3, [0, 3, 8], 19⟩, ⟨20100653531799, 3, [0, 3, 6], 24⟩, ⟨21200098050711, 3, [0, 3, 8], 24⟩, ⟨22299643232919, 3, [0, 3, 5], 16⟩,
  ⟨22308199613079, 3, [0, 3, 8], 19⟩, ⟨23399121306263, 3, [0, 3, 5, 8], 29⟩, ⟨26697656197783, 2, [0, 3, 4, 6, 8], 15⟩, ⟨26697656713879, 3, [0, 3, 5, 8], 22⟩, ⟨26697689744023, 3, [3, 5, 6, 8], 16⟩, ⟨26697723298455, 3, [0, 3, 6, 8], 22⟩,
  ⟨27797167817367, 3, [0, 3, 8], 24⟩, ⟨20100586947095, 2, [0, 2, 5, 6, 7], 18⟩
]

private theorem localIndexSound173 : checkSeedIndex localPlan173 localIndex173 = true :=
  index_of_summary_map localPlan173 (by decide +kernel)

private def localTags173 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4028879181130768496252926735798180049112892188735373344, 397305583985706925637385124032919532309065533918165270571, 393091168634155272090292727243244240416143142278588928008,
  397592887438562125460098763068056552569704263338134994977, 4022860717232131899340382847367440086451886146254802996, 2496345732456051459268636707161437565974391411729956907, 400849488600642620654273214332919418347504699074051833887,
  393378499763750342603548680601727512567946579920666497084, 3065036388862362878606294433100283490223069261633163354, 393091168633441647222973222523730968291873307096361599009, 3256601254607680139049144342970455727363051206300209198,
  4118643150061587631898504887584239545408636407056433191, 3927078284404074068174832893337580103556217691432615983, 1730077500687983492938912995874804413695847414705754152, 4022860717232131899340382847367440085295850725666455571,
  393091168634088372236684089523301431305331571420451242027, 2298771080231360433288338152197062483970659470056689709, 395389885638290822484595794637077267422706741381147787289, 395581514809149236331409234267096290805793587505062150170,
  1245159934552322234028848278635000599508149731690352672, 395198279849652221070993862009358698581864338165020688402, 1724076483106929646393377962416144634558234760492617730, 4022860717232131899340382847367440085295850725666455571,
  400753663876146153507420568313005002112353954436297457707, 3735507572652208823695905105255220271131319861030424626, 2969248110027757084688220537739608579336549627191234633, 401615692617883215990247138515776975155521143899309539360,
  395677234396581759659992161657790570510253419087885107241, 1399943034199224433595739610879337557594188
]

private theorem localCoverage173 :
    indexedCliqueCoverage localPlan173 localIndex173 17901563167367 34976323888063 localTags173 = true := by decide +kernel

theorem localCovered173 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563167367 x) (upper : packedSubset x 34976323888063)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan173 localIndex173 localIndexSound173
    localCoverage173 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows173 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8
end
