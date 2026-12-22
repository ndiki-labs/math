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

import all RamseyC11.EightEdgeEars.Part11Segment006


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys408 : List Nat := [17902100040215, 17902100040343, 17902100040471, 17902100044311, 17902100302359, 17902100302615, 17902133594647, 17902133594903, 17902133856791, 17902133857047, 17910689974807, 17910689978903, 20101123295767, 20101123295895, 20101123303959]

private def localRows408 : List LiftReceipt := [liftRows156[26]'(by decide), liftRows157[5]'(by decide), liftRows157[1]'(by decide), liftRows157[7]'(by decide), liftRows156[30]'(by decide), liftRows157[3]'(by decide), liftRows156[29]'(by decide), liftRows157[2]'(by decide), liftRows156[31]'(by decide), liftRows157[4]'(by decide), liftRows156[28]'(by decide), liftRows157[8]'(by decide), liftRows156[27]'(by decide), liftRows157[6]'(by decide), liftRows157[0]'(by decide)]

private theorem alignedRows408 :
    localRows408.map (fun row => row.record.core) = localKeys408 := by rfl

private def localPlan408 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch1[56]'(by decide),
  batch3[2]'(by decide), batch3[25]'(by decide), batch3[30]'(by decide), batch3[31]'(by decide), batch3[35]'(by decide), batch4[13]'(by decide),
  batch4[15]'(by decide), batch4[16]'(by decide), batch4[22]'(by decide), batch4[27]'(by decide), batch5[16]'(by decide), batch5[34]'(by decide),
  batch6[55]'(by decide), batch6[57]'(by decide), batch6[59]'(by decide), batch6[63]'(by decide), batch7[22]'(by decide), batch7[40]'(by decide),
  batch10[1]'(by decide), batch10[2]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch11[35]'(by decide), batch12[20]'(by decide),
  batch12[25]'(by decide), batch12[27]'(by decide), batch15[26]'(by decide), batch15[28]'(by decide), batch16[23]'(by decide), batch17[44]'(by decide),
  batch17[58]'(by decide), batch17[59]'(by decide), batch18[7]'(by decide), batch18[8]'(by decide), batch20[8]'(by decide), batch21[44]'(by decide),
  batch22[17]'(by decide), batch27[32]'(by decide), batch27[37]'(by decide), batch28[7]'(by decide), batch28[8]'(by decide), batch30[46]'(by decide),
  batch31[44]'(by decide), batch34[24]'(by decide), batch34[41]'(by decide), batch35[40]'(by decide), batch36[61]'(by decide), batch37[26]'(by decide),
  batch37[29]'(by decide), batch39[22]'(by decide), batch39[34]'(by decide), batch39[44]'(by decide), batch39[45]'(by decide), batch39[46]'(by decide),
  batch39[47]'(by decide), batch39[48]'(by decide), batch40[55]'(by decide), batch42[44]'(by decide), batch42[52]'(by decide), batch42[56]'(by decide),
  batch42[57]'(by decide), batch47[1]'(by decide), batch47[42]'(by decide), batch47[52]'(by decide), batch47[53]'(by decide), batch47[56]'(by decide),
  batch48[36]'(by decide), batch49[11]'(by decide), batch50[8]'(by decide), batch50[11]'(by decide), batch50[25]'(by decide), batch50[30]'(by decide),
  batch57[15]'(by decide), batch57[18]'(by decide), batch57[32]'(by decide), batch60[7]'(by decide), batch60[60]'(by decide), batch60[63]'(by decide),
  batch61[0]'(by decide), batch61[6]'(by decide), batch64[20]'(by decide), batch72[60]'(by decide), batch75[35]'(by decide), batch76[6]'(by decide),
  batch78[46]'(by decide), batch90[36]'(by decide), batch90[43]'(by decide), batch96[62]'(by decide), batch99[2]'(by decide)
]
  ears := #[]
  accepted := localKeys408.contains
  exactCore := true

private def localIndex408 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩,
  ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559507479, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩,
  ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩, ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩,
  ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901575760407, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩,
  ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902100038231, 3, [0, 3, 5, 9], 48⟩,
  ⟨17902100040207, 3, [7, 8, 9], 33⟩, ⟨17902100046359, 3, [0, 4, 9], 15⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903710659095, 3, [0, 4, 9], 24⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩,
  ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17910153110039, 3, [0, 4, 6], 26⟩, ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩,
  ⟨17920886327831, 3, [0, 4, 7, 9], 31⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨18451318983191, 3, [3, 4, 8], 20⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩,
  ⟨19001607473687, 3, [0, 3, 8], 19⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨20109176357399, 3, [0, 3, 4, 6], 26⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22300142363159, 3, [0, 4, 9], 17⟩,
  ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188868119, 3, [2, 3, 8], 15⟩,
  ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩, ⟨26698188874263, 2, [2, 3, 4, 8, 9], 14⟩, ⟨28897212121623, 2, [0, 2, 3, 6, 8], 14⟩, ⟨17901563169463, 3, [0, 3, 8, 9], 47⟩, ⟨17901563173527, 3, [0, 3, 4, 9], 25⟩, ⟨17901563179671, 3, [0, 3, 4], 33⟩,
  ⟨17901563181591, 3, [0, 3, 4, 6], 39⟩, ⟨17901592533655, 3, [0, 3, 8, 9], 32⟩, ⟨17901626088087, 3, [0, 3, 4, 6], 30⟩, ⟨17901630278295, 3, [0, 3, 4, 6], 26⟩, ⟨17901630278423, 3, [0, 4, 5, 6], 29⟩, ⟨17901630286359, 3, [0, 3, 4, 6], 30⟩,
  ⟨17902095850263, 3, [0, 3, 4, 9], 27⟩, ⟨17902100040247, 3, [0, 7, 8, 9], 45⟩, ⟨17902129400471, 3, [0, 3, 5, 6], 36⟩, ⟨17902129404439, 3, [0, 3, 8, 9], 22⟩, ⟨17902162958871, 3, [0, 3, 4, 6], 35⟩, ⟨17902167149079, 3, [0, 3, 4, 6], 35⟩,
  ⟨17904243591703, 3, [0, 4, 7, 9], 25⟩, ⟨17904247523863, 3, [0, 6, 7, 9], 21⟩, ⟨17904276883991, 3, [0, 6, 7, 9], 25⟩, ⟨17910149171991, 3, [0, 4, 7, 9], 36⟩, ⟨17910686042647, 3, [0, 4, 7, 9], 25⟩, ⟨17910689972887, 3, [0, 3, 6, 9], 29⟩,
  ⟨17910689973015, 3, [0, 3, 6, 9], 27⟩, ⟨17910719334935, 3, [0, 3, 6, 9], 22⟩, ⟨17927328782871, 3, [0, 3, 6, 7], 23⟩, ⟨18451851921927, 3, [4, 7, 8], 23⟩, ⟨19001074797335, 3, [0, 3, 9], 23⟩, ⟨19001645220375, 3, [0, 3, 5, 6], 32⟩,
  ⟨20100586428951, 3, [0, 3, 4, 6], 30⟩, ⟨17902100040599, 3, [0, 3, 5, 6], 39⟩, ⟨17902100310535, 3, [0, 4, 6, 7], 35⟩, ⟨20101119099671, 3, [0, 3, 6, 7], 33⟩, ⟨19001607475735, 3, [0, 3, 7], 20⟩
]

private theorem localIndexSound408 : checkSeedIndex localPlan408 localIndex408 = true :=
  index_of_summary_map localPlan408 (by decide +kernel)

private def localTags408 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 3735507663306136637607176948761704082228405920586928187, 396060305668609030636119253825010999378911188675828711464,
  3160818821779622329421244927320261160087312691084984352, 396730839696880078510500697820184218499983553171751895074, 2969248110027757063384221852695115091342905696761221122, 397113972351238782981812352739551578991721175745980071968,
  3256601254607680139049466965065256073840699758089211952, 392612314930258886555678147929000537988763370076812869671, 2969248110027757063383897413362365587047047856157691986, 4028864657771846305241643239592585555265783033292193824,
  392324948631093790371191349849183494993956550593471250475, 1819864762097626364784643439009217720927204756750471189, 4118643150060188369397556847851211903877053527262560280, 2496393961809373610131470131833088002856215633827856431,
  397305537125328034095008645092610685141631617928565620767, 2298771171331300067553061752033915525355543979386998877, 4501768496800599000376152045404177440928872420400037913, 2969248200837788392273051787198985051519478792572899383,
  397113969428235508320006516332181913559155136434114986016, 393570036951328550008971745695343470052199342967916138543, 2969248110027757063383897408405693854028420031537414152, 4028866119182892303293401521780344830059887628898074656,
  399412737584550650189119075961014308909649850436145840171, 676470741228217523977124448535401321611064406092877847, 772250249648052044412704299271038843374198254028914696, 4405930526062884749282794308193413003967286622342610947,
  3735507572652208823695905100241729135252973076922302469, 3262542350376291137950869759814863439498929288755347496, 400562072704041783845861606369904813905872366036597604391, 395677240243413460694672426920494061381680368715273605155,
  394719486067233766185717260788457442586470180953003790412, 1724076483106929646393377962412518853235955872517656596, 383128269901188410540429356539983275916246367478480915, 394144781240623717889348765549596462518944176949682307118,
  393659859289089721714017392153708312189171558325005193224, 393378455918768111981129473553937988141674803734826389515, 102
]

private theorem localCoverage408 :
    indexedCliqueCoverage localPlan408 localIndex408 17902100040199 34976860765183 localTags408 = true := by decide +kernel

theorem localCovered408 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902100040199 x) (upper : packedSubset x 34976860765183)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan408 localIndex408 localIndexSound408
    localCoverage408 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows408 kept (equal rfl ▸ correct) noClique

private def localKeys409 : List Nat := []

private def localRows409 : List LiftReceipt := []

private theorem alignedRows409 :
    localRows409.map (fun row => row.record.core) = localKeys409 := by rfl

private def localPlan409 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide),
  batch10[31]'(by decide), batch12[19]'(by decide), batch12[21]'(by decide), batch12[22]'(by decide), batch12[23]'(by decide), batch12[24]'(by decide)
]
  ears := #[]
  accepted := localKeys409.contains
  exactCore := true

private def localIndex409 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩,
  ⟨17902095846935, 3, [0, 4, 6, 7], 31⟩, ⟨17902100038223, 2, [1, 2, 6, 7, 9], 31⟩, ⟨17902100038287, 3, [7, 8, 9], 33⟩, ⟨17902100038415, 3, [7, 8, 9], 33⟩, ⟨17902100039183, 3, [2, 6, 9], 33⟩, ⟨17902100039191, 2, [3, 4, 6, 8, 9], 30⟩
]

private theorem localIndexSound409 : checkSeedIndex localPlan409 localIndex409 = true :=
  index_of_summary_map localPlan409 (by decide +kernel)

private def localTags409 : Array Nat :=
  #[
  383128361423448045270255518146052894648693156716740619, 4405930526064280608840324286808759877645681173523857454, 4405930526064280268552765069011761586642525618881564672, 766258001078234398074309088231442257251249588313853952,
  287354697426804154550436583145697350835643639625154563, 287354606082953884092011325696186875134655462965641220, 9679873272887626494341270415805728990042904428557500420, 4405930526064277206021847374282660071528119725357137932,
  392318925690832068984190657491757769585473099531808870400, 392318925690832068984185465115671072243580231441667526658, 373668646913
]

private theorem localCoverage409 :
    indexedCliqueCoverage localPlan409 localIndex409 17902100039175 34976860766207 localTags409 = true := by decide +kernel

theorem localCovered409 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902100039175 x) (upper : packedSubset x 34976860766207)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan409 localIndex409 localIndexSound409
    localCoverage409 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows409 kept (equal rfl ▸ correct) noClique

private def localKeys410 : List Nat := [17902100169239, 17902100169367, 17902100169495, 17902100173335, 17902100173591, 17902100431383, 17902100431639, 17902133723671, 17902133723927, 17902133985815, 17902133986071]

private def localRows410 : List LiftReceipt := [liftRows157[9]'(by decide), liftRows157[17]'(by decide), liftRows157[13]'(by decide), liftRows157[18]'(by decide), liftRows157[19]'(by decide), liftRows157[11]'(by decide), liftRows157[15]'(by decide), liftRows157[10]'(by decide), liftRows157[14]'(by decide), liftRows157[12]'(by decide), liftRows157[16]'(by decide)]

private theorem alignedRows410 :
    localRows410.map (fun row => row.record.core) = localKeys410 := by rfl

private def localPlan410 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch3[18]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide),
  batch4[34]'(by decide), batch5[4]'(by decide), batch5[6]'(by decide), batch5[7]'(by decide), batch5[36]'(by decide), batch7[46]'(by decide),
  batch8[19]'(by decide), batch8[21]'(by decide), batch9[17]'(by decide), batch9[18]'(by decide), batch9[29]'(by decide), batch9[43]'(by decide),
  batch10[4]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch11[14]'(by decide), batch11[35]'(by decide), batch12[26]'(by decide),
  batch12[30]'(by decide), batch13[33]'(by decide), batch15[54]'(by decide), batch16[18]'(by decide), batch16[28]'(by decide), batch17[43]'(by decide),
  batch17[58]'(by decide), batch17[62]'(by decide), batch18[7]'(by decide), batch18[10]'(by decide), batch19[58]'(by decide), batch20[11]'(by decide),
  batch21[38]'(by decide), batch27[56]'(by decide), batch27[58]'(by decide), batch28[7]'(by decide), batch28[13]'(by decide), batch28[42]'(by decide),
  batch30[39]'(by decide), batch30[41]'(by decide), batch30[48]'(by decide), batch30[61]'(by decide), batch33[43]'(by decide), batch33[55]'(by decide),
  batch33[62]'(by decide), batch34[41]'(by decide), batch36[61]'(by decide), batch37[1]'(by decide), batch37[29]'(by decide), batch39[20]'(by decide),
  batch39[22]'(by decide), batch42[50]'(by decide), batch43[10]'(by decide), batch43[13]'(by decide), batch43[22]'(by decide), batch43[46]'(by decide),
  batch43[51]'(by decide), batch47[15]'(by decide), batch48[53]'(by decide), batch48[57]'(by decide), batch49[17]'(by decide), batch49[18]'(by decide),
  batch49[25]'(by decide), batch49[26]'(by decide), batch79[1]'(by decide), batch90[40]'(by decide), batch90[46]'(by decide), batch96[37]'(by decide),
  batch96[62]'(by decide)
]
  ears := #[]
  accepted := localKeys410.contains
  exactCore := true

private def localIndex410 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩,
  ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298447, 3, [5, 8, 9], 33⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901580075543, 2, [0, 3, 4, 8, 9], 25⟩,
  ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626737175, 3, [0, 8, 9], 30⟩, ⟨17901630407191, 3, [0, 3, 8, 9], 24⟩,
  ⟨17901659767319, 3, [5, 6, 8, 9], 34⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902100042255, 3, [6, 8, 9], 33⟩,
  ⟨17902100169231, 3, [6, 7, 9], 33⟩, ⟨17902163083799, 3, [0, 6, 9], 26⟩, ⟨17903706587799, 3, [3, 4, 5, 9], 29⟩, ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩, ⟨17903710781975, 3, [0, 5, 6, 9], 40⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩,
  ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨17910153232919, 3, [0, 6, 7, 9], 32⟩,
  ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451314918039, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨18451319112215, 3, [0, 8, 9], 19⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩,
  ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070735895, 3, [0, 5, 9], 19⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19001074926103, 3, [0, 3, 5], 23⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨20100582621719, 3, [4, 7, 8], 18⟩,
  ⟨20100586553879, 3, [4, 7, 8], 18⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22299609809431, 3, [0, 5, 7, 8], 17⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26697656320535, 3, [0, 3, 8], 17⟩,
  ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨17901563171511, 3, [0, 3, 8, 9], 39⟩, ⟨17901563298487, 3, [0, 3, 8, 9], 47⟩, ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩, ⟨17901563310615, 3, [0, 3, 4, 9], 31⟩, ⟨17901563822743, 3, [0, 3, 5, 9], 31⟩,
  ⟨17901563953943, 3, [0, 3, 5, 9], 39⟩, ⟨17901597377047, 3, [0, 3, 5, 9], 31⟩, ⟨17902095979063, 3, [0, 3, 4, 9], 39⟩, ⟨17902095983255, 3, [0, 3, 4], 33⟩, ⟨17902100169271, 3, [0, 7, 8, 9], 43⟩, ⟨17902100177431, 3, [0, 3, 4, 9], 31⟩,
  ⟨17902100693527, 3, [0, 3, 5, 9], 23⟩, ⟨17902100824599, 3, [0, 3, 5, 9], 37⟩, ⟨20101123297815, 3, [3, 4, 6], 23⟩, ⟨17902100173463, 3, [3, 4, 5, 9], 31⟩, ⟨17902100693783, 3, [0, 3, 5, 9], 43⟩, ⟨18451856114183, 2, [0, 2, 6, 7, 8], 20⟩,
  ⟨20101119099671, 3, [0, 3, 6, 7], 33⟩
]

private theorem localIndexSound410 : checkSeedIndex localPlan410 localIndex410 = true :=
  index_of_summary_map localPlan410 (by decide +kernel)

private def localTags410 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 2969248201194598614022126617651801962944826131738726453, 396922406024081033391411743503820220758374477664897531936,
  2969248110027757084610331489619697746146015556252799021, 3160818821779622307883271846162133312040233334099152962, 399125358133431878016814203335693179424701043919129346082, 3831295851486814617343983044943417663358672011201286145,
  395294106126748882955988118694146056319988104851014418473, 1245159935487556992208527641882658106772801102815432732, 3927078284404074068174510350563953649944489787382759442, 394910977857763409728920649013541473547790363759005597738,
  4501768496800599000376152045404177440928872420400041999, 399029528931860096030132005220533285935239525464276078645, 4022860717232131899340382847367440085295850725666455571, 392324884324932543469518592454733896783348191157896020011,
  397491099603625823524742530555173660751376587271090143258, 392899618381887557642497617854190603074480105044837470258, 2394559359065967566777140790297240270102682377667547156, 397395318632321705471095133865976766427400416075953668122,
  397975938247447890780713125858175176049583542926161350707, 287354606082954564952706088509598976710671773649014787, 383128269901186368814752774578148179542406125438500868, 1245159935487556992208201850657653875583639602471305262,
  3927078284404074068174510350563953649944489787382759442, 395006760290546864368267241065651292574859457419492917290, 478972085685111512799844266894952964674023247447920665, 3831295851486814617343983044943342565509482891107762189,
  395102542723397233833682964447679859251025088827034828841, 383128269901187049374615673997294643703014627753267227, 766258092401174997582355072654682193360565714607734830, 287354697426805515679904266899551204332947466791157763,
  1310873175722237493252
]

private theorem localCoverage410 :
    indexedCliqueCoverage localPlan410 localIndex410 17902100169223 34976860894207 localTags410 = true := by decide +kernel

theorem localCovered410 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902100169223 x) (upper : packedSubset x 34976860894207)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan410 localIndex410 localIndexSound410
    localCoverage410 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows410 kept (equal rfl ▸ correct) noClique

private def localKeys411 : List Nat := [17902100171287, 17902100171415, 17902100171543, 17902100433431, 17902100433687, 17902133725719, 17902133725975, 17902133987863, 17902133988119]

private def localRows411 : List LiftReceipt := [liftRows157[20]'(by decide), liftRows157[28]'(by decide), liftRows157[24]'(by decide), liftRows157[22]'(by decide), liftRows157[26]'(by decide), liftRows157[21]'(by decide), liftRows157[25]'(by decide), liftRows157[23]'(by decide), liftRows157[27]'(by decide)]

private theorem alignedRows411 :
    localRows411.map (fun row => row.record.core) = localKeys411 := by rfl

private def localPlan411 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[56]'(by decide), batch3[25]'(by decide), batch3[51]'(by decide),
  batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[22]'(by decide), batch4[27]'(by decide), batch5[16]'(by decide),
  batch6[55]'(by decide), batch7[17]'(by decide), batch8[19]'(by decide), batch9[17]'(by decide), batch9[18]'(by decide), batch9[20]'(by decide),
  batch10[4]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch11[14]'(by decide), batch11[19]'(by decide), batch11[35]'(by decide),
  batch15[26]'(by decide), batch15[28]'(by decide), batch15[56]'(by decide), batch17[58]'(by decide), batch17[59]'(by decide), batch18[7]'(by decide),
  batch18[8]'(by decide), batch18[10]'(by decide), batch20[11]'(by decide), batch21[38]'(by decide), batch27[32]'(by decide), batch28[7]'(by decide),
  batch28[8]'(by decide), batch28[42]'(by decide), batch30[39]'(by decide), batch30[40]'(by decide), batch30[48]'(by decide), batch30[61]'(by decide),
  batch33[43]'(by decide), batch33[45]'(by decide), batch34[41]'(by decide), batch36[61]'(by decide), batch37[1]'(by decide), batch37[29]'(by decide),
  batch39[20]'(by decide), batch39[22]'(by decide), batch39[34]'(by decide), batch42[44]'(by decide), batch42[57]'(by decide), batch43[13]'(by decide),
  batch48[52]'(by decide), batch48[56]'(by decide), batch48[57]'(by decide), batch48[58]'(by decide), batch62[18]'(by decide), batch62[61]'(by decide),
  batch72[29]'(by decide), batch89[9]'(by decide), batch90[30]'(by decide), batch96[62]'(by decide), batch99[8]'(by decide)
]
  ears := #[]
  accepted := localKeys411.contains
  exactCore := true

private def localIndex411 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩,
  ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩,
  ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩,
  ⟨17901659767319, 3, [5, 6, 8, 9], 34⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902095976975, 3, [7, 8, 9], 32⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩,
  ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706589719, 3, [0, 4, 7, 9], 36⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩,
  ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩, ⟨17910153232919, 3, [0, 6, 7, 9], 32⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩,
  ⟨18451318983191, 3, [3, 4, 8], 20⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19001074926103, 3, [0, 3, 5], 23⟩,
  ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22299609809431, 3, [0, 5, 7, 8], 17⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩,
  ⟨26697656320535, 3, [0, 3, 8], 17⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨17901563169463, 3, [0, 3, 8, 9], 47⟩, ⟨17901563181591, 3, [0, 3, 4, 6], 39⟩, ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩,
  ⟨17902095977015, 3, [0, 3, 4, 9], 41⟩, ⟨17902095981079, 3, [0, 3, 4, 9], 29⟩, ⟨17902095983255, 3, [0, 3, 4], 33⟩, ⟨17902095985175, 3, [0, 3, 4, 9], 35⟩, ⟨17918738975383, 3, [0, 3, 7, 9], 23⟩, ⟨17919275846167, 3, [0, 3, 7, 9], 25⟩,
  ⟨18451314919959, 3, [0, 4, 7, 8], 37⟩, ⟨17901563304599, 3, [0, 3, 4, 9], 43⟩, ⟨17902095981335, 3, [0, 3, 4, 9], 33⟩, ⟨20101119099671, 3, [0, 3, 6, 7], 33⟩, ⟨20100619977239, 3, [0, 3, 6, 8], 30⟩
]

private theorem localIndexSound411 : checkSeedIndex localPlan411 localIndex411 = true :=
  index_of_summary_map localPlan411 (by decide +kernel)

private def localTags411 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 2969248201194597933441815647514782936728341832409157680, 398454895718828869200165764600523520485497896355821060128,
  2394559359067356960949252468049644005085057389785583657, 396916413775801115202858150419992294807519560100271292442, 3065036388863748167846837126969997971183570408161677359, 396156148023004217651881370098088806521134435507569295393,
  293361470204388607025196506866738264186971881262420005, 3160818821779622307883271846162057882137265992555692036, 395677234397830613981546740262837104037832839670461300770, 3831295851486814617343983044943417958505732757033848865,
  395102539799635732814259216507101592440791067608622956585, 3256601254607680139049144342970379948130233525761871897, 395485668070159946911282307560351175514935972766773936167, 3927078284404074068174510350563953651090392014321815584,
  394719408607580085071777270163885752463894808291674095658, 1245159935487556992208201855610698775796699470804815872, 3927078284404074068174510350563953649944489787382759442, 394623633482282535397548901802805677854447191597683245098,
  397395317169950325827528646677576268568408432987301875727, 394330326088218548110806757944608314842130192550163058695, 287354606081560066618429660544212380552880268027367430, 383128361289656185825775596633220344085182738265407492,
  766258003220477955885582795750806962196695279250309166, 287354697404506471893208248450332784487999565300236291, 1882722523503685140484
]

private theorem localCoverage411 :
    indexedCliqueCoverage localPlan411 localIndex411 17902100171271 34976860896255 localTags411 = true := by decide +kernel

theorem localCovered411 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902100171271 x) (upper : packedSubset x 34976860896255)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan411 localIndex411 localIndexSound411
    localCoverage411 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows411 kept (equal rfl ▸ correct) noClique

private def localKeys412 : List Nat := []

private def localRows412 : List LiftReceipt := []

private theorem alignedRows412 :
    localRows412.map (fun row => row.record.core) = localKeys412 := by rfl

private def localPlan412 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch5[4]'(by decide), batch5[6]'(by decide), batch5[7]'(by decide),
  batch5[8]'(by decide), batch5[9]'(by decide)
]
  ears := #[]
  accepted := localKeys412.contains
  exactCore := true

private def localIndex412 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298447, 3, [5, 8, 9], 33⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩,
  ⟨17901563299343, 3, [4, 8, 9], 32⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩
]

private theorem localIndexSound412 : checkSeedIndex localPlan412 localIndex412 = true :=
  index_of_summary_map localPlan412 (by decide +kernel)

private def localTags412 : Array Nat :=
  #[
  383128361334243703346665341826056168059669983619973131, 4405930526064279247721241196771975679404312421929582638, 4405930526064278907438874275833512216029687380796182528, 766258001078234398053540217709953003794477977172512768,
  287354697426804154550436583145697350835643639625154563, 287354606082953884092011325696186875134655462965641220, 9679873272887626494341270415805728990042904428557500420, 4405930526064277206027039671141194899156650221686358028,
  392318925690832068984190657650214094614001774718896771072, 392318925690832068984185465353355559786373244222299377666, 373668646913
]

private theorem localCoverage412 :
    indexedCliqueCoverage localPlan412 localIndex412 17902100170247 34976860897279 localTags412 = true := by decide +kernel

theorem localCovered412 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902100170247 x) (upper : packedSubset x 34976860897279)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan412 localIndex412 localIndexSound412
    localCoverage412 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows412 kept (equal rfl ▸ correct) noClique

private def localKeys413 : List Nat := [17902100103703, 17902100103831, 17902100103959, 17902100107799, 17902100107927, 17902100108055, 17902100365847, 17902116880919, 19001611731479, 19001611731607]

private def localRows413 : List LiftReceipt := [liftRows157[29]'(by decide), liftRows158[2]'(by decide), liftRows158[1]'(by decide), liftRows158[4]'(by decide), liftRows158[6]'(by decide), liftRows158[5]'(by decide), liftRows158[0]'(by decide), liftRows157[31]'(by decide), liftRows157[30]'(by decide), liftRows158[3]'(by decide)]

private theorem alignedRows413 :
    localRows413.map (fun row => row.record.core) = localKeys413 := by rfl

private def localPlan413 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[50]'(by decide), batch2[2]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide),
  batch2[26]'(by decide), batch2[34]'(by decide), batch2[60]'(by decide), batch3[2]'(by decide), batch3[30]'(by decide), batch4[23]'(by decide),
  batch4[57]'(by decide), batch4[58]'(by decide), batch4[59]'(by decide), batch4[60]'(by decide), batch5[0]'(by decide), batch5[16]'(by decide),
  batch5[36]'(by decide), batch6[50]'(by decide), batch6[57]'(by decide), batch7[7]'(by decide), batch7[11]'(by decide), batch8[16]'(by decide),
  batch8[26]'(by decide), batch8[43]'(by decide), batch9[8]'(by decide), batch9[59]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide),
  batch11[35]'(by decide), batch11[54]'(by decide), batch12[29]'(by decide), batch13[32]'(by decide), batch15[22]'(by decide), batch15[42]'(by decide),
  batch15[44]'(by decide), batch16[26]'(by decide), batch17[42]'(by decide), batch17[43]'(by decide), batch17[53]'(by decide), batch18[7]'(by decide),
  batch18[11]'(by decide), batch18[33]'(by decide), batch19[3]'(by decide), batch20[2]'(by decide), batch20[10]'(by decide), batch20[56]'(by decide),
  batch27[30]'(by decide), batch27[45]'(by decide), batch27[47]'(by decide), batch28[9]'(by decide), batch28[12]'(by decide), batch30[33]'(by decide),
  batch31[15]'(by decide), batch31[51]'(by decide), batch33[37]'(by decide), batch33[54]'(by decide), batch34[19]'(by decide), batch36[30]'(by decide),
  batch36[61]'(by decide), batch37[12]'(by decide), batch37[29]'(by decide), batch39[2]'(by decide), batch39[10]'(by decide), batch39[44]'(by decide),
  batch39[47]'(by decide), batch39[49]'(by decide), batch42[56]'(by decide), batch43[1]'(by decide), batch43[4]'(by decide), batch43[6]'(by decide),
  batch43[35]'(by decide), batch46[26]'(by decide), batch49[15]'(by decide), batch49[16]'(by decide), batch49[26]'(by decide), batch60[13]'(by decide),
  batch60[14]'(by decide), batch60[63]'(by decide), batch61[0]'(by decide), batch62[6]'(by decide), batch62[14]'(by decide), batch62[15]'(by decide),
  batch62[58]'(by decide), batch75[36]'(by decide), batch76[4]'(by decide), batch78[40]'(by decide), batch78[63]'(by decide), batch90[34]'(by decide),
  batch90[45]'(by decide), batch93[60]'(by decide), batch99[2]'(by decide)
]
  ears := #[]
  accepted := localKeys413.contains
  exactCore := true

private def localIndex413 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩,
  ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩,
  ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232855, 3, [0, 3, 5], 31⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩,
  ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩,
  ⟨17901592855063, 3, [3, 5, 6, 7], 27⟩, ⟨17901596787223, 3, [0, 3, 5, 6], 28⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901642924567, 3, [4, 5, 6], 25⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩,
  ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902096433687, 3, [0, 3, 5, 7], 27⟩, ⟨17902100103695, 3, [6, 7, 9], 33⟩, ⟨17902163018263, 3, [0, 3, 4], 26⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩,
  ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903710716439, 3, [0, 5, 7, 9], 33⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩,
  ⟨17905858396695, 2, [3, 5, 7, 8, 9], 21⟩, ⟨17905874911767, 3, [5, 6, 9], 24⟩, ⟨17906395005463, 3, [0, 3, 5, 9], 29⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨17910153167383, 3, [0, 3, 6, 9], 21⟩, ⟨17910702555671, 3, [0, 4, 9], 26⟩,
  ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451318985239, 3, [0, 6, 8], 35⟩, ⟨18451319046679, 2, [0, 2, 6, 7, 8], 18⟩, ⟨19001070670359, 3, [0, 3, 8], 19⟩,
  ⟨19001087443479, 2, [0, 2, 5, 6, 8], 17⟩, ⟨19001607733783, 3, [3, 5, 7], 19⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100599071255, 2, [0, 2, 3, 4, 8], 16⟩, ⟨21200630727191, 3, [0, 3, 9], 19⟩,
  ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22299622326807, 3, [4, 5, 8], 18⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩,
  ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩, ⟨26698188931607, 3, [0, 3, 8], 17⟩, ⟨17901563179671, 3, [0, 3, 4], 33⟩, ⟨17901563233175, 3, [0, 3, 5], 17⟩, ⟨17901563236919, 3, [0, 3, 8, 9], 35⟩, ⟨17901563245079, 3, [0, 3, 4], 37⟩,
  ⟨17901563495191, 3, [0, 5, 6, 7], 31⟩, ⟨17901580010119, 3, [3, 5, 6, 8], 31⟩, ⟨17902100103735, 3, [0, 7, 8, 9], 45⟩, ⟨17902100111895, 3, [0, 4, 6, 7], 34⟩, ⟨17902100824599, 3, [0, 3, 5, 9], 37⟩, ⟨17910153102231, 3, [0, 3, 9], 23⟩,
  ⟨17910153106071, 3, [0, 3, 6, 9], 29⟩, ⟨17910689972887, 3, [0, 3, 6, 9], 29⟩, ⟨17910689973015, 3, [0, 3, 6, 9], 27⟩, ⟨17918738846615, 3, [0, 5, 6, 7], 25⟩, ⟨17918738911895, 3, [0, 3, 7, 9], 25⟩, ⟨17918738912023, 3, [0, 3, 7, 9], 23⟩,
  ⟨17919275778839, 3, [0, 3, 7, 9], 25⟩, ⟨19001074799255, 3, [0, 3, 8, 9], 25⟩, ⟨19001611666199, 3, [0, 3, 9], 17⟩, ⟨20100582294295, 3, [0, 3, 9], 23⟩, ⟨20101119164951, 3, [0, 3, 7, 8], 18⟩, ⟨17902096433815, 3, [0, 3, 5, 7], 29⟩,
  ⟨17902100627991, 3, [0, 3, 5, 7], 33⟩, ⟨17910153167383, 3, [0, 3, 6, 7], 28⟩, ⟨19001607475735, 3, [0, 3, 7], 20⟩
]

private theorem localIndexSound413 : checkSeedIndex localPlan413 localIndex413 = true :=
  index_of_summary_map localPlan413 (by decide +kernel)

private def localTags413 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 392420701834424325594280876485430252779825124341782024259, 3735507572652208823695905100241804712720322893296963630,
  396826551977674144247317241032064360064206871607751802920, 3160818821779622307883271846162133680964981756373831723, 397305535755394656832594224108667685532028008250925842466, 293376085666782945475942918943966088817899697293037569,
  3160818821779622307883271846162057882137265992555692036, 4022860809625520220775593677067737156460000623121072162, 400945162973181839905809398461263047449623339697224552534, 1819864762097626364784643439009141757218783401584562248,
  4118643150060188369397556847851211903877053527262560280, 397018198687600356720747543438271797370415165428396523567, 393665782848154427688038577106770516295835168574985408513, 3065036388862362857052744223633632370134420816694345731,
  4118643150061598180620723754043452935914057317004476449, 394144719856618308505962768223614241716039169668248703045, 393474235428570592703873952034493453890088811322208161881, 6806441211273727362679737664784629274565564565360476163,
  2394559359065967566777140790297240270102682377398976518, 398640471259275240168511290825536392639090641612727844890, 394048934500742375883707886014132087900456971853232607294, 2298771080231360411963252728277938891661364785924476958,
  4501768496800599000376152045404177440928872420400037913, 394336278876379375848395789042472250884694458804656148543, 1724076483106929646393377957452295145435561429212991506, 4022860717232131899340382847367440085295850725666455571,
  394815201271031132105543121036644236761211900025308643371, 1245159935487556992208526611842801001663826675272781847, 3927078284404074068174510350563953649944489787382759442, 395581453426861019356048031905597851049693165839387918378,
  383128269899792572188242758738542189825909813908279322, 4405930526062884770576728164339938187392619488647446574, 305211838470
]

private theorem localCoverage413 :
    indexedCliqueCoverage localPlan413 localIndex413 17902100103687 34976860828671 localTags413 = true := by decide +kernel

theorem localCovered413 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902100103687 x) (upper : packedSubset x 34976860828671)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan413 localIndex413 localIndexSound413
    localCoverage413 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows413 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys414 : List Nat := [17902100105751, 17902100367895]

private def localRows414 : List LiftReceipt := [liftRows158[7]'(by decide), liftRows158[8]'(by decide)]

private theorem alignedRows414 :
    localRows414.map (fun row => row.record.core) = localKeys414 := by rfl

private def localPlan414 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch2[7]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide), batch2[20]'(by decide),
  batch2[21]'(by decide), batch3[31]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[27]'(by decide),
  batch4[63]'(by decide), batch5[34]'(by decide), batch7[22]'(by decide), batch7[40]'(by decide), batch8[14]'(by decide), batch10[15]'(by decide),
  batch11[35]'(by decide), batch13[32]'(by decide), batch15[47]'(by decide), batch17[59]'(by decide), batch18[8]'(by decide), batch20[2]'(by decide),
  batch27[49]'(by decide), batch31[44]'(by decide), batch33[54]'(by decide), batch37[29]'(by decide), batch39[22]'(by decide), batch39[49]'(by decide),
  batch41[10]'(by decide), batch42[57]'(by decide), batch43[4]'(by decide), batch48[45]'(by decide), batch49[16]'(by decide), batch62[59]'(by decide),
  batch75[27]'(by decide), batch78[63]'(by decide), batch89[5]'(by decide), batch90[37]'(by decide), batch90[38]'(by decide), batch90[39]'(by decide),
  batch93[60]'(by decide), batch98[30]'(by decide)
]
  ears := #[]
  accepted := localKeys414.contains
  exactCore := true

private def localIndex414 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩,
  ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩,
  ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩,
  ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902163018263, 3, [0, 3, 4], 26⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩,
  ⟨18451314854423, 3, [0, 7, 8], 22⟩, ⟨19001607473687, 3, [0, 3, 8], 19⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26698188931607, 3, [0, 3, 8], 17⟩,
  ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901563181591, 3, [0, 3, 4, 6], 39⟩, ⟨17901563236919, 3, [0, 3, 8, 9], 35⟩, ⟨17902095911479, 3, [0, 3, 7, 9], 51⟩, ⟨17902100111895, 3, [0, 4, 6, 7], 34⟩, ⟨17919275780631, 3, [0, 3, 7, 9], 23⟩,
  ⟨19001070930455, 3, [0, 5, 7, 8], 23⟩, ⟨20101119164951, 3, [0, 3, 7, 8], 18⟩, ⟨17901563239063, 3, [0, 3, 4, 9], 33⟩, ⟨17902100105879, 3, [0, 3, 6, 7], 34⟩, ⟨17902100106007, 3, [0, 3, 6, 7], 31⟩, ⟨17902100109847, 3, [0, 3, 6, 7], 28⟩,
  ⟨17910153167383, 3, [0, 3, 6, 7], 28⟩, ⟨17902100110103, 3, [0, 3, 4, 9], 33⟩
]

private theorem localIndexSound414 : checkSeedIndex localPlan414 localIndex414 = true :=
  index_of_summary_map localPlan414 (by decide +kernel)

private def localTags414 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 393761582817730990332805409965135740448473046666847129629, 3927078284404074068174510350563953649944489787382763533,
  394240494981848975340596994854565788243981166102056730666, 396150104622366292180425076249902528417082268102706597888, 395192354829955610593628137276628754187045279494121590801, 392510487633440305091490642612412955461203609263335215113,
  287354606081560066618429818982403521787336017494675464, 393378482316808323674402263566090728214837981752022925316, 9775658629432581132248932279727874045085661411009626115, 393091095466836109849352589560674433552759797521089822727,
  8086234083650324522749747462152
]

private theorem localCoverage414 :
    indexedCliqueCoverage localPlan414 localIndex414 17902100105735 34976860830719 localTags414 = true := by decide +kernel

theorem localCovered414 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902100105735 x) (upper : packedSubset x 34976860830719)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan414 localIndex414 localIndexSound414
    localCoverage414 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows414 kept (equal rfl ▸ correct) noClique

private def localKeys415 : List Nat := []

private def localRows415 : List LiftReceipt := []

private theorem alignedRows415 :
    localRows415.map (fun row => row.record.core) = localKeys415 := by rfl

private def localPlan415 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[15]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide),
  batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide),
  batch4[57]'(by decide), batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide), batch4[62]'(by decide), batch10[22]'(by decide),
  batch11[6]'(by decide)
]
  ears := #[]
  accepted := localKeys415.contains
  exactCore := true

private def localIndex415 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩,
  ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩,
  ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563233815, 3, [0, 2, 4, 9], 31⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩,
  ⟨17902095910423, 3, [2, 3, 4, 9], 34⟩
]

private theorem localIndexSound415 : checkSeedIndex localPlan415 localIndex415 = true :=
  index_of_summary_map localPlan415 (by decide +kernel)

private def localTags415 : Array Nat :=
  #[
  383128361401146959789357974066053713001437363442548747, 4405930526064280268589111147021505380042256715436130350, 4405930526064279928223667476346484674611143720150306820, 766258001078234398069116157547607315508018343632965632,
  287354697493707751275496136324158414493095097274728451, 287354606082954904959881275945716575773444181402189828, 9679877657347936996652963780577155702347511081093431300, 4405930526064278567182468839187722890797732430405304332,
  392702049576048541198801013911348461277477931858935615492, 392318925690832068984206233590051748925715315085088854022, 373668646917
]

private theorem localCoverage415 :
    indexedCliqueCoverage localPlan415 localIndex415 17902100104711 34976860831743 localTags415 = true := by decide +kernel

theorem localCovered415 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902100104711 x) (upper : packedSubset x 34976860831743)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan415 localIndex415 localIndexSound415
    localCoverage415 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows415 kept (equal rfl ▸ correct) noClique

private def localKeys416 : List Nat := [17902100234775, 17902100235031]

private def localRows416 : List LiftReceipt := [liftRows158[9]'(by decide), liftRows158[10]'(by decide)]

private theorem alignedRows416 :
    localRows416.map (fun row => row.record.core) = localKeys416 := by rfl

private def localPlan416 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch2[2]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide),
  batch2[34]'(by decide), batch3[51]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide),
  batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[57]'(by decide), batch4[59]'(by decide),
  batch4[60]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch5[0]'(by decide), batch5[9]'(by decide), batch5[16]'(by decide),
  batch5[36]'(by decide), batch7[7]'(by decide), batch7[11]'(by decide), batch7[17]'(by decide), batch7[46]'(by decide), batch8[16]'(by decide),
  batch8[23]'(by decide), batch9[18]'(by decide), batch9[23]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch11[14]'(by decide),
  batch11[35]'(by decide), batch12[29]'(by decide), batch15[44]'(by decide), batch15[59]'(by decide), batch17[43]'(by decide), batch17[53]'(by decide),
  batch18[7]'(by decide), batch18[10]'(by decide), batch19[58]'(by decide), batch19[61]'(by decide), batch21[38]'(by decide), batch27[47]'(by decide),
  batch27[58]'(by decide), batch27[61]'(by decide), batch30[39]'(by decide), batch30[43]'(by decide), batch33[37]'(by decide), batch33[47]'(by decide),
  batch36[61]'(by decide), batch37[1]'(by decide), batch39[2]'(by decide), batch39[20]'(by decide), batch41[10]'(by decide), batch41[61]'(by decide),
  batch43[4]'(by decide), batch43[6]'(by decide), batch43[13]'(by decide), batch43[27]'(by decide), batch43[35]'(by decide), batch43[49]'(by decide),
  batch48[45]'(by decide), batch48[57]'(by decide), batch48[58]'(by decide), batch48[63]'(by decide), batch49[1]'(by decide), batch62[26]'(by decide),
  batch78[40]'(by decide), batch89[13]'(by decide), batch89[15]'(by decide), batch90[41]'(by decide), batch90[42]'(by decide), batch90[44]'(by decide),
  batch98[31]'(by decide)
]
  ears := #[]
  accepted := localKeys416.contains
  exactCore := true

private def localIndex416 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩,
  ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩,
  ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩,
  ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901580075543, 2, [0, 3, 4, 8, 9], 25⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩,
  ⟨17901592723991, 3, [0, 3, 5, 9], 37⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626278423, 3, [4, 5, 6, 9], 35⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩,
  ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902100103695, 3, [6, 7, 9], 33⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903706653207, 3, [0, 5, 7, 9], 25⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩,
  ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨17910149104151, 3, [0, 3, 7, 9], 37⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩,
  ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨18451314983447, 3, [0, 5, 8, 9], 21⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070797335, 3, [0, 3, 5, 7], 25⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨20100582425111, 3, [4, 7, 8], 18⟩,
  ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22299609809431, 3, [0, 5, 7, 8], 17⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26697656320535, 3, [0, 3, 8], 17⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901559173783, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901563236919, 3, [0, 3, 8, 9], 35⟩, ⟨17901563245079, 3, [0, 3, 4], 37⟩, ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩, ⟨17901563363991, 3, [0, 3, 5, 9], 29⟩, ⟨17901563495191, 3, [0, 5, 6, 7], 31⟩, ⟨17901563888151, 3, [0, 3, 5, 7], 33⟩,
  ⟨17902095911479, 3, [0, 3, 7, 9], 51⟩, ⟨17902095983255, 3, [0, 3, 4], 33⟩, ⟨17902095985175, 3, [0, 3, 4, 9], 35⟩, ⟨17902096040503, 3, [0, 3, 7, 9], 41⟩, ⟨17902096048663, 3, [0, 4, 5, 9], 31⟩, ⟨17918739042839, 3, [0, 5, 7, 9], 33⟩,
  ⟨20100582294295, 3, [0, 3, 9], 23⟩, ⟨17901563366039, 3, [0, 3, 5, 9], 37⟩, ⟨17901563368215, 3, [0, 3, 9], 19⟩, ⟨17902100236823, 3, [0, 3, 6, 7], 27⟩, ⟨17902100238871, 3, [0, 3, 9], 19⟩, ⟨17902100496919, 3, [0, 5, 6, 7], 33⟩,
  ⟨17902100237079, 3, [0, 3, 6, 7], 33⟩
]

private theorem localIndexSound416 : checkSeedIndex localPlan416 localIndex416 = true :=
  index_of_summary_map localPlan416 (by decide +kernel)

private def localTags416 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 395389892944973882247287950368862358471453601707775164459, 1245159935487556992208528671854815513543798315005251614,
  3927078284404074068174510350563953649944489787382759442, 395964583157348104392804551313924444337543778048408223786, 4405930526062884770607884248011339857025271957901152287, 398257345911687388310407135887538838452655396812730728453,
  392510487633440305091558144927646946162568971115477536785, 287354606081560066618430452842762484670861011912757264, 3160818821779622307883271846162057882137265992555692036, 395102539800460862428330205503949330674079257528560451618,
  1724076483106929646393377962419772168344563348818890778, 399406710260631457355793915852147209458930544249035816979, 395772994907264375640408494746764415157377873685706313780, 4405930526064280268807187615079968140440537578445344774,
  4405930526064281289373904347534477838623695432540033086, 670475568406283484715177617286279469570598532105113602, 392995351125063505817947059859726107654929163786687545352, 383128269901187730240181379268487207870733511517540429,
  383128269899792572183054814530302592851875469330022446, 4405930526062884770561151036079846161714015206142902318, 4405930526062884749282794308122010821628279086859751428, 394426107059522666143196891062184959062869196733370535958,
  392606268604744423123896028577391476012963252069753622545, 393857372467301800896589802629407165899556961219328020496, 4405930526064280608861093474242899188159785532026912839, 393085173461265013413426946587689457338253654926698614792,
  383128269899824558746310371087394204569185981980676109, 394426107059522666143196565667167334343291971892171571246, 393282686639477092574705422494219755437282325344892948492, 393186879361143502564805498133739276397827534509975011331,
  11884344136520830394549726871555
]

private theorem localCoverage416 :
    indexedCliqueCoverage localPlan416 localIndex416 17902100234759 34976860962815 localTags416 = true := by decide +kernel

theorem localCovered416 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902100234759 x) (upper : packedSubset x 34976860962815)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan416 localIndex416 localIndexSound416
    localCoverage416 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows416 kept (equal rfl ▸ correct) noClique

private def localKeys417 : List Nat := [17902100070935]

private def localRows417 : List LiftReceipt := [liftRows158[11]'(by decide)]

private theorem alignedRows417 :
    localRows417.map (fun row => row.record.core) = localKeys417 := by rfl

private def localPlan417 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[61]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide),
  batch4[17]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide),
  batch4[39]'(by decide), batch4[40]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide),
  batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[23]'(by decide), batch5[38]'(by decide), batch5[39]'(by decide),
  batch7[44]'(by decide), batch8[42]'(by decide), batch9[14]'(by decide), batch10[48]'(by decide), batch10[60]'(by decide), batch10[61]'(by decide),
  batch12[19]'(by decide), batch12[23]'(by decide), batch12[25]'(by decide), batch12[28]'(by decide), batch12[62]'(by decide), batch16[25]'(by decide),
  batch18[9]'(by decide), batch20[9]'(by decide), batch28[11]'(by decide), batch30[59]'(by decide), batch33[39]'(by decide), batch37[0]'(by decide),
  batch39[3]'(by decide), batch49[14]'(by decide), batch49[21]'(by decide)
]
  ears := #[]
  accepted := localKeys417.contains
  exactCore := true

private def localIndex417 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩,
  ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩,
  ⟨17901563200031, 2, [1, 5, 8, 9], 30⟩, ⟨17901563200047, 2, [1, 3, 8, 9], 29⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩,
  ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563462159, 3, [5, 8, 9], 40⟩, ⟨17901563724303, 2, [1, 3, 5, 8, 9], 26⟩, ⟨17901563724311, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901579977239, 2, [0, 5, 6, 8], 25⟩, ⟨17901596754455, 3, [3, 5, 8, 9], 33⟩, ⟨17901626114583, 3, [9], 29⟩, ⟨17902095876663, 2, [0, 1, 5, 7, 9], 29⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095884823, 3, [0, 4, 7], 37⟩,
  ⟨17902100038223, 2, [1, 2, 6, 7, 9], 31⟩, ⟨17902100039183, 3, [2, 6, 9], 33⟩, ⟨17902100040207, 3, [7, 8, 9], 33⟩, ⟨17902100070927, 3, [1, 2, 5], 25⟩, ⟨17902112653839, 3, [5, 6, 9], 26⟩, ⟨17903710683671, 2, [0, 5, 7, 9], 22⟩,
  ⟨17905858167319, 2, [0, 2, 3, 5, 9], 21⟩, ⟨17910153134615, 2, [0, 3, 7, 9], 20⟩, ⟨18451319013895, 3, [2, 5, 8], 24⟩, ⟨19001074827799, 2, [0, 2, 3, 5, 9], 17⟩, ⟨20100582261271, 3, [2, 3, 8], 19⟩, ⟨22299609711127, 3, [0, 5, 7, 8], 22⟩,
  ⟨26697652027927, 3, [0, 5, 8], 17⟩, ⟨17902100072983, 3, [3, 7, 8, 9], 33⟩, ⟨17902100333079, 3, [5, 7, 8, 9], 33⟩
]

private theorem localIndexSound417 : checkSeedIndex localPlan417 localIndex417 = true :=
  index_of_summary_map localPlan417 (by decide +kernel)

private def localTags417 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 394815201270986516663148439114777443748632925673465249835, 2298771080231360411963249405674754781038796355946418201,
  393953147592599369626625851339327411028978757585942482977, 676475124060573626796082323978346510456462541519519752, 772259018323364851852254174279968680854107615710609416, 4405930526062884749282794308193413077750885217460289539,
  393851421231697957821312510847787519862943978260754862108, 392989392489960895338485615334168173124065357777403580424, 393091102774344296503866856060560729581555631816970539028, 383128361780268815788285432810674434750860166785925191,
  4405930526064277206042616561716799382042259294539350062, 4405930526064276865749865047061266263410573286515675152, 766258001078234398022386515786906552287632592740749326, 287354697382208789235979913754968328825886482813419523,
  392612197917823706235629872609612334742055186737342054404, 9775649859731434045676973740231270351798102653600530435, 383128361757959903812948707146015595487633442842869771, 4405930526064280949148652692039897479162941095528235054,
  4405930526064286053373771912399779774524973944258105346, 766258001078234398084694078089324483829998548692307970, 287354697471406325512231671305695751024206323546062851, 287354606082954564667129761290183457141494277703860228,
  9679876195935502646544168069458465859154803421977903108, 4405930526064277886622927294169330791677048063198101516, 392510487633440305091495835860009440460004190882460143618, 392510487633440305091490643404694580603846985198774718468,
  373668646915
]

private theorem localCoverage417 :
    indexedCliqueCoverage localPlan417 localIndex417 17902100070919 34976860798975 localTags417 = true := by decide +kernel

theorem localCovered417 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902100070919 x) (upper : packedSubset x 34976860798975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan417 localIndex417 localIndexSound417
    localCoverage417 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows417 kept (equal rfl ▸ correct) noClique

private def localKeys418 : List Nat := []

private def localRows418 : List LiftReceipt := []

private theorem alignedRows418 :
    localRows418.map (fun row => row.record.core) = localKeys418 := by rfl

private def localPlan418 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide),
  batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[4]'(by decide), batch10[48]'(by decide), batch10[52]'(by decide),
  batch10[60]'(by decide), batch10[61]'(by decide), batch12[23]'(by decide), batch12[25]'(by decide), batch12[30]'(by decide), batch48[62]'(by decide),
  batch49[19]'(by decide)
]
  ears := #[]
  accepted := localKeys418.contains
  exactCore := true

private def localIndex418 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩,
  ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17902095876663, 2, [0, 1, 5, 7, 9], 29⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩,
  ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095884823, 3, [0, 4, 7], 37⟩, ⟨17902100039183, 3, [2, 6, 9], 33⟩, ⟨17902100040207, 3, [7, 8, 9], 33⟩, ⟨17902100169231, 3, [6, 7, 9], 33⟩, ⟨17902096009751, 3, [0, 5, 7, 9], 32⟩,
  ⟨17902100202007, 3, [0, 5, 7, 9], 29⟩
]

private theorem localIndexSound418 : checkSeedIndex localPlan418 localIndex418 = true :=
  index_of_summary_map localPlan418 (by decide +kernel)

private def localTags418 : Array Nat :=
  #[
  394617620772599185708014597043112736389092712374982082570, 4405930526062884770571536422078540959614452190076211219, 4405930526062884749283119069309499742245313805936037898, 393085173461265013392133336858831300927352436846651969544,
  383128361378846895155561192801444921478003865476861961, 4405930526064277886576196622442517343020291205869862958, 4405930526064280608809170505657550911874480569003151372, 670475568406283484678831539276535676170885057800245253,
  772238557255840728814338076398359049990700710456655880, 766258092334257449280251760999219131332369914469285891, 287354697293002405618188211804190637516148482477654019, 394042983174306193928606978910379758136869961445684412420,
  392516431561535961491011657962210765931287916765578989575, 392797830547352659252422448165514731292139399449630146662, 670475568406263046967628536818962275815957313119326209, 772250249001330433655316228177383050696022253575012360,
  766258092490358582281563071728407727872827779759472643, 287354697516007135344559075711840371500189675325489155, 383128269899792550894309531612895829497298149627002884, 4405930526062884770529997096472312167414157019605434414,
  4405930526062884749283118514700272884198804359380865037, 50702587033211559585924725021622916943880
]

private theorem localCoverage418 :
    indexedCliqueCoverage localPlan418 localIndex418 17902100201991 34976860930047 localTags418 = true := by decide +kernel

theorem localCovered418 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902100201991 x) (upper : packedSubset x 34976860930047)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan418 localIndex418 localIndexSound418
    localCoverage418 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows418 kept (equal rfl ▸ correct) noClique

private def localKeys419 : List Nat := [17902100136471]

private def localRows419 : List LiftReceipt := [liftRows158[12]'(by decide)]

private theorem alignedRows419 :
    localRows419.map (fun row => row.record.core) = localKeys419 := by rfl

private def localPlan419 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide),
  batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide),
  batch4[27]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide),
  batch4[49]'(by decide), batch4[51]'(by decide), batch4[57]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch5[39]'(by decide),
  batch7[44]'(by decide), batch8[17]'(by decide), batch9[14]'(by decide), batch10[48]'(by decide), batch10[52]'(by decide), batch10[60]'(by decide),
  batch10[61]'(by decide), batch12[29]'(by decide), batch15[52]'(by decide), batch18[9]'(by decide), batch19[54]'(by decide), batch27[54]'(by decide),
  batch30[59]'(by decide), batch33[39]'(by decide), batch37[0]'(by decide), batch39[3]'(by decide), batch49[14]'(by decide), batch49[21]'(by decide)
]
  ears := #[]
  accepted := localKeys419.contains
  exactCore := true

private def localIndex419 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩,
  ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩,
  ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563724311, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901579977239, 2, [0, 5, 6, 8], 25⟩, ⟨17901592625687, 2, [0, 2, 3, 5, 9], 24⟩, ⟨17901626114583, 3, [9], 29⟩, ⟨17902095876663, 2, [0, 1, 5, 7, 9], 29⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩,
  ⟨17902095884823, 3, [0, 4, 7], 37⟩, ⟨17902100103695, 3, [6, 7, 9], 33⟩, ⟨17903706554903, 3, [0, 5, 7, 9], 31⟩, ⟨17905858167319, 2, [0, 2, 3, 5, 9], 21⟩, ⟨17910149005847, 3, [5, 7, 9], 23⟩, ⟨18451314885143, 3, [5, 7, 8], 32⟩,
  ⟨19001074827799, 2, [0, 2, 3, 5, 9], 17⟩, ⟨20100582261271, 3, [2, 3, 8], 19⟩, ⟨22299609711127, 3, [0, 5, 7, 8], 22⟩, ⟨26697652027927, 3, [0, 5, 8], 17⟩, ⟨17902100072983, 3, [3, 7, 8, 9], 33⟩, ⟨17902100333079, 3, [5, 7, 8, 9], 33⟩
]

private theorem localIndexSound419 : checkSeedIndex localPlan419 localIndex419 = true :=
  index_of_summary_map localPlan419 (by decide +kernel)

private def localTags419 : Array Nat :=
  #[
  1245159935487556992208201850657653875567015003570176017, 3927078284404074068174510350563953649944489787382759442, 395389884175763336242558883456314365900826205595655405610, 393947202203002075896346979089585576908104308078805585946,
  393665800294182103472974906819140898077897866701217206288, 393857341775767416947628845821313585931834730211348840455, 383128269899792550894314210863113829396807429063376904, 4405930526062884770597498302512027669078792626558009390,
  4405930526062884749283119069317962222982616210158981135, 392702049576048541177543750498176073722032137629603139588, 293361469890780613291657943421157105301970982411898889, 383128361222740657918746067995304504598863658642964484,
  383128361200435829331812393592207224677723093651750958, 670475569723399129597298446747989189656028994038988846, 772245864875531109321582210519321001072973577334226952, 392606268604744423123896028572542474533190085511712342019,
  392899534985729511072960389867414311773774985439788339206, 293360007898526888021066030622538587020687373343850598, 383128361378845874308460429986054532509653937458905092, 383128361512645921828874196635243817120192753031249966,
  670475569723401851908156782841045172938193454426554414, 772248787611196828745051140188139630686609966006206472, 766258092490360283693397676420725044746146413577240579, 393186879361143502564805498133852915424870183752490549251,
  511110742117
]

private theorem localCoverage419 :
    indexedCliqueCoverage localPlan419 localIndex419 17902100136455 34976860995583 localTags419 = true := by decide +kernel

theorem localCovered419 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902100136455 x) (upper : packedSubset x 34976860995583)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan419 localIndex419 localIndexSound419
    localCoverage419 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows419 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys420 : List Nat := [17902108426775, 17902108426807, 17902141981207, 17904255910423, 17904255910455]

private def localRows420 : List LiftReceipt := [liftRows158[13]'(by decide), liftRows158[16]'(by decide), liftRows158[15]'(by decide), liftRows158[14]'(by decide), liftRows158[17]'(by decide)]

private theorem alignedRows420 :
    localRows420.map (fun row => row.record.core) = localKeys420 := by rfl

private def localPlan420 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[40]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[34]'(by decide), batch5[16]'(by decide), batch5[36]'(by decide), batch6[37]'(by decide), batch6[45]'(by decide),
  batch6[46]'(by decide), batch9[32]'(by decide), batch10[2]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch10[41]'(by decide),
  batch11[27]'(by decide), batch11[35]'(by decide), batch11[41]'(by decide), batch12[17]'(by decide), batch12[18]'(by decide), batch12[19]'(by decide),
  batch12[20]'(by decide), batch12[22]'(by decide), batch12[26]'(by decide), batch12[42]'(by decide), batch12[48]'(by decide), batch12[54]'(by decide),
  batch12[60]'(by decide), batch13[9]'(by decide), batch13[18]'(by decide), batch13[27]'(by decide), batch18[11]'(by decide), batch18[17]'(by decide),
  batch18[21]'(by decide), batch20[31]'(by decide), batch20[44]'(by decide), batch22[5]'(by decide), batch28[5]'(by decide), batch28[9]'(by decide),
  batch28[24]'(by decide), batch28[26]'(by decide), batch28[44]'(by decide), batch29[28]'(by decide), batch29[54]'(by decide), batch31[39]'(by decide),
  batch31[46]'(by decide), batch31[51]'(by decide), batch31[56]'(by decide), batch33[57]'(by decide), batch34[12]'(by decide), batch34[13]'(by decide),
  batch37[24]'(by decide), batch37[29]'(by decide), batch39[14]'(by decide), batch39[25]'(by decide), batch39[56]'(by decide), batch45[61]'(by decide),
  batch46[55]'(by decide), batch48[19]'(by decide), batch48[23]'(by decide), batch49[9]'(by decide), batch49[12]'(by decide), batch49[51]'(by decide),
  batch49[54]'(by decide), batch49[55]'(by decide), batch49[56]'(by decide), batch49[59]'(by decide), batch49[60]'(by decide), batch49[63]'(by decide),
  batch50[5]'(by decide), batch50[6]'(by decide), batch50[35]'(by decide), batch50[36]'(by decide), batch57[30]'(by decide), batch61[1]'(by decide),
  batch61[3]'(by decide), batch61[7]'(by decide), batch61[8]'(by decide), batch61[56]'(by decide), batch62[38]'(by decide), batch73[2]'(by decide),
  batch90[56]'(by decide), batch90[58]'(by decide), batch91[2]'(by decide), batch93[44]'(by decide), batch93[45]'(by decide), batch93[47]'(by decide)
]
  ears := #[]
  accepted := localKeys420.contains
  exactCore := true

private def localIndex420 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901571555983, 3, [1, 6, 8, 9], 35⟩, ⟨17901571817999, 3, [4, 8, 9], 28⟩,
  ⟨17901572080143, 2, [1, 5, 6, 8, 9], 26⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095852087, 2, [0, 1, 3, 4, 9], 28⟩,
  ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902096368183, 3, [0, 1, 3, 9], 31⟩, ⟨17902100038175, 3, [1, 6, 9], 33⟩, ⟨17902100038191, 2, [0, 1, 6, 9], 29⟩, ⟨17902100038223, 2, [1, 2, 6, 7, 9], 31⟩,
  ⟨17902100038231, 3, [0, 3, 5, 9], 48⟩, ⟨17902100038415, 3, [7, 8, 9], 33⟩, ⟨17902100042255, 3, [6, 8, 9], 33⟩, ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17902108426767, 3, [1, 6, 8], 25⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩,
  ⟨17902112625175, 3, [0, 3, 4, 9], 33⟩, ⟨17902129398327, 3, [0, 1, 3, 9], 39⟩, ⟨17902129402391, 3, [0, 3, 6, 9], 20⟩, ⟨17902146175511, 3, [0, 3, 6, 9], 26⟩, ⟨17905858396695, 2, [3, 5, 7, 8, 9], 21⟩, ⟨17905862332951, 3, [0, 5, 9], 25⟩,
  ⟨17905866523159, 3, [0, 3, 8, 9], 35⟩, ⟨17910174073367, 3, [0, 4, 8, 9], 34⟩, ⟨17910685778487, 3, [0, 1, 3, 9], 23⟩, ⟨17919275713079, 3, [0, 1, 3, 9], 23⟩, ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨18451318985239, 3, [0, 6, 8], 35⟩,
  ⟨18451323437591, 3, [0, 4, 9], 20⟩, ⟨18451327369751, 3, [0, 6, 9], 19⟩, ⟨18451352535575, 3, [5, 6, 8], 20⟩, ⟨18453466464791, 3, [0, 6, 8], 28⟩, ⟨18459908915735, 2, [0, 2, 6, 8, 9], 18⟩, ⟨19001607471671, 2, [0, 3, 7, 8, 9], 17⟩,
  ⟨19001607475735, 3, [0, 3, 8], 19⟩, ⟨19001607733783, 3, [3, 5, 7], 19⟩, ⟨19001615860247, 3, [0, 3, 8, 9], 32⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩, ⟨20100594811415, 3, [0, 6, 8, 9], 29⟩,
  ⟨22300142354999, 2, [0, 1, 3, 7, 9], 15⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26697656189495, 3, [6, 8, 9], 17⟩, ⟨26697664578071, 3, [0, 6, 8], 15⟩, ⟨26698222420503, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17901572342295, 3, [0, 5, 8, 9], 31⟩,
  ⟨17901588595223, 3, [0, 4, 8, 9], 33⟩, ⟨17901655441943, 3, [0, 6, 8, 9], 35⟩, ⟨17901672219159, 3, [0, 6, 8, 9], 30⟩, ⟨17902100038327, 3, [0, 3, 9], 31⟩, ⟨17902100042295, 3, [0, 7, 8, 9], 43⟩, ⟨17902104757015, 3, [0, 3, 5, 9], 33⟩,
  ⟨17902108426903, 3, [0, 3, 8, 9], 28⟩, ⟨17902108427031, 3, [0, 3, 8, 9], 27⟩, ⟨17902108430871, 3, [0, 3, 8, 9], 16⟩, ⟨17902108688919, 3, [0, 5, 8, 9], 17⟩, ⟨17902108951063, 3, [0, 3, 8, 9], 31⟩, ⟨17902116815415, 3, [6, 7, 8, 9], 37⟩,
  ⟨17902125203983, 3, [1, 3, 4, 8], 33⟩, ⟨17902125203991, 3, [0, 3, 4, 8], 21⟩, ⟨17902171345431, 3, [0, 6, 8, 9], 29⟩, ⟨17902175535639, 3, [0, 6, 8, 9], 31⟩, ⟨17904268493335, 3, [0, 1, 3, 4], 37⟩, ⟨17910690234903, 3, [0, 6, 7, 9], 25⟩,
  ⟨17910698361367, 3, [0, 3, 8, 9], 18⟩, ⟨17910719336983, 3, [0, 3, 6, 9], 22⟩, ⟨17910723527191, 3, [0, 3, 6, 9], 22⟩, ⟨17912841650711, 3, [0, 7, 9], 25⟩, ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩, ⟨18451885474327, 3, [2, 5, 9], 22⟩,
  ⟨17902108427159, 3, [0, 3, 8, 9], 41⟩, ⟨17902108430999, 3, [0, 3, 8, 9], 36⟩, ⟨17902108689175, 3, [0, 5, 8, 9], 33⟩, ⟨17904255914503, 3, [0, 6, 7, 9], 39⟩, ⟨17904256172551, 3, [0, 5, 9], 25⟩, ⟨17904285270551, 3, [0, 5, 9], 25⟩
]

private theorem localIndexSound420 : checkSeedIndex localPlan420 localIndex420 = true :=
  index_of_summary_map localPlan420 (by decide +kernel)

private def localTags420 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 396730842620528676201179959237355996347240794000941584441, 392702051038419920842372696095328944552568027514535153666,
  3160818821779622329410860095965850649758933385039122487, 396539280677364320386098614856381771276319511963794604066, 395868847400981883739704722909110449583996766384747974658, 3160818821779622307883271846162134400390252576891473956,
  400753620031254517301853913999982234509074935915798265890, 397592899038650169151121000098338939557742479014436147200, 1251178490865260544827552753643532917177321745030451252, 3927078284404074068174510350563953649944489787382759442,
  3071030098689904156915617807152169894795518667043569706, 396826625052800595247416777268020789978999975566024769569, 478910794251504536434446001170760178460940792637100072, 293360007989108373987904492108897760459710257746280461,
  394719392530504584385756496902035828934233354892345212932, 393282746651965756495433558663017775369359431539643056136, 394527842189433901933927415856192451259175716458766532611, 6806449979993641660516348786053661437638786636740558851,
  2394559359065967566777140790297240270102682377398976518, 397401316726942682459816139754798929054496981789255335962, 400178944433339167530516944963196821693483235888610218032, 392612247699911029296774900614840534650457419733402062883,
  394815243654333286427505224577484184944062186610297339938, 394144696472659024655073531127078363945574675297975140355, 4405930526064277886965618886832629415160078490691178503, 4405930526064283671350472794103722082245947454917054548,
  24181347178015090850491367788418178682885
]

private theorem localCoverage420 :
    indexedCliqueCoverage localPlan420 localIndex420 17902108426759 34976869151743 localTags420 = true := by decide +kernel

theorem localCovered420 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902108426759 x) (upper : packedSubset x 34976869151743)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan420 localIndex420 localIndexSound420
    localCoverage420 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows420 kept (equal rfl ▸ correct) noClique

private def localKeys421 : List Nat := [17902108428823, 17902141983255]

private def localRows421 : List LiftReceipt := [liftRows158[18]'(by decide), liftRows158[19]'(by decide)]

private theorem alignedRows421 :
    localRows421.map (fun row => row.record.core) = localKeys421 := by rfl

private def localPlan421 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[56]'(by decide), batch3[25]'(by decide), batch3[31]'(by decide),
  batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[22]'(by decide), batch4[27]'(by decide), batch5[34]'(by decide),
  batch6[41]'(by decide), batch6[55]'(by decide), batch6[59]'(by decide), batch7[22]'(by decide), batch7[40]'(by decide), batch10[2]'(by decide),
  batch10[12]'(by decide), batch10[15]'(by decide), batch11[35]'(by decide), batch12[20]'(by decide), batch12[42]'(by decide), batch17[44]'(by decide),
  batch17[59]'(by decide), batch18[8]'(by decide), batch18[21]'(by decide), batch27[37]'(by decide), batch28[8]'(by decide), batch28[18]'(by decide),
  batch31[44]'(by decide), batch31[56]'(by decide), batch34[7]'(by decide), batch37[29]'(by decide), batch39[22]'(by decide), batch39[34]'(by decide),
  batch42[57]'(by decide), batch48[23]'(by decide), batch48[36]'(by decide), batch49[11]'(by decide), batch49[48]'(by decide), batch49[55]'(by decide),
  batch50[11]'(by decide), batch50[25]'(by decide), batch50[30]'(by decide), batch57[15]'(by decide), batch57[22]'(by decide), batch60[60]'(by decide),
  batch61[3]'(by decide), batch61[6]'(by decide), batch62[37]'(by decide), batch90[36]'(by decide), batch90[57]'(by decide), batch90[59]'(by decide),
  batch91[2]'(by decide), batch93[44]'(by decide), batch97[55]'(by decide), batch99[14]'(by decide)
]
  ears := #[]
  accepted := localKeys421.contains
  exactCore := true

private def localIndex421 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩,
  ⟨17901571557903, 3, [4, 6, 8, 9], 38⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩,
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902100038231, 3, [0, 3, 5, 9], 48⟩, ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩,
  ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17905866523159, 3, [0, 3, 8, 9], 35⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨18451318983191, 3, [3, 4, 8], 20⟩, ⟨18451323177495, 3, [6, 8, 9], 25⟩,
  ⟨19001607473687, 3, [0, 3, 8], 19⟩, ⟨19001615860247, 3, [0, 3, 8, 9], 32⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩,
  ⟨17901563181591, 3, [0, 3, 4, 6], 39⟩, ⟨17901672219159, 3, [0, 6, 8, 9], 30⟩, ⟨17902095850263, 3, [0, 3, 4, 9], 27⟩, ⟨17902100040247, 3, [0, 7, 8, 9], 45⟩, ⟨17902104496663, 3, [0, 4, 5, 9], 17⟩, ⟨17902108427031, 3, [0, 3, 8, 9], 27⟩,
  ⟨17902129404439, 3, [0, 3, 8, 9], 22⟩, ⟨17902162958871, 3, [0, 3, 4, 6], 35⟩, ⟨17902167149079, 3, [0, 3, 4, 6], 35⟩, ⟨17904243591703, 3, [0, 4, 7, 9], 25⟩, ⟨17904251718167, 3, [0, 7, 9], 25⟩, ⟨17910686042647, 3, [0, 4, 7, 9], 25⟩,
  ⟨17910698361367, 3, [0, 3, 8, 9], 18⟩, ⟨17910719334935, 3, [0, 3, 6, 9], 22⟩, ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨17902100040599, 3, [0, 3, 5, 6], 39⟩, ⟨17902108428951, 3, [0, 3, 8, 9], 36⟩, ⟨17902108432919, 3, [0, 3, 8, 9], 18⟩,
  ⟨17902108689175, 3, [0, 5, 8, 9], 33⟩, ⟨17904255914503, 3, [0, 6, 7, 9], 39⟩, ⟨26697664580119, 3, [0, 6, 8, 9], 26⟩, ⟨17904289464839, 3, [0, 6, 7, 9], 35⟩
]

private theorem localIndexSound421 : checkSeedIndex localPlan421 localIndex421 = true :=
  index_of_summary_map localPlan421 (by decide +kernel)

private def localTags421 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 395389906007098768882783503737261477555626274528400838712, 3735507572652208823695905105216534847813895751133368351,
  3262542350041774174871517875121292840544653545220669480, 2969248110027757063384221377317677764817680484450570289, 395102538338803117158757541562201231172164074200365072416, 3831295851486814617343983044943417663363457055741382706,
  394623656865639700467835456056661541645481353457473028137, 1245159935487556992208526691114483996884626499893727289, 287354697449111386158646356674448585254486411045961746, 287354606082954224639185386419926547564599871479349252,
  383128269901186028532385853639684716167517218693578756, 1245159935487556992208201850657653875583639598176272430, 3927078284404074068174510350563953649944489787382759442, 395485686978425188021916990658625853260933206836414255157,
  3256601254607680139049470292609395788451786429529264160, 392803770181641945554016576780123748216968660772372746282, 2298771080231360411963252728277938891659675802917933076, 772245864921511785502823300473050350020068456438038553,
  393180954432569131445780408707723840477053868081972248579, 392899543754739335058377899089523308219047055965060009990, 102
]

private theorem localCoverage421 :
    indexedCliqueCoverage localPlan421 localIndex421 17902108428807 34976869153791 localTags421 = true := by decide +kernel

theorem localCovered421 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902108428807 x) (upper : packedSubset x 34976869153791)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan421 localIndex421 localIndexSound421
    localCoverage421 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows421 kept (equal rfl ▸ correct) noClique

private def localKeys422 : List Nat := []

private def localRows422 : List LiftReceipt := []

private theorem alignedRows422 :
    localRows422.map (fun row => row.record.core) = localKeys422 := by rfl

private def localPlan422 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch6[37]'(by decide), batch6[40]'(by decide), batch12[19]'(by decide),
  batch12[22]'(by decide), batch12[23]'(by decide)
]
  ears := #[]
  accepted := localKeys422.contains
  exactCore := true

private def localIndex422 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901571555983, 3, [1, 6, 8, 9], 35⟩, ⟨17901571556887, 3, [4, 6, 8, 9], 36⟩, ⟨17902100038223, 2, [1, 2, 6, 7, 9], 31⟩,
  ⟨17902100038415, 3, [7, 8, 9], 33⟩, ⟨17902100039183, 3, [2, 6, 9], 33⟩
]

private theorem localIndexSound422 : checkSeedIndex localPlan422 localIndex422 = true :=
  index_of_summary_map localPlan422 (by decide +kernel)

private def localTags422 : Array Nat :=
  #[
  383128361356543427698095202152201496208496049821319179, 4405930526064278907423297385257907733144113505468678190, 4405930526064279587988031227134834659893310755344814080, 766258001078234398053539980025465461001465196540792832,
  287354697426804154550436583145697350835643639625154563, 287354606082953884092011325696186875134655462965641220, 9679873272887626494341270415805728990042904428557500420, 4405930526064277206011462780565590416271058732698697740,
  392318925690832068984190657412529607071208761938264920064, 392318925690832068984185465115671072243580231441667526658, 373668646913
]

private theorem localCoverage422 :
    indexedCliqueCoverage localPlan422 localIndex422 17902108427783 34976869154815 localTags422 = true := by decide +kernel

theorem localCovered422 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902108427783 x) (upper : packedSubset x 34976869154815)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan422 localIndex422 localIndexSound422
    localCoverage422 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows422 kept (equal rfl ▸ correct) noClique

private def localKeys423 : List Nat := []

private def localRows423 : List LiftReceipt := []

private theorem alignedRows423 :
    localRows423.map (fun row => row.record.core) = localKeys423 := by rfl

private def localPlan423 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[56]'(by decide), batch3[25]'(by decide), batch3[31]'(by decide), batch3[51]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide),
  batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide),
  batch4[26]'(by decide), batch4[27]'(by decide), batch4[34]'(by decide), batch5[4]'(by decide), batch5[6]'(by decide), batch5[7]'(by decide),
  batch5[9]'(by decide), batch6[23]'(by decide), batch6[37]'(by decide), batch6[55]'(by decide), batch7[17]'(by decide), batch7[46]'(by decide),
  batch10[4]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch11[14]'(by decide), batch11[35]'(by decide), batch12[23]'(by decide),
  batch12[26]'(by decide), batch12[30]'(by decide), batch12[42]'(by decide), batch13[33]'(by decide), batch15[56]'(by decide), batch16[28]'(by decide),
  batch18[10]'(by decide), batch20[11]'(by decide), batch42[57]'(by decide), batch43[13]'(by decide), batch43[22]'(by decide), batch45[51]'(by decide),
  batch45[52]'(by decide), batch45[60]'(by decide), batch48[52]'(by decide), batch48[53]'(by decide), batch48[56]'(by decide), batch49[17]'(by decide),
  batch49[55]'(by decide), batch49[58]'(by decide), batch90[30]'(by decide), batch91[0]'(by decide), batch91[1]'(by decide), batch91[2]'(by decide),
  batch91[4]'(by decide), batch91[12]'(by decide), batch91[15]'(by decide), batch98[34]'(by decide)
]
  ears := #[]
  accepted := localKeys423.contains
  exactCore := true

private def localIndex423 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩,
  ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩,
  ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298447, 3, [5, 8, 9], 33⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩,
  ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨17901571555983, 3, [1, 6, 8, 9], 35⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901580075543, 2, [0, 3, 4, 8, 9], 25⟩,
  ⟨17901659767319, 3, [5, 6, 8, 9], 34⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902100039183, 3, [2, 6, 9], 33⟩,
  ⟨17902100042255, 3, [6, 8, 9], 33⟩, ⟨17902100169231, 3, [6, 7, 9], 33⟩, ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17902163083799, 3, [0, 6, 9], 26⟩, ⟨17903706589719, 3, [0, 4, 7, 9], 36⟩, ⟨17903710781975, 3, [0, 5, 6, 9], 40⟩,
  ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩, ⟨17910153232919, 3, [0, 6, 7, 9], 32⟩, ⟨17901563181591, 3, [0, 3, 4, 6], 39⟩, ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩, ⟨17901563310615, 3, [0, 3, 4, 9], 31⟩, ⟨17901571687063, 3, [0, 3, 8, 9], 41⟩,
  ⟨17901571695127, 2, [0, 3, 4, 8, 9], 29⟩, ⟨17901572211223, 3, [0, 5, 6, 9], 35⟩, ⟨17902095977015, 3, [0, 3, 4, 9], 41⟩, ⟨17902095979063, 3, [0, 3, 4, 9], 39⟩, ⟨17902095981079, 3, [0, 3, 4, 9], 29⟩, ⟨17902100169271, 3, [0, 7, 8, 9], 43⟩,
  ⟨17902108427031, 3, [0, 3, 8, 9], 27⟩, ⟨17902108557847, 3, [0, 3, 8, 9], 21⟩, ⟨17902095981335, 3, [0, 3, 4, 9], 33⟩, ⟨17902108559895, 3, [0, 3, 8, 9], 23⟩, ⟨17902108561943, 3, [0, 3, 8, 9], 29⟩, ⟨17902108689175, 3, [0, 5, 8, 9], 33⟩,
  ⟨17902108819991, 3, [0, 5, 8, 9], 33⟩, ⟨17902137920023, 3, [0, 5, 8, 9], 27⟩, ⟨17902142112279, 3, [0, 5, 8, 9], 27⟩, ⟨17902108562199, 3, [0, 3, 8, 9], 33⟩
]

private theorem localIndexSound423 : checkSeedIndex localPlan423 localIndex423 = true :=
  index_of_summary_map localPlan423 (by decide +kernel)

private def localTags423 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 395485668070115343038929121268710606381666709363494486035, 1245159935487556992208528196459243358943502091981099064, 287354697649820474979105597780383174414453152800768018,
  287354606082957627400547033502143249770841460756578308, 383128269901189091104841923237064852312700383143002116, 1245159935487556992208201850657653875583639636831436846, 772259019282296895389070969366005139578303795747356690,
  766258092512672598492403611470018536210635778213281795, 287354697605213178679983856724154414962531482240024579, 4405930526062884749282794308122011929546455842932260868, 395581450503254214082109542909458824823259241627406630917,
  478972085685111512779073653334546174581830592660705313, 397401237804807519259523913961556550141703277026215067661, 4405930526064277886737157825057096999504736574896738304, 4405930526064277546382098748099145949330684602332090407,
  766258001078234398032771981013763864452407114382774299, 396539263138787135750272574243165630153852977655719395331, 4405930526062884770550768348795272727679865958613323789, 383128361178137125827483296081452286652702138590171177,
  1149387734443498813252109088756977159800657997982138414, 392702049576048541198920436818322924827198470867783188486, 393953127131576446993984997121571023033758033520156479505, 393761565188968210886690203347036421814484003162163773447,
  383128269899792550894314210864322847450142426785841160, 4405930526062884770571535788253240845499751394479702062, 4405930526062884749283119148530408701591963624431816716, 574703368098128778483951138811225530827022100561858569,
  392995317418535266457511029278864129622824270446264320007, 676461970278228706287451013105543149154461784901615624, 9488309868755452310945028215533779312859577452350078984, 87
]

private theorem localCoverage423 :
    indexedCliqueCoverage localPlan423 localIndex423 17902108557831 34976869285887 localTags423 = true := by decide +kernel

theorem localCovered423 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902108557831 x) (upper : packedSubset x 34976869285887)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan423 localIndex423 localIndexSound423
    localCoverage423 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows423 kept (equal rfl ▸ correct) noClique

private def localKeys424 : List Nat := [17902108492311]

private def localRows424 : List LiftReceipt := [liftRows158[20]'(by decide)]

private theorem alignedRows424 :
    localRows424.map (fun row => row.record.core) = localKeys424 := by rfl

private def localPlan424 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide),
  batch3[31]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch4[57]'(by decide), batch4[59]'(by decide),
  batch4[60]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch5[0]'(by decide), batch5[34]'(by decide), batch5[36]'(by decide),
  batch6[14]'(by decide), batch6[18]'(by decide), batch6[59]'(by decide), batch7[22]'(by decide), batch7[40]'(by decide), batch7[53]'(by decide),
  batch8[14]'(by decide), batch8[26]'(by decide), batch8[43]'(by decide), batch9[50]'(by decide), batch10[15]'(by decide), batch11[35]'(by decide),
  batch12[29]'(by decide), batch12[42]'(by decide), batch13[32]'(by decide), batch15[47]'(by decide), batch16[26]'(by decide), batch17[59]'(by decide),
  batch18[11]'(by decide), batch18[21]'(by decide), batch20[2]'(by decide), batch27[49]'(by decide), batch28[12]'(by decide), batch31[5]'(by decide),
  batch34[10]'(by decide), batch37[29]'(by decide), batch39[49]'(by decide), batch41[10]'(by decide), batch42[57]'(by decide), batch43[4]'(by decide),
  batch43[6]'(by decide), batch45[49]'(by decide), batch45[61]'(by decide), batch46[55]'(by decide), batch48[45]'(by decide), batch49[15]'(by decide),
  batch49[60]'(by decide), batch62[37]'(by decide), batch89[25]'(by decide), batch89[54]'(by decide), batch90[37]'(by decide), batch90[39]'(by decide),
  batch90[58]'(by decide), batch90[60]'(by decide), batch90[61]'(by decide), batch90[62]'(by decide), batch90[63]'(by decide), batch91[3]'(by decide),
  batch93[60]'(by decide)
]
  ears := #[]
  accepted := localKeys424.contains
  exactCore := true

private def localIndex424 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩,
  ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩,
  ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩,
  ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901592855063, 3, [3, 5, 6, 7], 27⟩, ⟨17901596787223, 3, [0, 3, 5, 6], 28⟩, ⟨17901634535959, 3, [3, 6, 8, 9], 25⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩,
  ⟨17902100103695, 3, [6, 7, 9], 33⟩, ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17902163018263, 3, [0, 3, 4], 26⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17903710716439, 3, [0, 5, 7, 9], 33⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩,
  ⟨17905858396695, 2, [3, 5, 7, 8, 9], 21⟩, ⟨17905866523159, 3, [0, 3, 8, 9], 35⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨18451314854423, 3, [0, 7, 8], 22⟩, ⟨18451319046679, 2, [0, 2, 6, 7, 8], 18⟩, ⟨19001079054871, 3, [0, 3, 8, 9], 36⟩,
  ⟨20100590682647, 2, [0, 3, 4, 6, 8], 16⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26698188931607, 3, [0, 3, 8], 17⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901563181591, 3, [0, 3, 4, 6], 39⟩, ⟨17901563236919, 3, [0, 3, 8, 9], 35⟩,
  ⟨17901563245079, 3, [0, 3, 4], 37⟩, ⟨17901571629591, 2, [0, 3, 4, 8, 9], 29⟩, ⟨17901572342295, 3, [0, 5, 8, 9], 31⟩, ⟨17901588595223, 3, [0, 4, 8, 9], 33⟩, ⟨17902095911479, 3, [0, 3, 7, 9], 51⟩, ⟨17902100103735, 3, [0, 7, 8, 9], 45⟩,
  ⟨17902108951063, 3, [0, 3, 8, 9], 31⟩, ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨17901567433367, 3, [0, 3, 6, 9], 36⟩, ⟨17901571621783, 3, [0, 3, 8, 9], 37⟩, ⟨17902100105879, 3, [0, 3, 6, 7], 34⟩, ⟨17902100109847, 3, [0, 3, 6, 7], 28⟩,
  ⟨17902108430999, 3, [0, 3, 8, 9], 36⟩, ⟨17902108492439, 3, [0, 3, 8, 9], 36⟩, ⟨17902108492567, 3, [0, 3, 8, 9], 33⟩, ⟨17902108494359, 3, [0, 3, 8, 9], 20⟩, ⟨17902108496407, 3, [0, 3, 8, 9], 28⟩, ⟨17902108754455, 3, [0, 5, 8, 9], 23⟩,
  ⟨17910153167383, 3, [0, 3, 6, 7], 28⟩
]

private theorem localIndexSound424 : checkSeedIndex localPlan424 localIndex424 = true :=
  index_of_summary_map localPlan424 (by decide +kernel)

private def localTags424 : Array Nat :=
  #[
  1245159935487556992208201850657653875567015003570176017, 3927078284404074068174510350563953649944489787382759442, 396156146562060082638650885744021637560955607830143631402, 396347749334476898260629010840123134660355838662699651105,
  398832031739512096632390174258229524782938528194955841576, 393953213360173049517257170901350903116824297269105266706, 393857343237269054278531763708099066775076160414027350023, 383128269899792550894314210865531883950221498217857032,
  293360008680449510232416615347198530233108077341900846, 383128361334261738312112151564619728069899455162089476, 383128361423443961881852466884491334153421593725829166, 574703367429107103071997099007941598882681360715218990,
  2490341791983227017628437837893518433516408450903965703, 395964578772798599757112967160861897202184109642745905183, 396539311277107435453430663326118968159251299910442291230, 4405930526064282650778889001371395435179362587288997929,
  397203755227342089720244238917901737157667436415903469636, 392510487633440305091516604096705629599346261744981315593, 287354606081560066618429818982403521787336017494675464, 397305506524224559959250779575549807230124956677739249668,
  383128269901187389729679658128934787255161286929879093, 293341008065031153503700658738213219551393962474209326, 1053739849035959794931919549990441305602974509551190020, 4405930526064282310324851047520564781318127654160171020,
  392989392489960895359800319878208327467434981652318785543, 392510487633440305091558142392345745706110168122071126033, 287354606081560066618430452831882152294329349340401680, 383128269901188410436262144189441372992312587234181124,
  383128269899792572193435367611084020627719199833063470, 1149519358927643838752887449007109248634582642284888110, 392989392489960895359769166097057118501663798674074304518, 393186883745648414557514577347549041414627311802101796874,
  393091095466836109849352589560674433552759797521089822727, 1056567656547
]

private theorem localCoverage424 :
    indexedCliqueCoverage localPlan424 localIndex424 17902108492295 34976869351423 localTags424 = true := by decide +kernel

theorem localCovered424 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902108492295 x) (upper : packedSubset x 34976869351423)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan424 localIndex424 localIndexSound424
    localCoverage424 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows424 kept (equal rfl ▸ correct) noClique

private def localKeys425 : List Nat := []

private def localRows425 : List LiftReceipt := []

private theorem alignedRows425 :
    localRows425.map (fun row => row.record.core) = localKeys425 := by rfl

private def localPlan425 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide),
  batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch6[41]'(by decide),
  batch10[52]'(by decide), batch10[60]'(by decide), batch12[19]'(by decide), batch12[23]'(by decide), batch12[43]'(by decide), batch49[57]'(by decide)
]
  ears := #[]
  accepted := localKeys425.contains
  exactCore := true

private def localIndex425 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩,
  ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901571557903, 3, [4, 6, 8, 9], 38⟩,
  ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902100038223, 2, [1, 2, 6, 7, 9], 31⟩, ⟨17902100039183, 3, [2, 6, 9], 33⟩, ⟨17902104265239, 3, [5, 6, 7, 9], 39⟩, ⟨17902108459535, 3, [1, 5, 6, 8], 33⟩
]

private theorem localIndexSound425 : checkSeedIndex localPlan425 localIndex425 = true :=
  index_of_summary_map localPlan425 (by decide +kernel)

private def localTags425 : Array Nat :=
  #[
  293362930991004530621024930558346892677320131232858122, 383128361311942617865767797746056987567042171360903172, 383128361512648644087809564142951524117052194292498478, 670475569723400831045479129450050299928779657249947694,
  772253172316815528240581359523712946481144552082309128, 766258092423461110639108095442289004959717468821258243, 287354697560610327153454926687229143364423205957926915, 4405930526062884749282794308122011929545329925845549060,
  393468297346481485606722922981800831664060108653894635542, 393276735403873249499427805401751602504182695440345665538, 392420640359720382121043833847217624704797890573146198017, 4405930526064278907470028056984721181800870358502735943,
  287354606081592754635034465775285961004094897158033422, 383128269901184327037474499210810157236584674981969924, 4405930526062884749282794308122010821614785579515707438, 393468297346481485606722923774065531845228879780888514575,
  393276735403873249499427805401762482578304810070984298507, 393378450072761562657517800739201074869927537337511907348, 4405930526064278226848178949663911151137820035344891975, 392318925690832068984211426441507421353194208736494161920,
  383128269899824558709964293077650411169472507676135430, 393755640260393839767664788842789074075458773496151474222, 392516428638532686829205821554841100277360948569199284228, 392420640359720382121043833842273117956140078494988369923,
  6892969897974602610616828166147
]

private theorem localCoverage425 :
    indexedCliqueCoverage localPlan425 localIndex425 17902108459527 34976869187583 localTags425 = true := by decide +kernel

theorem localCovered425 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902108459527 x) (upper : packedSubset x 34976869187583)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan425 localIndex425 localIndexSound425
    localCoverage425 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows425 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys426 : List Nat := []

private def localRows426 : List LiftReceipt := []

private theorem alignedRows426 :
    localRows426.map (fun row => row.record.core) = localKeys426 := by rfl

private def localPlan426 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide),
  batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[4]'(by decide), batch6[41]'(by decide), batch10[51]'(by decide),
  batch10[52]'(by decide), batch10[60]'(by decide), batch12[30]'(by decide), batch12[43]'(by decide), batch12[45]'(by decide)
]
  ears := #[]
  accepted := localKeys426.contains
  exactCore := true

private def localIndex426 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩,
  ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901571557903, 3, [4, 6, 8, 9], 38⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩,
  ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902100169231, 3, [6, 7, 9], 33⟩, ⟨17902104265239, 3, [5, 6, 7, 9], 39⟩, ⟨17902104363535, 3, [5, 6, 7, 9], 39⟩
]

private theorem localIndexSound426 : checkSeedIndex localPlan426 localIndex426 = true :=
  index_of_summary_map localPlan426 (by decide +kernel)

private def localTags426 : Array Nat :=
  #[
  293358546463791792713739696362313025555612801929248778, 383128361267340446903972709586058624271967626269163524, 383128361401144237530422606558346006004595514636238894, 670475569723400150470360693856053717922503792465018926,
  772250249268939376037683705868558225730579258855849992, 766258092423460430074374253565362078212191455145099267, 287354697516008836756393680404157669925638335526862851, 4405930526062884749282794308122011929545329925845549060,
  394042983174306193928607303116979779756277906566364008469, 393085173461265013392133012023357813819336864902653612034, 392420637436717107459237997439847959235338363113862008833, 4405930526064278226905294215107794255051655494966313031,
  287354606081592754635034465775285961004094897158033420, 383128269901184327037474499210810157236584674981969924, 4405930526062884749282794308122010821614785579515707438, 393564078317785603660370320304806101140676375788937154573,
  393085173461265013392133012023368693930352467680711348233, 393953132977582996317596344467010357529579295938116259855, 293335162259188536678803452272703818846111414969761863, 383128361111236251361359110410698986484999539678642180,
  383128361088933804750993882576845950187518423486955566, 2748592750602166992942
]

private theorem localCoverage426 :
    indexedCliqueCoverage localPlan426 localIndex426 17902108590599 34976869318655 localTags426 = true := by decide +kernel

theorem localCovered426 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902108590599 x) (upper : packedSubset x 34976869318655)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan426 localIndex426 localIndexSound426
    localCoverage426 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows426 kept (equal rfl ▸ correct) noClique

private def localKeys427 : List Nat := []

private def localRows427 : List LiftReceipt := []

private theorem alignedRows427 :
    localRows427.map (fun row => row.record.core) = localKeys427 := by rfl

private def localPlan427 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide),
  batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide),
  batch4[57]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch10[52]'(by decide), batch10[60]'(by decide), batch12[29]'(by decide),
  batch12[43]'(by decide)
]
  ears := #[]
  accepted := localKeys427.contains
  exactCore := true

private def localIndex427 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩,
  ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩,
  ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902100103695, 3, [6, 7, 9], 33⟩,
  ⟨17902104265239, 3, [5, 6, 7, 9], 39⟩
]

private theorem localIndexSound427 : checkSeedIndex localPlan427 localIndex427 = true :=
  index_of_summary_map localPlan427 (by decide +kernel)

private def localTags427 : Array Nat :=
  #[
  394527842189433901933927415856192375626351826396351430673, 293346854272287183902149081751441237256658018137014275, 293355623237509678922597057577290411417717834544709636, 574789686053817631475162728911542597663043509631713284,
  393665800294182103472974907056833848101428181886071996423, 676463432025174234374206071348477747596460267703304200, 772254633506242426364070839228254219172052523043454984, 383128269899792550894309531518673992837474517095022595,
  4405930526062884770545575175470354364264812480472547374, 4405930526062884749283118752402894314286036577633505301, 392414706662136187016601559479846231653111958292490620929, 383128361289645275490906383989155901885840146525786116,
  766258003220477275113157079532486930306260553952067630, 287354697359901918954844713721090140675496009141583875, 383128269899792550894309531446064638238138203565326340, 4405930526062884770587112599600682814121005324283412526,
  4405930526062884749283119465441849832829699369433042960, 393372516375177367553075527164096800035517046179295793163, 383128361245039361423075165506059441470646810527076370, 4405930526064278226853371246522445978766368128423362606,
  287354608179224613329008336594540973617501149854109699, 19490305692468786459375381118980
]

private theorem localCoverage427 :
    indexedCliqueCoverage localPlan427 localIndex427 17902108525063 34976869384191 localTags427 = true := by decide +kernel

theorem localCovered427 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902108525063 x) (upper : packedSubset x 34976869384191)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan427 localIndex427 localIndexSound427
    localCoverage427 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows427 kept (equal rfl ▸ correct) noClique

private def localKeys428 : List Nat := [17902097941007, 17902097941015, 17902097941039, 17904245424655, 17904245424687]

private def localRows428 : List LiftReceipt := [liftRows158[22]'(by decide), liftRows158[21]'(by decide), liftRows158[24]'(by decide), liftRows158[23]'(by decide), liftRows158[25]'(by decide)]

private theorem alignedRows428 :
    localRows428.map (fun row => row.record.core) = localKeys428 := by rfl

private def localPlan428 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[45]'(by decide), batch1[1]'(by decide), batch1[13]'(by decide), batch1[22]'(by decide), batch1[30]'(by decide),
  batch10[12]'(by decide), batch10[17]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide),
  batch10[28]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide), batch10[31]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide),
  batch11[26]'(by decide), batch11[40]'(by decide), batch11[58]'(by decide), batch11[59]'(by decide), batch11[60]'(by decide), batch11[61]'(by decide),
  batch11[62]'(by decide), batch11[63]'(by decide), batch12[0]'(by decide), batch12[1]'(by decide), batch12[2]'(by decide), batch12[3]'(by decide),
  batch12[4]'(by decide), batch12[5]'(by decide), batch12[6]'(by decide), batch12[7]'(by decide), batch12[8]'(by decide), batch12[13]'(by decide),
  batch12[14]'(by decide), batch12[15]'(by decide), batch12[16]'(by decide), batch13[5]'(by decide), batch13[6]'(by decide), batch13[8]'(by decide),
  batch13[23]'(by decide), batch13[24]'(by decide), batch13[35]'(by decide), batch17[24]'(by decide), batch18[13]'(by decide), batch19[2]'(by decide),
  batch20[12]'(by decide), batch20[43]'(by decide), batch20[53]'(by decide), batch22[9]'(by decide), batch27[15]'(by decide), batch28[16]'(by decide),
  batch31[53]'(by decide), batch31[54]'(by decide), batch34[0]'(by decide), batch37[3]'(by decide), batch37[23]'(by decide), batch39[53]'(by decide),
  batch49[62]'(by decide)
]
  ears := #[]
  accepted := localKeys428.contains
  exactCore := true

private def localIndex428 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨17919275713039, 3, [1, 2, 7, 9], 19⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26698188866063, 3, [2, 9], 19⟩,
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844895, 2, [1, 4, 6, 7, 9], 30⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩,
  ⟨17902095846031, 3, [7, 8, 9], 33⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095846935, 3, [0, 4, 6, 7], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩,
  ⟨17902096106031, 3, [1, 4, 7, 9], 39⟩, ⟨17902096368175, 2, [1, 3, 4, 5, 9], 26⟩, ⟨17902097941023, 3, [1, 6, 9], 33⟩, ⟨17902097941047, 2, [0, 3, 4, 8, 9], 29⟩, ⟨17902097941071, 3, [1, 6, 7, 9], 35⟩, ⟨17902097941079, 2, [0, 3, 5, 6], 30⟩,
  ⟨17902097941135, 3, [1, 5, 6, 9], 42⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097941271, 2, [0, 3, 5, 8, 9], 30⟩, ⟨17902097942031, 3, [1, 3, 6, 9], 36⟩, ⟨17902097942039, 2, [0, 3, 4, 6], 30⟩,
  ⟨17902097943055, 2, [1, 4, 6, 9], 31⟩, ⟨17902097943063, 3, [0, 3, 8, 9], 30⟩, ⟨17902097945103, 3, [1, 3, 6, 9], 36⟩, ⟨17902097945111, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902097949207, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17902098203151, 3, [1, 5, 6, 9], 43⟩,
  ⟨17902098203159, 3, [5, 8, 9], 40⟩, ⟨17902098465295, 2, [1, 5, 6, 7, 9], 26⟩, ⟨17902098465303, 2, [0, 2, 5, 6, 9], 26⟩, ⟨17902114718223, 3, [3, 4, 9], 17⟩, ⟨17902114718231, 3, [0, 3, 4, 8], 26⟩, ⟨17902129398319, 3, [1, 6, 7, 9], 39⟩,
  ⟨17902131495439, 3, [1, 5, 6, 9], 35⟩, ⟨17902131495447, 3, [0, 3, 8, 9], 30⟩, ⟨17902165049879, 3, [0, 2, 9], 25⟩, ⟨17904245424663, 3, [1, 9], 25⟩, ⟨17905856037399, 3, [3, 8, 9], 24⟩, ⟨17906392908303, 3, [3, 7, 9], 23⟩,
  ⟨17910151004695, 3, [2, 6, 9], 20⟩, ⟨17910685778479, 3, [1, 4, 7, 9], 39⟩, ⟨17910687875599, 3, [1, 6, 7, 9], 28⟩, ⟨17918740939287, 3, [8, 9], 22⟩, ⟨17918740939279, 3, [1, 3, 7, 9], 21⟩, ⟨18451316883991, 3, [0, 4, 8], 24⟩,
  ⟨19001609568783, 2, [1, 3, 5, 9], 17⟩, ⟨19001609568791, 2, [0, 2, 3, 6, 9], 17⟩, ⟨20100584325655, 3, [6, 8, 9], 21⟩, ⟨22299607581207, 3, [2, 3, 8], 24⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨26698190963223, 2, [0, 2, 6, 8, 9], 14⟩,
  ⟨17902114718247, 3, [0, 3, 4, 9], 29⟩
]

private theorem localIndexSound428 : checkSeedIndex localPlan428 localIndex428 = true :=
  index_of_summary_map localPlan428 (by decide +kernel)

private def localTags428 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 396539273369700026133181719950276846226539200748167561259, 2298771080231360411963249405667501318352577214057812011,
  4501768496800599000376152045404177440928872420400037913, 3735507572652208845046956207490529147776535039871422469, 397113969427077265769299874685525939735659851340686360616, 396054374803463385700616555922649316008389380345874681903,
  396054376264987325478135031730255983973935878125400559670, 1251139029785826899407656692395572238383861754917949444, 3927078284404074068174510350563953649944489787382759442, 3071046175453240007957786519939925381483706737719181354,
  397497023161441670391587887932716518917996450980942708769, 293358545996860433559092413046760227952471105288278019, 383128361601856729117435870786046348985026714457210884, 383128361557254558155640782626047984532245586126635054,
  670475569723404574130746072339009086535339460038950958, 394905011916043256432763831107268257238101953231955623944, 393857376851806712889298882392851428175405227129650548762, 394432059756628146549377426596029685920643011291518599175,
  287354606081560066311764777164010593471682440673296392, 383128269901188410540108081360137925567707661437108228, 383128269899792572193436793718009277385795883624890414, 4405930526062884770571537293588328616522165671815479342,
  293373161747774044125289210909068807657589952997953542, 670615963908697707066160625476739613657046724419387396, 772250249514247573221520560421824423057843642735722504, 287354606081560066311760018626467294332146891939381251,
  772272171748897849184395514849515218702167384536252420, 766258092824872822800824707297614949034899718929645571, 287354697761318054787331297776441108623389622003826691, 393947202203002075874959582221182863812899701216468926468,
  4405930526062884770649420716500238345513734383502884868, 4405930526062884749283119623905428416276062331569442825, 574703368098130820162575773866401828189075202184187912, 393570012015369798764812919111519840172506597226418012167,
  676472200901193748600531554614304143395832295621591048, 9488318637854479277156659930216171854098535871921979400, 87
]

private theorem localCoverage428 :
    indexedCliqueCoverage localPlan428 localIndex428 17902097940999 34976858669055 localTags428 = true := by decide +kernel

theorem localCovered428 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902097940999 x) (upper : packedSubset x 34976858669055)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan428 localIndex428 localIndexSound428
    localCoverage428 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows428 kept (equal rfl ▸ correct) noClique

private def localKeys429 : List Nat := []

private def localRows429 : List LiftReceipt := []

private theorem alignedRows429 :
    localRows429.map (fun row => row.record.core) = localKeys429 := by rfl

private def localPlan429 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[28]'(by decide),
  batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch11[13]'(by decide), batch11[14]'(by decide),
  batch11[15]'(by decide), batch11[18]'(by decide), batch11[19]'(by decide), batch11[63]'(by decide), batch12[0]'(by decide), batch12[1]'(by decide),
  batch12[4]'(by decide), batch12[7]'(by decide), batch12[11]'(by decide), batch12[12]'(by decide)
]
  ears := #[]
  accepted := localKeys429.contains
  exactCore := true

private def localIndex429 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846031, 3, [7, 8, 9], 33⟩,
  ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩,
  ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902095975959, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095976975, 3, [7, 8, 9], 32⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097941271, 2, [0, 3, 5, 8, 9], 30⟩,
  ⟨17902097943055, 2, [1, 4, 6, 9], 31⟩, ⟨17902097945111, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902098072079, 3, [5, 6, 7, 9], 39⟩, ⟨17902098072087, 3, [0, 8, 9], 37⟩
]

private theorem localIndexSound429 : checkSeedIndex localPlan429 localIndex429 = true :=
  index_of_summary_map localPlan429 (by decide +kernel)

private def localTags429 : Array Nat :=
  #[
  293358546463791792713739696362313025555612801929248778, 383128361334244383911399183702983095964357265986551812, 383128361289641532384870253666057804765176015296069678, 670475569723400490711189239926238560268867249304698926,
  772257556888629756544927840007653953426607121096704008, 766258092468062941318536262663823941773954195950665731, 287354697493710133252064582893402658115347119652208643, 4405930526062884749282794308122011929545892854324133892,
  393755640260393839767665113287079628956240478907459833877, 393372516375177367553075202090953332549884069225890516997, 392707968658616362972956841877963607309801795560463863812, 4405930526064281970011330345430892352172337244416639047,
  287354606081592754666188009242007383982265094501699601, 383128269901185347915729043177409513132434398961860612, 4405930526062884749282794308122010821614785592400281646, 392510487633440305070248957119784702925719024497679667213,
  392414706662136187016601235198991642625232372091349831692, 393282654486441071294841222013152226624109069769235435530, 4405930526064282650524141218722471002636247144660860999, 392510487633440305091516603938249304570817586558162440195,
  383128269899824558725540866740604836997713622487994376, 393564078317785603660369995464395285427506431114468130862, 392995314495531991795704868352926373418361625126411374599, 392707970120118000303859760076700306555308954421796536323,
  6892969898029943124312933531651
]

private theorem localCoverage429 :
    indexedCliqueCoverage localPlan429 localIndex429 17902098072071 34976858800127 localTags429 = true := by decide +kernel

theorem localCovered429 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902098072071 x) (upper : packedSubset x 34976858800127)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan429 localIndex429 localIndexSound429
    localCoverage429 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows429 kept (equal rfl ▸ correct) noClique

private def localKeys430 : List Nat := [17902098006551]

private def localRows430 : List LiftReceipt := [liftRows158[26]'(by decide)]

private theorem alignedRows430 :
    localRows430.map (fun row => row.record.core) = localKeys430 := by rfl

private def localPlan430 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[3]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[15]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide),
  batch2[20]'(by decide), batch2[21]'(by decide), batch2[26]'(by decide), batch10[12]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide),
  batch10[27]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch11[1]'(by decide),
  batch11[2]'(by decide), batch11[5]'(by decide), batch11[6]'(by decide), batch11[7]'(by decide), batch11[8]'(by decide), batch11[54]'(by decide),
  batch11[59]'(by decide), batch11[62]'(by decide), batch11[63]'(by decide), batch12[0]'(by decide), batch12[1]'(by decide), batch12[7]'(by decide),
  batch12[8]'(by decide), batch12[10]'(by decide), batch12[14]'(by decide), batch13[6]'(by decide), batch13[24]'(by decide), batch13[32]'(by decide),
  batch17[22]'(by decide), batch18[13]'(by decide), batch22[9]'(by decide), batch28[16]'(by decide), batch31[54]'(by decide), batch34[0]'(by decide),
  batch37[3]'(by decide), batch39[49]'(by decide), batch43[59]'(by decide), batch60[62]'(by decide)
]
  ears := #[]
  accepted := localKeys430.contains
  exactCore := true

private def localIndex430 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩,
  ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩,
  ⟨17902095909463, 3, [0, 2, 3, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095910423, 3, [2, 3, 4, 9], 34⟩, ⟨17902095911439, 2, [5, 6, 7, 9], 31⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902096433687, 3, [0, 3, 5, 7], 27⟩,
  ⟨17902097941047, 2, [0, 3, 4, 8, 9], 29⟩, ⟨17902097941135, 3, [1, 5, 6, 9], 42⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097941271, 2, [0, 3, 5, 8, 9], 30⟩, ⟨17902097945111, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17902097949207, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17902098006543, 3, [5, 6, 7, 9], 43⟩, ⟨17902098203159, 3, [5, 8, 9], 40⟩, ⟨17902114718231, 3, [0, 3, 4, 8], 26⟩, ⟨17902131495447, 3, [0, 3, 8, 9], 30⟩, ⟨17902163018263, 3, [0, 3, 4], 26⟩,
  ⟨17904243393047, 3, [0, 5, 7, 9], 23⟩, ⟨17905856037399, 3, [3, 8, 9], 24⟩, ⟨17918740939287, 3, [8, 9], 22⟩, ⟨18451316883991, 3, [0, 4, 8], 24⟩, ⟨19001609568791, 2, [0, 2, 3, 6, 9], 17⟩, ⟨20100584325655, 3, [6, 8, 9], 21⟩,
  ⟨22299607581207, 3, [2, 3, 8], 24⟩, ⟨26698188931607, 3, [0, 3, 8], 17⟩, ⟨17901561137687, 3, [0, 3, 8, 9], 33⟩, ⟨17910687875607, 3, [3, 6, 9], 26⟩
]

private theorem localIndexSound430 : checkSeedIndex localPlan430 localIndex430 = true :=
  index_of_summary_map localPlan430 (by decide +kernel)

private def localTags430 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 395677231474247519944527508574878728886757600041158770731, 394910971920656923472129001773493067940014259735214755874,
  676489739299954387810570592254120298676729744747331592, 772259018033455164271356073424288381441665031699890184, 4405930526062884749282794308193412801048316736933462019, 394809230944739138357786478135909364932223524471586557981,
  393085173461265013392133012023373530113246272113858514959, 393761571034974760210301551088623822454991385396601098257, 383128361534960958886815499192244997126335621988352071, 4405930526064277886659273372179074585076779129958563886,
  4405930526064277205985501296272916278128406251321495578, 766258001078234398069116474460257372565368717808766977, 287354697560618153647894108271888893220869904615604227, 393474223736557494056650606405014718225277784449398734852,
  9775663013201568533406176327111693527818990647507156995, 383128361490351301712948150386050439590460536539316235, 4405930526064282310246966594642542366890187853215760430, 4405930526064281629640694377897336819112711375320977418,
  766258001078234398095077721068443967915008418823344129, 287354697694416840038840191167224288591286411475550211, 287354606082956946685236582727706321793960595552075780, 9679886426469264708063126118393830591410841153350533124,
  4405930526064280608887054958535573326302438013673013260, 393276735403873249520726931866800968242512839845580967947, 392414706662136187037889976436486549557355537348073820173, 373668646924
]

private theorem localCoverage430 :
    indexedCliqueCoverage localPlan430 localIndex430 17902098006535 34976858734591 localTags430 = true := by decide +kernel

theorem localCovered430 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902098006535 x) (upper : packedSubset x 34976858734591)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan430 localIndex430 localIndexSound430
    localCoverage430 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows430 kept (equal rfl ▸ correct) noClique

private def localKeys431 : List Nat := []

private def localRows431 : List LiftReceipt := []

private theorem alignedRows431 :
    localRows431.map (fun row => row.record.core) = localKeys431 := by rfl

private def localPlan431 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch10[12]'(by decide), batch10[22]'(by decide),
  batch10[24]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide),
  batch11[1]'(by decide), batch11[5]'(by decide), batch11[6]'(by decide), batch11[7]'(by decide), batch11[8]'(by decide), batch11[14]'(by decide),
  batch11[15]'(by decide), batch11[63]'(by decide), batch12[0]'(by decide), batch12[1]'(by decide), batch12[7]'(by decide), batch12[10]'(by decide),
  batch12[12]'(by decide)
]
  ears := #[]
  accepted := localKeys431.contains
  exactCore := true

private def localIndex431 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩,
  ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩,
  ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095910423, 3, [2, 3, 4, 9], 34⟩, ⟨17902095911439, 2, [5, 6, 7, 9], 31⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩,
  ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097941271, 2, [0, 3, 5, 8, 9], 30⟩, ⟨17902097945111, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902098006543, 3, [5, 6, 7, 9], 43⟩,
  ⟨17902098072087, 3, [0, 8, 9], 37⟩
]

private theorem localIndexSound431 : checkSeedIndex localPlan431 localIndex431 = true :=
  index_of_summary_map localPlan431 (by decide +kernel)

private def localTags431 : Array Nat :=
  #[
  293362931035606021018086176841418329222616854244818954, 383128361468050216232050606306051259099803079181991940, 383128361334245064476133025579910021558117354687365166, 670475569723401171296692269237304797532204106747215918,
  772257556977832737339050332568961178578974271550455816, 766258092512665792845065192700749268712294693361418243, 287354697538307880543089698853376034431198440819261443, 4405930526062884749282794308122011929546455817162457092,
  394138764145610311982254700202328366983952297391792525336, 392510487633440305070248631888183701559524734022849859599, 392995314495531991795704868352927582288841007534457425927, 393570017861376348088424266927375105223759917885670424647,
  293348315595518553216822300303988188909213433521766403, 293346854004678241519781604052936930993397715916685316, 574789686053815249498594282342298354040228537300811780, 393570006169363249441201246217547511089831722492445065223,
  676467816307078775097654450991245196029974328612421640, 392606268604744423123896036024832707632479192348463661064, 293342469789675936391925093838403118533858056135315466, 383128361267338745492138104893741307398086016728170500,
  383128361222736234247976095795279479575764027683700782, 2767039494701646348334
]

private theorem localCoverage431 :
    indexedCliqueCoverage localPlan431 localIndex431 17902098137607 34976858865663 localTags431 = true := by decide +kernel

theorem localCovered431 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902098137607 x) (upper : packedSubset x 34976858865663)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan431 localIndex431 localIndexSound431
    localCoverage431 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows431 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys432 : List Nat := [17902097973775]

private def localRows432 : List LiftReceipt := [liftRows158[27]'(by decide)]

private theorem alignedRows432 :
    localRows432.map (fun row => row.record.core) = localKeys432 := by rfl

private def localPlan432 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[45]'(by decide), batch1[13]'(by decide), batch1[22]'(by decide), batch1[30]'(by decide), batch10[12]'(by decide),
  batch10[17]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[28]'(by decide),
  batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch10[46]'(by decide), batch10[47]'(by decide),
  batch10[50]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide), batch10[54]'(by decide), batch10[56]'(by decide), batch10[60]'(by decide),
  batch11[51]'(by decide), batch11[60]'(by decide), batch12[0]'(by decide), batch12[2]'(by decide), batch12[4]'(by decide), batch12[9]'(by decide),
  batch12[13]'(by decide), batch12[62]'(by decide), batch13[19]'(by decide), batch17[19]'(by decide), batch18[61]'(by decide), batch20[53]'(by decide),
  batch27[15]'(by decide), batch31[47]'(by decide), batch37[23]'(by decide), batch49[8]'(by decide)
]
  ears := #[]
  accepted := localKeys432.contains
  exactCore := true

private def localIndex432 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26698188866063, 3, [2, 9], 19⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩,
  ⟨17902095844895, 2, [1, 4, 6, 7, 9], 30⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846031, 3, [7, 8, 9], 33⟩,
  ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095876639, 3, [7, 8, 9], 32⟩, ⟨17902095876655, 2, [0, 1, 3, 7, 9], 29⟩,
  ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩,
  ⟨17902096400911, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902097941071, 3, [1, 6, 7, 9], 35⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097942031, 3, [1, 3, 6, 9], 36⟩, ⟨17902097943055, 2, [1, 4, 6, 9], 31⟩, ⟨17902097973783, 3, [6, 7, 9], 33⟩,
  ⟨17902098203151, 3, [1, 5, 6, 9], 43⟩, ⟨17902112653839, 3, [5, 6, 9], 26⟩, ⟨17902129431055, 3, [1, 3, 7, 9], 41⟩, ⟨17904243360271, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17906390843919, 3, [1, 3, 7, 9], 41⟩, ⟨17910687875599, 3, [1, 6, 7, 9], 28⟩,
  ⟨17918740939279, 3, [1, 3, 7, 9], 21⟩, ⟨19001607504399, 2, [2, 3, 5, 7, 9], 17⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨17902097977871, 3, [1, 6, 7, 9], 38⟩
]

private theorem localIndexSound432 : checkSeedIndex localPlan432 localIndex432 = true :=
  index_of_summary_map localPlan432 (by decide +kernel)

private def localTags432 : Array Nat :=
  #[
  478910794517729188797124507856258063912316889633325066, 3831295851486814617343983044943342565509482891107762189, 395581449041419449182631690309426733326652665691126759465, 4405930526064281289436532788878346715589581290483028001,
  394234545116914430057226861035344210763060580214032175125, 394042983174306193949963221279645306052350745614376964115, 287354606081560066618430690493400104514664175652835353, 383128269901192834179724272408953983668954536879194116,
  383128269899792572203820991294266361321168917153185838, 4405930526062884770644229053467003631999904712834023470, 395006754353462678856678990320601010827647780909663260677, 293345392926755069388945240057358511990377595187494915,
  293343931380516248088965790089378709062099139101065220, 574789686009214099383899956997690380868976373413052420, 393474247120583691351097623772060052333901285589552463879, 4405930526062884749282801918979865923640587317124726792,
  392797830547352659231191146712024544699355731959445327890, 389142349984836513084203403602567031841319097897193482, 393085173461265013392133338047254947567137115378985340955, 392989392489960895338485615334181471160507166108648935443,
  394144690535686320432182383234366573119284392685004328985, 4405930526064289115920266497704485772524971326232199239, 393085173461265013413432138329950854566031822268220968969, 383128269899824558803425794987602337011696628689997838,
  394426107059522666143196565667167334343291971896466538542, 393570009092366524103006757710223989325514922450131030029, 393282664716952532611161649433990668907546252820328218627, 6892969898140625277605051105283
]

private theorem localCoverage432 :
    indexedCliqueCoverage localPlan432 localIndex432 17902097973767 34976858701823 localTags432 = true := by decide +kernel

theorem localCovered432 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902097973767 x) (upper : packedSubset x 34976858701823)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan432 localIndex432 localIndexSound432
    localCoverage432 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows432 kept (equal rfl ▸ correct) noClique

private def localKeys433 : List Nat := []

private def localRows433 : List LiftReceipt := []

private theorem alignedRows433 :
    localRows433.map (fun row => row.record.core) = localKeys433 := by rfl

private def localPlan433 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide),
  batch10[30]'(by decide), batch10[37]'(by decide), batch10[50]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide), batch10[54]'(by decide),
  batch10[56]'(by decide), batch10[60]'(by decide), batch11[13]'(by decide), batch12[0]'(by decide), batch12[4]'(by decide), batch12[9]'(by decide),
  batch12[11]'(by decide)
]
  ears := #[]
  accepted := localKeys433.contains
  exactCore := true

private def localIndex433 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩,
  ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩,
  ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097943055, 2, [1, 4, 6, 9], 31⟩, ⟨17902097973783, 3, [6, 7, 9], 33⟩,
  ⟨17902098072079, 3, [5, 6, 7, 9], 39⟩
]

private theorem localIndexSound433 : checkSeedIndex localPlan433 localIndex433 = true :=
  index_of_summary_map localPlan433 (by decide +kernel)

private def localTags433 : Array Nat :=
  #[
  293355623371314150113780796426504719898980044040241162, 383128361267340446903972709586058624273093521881038852, 383128361378843492331891983416810287731947153130127406, 670475569723400150428822318987775096894259834716160046,
  772256095253187954450825897471188965188003595521556488, 766258092445760494708171034829970888180117227010523139, 287354697582912093199086312644155214868250140279570435, 4405930526062884749282794308122011929545611379347423236,
  393276735403873249499428129761859741267177597563185401873, 393085173461265013392133012023361440559902220642758627337, 392707968658616362972956841877963607254461563339335208964, 4405930526064281289415442722402756459651939402904895559,
  287354606081592754660995316242659985032046630452662283, 383128269901185347900152152601805030246842897089298436, 4405930526062884749282794308122010821614785592400281646, 392510487633440305070248957040556540411454686904135585804,
  392414706662136187016601235198988015847773528203825713161, 393186873515136953241193825323960168003411357090797785102, 293338085240162453286109236500833533139502365328867399, 383128361200435489049445472653743762455474199090561028,
  383128361155833658370017305432208861383211498512449582, 2748592750615051960366
]

private theorem localCoverage433 :
    indexedCliqueCoverage localPlan433 localIndex433 17902098104839 34976858832895 localTags433 = true := by decide +kernel

theorem localCovered433 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902098104839 x) (upper : packedSubset x 34976858832895)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan433 localIndex433 localIndexSound433
    localCoverage433 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows433 kept (equal rfl ▸ correct) noClique

private def localKeys434 : List Nat := []

private def localRows434 : List LiftReceipt := []

private theorem alignedRows434 :
    localRows434.map (fun row => row.record.core) = localKeys434 := by rfl

private def localPlan434 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch10[12]'(by decide), batch10[22]'(by decide),
  batch10[24]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch10[50]'(by decide),
  batch10[51]'(by decide), batch10[52]'(by decide), batch10[54]'(by decide), batch10[56]'(by decide), batch10[60]'(by decide), batch11[1]'(by decide),
  batch11[5]'(by decide), batch11[7]'(by decide), batch11[8]'(by decide), batch12[0]'(by decide), batch12[9]'(by decide), batch12[10]'(by decide)
]
  ears := #[]
  accepted := localKeys434.contains
  exactCore := true

private def localIndex434 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩,
  ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩,
  ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩,
  ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095911439, 2, [5, 6, 7, 9], 31⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097973783, 3, [6, 7, 9], 33⟩, ⟨17902098006543, 3, [5, 6, 7, 9], 43⟩
]

private theorem localIndexSound434 : checkSeedIndex localPlan434 localIndex434 = true :=
  index_of_summary_map localPlan434 (by decide +kernel)

private def localTags434 : Array Nat :=
  #[
  394527839266430627272121579448822710193785787084486344721, 293346854272287183902149081751441366383585059127164931, 293354161735872348019678853892457695134698170022232068, 574789686053815249498594282342298354041635912184365060,
  394240484660505174463956369226007615316877514406541918215, 676466354983847405782981232437489447682479525229428744, 772259018011154419072825450282752386467855564550635528, 383128269899792550894309531518674029731244139490836483,
  4405930526062884770555959689959261505257535875291938862, 4405930526062884749283118990084964005439820099916402701, 392510487633440305070248956406727613519881142268259143682, 383128361490349940583480466632196586092030809470341127,
  766258003220478636201086388418062162776446318981021742, 287354697426804154550436583145697350833954789764890627, 383128269899792550894309531446064638238982632790425604, 4405930526062884770607882024719309667428140085937111086,
  4405930526062884749283119306987942655940253440694554629, 392702049576048541177543750577403027310476860593972252673, 383128361468047153690748317859880087571737857355091980, 4405930526064278907397335900965233595001461049592774702,
  287354608179227675875502921899246971617498532097363973, 9428329053157216147949547814916
]

private theorem localCoverage434 :
    indexedCliqueCoverage localPlan434 localIndex434 17902098039303 34976858898431 localTags434 = true := by decide +kernel

theorem localCovered434 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902098039303 x) (upper : packedSubset x 34976858898431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan434 localIndex434 localIndexSound434
    localCoverage434 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows434 kept (equal rfl ▸ correct) noClique

private def localKeys435 : List Nat := [17902106329615, 17902106329623, 17902106329647, 17904253813263, 17904253813295]

private def localRows435 : List LiftReceipt := [liftRows158[29]'(by decide), liftRows158[28]'(by decide), liftRows158[31]'(by decide), liftRows158[30]'(by decide), liftRows159[0]'(by decide)]

private theorem alignedRows435 :
    localRows435.map (fun row => row.record.core) = localKeys435 := by rfl

private def localPlan435 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[45]'(by decide), batch1[13]'(by decide), batch1[22]'(by decide), batch1[30]'(by decide), batch6[1]'(by decide),
  batch10[12]'(by decide), batch10[17]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide),
  batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch11[26]'(by decide), batch11[40]'(by decide),
  batch11[58]'(by decide), batch11[59]'(by decide), batch11[60]'(by decide), batch11[61]'(by decide), batch11[62]'(by decide), batch11[63]'(by decide),
  batch12[0]'(by decide), batch12[1]'(by decide), batch12[2]'(by decide), batch12[3]'(by decide), batch12[4]'(by decide), batch12[6]'(by decide),
  batch12[7]'(by decide), batch12[8]'(by decide), batch12[13]'(by decide), batch12[14]'(by decide), batch12[15]'(by decide), batch12[16]'(by decide),
  batch13[6]'(by decide), batch13[8]'(by decide), batch13[23]'(by decide), batch13[24]'(by decide), batch13[35]'(by decide), batch17[24]'(by decide),
  batch18[13]'(by decide), batch19[2]'(by decide), batch20[43]'(by decide), batch20[53]'(by decide), batch22[9]'(by decide), batch27[15]'(by decide),
  batch28[16]'(by decide), batch31[53]'(by decide), batch31[54]'(by decide), batch34[0]'(by decide), batch37[3]'(by decide), batch37[23]'(by decide),
  batch39[53]'(by decide), batch49[27]'(by decide), batch49[62]'(by decide), batch50[4]'(by decide), batch59[3]'(by decide), batch60[62]'(by decide),
  batch63[5]'(by decide)
]
  ears := #[]
  accepted := localKeys435.contains
  exactCore := true

private def localIndex435 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26698188866063, 3, [2, 9], 19⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩,
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844895, 2, [1, 4, 6, 7, 9], 30⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩,
  ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902096106031, 3, [1, 4, 7, 9], 39⟩, ⟨17902096368175, 2, [1, 3, 4, 5, 9], 26⟩,
  ⟨17902097941023, 3, [1, 6, 9], 33⟩, ⟨17902097941047, 2, [0, 3, 4, 8, 9], 29⟩, ⟨17902097941071, 3, [1, 6, 7, 9], 35⟩, ⟨17902097941079, 2, [0, 3, 5, 6], 30⟩, ⟨17902097941135, 3, [1, 5, 6, 9], 42⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩,
  ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097941271, 2, [0, 3, 5, 8, 9], 30⟩, ⟨17902097942031, 3, [1, 3, 6, 9], 36⟩, ⟨17902097942039, 2, [0, 3, 4, 6], 30⟩, ⟨17902097943055, 2, [1, 4, 6, 9], 31⟩, ⟨17902097945103, 3, [1, 3, 6, 9], 36⟩,
  ⟨17902097945111, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902097949207, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17902098203151, 3, [1, 5, 6, 9], 43⟩, ⟨17902098203159, 3, [5, 8, 9], 40⟩, ⟨17902098465295, 2, [1, 5, 6, 7, 9], 26⟩, ⟨17902098465303, 2, [0, 2, 5, 6, 9], 26⟩,
  ⟨17902114718231, 3, [0, 3, 4, 8], 26⟩, ⟨17902129398319, 3, [1, 6, 7, 9], 39⟩, ⟨17902131495439, 3, [1, 5, 6, 9], 35⟩, ⟨17902131495447, 3, [0, 3, 8, 9], 30⟩, ⟨17902165049879, 3, [0, 2, 9], 25⟩, ⟨17904245424663, 3, [1, 9], 25⟩,
  ⟨17905856037399, 3, [3, 8, 9], 24⟩, ⟨17906392908303, 3, [3, 7, 9], 23⟩, ⟨17910685778479, 3, [1, 4, 7, 9], 39⟩, ⟨17910687875599, 3, [1, 6, 7, 9], 28⟩, ⟨17918740939287, 3, [8, 9], 22⟩, ⟨17918740939279, 3, [1, 3, 7, 9], 21⟩,
  ⟨18451316883991, 3, [0, 4, 8], 24⟩, ⟨19001609568783, 2, [1, 3, 5, 9], 17⟩, ⟨19001609568791, 2, [0, 2, 3, 6, 9], 17⟩, ⟨20100584325655, 3, [6, 8, 9], 21⟩, ⟨22299607581207, 3, [2, 3, 8], 24⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩,
  ⟨26698190963223, 2, [0, 2, 6, 8, 9], 14⟩, ⟨17902097943063, 3, [2, 3, 6, 9], 38⟩, ⟨17902114718247, 3, [0, 3, 4, 9], 29⟩, ⟨17902123106831, 3, [1, 3, 4, 8], 29⟩, ⟨17906399199791, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17910687875607, 3, [3, 6, 9], 26⟩,
  ⟨17919284101647, 3, [1, 7, 9], 27⟩
]

private theorem localIndexSound435 : checkSeedIndex localPlan435 localIndex435 = true :=
  index_of_summary_map localPlan435 (by decide +kernel)

private def localTags435 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 396156143638387805357266412136067361858734984287172362283, 2298771080231360411963249405665083411372271296764448807,
  4501768496800599000376152045404177440928872420400037913, 3735507572652208845026186623969978909375231946808168452, 396635057263026186399932742300282895174448378471770554408, 2394559359065967566777464917644997433608880857112711211,
  392702051038419920842372696095328944552568027514266386458, 3831295851486814617344308519208547950141743906752237621, 397880205506768236333122517201033100606008097347509813289, 394623624622239657318478056064852759655870908350893199361,
  676485354728140159506224111771388162210649583778988040, 772263402984382060950723147313127728542767338269900808, 4405930526062884749282794308193413169982353786194362371, 383128269901192153635759617966166367427950709915783198,
  383128269899792572203821228978753904114181697785233454, 4405930526062884770618267806858817036650264990345134126, 395006792352505249460154863616406661451006291963909378054, 293336623983833319567027887372969369111330644017020931,
  293345392949055814587475863198818580163063892436451332, 574789686031515184864797501077689562516513654548856836, 393474252966590240674709296586807845679770666617505579015, 4405930526062884749282801918979865978980819538253381640,
  392893611518656777284838543480453228315055084635649937429, 389149657493023167598794422026730613256417377559908363, 393180954432569131445780734577996725788404226016208687130, 393085173461265013392133012023381992280388925265019080726,
  394240472968492075816732698127242255548892254463909367828, 293339547053995946433812089560390250182480011509235783, 383128361378843832614258904355273752264261168138158084, 766395473889578606598646440167208089008448405575893038,
  383128269899792550894309531554941896554247808209911811, 4405930526062884770576728560480750758714307460663541806, 4405930526062884749283119306992778359218711957393444873, 29605080284905666147744699653822125641736
]

private theorem localCoverage435 :
    indexedCliqueCoverage localPlan435 localIndex435 17902106329607 34976867057663 localTags435 = true := by decide +kernel

theorem localCovered435 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902106329607 x) (upper : packedSubset x 34976867057663)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan435 localIndex435 localIndexSound435
    localCoverage435 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows435 kept (equal rfl ▸ correct) noClique

private def localKeys436 : List Nat := []

private def localRows436 : List LiftReceipt := []

private theorem alignedRows436 :
    localRows436.map (fun row => row.record.core) = localKeys436 := by rfl

private def localPlan436 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[23]'(by decide), batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide),
  batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch11[13]'(by decide), batch11[14]'(by decide),
  batch11[15]'(by decide), batch11[18]'(by decide), batch11[63]'(by decide), batch12[0]'(by decide), batch12[1]'(by decide), batch12[4]'(by decide),
  batch12[7]'(by decide), batch12[11]'(by decide), batch12[12]'(by decide)
]
  ears := #[]
  accepted := localKeys436.contains
  exactCore := true

private def localIndex436 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩,
  ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩,
  ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902095975959, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097941271, 2, [0, 3, 5, 8, 9], 30⟩, ⟨17902097943055, 2, [1, 4, 6, 9], 31⟩,
  ⟨17902097945111, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902098072079, 3, [5, 6, 7, 9], 39⟩, ⟨17902098072087, 3, [0, 8, 9], 37⟩
]

private theorem localIndexSound436 : checkSeedIndex localPlan436 localIndex436 = true :=
  index_of_summary_map localPlan436 (by decide +kernel)

private def localTags436 : Array Nat :=
  #[
  293357084939853716612290869535944590999944784490725386, 383128361334244043629032262764519632589468354946662404, 383128361289641532384870253666057804765176015296004142, 670475569723400490716381536784773387897397745633919022,
  772256095364691680443479013180076574604580400773922824, 766258092468062601036169341725360478399065289205743619, 287354697493710133252064582893402658115347119652208643, 4405930526062884749282794308122011929545892858619101188,
  393659859289089721714017716597881525706444693083147735060, 393372516375177367553075202090953332531437325152180965388, 392803751091422118357507156770846543275880601040707588101, 4405930526064281629723771127633894061169199316319207495,
  287354606081592754666187930013844869717927500957749264, 383128269901185688198095964115872976507323305706782724, 4405930526062884749282794308122010821614785596695314478, 392606268604744423123896353729754643661250472728446832653,
  392510487633440305070248631888188536967655287360195858444, 393282655947942708625744140216837059358838833498877530122, 4405930526064282310241774297784007539261639712892649543, 392606268604744423145164000706674361409058095346842800132,
  383128269899824558725540945968767351262051216031944712, 393564078317785603660369995464395285427506431114468196398, 392995315957033629126607786556611206153091388856053469191, 392803752552923755688410074969582033595568426747842265091,
  6892969898048390149861619793923
]

private theorem localCoverage436 :
    indexedCliqueCoverage localPlan436 localIndex436 17902106460679 34976867188735 localTags436 = true := by decide +kernel

theorem localCovered436 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902106460679 x) (upper : packedSubset x 34976867188735)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan436 localIndex436 localIndexSound436
    localCoverage436 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows436 kept (equal rfl ▸ correct) noClique

private def localKeys437 : List Nat := []

private def localRows437 : List LiftReceipt := []

private theorem alignedRows437 :
    localRows437.map (fun row => row.record.core) = localKeys437 := by rfl

private def localPlan437 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide),
  batch6[19]'(by decide), batch7[53]'(by decide), batch10[37]'(by decide), batch11[1]'(by decide), batch11[5]'(by decide), batch11[8]'(by decide),
  batch11[59]'(by decide), batch11[62]'(by decide), batch11[63]'(by decide), batch12[0]'(by decide), batch12[1]'(by decide), batch12[7]'(by decide),
  batch12[8]'(by decide), batch12[10]'(by decide), batch12[14]'(by decide), batch12[16]'(by decide), batch43[59]'(by decide), batch49[53]'(by decide)
]
  ears := #[]
  accepted := localKeys437.contains
  exactCore := true

private def localIndex437 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩,
  ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩,
  ⟨17902097941047, 2, [0, 3, 4, 8, 9], 29⟩, ⟨17902097941135, 3, [1, 5, 6, 9], 42⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097941271, 2, [0, 3, 5, 8, 9], 30⟩, ⟨17902097945111, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17902097949207, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17902098006543, 3, [5, 6, 7, 9], 43⟩, ⟨17902098203159, 3, [5, 8, 9], 40⟩, ⟨17902098465303, 2, [0, 2, 5, 6, 9], 26⟩, ⟨17901561137687, 3, [0, 3, 8, 9], 33⟩, ⟨17902106395159, 3, [0, 5, 6, 8], 26⟩
]

private theorem localIndexSound437 : checkSeedIndex localPlan437 localIndex437 = true :=
  index_of_summary_map localPlan437 (by decide +kernel)

private def localTags437 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4405930526064282310257673493495898910785693836694257683, 393659859289089721735311326643642660767846344503973580816, 392318925690832068984227003015170375779022449851037585421,
  287354606081560066618429898210566036051673611038625801, 383128269901187729918258974039327894899309253592219652, 383128269899792572172666734774082309963960352143966254, 4405930526062884770561150877623521133185340019054936110,
  392899562754260620360115835732475506686190877025132613635, 293338085284763943683170482783980510257517329348034563, 293338085017155001300803005085476351565957855645138948, 574789685920010097742676701616157117653434654868242436,
  392899553985250796374698650875427693939896045306055753735, 4405930526062884749282801918970194406403205841469767688, 392510487633440305070248956327499451005616804674715127810, 393282661793949257949355813026620927805284227396864970758,
  293343931090606560508067689249489984719640769618771971, 293342469499766248811026992998438782143494323188924420, 574789685986913013903002412917691199221439027852738564, 393282661793949257949356137708580254303909488695423008775,
  676464893303804113291818043619161911824705758397923336, 392606268604744423123896036024829080855020348460939542536, 293338085084057236896394874510083505230963834783862792, 383128361200436509896546235469134152579577977961840644,
  383128361200435489049445472653743761303115657587785774, 1604894618053649629230
]

private theorem localCoverage437 :
    indexedCliqueCoverage localPlan437 localIndex437 17902106395143 34976867123199 localTags437 = true := by decide +kernel

theorem localCovered437 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902106395143 x) (upper : packedSubset x 34976867123199)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan437 localIndex437 localIndexSound437
    localCoverage437 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows437 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys438 : List Nat := []

private def localRows438 : List LiftReceipt := []

private theorem alignedRows438 :
    localRows438.map (fun row => row.record.core) = localKeys438 := by rfl

private def localPlan438 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide), batch6[19]'(by decide),
  batch10[37]'(by decide), batch11[1]'(by decide), batch11[5]'(by decide), batch11[8]'(by decide), batch11[15]'(by decide), batch11[63]'(by decide),
  batch12[0]'(by decide), batch12[1]'(by decide), batch12[7]'(by decide), batch12[10]'(by decide), batch12[12]'(by decide)
]
  ears := #[]
  accepted := localKeys438.contains
  exactCore := true

private def localIndex438 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩,
  ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097941271, 2, [0, 3, 5, 8, 9], 30⟩, ⟨17902097945111, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902098006543, 3, [5, 6, 7, 9], 43⟩, ⟨17902098072087, 3, [0, 8, 9], 37⟩
]

private theorem localIndexSound438 : checkSeedIndex localPlan438 localIndex438 = true :=
  index_of_summary_map localPlan438 (by decide +kernel)

private def localTags438 : Array Nat :=
  #[
  293351238844101412206495562230470852777272714736631818, 383128361289641532384870253666057805919504898815033348, 383128361222736574530343016733742942950371468042240046, 670475569723399469879665367686452653030636430102102062,
  772247326287965459430377921634383790105394794075455496, 766258092423460089792007332626898614835613698539913219, 287354697426804154550436583145697350833954789764890627, 4405930526062884749282794308122011929545329912960647172,
  393372516375177367553075526451059053442792998016670568464, 392414706662136187016601235198983180310515766350512852997, 392803751091422118357507156770846543072966416229902520325, 393091098389839384511158101444542306441048865350662619207,
  293341008065031153503700658738288796987183473851891715, 293339546541093077402251831911844786122188780087410692, 574789685942311183223574245696156299300971923119144964, 393091098389839384511158425968044098985325836832954908679,
  676461970278228706287451013105542890900044752967893000, 392510487633440305070248639335629768660958203933744103432, 293336623560119160794946047683715070675295817345339398, 383128361178135424415648691389134970932040705415970820,
  383128361178134403568547928573744579655859860018561070, 2767039494693056413742
]

private theorem localCoverage438 :
    indexedCliqueCoverage localPlan438 localIndex438 17902106526215 34976867254271 localTags438 = true := by decide +kernel

theorem localCovered438 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902106526215 x) (upper : packedSubset x 34976867254271)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan438 localIndex438 localIndexSound438
    localCoverage438 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows438 kept (equal rfl ▸ correct) noClique

private def localKeys439 : List Nat := [17902106362383]

private def localRows439 : List LiftReceipt := [liftRows159[1]'(by decide)]

private theorem alignedRows439 :
    localRows439.map (fun row => row.record.core) = localKeys439 := by rfl

private def localPlan439 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[45]'(by decide), batch1[13]'(by decide), batch1[22]'(by decide), batch1[30]'(by decide), batch10[12]'(by decide),
  batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide),
  batch10[37]'(by decide), batch10[39]'(by decide), batch10[46]'(by decide), batch10[47]'(by decide), batch10[50]'(by decide), batch10[51]'(by decide),
  batch10[52]'(by decide), batch10[54]'(by decide), batch10[56]'(by decide), batch10[60]'(by decide), batch11[51]'(by decide), batch11[60]'(by decide),
  batch12[0]'(by decide), batch12[4]'(by decide), batch12[9]'(by decide), batch12[13]'(by decide), batch13[19]'(by decide), batch17[19]'(by decide),
  batch18[61]'(by decide), batch20[53]'(by decide), batch27[15]'(by decide), batch31[47]'(by decide), batch37[23]'(by decide), batch46[54]'(by decide),
  batch49[8]'(by decide), batch90[55]'(by decide)
]
  ears := #[]
  accepted := localKeys439.contains
  exactCore := true

private def localIndex439 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26698188866063, 3, [2, 9], 19⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩,
  ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095876639, 3, [7, 8, 9], 32⟩, ⟨17902095876655, 2, [0, 1, 3, 7, 9], 29⟩, ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩,
  ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902096400911, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902097941071, 3, [1, 6, 7, 9], 35⟩,
  ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097943055, 2, [1, 4, 6, 9], 31⟩, ⟨17902097973783, 3, [6, 7, 9], 33⟩, ⟨17902098203151, 3, [1, 5, 6, 9], 43⟩, ⟨17902129431055, 3, [1, 3, 7, 9], 41⟩, ⟨17904243360271, 2, [0, 1, 3, 7, 9], 22⟩,
  ⟨17906390843919, 3, [1, 3, 7, 9], 41⟩, ⟨17910687875599, 3, [1, 6, 7, 9], 28⟩, ⟨17918740939279, 3, [1, 3, 7, 9], 21⟩, ⟨19001607504399, 2, [2, 3, 5, 7, 9], 17⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨17901584171535, 3, [1, 4, 5, 8], 27⟩,
  ⟨17902097977871, 3, [1, 6, 7, 9], 38⟩, ⟨17902106363407, 3, [1, 5, 6, 9], 35⟩
]

private theorem localIndexSound439 : checkSeedIndex localPlan439 localIndex439 = true :=
  index_of_summary_map localPlan439 (by decide +kernel)

private def localTags439 : Array Nat :=
  #[
  389148195991385836695876218341897896973397721621331985, 3735507572652208823695905100241729135252973076922302469, 395294101742243968240807543355903380709520553715245318184, 383128361378845895337589052828308486508104519536939038,
  4405930526064281629723771127633894061169216981788983342, 4405930526064283671407588059547605186159782914539196434, 766258001078234398095077958752931510708021199455588368, 287354697805923288290428674382610900547444301097074691,
  287354606082955925879674194780594552697537880310808580, 383128269901191813306662025300889455397976130236317700, 394809230944739138357786152423954911639188212419121184814, 393953147592599369626625526503857476117078015268748464153,
  393186896899163150535640516577957268993226585130932633603, 6806448518268996877628124350953471280372614534000803843, 394138764145610312003610618206526687919119929590145286150, 383128269899792551393094553379288121012065295070138378,
  4405930526062884770561152145274121361414741515758993454, 394234545116914430035901772288773545695314279544060973061, 393953131516081358986693426263341240996525219051131310117, 394527815882404429977674888189865462495186897594740899843,
  6806460210282095524851469980432133268888374063627763715, 393085173461265013413546369256979433345181181154913878022, 393474226659560768718456767652802451264595774842998362136, 4405930526062884749771196083201213035749448253530701831,
  393378464687777935966546982771090312873505693817799184389, 293345392636845381808047139217394137548801573493407747, 293342469611269974803680108706117373506736139308761092, 19411004994368452318851068985348
]

private theorem localCoverage439 :
    indexedCliqueCoverage localPlan439 localIndex439 17902106362375 34976867221503 localTags439 = true := by decide +kernel

theorem localCovered439 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902106362375 x) (upper : packedSubset x 34976867221503)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan439 localIndex439 localIndexSound439
    localCoverage439 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows439 kept (equal rfl ▸ correct) noClique

private def localKeys440 : List Nat := []

private def localRows440 : List LiftReceipt := []

private theorem alignedRows440 :
    localRows440.map (fun row => row.record.core) = localKeys440 := by rfl

private def localPlan440 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide), batch6[19]'(by decide),
  batch10[37]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide), batch10[54]'(by decide), batch10[60]'(by decide), batch11[1]'(by decide),
  batch11[5]'(by decide), batch11[8]'(by decide), batch12[0]'(by decide), batch12[9]'(by decide), batch12[10]'(by decide)
]
  ears := #[]
  accepted := localKeys440.contains
  exactCore := true

private def localIndex440 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩,
  ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097973783, 3, [6, 7, 9], 33⟩, ⟨17902098006543, 3, [5, 6, 7, 9], 43⟩
]

private theorem localIndexSound440 : checkSeedIndex localPlan440 localIndex440 = true :=
  index_of_summary_map localPlan440 (by decide +kernel)

private def localTags440 : Array Nat :=
  #[
  393857362236790339580269375198650620911971451127003217937, 293339546652596803394904947619599064476629081084133379, 293345392547642401013924646651175651253985946020741124, 574789685942311183223574245696156299302097823025987588,
  393570010553868161433910000828600800312861166831067987975, 676461970367431687081573505671685837777614493830021128, 772250249001330433655316228166502515405305780197589000, 383128269899792550894309531518673974390730443385470979,
  4405930526062884770540382403242844451050256358454525998, 4405930526062884749283118752394431833548734173410562056, 392414706662136187016601559559074394167376295886034636801, 383128361178137466109850217019915750027309157777346565,
  766258003220477275045657220371534171135364097376845870, 287354697382202664153375336862625877394888444357115907, 383128269899792550894309531446064638238419678542036996, 4405930526062884770576728085111775673128281895103365166,
  4405930526062884749283118910845921158798950843799769092, 392606268604744423123896353412837157900914663837571682307, 383128361334240640805363053379884997688203097709940743, 4405930526064277886545042841291308377249108232188985390,
  287354608179225634176109099409931363741323445158678532, 19411077529954521840306860457988
]

private theorem localCoverage440 :
    indexedCliqueCoverage localPlan440 localIndex440 17902106427911 34976867287039 localTags440 = true := by decide +kernel

theorem localCovered440 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902106427911 x) (upper : packedSubset x 34976867287039)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan440 localIndex440 localIndexSound440
    localCoverage440 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows440 kept (equal rfl ▸ correct) noClique

private def localKeys441 : List Nat := [17902102135319]

private def localRows441 : List LiftReceipt := [liftRows159[2]'(by decide)]

private theorem alignedRows441 :
    localRows441.map (fun row => row.record.core) = localKeys441 := by rfl

private def localPlan441 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[45]'(by decide), batch0[61]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide),
  batch4[27]'(by decide), batch5[44]'(by decide), batch5[47]'(by decide), batch5[48]'(by decide), batch5[49]'(by decide), batch5[51]'(by decide),
  batch5[52]'(by decide), batch5[53]'(by decide), batch5[56]'(by decide), batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide),
  batch11[58]'(by decide), batch11[60]'(by decide), batch11[61]'(by decide), batch11[62]'(by decide), batch11[63]'(by decide), batch12[3]'(by decide),
  batch12[13]'(by decide), batch12[15]'(by decide), batch12[16]'(by decide), batch12[18]'(by decide), batch12[23]'(by decide), batch12[33]'(by decide),
  batch13[6]'(by decide), batch13[23]'(by decide), batch13[24]'(by decide), batch13[35]'(by decide), batch16[31]'(by decide), batch17[25]'(by decide),
  batch18[13]'(by decide), batch28[16]'(by decide), batch30[63]'(by decide), batch34[0]'(by decide), batch37[3]'(by decide), batch39[53]'(by decide),
  batch49[27]'(by decide), batch50[0]'(by decide), batch60[17]'(by decide)
]
  ears := #[]
  accepted := localKeys441.contains
  exactCore := true

private def localIndex441 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩,
  ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901565264439, 3, [1, 6, 8, 9], 32⟩, ⟨17901565264655, 3, [1, 6, 8, 9], 33⟩, ⟨17901565264663, 2, [0, 3, 6, 8, 9], 30⟩, ⟨17901565266447, 3, [4, 6, 8, 9], 44⟩, ⟨17901565268495, 3, [4, 6, 8, 9], 35⟩,
  ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩, ⟨17901565272599, 3, [0, 3, 4, 8], 31⟩, ⟨17901565526551, 3, [4, 8, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩,
  ⟨17902097941023, 3, [1, 6, 9], 33⟩, ⟨17902097941071, 3, [1, 6, 7, 9], 35⟩, ⟨17902097941079, 2, [0, 3, 5, 6], 30⟩, ⟨17902097941135, 3, [1, 5, 6, 9], 42⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902097942039, 2, [0, 3, 4, 6], 30⟩,
  ⟨17902098203151, 3, [1, 5, 6, 9], 43⟩, ⟨17902098465295, 2, [1, 5, 6, 7, 9], 26⟩, ⟨17902098465303, 2, [0, 2, 5, 6, 9], 26⟩, ⟨17902100038191, 2, [0, 1, 6, 9], 29⟩, ⟨17902100039183, 3, [2, 6, 9], 33⟩, ⟨17902102135311, 3, [1, 6, 8], 22⟩,
  ⟨17902114718231, 3, [0, 3, 4, 8], 26⟩, ⟨17902131495439, 3, [1, 5, 6, 9], 35⟩, ⟨17902131495447, 3, [0, 3, 8, 9], 30⟩, ⟨17902165049879, 3, [0, 2, 9], 25⟩, ⟨17903712748055, 3, [1, 6, 8], 26⟩, ⟨17904247521807, 3, [1, 9], 25⟩,
  ⟨17905856037399, 3, [3, 8, 9], 24⟩, ⟨18451316883991, 3, [0, 4, 8], 24⟩, ⟨19001076892183, 3, [6, 8, 9], 24⟩, ⟨20100584325655, 3, [6, 8, 9], 21⟩, ⟨22299607581207, 3, [2, 3, 8], 24⟩, ⟨26698190963223, 2, [0, 2, 6, 8, 9], 14⟩,
  ⟨17902097943063, 3, [2, 3, 6, 9], 38⟩, ⟨17902118912527, 3, [1, 3, 4, 8], 33⟩, ⟨17910155198999, 2, [0, 2, 4, 6, 9], 21⟩
]

private theorem localIndexSound441 : checkSeedIndex localPlan441 localIndex441 = true :=
  index_of_summary_map localPlan441 (by decide +kernel)

private def localTags441 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 396060361205582046909946333496815864995527455646753423403, 2298771080231360411963249405657829635089995449619451942,
  395485616917424229944441923715642133905881709228173426713, 394910971920656923472128675432679582149161406001299263512, 394719407055045412703028045641955905413461652682349740035, 6806471902652006095251305580175366325496741706588225539,
  393755640260393839788979492837186344459393988058333773830, 393186895437661513204737922977019240664154166645339197454, 393953132977582996317596669698613777097900953071507734535, 287354606081560066311764777155548149627868183869456392,
  383128269901186028501232072488475750399149106449481732, 383128269899792572157089923426640341342706443816271918, 4405930526062884770535190581753284709007751419094761518, 293346854383790909894802197459044140473510723622014997,
  670615963752590108699877816916745342124285795123462148, 772240018668275078923133787496496877548517118751997960, 287354606081560066311760018626467165205501325925941251, 383128269901188750697859877693765525858709072620945412,
  383128269899792572271319503576456377998326335020662830, 4405930526062884770644227865044565918034840809675030574, 293343931224411031699251428098628679998932881216442389, 383128361267340787186339630524522087646293544405958660,
  766395473666571154613340208751850906281964769040859182, 383128269899792550894309531554941804321090389615575043, 4405930526062884770545574224732404193092761302110896174, 4405930526062884749283118752388387204450661027537031191,
  29605080284351062965515751217521443999766
]

private theorem localCoverage441 :
    indexedCliqueCoverage localPlan441 localIndex441 17902102135303 34976862863359 localTags441 = true := by decide +kernel

theorem localCovered441 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902102135303 x) (upper : packedSubset x 34976862863359)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan441 localIndex441 localIndexSound441
    localCoverage441 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows441 kept (equal rfl ▸ correct) noClique

private def localKeys442 : List Nat := []

private def localRows442 : List LiftReceipt := []

private theorem alignedRows442 :
    localRows442.map (fun row => row.record.core) = localKeys442 := by rfl

private def localPlan442 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch5[4]'(by decide), batch5[6]'(by decide),
  batch5[7]'(by decide), batch5[9]'(by decide), batch5[48]'(by decide), batch5[49]'(by decide), batch5[51]'(by decide), batch5[52]'(by decide),
  batch10[12]'(by decide), batch11[14]'(by decide), batch11[15]'(by decide), batch11[63]'(by decide), batch12[11]'(by decide), batch12[12]'(by decide)
]
  ears := #[]
  accepted := localKeys442.contains
  exactCore := true

private def localIndex442 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298447, 3, [5, 8, 9], 33⟩,
  ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901565264663, 2, [0, 3, 6, 8, 9], 30⟩, ⟨17901565266447, 3, [4, 6, 8, 9], 44⟩, ⟨17901565268495, 3, [4, 6, 8, 9], 35⟩, ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩,
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902098072079, 3, [5, 6, 7, 9], 39⟩, ⟨17902098072087, 3, [0, 8, 9], 37⟩
]

private theorem localIndexSound442 : checkSeedIndex localPlan442 localIndex442 = true :=
  index_of_summary_map localPlan442 (by decide +kernel)

private def localTags442 : Array Nat :=
  #[
  293361469511667944916637350015049894666948836806295562, 383128361311945680407070086192228157938227582298095620, 383128361289644254643805621173765511762035469441695790, 670475569723400490804650583379865457582416183230857262,
  772251710815178197337663155838880193304636748730662920, 766258092423461110639108095442289004961124843704811523, 287354697493708091557863057262621877866013679182675971, 4405930526062884749282794308122011929545329925845549060,
  394330326088218548089549493184572880579845649410122780695, 394138764145610311982254375604523651419968236196573941762, 392420652051733480768267179476696286508849024115444748289, 4405930526064278907459643463267651526543809365844295751,
  287354606081592754635034386547123446739757303614083086, 383128269901184327037474499210810157236584674981969924, 4405930526062884749282794308122010821614785579515707438, 393564078317785603660370320384034263654940713382481104909,
  393564078317785603660369995469354374476052938285568430100, 393282673485962356596579158661055051917341581222648942602, 4405930526064278226848178949663911151137820035344891975, 392318925690832068984211426441507421353194208736494161920,
  383128269899824558709964293077650411169472507676135430, 393564078317785603660369995464395285427506431105878523950, 392516425715529412167399985147471434844794909257334198276, 392420644744225294113752588453327616104989137462785998851,
  6892969897974602610616828166147
]

private theorem localCoverage442 :
    indexedCliqueCoverage localPlan442 localIndex442 17902102266375 34976862994431 localTags442 = true := by decide +kernel

theorem localCovered442 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902102266375 x) (upper : packedSubset x 34976862994431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan442 localIndex442 localIndexSound442
    localCoverage442 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows442 kept (equal rfl ▸ correct) noClique

private def localKeys443 : List Nat := []

private def localRows443 : List LiftReceipt := []

private theorem alignedRows443 :
    localRows443.map (fun row => row.record.core) = localKeys443 := by rfl

private def localPlan443 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide),
  batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide),
  batch4[27]'(by decide), batch4[57]'(by decide), batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide),
  batch5[0]'(by decide), batch5[44]'(by decide), batch5[48]'(by decide), batch5[52]'(by decide), batch5[53]'(by decide), batch5[56]'(by decide),
  batch10[12]'(by decide), batch10[22]'(by decide), batch11[6]'(by decide), batch11[61]'(by decide), batch11[63]'(by decide), batch12[10]'(by decide),
  batch12[16]'(by decide), batch43[59]'(by decide), batch46[37]'(by decide), batch49[29]'(by decide)
]
  ears := #[]
  accepted := localKeys443.contains
  exactCore := true

private def localIndex443 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩,
  ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩,
  ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩,
  ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901565264439, 3, [1, 6, 8, 9], 32⟩, ⟨17901565264663, 2, [0, 3, 6, 8, 9], 30⟩, ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩, ⟨17901565272599, 3, [0, 3, 4, 8], 31⟩, ⟨17901565526551, 3, [4, 8, 9], 30⟩,
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095910423, 3, [2, 3, 4, 9], 34⟩, ⟨17902097941079, 2, [0, 3, 5, 6], 30⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902098006543, 3, [5, 6, 7, 9], 43⟩,
  ⟨17902098465303, 2, [0, 2, 5, 6, 9], 26⟩, ⟨17901561137687, 3, [0, 3, 8, 9], 33⟩, ⟨17901577912855, 3, [0, 5, 6, 8], 30⟩, ⟨17902102200855, 3, [0, 5, 6, 8], 26⟩
]

private theorem localIndexSound443 : checkSeedIndex localPlan443 localIndex443 = true :=
  index_of_summary_map localPlan443 (by decide +kernel)

private def localTags443 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4405930526064285713117689097806554338475409471134236691, 394234545116914430057200900184876836739032628480736956436, 392318925690832068984247774024852252917616336487865323534,
  287354606081560066618430215147394609501316568708550669, 383128269901189091068495845227321058913831307998789636, 383128269899792572177859507001592223178516414032314414, 4405930526062884770581920065057660443699462021551685678,
  393953166592120654928363463146804838696475937075026792451, 293338085596974376462599206765480584522464364048154627, 293336623515517670397884801400643635282938225482399748, 574789685897709352544146078474621399380504818385551364,
  392995340802561463751957720854737729917868779202884927495, 4405930526062884749282801918970194535530414357436629000, 392510487633440305070248956248271288491352467081171111938, 393857378313308350220201475439183780791084667342267224069,
  293349777543170788090352966819535307538125517039599619, 293348315506315572422699807737769647276698842530971652, 574789686076122800344463324253103339805307009147731972, 393282660332447620618453219504902675142544156814538702855,
  676466354783140698996205624163667946335156124256501768, 392606268604744423123896036024830289780839963090114248712, 293341008555647547871374367851999021522618738274537481, 383128361200443315543884654238403420072008084007813124,
  383128361178134743850914849512208043030467296081739822, 1604894618049354661934
]

private theorem localCoverage443 :
    indexedCliqueCoverage localPlan443 localIndex443 17902102200839 34976862928895 localTags443 = true := by decide +kernel

theorem localCovered443 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902102200839 x) (upper : packedSubset x 34976862928895)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan443 localIndex443 localIndexSound443
    localCoverage443 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows443 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys444 : List Nat := []

private def localRows444 : List LiftReceipt := []

private theorem alignedRows444 :
    localRows444.map (fun row => row.record.core) = localKeys444 := by rfl

private def localPlan444 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[57]'(by decide),
  batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch5[0]'(by decide), batch5[9]'(by decide),
  batch5[48]'(by decide), batch5[52]'(by decide), batch10[12]'(by decide), batch11[14]'(by decide), batch11[63]'(by decide), batch12[10]'(by decide),
  batch12[12]'(by decide)
]
  ears := #[]
  accepted := localKeys444.contains
  exactCore := true

private def localIndex444 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩,
  ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17901565264663, 2, [0, 3, 6, 8, 9], 30⟩, ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902098006543, 3, [5, 6, 7, 9], 43⟩,
  ⟨17902098072087, 3, [0, 8, 9], 37⟩
]

private theorem localIndexSound444 : checkSeedIndex localPlan444 localIndex444 = true :=
  index_of_summary_map localPlan444 (by decide +kernel)

private def localTags444 : Array Nat :=
  #[
  293362931035606021018086176841418329222616854244818954, 383128361334246765887967630272227339585764867728867332, 383128361311945680407070086192228156783898694484361262, 670475569723400831097402098035398576214084611951558702,
  772253172406018509034703852089855819571737998106230792, 766258092468063962165637025479214331898902391162142723, 287354697516007135344559075711840297711524530627018755, 4405930526062884749282794308122011929545892862914068484,
  394426107059522666143196890111459098149893291902589931544, 392414706662136187016601235198983180439642974866479714309, 392707970120118000303859760081648439823170630405591339012, 393665803217185378134780418227626497696585148048604528711,
  293346854361490164696271574317584091897129690730856451, 293345392859852833793353370632675707072470360513183748, 574789686031518927970833631400787659637195313804869636, 393186877899641865233902904532791576662201013740751028231,
  676464893259202622894756797336090567513129403933720584, 392510487633440305070248639335632186512597433192093515784, 293339546853303510181680555893344840785763828788170760, 383128361178139848086418663589159994802218789084463108,
  383128361155833658370017305432208861383211498512515118, 2767039494688761446446
]

private theorem localCoverage444 :
    indexedCliqueCoverage localPlan444 localIndex444 17902102331911 34976863059967 localTags444 = true := by decide +kernel

theorem localCovered444 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902102331911 x) (upper : packedSubset x 34976863059967)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan444 localIndex444 localIndexSound444
    localCoverage444 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows444 kept (equal rfl ▸ correct) noClique

private def localKeys445 : List Nat := []

private def localRows445 : List LiftReceipt := []

private theorem alignedRows445 :
    localRows445.map (fun row => row.record.core) = localKeys445 := by rfl

private def localPlan445 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide),
  batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[49]'(by decide),
  batch5[52]'(by decide), batch11[60]'(by decide), batch12[9]'(by decide), batch12[23]'(by decide), batch49[28]'(by decide)
]
  ears := #[]
  accepted := localKeys445.contains
  exactCore := true

private def localIndex445 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩,
  ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901565266447, 3, [4, 6, 8, 9], 44⟩,
  ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩, ⟨17902097941071, 3, [1, 6, 7, 9], 35⟩, ⟨17902097973783, 3, [6, 7, 9], 33⟩, ⟨17902100039183, 3, [2, 6, 9], 33⟩, ⟨17902102168079, 3, [1, 5, 6, 8], 33⟩
]

private theorem localIndexSound445 : checkSeedIndex localPlan445 localIndex445 = true :=
  index_of_summary_map localPlan445 (by decide +kernel)

private def localTags445 : Array Nat :=
  #[
  293361469444765709321045480590442739849003752288354314, 383128361311942617865767797746056987567042171360903172, 383128361490347898889278941001415805844403832786518062, 670475569723400831045479129450050299928779657249947694,
  772253172316815528240581359523712928034400478372757512, 766258092423461110639108095442289004959717468821258243, 287354697560610327153454926687229143364423205957926915, 4405930526062884749282794308122011929545329925845549060,
  393468297346481485606722922981800831664060108653894635540, 393276735403873249499427805401751602504182695440345665538, 392420640359720382121043833847217624704797890573146198017, 4405930526064278907464835760126186354172339862173515847,
  287354606081592754635034465775285961004094897158033422, 383128269901184327037474499210810157236584674981969924, 4405930526062884749282794308122010821614785579515707438, 393468297346481485606722923774065531845228879780888514575,
  393276735403873249499427805401762482578304810070984298507, 393378450072761562657517800739201074869927537337511907347, 4405930526064278226848178949663911151137820035344891975, 392318925690832068984211426441507421353194208736494161920,
  383128269899824558709964293077650411169472507676135430, 393755640260393839767664788842789074075458773496151474222, 392516428638532686829205821554841100277360948569199284228, 392420640359720382121043833842273117956140078494988369923,
  6892969897974602610616828166147
]

private theorem localCoverage445 :
    indexedCliqueCoverage localPlan445 localIndex445 17902102168071 34976862896127 localTags445 = true := by decide +kernel

theorem localCovered445 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902102168071 x) (upper : packedSubset x 34976862896127)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan445 localIndex445 localIndexSound445
    localCoverage445 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows445 kept (equal rfl ▸ correct) noClique

private def localKeys446 : List Nat := []

private def localRows446 : List LiftReceipt := []

private theorem alignedRows446 :
    localRows446.map (fun row => row.record.core) = localKeys446 := by rfl

private def localPlan446 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide),
  batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[4]'(by decide), batch5[49]'(by decide), batch5[52]'(by decide),
  batch10[51]'(by decide), batch10[52]'(by decide), batch12[9]'(by decide), batch12[11]'(by decide)
]
  ears := #[]
  accepted := localKeys446.contains
  exactCore := true

private def localIndex446 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩,
  ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901565266447, 3, [4, 6, 8, 9], 44⟩, ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩,
  ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902097973783, 3, [6, 7, 9], 33⟩, ⟨17902098072079, 3, [5, 6, 7, 9], 39⟩
]

private theorem localIndexSound446 : checkSeedIndex localPlan446 localIndex446 = true :=
  index_of_summary_map localPlan446 (by decide +kernel)

private def localTags446 : Array Nat :=
  #[
  293360007943128378418127276905610023565984096355811338, 383128361267340446903972709586058624271967626269163524, 383128361401144237530422606558346006004595514636238894, 670475569723400150470360693856053717922503792465018926,
  772250249268939376037683705868558188837091111436746760, 766258092423460430074374253565362078211909980168388611, 287354697516008836756393680404157669925638335526862851, 4405930526062884749282794308122011929545329925845549060,
  394138764145610311982254699806176674080254077761500483604, 393085173461265013392133012023357813819336864902653612034, 392420637436717107459237997439847959235338363113862008833, 4405930526064278226894909621390724599794594502307872839,
  287354606081592754635034386547123446739757303614083084, 383128269901184327037474499210810157236584674981969924, 4405930526062884749282794308122010821614785579515707438, 393564078317785603660370320304806101140676375788937089037,
  393085173461265013392133012023368693930352467680711348233, 394048913948887114371243741156207251853555467133252734991, 293335162259188536678803452272703818846111414969761863, 383128361111236251361359110410698986484999539678642180,
  383128361088933804750993882576845950187518423486955566, 2748592750602166992942
]

private theorem localCoverage446 :
    indexedCliqueCoverage localPlan446 localIndex446 17902102299143 34976863027199 localTags446 = true := by decide +kernel

theorem localCovered446 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902102299143 x) (upper : packedSubset x 34976863027199)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan446 localIndex446 localIndexSound446
    localCoverage446 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows446 kept (equal rfl ▸ correct) noClique

private def localKeys447 : List Nat := []

private def localRows447 : List LiftReceipt := []

private theorem alignedRows447 :
    localRows447.map (fun row => row.record.core) = localKeys447 := by rfl

private def localPlan447 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys447.contains
  exactCore := true

private def localIndex447 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound447 : checkSeedIndex localPlan447 localIndex447 = true :=
  index_of_summary_map localPlan447 (by decide +kernel)

private def localTags447 : Array Nat :=
  #[
  243
]

private theorem localCoverage447 :
    indexedCliqueCoverage localPlan447 localIndex447 17902102233607 34976863092735 localTags447 = true := by decide +kernel

theorem localCovered447 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902102233607 x) (upper : packedSubset x 34976863092735)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan447 localIndex447 localIndexSound447
    localCoverage447 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows447 kept (equal rfl ▸ correct) noClique

private def localKeys448 : List Nat := []

private def localRows448 : List LiftReceipt := []

private theorem alignedRows448 :
    localRows448.map (fun row => row.record.core) = localKeys448 := by rfl

private def localPlan448 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys448.contains
  exactCore := true

private def localIndex448 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound448 : checkSeedIndex localPlan448 localIndex448 = true :=
  index_of_summary_map localPlan448 (by decide +kernel)

private def localTags448 : Array Nat :=
  #[
  183
]

private theorem localCoverage448 :
    indexedCliqueCoverage localPlan448 localIndex448 17902110523911 34976871481343 localTags448 = true := by decide +kernel

theorem localCovered448 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902110523911 x) (upper : packedSubset x 34976871481343)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan448 localIndex448 localIndexSound448
    localCoverage448 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows448 kept (equal rfl ▸ correct) noClique

private def localKeys449 : List Nat := [17903169585687, 17903169585719, 17903169847831, 17903170109975, 17903186362903, 17903203140119, 17903203402263, 17905317069335, 17905317331479, 17905350885911, 17907464552983, 17907464553015, 17909612036631, 17911759520279, 17911793074711, 17911793336855, 17913907003927, 17913907266071, 17913940558359, 17913940820503, 17920349454871, 17920349979159, 17922496938519, 17928939389463, 17931086873111]

private def localRows449 : List LiftReceipt := [liftRows159[3]'(by decide), liftRows159[26]'(by decide), liftRows159[19]'(by decide), liftRows159[17]'(by decide), liftRows159[16]'(by decide), liftRows159[13]'(by decide), liftRows159[22]'(by decide), liftRows159[8]'(by decide), liftRows159[20]'(by decide), liftRows159[24]'(by decide), liftRows159[7]'(by decide), liftRows159[27]'(by decide), liftRows159[12]'(by decide), liftRows159[5]'(by decide), liftRows159[14]'(by decide), liftRows159[23]'(by decide), liftRows159[10]'(by decide), liftRows159[21]'(by decide), liftRows159[15]'(by decide), liftRows159[25]'(by decide), liftRows159[4]'(by decide), liftRows159[18]'(by decide), liftRows159[9]'(by decide), liftRows159[6]'(by decide), liftRows159[11]'(by decide)]

private theorem alignedRows449 :
    localRows449.map (fun row => row.record.core) = localKeys449 := by rfl

private def localPlan449 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[26]'(by decide),
  batch1[31]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide), batch10[41]'(by decide), batch11[27]'(by decide), batch11[41]'(by decide),
  batch12[50]'(by decide), batch12[61]'(by decide), batch13[4]'(by decide), batch13[9]'(by decide), batch13[27]'(by decide), batch13[28]'(by decide),
  batch13[34]'(by decide), batch13[37]'(by decide), batch13[38]'(by decide), batch14[22]'(by decide), batch15[7]'(by decide), batch15[15]'(by decide),
  batch18[23]'(by decide), batch18[43]'(by decide), batch19[1]'(by decide), batch19[7]'(by decide), batch19[8]'(by decide), batch19[13]'(by decide),
  batch20[20]'(by decide), batch20[44]'(by decide), batch20[56]'(by decide), batch21[22]'(by decide), batch22[5]'(by decide), batch22[10]'(by decide),
  batch22[25]'(by decide), batch22[30]'(by decide), batch28[58]'(by decide), batch29[0]'(by decide), batch29[2]'(by decide), batch29[9]'(by decide),
  batch29[13]'(by decide), batch29[14]'(by decide), batch29[18]'(by decide), batch29[20]'(by decide), batch31[39]'(by decide), batch31[51]'(by decide),
  batch31[58]'(by decide), batch31[60]'(by decide), batch32[8]'(by decide), batch32[9]'(by decide), batch32[14]'(by decide), batch32[17]'(by decide),
  batch33[56]'(by decide), batch34[24]'(by decide), batch34[35]'(by decide), batch34[41]'(by decide), batch34[43]'(by decide), batch34[60]'(by decide),
  batch34[62]'(by decide), batch37[24]'(by decide), batch37[28]'(by decide), batch37[30]'(by decide), batch37[56]'(by decide), batch38[2]'(by decide),
  batch39[43]'(by decide), batch39[51]'(by decide), batch39[52]'(by decide), batch39[55]'(by decide), batch39[56]'(by decide), batch39[62]'(by decide),
  batch55[41]'(by decide), batch55[43]'(by decide), batch56[3]'(by decide), batch56[13]'(by decide), batch56[18]'(by decide), batch57[27]'(by decide),
  batch57[38]'(by decide), batch58[19]'(by decide), batch58[20]'(by decide), batch58[22]'(by decide), batch58[23]'(by decide), batch58[24]'(by decide),
  batch59[36]'(by decide), batch61[38]'(by decide), batch61[40]'(by decide), batch61[42]'(by decide), batch63[31]'(by decide), batch63[34]'(by decide),
  batch63[36]'(by decide), batch82[13]'(by decide), batch82[24]'(by decide), batch82[27]'(by decide), batch82[28]'(by decide), batch93[36]'(by decide)
]
  ears := #[]
  accepted := localKeys449.contains
  exactCore := true

private def localIndex449 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22300679225879, 3, [5, 7, 8, 9], 15⟩,
  ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17902095852087, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096368183, 3, [0, 1, 3, 9], 31⟩,
  ⟨17902112621111, 3, [1, 6, 9], 21⟩, ⟨17902112629271, 3, [0, 4, 6, 9], 40⟩, ⟨17902113145367, 3, [0, 5, 9], 28⟩, ⟨17902129398327, 3, [0, 1, 3, 9], 39⟩, ⟨17902146175511, 3, [0, 3, 6, 9], 26⟩, ⟨17902162952759, 3, [0, 6, 9], 24⟩,
  ⟨17902163477015, 3, [0, 3, 6], 24⟩, ⟨17902179729943, 3, [0, 6, 9], 24⟩, ⟨17902196507159, 3, [0, 3, 6], 24⟩, ⟨17902633247255, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17903169593879, 3, [0, 3, 4, 9], 17⟩, ⟨17903236694551, 3, [0, 6, 7, 9], 17⟩,
  ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17905887756823, 3, [5, 7, 8, 9], 39⟩, ⟨17906391073303, 3, [0, 5, 7, 9], 33⟩, ⟨17906424365591, 3, [0, 3, 5, 9], 27⟩, ⟨17906457920023, 3, [0, 6, 9], 24⟩, ⟨17906944459287, 3, [0, 5, 6], 23⟩,
  ⟨17910165684791, 3, [0, 1, 6, 9], 29⟩, ⟨17910685778487, 3, [0, 1, 3, 9], 23⟩, ⟨17910702555671, 3, [0, 4, 9], 26⟩, ⟨17914980745751, 3, [0, 3, 7, 9], 27⟩, ⟨17919275713079, 3, [0, 1, 3, 9], 23⟩, ⟨17919292490263, 2, [0, 5, 6, 7, 9], 19⟩,
  ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩, ⟨17927329038871, 3, [0, 1, 5, 7], 25⟩, ⟨18451851657783, 3, [2, 7, 9], 21⟩, ⟨18451852182039, 3, [2, 5, 7], 19⟩, ⟨18451918766615, 3, [0, 6, 8], 21⟩, ⟨18452388536855, 2, [0, 1, 7, 8, 9], 18⟩,
  ⟨18452388790807, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452389052951, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452422083095, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452925399575, 3, [2, 7, 9], 21⟩, ⟨19001607471671, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19001607733783, 3, [3, 5, 7], 19⟩,
  ⟨19001624248855, 2, [0, 2, 6, 8, 9], 17⟩, ⟨19001674580503, 3, [0, 3, 6], 24⟩, ⟨19002144604695, 2, [0, 2, 5, 7, 9], 17⟩, ⟨19002144866839, 3, [3, 5, 7, 9], 21⟩, ⟨19002177896983, 3, [3, 5, 8, 9], 27⟩, ⟨19002681213463, 3, [0, 3, 7, 9], 35⟩,
  ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119099447, 2, [0, 1, 3, 6, 9], 16⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨20101135876631, 3, [2, 6, 9], 17⟩, ⟨20101672747543, 3, [7, 8, 9], 23⟩,
  ⟨20102192841239, 3, [3, 6, 9], 19⟩, ⟨22300142354999, 2, [0, 1, 3, 7, 9], 15⟩, ⟨22300142879255, 3, [0, 3, 5, 7], 33⟩, ⟨22300159132183, 3, [4, 5, 8], 18⟩, ⟨22304437322263, 3, [0, 3, 5, 7], 37⟩, ⟨22318932836887, 3, [0, 1, 5, 7], 21⟩,
  ⟨26698188866103, 3, [7, 8, 9], 28⟩, ⟨26698189128215, 2, [0, 2, 5, 8, 9], 14⟩, ⟨26698189390359, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698205643287, 3, [0, 8, 9], 17⟩, ⟨26698222420503, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26699262607895, 2, [0, 6, 7, 8, 9], 14⟩,
  ⟨17903169856023, 3, [0, 4, 9], 33⟩, ⟨17903170372119, 3, [0, 5, 7, 9], 35⟩, ⟨17903186625047, 3, [4, 8, 9], 26⟩, ⟨17903203664407, 3, [5, 7, 8, 9], 25⟩, ⟨17903236702743, 3, [0, 6, 7, 9], 22⟩, ⟨17904260104759, 3, [1, 6, 7, 9], 37⟩,
  ⟨17904310444567, 3, [0, 6, 7, 9], 31⟩, ⟨17905317077527, 3, [0, 3, 4, 9], 26⟩, ⟨17905317593623, 3, [3, 4, 5, 9], 25⟩, ⟨17905333846551, 3, [6, 7, 9], 15⟩, ⟨17905350623767, 3, [0, 5, 9], 15⟩, ⟨17905384178199, 3, [6, 7, 9], 24⟩,
  ⟨17907465077271, 3, [3, 5, 7, 9], 27⟩, ⟨17911759528471, 3, [4, 6, 7, 9], 22⟩, ⟨17911759782423, 3, [0, 7, 9], 15⟩, ⟨17911826629143, 3, [0, 6, 7, 9], 22⟩, ⟨17920349463063, 3, [0, 4, 7, 9], 22⟩, ⟨17920349717015, 3, [0, 5, 7, 9], 27⟩,
  ⟨17920416563735, 3, [0, 6, 7, 9], 22⟩, ⟨22300176171543, 3, [3, 5, 9], 23⟩, ⟨22300679488023, 3, [5, 7, 8, 9], 19⟩, ⟨22300712780311, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22301216096791, 3, [5, 7, 8, 9], 29⟩, ⟨17903253471767, 3, [0, 6, 9], 33⟩
]

private theorem localIndexSound449 : checkSeedIndex localPlan449 localIndex449 = true :=
  index_of_summary_map localPlan449 (by decide +kernel)

private def localTags449 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 396635066033329438634793634330861693367493805521139859490, 3262605195147407156972301707143479051041990951213465639, 3741510051667997425209280161753712272269578533626970151,
  3256601346242843464042971272111316383267341578111877160, 395773025599423191003848160059657972963618027743799148583, 401328264845019125803053395854638610934479825327670431777, 398071798139705237643490419338118431915236351838510190652,
  398071840523252720239675047244978580687443904221122727989, 397401324034385348425175991932799470197152526480607875125, 398071796678203600312587501134433599198953314542877216813, 397018145981705541436709433248972668362835330732678516789,
  3831295851486814617343983044943419194438430369615843368, 3735507663350737447460273619867703099350966376914878505, 394910936935918288524909508676826028410818053300346748968, 397592934205231898346992895992101843551783329223720108064,
  401232483873715007749405999165441716610503671600435171380, 3256601254607680139049144347917380107430974750100557884, 395677244628007568543638189028164014178289800180992049191, 392899648982790333578719670692081851449391548906210136096,
  2490341791984619814629411259630397985215391746947223615, 398263364376388862602317630428797620976789565751120887839, 398071793756582971853090563361839148299291491258313412662, 2490341791983227038875646018685319779603906180334424115,
  401136792054010766880836612901019617979791681949282598943, 393091218232906756340529055088899803679927691314585342009, 3927078284404074068174510355509744939923572736686362716, 3831295851488227491051335473781217047074950705385766954,
  392420663834891131790702047330992811002746589606971047977, 398736252230579358222158687514733286963066812807864320026, 4501768496800599000376152045404252464992774112696275035, 3831295851486814617344307093053265568378872520672743432,
  3735507663350736766885155342727612513642515732047200297, 394719374993265450246663304645532986026299585129095954472, 3256601254607680139049144342970379946981252932825649153, 399598259049525658207147077867111751110610133271020306471,
  2490341791983227017628437842926351718422706135761817628, 398167580482081469886864397332231061220247355244119326751, 4118643150060188369397556847851287444447818941408874552, 2400532607557091915859722770319638627955111551643549743,
  393282670653613035950722806979693271016250365005239615514, 4105
]

private theorem localCoverage449 :
    indexedCliqueCoverage localPlan449 localIndex449 17903169585671 34977930306103 localTags449 = true := by decide +kernel

theorem localCovered449 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169585671 x) (upper : packedSubset x 34977930306103)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan449 localIndex449 localIndexSound449
    localCoverage449 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows449 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys450 : List Nat := [17903169585679, 17903169585711, 17905317069327, 17905317069359, 17907464552975]

private def localRows450 : List LiftReceipt := [liftRows159[28]'(by decide), liftRows159[31]'(by decide), liftRows159[30]'(by decide), liftRows160[0]'(by decide), liftRows159[29]'(by decide)]

private theorem alignedRows450 :
    localRows450.map (fun row => row.record.core) = localKeys450 := by rfl

private def localPlan450 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[43]'(by decide), batch0[45]'(by decide), batch1[1]'(by decide), batch1[13]'(by decide), batch1[22]'(by decide),
  batch1[30]'(by decide), batch11[26]'(by decide), batch11[40]'(by decide), batch13[8]'(by decide), batch13[26]'(by decide), batch14[63]'(by decide),
  batch15[10]'(by decide), batch15[13]'(by decide), batch15[14]'(by decide), batch20[43]'(by decide), batch20[55]'(by decide), batch21[0]'(by decide),
  batch21[8]'(by decide), batch21[21]'(by decide), batch31[57]'(by decide), batch32[16]'(by decide), batch37[23]'(by decide), batch56[0]'(by decide),
  batch56[4]'(by decide), batch58[21]'(by decide), batch59[6]'(by decide), batch59[31]'(by decide), batch59[50]'(by decide), batch63[28]'(by decide),
  batch63[35]'(by decide), batch63[58]'(by decide), batch64[7]'(by decide)
]
  ears := #[]
  accepted := localKeys450.contains
  exactCore := true

private def localIndex450 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902096368143, 3, [1, 2, 7, 9], 25⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨17919275713039, 3, [1, 2, 7, 9], 19⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩,
  ⟨26698188866063, 3, [2, 9], 19⟩, ⟨17902096106031, 3, [1, 4, 7, 9], 39⟩, ⟨17902096368175, 2, [1, 3, 4, 5, 9], 26⟩, ⟨17902129398319, 3, [1, 6, 7, 9], 39⟩, ⟨17902146175503, 2, [1, 5, 6, 9], 24⟩, ⟨17903169585695, 3, [0, 1, 9], 35⟩,
  ⟨17903169847823, 3, [1, 2, 7, 9], 29⟩, ⟨17903186362895, 3, [0, 6, 9], 17⟩, ⟨17903203140111, 3, [1, 2, 7, 9], 25⟩, ⟨17910685778479, 3, [1, 4, 7, 9], 39⟩, ⟨17910702555663, 2, [1, 4, 6, 7, 9], 20⟩, ⟨17911759520271, 3, [1, 2, 7, 9], 19⟩,
  ⟨17912833262095, 3, [1, 2, 7, 9], 30⟩, ⟨17914980745743, 3, [1, 7, 9], 21⟩, ⟨19001624248847, 2, [2, 6, 7, 9], 17⟩, ⟨19002681213455, 2, [1, 2, 3, 7, 9], 17⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨17903186362927, 3, [0, 6, 7, 9], 37⟩,
  ⟨17902113145359, 2, [1, 5, 7, 9], 26⟩, ⟨17905333846543, 3, [0, 6, 7, 9], 33⟩, ⟨17906407588367, 3, [5, 6, 9], 25⟩, ⟨17907464553007, 3, [0, 3, 7, 9], 31⟩, ⟨17909612036623, 3, [0, 3, 7, 9], 25⟩, ⟨17919275713071, 3, [1, 2, 7, 9], 39⟩,
  ⟨17919829361167, 2, [0, 1, 5, 6, 7], 20⟩, ⟨17921423196687, 3, [1, 2, 7, 9], 31⟩, ⟨17923570680335, 3, [1, 3, 7, 9], 41⟩
]

private theorem localIndexSound450 : checkSeedIndex localPlan450 localIndex450 = true :=
  index_of_summary_map localPlan450 (by decide +kernel)

private def localTags450 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 392612193624106522104363185825651060159809797656247009319, 4118643150060188369397556847851286946376985639079968802, 3735507572652208844901570469347046901086434847430672431,
  394048947653833393619507510030661968993321555192812470312, 393564069549556316305784242003530063585008929152067309596, 393474251595428928970005263098883679903453245271315845140, 3735507572652208823695905100241729135252973076922306560,
  393761601816917764796759483555701620588827002295537958952, 394432034911122625940440834232462219608195499277844221979, 392324855094409176373563956674021307206954001414437015557, 4107
]

private theorem localCoverage450 :
    indexedCliqueCoverage localPlan450 localIndex450 17903169585679 34977930306111 localTags450 = true := by decide +kernel

theorem localCovered450 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169585679 x) (upper : packedSubset x 34977930306111)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan450 localIndex450 localIndexSound450
    localCoverage450 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows450 kept (equal rfl ▸ correct) noClique

private def localKeys451 : List Nat := [17903169585943, 17903169848087, 17903170110231, 17903203140375, 17903203402519, 17905317069591, 17905317331735, 17905350624023, 17905350886167, 17911759520535, 17911759782679, 17911793074967, 17911793337111, 17913907004183, 17913907266327, 17913940558615, 17913940820759, 17920349455127, 17920349979415]

private def localRows451 : List LiftReceipt := [liftRows160[1]'(by decide), liftRows160[12]'(by decide), liftRows160[10]'(by decide), liftRows160[6]'(by decide), liftRows160[16]'(by decide), liftRows160[4]'(by decide), liftRows160[14]'(by decide), liftRows160[8]'(by decide), liftRows160[18]'(by decide), liftRows160[3]'(by decide), liftRows160[13]'(by decide), liftRows160[7]'(by decide), liftRows160[17]'(by decide), liftRows160[5]'(by decide), liftRows160[15]'(by decide), liftRows160[9]'(by decide), liftRows160[19]'(by decide), liftRows160[2]'(by decide), liftRows160[11]'(by decide)]

private theorem alignedRows451 :
    localRows451.map (fun row => row.record.core) = localKeys451 := by rfl

private def localPlan451 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch7[26]'(by decide),
  batch10[13]'(by decide), batch10[15]'(by decide), batch10[43]'(by decide), batch12[54]'(by decide), batch14[61]'(by decide), batch15[2]'(by decide),
  batch16[4]'(by decide), batch17[58]'(by decide), batch18[2]'(by decide), batch18[38]'(by decide), batch19[16]'(by decide), batch21[44]'(by decide),
  batch22[15]'(by decide), batch29[6]'(by decide), batch29[13]'(by decide), batch29[14]'(by decide), batch29[18]'(by decide), batch29[20]'(by decide),
  batch29[58]'(by decide), batch30[46]'(by decide), batch32[2]'(by decide), batch33[51]'(by decide), batch34[24]'(by decide), batch34[37]'(by decide),
  batch34[41]'(by decide), batch34[62]'(by decide), batch35[3]'(by decide), batch37[28]'(by decide), batch37[63]'(by decide), batch39[8]'(by decide),
  batch39[45]'(by decide), batch49[7]'(by decide), batch56[16]'(by decide), batch59[33]'(by decide), batch64[28]'(by decide), batch81[60]'(by decide),
  batch82[13]'(by decide), batch82[15]'(by decide), batch93[33]'(by decide)
]
  ears := #[]
  accepted := localKeys451.contains
  exactCore := true

private def localIndex451 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩,
  ⟨17902095844127, 3, [1, 4, 5, 9], 42⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095852311, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩, ⟨17902700347927, 2, [5, 6, 7, 8, 9], 23⟩, ⟨17903169585935, 3, [1, 3, 7, 9], 35⟩,
  ⟨17903706981143, 3, [0, 5, 7, 9], 25⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17908001424151, 3, [0, 3, 7, 9], 33⟩, ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩,
  ⟨17920886326039, 3, [0, 7, 9], 17⟩, ⟨18452388528919, 3, [0, 7, 9], 19⟩, ⟨18452388790807, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452389052951, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452422083095, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452925399575, 3, [2, 7, 9], 21⟩,
  ⟨18460978463255, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩, ⟨20100582490903, 3, [4, 7, 8], 18⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119099671, 3, [0, 3, 6], 17⟩,
  ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨20102192841239, 3, [3, 6, 9], 19⟩, ⟨20102729712407, 2, [0, 1, 6, 7, 9], 16⟩, ⟨22300142879255, 3, [0, 3, 5, 7], 33⟩, ⟨22316785353495, 3, [0, 3, 7, 9], 19⟩, ⟨26697652257559, 3, [5, 8, 9], 16⟩,
  ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17902096630551, 3, [0, 3, 5, 9], 33⟩, ⟨17903236694807, 3, [0, 6, 9], 33⟩, ⟨17907464553239, 3, [0, 3, 7, 9], 29⟩, ⟨17927865647895, 3, [0, 7, 9], 17⟩, ⟨22299639300887, 3, [3, 5, 7], 19⟩,
  ⟨22300176171543, 3, [3, 5, 9], 23⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨17903203664407, 3, [0, 5, 7, 9], 31⟩
]

private theorem localIndexSound451 : checkSeedIndex localPlan451 localIndex451 = true :=
  index_of_summary_map localPlan451 (by decide +kernel)

private def localTags451 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394815192502132797532809150929293627344262253877659828257, 394527845203447921777421637915101720541334754184040747027, 394527845203447924839796786704074777227593245187419602978,
  3160818913303273399653921927693556094156948614125453351, 394527845203447924839791594407216242399964714691090382882, 3831295851488205032332040674427664334011984413972758567, 3927078284405464142875008683027950021311195012974379049,
  2969248201662910179756135267619690998855388192282705962, 395006774905606461002865443496997565337951874369106018336, 396443432385505830405230328298227334979129072523154952218, 4022860717232131899340382847367515349157855145372553247,
  3927078284404074089281520811725852423303264379018870827, 393186929142853094184908501973949085871669785592871977002, 4118643150060188369397556847851211903877053527262560280, 4501768496800599000376152050340296992304578369757118511,
  1825832165319419394813728713090866450910726318656131108, 4118643150060188369397556847851211903877053527262560280, 4022860717232131899340706103207826779435860055898128431, 3256601254609067831762689318222114806738597905716674603,
  393953150606479583637835764245737377450866415765589327911, 394240500828011632602753147809657725821109063584571654178, 4022860717232131899340382847367440085295868210746036241, 3927078284404074089281520653268318450507667680827211819,
  3160818912723446878531266129780874953154637646871068714, 394240500828011631922354567467253913378472824603570274338, 394815193963612123229477797039806093514285187355503628290, 5995171305493276569527609168773430418613520253980692
]

private theorem localCoverage451 :
    indexedCliqueCoverage localPlan451 localIndex451 17903169585927 34977930306367 localTags451 = true := by decide +kernel

theorem localCovered451 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169585927 x) (upper : packedSubset x 34977930306367)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan451 localIndex451 localIndexSound451
    localCoverage451 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows451 kept (equal rfl ▸ correct) noClique

private def localKeys452 : List Nat := [17903169585815, 17903169586071, 17903170110103, 17903170110359, 17920349454999, 17920349455255, 17920349979287, 17920349979543]

private def localRows452 : List LiftReceipt := [liftRows160[20]'(by decide), liftRows160[24]'(by decide), liftRows160[22]'(by decide), liftRows160[26]'(by decide), liftRows160[21]'(by decide), liftRows160[25]'(by decide), liftRows160[23]'(by decide), liftRows160[27]'(by decide)]

private theorem alignedRows452 :
    localRows452.map (fun row => row.record.core) = localKeys452 := by rfl

private def localPlan452 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[54]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide), batch3[6]'(by decide), batch3[33]'(by decide),
  batch6[50]'(by decide), batch6[60]'(by decide), batch7[25]'(by decide), batch10[9]'(by decide), batch10[15]'(by decide), batch11[29]'(by decide),
  batch12[52]'(by decide), batch14[61]'(by decide), batch15[1]'(by decide), batch15[22]'(by decide), batch16[62]'(by decide), batch17[12]'(by decide),
  batch18[2]'(by decide), batch19[8]'(by decide), batch27[30]'(by decide), batch28[2]'(by decide), batch28[59]'(by decide), batch29[5]'(by decide),
  batch32[1]'(by decide), batch34[49]'(by decide), batch37[28]'(by decide), batch37[63]'(by decide), batch38[56]'(by decide), batch39[44]'(by decide),
  batch50[21]'(by decide), batch55[17]'(by decide), batch55[23]'(by decide), batch56[9]'(by decide), batch56[15]'(by decide), batch58[63]'(by decide),
  batch59[32]'(by decide), batch61[19]'(by decide), batch61[36]'(by decide), batch82[15]'(by decide), batch82[23]'(by decide), batch93[34]'(by decide)
]
  ears := #[]
  accepted := localKeys452.contains
  exactCore := true

private def localIndex452 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559243415, 2, [3, 4, 5, 6, 7], 27⟩, ⟨17901559505559, 2, [3, 4, 5, 6, 7], 26⟩,
  ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575758471, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17902095843999, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902096106135, 3, [3, 4, 5, 7], 29⟩,
  ⟨17902112621207, 3, [0, 6, 9], 26⟩, ⟨17902700347927, 2, [5, 6, 7, 8, 9], 23⟩, ⟨17903169585807, 2, [1, 2, 3, 7, 9], 30⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903773565591, 2, [3, 4, 5, 6, 9], 22⟩, ⟨17904243327639, 3, [0, 3, 7, 9], 25⟩,
  ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17906457920023, 3, [0, 6, 9], 24⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451315311255, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451851657879, 3, [0, 3, 9], 19⟩, ⟨18452388528791, 3, [2, 9], 25⟩,
  ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩, ⟨20101655970455, 2, [3, 4, 7, 8, 9], 16⟩, ⟨22300142879255, 3, [0, 3, 5, 7], 33⟩, ⟨22316785353495, 3, [0, 3, 7, 9], 19⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩,
  ⟨17902162953111, 3, [0, 3, 9], 28⟩, ⟨17903169585847, 3, [0, 1, 3, 9], 37⟩, ⟨17903169594007, 3, [0, 3, 4, 9], 22⟩, ⟨17903203140247, 3, [0, 3, 5, 9], 27⟩, ⟨17903236694679, 3, [0, 3, 6, 9], 22⟩, ⟨17906390811543, 3, [0, 3, 5, 9], 29⟩,
  ⟨17907464553111, 3, [0, 3, 7, 9], 27⟩, ⟨17911222649751, 3, [0, 3, 7, 9], 27⟩, ⟨17911759520407, 3, [0, 3, 7, 9], 23⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨22300679226007, 3, [5, 7, 8, 9], 25⟩, ⟨17903236702871, 2, [0, 3, 4, 6, 9], 25⟩
]

private theorem localIndexSound452 : checkSeedIndex localPlan452 localIndex452 = true :=
  index_of_summary_map localPlan452 (by decide +kernel)

private def localTags452 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 394719427607033089632824784456361634189265763285357101088, 394623624713451107484330524420166656432737635757028937752, 2304747252106164823917851913601690212575411819369598999,
  4501768496800599000376152045404177440928872420400037913, 395096575321022872183557613325251377971178766140983349277, 1730059962222306325936370529077676629605069394504388634, 392995311663762463982772809497725161365543212614669565971,
  1724076483106929646393377962405264208789994808327540741, 4022860717232131899340382847367440085295850725666455571, 4118643150060188369397880262151550385559808114246484011, 392899578921767068971167950937913533072046821275126726703,
  4118643150060188369397556847851211903877053527262560280, 4501768496800599000376152050339088029589786713237749807, 392612196547377408430773979955851293019039291337585856541, 75725041284749439143938
]

private theorem localCoverage452 :
    indexedCliqueCoverage localPlan452 localIndex452 17903169585799 34977930306495 localTags452 = true := by decide +kernel

theorem localCovered452 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169585799 x) (upper : packedSubset x 34977930306495)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan452 localIndex452 localIndexSound452
    localCoverage452 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows452 kept (equal rfl ▸ correct) noClique

private def localKeys453 : List Nat := []

private def localRows453 : List LiftReceipt := []

private theorem alignedRows453 :
    localRows453.map (fun row => row.record.core) = localKeys453 := by rfl

private def localPlan453 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[36]'(by decide), batch0[40]'(by decide), batch0[45]'(by decide), batch1[1]'(by decide), batch1[13]'(by decide), batch1[22]'(by decide),
  batch10[6]'(by decide), batch10[7]'(by decide), batch10[11]'(by decide), batch10[12]'(by decide), batch10[16]'(by decide), batch11[28]'(by decide),
  batch11[42]'(by decide), batch12[51]'(by decide), batch13[10]'(by decide), batch15[0]'(by decide), batch17[10]'(by decide), batch18[57]'(by decide),
  batch20[45]'(by decide), batch31[40]'(by decide), batch37[23]'(by decide)
]
  ears := #[]
  accepted := localKeys453.contains
  exactCore := true

private def localIndex453 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095843919, 3, [1, 2, 7, 9], 15⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨17919275713039, 3, [1, 2, 7, 9], 19⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩,
  ⟨17902095843935, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095843951, 2, [1, 3, 4, 5, 9], 29⟩, ⟨17902095844047, 2, [0, 1, 3, 5, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844175, 3, [1, 3, 5, 9], 35⟩, ⟨17902096106063, 2, [1, 3, 5, 7, 9], 27⟩,
  ⟨17902096368207, 3, [0, 1, 3, 9], 29⟩, ⟨17902112621135, 2, [1, 3, 6, 9], 25⟩, ⟨17902129398351, 3, [1, 2, 7, 9], 25⟩, ⟨17903169585751, 3, [0, 3, 7, 9], 35⟩, ⟨17904243327567, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17906390811215, 3, [1, 3, 7, 9], 33⟩,
  ⟨17910685778511, 3, [1, 3, 7, 9], 23⟩, ⟨19001607471695, 2, [1, 2, 3, 7, 9], 17⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩
]

private theorem localIndexSound453 : checkSeedIndex localPlan453 localIndex453 = true :=
  index_of_summary_map localPlan453 (by decide +kernel)

private def localTags453 : Array Nat :=
  #[
  2298771080231360411963249405660172425770145962558750727, 394240464199393061441160759922194180795048130925314048025, 393570017951740365534174328516447377212262695708289863685, 392899545215305738630846743858582045389562392029602451468,
  24181347178252724638799846536462892990472
]

private theorem localCoverage453 :
    indexedCliqueCoverage localPlan453 localIndex453 17903169585735 34977930306559 localTags453 = true := by decide +kernel

theorem localCovered453 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169585735 x) (upper : packedSubset x 34977930306559)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan453 localIndex453 localIndexSound453
    localCoverage453 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows453 kept (equal rfl ▸ correct) noClique

private def localKeys454 : List Nat := [17903169589783, 17903169589911, 17905317073431, 17920349458967, 17920349459095, 17922496942615]

private def localRows454 : List LiftReceipt := [liftRows160[28]'(by decide), liftRows161[0]'(by decide), liftRows160[30]'(by decide), liftRows160[29]'(by decide), liftRows161[1]'(by decide), liftRows160[31]'(by decide)]

private theorem alignedRows454 :
    localRows454.map (fun row => row.record.core) = localKeys454 := by rfl

private def localPlan454 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[45]'(by decide), batch1[13]'(by decide), batch1[31]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide),
  batch3[2]'(by decide), batch3[28]'(by decide), batch3[30]'(by decide), batch6[50]'(by decide), batch6[57]'(by decide), batch10[6]'(by decide),
  batch10[7]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch10[33]'(by decide), batch10[34]'(by decide), batch10[35]'(by decide),
  batch10[37]'(by decide), batch10[41]'(by decide), batch10[43]'(by decide), batch11[27]'(by decide), batch11[28]'(by decide), batch11[35]'(by decide),
  batch11[42]'(by decide), batch11[48]'(by decide), batch11[49]'(by decide), batch12[51]'(by decide), batch12[54]'(by decide), batch12[59]'(by decide),
  batch12[60]'(by decide), batch13[17]'(by decide), batch14[63]'(by decide), batch15[0]'(by decide), batch15[6]'(by decide), batch15[10]'(by decide),
  batch15[22]'(by decide), batch17[12]'(by decide), batch17[18]'(by decide), batch17[42]'(by decide), batch17[43]'(by decide), batch18[59]'(by decide),
  batch18[60]'(by decide), batch27[30]'(by decide), batch28[60]'(by decide), batch29[5]'(by decide), batch29[8]'(by decide), batch31[46]'(by decide),
  batch32[1]'(by decide), batch32[2]'(by decide), batch32[17]'(by decide), batch34[49]'(by decide), batch34[62]'(by decide), batch38[2]'(by decide),
  batch39[44]'(by decide), batch39[47]'(by decide), batch47[0]'(by decide), batch47[41]'(by decide), batch48[31]'(by decide), batch48[32]'(by decide),
  batch50[9]'(by decide), batch50[10]'(by decide), batch51[40]'(by decide), batch55[20]'(by decide), batch55[21]'(by decide), batch55[25]'(by decide),
  batch56[11]'(by decide), batch56[16]'(by decide), batch56[17]'(by decide), batch61[19]'(by decide), batch61[21]'(by decide), batch61[36]'(by decide),
  batch61[37]'(by decide), batch61[59]'(by decide), batch62[6]'(by decide), batch62[53]'(by decide), batch63[30]'(by decide), batch64[30]'(by decide),
  batch82[15]'(by decide), batch82[18]'(by decide)
]
  ears := #[]
  accepted := localKeys454.contains
  exactCore := true

private def localIndex454 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17902095843935, 2, [0, 1, 4, 5, 9], 30⟩,
  ⟨17902095843951, 2, [1, 3, 4, 5, 9], 29⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095847983, 3, [1, 6, 7, 9], 35⟩, ⟨17902095847991, 3, [0, 3, 4, 9], 27⟩, ⟨17902095848015, 3, [1, 3, 7, 9], 25⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095852087, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902095852311, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096106063, 2, [1, 3, 5, 7, 9], 27⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩,
  ⟨17902096368207, 3, [0, 1, 3, 9], 29⟩, ⟨17902096372239, 2, [1, 5, 6, 7, 9], 26⟩, ⟨17902096372247, 3, [3, 4, 5, 9], 29⟩, ⟨17902112621135, 2, [1, 3, 6, 9], 25⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩, ⟨17902112625167, 2, [1, 4, 6, 7, 9], 25⟩,
  ⟨17902112625175, 3, [0, 3, 4, 9], 33⟩, ⟨17902129402383, 3, [1, 3, 9], 31⟩, ⟨17903169585695, 3, [0, 1, 9], 35⟩, ⟨17903169585751, 3, [0, 3, 7, 9], 35⟩, ⟨17903169589775, 3, [1, 6, 7, 9], 19⟩, ⟨17903169847823, 3, [1, 2, 7, 9], 29⟩,
  ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17904243327639, 3, [0, 3, 7, 9], 25⟩, ⟨17904243331599, 3, [1, 6, 7, 9], 30⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17906390815247, 3, [1, 7, 9], 23⟩,
  ⟨17906390815255, 3, [0, 3, 7, 9], 41⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451851661847, 3, [0, 4, 9], 19⟩, ⟨18452388528791, 3, [2, 9], 25⟩, ⟨18452388532759, 3, [0, 8, 9], 21⟩, ⟨19001607475735, 3, [0, 3, 8], 19⟩,
  ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩, ⟨19002681213463, 3, [0, 3, 7, 9], 35⟩, ⟨20101655970455, 2, [3, 4, 7, 8, 9], 16⟩, ⟨20102192841239, 3, [3, 6, 9], 19⟩, ⟨22318932836887, 3, [0, 1, 5, 7], 21⟩,
  ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩, ⟨17901592531863, 3, [0, 3, 6, 9], 29⟩, ⟨17901626086295, 3, [0, 3, 5, 6], 26⟩, ⟨17902095848119, 3, [0, 3, 4, 9], 45⟩, ⟨17902095848271, 3, [1, 6, 7, 9], 47⟩,
  ⟨17902129402519, 3, [0, 3, 6, 9], 36⟩, ⟨17902129402647, 3, [0, 3, 6, 9], 27⟩, ⟨17902632727191, 3, [0, 3, 4, 9], 40⟩, ⟨17903169590031, 3, [1, 6, 7, 9], 47⟩, ⟨17903169590039, 3, [0, 3, 9], 17⟩, ⟨17903169597975, 3, [0, 3, 4, 9], 31⟩,
  ⟨17903203144215, 3, [0, 7, 8, 9], 43⟩, ⟨17903236694807, 3, [0, 6, 9], 33⟩, ⟨17903236698647, 3, [0, 6, 7, 9], 31⟩, ⟨17911222649751, 3, [0, 3, 7, 9], 27⟩, ⟨17911222653719, 3, [0, 6, 7, 9], 24⟩, ⟨17911759520407, 3, [0, 3, 7, 9], 23⟩,
  ⟨17911759524375, 3, [0, 6, 7, 9], 19⟩, ⟨17913370137111, 3, [0, 6, 7, 9], 24⟩, ⟨17918738846615, 3, [0, 5, 6, 7], 25⟩, ⟨17919275717399, 3, [0, 5, 6, 7], 25⟩, ⟨17919275717135, 3, [1, 2, 7, 9], 31⟩, ⟨17928402522647, 3, [0, 6, 7, 9], 27⟩,
  ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨22300679229975, 3, [0, 7, 9], 19⟩
]

private theorem localIndexSound454 : checkSeedIndex localPlan454 localIndex454 = true :=
  index_of_summary_map localPlan454 (by decide +kernel)

private def localTags454 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 397586880574929941578389927244370555075352758466226618394, 399891621889037584212585437497241999173860974448277196879, 3256601254609077700262869896938614393710224360424280116,
  3741511513035827562584194410062787986170203153719885863, 396347752349137635971738562413730895521227890969595674664, 394336255491972666282821915376758401961839569215181426756, 3160818821779622307883271846162057882137265992552943635,
  395294056436496040532602151977684669656995038837581414434, 1724076483106929646393377962433069522239670974936584221, 398448900547590276819319948960178266219168832297671065619, 3927078284404074068174510355526670510150020647483281460,
  395006801213328647496278927283869259457429891275057791018, 1724076483106929646393377957452296030875054898454925338, 4022860717232131899340382847367440085295850725666455571, 4118643150060188369397882242883419015645989451049402411,
  393282742268375184923913337015438035579916180238921760815, 1819864762097626364784643439009217499562053618735910920, 398448902009114215235729726271465143713773863904130695192, 393091105788915842803819106764340828809689654294670938190,
  478910794606932169591247000422400938159227141028581381, 393474216519859342474167548804568348778111163927603838989, 394048921256395301025758332174689444483054622045716549643, 71
]

private theorem localCoverage454 :
    indexedCliqueCoverage localPlan454 localIndex454 17903169589767 34977930310655 localTags454 = true := by decide +kernel

theorem localCovered454 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169589767 x) (upper : packedSubset x 34977930310655)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan454 localIndex454 localIndexSound454
    localCoverage454 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows454 kept (equal rfl ▸ correct) noClique

private def localKeys455 : List Nat := [17903169587735, 17903169587863, 17903169587991, 17903169849879, 17903169850135, 17903203142423, 17903203404311, 17903203404567, 17911759522327]

private def localRows455 : List LiftReceipt := [liftRows161[2]'(by decide), liftRows161[10]'(by decide), liftRows161[6]'(by decide), liftRows161[4]'(by decide), liftRows161[8]'(by decide), liftRows161[7]'(by decide), liftRows161[5]'(by decide), liftRows161[9]'(by decide), liftRows161[3]'(by decide)]

private theorem alignedRows455 :
    localRows455.map (fun row => row.record.core) = localKeys455 := by rfl

private def localPlan455 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide),
  batch3[2]'(by decide), batch3[22]'(by decide), batch3[25]'(by decide), batch3[30]'(by decide), batch3[31]'(by decide), batch3[35]'(by decide),
  batch6[55]'(by decide), batch6[57]'(by decide), batch6[59]'(by decide), batch6[63]'(by decide), batch7[22]'(by decide), batch10[1]'(by decide),
  batch10[12]'(by decide), batch10[15]'(by decide), batch10[26]'(by decide), batch10[27]'(by decide), batch10[28]'(by decide), batch10[29]'(by decide),
  batch11[27]'(by decide), batch11[29]'(by decide), batch11[35]'(by decide), batch11[47]'(by decide), batch12[58]'(by decide), batch13[31]'(by decide),
  batch13[54]'(by decide), batch14[45]'(by decide), batch15[0]'(by decide), batch15[5]'(by decide), batch15[26]'(by decide), batch15[28]'(by decide),
  batch17[1]'(by decide), batch17[32]'(by decide), batch17[44]'(by decide), batch17[58]'(by decide), batch17[59]'(by decide), batch18[38]'(by decide),
  batch18[39]'(by decide), batch18[50]'(by decide), batch19[10]'(by decide), batch21[44]'(by decide), batch27[32]'(by decide), batch27[37]'(by decide),
  batch28[38]'(by decide), batch29[7]'(by decide), batch29[13]'(by decide), batch29[18]'(by decide), batch29[20]'(by decide), batch30[46]'(by decide),
  batch31[44]'(by decide), batch32[2]'(by decide), batch32[3]'(by decide), batch34[24]'(by decide), batch34[41]'(by decide), batch34[49]'(by decide),
  batch34[52]'(by decide), batch39[34]'(by decide), batch39[44]'(by decide), batch39[45]'(by decide), batch39[46]'(by decide), batch39[51]'(by decide),
  batch48[28]'(by decide), batch48[31]'(by decide), batch50[8]'(by decide), batch50[22]'(by decide), batch50[25]'(by decide), batch51[35]'(by decide),
  batch51[40]'(by decide), batch54[30]'(by decide), batch55[22]'(by decide), batch55[24]'(by decide), batch55[25]'(by decide), batch55[41]'(by decide),
  batch56[10]'(by decide), batch56[16]'(by decide), batch57[15]'(by decide), batch60[7]'(by decide), batch60[60]'(by decide), batch61[6]'(by decide),
  batch61[31]'(by decide), batch61[36]'(by decide), batch62[52]'(by decide), batch62[54]'(by decide), batch63[0]'(by decide), batch63[29]'(by decide),
  batch81[15]'(by decide), batch81[56]'(by decide), batch82[6]'(by decide), batch82[12]'(by decide), batch82[15]'(by decide), batch82[17]'(by decide),
  batch93[14]'(by decide), batch93[15]'(by decide), batch93[35]'(by decide), batch94[0]'(by decide)
]
  ears := #[]
  accepted := localKeys455.contains
  exactCore := true

private def localIndex455 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩,
  ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559507479, 2, [3, 4, 5, 6, 7], 26⟩,
  ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901575760407, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩,
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095845943, 3, [0, 3, 4, 9], 27⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846031, 3, [7, 8, 9], 33⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩,
  ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096106135, 3, [3, 4, 5, 7], 29⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902096370199, 3, [0, 3, 5, 7], 41⟩, ⟨17902112623127, 3, [0, 6, 9], 26⟩, ⟨17902162954775, 3, [0, 3, 4, 6], 22⟩,
  ⟨17902632716887, 3, [0, 2, 3, 9], 31⟩, ⟨17902649492119, 2, [3, 4, 5, 8, 9], 25⟩, ⟨17903169585751, 3, [0, 3, 7, 9], 35⟩, ⟨17903169587727, 3, [1, 6, 7, 9], 40⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩,
  ⟨17903773567511, 3, [0, 4, 6, 9], 33⟩, ⟨17904780200471, 3, [0, 4, 7, 9], 24⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩,
  ⟨17905887496727, 3, [0, 3, 9], 23⟩, ⟨17905921051159, 3, [0, 6, 9], 24⟩, ⟨17906927684119, 3, [0, 3, 7, 9], 35⟩, ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩,
  ⟨18451348343319, 3, [6, 7, 8], 20⟩, ⟨18452388530711, 3, [6, 7, 9], 19⟩, ⟨18452388790807, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452422083095, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452925399575, 3, [2, 7, 9], 21⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩,
  ⟨19001607473687, 3, [0, 3, 8], 19⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩, ⟨19002144344599, 2, [0, 3, 7, 8, 9], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨20101655970455, 2, [3, 4, 7, 8, 9], 16⟩,
  ⟨20101655972375, 3, [0, 2, 6, 9], 26⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188868119, 3, [2, 3, 8], 15⟩, ⟨26698189128215, 2, [0, 2, 5, 8, 9], 14⟩,
  ⟨17902095846071, 3, [0, 3, 9], 31⟩, ⟨17902095848119, 3, [0, 3, 4, 9], 45⟩, ⟨17902129400471, 3, [0, 3, 5, 6], 36⟩, ⟨17902162955031, 3, [0, 3, 9], 25⟩, ⟨17902162958871, 3, [0, 3, 4, 6], 35⟩, ⟨17902632721047, 3, [0, 3, 4, 9], 27⟩,
  ⟨17902632727191, 3, [0, 3, 4, 9], 40⟩, ⟨17902666275351, 3, [0, 3, 8, 9], 36⟩, ⟨17903169591831, 3, [0, 3, 4, 9], 19⟩, ⟨17903169595927, 3, [0, 3, 4, 9], 22⟩, ⟨17903169597975, 3, [0, 3, 4, 9], 31⟩, ⟨17903169856023, 3, [0, 4, 9], 33⟩,
  ⟨17903203142167, 3, [0, 3, 9], 15⟩, ⟨17903236694807, 3, [0, 6, 9], 33⟩, ⟨17904243591703, 3, [0, 4, 7, 9], 25⟩, ⟨17910149171991, 3, [0, 4, 7, 9], 36⟩, ⟨17910686042647, 3, [0, 4, 7, 9], 25⟩, ⟨17910719334935, 3, [0, 3, 6, 9], 22⟩,
  ⟨17911256205847, 3, [0, 3, 6, 9], 32⟩, ⟨17911759520407, 3, [0, 3, 7, 9], 23⟩, ⟨17919275715351, 3, [0, 3, 7, 9], 33⟩, ⟨17919275719191, 3, [0, 3, 6, 7], 21⟩, ⟨17919275977239, 3, [0, 5, 7, 9], 21⟩, ⟨17920349456919, 3, [0, 3, 7, 9], 23⟩,
  ⟨22299605748503, 3, [0, 4, 5, 7], 27⟩, ⟨22299639040791, 3, [0, 3, 9], 25⟩, ⟨22300142619159, 3, [0, 4, 5, 7], 27⟩, ⟨22300175911447, 3, [0, 3, 9], 20⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨22300679227927, 3, [5, 7, 8, 9], 25⟩,
  ⟨17903169588119, 3, [0, 3, 4, 5], 31⟩, ⟨17903169592087, 3, [0, 3, 4, 9], 41⟩, ⟨17903236704791, 2, [0, 3, 4, 6, 9], 25⟩, ⟨17911759522583, 3, [0, 7, 9], 17⟩
]

private theorem localIndexSound455 : checkSeedIndex localPlan455 localIndex455 = true :=
  index_of_summary_map localPlan455 (by decide +kernel)

private def localTags455 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 4118643150060188369397556852870747779534782195587551296, 395096553398232095394078099580369844149755723131914485807,
  4118643150060188369397556847851211903877053527531720747, 395006736906587583261226835544874982481295399622159437902, 3927078284404074068174510350563953649944489787382763547, 395868799263865853541571939160481501898270214181863751722,
  4501768496800599000376152045404177440928872420400041985, 394910954472979013980036098787839974083086615443253497917, 392324988091704902242758976066160868764202037465645776914, 293377545607350757723042342739158920249483835076186127,
  3160818821779622307883271846162057882137265992555692036, 397305534293959932626317446947579755970921840999764787234, 400562084395185156493091259386320541088135871059246321750, 4022860717232131899340382847367440085295868507100221484,
  399891592750216293225729555368872294984467498700161089579, 3831295851486814617343983044943342565509482891375546380, 396060421127216079712826380045581938359560334470267142185, 4118643150060188369397556847851211903877053527529426979,
  393474217981650894597167250655954236188414932640811778095, 1819864762097626364784643439009141757221035158448443400, 4118643150060188369397556847851211903877053527262560280, 3065036480386021435347009368713371220063668717257359407,
  394432122602537997454011624016895143987904610310997999649, 4405930526062884749283120099286569240259445443772284931, 394042983174306193928607304543110883529428275833649565726, 1819864762097626364784643439009141756063592405929496597,
  32763205739750735849501447979048512992268908189974069272, 2298771080231360433599876676742063234041137948369686566, 772267789184150688747805117140056189320189367190163476, 392899543845348679395610351881008020095020505704178122755,
  293360008210737320800494754604038642864803667599626312, 149164980575656344590962803056566657683410928926724
]

private theorem localCoverage455 :
    indexedCliqueCoverage localPlan455 localIndex455 17903169587719 34977930312703 localTags455 = true := by decide +kernel

theorem localCovered455 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169587719 x) (upper : packedSubset x 34977930312703)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan455 localIndex455 localIndexSound455
    localCoverage455 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows455 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys456 : List Nat := []

private def localRows456 : List LiftReceipt := []

private theorem alignedRows456 :
    localRows456.map (fun row => row.record.core) = localKeys456 := by rfl

private def localPlan456 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[45]'(by decide), batch1[13]'(by decide), batch10[6]'(by decide), batch10[7]'(by decide), batch10[12]'(by decide),
  batch10[17]'(by decide), batch10[18]'(by decide), batch10[19]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide),
  batch10[27]'(by decide), batch10[28]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide), batch10[31]'(by decide), batch10[37]'(by decide),
  batch10[39]'(by decide), batch11[28]'(by decide), batch11[31]'(by decide), batch11[42]'(by decide), batch11[46]'(by decide), batch12[51]'(by decide),
  batch12[55]'(by decide), batch13[14]'(by decide), batch15[3]'(by decide), batch15[4]'(by decide), batch15[10]'(by decide), batch17[10]'(by decide),
  batch17[14]'(by decide), batch18[57]'(by decide), batch18[58]'(by decide), batch20[45]'(by decide), batch31[43]'(by decide), batch48[25]'(by decide),
  batch48[26]'(by decide), batch48[34]'(by decide), batch48[35]'(by decide), batch55[18]'(by decide), batch55[19]'(by decide), batch62[51]'(by decide)
]
  ears := #[]
  accepted := localKeys456.contains
  exactCore := true

private def localIndex456 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨17902095843935, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095843951, 2, [1, 3, 4, 5, 9], 29⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩,
  ⟨17902095844895, 2, [1, 4, 6, 7, 9], 30⟩, ⟨17902095844911, 3, [1, 6, 7, 9], 35⟩, ⟨17902095844943, 3, [1, 3, 4, 9], 19⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩,
  ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846031, 3, [7, 8, 9], 33⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095846935, 3, [0, 4, 6, 7], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩,
  ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902096106063, 2, [1, 3, 5, 7, 9], 27⟩, ⟨17902096107023, 3, [1, 4, 5, 9], 28⟩, ⟨17902096368207, 3, [0, 1, 3, 9], 29⟩, ⟨17902096369167, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902112621135, 2, [1, 3, 6, 9], 25⟩,
  ⟨17902112622095, 2, [1, 2, 6, 7, 9], 25⟩, ⟨17902129399311, 3, [1, 5, 6, 9], 35⟩, ⟨17903169586703, 3, [1, 3, 4, 9], 19⟩, ⟨17903169586711, 3, [0, 6, 7, 9], 35⟩, ⟨17903169847823, 3, [1, 2, 7, 9], 29⟩, ⟨17904243327567, 2, [0, 1, 3, 7, 9], 22⟩,
  ⟨17904243328527, 3, [1, 4, 7, 9], 30⟩, ⟨17906390811215, 3, [1, 3, 7, 9], 33⟩, ⟨17906390812175, 3, [1, 3, 7, 9], 40⟩, ⟨17910685778511, 3, [1, 3, 7, 9], 23⟩, ⟨19001607472655, 2, [1, 3, 7, 9], 17⟩, ⟨17902095845071, 3, [1, 2, 7, 9], 47⟩,
  ⟨17902095845199, 3, [1, 2, 7, 9], 47⟩, ⟨17902095849039, 2, [1, 3, 6, 7, 9], 31⟩, ⟨17902095849231, 3, [1, 6, 7, 9], 46⟩, ⟨17903169586831, 3, [1, 2, 7, 9], 47⟩, ⟨17903169586959, 3, [1, 2, 7, 9], 47⟩, ⟨17919275714063, 3, [1, 3, 7, 9], 23⟩
]

private theorem localIndexSound456 : checkSeedIndex localPlan456 localIndex456 = true :=
  index_of_summary_map localPlan456 (by decide +kernel)

private def localTags456 : Array Nat :=
  #[
  1245159934552327317162531472243671212706878475924668427, 3262599348537335047499148309835669700866081805974044690, 392324874094242672448446765637356117856673962613852995623, 393276735403873249499428132534845429266429413337223008263,
  393180954432569131445780408712599438361745289229835112487, 3256601254607680139049144342970379946981235082668605444, 394144714010544853884006505573646865390734570180865163303, 4405930526062884770701343605857424107534701736069697536,
  478910794272420991613287653299365162913185166740623365, 394809220714896709606017268346665973036240301438199267341, 392420669680786177047789468037548726224120345744160395266, 395964537759474387436900753911292134177995472080805040153,
  676478046930043817410734992501215374345376500440825864, 383128269899824558689197640894012322799888780117606408, 393851421231697957821312185531985968399434944738532589614, 393570012015369798764812594117596072646613679167764631567,
  393474229582564043380262279219754123024958685619838779395, 6892969898177519328702423629827
]

private theorem localCoverage456 :
    indexedCliqueCoverage localPlan456 localIndex456 17903169586695 34977930313727 localTags456 = true := by decide +kernel

theorem localCovered456 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169586695 x) (upper : packedSubset x 34977930313727)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan456 localIndex456 localIndexSound456
    localCoverage456 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows456 kept (equal rfl ▸ correct) noClique

private def localKeys457 : List Nat := [17903169716759, 17903169978903, 17903170241047, 17903203271191, 17903203533335, 17905317200407, 17905317462551, 17905350754839, 17905351016983, 17911759651351, 17911759913495, 17911793205783, 17911793467927, 17913907134999, 17913907397143, 17913940689431, 17913940951575, 17920349585943, 17920350110231]

private def localRows457 : List LiftReceipt := [liftRows161[11]'(by decide), liftRows161[22]'(by decide), liftRows161[20]'(by decide), liftRows161[16]'(by decide), liftRows161[26]'(by decide), liftRows161[14]'(by decide), liftRows161[24]'(by decide), liftRows161[18]'(by decide), liftRows161[28]'(by decide), liftRows161[13]'(by decide), liftRows161[23]'(by decide), liftRows161[17]'(by decide), liftRows161[27]'(by decide), liftRows161[15]'(by decide), liftRows161[25]'(by decide), liftRows161[19]'(by decide), liftRows161[29]'(by decide), liftRows161[12]'(by decide), liftRows161[21]'(by decide)]

private theorem alignedRows457 :
    localRows457.map (fun row => row.record.core) = localKeys457 := by rfl

private def localPlan457 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[40]'(by decide), batch0[42]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide),
  batch1[33]'(by decide), batch9[16]'(by decide), batch9[29]'(by decide), batch10[4]'(by decide), batch10[41]'(by decide), batch11[10]'(by decide),
  batch11[11]'(by decide), batch11[12]'(by decide), batch11[27]'(by decide), batch11[39]'(by decide), batch11[41]'(by decide), batch11[55]'(by decide),
  batch13[1]'(by decide), batch13[9]'(by decide), batch13[33]'(by decide), batch17[62]'(by decide), batch18[42]'(by decide), batch20[44]'(by decide),
  batch22[5]'(by decide), batch22[29]'(by decide), batch28[42]'(by decide), batch28[58]'(by decide), batch28[62]'(by decide), batch29[12]'(by decide),
  batch30[36]'(by decide), batch30[48]'(by decide), batch31[25]'(by decide), batch32[7]'(by decide), batch33[41]'(by decide), batch33[55]'(by decide),
  batch34[24]'(by decide), batch34[40]'(by decide), batch34[41]'(by decide), batch34[56]'(by decide), batch37[24]'(by decide), batch37[28]'(by decide),
  batch37[60]'(by decide), batch38[2]'(by decide), batch39[37]'(by decide), batch39[43]'(by decide), batch39[50]'(by decide), batch50[13]'(by decide),
  batch55[38]'(by decide), batch55[43]'(by decide), batch56[2]'(by decide), batch57[14]'(by decide), batch57[16]'(by decide), batch59[2]'(by decide),
  batch59[35]'(by decide), batch63[3]'(by decide), batch63[55]'(by decide), batch81[59]'(by decide), batch82[24]'(by decide), batch82[28]'(by decide)
]
  ears := #[]
  accepted := localKeys457.contains
  exactCore := true

private def localIndex457 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902095974927, 3, [0, 1, 3, 9], 25⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩,
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17901626737175, 3, [0, 8, 9], 30⟩, ⟨17901659767319, 3, [5, 6, 8, 9], 34⟩, ⟨17902095852087, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902095974943, 3, [5, 7, 9], 32⟩,
  ⟨17902095974959, 3, [1, 7, 9], 31⟩, ⟨17902095974967, 3, [0, 7, 9], 15⟩, ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096237071, 3, [0, 1, 5, 9], 31⟩, ⟨17902096368183, 3, [0, 1, 3, 9], 31⟩, ⟨17902096499215, 3, [1, 2, 7, 9], 37⟩,
  ⟨17902112752151, 3, [0, 7, 9], 32⟩, ⟨17902129398327, 3, [0, 1, 3, 9], 39⟩, ⟨17902163083799, 3, [0, 6, 9], 26⟩, ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17905887625751, 3, [0, 3, 5, 9], 29⟩, ⟨17910685778487, 3, [0, 1, 3, 9], 23⟩,
  ⟨17919275713079, 3, [0, 1, 3, 9], 23⟩, ⟨17927328907799, 3, [5, 6, 7, 9], 23⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18451851657783, 3, [2, 7, 9], 21⟩, ⟨18451851788823, 3, [0, 7, 9], 19⟩, ⟨18452388659735, 2, [0, 1, 7, 8, 9], 18⟩,
  ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19001104286231, 3, [3, 5, 8, 9], 33⟩, ⟨19002144473623, 2, [0, 3, 5, 7, 9], 17⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20100582621719, 3, [4, 7, 8], 18⟩,
  ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119230487, 3, [4, 7, 8], 18⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨20101656101399, 3, [7, 8, 9], 25⟩, ⟨22300142354999, 2, [0, 1, 3, 7, 9], 15⟩, ⟨22300142879255, 3, [0, 3, 5, 7], 33⟩,
  ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩, ⟨22318932836887, 3, [0, 1, 5, 7], 21⟩, ⟨26697685680663, 3, [5, 8, 9], 18⟩, ⟨26698188866103, 3, [7, 8, 9], 28⟩, ⟨26698188997143, 3, [0, 8, 9], 17⟩, ⟨17902130053655, 3, [0, 3, 5, 9], 43⟩,
  ⟨17903169724951, 3, [0, 4, 9], 33⟩, ⟨17903170372119, 3, [0, 5, 7, 9], 35⟩, ⟨17902112752143, 2, [1, 4, 7, 9], 26⟩, ⟨17904243458615, 3, [0, 1, 7, 9], 41⟩, ⟨17904243982871, 3, [3, 4, 5, 9], 25⟩, ⟨17906390942263, 3, [0, 3, 7, 9], 39⟩,
  ⟨17907464684055, 3, [0, 3, 7, 9], 27⟩, ⟨17919276106263, 3, [0, 5, 7, 9], 25⟩, ⟨17921423327767, 3, [0, 7, 9], 17⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩, ⟨22300679488023, 3, [5, 7, 8, 9], 19⟩, ⟨22301216096791, 3, [5, 7, 8, 9], 29⟩
]

private theorem localIndexSound457 : checkSeedIndex localPlan457 localIndex457 = true :=
  index_of_summary_map localPlan457 (by decide +kernel)

private def localTags457 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395485670993631537881564432562799755468468057592853299233, 395102541261917904393928725206973064669459299872920768540, 395102541261917898608920795676677792686949753679692365858,
  392797832009724038896020092784525838876544198709672808473, 395485673916278004022991486566538066988363595210350202939, 395485673916255685923418204618286311692040170056620052509, 3927078284404074068174510350563953651096021638409949213,
  3831295851488198566967069255827439616374513417272885290, 3071009636908764354259988862570960612435130839028334633, 395389892945286079047748767276212453142153724284073279521, 396060364127781099906127970180232498637227287014761828378,
  3160818821779622307883271851112684506457674081470386208, 395102541261917898268846120630080722328716366101092958242, 392612230161915075889017640516816726736409305244764733479, 3160818821779622307883271846162133441163501166033899574,
  395102538338870027901443460632381864336973356406275506210, 395294110512145812825502859957146153791179415442182770743, 4501768496800599000376152045404177440928889969904783389, 4118643150060188369397556852829643932726529310500458501,
  3065036388863748167820875404989208996274034753591967791, 395294110512480336934210762299930801173504223271964508193, 395964583156476981852480573491035604313251115819625353242, 4118643150060188369397556847851211905027177780067569695,
  4022860717232131899340705073248967759600719842006269999, 397018138764650565000039556275382347545547500223420366891, 3735507572652208823695905100241729135252973076922306608, 394527842280355442773682150706605762585488511800869191720,
  1724076483106915375833094386771570318604497526770044981, 1397561011224391882306835568250500867948563
]

private theorem localCoverage457 :
    indexedCliqueCoverage localPlan457 localIndex457 17903169716743 34977930437183 localTags457 = true := by decide +kernel

theorem localCovered457 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169716743 x) (upper : packedSubset x 34977930437183)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan457 localIndex457 localIndexSound457
    localCoverage457 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows457 kept (equal rfl ▸ correct) noClique

private def localKeys458 : List Nat := [17903169717015, 17903169979159, 17903203271447, 17903203533591, 17905317200663, 17905317462807, 17905350755095, 17905351017239, 17911759651607, 17911759913751, 17911793206039, 17911793468183, 17913907135255, 17913907397399, 17913940689687, 17913940951831]

private def localRows458 : List LiftReceipt := [liftRows161[30]'(by decide), liftRows162[6]'(by decide), liftRows162[2]'(by decide), liftRows162[10]'(by decide), liftRows162[0]'(by decide), liftRows162[8]'(by decide), liftRows162[4]'(by decide), liftRows162[12]'(by decide), liftRows161[31]'(by decide), liftRows162[7]'(by decide), liftRows162[3]'(by decide), liftRows162[11]'(by decide), liftRows162[1]'(by decide), liftRows162[9]'(by decide), liftRows162[5]'(by decide), liftRows162[13]'(by decide)]

private theorem alignedRows458 :
    localRows458.map (fun row => row.record.core) = localKeys458 := by rfl

private def localPlan458 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch7[26]'(by decide), batch9[18]'(by decide),
  batch10[15]'(by decide), batch10[43]'(by decide), batch12[54]'(by decide), batch17[58]'(by decide), batch18[38]'(by decide), batch19[16]'(by decide),
  batch21[38]'(by decide), batch28[42]'(by decide), batch29[12]'(by decide), batch30[39]'(by decide), batch34[40]'(by decide), batch34[41]'(by decide),
  batch34[56]'(by decide), batch37[60]'(by decide), batch39[37]'(by decide), batch39[45]'(by decide), batch49[7]'(by decide), batch55[35]'(by decide),
  batch59[33]'(by decide), batch81[59]'(by decide), batch82[15]'(by decide), batch93[19]'(by decide)
]
  ears := #[]
  accepted := localKeys458.contains
  exactCore := true

private def localIndex458 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩,
  ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095852311, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17908001424151, 3, [0, 3, 7, 9], 33⟩,
  ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18452388659735, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨20101119230487, 3, [4, 7, 8], 18⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩,
  ⟨20101656101399, 3, [7, 8, 9], 25⟩, ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩, ⟨26697685680663, 3, [5, 8, 9], 18⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17902096630551, 3, [0, 3, 5, 9], 33⟩, ⟨17903169717007, 3, [1, 5, 7, 9], 43⟩,
  ⟨17907464553239, 3, [0, 3, 7, 9], 29⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨17903170241303, 3, [0, 5, 7, 9], 27⟩
]

private theorem localIndexSound458 : checkSeedIndex localPlan458 localIndex458 = true :=
  index_of_summary_map localPlan458 (by decide +kernel)

private def localTags458 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393761582817887095868339326292741905307590981581910704161, 394048930115790059933169929152921958204400294745929945102, 4118643150060188369397556847851211905028022239356653583,
  4022860717232131899340705707059760468726510228227620911, 2969248200926983886730481586195774842193406210169831467, 394048938885178996586962458968437061712733434826859806752, 394144687612705359786789889553817038487417944179651448847,
  4022860717232131899340382847367515256923853263192657938, 3927078284404074089276327801800556543467195185081810987, 393091099941883440145143052983253043345854884464265199658, 3735507572652208823695905100241729135252990609248157720,
  3262556964723630861326984822339083839538480365473169448, 393474236980726157508400580249423691463606329714363858983, 394815180718863658118574194044522287648345478897378267145, 392606270067115802788725299406132050229738884364369858577,
  3256601254607680139049466885753677216835210666168094739, 392420644834879221587407453592602992891850348980152565799, 393570019413576515063829292448209516104282131100946858018, 394330327550589927754378439811676148060162937831853461505,
  4501768496800599000376152045404252409644378979801567257, 392899540922546090023945531601946113317441917831569674243, 4119
]

private theorem localCoverage458 :
    indexedCliqueCoverage localPlan458 localIndex458 17903169716999 34977930437439 localTags458 = true := by decide +kernel

theorem localCovered458 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169716999 x) (upper : packedSubset x 34977930437439)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan458 localIndex458 localIndexSound458
    localCoverage458 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows458 kept (equal rfl ▸ correct) noClique

private def localKeys459 : List Nat := [17903169716887, 17903170241175, 17920349586071, 17920350110359]

private def localRows459 : List LiftReceipt := [liftRows162[14]'(by decide), liftRows162[16]'(by decide), liftRows162[15]'(by decide), liftRows162[17]'(by decide)]

private theorem alignedRows459 :
    localRows459.map (fun row => row.record.core) = localKeys459 := by rfl

private def localPlan459 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide), batch3[18]'(by decide), batch7[25]'(by decide), batch8[19]'(by decide),
  batch9[17]'(by decide), batch10[15]'(by decide), batch11[15]'(by decide), batch13[1]'(by decide), batch15[54]'(by decide), batch27[56]'(by decide),
  batch32[1]'(by decide), batch33[43]'(by decide), batch37[28]'(by decide), batch39[44]'(by decide), batch48[49]'(by decide), batch48[57]'(by decide),
  batch52[0]'(by decide), batch59[32]'(by decide), batch60[57]'(by decide), batch82[3]'(by decide), batch82[23]'(by decide)
]
  ears := #[]
  accepted := localKeys459.contains
  exactCore := true

private def localIndex459 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902112752151, 3, [0, 7, 9], 32⟩, ⟨17903706587799, 3, [3, 4, 5, 9], 29⟩, ⟨18451314918039, 2, [0, 2, 3, 4, 5], 18⟩,
  ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨22300142879255, 3, [0, 3, 5, 7], 33⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17902095975095, 3, [0, 3, 5, 9], 41⟩, ⟨17902095983255, 3, [0, 3, 4], 33⟩,
  ⟨17902632846231, 3, [0, 3, 5, 9], 29⟩, ⟨17907464553111, 3, [0, 3, 7, 9], 27⟩, ⟨17910685909655, 3, [0, 3, 7, 9], 35⟩, ⟨22300142486167, 3, [0, 3, 5, 9], 17⟩, ⟨22300679226007, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound459 : checkSeedIndex localPlan459 localIndex459 = true :=
  index_of_summary_map localPlan459 (by decide +kernel)

private def localTags459 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 393570028182540353269121149592005580636357258419917357088, 393474235519380624692200057595899800533475170992337391628, 3065036388862362857053067954841785205595222711939108875,
  393474235519202218730611812610767514787293984100022616097, 393378453086374162281682094923805187049059465093961945099, 383128361245041764517039380014988149426160027546357760, 1396540138162144758526288931583369551347758
]

private theorem localCoverage459 :
    indexedCliqueCoverage localPlan459 localIndex459 17903169716871 34977930437567 localTags459 = true := by decide +kernel

theorem localCovered459 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169716871 x) (upper : packedSubset x 34977930437567)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan459 localIndex459 localIndexSound459
    localCoverage459 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows459 kept (equal rfl ▸ correct) noClique

private def localKeys460 : List Nat := []

private def localRows460 : List LiftReceipt := []

private theorem alignedRows460 :
    localRows460.map (fun row => row.record.core) = localKeys460 := by rfl

private def localPlan460 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch10[12]'(by decide), batch11[13]'(by decide), batch11[14]'(by decide)
]
  ears := #[]
  accepted := localKeys460.contains
  exactCore := true

private def localIndex460 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩
]

private theorem localIndexSound460 : checkSeedIndex localPlan460 localIndex460 = true :=
  index_of_summary_map localPlan460 (by decide +kernel)

private def localTags460 : Array Nat :=
  #[
  392420628667707283473820812181696617833437006741977432071, 5630152583153605778650823852040
]

private theorem localCoverage460 :
    indexedCliqueCoverage localPlan460 localIndex460 17903169716807 34977930437631 localTags460 = true := by decide +kernel

theorem localCovered460 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169716807 x) (upper : packedSubset x 34977930437631)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan460 localIndex460 localIndexSound460
    localCoverage460 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows460 kept (equal rfl ▸ correct) noClique

private def localKeys461 : List Nat := []

private def localRows461 : List LiftReceipt := []

private theorem alignedRows461 :
    localRows461.map (fun row => row.record.core) = localKeys461 := by rfl

private def localPlan461 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch3[2]'(by decide), batch3[30]'(by decide), batch6[57]'(by decide), batch8[19]'(by decide), batch8[21]'(by decide), batch9[17]'(by decide),
  batch9[18]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch10[37]'(by decide), batch10[43]'(by decide), batch11[13]'(by decide),
  batch11[14]'(by decide), batch11[35]'(by decide), batch11[49]'(by decide), batch12[54]'(by decide), batch12[60]'(by decide), batch13[33]'(by decide),
  batch17[43]'(by decide), batch18[60]'(by decide), batch19[58]'(by decide), batch21[38]'(by decide), batch27[58]'(by decide), batch30[39]'(by decide),
  batch30[41]'(by decide), batch32[7]'(by decide), batch34[40]'(by decide), batch34[56]'(by decide), batch39[45]'(by decide), batch48[31]'(by decide),
  batch48[53]'(by decide), batch48[54]'(by decide), batch48[55]'(by decide), batch48[57]'(by decide), batch48[59]'(by decide), batch55[21]'(by decide),
  batch55[37]'(by decide), batch82[4]'(by decide), batch90[28]'(by decide), batch94[5]'(by decide)
]
  ears := #[]
  accepted := localKeys461.contains
  exactCore := true

private def localIndex461 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩,
  ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095852311, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩,
  ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902096372247, 3, [3, 4, 5, 9], 29⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩, ⟨17902112625175, 3, [0, 3, 4, 9], 33⟩, ⟨17902163083799, 3, [0, 6, 9], 26⟩,
  ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17906390815255, 3, [0, 3, 7, 9], 41⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩,
  ⟨19001070735895, 3, [0, 5, 9], 19⟩, ⟨19002144473623, 2, [0, 3, 5, 7, 9], 17⟩, ⟨20101119230487, 3, [4, 7, 8], 18⟩, ⟨20101656101399, 3, [7, 8, 9], 25⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17902095848119, 3, [0, 3, 4, 9], 45⟩,
  ⟨17902095979063, 3, [0, 3, 4, 9], 39⟩, ⟨17902095979159, 3, [3, 4, 5, 9], 25⟩, ⟨17902095979023, 3, [5, 6, 7, 9], 43⟩, ⟨17902095983255, 3, [0, 3, 4], 33⟩, ⟨17902095987223, 3, [0, 4, 9], 33⟩, ⟨17903169590039, 3, [0, 3, 9], 17⟩,
  ⟨17903169720855, 3, [0, 7, 9], 17⟩, ⟨22300142490135, 3, [0, 5, 8, 9], 31⟩, ⟨17902095979415, 3, [0, 3, 5, 9], 41⟩, ⟨17921423331863, 3, [0, 7, 9], 23⟩
]

private theorem localIndexSound461 : checkSeedIndex localPlan461 localIndex461 = true :=
  index_of_summary_map localPlan461 (by decide +kernel)

private def localTags461 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 394432061309029025995298798541836455841155230154849452058, 3071005252760662923561909509273442062181093013361000487, 396060334898173454459006075885995436959744232432290889761,
  383128361780264413323181067439140548652387304144572436, 3256601254607680139049144342970379946981235082668605486, 394048931577694495988326259044105371293763774511523037223, 394910985165115502715398797713244173391993149687702028320,
  393091107249458533458934389565494613976029854836689604631, 2490341791983227017628437837893518433516408450903969824, 4405930526064278907522274519104615175361120341567279135, 4405930526064279587998415820851904315150371748003254310,
  24181362755064122780002782055094253457420
]

private theorem localCoverage461 :
    indexedCliqueCoverage localPlan461 localIndex461 17903169720839 34977930441727 localTags461 = true := by decide +kernel

theorem localCovered461 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169720839 x) (upper : packedSubset x 34977930441727)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan461 localIndex461 localIndexSound461
    localCoverage461 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows461 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys462 : List Nat := [17903169718807, 17903169719063, 17903169980951, 17903169981207, 17903203273239, 17903203273495, 17903203535383, 17903203535639]

private def localRows462 : List LiftReceipt := [liftRows162[18]'(by decide), liftRows162[22]'(by decide), liftRows162[20]'(by decide), liftRows162[24]'(by decide), liftRows162[19]'(by decide), liftRows162[23]'(by decide), liftRows162[21]'(by decide), liftRows162[25]'(by decide)]

private theorem alignedRows462 :
    localRows462.map (fun row => row.record.core) = localKeys462 := by rfl

private def localPlan462 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch1[56]'(by decide), batch3[25]'(by decide), batch3[51]'(by decide),
  batch6[55]'(by decide), batch7[17]'(by decide), batch8[19]'(by decide), batch9[17]'(by decide), batch9[18]'(by decide), batch9[20]'(by decide),
  batch10[4]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch10[27]'(by decide), batch10[28]'(by decide), batch10[29]'(by decide),
  batch10[37]'(by decide), batch11[14]'(by decide), batch11[19]'(by decide), batch14[12]'(by decide), batch15[26]'(by decide), batch15[28]'(by decide),
  batch15[56]'(by decide), batch17[58]'(by decide), batch17[59]'(by decide), batch18[38]'(by decide), batch18[42]'(by decide), batch19[10]'(by decide),
  batch21[38]'(by decide), batch22[29]'(by decide), batch27[32]'(by decide), batch28[42]'(by decide), batch29[12]'(by decide), batch30[39]'(by decide),
  batch30[40]'(by decide), batch30[48]'(by decide), batch31[25]'(by decide), batch32[1]'(by decide), batch32[3]'(by decide), batch33[43]'(by decide),
  batch33[45]'(by decide), batch34[41]'(by decide), batch34[52]'(by decide), batch37[60]'(by decide), batch39[34]'(by decide), batch39[45]'(by decide),
  batch39[50]'(by decide), batch48[49]'(by decide), batch48[52]'(by decide), batch48[57]'(by decide), batch48[58]'(by decide), batch60[3]'(by decide),
  batch60[7]'(by decide), batch60[11]'(by decide), batch60[36]'(by decide), batch60[58]'(by decide), batch62[18]'(by decide), batch62[61]'(by decide),
  batch81[15]'(by decide), batch81[22]'(by decide), batch81[56]'(by decide), batch81[59]'(by decide), batch82[15]'(by decide), batch82[17]'(by decide),
  batch90[27]'(by decide), batch90[29]'(by decide), batch90[30]'(by decide), batch93[16]'(by decide), batch93[17]'(by decide), batch98[33]'(by decide)
]
  ears := #[]
  accepted := localKeys462.contains
  exactCore := true

private def localIndex462 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩,
  ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩,
  ⟨17901659767319, 3, [5, 6, 8, 9], 34⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846031, 3, [7, 8, 9], 33⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902095976975, 3, [7, 8, 9], 32⟩, ⟨17902632847887, 3, [1, 4, 7, 9], 42⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩,
  ⟨17903706589719, 3, [0, 4, 7, 9], 36⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17905887625751, 3, [0, 3, 5, 9], 29⟩, ⟨17906927684119, 3, [0, 3, 7, 9], 35⟩,
  ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨17927328907799, 3, [5, 6, 7, 9], 23⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18452388659735, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩,
  ⟨19001070733847, 3, [0, 3, 8], 19⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19001104286231, 3, [3, 5, 8, 9], 33⟩, ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩, ⟨19002144344599, 2, [0, 3, 7, 8, 9], 17⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩,
  ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨20101655972375, 3, [0, 2, 6, 9], 26⟩, ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩,
  ⟨26698188997143, 3, [0, 8, 9], 17⟩, ⟨17902095975095, 3, [0, 3, 5, 9], 41⟩, ⟨17902095977015, 3, [0, 3, 4, 9], 41⟩, ⟨17902095983255, 3, [0, 3, 4], 33⟩, ⟨17902095985175, 3, [0, 3, 4, 9], 35⟩, ⟨17910149040791, 3, [3, 6, 7, 9], 35⟩,
  ⟨17910149171991, 3, [0, 4, 7, 9], 36⟩, ⟨17910149302807, 3, [0, 4, 7, 9], 36⟩, ⟨17910182595095, 3, [0, 6, 7, 9], 36⟩, ⟨17910685911575, 3, [0, 7, 9], 17⟩, ⟨17918738975383, 3, [0, 3, 7, 9], 23⟩, ⟨17919275846167, 3, [0, 3, 7, 9], 25⟩,
  ⟨22299605748503, 3, [0, 4, 5, 7], 27⟩, ⟨22299605879319, 3, [0, 4, 5, 7], 20⟩, ⟨22299639040791, 3, [0, 3, 9], 25⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨22300679227927, 3, [5, 7, 8, 9], 25⟩,
  ⟨17902095977367, 3, [0, 3, 5, 9], 39⟩, ⟨17902095981207, 3, [0, 3, 4, 9], 43⟩, ⟨17902095981335, 3, [0, 3, 4, 9], 33⟩, ⟨17903169718935, 3, [0, 3, 9], 17⟩, ⟨17903169722903, 3, [0, 3, 4, 9], 37⟩, ⟨17902096108167, 3, [0, 3, 5, 7], 35⟩
]

private theorem localIndexSound462 : checkSeedIndex localPlan462 localIndex462 = true :=
  index_of_summary_map localPlan462 (by decide +kernel)

private def localTags462 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 397778435209985388860197949452070151270303727598723731504, 3160818821779622329078552146218807902693451650239828013,
  395485672454798669840552085027929409428186051190744088610, 2969248110027757063384220901937821885680328976981561345, 396443515782465312706211288978976397709960576441010683936, 3256601254607680139049466885771811362395387798747222053,
  392420674065402593447361956066652962232748674577903124519, 4405930526064282650737350388798077163481331519639392311, 3735507572652208823695905100241729135252973076922302469, 3262583272199124527337658396148104324903082351844196392,
  395198323694679053183841603700891263916820294935691919399, 4022860717232131899340382847367440085295868253696364573, 393474250134508515699828062515214266756426739822516699179, 3831295851486814617343983044943342565509482891375284230,
  394719448068079702404794742283284150615154005805617512489, 4118643150060188369397556847851211903877053527529361431, 392899530692056935237904255851821965490544876160558170159, 1819864762097626364784643439009141757219346287113211908,
  398927806865634805503966709717449615333654719879813070872, 392803759950929761877915305225220063848419184926639329345, 287354606082957627540739048682583595741164896274026567, 383128269901189091063303548368786231284456378149502980,
  394336347475900983048166859847300891927435012812235931694, 9775671783594038721132584183995904450673886188460572675, 393761587111492770850233976402310121484548912630326624263, 8086242546297082521817356369928
]

private theorem localCoverage462 :
    indexedCliqueCoverage localPlan462 localIndex462 17903169718791 34977930443775 localTags462 = true := by decide +kernel

theorem localCovered462 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169718791 x) (upper : packedSubset x 34977930443775)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan462 localIndex462 localIndexSound462
    localCoverage462 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows462 kept (equal rfl ▸ correct) noClique

private def localKeys463 : List Nat := []

private def localRows463 : List LiftReceipt := []

private theorem alignedRows463 :
    localRows463.map (fun row => row.record.core) = localKeys463 := by rfl

private def localPlan463 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide),
  batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch11[13]'(by decide), batch11[15]'(by decide), batch11[18]'(by decide),
  batch48[35]'(by decide), batch48[51]'(by decide), batch48[55]'(by decide), batch55[36]'(by decide)
]
  ears := #[]
  accepted := localKeys463.contains
  exactCore := true

private def localIndex463 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩,
  ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902095975959, 2, [0, 3, 6, 7, 9], 30⟩,
  ⟨17902095849231, 3, [1, 6, 7, 9], 46⟩, ⟨17902095976207, 3, [1, 4, 5, 9], 41⟩, ⟨17902095979023, 3, [5, 6, 7, 9], 43⟩, ⟨17903169717775, 3, [1, 2, 7, 9], 47⟩
]

private theorem localIndexSound463 : checkSeedIndex localPlan463 localIndex463 = true :=
  index_of_summary_map localPlan463 (by decide +kernel)

private def localTags463 : Array Nat :=
  #[
  383128361401145258377523369373736396128400204601491467, 4405930526064279247664125931328092575490476970898292782, 4405930526064278907376566713531094284487321424845475842, 766258001078234398053539187743840318358089261101158401,
  287354697538308901390190461668766461449916258426552323, 287354606082954224384762840351719993766605336599199748, 9679874734277760099251535503782883114963245209733693444, 4405930526064277886581388919301052170648804092564340748,
  392510487633440305091506219344532234915560525565503279107, 392414706662136187037848437982390108422062955783896109061, 373668646916
]

private theorem localCoverage463 :
    indexedCliqueCoverage localPlan463 localIndex463 17903169717767 34977930444799 localTags463 = true := by decide +kernel

theorem localCovered463 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169717767 x) (upper : packedSubset x 34977930444799)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan463 localIndex463 localIndexSound463
    localCoverage463 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows463 kept (equal rfl ▸ correct) noClique

private def localKeys464 : List Nat := [17903169651223]

private def localRows464 : List LiftReceipt := [liftRows162[26]'(by decide)]

private theorem alignedRows464 :
    localRows464.map (fun row => row.record.core) = localKeys464 := by rfl

private def localPlan464 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[50]'(by decide), batch2[2]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[15]'(by decide),
  batch2[18]'(by decide), batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide), batch2[26]'(by decide), batch2[34]'(by decide),
  batch2[60]'(by decide), batch7[7]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide),
  batch10[27]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch11[1]'(by decide),
  batch11[2]'(by decide), batch11[5]'(by decide), batch11[6]'(by decide), batch11[7]'(by decide), batch11[8]'(by decide), batch11[54]'(by decide),
  batch13[27]'(by decide), batch13[32]'(by decide), batch14[3]'(by decide), batch14[4]'(by decide), batch15[9]'(by decide), batch17[22]'(by decide),
  batch20[61]'(by decide), batch29[11]'(by decide), batch32[6]'(by decide), batch34[55]'(by decide), batch39[49]'(by decide), batch41[10]'(by decide),
  batch51[49]'(by decide), batch51[51]'(by decide), batch52[23]'(by decide), batch55[29]'(by decide), batch55[30]'(by decide), batch55[31]'(by decide),
  batch55[32]'(by decide), batch55[33]'(by decide), batch55[34]'(by decide), batch55[42]'(by decide), batch56[1]'(by decide), batch56[12]'(by decide),
  batch59[34]'(by decide), batch63[33]'(by decide), batch82[20]'(by decide)
]
  ears := #[]
  accepted := localKeys464.contains
  exactCore := true

private def localIndex464 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩,
  ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩,
  ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩,
  ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩,
  ⟨17902095909463, 3, [0, 2, 3, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095910423, 3, [2, 3, 4, 9], 34⟩, ⟨17902095911439, 2, [5, 6, 7, 9], 31⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902096433687, 3, [0, 3, 5, 7], 27⟩,
  ⟨17902146175511, 3, [0, 3, 6, 9], 26⟩, ⟨17902163018263, 3, [0, 3, 4], 26⟩, ⟨17902632780431, 3, [1, 5, 7, 9], 39⟩, ⟨17902632780559, 3, [1, 5, 7, 9], 35⟩, ⟨17903169651215, 3, [1, 5, 7, 9], 45⟩, ⟨17904243393047, 3, [0, 5, 7, 9], 23⟩,
  ⟨17911222714903, 3, [0, 3, 7, 9], 35⟩, ⟨18452388594199, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19002144408087, 3, [3, 7, 8, 9], 29⟩, ⟨20101656035863, 3, [0, 8, 9], 17⟩, ⟨26698188931607, 3, [0, 3, 8], 17⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩,
  ⟨17902632786455, 3, [0, 3, 4, 9], 41⟩, ⟨17902632788631, 3, [3, 4, 6, 7], 30⟩, ⟨17902633042711, 3, [0, 5, 7, 9], 29⟩, ⟨17903169651255, 3, [0, 3, 7, 9], 41⟩, ⟨17903169651351, 3, [0, 3, 7, 9], 29⟩, ⟨17903169651479, 3, [0, 3, 7, 9], 27⟩,
  ⟨17903169653271, 3, [0, 3, 7, 9], 35⟩, ⟨17903169655319, 3, [0, 3, 7, 9], 41⟩, ⟨17903169659415, 2, [0, 3, 4, 7, 9], 29⟩, ⟨17903169913367, 3, [0, 5, 7, 9], 29⟩, ⟨17903186428439, 3, [4, 5, 9], 25⟩, ⟨17903203205655, 3, [0, 3, 7, 9], 35⟩,
  ⟨17907464618519, 3, [0, 3, 7, 9], 31⟩, ⟨17920349520407, 3, [0, 3, 7, 9], 27⟩, ⟨22300679291415, 3, [5, 7, 8, 9], 29⟩
]

private theorem localIndexSound464 : checkSeedIndex localPlan464 localIndex464 = true :=
  index_of_summary_map localPlan464 (by decide +kernel)

private def localTags464 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 395294106127908520004956990807502604067461017345897463851, 4405930526064287414664525639243177477593594828598874165,
  395485638839525080172697461577768962364307437848940576773, 383128361780254545181273641526831685288523179004985352, 287354606082962731439064445974462434692830879495290926, 383128269901191813239162166139936696227079712316194820,
  395006783583495425474737354394297665153324798347773345838, 293360008589849989175515348010221799883163116887080963, 293362930723395588238657452859918274562701173520728068, 1149475514079232319863951551428266542601831789911474180,
  396916412313429735559395508926114080854823070267448164358, 394144743149745264344687763085601939787598490932647301129, 394048906641378927716729474497875511257734697828823334919, 383128269899792550894314210867949421994801503504891912,
  4405930526062884770613077173791695008572823988505018414, 383128361468046132843647555044489697447915974632476714, 1149387734443503236912494467239932528413493674144628782, 392797830547352659252547064953910979954775220825954385926,
  394719392440029039393999189475502564940646097661809135641, 394527811497899517984966459290735118842650449007228747783, 383128269899792550894314210873993995752642428249767944, 4405930526062884770644228974238841117735567119290335278,
  4405930526062884749283120020054703468335052703512465424, 574703368098132521595179565992858455576234346342191108, 394144708073705968403017727147877308399946548470950133767, 676480970067122950407755138723722004686614311123222536,
  9488328868254436867484434240310784683666757765304614920, 87
]

private theorem localCoverage464 :
    indexedCliqueCoverage localPlan464 localIndex464 17903169651207 34977930379263 localTags464 = true := by decide +kernel

theorem localCovered464 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169651207 x) (upper : packedSubset x 34977930379263)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan464 localIndex464 localIndexSound464
    localCoverage464 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows464 kept (equal rfl ▸ correct) noClique

private def localKeys465 : List Nat := []

private def localRows465 : List LiftReceipt := []

private theorem alignedRows465 :
    localRows465.map (fun row => row.record.core) = localKeys465 := by rfl

private def localPlan465 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[50]'(by decide), batch2[2]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide),
  batch2[34]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide),
  batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch11[1]'(by decide), batch11[5]'(by decide),
  batch11[6]'(by decide), batch11[7]'(by decide), batch11[8]'(by decide), batch11[14]'(by decide), batch11[15]'(by decide), batch14[4]'(by decide),
  batch15[9]'(by decide), batch41[10]'(by decide), batch41[61]'(by decide), batch48[63]'(by decide), batch49[1]'(by decide), batch55[32]'(by decide),
  batch55[33]'(by decide), batch55[40]'(by decide), batch91[45]'(by decide), batch93[18]'(by decide), batch98[40]'(by decide)
]
  ears := #[]
  accepted := localKeys465.contains
  exactCore := true

private def localIndex465 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩,
  ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩,
  ⟨17902095910423, 3, [2, 3, 4, 9], 34⟩, ⟨17902095911439, 2, [5, 6, 7, 9], 31⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902632780559, 3, [1, 5, 7, 9], 35⟩,
  ⟨17903169651215, 3, [1, 5, 7, 9], 45⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901559173783, 3, [0, 3, 5, 9], 33⟩, ⟨17902096040503, 3, [0, 3, 7, 9], 41⟩, ⟨17902096048663, 3, [0, 4, 5, 9], 31⟩, ⟨17903169653271, 3, [0, 3, 7, 9], 35⟩,
  ⟨17903169655319, 3, [0, 3, 7, 9], 41⟩, ⟨17903169782295, 3, [0, 3, 7, 9], 29⟩, ⟨17902632911767, 3, [0, 3, 5, 9], 31⟩, ⟨17903169782423, 3, [0, 3, 7, 9], 31⟩, ⟨17903170044439, 3, [0, 5, 7, 9], 37⟩
]

private theorem localIndexSound465 : checkSeedIndex localPlan465 localIndex465 = true :=
  index_of_summary_map localPlan465 (by decide +kernel)

private def localTags465 : Array Nat :=
  #[
  395288087571728012083546373867490996656925910740937408522, 392899580383289614250159386841387262843070838935572385820, 383128361557247093143716674657699248300545391837253640, 4405930526062884749283120099264806805779472229754798126,
  392989392489960895338485940565767965619780265844187074581, 383128361512655449735147982912220791609183215731281936, 4405930526064280608918208739686782292073638639938961454, 4405930526064281289373904347534477838623695432540098590,
  670475568406283484720369914144814297199129028434333698, 772251711149689375315622502965542966214134943359107080, 766258092557269324936327964614601651528747420135718915, 287354697516007815909292917588767224461302344116862979,
  287354606081560066311760018684421282615992387258679300, 383128269901189771581306718518899709377459720381399044, 383128269899792572219397010360083187299046890041573422, 4405930526062884770597497114089589955113728710512148526,
  293354161825075328813801346458600567070663918767575047, 383128361378843832614258904355273752262290843301183492, 766395473800374604957423184785674825794032664247337006, 383128269899792550894309531554941896553966333233201155,
  4405930526062884770576728560480750758714307460662951982, 4405930526062884749283119306992778359218711957393444873, 51042869400924782092382382234248474726404
]

private theorem localCoverage465 :
    indexedCliqueCoverage localPlan465 localIndex465 17903169782279 34977930510335 localTags465 = true := by decide +kernel

theorem localCovered465 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169782279 x) (upper : packedSubset x 34977930510335)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan465 localIndex465 localIndexSound465
    localCoverage465 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows465 kept (equal rfl ▸ correct) noClique

private def localKeys466 : List Nat := [17903169618447]

private def localRows466 : List LiftReceipt := [liftRows162[27]'(by decide)]

private theorem alignedRows466 :
    localRows466.map (fun row => row.record.core) = localKeys466 := by rfl

private def localPlan466 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[45]'(by decide), batch1[13]'(by decide), batch1[22]'(by decide), batch1[30]'(by decide), batch10[6]'(by decide),
  batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[28]'(by decide),
  batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch10[46]'(by decide), batch10[47]'(by decide),
  batch10[49]'(by decide), batch10[50]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide), batch10[54]'(by decide), batch10[56]'(by decide),
  batch10[60]'(by decide), batch11[51]'(by decide), batch12[62]'(by decide), batch13[19]'(by decide), batch15[5]'(by decide), batch15[8]'(by decide),
  batch15[10]'(by decide), batch17[19]'(by decide), batch18[61]'(by decide), batch31[47]'(by decide), batch37[23]'(by decide), batch48[26]'(by decide),
  batch48[32]'(by decide), batch48[35]'(by decide), batch48[37]'(by decide), batch48[38]'(by decide), batch48[39]'(by decide), batch48[40]'(by decide),
  batch48[41]'(by decide), batch55[26]'(by decide), batch55[27]'(by decide), batch55[28]'(by decide), batch61[39]'(by decide), batch63[32]'(by decide)
]
  ears := #[]
  accepted := localKeys466.contains
  exactCore := true

private def localIndex466 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26698188866063, 3, [2, 9], 19⟩, ⟨17902095843935, 2, [0, 1, 4, 5, 9], 30⟩,
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846031, 3, [7, 8, 9], 33⟩,
  ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095876639, 3, [7, 8, 9], 32⟩, ⟨17902095876655, 2, [0, 1, 3, 7, 9], 29⟩,
  ⟨17902095876687, 3, [1, 3, 7, 9], 35⟩, ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩,
  ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902096400911, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902112653839, 3, [5, 6, 9], 26⟩, ⟨17902129431055, 3, [1, 3, 7, 9], 41⟩, ⟨17903169587727, 3, [1, 6, 7, 9], 40⟩, ⟨17903169618455, 3, [0, 5, 7, 9], 35⟩,
  ⟨17903169847823, 3, [1, 2, 7, 9], 29⟩, ⟨17904243360271, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17906390843919, 3, [1, 3, 7, 9], 41⟩, ⟨19001607504399, 2, [2, 3, 5, 7, 9], 17⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨17902095845199, 3, [1, 2, 7, 9], 47⟩,
  ⟨17902095848271, 3, [1, 6, 7, 9], 47⟩, ⟨17902095849231, 3, [1, 6, 7, 9], 46⟩, ⟨17902095876943, 3, [1, 2, 7, 9], 37⟩, ⟨17902095877711, 3, [1, 2, 7, 9], 39⟩, ⟨17902095877903, 3, [1, 4, 5, 9], 33⟩, ⟨17902095880783, 3, [1, 6, 7, 9], 39⟩,
  ⟨17902095880975, 3, [1, 6, 7, 9], 47⟩, ⟨17903169618703, 3, [1, 2, 7, 9], 37⟩, ⟨17903169619471, 3, [1, 2, 7, 9], 39⟩, ⟨17903169622543, 3, [1, 6, 7, 9], 39⟩, ⟨17911222682127, 3, [1, 3, 7, 9], 35⟩, ⟨17919275745807, 3, [1, 5, 7, 9], 23⟩
]

private theorem localIndexSound466 : checkSeedIndex localPlan466 localIndex466 = true :=
  index_of_summary_map localPlan466 (by decide +kernel)

private def localTags466 : Array Nat :=
  #[
  478910794517729188797124507856258063912316889633325066, 3831295851486814617343983044943342565509482891107762189, 395389903175574531912432064838684022445020090990661861417, 4405930526064281289436532788878346734034917967834189855,
  394330326088218548110879450100627802428929619499042934806, 383128361178140188151034823497240573773061693628682260, 670475569723403893566012230462082159786124665221742638, 772295556042704086013454251551206405872446080788135944,
  766258092601869454203921527143819142339642247713390595, 287354698073532230672796152081039612052382057763176451, 4405930526062884749282794308122011929547581729954201604, 394330326088218548089549493897636014614781604785416835101,
  394138764145610311982254375604535740807291591004287864843, 393282663255450895280258731235261223253848581031602622474, 4405930526064285372860961039108201124061064043744854087, 287354606081592754697342265762191435339473633741115414,
  383128269901187389651468943676468914410011844424892420, 4405930526062884749282794308122010821614785618170478638, 393085173461265013392133339156449222766837841688603136023, 392989392489960895338485615334182680086326780737823641620,
  394240472968492075816732698127260389417739729827820408871, 4405930526064290817332101102396803089398008485073256519, 393085173461265013413432138329950854566031822268221689865, 383128269899824558876117951007089923811123577299079182,
  394521888030826784196843962356364228667268143091603079214, 393570009092366524103006757710223989325514922450131030029, 393282664716952532611161649433990668907546252820328218627, 6892969898140625277605051105283
]

private theorem localCoverage466 :
    indexedCliqueCoverage localPlan466 localIndex466 17903169618439 34977930346495 localTags466 = true := by decide +kernel

theorem localCovered466 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169618439 x) (upper : packedSubset x 34977930346495)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan466 localIndex466 localIndexSound466
    localCoverage466 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows466 kept (equal rfl ▸ correct) noClique

private def localKeys467 : List Nat := []

private def localRows467 : List LiftReceipt := []

private theorem alignedRows467 :
    localRows467.map (fun row => row.record.core) = localKeys467 := by rfl

private def localPlan467 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide),
  batch10[30]'(by decide), batch10[37]'(by decide), batch10[50]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide), batch10[54]'(by decide),
  batch10[56]'(by decide), batch10[60]'(by decide), batch11[13]'(by decide), batch14[12]'(by decide), batch15[8]'(by decide), batch48[41]'(by decide),
  batch48[51]'(by decide), batch48[55]'(by decide), batch48[60]'(by decide), batch48[61]'(by decide), batch55[39]'(by decide)
]
  ears := #[]
  accepted := localKeys467.contains
  exactCore := true

private def localIndex467 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩,
  ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩,
  ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902632847887, 3, [1, 4, 7, 9], 42⟩, ⟨17903169618455, 3, [0, 5, 7, 9], 35⟩, ⟨17902095880975, 3, [1, 6, 7, 9], 47⟩,
  ⟨17902095976207, 3, [1, 4, 5, 9], 41⟩, ⟨17902095979023, 3, [5, 6, 7, 9], 43⟩, ⟨17902096007951, 3, [1, 5, 7, 9], 43⟩, ⟨17902096008719, 3, [1, 4, 5, 9], 39⟩, ⟨17903169749519, 3, [1, 5, 7, 9], 41⟩
]

private theorem localIndexSound467 : checkSeedIndex localPlan467 localIndex467 = true :=
  index_of_summary_map localPlan467 (by decide +kernel)

private def localTags467 : Array Nat :=
  #[
  293361469355562728526922988024299866758410306264432650, 383128361267340446903972709586058624274500896764592132, 383128361378843492331891983416810287731947153130127406, 670475569723400150428822318987775096894259834716160046,
  772259018256462616256662304842063323573657536561348616, 766258092445760494708171034829970888180117227010523139, 287354697582912093199086312644155214868250140279570435, 4405930526062884749282794308122011929545611379347423236,
  393276735403873249499428129761859741267177597563185336336, 393085173461265013392133012023361440559902220642758627337, 392707968658616362972956841877963607254461563339335208964, 4405930526064280949133075801464292996277331971136684103,
  287354606081592754660995316242659985032046630452662283, 383128269901185347900152152601805030246842897089298436, 4405930526062884749282794308122010821614785592400281646, 392510487633440305070248957278241027954247699684767633420,
  392414706662136187016601235198988015847773528203825713161, 393186873515136953241193825323960168003411357090797785102, 293338085240162453286109236500833533139502365328867399, 383128361200435489049445472653743762455474199090561028,
  383128361155833658370017305432208861383211498512449582, 2748592750615051960366
]

private theorem localCoverage467 :
    indexedCliqueCoverage localPlan467 localIndex467 17903169749511 34977930477567 localTags467 = true := by decide +kernel

theorem localCovered467 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169749511 x) (upper : packedSubset x 34977930477567)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan467 localIndex467 localIndexSound467
    localCoverage467 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows467 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys468 : List Nat := []

private def localRows468 : List LiftReceipt := []

private theorem alignedRows468 :
    localRows468.map (fun row => row.record.core) = localKeys468 := by rfl

private def localPlan468 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch10[12]'(by decide), batch10[22]'(by decide),
  batch10[24]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch10[50]'(by decide),
  batch10[51]'(by decide), batch10[52]'(by decide), batch10[54]'(by decide), batch10[56]'(by decide), batch10[60]'(by decide), batch11[1]'(by decide),
  batch11[5]'(by decide), batch11[7]'(by decide), batch11[8]'(by decide), batch14[4]'(by decide), batch15[8]'(by decide), batch15[9]'(by decide)
]
  ears := #[]
  accepted := localKeys468.contains
  exactCore := true

private def localIndex468 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩,
  ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩,
  ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩,
  ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095911439, 2, [5, 6, 7, 9], 31⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902632780559, 3, [1, 5, 7, 9], 35⟩, ⟨17903169618455, 3, [0, 5, 7, 9], 35⟩, ⟨17903169651215, 3, [1, 5, 7, 9], 45⟩
]

private theorem localIndexSound468 : checkSeedIndex localPlan468 localIndex468 = true :=
  index_of_summary_map localPlan468 (by decide +kernel)

private def localTags468 : Array Nat :=
  #[
  394527839266430627272121579448822710193785787084486344721, 293346854272287183902149081751441366383585059127164931, 293354161735872348019678853892457695134698170022232068, 574789686053815249498594282342298354041635912184365060,
  394240484660505174463956369226007615316877514406541918215, 676466354983847405782981232437489447682479525229428744, 772259018011154419072825450282752386467855564550635528, 383128269899792550894309531518674029731244139490836483,
  4405930526062884770555959689959261505257535875291938862, 4405930526062884749283118990084964005439820099916402701, 392510487633440305070248956406727613519881142268259143682, 383128361490349940583480466632196586092030809470341127,
  766258003220478636201086388418062162776446318981021742, 287354697426804154550436583145697350833954789764890627, 383128269899792550894309531446064638238982632790425604, 4405930526062884770607882024719309667428140085937111086,
  4405930526062884749283119306987942655940253440694554629, 392702049576048541177543750577403027310476860593972252673, 383128361468047153690748317859880087571737857355091980, 4405930526064278907397335900965233595001461049592774702,
  287354608179227675875502921899246971617498532097363973, 9428329053157216147949547814916
]

private theorem localCoverage468 :
    indexedCliqueCoverage localPlan468 localIndex468 17903169683975 34977930543103 localTags468 = true := by decide +kernel

theorem localCovered468 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903169683975 x) (upper : packedSubset x 34977930543103)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan468 localIndex468 localIndexSound468
    localCoverage468 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows468 kept (equal rfl ▸ correct) noClique

private def localKeys469 : List Nat := [17903177974287, 17903177974295, 17903177974319, 17903177974327, 17905325457935, 17905325457943, 17905325457967]

private def localRows469 : List LiftReceipt := [liftRows162[31]'(by decide), liftRows162[28]'(by decide), liftRows163[1]'(by decide), liftRows162[30]'(by decide), liftRows163[0]'(by decide), liftRows162[29]'(by decide), liftRows163[2]'(by decide)]

private theorem alignedRows469 :
    localRows469.map (fun row => row.record.core) = localKeys469 := by rfl

private def localPlan469 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[45]'(by decide), batch1[13]'(by decide), batch1[22]'(by decide), batch1[30]'(by decide), batch1[31]'(by decide),
  batch3[2]'(by decide), batch3[30]'(by decide), batch6[1]'(by decide), batch6[9]'(by decide), batch6[24]'(by decide), batch6[29]'(by decide),
  batch6[30]'(by decide), batch6[57]'(by decide), batch10[6]'(by decide), batch10[12]'(by decide), batch10[13]'(by decide), batch10[15]'(by decide),
  batch10[27]'(by decide), batch10[29]'(by decide), batch10[37]'(by decide), batch10[41]'(by decide), batch11[26]'(by decide), batch11[27]'(by decide),
  batch11[35]'(by decide), batch11[40]'(by decide), batch11[41]'(by decide), batch12[35]'(by decide), batch12[40]'(by decide), batch12[42]'(by decide),
  batch12[47]'(by decide), batch12[50]'(by decide), batch12[54]'(by decide), batch13[8]'(by decide), batch13[9]'(by decide), batch13[26]'(by decide),
  batch13[27]'(by decide), batch14[45]'(by decide), batch14[47]'(by decide), batch14[63]'(by decide), batch15[0]'(by decide), batch15[2]'(by decide),
  batch15[10]'(by decide), batch15[14]'(by decide), batch15[26]'(by decide), batch16[34]'(by decide), batch16[35]'(by decide), batch17[32]'(by decide),
  batch18[16]'(by decide), batch18[23]'(by decide), batch18[34]'(by decide), batch19[24]'(by decide), batch20[20]'(by decide), batch20[31]'(by decide),
  batch20[43]'(by decide), batch20[44]'(by decide), batch20[54]'(by decide), batch21[50]'(by decide), batch22[5]'(by decide), batch28[58]'(by decide),
  batch29[16]'(by decide), batch31[39]'(by decide), batch31[55]'(by decide), batch31[56]'(by decide), batch34[5]'(by decide), batch34[35]'(by decide),
  batch34[42]'(by decide), batch37[23]'(by decide), batch37[24]'(by decide), batch39[23]'(by decide), batch39[45]'(by decide), batch39[62]'(by decide),
  batch44[0]'(by decide), batch44[10]'(by decide), batch44[19]'(by decide), batch48[32]'(by decide), batch49[30]'(by decide), batch49[31]'(by decide),
  batch49[32]'(by decide), batch49[36]'(by decide), batch49[39]'(by decide), batch49[40]'(by decide), batch49[51]'(by decide), batch50[1]'(by decide),
  batch50[8]'(by decide), batch50[33]'(by decide), batch50[34]'(by decide), batch53[30]'(by decide), batch55[25]'(by decide), batch55[53]'(by decide),
  batch55[54]'(by decide), batch55[55]'(by decide), batch55[57]'(by decide), batch55[58]'(by decide), batch55[59]'(by decide), batch55[61]'(by decide),
  batch55[62]'(by decide), batch56[7]'(by decide), batch56[8]'(by decide), batch56[9]'(by decide), batch56[14]'(by decide), batch56[20]'(by decide),
  batch57[27]'(by decide), batch57[29]'(by decide), batch57[30]'(by decide), batch59[3]'(by decide), batch59[4]'(by decide), batch59[6]'(by decide),
  batch59[33]'(by decide), batch59[37]'(by decide), batch59[38]'(by decide), batch61[28]'(by decide), batch61[41]'(by decide), batch62[36]'(by decide),
  batch63[5]'(by decide), batch63[6]'(by decide), batch82[15]'(by decide), batch82[26]'(by decide), batch90[47]'(by decide), batch92[2]'(by decide),
  batch92[3]'(by decide), batch93[24]'(by decide), batch93[25]'(by decide), batch93[26]'(by decide), batch93[27]'(by decide), batch93[28]'(by decide)
]
  ears := #[]
  accepted := localKeys469.contains
  exactCore := true

private def localIndex469 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26698188866063, 3, [2, 9], 19⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩,
  ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨17901567370007, 3, [0, 4, 6, 9], 33⟩, ⟨17901567623831, 3, [3, 4, 5, 9], 29⟩, ⟨17901567887895, 3, [3, 5, 6, 9], 29⟩,
  ⟨17901567889943, 3, [0, 3, 5, 9], 33⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17902095843935, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844127, 3, [1, 4, 5, 9], 42⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩,
  ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095852087, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902096106031, 3, [1, 4, 7, 9], 39⟩, ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩,
  ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902096368175, 2, [1, 3, 4, 5, 9], 26⟩, ⟨17902096368183, 3, [0, 1, 3, 9], 31⟩, ⟨17902104232527, 3, [0, 1, 3, 9], 31⟩, ⟨17902104234511, 3, [6, 7, 9], 33⟩, ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩,
  ⟨17902104756751, 3, [1, 7, 8, 9], 35⟩, ⟨17902112621111, 3, [1, 6, 9], 21⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩, ⟨17902129398319, 3, [1, 6, 7, 9], 39⟩, ⟨17902129398327, 3, [0, 1, 3, 9], 39⟩, ⟨17902146175503, 2, [1, 5, 6, 9], 24⟩,
  ⟨17902146175511, 3, [0, 3, 6, 9], 26⟩, ⟨17902649492119, 2, [3, 4, 5, 8, 9], 25⟩, ⟨17902649494039, 3, [4, 6, 8, 9], 30⟩, ⟨17903169585695, 3, [0, 1, 9], 35⟩, ⟨17903169585751, 3, [0, 3, 7, 9], 35⟩, ⟨17903169585935, 3, [1, 3, 7, 9], 35⟩,
  ⟨17903169847823, 3, [1, 2, 7, 9], 29⟩, ⟨17903203140111, 3, [1, 2, 7, 9], 25⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903714845335, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17903714845463, 3, [0, 7, 8, 9], 33⟩, ⟨17904780200471, 3, [0, 4, 7, 9], 24⟩,
  ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17905879106071, 3, [0, 5, 6, 9], 37⟩, ⟨17908009812503, 3, [0, 7, 9], 23⟩, ⟨17910165684791, 3, [0, 1, 6, 9], 29⟩, ⟨17910174073367, 3, [0, 4, 8, 9], 34⟩,
  ⟨17910685778479, 3, [1, 4, 7, 9], 39⟩, ⟨17910685778487, 3, [0, 1, 3, 9], 23⟩, ⟨17910694167055, 3, [1, 7, 8, 9], 26⟩, ⟨17918755619383, 3, [0, 4, 7], 26⟩, ⟨17919275713079, 3, [0, 1, 3, 9], 23⟩, ⟨18451851657783, 3, [2, 7, 9], 21⟩,
  ⟨18452396917271, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001607471671, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19001615860239, 2, [1, 3, 5, 9], 17⟩, ⟨19001615860247, 3, [0, 3, 8, 9], 32⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨20101119099447, 2, [0, 1, 3, 6, 9], 16⟩,
  ⟨20101127488023, 3, [0, 6, 8, 9], 20⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨22300142354999, 2, [0, 1, 3, 7, 9], 15⟩, ⟨26697660383799, 3, [0, 1, 8, 9], 17⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26699262607895, 2, [0, 6, 7, 8, 9], 14⟩,
  ⟨17901567363767, 3, [0, 3, 6, 9], 47⟩, ⟨17901567365815, 3, [0, 3, 4, 9], 33⟩, ⟨17901567373975, 2, [0, 3, 4, 6, 9], 29⟩, ⟨17902095848271, 3, [1, 6, 7, 9], 47⟩, ⟨17902104232631, 3, [0, 7, 8, 9], 43⟩, ⟨17902104232655, 3, [1, 7, 8, 9], 39⟩,
  ⟨17902104232783, 3, [1, 7, 8, 9], 39⟩, ⟨17902104234551, 3, [0, 7, 8, 9], 45⟩, ⟨17902104236599, 3, [0, 7, 8, 9], 43⟩, ⟨17902104236815, 3, [1, 7, 8, 9], 47⟩, ⟨17902104757015, 3, [0, 3, 5, 9], 33⟩, ⟨17902121009711, 3, [0, 1, 3, 4], 37⟩,
  ⟨17902129400471, 3, [0, 3, 5, 6], 36⟩, ⟨17902171341591, 3, [0, 6, 9], 30⟩, ⟨17902171343383, 3, [0, 3, 6, 9], 25⟩, ⟨17902641365783, 3, [0, 7, 8, 9], 29⟩, ⟨17903169597975, 3, [0, 3, 4, 9], 31⟩, ⟨17903177974415, 3, [1, 7, 8, 9], 39⟩,
  ⟨17903177974423, 3, [0, 7, 8, 9], 23⟩, ⟨17903177974551, 3, [0, 3, 9], 15⟩, ⟨17903177976343, 3, [0, 7, 8, 9], 23⟩, ⟨17903177978383, 3, [1, 7, 8, 9], 31⟩, ⟨17903177978391, 3, [0, 6, 7, 9], 27⟩, ⟨17903178236439, 3, [0, 7, 8, 9], 39⟩,
  ⟨17903178498583, 3, [0, 7, 8, 9], 31⟩, ⟨17903194751503, 3, [1, 4, 8], 21⟩, ⟨17903194751511, 3, [0, 4, 8], 21⟩, ⟨17903203140247, 3, [0, 3, 5, 9], 27⟩, ⟨17903211528727, 3, [0, 7, 8, 9], 31⟩, ⟨17903245083159, 2, [0, 6, 7, 8, 9], 24⟩,
  ⟨17904260104759, 3, [1, 6, 7, 9], 37⟩, ⟨17904268493327, 3, [0, 6, 7, 9], 37⟩, ⟨17904268493335, 3, [0, 1, 3, 4], 37⟩, ⟨17906399199791, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17906399199799, 3, [0, 7, 9], 23⟩, ⟨17906407588367, 3, [5, 6, 9], 25⟩,
  ⟨17907464553239, 3, [0, 3, 7, 9], 29⟩, ⟨17907472941583, 3, [1, 3, 7, 9], 45⟩, ⟨17907472941591, 3, [0, 3, 7, 9], 41⟩, ⟨17911231038231, 3, [0, 7, 8, 9], 36⟩, ⟨17911767908887, 3, [0, 7, 8, 9], 27⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩,
  ⟨17919284101647, 3, [1, 7, 9], 27⟩, ⟨17919284101655, 3, [0, 7, 8, 9], 37⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨22300687614487, 3, [0, 7, 8, 9], 19⟩, ⟨17902104234903, 3, [0, 3, 4, 5], 35⟩, ⟨17902641109655, 3, [0, 3, 6, 9], 35⟩,
  ⟨17902641109783, 3, [0, 3, 6, 9], 36⟩, ⟨17903177974679, 3, [0, 7, 8, 9], 31⟩, ⟨17903177976599, 3, [0, 7, 8, 9], 35⟩, ⟨17903177978383, 3, [0, 1, 3, 9], 33⟩, ⟨17903177978647, 3, [0, 6, 7, 9], 39⟩, ⟨17903177980439, 3, [0, 3, 6, 9], 29⟩
]

private theorem localIndexSound469 : checkSeedIndex localPlan469 localIndex469 = true :=
  index_of_summary_map localPlan469 (by decide +kernel)

private def localTags469 : Array Nat :=
  #[
  1819864762097626364784643439009141756063592405925625867, 4118643150060188369397556847851211903877053527262560280, 3256601254609100839645556377531631246333528188779954223, 403339744255196086699490970893577274100738416322598666279,
  397113970890696072930435998300842488750270711416585654384, 2490341791983227017628437842874369273261701113443586152, 398838051665715208255104928767663819636929612577872281631, 2969248110029154284475914830208205321191154844134346817,
  394527845203514846812278829762039378146222914809070944288, 3160818821779622307883271846162057882137265992552943637, 392516497419495976926924460218154097219638781943394795554, 4501768496800599000376152045404177440928890347863937138,
  2490341883752181202814730529500580406719777604091711492, 392324906247457103432880640190638649780927895670316072991, 3831295851486814617343983044943342565509482891107762189, 402381925774282398404367497138956267503086852860298264617,
  392612285698329181756997583214982049444615318664883798048, 396060302745070530263220395116337968586219578108256849982, 3065036388862362857052744223633632370134420816694345731, 398359139594570438089954285354121913972042513928375369761,
  393953134531344236894838534953465187932526247419655032892, 2298771080231360411963252728277938890506191249573740548, 399604241066602796061785544006102699971571641655701930009, 383128269899792572593243023042320502739391511215149145,
  287354699010170674940787663733272012310530937684754478, 478972085685111491453983000340980918803912758202859524, 293386316600540463966568830413604174189440214368387085, 1819864762097626364784643439009141757237361157803474948,
  404195766132542707636561313212758054216222817258793992216, 383128361378882624586338794101138492111766747267665940, 574703367429109825382855435100997582164846031558672430, 2490341791983227017628437837893518433516408450903965703,
  293370239771721694967004080094900548472103223764451359, 1819864762097626364784643439009141757219909700657479684, 393378489625498478068067547592309272695495494989961035800, 287354606082958308375472327203321559171713867635626079,
  383128269901190112019442545213408001608263611492204548, 1245159935487556992208201850657653875583639649715683374, 772261943690518504702336634650003598884769911971577874, 396150164542996791108849706072827564760141706912866762755,
  394048924179398575687564168582009544086143670077385543698, 102
]

private theorem localCoverage469 :
    indexedCliqueCoverage localPlan469 localIndex469 17903177974279 34977938701311 localTags469 = true := by decide +kernel

theorem localCovered469 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903177974279 x) (upper : packedSubset x 34977938701311)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan469 localIndex469 localIndexSound469
    localCoverage469 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows469 kept (equal rfl ▸ correct) noClique

private def localKeys470 : List Nat := []

private def localRows470 : List LiftReceipt := []

private theorem alignedRows470 :
    localRows470.map (fun row => row.record.core) = localKeys470 := by rfl

private def localPlan470 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch10[6]'(by decide), batch10[12]'(by decide), batch10[17]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide),
  batch10[27]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch12[39]'(by decide),
  batch48[25]'(by decide), batch48[26]'(by decide), batch48[34]'(by decide), batch48[35]'(by decide), batch55[18]'(by decide), batch55[19]'(by decide),
  batch55[56]'(by decide)
]
  ears := #[]
  accepted := localKeys470.contains
  exactCore := true

private def localIndex470 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095843935, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844895, 2, [1, 4, 6, 7, 9], 30⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩,
  ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902104233495, 3, [0, 3, 6, 9], 32⟩,
  ⟨17902095845071, 3, [1, 2, 7, 9], 47⟩, ⟨17902095845199, 3, [1, 2, 7, 9], 47⟩, ⟨17902095849039, 2, [1, 3, 6, 7, 9], 31⟩, ⟨17902095849231, 3, [1, 6, 7, 9], 46⟩, ⟨17903169586831, 3, [1, 2, 7, 9], 47⟩, ⟨17903169586959, 3, [1, 2, 7, 9], 47⟩,
  ⟨17903177975311, 3, [1, 3, 4, 9], 33⟩
]

private theorem localIndexSound470 : checkSeedIndex localPlan470 localIndex470 = true :=
  index_of_summary_map localPlan470 (by decide +kernel)

private def localTags470 : Array Nat :=
  #[
  392516433022102363702351035047519200448300257926953304075, 293352700078129800727046288216950693272318859674910723, 394042921882558992250788324216215106608066654118456721412, 393474217890550944733038933595234474802696763850384150528,
  293332239367403330305014601711266784443542358152577095, 383128361267338405209771183955277844025448905501966340, 392324865233487575549185633486878373228218995064143347758, 766258001078214300603934948751868053021577162244227173,
  287354697426805855962271187838014686156269297105895427, 287354606082954224395147434068789649023947812824285188, 127152851617422760753568804179053533935422290132996
]

private theorem localCoverage470 :
    indexedCliqueCoverage localPlan470 localIndex470 17903177975303 34977938702335 localTags470 = true := by decide +kernel

theorem localCovered470 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903177975303 x) (upper : packedSubset x 34977938702335)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan470 localIndex470 localIndexSound470
    localCoverage470 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows470 kept (equal rfl ▸ correct) noClique

private def localKeys471 : List Nat := []

private def localRows471 : List LiftReceipt := []

private theorem alignedRows471 :
    localRows471.map (fun row => row.record.core) = localKeys471 := by rfl

private def localPlan471 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[23]'(by decide), batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide),
  batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch11[13]'(by decide), batch11[14]'(by decide),
  batch11[15]'(by decide), batch11[18]'(by decide), batch12[45]'(by decide), batch44[45]'(by decide), batch55[60]'(by decide)
]
  ears := #[]
  accepted := localKeys471.contains
  exactCore := true

private def localIndex471 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩,
  ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩,
  ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902095975959, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902104363535, 3, [5, 6, 7, 9], 39⟩, ⟨17901567493015, 3, [0, 3, 5, 9], 35⟩, ⟨17903178105367, 3, [0, 7, 8, 9], 35⟩
]

private theorem localIndexSound471 : checkSeedIndex localPlan471 localIndex471 = true :=
  index_of_summary_map localPlan471 (by decide +kernel)

private def localTags471 : Array Nat :=
  #[
  293349777342464081303577358545638136494253058804088842, 383128361334244724193766104641446559338401743506374660, 383128361289641532384870253666057804765176015296069678, 670475569723400490716381536784773387897397745633919022,
  772254633863054349540560809489199192329999451548745736, 766258092468062941318536262663823941774235670927376387, 287354697582913114046187075459545531205940565676130307, 4405930526062884749282794308122011929545892858619101188,
  393851421231697957821312509976275314354397035473420685328, 393372516375177367553075202090953332549884069225890517004, 392803751091422118357507156770846543275880601040707588101, 4405930526064280608866285771101434015788316028356132935,
  287354606081592754666188088470169898246602688045649936, 383128269901186028480462885054336439881930737474994180, 4405930526062884749282794308122010821614785596695314478, 392606268604744423123896353650526481146986135134902554637,
  392510487633440305070248631888188536967655287360195858444, 393282655947942708625744140216837059358838833498877530122, 4405930526064280608829939693091690222388602554051592263, 392702049576048541198811397395871255733034266541979209732,
  383128269899824558725540945968767351262051216031944712, 393564078317785603660369995464395285427506431114468196398, 392995315957033629126607786556611206153091388856053469191, 392803752552923755688410074969582033595568426747842265091,
  6892969898048390149861619793923
]

private theorem localCoverage471 :
    indexedCliqueCoverage localPlan471 localIndex471 17903178105351 34977938833407 localTags471 = true := by decide +kernel

theorem localCovered471 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903178105351 x) (upper : packedSubset x 34977938833407)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan471 localIndex471 localIndexSound471
    localCoverage471 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows471 kept (equal rfl ▸ correct) noClique

private def localKeys472 : List Nat := [17903178039831]

private def localRows472 : List LiftReceipt := [liftRows163[3]'(by decide)]

private theorem alignedRows472 :
    localRows472.map (fun row => row.record.core) = localKeys472 := by rfl

private def localPlan472 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide),
  batch6[19]'(by decide), batch7[53]'(by decide), batch9[50]'(by decide), batch10[37]'(by decide), batch11[1]'(by decide), batch11[5]'(by decide),
  batch11[8]'(by decide), batch12[42]'(by decide), batch12[44]'(by decide), batch16[39]'(by decide), batch20[61]'(by decide), batch29[11]'(by decide),
  batch31[5]'(by decide), batch34[10]'(by decide), batch39[49]'(by decide), batch41[10]'(by decide), batch49[46]'(by decide), batch51[49]'(by decide),
  batch53[32]'(by decide), batch54[45]'(by decide), batch55[32]'(by decide), batch55[33]'(by decide), batch55[62]'(by decide), batch59[34]'(by decide),
  batch62[40]'(by decide), batch82[20]'(by decide), batch93[29]'(by decide), batch93[30]'(by decide)
]
  ears := #[]
  accepted := localKeys472.contains
  exactCore := true

private def localIndex472 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩,
  ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩, ⟨17901634535959, 3, [3, 6, 8, 9], 25⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩,
  ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17902104297999, 3, [5, 6, 7, 9], 43⟩, ⟨17903714910743, 3, [0, 7, 9], 31⟩, ⟨17911222714903, 3, [0, 3, 7, 9], 35⟩, ⟨18452388594199, 2, [0, 1, 7, 8, 9], 18⟩,
  ⟨19001079054871, 3, [0, 3, 8, 9], 36⟩, ⟨20100590682647, 2, [0, 3, 4, 6, 8], 16⟩, ⟨26698188931607, 3, [0, 3, 8], 17⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17902104298039, 3, [0, 7, 8, 9], 45⟩, ⟨17902632786455, 3, [0, 3, 4, 9], 41⟩,
  ⟨17902641431063, 3, [4, 5, 7, 9], 29⟩, ⟨17902674723351, 3, [0, 5, 8, 9], 27⟩, ⟨17903169653271, 3, [0, 3, 7, 9], 35⟩, ⟨17903169655319, 3, [0, 3, 7, 9], 41⟩, ⟨17903178498583, 3, [0, 7, 8, 9], 31⟩, ⟨17907464618519, 3, [0, 3, 7, 9], 31⟩,
  ⟨17918747296279, 3, [0, 7, 8, 9], 29⟩, ⟨22300679291415, 3, [5, 7, 8, 9], 29⟩, ⟨17903178039959, 3, [0, 7, 8, 9], 35⟩, ⟨17903178040087, 3, [0, 7, 8, 9], 35⟩
]

private theorem localIndexSound472 : checkSeedIndex localPlan472 localIndex472 = true :=
  index_of_summary_map localPlan472 (by decide +kernel)

private def localTags472 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 393091114557323532717268089878918918204706103768982159403, 393665826601211575429227434485476424402009263098103795737,
  676473662915748219069654090556876655864107219860783112, 772248787499693102752398024480460910196159642509443080, 4405930526062884749282794308193412985514350099145424899, 394905011916043256411433874032823425187736705102108168219,
  392606268604744423123896028577381804956894472436837453833, 393186877899641865233902579935009830430535213468187037706, 383128361200443655826251575176866882293676427570839623, 4405930526064277886659273372179074585076779125663465518,
  4405930526064277886534658247574238721992029625869799445, 766258001078234398037962455624560864001172959201202176, 287354697404511235846345141588821271736444259729145859, 392899533524227873742057471658778854132569165023106957316,
  9775654244124842312393075235578089964622181710159937539, 383128361311940235889199351176812742790162167968301067, 4405930526064279587962069742842160521750675883064361006, 4405930526064279247658933634469557747861928856613752837,
  766258001078234398058731801515025203043970131606245376, 287354697516008836756393680404157614585406114398208003, 287354606082954904965073572804251403401974651961606148, 9679877657347936996652963780577155702347511089683365892,
  4405930526064277886550235138149843204877621114589020172, 392797830547352659252448409649807405430282051931544621061, 392318925690832068984211425966138446267608183174962024454, 373668646918
]

private theorem localCoverage472 :
    indexedCliqueCoverage localPlan472 localIndex472 17903178039815 34977938767871 localTags472 = true := by decide +kernel

theorem localCovered472 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903178039815 x) (upper : packedSubset x 34977938767871)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan472 localIndex472 localIndexSound472
    localCoverage472 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows472 kept (equal rfl ▸ correct) noClique

private def localKeys473 : List Nat := []

private def localRows473 : List LiftReceipt := []

private theorem alignedRows473 :
    localRows473.map (fun row => row.record.core) = localKeys473 := by rfl

private def localPlan473 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide), batch6[19]'(by decide),
  batch10[37]'(by decide), batch11[1]'(by decide), batch11[5]'(by decide), batch11[8]'(by decide), batch11[15]'(by decide), batch12[44]'(by decide),
  batch41[10]'(by decide), batch44[45]'(by decide), batch55[32]'(by decide), batch55[33]'(by decide), batch55[60]'(by decide)
]
  ears := #[]
  accepted := localKeys473.contains
  exactCore := true

private def localIndex473 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902104297999, 3, [5, 6, 7, 9], 43⟩,
  ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901567493015, 3, [0, 3, 5, 9], 35⟩, ⟨17903169653271, 3, [0, 3, 7, 9], 35⟩, ⟨17903169655319, 3, [0, 3, 7, 9], 41⟩, ⟨17903178105367, 3, [0, 7, 8, 9], 35⟩
]

private theorem localIndexSound473 : checkSeedIndex localPlan473 localIndex473 = true :=
  index_of_summary_map localPlan473 (by decide +kernel)

private def localTags473 : Array Nat :=
  #[
  293345392837552088594822747491139987645194091006459914, 383128361289643233796704858358375122792260595564281860, 383128361222736574530343016733742942950371468042371118, 670475569723399469879665367686452653030636430102102062,
  772247326332566949827439167917455245097435590796967944, 766258092423460770356741174503825541585954461983178755, 287354697471405644947497829428768787379251512776851459, 4405930526062884749282794308122011929545329912960647172,
  393659859289089721714017716518650945340541126231254700046, 392414706662136187016601235198983180328962510424222404613, 392803751091422118357507156770846543072966416229902520325, 393091098389839384511158101444542306441048865350662619207,
  293341008065031153503700658738288796987183473851891715, 293339546541093077402251831911844786122188780087410692, 574789685942311183223574245696156299300971923119144964, 393091098389839384511158425968044098985325836832954908679,
  676461970278228706287451013105542890900044752967893000, 392510487633440305070248639335629768660958203933744103432, 293336623560119160794946047683715070675295817345339398, 383128361178135424415648691389134970932040705415970820,
  383128361178134403568547928573744579655859860018561070, 2767039494693056413742
]

private theorem localCoverage473 :
    indexedCliqueCoverage localPlan473 localIndex473 17903178170887 34977938898943 localTags473 = true := by decide +kernel

theorem localCovered473 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903178170887 x) (upper : packedSubset x 34977938898943)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan473 localIndex473 localIndexSound473
    localCoverage473 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows473 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys474 : List Nat := [17903178007055]

private def localRows474 : List LiftReceipt := [liftRows163[4]'(by decide)]

private theorem alignedRows474 :
    localRows474.map (fun row => row.record.core) = localKeys474 := by rfl

private def localPlan474 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[45]'(by decide), batch1[13]'(by decide), batch1[22]'(by decide), batch1[30]'(by decide), batch10[12]'(by decide),
  batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide),
  batch10[37]'(by decide), batch10[39]'(by decide), batch10[46]'(by decide), batch10[47]'(by decide), batch10[50]'(by decide), batch10[51]'(by decide),
  batch10[52]'(by decide), batch10[54]'(by decide), batch10[56]'(by decide), batch10[60]'(by decide), batch11[51]'(by decide), batch12[40]'(by decide),
  batch12[43]'(by decide), batch13[19]'(by decide), batch15[5]'(by decide), batch15[10]'(by decide), batch17[19]'(by decide), batch18[61]'(by decide),
  batch20[54]'(by decide), batch31[47]'(by decide), batch37[23]'(by decide), batch46[54]'(by decide), batch48[26]'(by decide), batch48[32]'(by decide),
  batch48[35]'(by decide), batch48[37]'(by decide), batch48[38]'(by decide), batch48[40]'(by decide), batch48[41]'(by decide), batch49[42]'(by decide),
  batch49[43]'(by decide), batch49[45]'(by decide), batch55[27]'(by decide), batch63[5]'(by decide)
]
  ears := #[]
  accepted := localKeys474.contains
  exactCore := true

private def localIndex474 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26698188866063, 3, [2, 9], 19⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩,
  ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095876639, 3, [7, 8, 9], 32⟩, ⟨17902095876655, 2, [0, 1, 3, 7, 9], 29⟩, ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩,
  ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902096400911, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902104234511, 3, [6, 7, 9], 33⟩,
  ⟨17902104265239, 3, [5, 6, 7, 9], 39⟩, ⟨17902129431055, 3, [1, 3, 7, 9], 41⟩, ⟨17903169587727, 3, [1, 6, 7, 9], 40⟩, ⟨17903169847823, 3, [1, 2, 7, 9], 29⟩, ⟨17904243360271, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17906390843919, 3, [1, 3, 7, 9], 41⟩,
  ⟨17910694167055, 3, [1, 7, 8, 9], 26⟩, ⟨19001607504399, 2, [2, 3, 5, 7, 9], 17⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨17901584171535, 3, [1, 4, 5, 8], 27⟩, ⟨17902095845199, 3, [1, 2, 7, 9], 47⟩, ⟨17902095848271, 3, [1, 6, 7, 9], 47⟩,
  ⟨17902095849231, 3, [1, 6, 7, 9], 46⟩, ⟨17902095876943, 3, [1, 2, 7, 9], 37⟩, ⟨17902095877711, 3, [1, 2, 7, 9], 39⟩, ⟨17902095880783, 3, [1, 6, 7, 9], 39⟩, ⟨17902095880975, 3, [1, 6, 7, 9], 47⟩, ⟨17902104265295, 3, [1, 7, 8, 9], 39⟩,
  ⟨17902104265487, 3, [1, 7, 8, 9], 45⟩, ⟨17902104269327, 3, [1, 7, 8, 9], 35⟩, ⟨17903169619471, 3, [1, 2, 7, 9], 39⟩, ⟨17919284101647, 3, [1, 7, 9], 27⟩
]

private theorem localIndexSound474 : checkSeedIndex localPlan474 localIndex474 = true :=
  index_of_summary_map localPlan474 (by decide +kernel)

private def localTags474 : Array Nat :=
  #[
  478910794406225462804471392148579472549075082103422986, 3831295851486814617343983044943342565509482891107762189, 395102536877591378966635737672133457069121675936311935017, 4405930526064280608861414353280723319231536319233593372,
  394042983174306193949921682904777027431322501644013932563, 393851421231697957842751504492531749617926215978283634705, 287354606081560066618430532037075075985988988564934693, 383128269901197598122476571830372815657523480292622340,
  383128269899792572193436239120871677535432728816779310, 4405930526062884770696151863596026879756534549167734830, 394527842189433901933927415856192375626351826654318039045, 293354161891977564409393215883283336249147710398267395,
  293342469834277426788986340121474556233219801613205508, 574789685986913354185369333856154662596046528340426756, 393282682254972180581996993827837855373214999441977114631, 4405930526062884749282801918977448035107869911356211208,
  392797830547352659231191146632793964333452165107551899664, 396539236740813831736911073514587825564719342870493270025, 293354161646669367225556361326391025542729867794317315, 293384853158752570988308015566266145716276486189481988,
  574789686165319315773614318988440408784270251856363524, 395772971432361239336897208853293039253419056357117001735, 676470739354954927300552104646399953674027769257984008, 392797830547352659231190829403257928407081747318407626760,
  293345392926755069388945240057282860735787537036283916, 383128361311940916453933193053739670693160561819910148, 383128361267339085774505025832204769619490486358573102, 1604894618066534924334
]

private theorem localCoverage474 :
    indexedCliqueCoverage localPlan474 localIndex474 17903178007047 34977938735103 localTags474 = true := by decide +kernel

theorem localCovered474 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903178007047 x) (upper : packedSubset x 34977938735103)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan474 localIndex474 localIndexSound474
    localCoverage474 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows474 kept (equal rfl ▸ correct) noClique

private def localKeys475 : List Nat := []

private def localRows475 : List LiftReceipt := []

private theorem alignedRows475 :
    localRows475.map (fun row => row.record.core) = localKeys475 := by rfl

private def localPlan475 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide),
  batch10[30]'(by decide), batch10[37]'(by decide), batch10[50]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide), batch10[54]'(by decide),
  batch10[56]'(by decide), batch10[60]'(by decide), batch11[13]'(by decide), batch12[43]'(by decide), batch12[45]'(by decide)
]
  ears := #[]
  accepted := localKeys475.contains
  exactCore := true

private def localIndex475 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩,
  ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩,
  ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902104265239, 3, [5, 6, 7, 9], 39⟩, ⟨17902104363535, 3, [5, 6, 7, 9], 39⟩
]

private theorem localIndexSound475 : checkSeedIndex localPlan475 localIndex475 = true :=
  index_of_summary_map localPlan475 (by decide +kernel)

private def localTags475 : Array Nat :=
  #[
  293352700323437997910883142773767850787644009163194378, 383128361267340446903972709586058624273374996857749508, 383128361378843492331891983416810287731947153130127406, 670475569723400150428822318987775096894259834716160046,
  772257556754825285353744101153603829831793993104687112, 766258092445760494708171034829970888180117227010523139, 287354697627513583596147558927226651413546863291531267, 4405930526062884749282794308122011929545611379347423236,
  393276735403873249499428129761859741267177597563185401871, 393085173461265013392133012023361440559902220642758627337, 392707968658616362972956841877963607254461563339335208964, 4405930526064281289415442722402756459651939402904895559,
  287354606081592754660995316242659985032046630452662283, 383128269901185688182519073540268493621450328857509892, 4405930526062884749282794308122010821614785592400805934, 392510487633440305070248957119784702925719024497679405068,
  392414706662136187016601235198988015847773528203825713161, 393186873515136953241193825323960168003411357090797785102, 293338085240162453286109236500833533139502365328867399, 383128361200435489049445472653743762455474199090561028,
  383128361155833658370017305432208861383211498512449582, 2748592750615051960366
]

private theorem localCoverage475 :
    indexedCliqueCoverage localPlan475 localIndex475 17903178138119 34977938866175 localTags475 = true := by decide +kernel

theorem localCovered475 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903178138119 x) (upper : packedSubset x 34977938866175)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan475 localIndex475 localIndexSound475
    localCoverage475 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows475 kept (equal rfl ▸ correct) noClique

private def localKeys476 : List Nat := []

private def localRows476 : List LiftReceipt := []

private theorem alignedRows476 :
    localRows476.map (fun row => row.record.core) = localKeys476 := by rfl

private def localPlan476 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide), batch6[19]'(by decide),
  batch10[37]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide), batch10[54]'(by decide), batch10[60]'(by decide), batch11[1]'(by decide),
  batch11[5]'(by decide), batch11[8]'(by decide), batch12[43]'(by decide), batch12[44]'(by decide)
]
  ears := #[]
  accepted := localKeys476.contains
  exactCore := true

private def localIndex476 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩,
  ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902104265239, 3, [5, 6, 7, 9], 39⟩, ⟨17902104297999, 3, [5, 6, 7, 9], 43⟩
]

private theorem localIndexSound476 : checkSeedIndex localPlan476 localIndex476 = true :=
  index_of_summary_map localPlan476 (by decide +kernel)

private def localTags476 : Array Nat :=
  #[
  393761579803984584195719060305768893871712260275934199825, 293339546652596803394904947619599082923373154793684995, 293345392547642401013924646651175651253985946020741124, 574789685942311183223574245696156299302097823025987588,
  393570010553868161433910000828600800312861166831067987975, 676461970367431687081573505671685837777614493830021128, 772250249001330433655316228166502515405305780197589000, 383128269899792550894309531518673974390730443385470979,
  4405930526062884770540382403242844451050256358454460462, 4405930526062884749283118752394431833548734173410562056, 392414706662136187016601559559074394167376295886034636801, 383128361178137466109850217019915750027309157777346565,
  766258003220477275045657220371534171135364097376845870, 287354697382202664153375336862625877394888444357115907, 383128269899792550894309531446064638238419678542036996, 4405930526062884770576728085111775673128281895103365166,
  4405930526062884749283118910845921158798950843799769092, 392606268604744423123896353412837157900914663837571682307, 383128361334240640805363053379884997688203097709940743, 4405930526064277886545042841291308377249108232188985390,
  287354608179225634176109099409931363741323445158678532, 9428329053157215303520322715652
]

private theorem localCoverage476 :
    indexedCliqueCoverage localPlan476 localIndex476 17903178072583 34977938931711 localTags476 = true := by decide +kernel

theorem localCovered476 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903178072583 x) (upper : packedSubset x 34977938931711)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan476 localIndex476 localIndexSound476
    localCoverage476 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows476 kept (equal rfl ▸ correct) noClique

private def localKeys477 : List Nat := [17903173779991, 17903173780023, 17903173780119, 17903173780247, 17903174042391, 17903207334423, 17903207334679, 17903207596567, 17903207596823, 17905321263639]

private def localRows477 : List LiftReceipt := [liftRows163[5]'(by decide), liftRows163[9]'(by decide), liftRows163[14]'(by decide), liftRows163[10]'(by decide), liftRows163[12]'(by decide), liftRows163[7]'(by decide), liftRows163[11]'(by decide), liftRows163[8]'(by decide), liftRows163[13]'(by decide), liftRows163[6]'(by decide)]

private theorem alignedRows477 :
    localRows477.map (fun row => row.record.core) = localKeys477 := by rfl

private def localPlan477 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[40]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[50]'(by decide),
  batch2[60]'(by decide), batch4[34]'(by decide), batch5[16]'(by decide), batch6[50]'(by decide), batch7[25]'(by decide), batch7[26]'(by decide),
  batch9[32]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch10[41]'(by decide), batch11[27]'(by decide), batch11[41]'(by decide),
  batch12[17]'(by decide), batch12[18]'(by decide), batch12[19]'(by decide), batch12[20]'(by decide), batch12[21]'(by decide), batch12[22]'(by decide),
  batch12[31]'(by decide), batch12[32]'(by decide), batch12[54]'(by decide), batch13[4]'(by decide), batch13[9]'(by decide), batch13[27]'(by decide),
  batch14[45]'(by decide), batch14[61]'(by decide), batch15[12]'(by decide), batch15[22]'(by decide), batch16[16]'(by decide), batch16[18]'(by decide),
  batch17[58]'(by decide), batch18[7]'(by decide), batch18[11]'(by decide), batch18[33]'(by decide), batch19[3]'(by decide), batch20[44]'(by decide),
  batch20[56]'(by decide), batch20[62]'(by decide), batch21[44]'(by decide), batch27[30]'(by decide), batch28[5]'(by decide), batch28[7]'(by decide),
  batch28[35]'(by decide), batch28[44]'(by decide), batch29[1]'(by decide), batch29[5]'(by decide), batch29[13]'(by decide), batch29[20]'(by decide),
  batch30[46]'(by decide), batch31[20]'(by decide), batch31[39]'(by decide), batch31[51]'(by decide), batch32[1]'(by decide), batch32[2]'(by decide),
  batch32[8]'(by decide), batch32[14]'(by decide), batch32[17]'(by decide), batch33[57]'(by decide), batch34[24]'(by decide), batch34[41]'(by decide),
  batch34[49]'(by decide), batch34[58]'(by decide), batch36[61]'(by decide), batch37[16]'(by decide), batch37[24]'(by decide), batch37[29]'(by decide),
  batch39[14]'(by decide), batch39[22]'(by decide), batch39[44]'(by decide), batch39[45]'(by decide), batch39[55]'(by decide), batch39[56]'(by decide),
  batch39[62]'(by decide), batch43[51]'(by decide), batch47[14]'(by decide), batch47[51]'(by decide), batch49[9]'(by decide), batch49[10]'(by decide),
  batch49[23]'(by decide), batch49[26]'(by decide), batch49[63]'(by decide), batch52[46]'(by decide), batch55[47]'(by decide), batch55[49]'(by decide),
  batch55[50]'(by decide), batch56[5]'(by decide), batch56[6]'(by decide), batch56[9]'(by decide), batch56[16]'(by decide), batch56[19]'(by decide),
  batch57[59]'(by decide), batch58[11]'(by decide), batch91[8]'(by decide), batch91[9]'(by decide), batch92[44]'(by decide), batch93[33]'(by decide),
  batch98[45]'(by decide)
]
  ears := #[]
  accepted := localKeys477.contains
  exactCore := true

private def localIndex477 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩,
  ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩,
  ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095852087, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096368183, 3, [0, 1, 3, 9], 31⟩,
  ⟨17902100038175, 3, [1, 6, 9], 33⟩, ⟨17902100038191, 2, [0, 1, 6, 9], 29⟩, ⟨17902100038223, 2, [1, 2, 6, 7, 9], 31⟩, ⟨17902100038231, 3, [0, 3, 5, 9], 48⟩, ⟨17902100038287, 3, [7, 8, 9], 33⟩, ⟨17902100038415, 3, [7, 8, 9], 33⟩,
  ⟨17902100300303, 2, [1, 5, 8, 9], 27⟩, ⟨17902100562447, 2, [1, 3, 5, 9], 26⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩, ⟨17902113145367, 3, [0, 5, 9], 28⟩, ⟨17902129398327, 3, [0, 1, 3, 9], 39⟩, ⟨17902146175511, 3, [0, 3, 6, 9], 26⟩,
  ⟨17902649492119, 2, [3, 4, 5, 8, 9], 25⟩, ⟨17902700347927, 2, [5, 6, 7, 8, 9], 23⟩, ⟨17903173779983, 3, [0, 1, 3, 8], 25⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903710651031, 3, [0, 3, 5, 9], 33⟩, ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩,
  ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858396695, 2, [3, 5, 7, 8, 9], 21⟩, ⟨17905874911767, 3, [5, 6, 9], 24⟩, ⟨17906395005463, 3, [0, 3, 5, 9], 29⟩, ⟨17910685778487, 3, [0, 1, 3, 9], 23⟩,
  ⟨17910702555671, 3, [0, 4, 9], 26⟩, ⟨17911226843671, 3, [0, 3, 6, 9], 24⟩, ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩,
  ⟨18451335758359, 3, [0, 6, 8], 26⟩, ⟨18451352535575, 3, [5, 6, 8], 20⟩, ⟨18451855852055, 3, [0, 8, 9], 19⟩, ⟨18452388528791, 3, [2, 9], 25⟩, ⟨18452388790807, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452925399575, 3, [2, 7, 9], 21⟩,
  ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨19001091572247, 3, [0, 6, 8], 24⟩, ⟨19001607471671, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19001607733783, 3, [3, 5, 7], 19⟩, ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩,
  ⟨19002144604695, 2, [0, 2, 5, 7, 9], 17⟩, ⟨19002177896983, 3, [3, 5, 8, 9], 27⟩, ⟨19002681213463, 3, [0, 3, 7, 9], 35⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩,
  ⟨20101655970455, 2, [3, 4, 7, 8, 9], 16⟩, ⟨20101660164631, 3, [3, 6, 9], 19⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22299626455575, 2, [0, 2, 3, 4, 8], 15⟩, ⟨22300142354999, 2, [0, 1, 3, 7, 9], 15⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩,
  ⟨26697656189495, 3, [6, 8, 9], 17⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698205643287, 3, [0, 8, 9], 17⟩, ⟨26698222420503, 2, [0, 2, 3, 8, 9], 14⟩,
  ⟨26699262607895, 2, [0, 6, 7, 8, 9], 14⟩, ⟨17901563953943, 3, [0, 3, 5, 9], 39⟩, ⟨17901597246103, 3, [0, 3, 5, 6], 27⟩, ⟨17901630276503, 3, [0, 3, 5, 6], 31⟩, ⟨17902100038327, 3, [0, 3, 9], 31⟩, ⟨17902100038551, 3, [0, 3, 9], 17⟩,
  ⟨17902100562711, 3, [0, 5, 6, 7], 25⟩, ⟨17902100824599, 3, [0, 3, 5, 9], 37⟩, ⟨17902116815415, 3, [6, 7, 8, 9], 37⟩, ⟨17902636917399, 3, [3, 4, 8, 9], 31⟩, ⟨17903173788183, 3, [0, 3, 4, 9], 40⟩, ⟨17903174042135, 3, [0, 5, 9], 15⟩,
  ⟨17903174304279, 3, [0, 5, 6, 7], 25⟩, ⟨17903190557199, 3, [1, 7, 8], 27⟩, ⟨17903190557207, 3, [3, 4, 9], 15⟩, ⟨17903203140247, 3, [0, 3, 5, 9], 27⟩, ⟨17903236694807, 3, [0, 6, 9], 33⟩, ⟨17903240888855, 3, [0, 6, 7, 9], 26⟩,
  ⟨17904784654871, 3, [0, 6, 7, 9], 33⟩, ⟨17904817947159, 3, [0, 6, 7, 9], 33⟩, ⟨17902133592983, 3, [0, 3, 5, 6], 37⟩, ⟨17902134117143, 3, [0, 5, 6, 7], 31⟩, ⟨17902653948439, 3, [4, 7, 8, 9], 33⟩, ⟨17903203664407, 3, [0, 5, 7, 9], 31⟩,
  ⟨17919816778263, 3, [0, 3, 7, 9], 33⟩
]

private theorem localIndexSound477 : checkSeedIndex localPlan477 localIndex477 = true :=
  index_of_summary_map localPlan477 (by decide +kernel)

private def localTags477 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 399789842914924656812280051095899124526804695954365546522, 3831295851486814617344308281522850651439144034736738375, 396156146560499048169519900347241849367286935996190031913,
  4501768496800599000376152045404177440928872420400042079, 2490341884911852619887277829612515624254664673161842765, 398933842959878173492188063311753952341923786360801460255, 400939182417115727411864731054845380224022828322513162307,
  3831295851486814617343983044943342565509482891376791653, 395964584617890811721916778405160599363278743045002625065, 4118643150060188369397556847851211903877053527529361504, 401902941996271991103865934990897576378440507527568883759,
  3256601254607680139049144342970379946981235082942484565, 392516474036651717767213442393870168602606120703246204967, 1245159934552323254886333001356666830102232170809004073, 383128361468050237266371288325980308410265829826035730,
  3256601254607680139049144342970379946981235082668605486, 392516475498220258694831035794700880214741466958742945831, 3927078284404074068174510350563953651116850705082945579, 395677232935882947454808932094320015680087480146804277290,
  2394559359067359003089992553550574693108006262899609694, 399310938058404066544043067649914652906923839978683170842, 3065036388863748167893568432535409441265986324188434500, 397497112313264578167852155212722187303460438968126013473,
  772267787334569384489758181449130796685135419105546287, 3065036388862362857052744223633632370134420816694345731, 397880237660049590289222618963557667933840695920890609697, 400939183878638269989642234685220962210267062078042935347,
  1245159935487556992208527483448094148808951834566725663, 3927078284404074068174510350563953649944489787382759442, 401232593577370841243680744329715178809519359756806062122, 392803758489450455577388304596876879239790609493604700169,
  4405930526064282650586448781024888934178613100880990222, 24181419870804935638192281916115139170325
]

private theorem localCoverage477 :
    indexedCliqueCoverage localPlan477 localIndex477 17903173779975 34977934500863 localTags477 = true := by decide +kernel

theorem localCovered477 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903173779975 x) (upper : packedSubset x 34977934500863)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan477 localIndex477 localIndexSound477
    localCoverage477 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows477 kept (equal rfl ▸ correct) noClique

private def localKeys478 : List Nat := [17903173784087, 17903173784215]

private def localRows478 : List LiftReceipt := [liftRows163[15]'(by decide), liftRows163[16]'(by decide)]

private theorem alignedRows478 :
    localRows478.map (fun row => row.record.core) = localKeys478 := by rfl

private def localPlan478 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide), batch3[2]'(by decide), batch3[30]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[34]'(by decide), batch5[36]'(by decide), batch6[50]'(by decide), batch6[57]'(by decide), batch10[15]'(by decide),
  batch11[35]'(by decide), batch12[19]'(by decide), batch12[22]'(by decide), batch12[26]'(by decide), batch12[54]'(by decide), batch12[60]'(by decide),
  batch15[22]'(by decide), batch16[16]'(by decide), batch16[18]'(by decide), batch17[42]'(by decide), batch17[43]'(by decide), batch18[60]'(by decide),
  batch20[62]'(by decide), batch28[7]'(by decide), batch28[9]'(by decide), batch31[46]'(by decide), batch32[1]'(by decide), batch32[2]'(by decide),
  batch34[49]'(by decide), batch34[58]'(by decide), batch36[61]'(by decide), batch37[29]'(by decide), batch39[44]'(by decide), batch39[47]'(by decide),
  batch42[50]'(by decide), batch42[56]'(by decide), batch47[0]'(by decide), batch47[51]'(by decide), batch49[12]'(by decide), batch49[13]'(by decide),
  batch50[9]'(by decide), batch50[10]'(by decide), batch54[39]'(by decide), batch55[21]'(by decide), batch56[16]'(by decide), batch56[17]'(by decide),
  batch57[58]'(by decide), batch62[53]'(by decide), batch98[41]'(by decide), batch98[45]'(by decide)
]
  ears := #[]
  accepted := localKeys478.contains
  exactCore := true

private def localIndex478 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩,
  ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902100038223, 2, [1, 2, 6, 7, 9], 31⟩, ⟨17902100038415, 3, [7, 8, 9], 33⟩, ⟨17902100042255, 3, [6, 8, 9], 33⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩, ⟨17902112625175, 3, [0, 3, 4, 9], 33⟩,
  ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903710651031, 3, [0, 3, 5, 9], 33⟩, ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17906390815255, 3, [0, 3, 7, 9], 41⟩,
  ⟨17911226843671, 3, [0, 3, 6, 9], 24⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨18451318985239, 3, [0, 6, 8], 35⟩, ⟨19001607475735, 3, [0, 3, 8], 19⟩, ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩,
  ⟨20101655970455, 2, [3, 4, 7, 8, 9], 16⟩, ⟨20101660164631, 3, [3, 6, 9], 19⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩,
  ⟨17901563171511, 3, [0, 3, 8, 9], 39⟩, ⟨17901563179671, 3, [0, 3, 4], 33⟩, ⟨17901592531863, 3, [0, 3, 6, 9], 29⟩, ⟨17901630276503, 3, [0, 3, 5, 6], 31⟩, ⟨17902100042295, 3, [0, 7, 8, 9], 43⟩, ⟨17902100050455, 3, [0, 3, 4, 9], 31⟩,
  ⟨17902129402519, 3, [0, 3, 6, 9], 36⟩, ⟨17902129402647, 3, [0, 3, 6, 9], 27⟩, ⟨17902670467607, 3, [0, 3, 8, 9], 29⟩, ⟨17903169590039, 3, [0, 3, 9], 17⟩, ⟨17903236694807, 3, [0, 6, 9], 33⟩, ⟨17903236698647, 3, [0, 6, 7, 9], 31⟩,
  ⟨17904784396823, 3, [0, 6, 7, 9], 25⟩, ⟨17919275717399, 3, [0, 5, 6, 7], 25⟩, ⟨17903173784471, 3, [0, 3, 9], 23⟩, ⟨17919816778263, 3, [0, 3, 7, 9], 33⟩
]

private theorem localIndexSound478 : checkSeedIndex localPlan478 localIndex478 = true :=
  index_of_summary_map localPlan478 (by decide +kernel)

private def localTags478 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 395671261148847580505441993460432668595829334563497115674, 393091117480661329105898722001333841963302416413456535585, 2298771080231360411963252728277938891661083182096781324,
  395389901622616157975560839358374384915498069783916183577, 393474228211738643115663334961837096240566369094633066527, 2298771080231360411963252728277938890506191240981843975, 4501768496800599000376152045404177440928872420400037913,
  393282715960877391193315596619076442343698705256709951522, 1819864762097626364784643439009217278194932177359278084, 395964578772241063772556874021841609946553280467608076312, 392797830547352659231190821955771966533380338474752937993,
  392899537908732785734766226274792439760865303450714574861, 71
]

private theorem localCoverage478 :
    indexedCliqueCoverage localPlan478 localIndex478 17903173784071 34977934504959 localTags478 = true := by decide +kernel

theorem localCovered478 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903173784071 x) (upper : packedSubset x 34977934504959)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan478 localIndex478 localIndexSound478
    localCoverage478 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows478 kept (equal rfl ▸ correct) noClique

private def localKeys479 : List Nat := [17903173782039, 17903173782167, 17903173782295, 17903174044183, 17903174044439, 17903207336471, 17903207336727, 17903207598615, 17903207598871]

private def localRows479 : List LiftReceipt := [liftRows163[17]'(by decide), liftRows163[25]'(by decide), liftRows163[21]'(by decide), liftRows163[19]'(by decide), liftRows163[23]'(by decide), liftRows163[18]'(by decide), liftRows163[22]'(by decide), liftRows163[20]'(by decide), liftRows163[24]'(by decide)]

private theorem alignedRows479 :
    localRows479.map (fun row => row.record.core) = localKeys479 := by rfl

private def localPlan479 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[56]'(by decide), batch3[25]'(by decide), batch4[13]'(by decide),
  batch4[15]'(by decide), batch4[16]'(by decide), batch4[22]'(by decide), batch4[27]'(by decide), batch5[16]'(by decide), batch5[34]'(by decide),
  batch6[55]'(by decide), batch7[22]'(by decide), batch7[40]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch11[35]'(by decide),
  batch12[20]'(by decide), batch12[25]'(by decide), batch15[26]'(by decide), batch15[28]'(by decide), batch17[32]'(by decide), batch17[58]'(by decide),
  batch17[59]'(by decide), batch18[7]'(by decide), batch18[8]'(by decide), batch19[3]'(by decide), batch20[62]'(by decide), batch21[44]'(by decide),
  batch27[32]'(by decide), batch28[7]'(by decide), batch28[8]'(by decide), batch29[13]'(by decide), batch29[18]'(by decide), batch30[46]'(by decide),
  batch31[44]'(by decide), batch32[1]'(by decide), batch32[2]'(by decide), batch32[3]'(by decide), batch34[41]'(by decide), batch34[49]'(by decide),
  batch34[52]'(by decide), batch36[61]'(by decide), batch37[29]'(by decide), batch39[22]'(by decide), batch39[34]'(by decide), batch39[44]'(by decide),
  batch39[45]'(by decide), batch39[59]'(by decide), batch42[44]'(by decide), batch42[57]'(by decide), batch47[52]'(by decide), batch47[53]'(by decide),
  batch49[11]'(by decide), batch50[8]'(by decide), batch50[30]'(by decide), batch52[46]'(by decide), batch52[47]'(by decide), batch57[15]'(by decide),
  batch57[32]'(by decide), batch57[59]'(by decide), batch60[7]'(by decide), batch62[52]'(by decide), batch63[29]'(by decide), batch90[36]'(by decide),
  batch91[55]'(by decide), batch91[56]'(by decide), batch93[20]'(by decide)
]
  ears := #[]
  accepted := localKeys479.contains
  exactCore := true

private def localIndex479 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩,
  ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩, ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩,
  ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩,
  ⟨17902100038231, 3, [0, 3, 5, 9], 48⟩, ⟨17902100040207, 3, [7, 8, 9], 33⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17904780200471, 3, [0, 4, 7, 9], 24⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩,
  ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17906395005463, 3, [0, 3, 5, 9], 29⟩, ⟨17911226843671, 3, [0, 3, 6, 9], 24⟩, ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩,
  ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨18451318983191, 3, [3, 4, 8], 20⟩, ⟨18452388790807, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452422083095, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩,
  ⟨19001607473687, 3, [0, 3, 8], 19⟩, ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩, ⟨19002144344599, 2, [0, 3, 7, 8, 9], 17⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨20101655970455, 2, [3, 4, 7, 8, 9], 16⟩,
  ⟨20101655972375, 3, [0, 2, 6, 9], 26⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩,
  ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698725739031, 3, [6, 8, 9], 19⟩, ⟨17901563169463, 3, [0, 3, 8, 9], 47⟩, ⟨17901563181591, 3, [0, 3, 4, 6], 39⟩, ⟨17901630278295, 3, [0, 3, 4, 6], 26⟩, ⟨17901630278423, 3, [0, 4, 5, 6], 29⟩,
  ⟨17902100040247, 3, [0, 7, 8, 9], 45⟩, ⟨17902129400471, 3, [0, 3, 5, 6], 36⟩, ⟨17902167149079, 3, [0, 3, 4, 6], 35⟩, ⟨17902636917399, 3, [3, 4, 8, 9], 31⟩, ⟨17902636919319, 3, [0, 3, 4, 9], 30⟩, ⟨17904243591703, 3, [0, 4, 7, 9], 25⟩,
  ⟨17904276883991, 3, [0, 6, 7, 9], 25⟩, ⟨17904784654871, 3, [0, 6, 7, 9], 33⟩, ⟨17910149171991, 3, [0, 4, 7, 9], 36⟩, ⟨17919275715351, 3, [0, 3, 7, 9], 33⟩, ⟨17920349456919, 3, [0, 3, 7, 9], 23⟩, ⟨17902100040599, 3, [0, 3, 5, 6], 39⟩,
  ⟨17902636915351, 3, [0, 3, 4, 9], 35⟩, ⟨17902636915479, 3, [0, 3, 4, 9], 36⟩, ⟨17903173786135, 3, [0, 3, 4, 9], 29⟩
]

private theorem localIndexSound479 : checkSeedIndex localPlan479 localIndex479 = true :=
  index_of_summary_map localPlan479 (by decide +kernel)

private def localTags479 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 2969248202064325635034272761934032654503905120513429553, 396347709965588758536817221580854275772627774372009017376,
  2394559359067359002648649301250238559084856228588949543, 396629070861888761041915960352401611835591046514861867034, 3065036388863748168018182606384161614815388436032655404, 396060361205626646677897241040974120323709810877111861281,
  293357085699476954629962597901913190118619985955917857, 3160818821779622307883271846162057882137265992555692036, 395294110512145825437223276578200349731453324434753388578, 3831295851486814617343983044943418641034137567200284735,
  394719410068412709914928487588026999701278579459663462441, 3256601254607680139049144342970379948130233525764165653, 395102538338870021776345603525016086633268423184072835111, 3927078284404074068174510350563953651090391997141684252,
  394336278877026085889511160099165940800350301183235784746, 1245159935487556992208201855609489776190108546791903232, 3927078284404074068174510350563953649944489787382759442, 394240503750970312920226951759995409251835878653219766314,
  398544688825599742471292214571853512021604178648689479732, 394042983174306193949859375342474609499780135687792562182, 287354606081560066618429581311214163010084157784592389, 383128361267355440622052201279890748252968498437685252,
  766258003220477615629177359105017636964740324833558574, 287354697382205386412310704370333584393718223339782147, 1882722242024413462532
]

private theorem localCoverage479 :
    indexedCliqueCoverage localPlan479 localIndex479 17903173782023 34977934507007 localTags479 = true := by decide +kernel

theorem localCovered479 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903173782023 x) (upper : packedSubset x 34977934507007)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan479 localIndex479 localIndexSound479
    localCoverage479 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows479 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys480 : List Nat := []

private def localRows480 : List LiftReceipt := []

private theorem alignedRows480 :
    localRows480.map (fun row => row.record.core) = localKeys480 := by rfl

private def localPlan480 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide),
  batch12[19]'(by decide), batch12[21]'(by decide), batch12[22]'(by decide), batch12[23]'(by decide), batch12[24]'(by decide), batch14[28]'(by decide)
]
  ears := #[]
  accepted := localKeys480.contains
  exactCore := true

private def localIndex480 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩,
  ⟨17902100038223, 2, [1, 2, 6, 7, 9], 31⟩, ⟨17902100038287, 3, [7, 8, 9], 33⟩, ⟨17902100038415, 3, [7, 8, 9], 33⟩, ⟨17902100039183, 3, [2, 6, 9], 33⟩, ⟨17902100039191, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902636909199, 2, [0, 1, 5, 8, 9], 31⟩
]

private theorem localIndexSound480 : checkSeedIndex localPlan480 localIndex480 = true :=
  index_of_summary_map localPlan480 (by decide +kernel)

private def localTags480 : Array Nat :=
  #[
  383128361401146959789357974066053713001437363442548747, 4405930526064280268557957365870296414271073737460678702, 4405930526064279928270398148073298123267918187113549824, 766258001078234398069116791372907429622719091984568320,
  287354697426804154550436583145697350835643639625154563, 287354606082953884092011325696186875134655462965641220, 9679873272887626494341270415805728990042904428557500420, 4405930526064277206042616561716799382042241710674018316,
  392318925690832068984190657491757769585473099531808870400, 392318925690832068984185465115671072243580231441667526658, 373668646913
]

private theorem localCoverage480 :
    indexedCliqueCoverage localPlan480 localIndex480 17903173780999 34977934508031 localTags480 = true := by decide +kernel

theorem localCovered480 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903173780999 x) (upper : packedSubset x 34977934508031)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan480 localIndex480 localIndexSound480
    localCoverage480 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows480 kept (equal rfl ▸ correct) noClique

private def localKeys481 : List Nat := [17903173911063, 17903173911319, 17903174173207, 17903174173463, 17903207465495, 17903207465751, 17903207727639, 17903207727895]

private def localRows481 : List LiftReceipt := [liftRows163[26]'(by decide), liftRows163[30]'(by decide), liftRows163[28]'(by decide), liftRows164[0]'(by decide), liftRows163[27]'(by decide), liftRows163[31]'(by decide), liftRows163[29]'(by decide), liftRows164[1]'(by decide)]

private theorem alignedRows481 :
    localRows481.map (fun row => row.record.core) = localKeys481 := by rfl

private def localPlan481 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide), batch4[34]'(by decide),
  batch5[4]'(by decide), batch5[6]'(by decide), batch5[7]'(by decide), batch5[16]'(by decide), batch5[36]'(by decide), batch7[46]'(by decide),
  batch8[19]'(by decide), batch8[21]'(by decide), batch9[17]'(by decide), batch9[18]'(by decide), batch10[4]'(by decide), batch10[12]'(by decide),
  batch10[15]'(by decide), batch11[14]'(by decide), batch11[35]'(by decide), batch12[26]'(by decide), batch12[30]'(by decide), batch13[33]'(by decide),
  batch14[60]'(by decide), batch15[54]'(by decide), batch16[18]'(by decide), batch16[28]'(by decide), batch17[43]'(by decide), batch17[58]'(by decide),
  batch17[62]'(by decide), batch18[7]'(by decide), batch18[10]'(by decide), batch19[58]'(by decide), batch20[11]'(by decide), batch21[38]'(by decide),
  batch27[56]'(by decide), batch27[58]'(by decide), batch28[7]'(by decide), batch28[42]'(by decide), batch29[12]'(by decide), batch30[39]'(by decide),
  batch30[48]'(by decide), batch30[61]'(by decide), batch33[43]'(by decide), batch33[62]'(by decide), batch34[41]'(by decide), batch34[56]'(by decide),
  batch36[61]'(by decide), batch37[1]'(by decide), batch37[29]'(by decide), batch39[20]'(by decide), batch39[22]'(by decide), batch39[37]'(by decide),
  batch39[45]'(by decide), batch42[50]'(by decide), batch42[56]'(by decide), batch43[10]'(by decide), batch43[13]'(by decide), batch43[22]'(by decide),
  batch43[46]'(by decide), batch43[51]'(by decide), batch48[53]'(by decide), batch48[57]'(by decide), batch49[17]'(by decide), batch49[18]'(by decide),
  batch49[26]'(by decide), batch52[58]'(by decide), batch55[21]'(by decide), batch55[37]'(by decide), batch63[3]'(by decide), batch90[40]'(by decide),
  batch90[46]'(by decide), batch93[23]'(by decide), batch98[45]'(by decide)
]
  ears := #[]
  accepted := localKeys481.contains
  exactCore := true

private def localIndex481 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩,
  ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298447, 3, [5, 8, 9], 33⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901580075543, 2, [0, 3, 4, 8, 9], 25⟩,
  ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901659767319, 3, [5, 6, 8, 9], 34⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩,
  ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902100042255, 3, [6, 8, 9], 33⟩, ⟨17902100169231, 3, [6, 7, 9], 33⟩, ⟨17902163083799, 3, [0, 6, 9], 26⟩,
  ⟨17902699954711, 2, [0, 6, 7, 8, 9], 23⟩, ⟨17903706587799, 3, [3, 4, 5, 9], 29⟩, ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩, ⟨17903710781975, 3, [0, 5, 6, 9], 40⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩,
  ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨17910153232919, 3, [0, 6, 7, 9], 32⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩,
  ⟨18451314918039, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18452388659735, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩,
  ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19001074926103, 3, [0, 3, 5], 23⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨20100586553879, 3, [4, 7, 8], 18⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨20101656101399, 3, [7, 8, 9], 25⟩,
  ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22299609809431, 3, [0, 5, 7, 8], 17⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26697656320535, 3, [0, 3, 8], 17⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26697685680663, 3, [5, 8, 9], 18⟩,
  ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17901563171511, 3, [0, 3, 8, 9], 39⟩, ⟨17901563179671, 3, [0, 3, 4], 33⟩, ⟨17901563298487, 3, [0, 3, 8, 9], 47⟩, ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩, ⟨17901563310615, 3, [0, 3, 4, 9], 31⟩,
  ⟨17901563822743, 3, [0, 3, 5, 9], 31⟩, ⟨17901563953943, 3, [0, 3, 5, 9], 39⟩, ⟨17902095979063, 3, [0, 3, 4, 9], 39⟩, ⟨17902095983255, 3, [0, 3, 4], 33⟩, ⟨17902100169271, 3, [0, 7, 8, 9], 43⟩, ⟨17902100177431, 3, [0, 3, 4, 9], 31⟩,
  ⟨17902100824599, 3, [0, 3, 5, 9], 37⟩, ⟨17902637040279, 3, [0, 3, 9], 17⟩, ⟨17903169590039, 3, [0, 3, 9], 17⟩, ⟨17903169720855, 3, [0, 7, 9], 17⟩, ⟨17919276106263, 3, [0, 5, 7, 9], 25⟩, ⟨17902100173463, 3, [3, 4, 5, 9], 31⟩,
  ⟨17902100693783, 3, [0, 3, 5, 9], 43⟩, ⟨17903174435351, 3, [0, 5, 7, 9], 35⟩, ⟨17919816778263, 3, [0, 3, 7, 9], 33⟩
]

private theorem localIndexSound481 : checkSeedIndex localPlan481 localIndex481 = true :=
  index_of_summary_map localPlan481 (by decide +kernel)

private def localTags481 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 2969248201328402744925751059475855467312677816294772787, 396826623591230676516464367364655422281569990090816552992,
  2394559359067380100139818339692973775039548223115431979, 397203756689713469363800340487582977779448073685680717850, 3065036388863748167852029582287275881888560669789130802, 396347712888682631677424692516092258146594584589529907233,
  293361470427398781586168055704102629169307071715348519, 3160818821779622307883271846162057882137265992555692036, 395964581695891069232883872624608708539257452223864963106, 3831295851486814617343983044943417940059270166891073571,
  395294104665247244604222522678609067998888537707002855465, 3256601254607680139049144342970379948149373819883098138, 395677234397339997927461758389361088418983138342518390823, 3927078284404074068174510350563953651090392018616913954,
  394815192501932079277643141634997893589641225695715328042, 1245159935487556992208201855610698738903774518152204288, 3927078284404074068174510350563953649944489787382759442, 393474236980949170064699280377932099056290839571174981674,
  676464894485743608813941070119347014843870315080847371, 772242941916857937912807049425473265667102476337348616, 4405930526062884749282794308193412911731032979004456963, 3735507572652208823695905100241729135252973076922302469,
  394910977857718833079125988481276118870783575104936280104, 478972085685111512789459673179092198343088736545083415, 3831295851486814617343983044943342565509482891107762189, 395006760290569177363646558050065767569905369516417351721,
  383128269901186709081864080111181159167779351433842714, 392708053425711328165326421893386569271950156208915415086, 392899534985729511072960714227507943666742184970486808583, 5630156209986404854759476625416
]

private theorem localCoverage481 :
    indexedCliqueCoverage localPlan481 localIndex481 17903173911047 34977934636031 localTags481 = true := by decide +kernel

theorem localCovered481 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903173911047 x) (upper : packedSubset x 34977934636031)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan481 localIndex481 localIndexSound481
    localCoverage481 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows481 kept (equal rfl ▸ correct) noClique

private def localKeys482 : List Nat := [17903173913111, 17903173913367, 17903174175255, 17903174175511, 17903207467543, 17903207467799, 17903207729687, 17903207729943]

private def localRows482 : List LiftReceipt := [liftRows164[2]'(by decide), liftRows164[6]'(by decide), liftRows164[4]'(by decide), liftRows164[8]'(by decide), liftRows164[3]'(by decide), liftRows164[7]'(by decide), liftRows164[5]'(by decide), liftRows164[9]'(by decide)]

private theorem alignedRows482 :
    localRows482.map (fun row => row.record.core) = localKeys482 := by rfl

private def localPlan482 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[56]'(by decide), batch3[25]'(by decide), batch3[51]'(by decide), batch4[13]'(by decide),
  batch4[15]'(by decide), batch4[16]'(by decide), batch4[22]'(by decide), batch4[27]'(by decide), batch5[16]'(by decide), batch6[55]'(by decide),
  batch7[17]'(by decide), batch8[19]'(by decide), batch9[17]'(by decide), batch10[4]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide),
  batch11[14]'(by decide), batch12[25]'(by decide), batch13[33]'(by decide), batch14[60]'(by decide), batch15[26]'(by decide), batch15[28]'(by decide),
  batch15[56]'(by decide), batch17[58]'(by decide), batch17[59]'(by decide), batch18[7]'(by decide), batch18[10]'(by decide), batch20[11]'(by decide),
  batch21[38]'(by decide), batch27[32]'(by decide), batch28[7]'(by decide), batch28[42]'(by decide), batch29[12]'(by decide), batch30[39]'(by decide),
  batch30[48]'(by decide), batch30[61]'(by decide), batch33[43]'(by decide), batch34[41]'(by decide), batch34[52]'(by decide), batch36[61]'(by decide),
  batch37[29]'(by decide), batch39[20]'(by decide), batch39[22]'(by decide), batch39[34]'(by decide), batch39[44]'(by decide), batch39[45]'(by decide),
  batch42[44]'(by decide), batch43[13]'(by decide), batch48[52]'(by decide), batch48[57]'(by decide), batch48[58]'(by decide), batch52[58]'(by decide),
  batch62[18]'(by decide), batch62[61]'(by decide), batch89[9]'(by decide), batch91[43]'(by decide), batch93[17]'(by decide)
]
  ears := #[]
  accepted := localKeys482.contains
  exactCore := true

private def localIndex482 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩,
  ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩,
  ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17901659767319, 3, [5, 6, 8, 9], 34⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩,
  ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902100040207, 3, [7, 8, 9], 33⟩, ⟨17902163083799, 3, [0, 6, 9], 26⟩, ⟨17902699954711, 2, [0, 6, 7, 8, 9], 23⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩,
  ⟨17903706589719, 3, [0, 4, 7, 9], 36⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩, ⟨17910153232919, 3, [0, 6, 7, 9], 32⟩,
  ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18452388659735, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩,
  ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19001074926103, 3, [0, 3, 5], 23⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨20101655972375, 3, [0, 2, 6, 9], 26⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩,
  ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26697656320535, 3, [0, 3, 8], 17⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩,
  ⟨17901563169463, 3, [0, 3, 8, 9], 47⟩, ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩, ⟨17902095977015, 3, [0, 3, 4, 9], 41⟩, ⟨17902095983255, 3, [0, 3, 4], 33⟩, ⟨17902095985175, 3, [0, 3, 4, 9], 35⟩, ⟨17902637040279, 3, [0, 3, 9], 17⟩,
  ⟨17918738975383, 3, [0, 3, 7, 9], 23⟩, ⟨17919275846167, 3, [0, 3, 7, 9], 25⟩, ⟨17901563304599, 3, [0, 3, 4, 9], 43⟩, ⟨17902632852247, 3, [0, 4, 5, 9], 36⟩, ⟨17903169722903, 3, [0, 3, 4, 9], 37⟩
]

private theorem localIndexSound482 : checkSeedIndex localPlan482 localIndex482 = true :=
  index_of_summary_map localPlan482 (by decide +kernel)

private def localTags482 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 2969248201261499488462288843726187924112137145276829739, 396156145099954947022518061171949285973836744308365000736,
  2394559359067356620661693012565740264308600772352872485, 396533289890584642988268563663204717511614875319725391898, 3065036388863748167836452374792976436144695679478337578, 395868797801472171409020101291673964059554544676126195745,
  293357085610271932105292422467082546587363108469149729, 3160818821779622307883271846162057882137265992555692036, 395389887098900429327194931271324212715657394579214630946, 3831295851486814617343983044943418050738890167038054430,
  394910973472500282948194458418868201429115660567996661801, 3256601254607680139049144342970379948129952046489997335, 395198320771675776820603166824014118040631608017171251239, 3927078284404074068174510350563953651090392005731749917,
  394527843741901671726783104459493091036618812988035104810, 1245159935487556992208201855609489794636571141229711360, 3927078284404074068174510350563953649944489787382759442, 394432067155102483700804717052685839713873749347614261290,
  397012193284733853612933867386239624254537106230940078094, 394042983174306193949859375342474609499780135687792562182, 287354606081560066618429581312423088829698786959298565, 383128269901186369001675461485401974170067102157635588,
  293336623649322141589068540249857943792928427815206958, 149164623760330344431783153850440544731606444539908
]

private theorem localCoverage482 :
    indexedCliqueCoverage localPlan482 localIndex482 17903173913095 34977934638079 localTags482 = true := by decide +kernel

theorem localCovered482 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903173913095 x) (upper : packedSubset x 34977934638079)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan482 localIndex482 localIndexSound482
    localCoverage482 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows482 kept (equal rfl ▸ correct) noClique

private def localKeys483 : List Nat := []

private def localRows483 : List LiftReceipt := []

private theorem alignedRows483 :
    localRows483.map (fun row => row.record.core) = localKeys483 := by rfl

private def localPlan483 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch5[4]'(by decide), batch5[7]'(by decide), batch5[9]'(by decide),
  batch11[15]'(by decide), batch12[23]'(by decide)
]
  ears := #[]
  accepted := localKeys483.contains
  exactCore := true

private def localIndex483 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902100039183, 3, [2, 6, 9], 33⟩
]

private theorem localIndexSound483 : checkSeedIndex localPlan483 localIndex483 = true :=
  index_of_summary_map localPlan483 (by decide +kernel)

private def localTags483 : Array Nat :=
  #[
  383128361356543767980462123090664959583103481589530635, 4405930526064279928275590444931832950896466288512598062, 4405930526064278907428489682116442560772626388137676800, 766258001078234398053540059253627975265802790084612096,
  287354697426804154550436583145697350835643639625154563, 287354606082953884092011325696186875134655462965641220, 9679873272887626494341270415805728990042904428557500420, 4405930526064277206016655077424125243899589229027917836,
  392318925690832068984190657491757769585473099531808870400, 392318925690832068984185465194899234757844569035211476994, 373668646913
]

private theorem localCoverage483 :
    indexedCliqueCoverage localPlan483 localIndex483 17903173912071 34977934639103 localTags483 = true := by decide +kernel

theorem localCovered483 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903173912071 x) (upper : packedSubset x 34977934639103)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan483 localIndex483 localIndexSound483
    localCoverage483 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows483 kept (equal rfl ▸ correct) noClique

private def localKeys484 : List Nat := [17903173845527]

private def localRows484 : List LiftReceipt := [liftRows164[10]'(by decide)]

private theorem alignedRows484 :
    localRows484.map (fun row => row.record.core) = localKeys484 := by rfl

private def localPlan484 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide),
  batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide),
  batch4[26]'(by decide), batch4[27]'(by decide), batch4[57]'(by decide), batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide),
  batch4[63]'(by decide), batch5[0]'(by decide), batch8[43]'(by decide), batch10[12]'(by decide), batch10[22]'(by decide), batch11[6]'(by decide),
  batch12[20]'(by decide), batch12[29]'(by decide), batch13[32]'(by decide), batch16[26]'(by decide), batch19[3]'(by decide), batch20[61]'(by decide),
  batch28[12]'(by decide), batch32[6]'(by decide), batch34[58]'(by decide), batch37[29]'(by decide), batch39[49]'(by decide), batch41[10]'(by decide),
  batch49[15]'(by decide), batch49[16]'(by decide), batch51[49]'(by decide), batch54[12]'(by decide), batch55[32]'(by decide), batch55[33]'(by decide),
  batch55[42]'(by decide), batch90[45]'(by decide), batch93[21]'(by decide), batch93[22]'(by decide)
]
  ears := #[]
  accepted := localKeys484.contains
  exactCore := true

private def localIndex484 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩,
  ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩,
  ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901596787223, 3, [0, 3, 5, 6], 28⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095910423, 3, [2, 3, 4, 9], 34⟩,
  ⟨17902100038231, 3, [0, 3, 5, 9], 48⟩, ⟨17902100103695, 3, [6, 7, 9], 33⟩, ⟨17902163018263, 3, [0, 3, 4], 26⟩, ⟨17903710716439, 3, [0, 5, 7, 9], 33⟩, ⟨17906395005463, 3, [0, 3, 5, 9], 29⟩, ⟨17911222714903, 3, [0, 3, 7, 9], 35⟩,
  ⟨18451319046679, 2, [0, 2, 6, 7, 8], 18⟩, ⟨19002144408087, 3, [3, 7, 8, 9], 29⟩, ⟨20101660164631, 3, [3, 6, 9], 19⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26698188931607, 3, [0, 3, 8], 17⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩,
  ⟨17902100103735, 3, [0, 7, 8, 9], 45⟩, ⟨17902100111895, 3, [0, 4, 6, 7], 34⟩, ⟨17902632786455, 3, [0, 3, 4, 9], 41⟩, ⟨17902653751831, 3, [4, 5, 9], 25⟩, ⟨17903169653271, 3, [0, 3, 7, 9], 35⟩, ⟨17903169655319, 3, [0, 3, 7, 9], 41⟩,
  ⟨17903169913367, 3, [0, 5, 7, 9], 29⟩, ⟨17902100627991, 3, [0, 3, 5, 7], 33⟩, ⟨17903173845655, 3, [0, 3, 7, 9], 41⟩, ⟨17903173845783, 3, [0, 3, 7, 9], 41⟩
]

private theorem localIndexSound484 : checkSeedIndex localPlan484 localIndex484 = true :=
  index_of_summary_map localPlan484 (by decide +kernel)

private def localTags484 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 394815189578795009332072720201965282069314369377883062315, 293365854307880380705178843239166783217339067102990356,
  383128361401156487695631760343030688645917992041709572, 383128361378848936849762718432225701725666087193542702, 670475569723401851949695157709323793966437416470380590, 772257557423847641309662795403302671978922789675663368,
  766258092512673279057137453346945462959850641749704707, 287354697582909711222517866074910971244872217995247619, 4405930526062884749282794308122011929546455821457424388, 396150164542996791108850030675486117378024570443978117160,
  392606268604744423123896028577379387252829195768164454407, 392899534985729511072960389867414311773774985439788339206, 4405930526064280268698149381050736760241379515830763591, 287354606081592754660997534631210384433499249683468326,
  383128269901186028428539916468988163596907214799765508, 4405930526062884749282794308122010821614785600990412846, 394426107059522666143196890903725007256881677658758385687, 392510487633440305070248631888192163782007619395139080207,
  393665809063191927458392091047326126665235625841063563278, 4405930526064279587998415820851904315150371747734618183, 392797830547352659252469179391838682340646537071669481477, 383128269899824558730733401283627207419256899449065482,
  394521888030826784196843962356364228667268143074423078958, 392995343725564738413763232426625445632554735650830749705, 392899534985729511072960389862463760654274924622574256131, 6892969898066836612460352634883
]

private theorem localCoverage484 :
    indexedCliqueCoverage localPlan484 localIndex484 17903173845511 34977934573567 localTags484 = true := by decide +kernel

theorem localCovered484 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903173845511 x) (upper : packedSubset x 34977934573567)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan484 localIndex484 localIndexSound484
    localCoverage484 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows484 kept (equal rfl ▸ correct) noClique

private def localKeys485 : List Nat := []

private def localRows485 : List LiftReceipt := []

private theorem alignedRows485 :
    localRows485.map (fun row => row.record.core) = localKeys485 := by rfl

private def localPlan485 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[57]'(by decide),
  batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch5[0]'(by decide), batch5[9]'(by decide),
  batch10[12]'(by decide), batch11[14]'(by decide), batch12[29]'(by decide), batch41[10]'(by decide), batch43[13]'(by decide), batch52[62]'(by decide),
  batch55[32]'(by decide), batch55[33]'(by decide)
]
  ears := #[]
  accepted := localKeys485.contains
  exactCore := true

private def localIndex485 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩,
  ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902100103695, 3, [6, 7, 9], 33⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩, ⟨17902637105687, 3, [0, 3, 7, 9], 33⟩,
  ⟨17903169653271, 3, [0, 3, 7, 9], 35⟩, ⟨17903169655319, 3, [0, 3, 7, 9], 41⟩
]

private theorem localIndexSound485 : checkSeedIndex localPlan485 localIndex485 = true :=
  index_of_summary_map localPlan485 (by decide +kernel)

private def localTags485 : Array Nat :=
  #[
  293358546508393283110800942645384462100909524941209610, 383128361334247106170334551210690802960372320971915268, 383128361311944999842336244315301230034683830948200494, 670475569723400831087017504318328920957023619293118510,
  772253172562123725424418214080605921267252823486300168, 766258092468065323295104709233068185399020968095252483, 287354697516007135344559075711840297711524530627018755, 4405930526062884749282794308122011929545892862914068484,
  394617669002130902250491683489860140352763322067911118871, 392414706662136187016601235198983180494983207087608369157, 392707970120118000303859760081648439823170630405591339012, 393665803217185378134780418227626497696585148048604528711,
  293346854361490164696271574317584091897129690730856451, 293345392859852833793353370632675707072470360513183748, 574789686031518927970833631400787659637195313804869636, 393186877899641865233902904532791576662201013740751028231,
  676464893259202622894756797336090567513129403933720584, 392510487633440305070248639335632186512597433192093515784, 293339546853303510181680555893344840785763828788170760, 383128361178139848086418663589159994802218789084463108,
  383128361155833658370017305432208861383211498512515118, 2767039494688761446446
]

private theorem localCoverage485 :
    indexedCliqueCoverage localPlan485 localIndex485 17903173976583 34977934704639 localTags485 = true := by decide +kernel

theorem localCovered485 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903173976583 x) (upper : packedSubset x 34977934704639)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan485 localIndex485 localIndexSound485
    localCoverage485 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows485 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys486 : List Nat := []

private def localRows486 : List LiftReceipt := []

private theorem alignedRows486 :
    localRows486.map (fun row => row.record.core) = localKeys486 := by rfl

private def localPlan486 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide),
  batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch10[52]'(by decide),
  batch10[60]'(by decide), batch12[19]'(by decide), batch12[23]'(by decide), batch12[25]'(by decide), batch14[36]'(by decide), batch55[48]'(by decide)
]
  ears := #[]
  accepted := localKeys486.contains
  exactCore := true

private def localIndex486 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩,
  ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩,
  ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902100038223, 2, [1, 2, 6, 7, 9], 31⟩, ⟨17902100039183, 3, [2, 6, 9], 33⟩, ⟨17902100040207, 3, [7, 8, 9], 33⟩, ⟨17902636941847, 3, [0, 3, 7, 9], 33⟩, ⟨17903173812751, 3, [1, 7, 8], 33⟩
]

private theorem localIndexSound486 : checkSeedIndex localPlan486 localIndex486 = true :=
  index_of_summary_map localPlan486 (by decide +kernel)

private def localTags486 : Array Nat :=
  #[
  293362930991004530621024930558346892677320131232858122, 383128361311942617865767797746056987567042171360903172, 383128361490347898889278941001415805844403832786518062, 670475569723400831045479129450050299928779657249947694,
  772253172316815528240581359523712928034400478372757512, 766258092423461110639108095442289004959717468821258243, 287354697560610327153454926687229143364423205957926915, 4405930526062884749282794308122011929545329925845549060,
  393468297346481485606722922981800831664060108653894897686, 393276735403873249499427805401751602504182695440345665538, 392420640359720382121043833847217624704797890573146198017, 4405930526064278907464835760126186354172339862173515847,
  287354606081592754635034386547123446739757303614083086, 383128269901184327037474499210810157236584674981969924, 4405930526062884749282794308122010821614785579515707438, 393468297346481485606722923774065531845228879780888449039,
  393276735403873249499427805401762482578304810070984298507, 393378450072761562657517800739201074869927537337511907347, 4405930526064278226848178949663911151137820035344891975, 392318925690832068984211426441507421353194208736494161920,
  383128269899824558709964293077650411169472507676135430, 393755640260393839767664788842789074075458773496151474222, 392516428638532686829205821554841100277360948569199284228, 392420640359720382121043833842273117956140078494988369923,
  6892969897974602610616828166147
]

private theorem localCoverage486 :
    indexedCliqueCoverage localPlan486 localIndex486 17903173812743 34977934540799 localTags486 = true := by decide +kernel

theorem localCovered486 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903173812743 x) (upper : packedSubset x 34977934540799)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan486 localIndex486 localIndexSound486
    localCoverage486 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows486 kept (equal rfl ▸ correct) noClique

private def localKeys487 : List Nat := []

private def localRows487 : List LiftReceipt := []

private theorem alignedRows487 :
    localRows487.map (fun row => row.record.core) = localKeys487 := by rfl

private def localPlan487 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide),
  batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[4]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide),
  batch10[60]'(by decide), batch12[30]'(by decide), batch14[12]'(by decide), batch14[36]'(by decide), batch48[61]'(by decide)
]
  ears := #[]
  accepted := localKeys487.contains
  exactCore := true

private def localIndex487 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩,
  ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩,
  ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902100169231, 3, [6, 7, 9], 33⟩, ⟨17902632847887, 3, [1, 4, 7, 9], 42⟩, ⟨17902636941847, 3, [0, 3, 7, 9], 33⟩, ⟨17902096008719, 3, [1, 4, 5, 9], 39⟩
]

private theorem localIndexSound487 : checkSeedIndex localPlan487 localIndex487 = true :=
  index_of_summary_map localPlan487 (by decide +kernel)

private def localTags487 : Array Nat :=
  #[
  293357084962154461810821492677480309272593145996705802, 383128361267340446903972709586058624271967626269163524, 383128361401144237530422606558346006004595514636238894, 670475569723400150470360693856053717922503792465018926,
  772250249268939376037683705868558207283835185146298376, 766258092423460430074374253565362078211909980168388611, 287354697516008836756393680404157669925638335526862851, 4405930526062884749282794308122011929545329925845549060,
  393947202203002075874959906427782885432301735371227795477, 393085173461265013392133012023357813819336864902653612034, 392420637436717107459237997439847959235338363113862008833, 4405930526064278226900101918249259427423124998637092935,
  287354606081592754635034386547123446739757303614083084, 383128269901184327037474499210810157236584674981969924, 4405930526062884749282794308122010821614785579515707438, 393564078317785603660370320304806101140676375788937154573,
  393085173461265013392133012023368693930352467680711348233, 393857352006278878263948947777813463205603124742979784719, 293335162259188536678803452272703818846111414969761863, 383128361111236251361359110410698986484999539678642180,
  383128361088933804750993882576845950187518423486955566, 2748592750602166992942
]

private theorem localCoverage487 :
    indexedCliqueCoverage localPlan487 localIndex487 17903173943815 34977934671871 localTags487 = true := by decide +kernel

theorem localCovered487 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903173943815 x) (upper : packedSubset x 34977934671871)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan487 localIndex487 localIndexSound487
    localCoverage487 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows487 kept (equal rfl ▸ correct) noClique

private def localKeys488 : List Nat := []

private def localRows488 : List LiftReceipt := []

private theorem alignedRows488 :
    localRows488.map (fun row => row.record.core) = localKeys488 := by rfl

private def localPlan488 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide),
  batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide),
  batch4[57]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch10[52]'(by decide), batch10[60]'(by decide), batch12[29]'(by decide),
  batch14[36]'(by decide)
]
  ears := #[]
  accepted := localKeys488.contains
  exactCore := true

private def localIndex488 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩,
  ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩,
  ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902100103695, 3, [6, 7, 9], 33⟩,
  ⟨17902636941847, 3, [0, 3, 7, 9], 33⟩
]

private theorem localIndexSound488 : checkSeedIndex localPlan488 localIndex488 = true :=
  index_of_summary_map localPlan488 (by decide +kernel)

private def localTags488 : Array Nat :=
  #[
  394527842189433901933927415856192375626351826396351430673, 293346854272287183902149081751441237256658018137014275, 293355623237509678922597057577290411417717834544709636, 574789686053817631475162728911542597663043509631713284,
  393665800294182103472974907056833848101428181886071996423, 676463432025174234374206071348477747596460267703304200, 772254633506242426364070839228254219172052523043454984, 383128269899792550894309531518673992837474517095022595,
  4405930526062884770545575175470354364264812480472547374, 4405930526062884749283118752402894314286036577633505301, 392414706662136187016601559479846231653111958292490620929, 383128361289645275490906383989155901885840146525786116,
  766258003220477275113157079532486930306260553952067630, 287354697359901918954844713721090140675496009141583875, 383128269899792550894309531446064638238138203565326340, 4405930526062884770587112599600682814121005324283412526,
  4405930526062884749283119465441849832829699369433042960, 393372516375177367553075527164096800035517046179295793163, 383128361245039361423075165506059441470646810527076370, 4405930526064278226853371246522445978766368128423362606,
  287354608179224613329008336594540973617501149854109699, 9428329053157215584995299426308
]

private theorem localCoverage488 :
    indexedCliqueCoverage localPlan488 localIndex488 17903173878279 34977934737407 localTags488 = true := by decide +kernel

theorem localCovered488 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903173878279 x) (upper : packedSubset x 34977934737407)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan488 localIndex488 localIndexSound488
    localCoverage488 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows488 kept (equal rfl ▸ correct) noClique

private def localKeys489 : List Nat := []

private def localRows489 : List LiftReceipt := []

private theorem alignedRows489 :
    localRows489.map (fun row => row.record.core) = localKeys489 := by rfl

private def localPlan489 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys489.contains
  exactCore := true

private def localIndex489 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound489 : checkSeedIndex localPlan489 localIndex489 = true :=
  index_of_summary_map localPlan489 (by decide +kernel)

private def localTags489 : Array Nat :=
  #[
  438
]

private theorem localCoverage489 :
    indexedCliqueCoverage localPlan489 localIndex489 17903182168583 34977943126015 localTags489 = true := by decide +kernel

theorem localCovered489 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903182168583 x) (upper : packedSubset x 34977943126015)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan489 localIndex489 localIndexSound489
    localCoverage489 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows489 kept (equal rfl ▸ correct) noClique

private def localKeys490 : List Nat := [17903171682831, 17903171682863, 17905319166479, 17905319166511]

private def localRows490 : List LiftReceipt := [liftRows164[11]'(by decide), liftRows164[13]'(by decide), liftRows164[12]'(by decide), liftRows164[14]'(by decide)]

private theorem alignedRows490 :
    localRows490.map (fun row => row.record.core) = localKeys490 := by rfl

private def localPlan490 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[45]'(by decide), batch1[13]'(by decide), batch1[22]'(by decide), batch1[30]'(by decide), batch10[12]'(by decide),
  batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[28]'(by decide), batch10[29]'(by decide),
  batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch11[26]'(by decide), batch11[40]'(by decide), batch11[58]'(by decide),
  batch11[59]'(by decide), batch11[60]'(by decide), batch11[61]'(by decide), batch11[62]'(by decide), batch11[63]'(by decide), batch12[0]'(by decide),
  batch12[1]'(by decide), batch12[3]'(by decide), batch12[4]'(by decide), batch12[7]'(by decide), batch12[8]'(by decide), batch12[13]'(by decide),
  batch12[14]'(by decide), batch12[15]'(by decide), batch12[16]'(by decide), batch13[5]'(by decide), batch13[6]'(by decide), batch13[8]'(by decide),
  batch13[23]'(by decide), batch13[24]'(by decide), batch13[35]'(by decide), batch15[11]'(by decide), batch17[24]'(by decide), batch18[13]'(by decide),
  batch19[2]'(by decide), batch20[43]'(by decide), batch20[53]'(by decide), batch27[15]'(by decide), batch31[53]'(by decide), batch37[23]'(by decide),
  batch49[27]'(by decide), batch49[62]'(by decide), batch55[44]'(by decide), batch55[45]'(by decide), batch58[21]'(by decide), batch59[31]'(by decide),
  batch63[28]'(by decide)
]
  ears := #[]
  accepted := localKeys490.contains
  exactCore := true

private def localIndex490 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26698188866063, 3, [2, 9], 19⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩,
  ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846031, 3, [7, 8, 9], 33⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩,
  ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902096106031, 3, [1, 4, 7, 9], 39⟩, ⟨17902096368175, 2, [1, 3, 4, 5, 9], 26⟩, ⟨17902097941023, 3, [1, 6, 9], 33⟩,
  ⟨17902097941047, 2, [0, 3, 4, 8, 9], 29⟩, ⟨17902097941071, 3, [1, 6, 7, 9], 35⟩, ⟨17902097941079, 2, [0, 3, 5, 6], 30⟩, ⟨17902097941135, 3, [1, 5, 6, 9], 42⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩,
  ⟨17902097941271, 2, [0, 3, 5, 8, 9], 30⟩, ⟨17902097942039, 2, [0, 3, 4, 6], 30⟩, ⟨17902097943055, 2, [1, 4, 6, 9], 31⟩, ⟨17902097945111, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902097949207, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17902098203151, 3, [1, 5, 6, 9], 43⟩,
  ⟨17902098203159, 3, [5, 8, 9], 40⟩, ⟨17902098465295, 2, [1, 5, 6, 7, 9], 26⟩, ⟨17902098465303, 2, [0, 2, 5, 6, 9], 26⟩, ⟨17902114718223, 3, [3, 4, 9], 17⟩, ⟨17902114718231, 3, [0, 3, 4, 8], 26⟩, ⟨17902129398319, 3, [1, 6, 7, 9], 39⟩,
  ⟨17902131495439, 3, [1, 5, 6, 9], 35⟩, ⟨17902131495447, 3, [0, 3, 8, 9], 30⟩, ⟨17902165049879, 3, [0, 2, 9], 25⟩, ⟨17903171682839, 3, [0, 2, 6], 21⟩, ⟨17904245424663, 3, [1, 9], 25⟩, ⟨17905856037399, 3, [3, 8, 9], 24⟩,
  ⟨17906392908303, 3, [3, 7, 9], 23⟩, ⟨17910685778479, 3, [1, 4, 7, 9], 39⟩, ⟨17910687875599, 3, [1, 6, 7, 9], 28⟩, ⟨17918740939279, 3, [1, 3, 7, 9], 21⟩, ⟨19001609568783, 2, [1, 3, 5, 9], 17⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩,
  ⟨17902097943063, 3, [2, 3, 6, 9], 38⟩, ⟨17902114718247, 3, [0, 3, 4, 9], 29⟩, ⟨17903171683855, 3, [1, 6, 7, 9], 35⟩, ⟨17903171686927, 3, [1, 6, 7, 9], 39⟩, ⟨17905333846543, 3, [0, 6, 7, 9], 33⟩, ⟨17907464553007, 3, [0, 3, 7, 9], 31⟩,
  ⟨17919275713071, 3, [1, 2, 7, 9], 39⟩
]

private theorem localIndexSound490 : checkSeedIndex localPlan490 localIndex490 = true :=
  index_of_summary_map localPlan490 (by decide +kernel)

private def localTags490 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 395581451964467338265585302993429982856162603635463159827, 2490341791983227017628437837893517659910037209213702176, 396826556270722302619819915055014912275033739844391010335,
  3927078284404074068174510355529087882165459551104405507, 392420687219073435322136322593929221857741710698283204650, 392612235916754785363465226690365901399928754797108858916, 1251139029652020386491117646770412664251012954066128942,
  3927078284404074068174510350563953649944489787382759442, 3071038867811246500270250385412259176333154107005796394, 396730773929261780094039592439961175245530322355584368673, 293354161491947419987659277084225994270285873257254914,
  383128361534953472674743238546048804042414896819601412, 383128361490351301712948150386050439590478193418960942, 670475569723403553278453012665083868782986655519997998, 772267787556196289255069627829709843298289337258672136,
  766258092579569049287757824940746868995138719242780675, 287354697694419902580142479613395458963879197296295939, 4405930526062884749282794308122011929547300250682523652, 394426107059522666143196890507607164276132667645358641200,
  394234545116914430035901772293731426223894891643959185418, 393186880822645139895708416342378287306216519625068449801, 4405930526064284692311804087806878680197440669196091463, 287354606081592754692150048131819121975280730955780120,
  383128269901187049374294319596540278663653438304157700, 4405930526062884749282794308122010821614785613875445806, 392989392489960895338485941120372356774548316774045192217, 392893611518656777284838218644986994669723480098152321045,
  394144690535686320432182383234359319545919960836246540307, 4405930526064292859021110331169049042017122579353305159, 392989392489960895359779549264667262900162782983211126792, 383128269899824558772271934608230856976176057170726925,
  394713449973435020304138755734758017315220485477580996654, 393474226659560768718456442817341053340989372896177754124, 393186882284146777226611334541108941848840036420572938243, 6892969898122178252056364843011
]

private theorem localCoverage490 :
    indexedCliqueCoverage localPlan490 localIndex490 17903171682823 34977932410879 localTags490 = true := by decide +kernel

theorem localCovered490 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903171682823 x) (upper : packedSubset x 34977932410879)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan490 localIndex490 localIndexSound490
    localCoverage490 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows490 kept (equal rfl ▸ correct) noClique

private def localKeys491 : List Nat := []

private def localRows491 : List LiftReceipt := []

private theorem alignedRows491 :
    localRows491.map (fun row => row.record.core) = localKeys491 := by rfl

private def localPlan491 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide),
  batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch11[13]'(by decide), batch11[14]'(by decide), batch11[15]'(by decide),
  batch11[18]'(by decide), batch11[63]'(by decide), batch12[0]'(by decide), batch12[1]'(by decide), batch12[4]'(by decide), batch12[7]'(by decide),
  batch12[11]'(by decide), batch12[12]'(by decide)
]
  ears := #[]
  accepted := localKeys491.contains
  exactCore := true

private def localIndex491 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩,
  ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩,
  ⟨17902095975959, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097941271, 2, [0, 3, 5, 8, 9], 30⟩, ⟨17902097943055, 2, [1, 4, 6, 9], 31⟩, ⟨17902097945111, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17902098072079, 3, [5, 6, 7, 9], 39⟩, ⟨17902098072087, 3, [0, 8, 9], 37⟩
]

private theorem localIndexSound491 : checkSeedIndex localPlan491 localIndex491 = true :=
  index_of_summary_map localPlan491 (by decide +kernel)

private def localTags491 : Array Nat :=
  #[
  293355623415915640510842042709576156444276767052201994, 383128361311942958148134718684520450941931082400792580, 383128361267340446903972709586058623117920217726779438, 670475569723400150428822318987775096894259813241454638,
  772254633840753604342030186352499195782553680451141640, 766258092445761515555271797645361278304783947245289475, 287354697471409047771167038813403458021065777691754499, 4405930526062884749282794308122011929545611379347423236,
  393564078317785603660370319829455259942384569665293651987, 393276735403873249499427805401755229263194795254160232459, 392707968658616362972956841877963607291355051486754312196, 4405930526064281289436211909836895770166061388221775943,
  287354606081592754660995553927147527825059411084513295, 383128269901185347910536746318874685503903898337673220, 4405930526062884749282794308122010821614785592400281646, 392510487633440305070248956961328377897190349310591635468,
  392414706662136187016601235198990433699412757462175125515, 393186873515136953241193825323954123374313283944924254217, 4405930526064281969954215079987009248258501784795217991, 392510487633440305091511411641390769743189056061833089027,
  383128269899824558720348569882070009369183126158774279, 393468297346481485606722598775198391103530259915036688430, 392899533524227873742057471663728270168565839302100193286, 392707970120118000303859760076700306536862210348086984707,
  6892969898029943124312933531651
]

private theorem localCoverage491 :
    indexedCliqueCoverage localPlan491 localIndex491 17903171813895 34977932541951 localTags491 = true := by decide +kernel

theorem localCovered491 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903171813895 x) (upper : packedSubset x 34977932541951)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan491 localIndex491 localIndexSound491
    localCoverage491 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows491 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys492 : List Nat := []

private def localRows492 : List (CompactReceipt compactLiftSeed) := []

private theorem alignedRows492 :
    localRows492.map (fun row => row.record.core) = localKeys492 := by rfl

private def localPlan492 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  outerSeeds[5]'(by decide), outerSeeds[6]'(by decide), outerSeeds[7]'(by decide), outerSeeds[8]'(by decide), outerSeeds[9]'(by decide), outerSeeds[11]'(by decide),
  outerSeeds[12]'(by decide), outerSeeds[13]'(by decide), outerSeeds[14]'(by decide), outerSeeds[15]'(by decide), outerSeeds[16]'(by decide), outerSeeds[17]'(by decide),
  outerSeeds[26]'(by decide), outerSeeds[27]'(by decide), outerSeeds[28]'(by decide), outerSeeds[29]'(by decide), outerSeeds[30]'(by decide), outerSeeds[39]'(by decide),
  outerSeeds[40]'(by decide), outerSeeds[41]'(by decide), outerSeeds[42]'(by decide), outerSeeds[43]'(by decide), outerSeeds[46]'(by decide), outerSeeds[48]'(by decide),
  outerSeeds[65]'(by decide), outerSeeds[73]'(by decide)
]
  ears := #[]
  accepted := localKeys492.contains
  exactCore := true

private def localIndex492 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩,
  ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩,
  ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095910423, 3, [2, 3, 4, 9], 34⟩, ⟨17902095911439, 2, [5, 6, 7, 9], 31⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902097941079, 2, [0, 3, 5, 6], 30⟩,
  ⟨17902097941135, 3, [1, 5, 6, 9], 42⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097941271, 2, [0, 3, 5, 8, 9], 30⟩, ⟨17902097945111, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902098006543, 3, [5, 6, 7, 9], 43⟩,
  ⟨17901561137687, 3, [0, 3, 8, 9], 33⟩, ⟨17903171748375, 3, [0, 3, 7, 8], 42⟩
]

private theorem localIndexSound492 : checkSeedIndex localPlan492 localIndex492 = true :=
  compact_index_of_summary_map localPlan492 (by decide +kernel)

private def localTags492 : Array Nat :=
  #[
  293362931057906766216616799982954047495265215750799370, 383128361468050216232050606306051259099803079181991940, 383128361334245064476133025579910021558117354687365166, 670475569723401171296692269237304797532204106747215918,
  772257556977832737339050332568961178578974271550455816, 766258092512665792845065192700749268712294693361418243, 287354697538307880543089698853376034431198440819261443, 4405930526062884749282794308122011929546455817162457092,
  394138764145610311982254700202328366983952297391792525336, 392510487633440305070248631888183701559524734022849859599, 392995314495531991795704868352927582288841007534457425927, 4405930526064280949179806473191106444934106438099664967,
  287354606081592754676572919871727096296676461336072213, 383128269901186368705714540548916799343265620920500228, 4405930526062884749282794308122010821614785605285314606, 392797830547352659231191146949694525132313369189980901390,
  392414706662136187016601235198992851606392218941653192717, 393474222275055856725747688206287763970385975967878418444, 4405930526064280268557957365870296414271056114941820999, 392797830547352659252469178837241544740796173916861960198,
  383128269899824558735925618913999520783449802234335242, 393659859289089721714017392153592179751482602318194737198, 393186880822645139895708416342377078122142487963960021001, 392995314495531991795704868347975822280414820235487739907,
  6892969898085283075059085475843
]

private theorem localCoverage492 :
    indexedCliqueCoverage localPlan492 localIndex492 17903171748359 34977932476415 localTags492 = true := by decide +kernel

theorem localCovered492 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903171748359 x) (upper : packedSubset x 34977932476415)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan492 localIndex492 localIndexSound492
    localCoverage492 h (by decide) F lower upper correct sorted present noClique absent
  exact compact_receipt_excludes h F alignedRows492 kept (equal rfl ▸ correct) noClique

private def localKeys493 : List Nat := []

private def localRows493 : List (CompactReceipt compactLiftSeed) := []

private theorem alignedRows493 :
    localRows493.map (fun row => row.record.core) = localKeys493 := by rfl

private def localPlan493 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  outerSeeds[5]'(by decide), outerSeeds[7]'(by decide), outerSeeds[8]'(by decide), outerSeeds[9]'(by decide), outerSeeds[10]'(by decide), outerSeeds[11]'(by decide),
  outerSeeds[12]'(by decide), outerSeeds[13]'(by decide), outerSeeds[14]'(by decide), outerSeeds[15]'(by decide), outerSeeds[16]'(by decide), outerSeeds[17]'(by decide),
  outerSeeds[26]'(by decide), outerSeeds[27]'(by decide), outerSeeds[28]'(by decide), outerSeeds[29]'(by decide), outerSeeds[30]'(by decide), outerSeeds[32]'(by decide),
  outerSeeds[33]'(by decide), outerSeeds[41]'(by decide), outerSeeds[42]'(by decide), outerSeeds[43]'(by decide), outerSeeds[46]'(by decide), outerSeeds[48]'(by decide),
  outerSeeds[50]'(by decide)
]
  ears := #[]
  accepted := localKeys493.contains
  exactCore := true

private def localIndex493 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩,
  ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩,
  ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095910423, 3, [2, 3, 4, 9], 34⟩, ⟨17902095911439, 2, [5, 6, 7, 9], 31⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩,
  ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097941271, 2, [0, 3, 5, 8, 9], 30⟩, ⟨17902097945111, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902098006543, 3, [5, 6, 7, 9], 43⟩,
  ⟨17902098072087, 3, [0, 8, 9], 37⟩
]

private theorem localIndexSound493 : checkSeedIndex localPlan493 localIndex493 = true :=
  compact_index_of_summary_map localPlan493 (by decide +kernel)

private def localTags493 : Array Nat :=
  #[
  293362931035606021018086176841418329222616854244818954, 383128361468050216232050606306051259099803079181991940, 383128361334245064476133025579910021558117354687365166, 670475569723401171291499972378769969903673610417995822,
  772257556977832737339050332568961178578974271550455816, 766258092512665792845065192700749268712294693361418243, 287354697538307880543089698853376034430916965842550787, 4405930526062884749282794308122011929546455812867489796,
  394138764145610311982254700202328366983952297391792525336, 392414706662136187016601235198986807235548562827713384463, 392995313034030354464801950149242749572557987878524882951, 393570017861376348088424266927375105223759917885670424647,
  293348315595518553216822300303988188909213433521766403, 293346854071580477115373473477544085811342800434626564, 574789686053814909216227361403834890665621105532600324, 393570006169363249441201246217547511089831722492445065223,
  676467816307078775097654450991245196029974328612421640, 392510487633440305070248639335635813290056277079617634312, 293342469789675936391925093838403118533858056135315466, 383128361267338745492138104893741307398086016728170500,
  383128361222735893965609174856816016201156595915489326, 2767039494701646348334
]

private theorem localCoverage493 :
    indexedCliqueCoverage localPlan493 localIndex493 17903171879431 34977932607487 localTags493 = true := by decide +kernel

theorem localCovered493 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903171879431 x) (upper : packedSubset x 34977932607487)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan493 localIndex493 localIndexSound493
    localCoverage493 h (by decide) F lower upper correct sorted present noClique absent
  exact compact_receipt_excludes h F alignedRows493 kept (equal rfl ▸ correct) noClique

private def localKeys494 : List Nat := [17903171715599]

private def localRows494 : List (CompactReceipt compactLiftSeed) := [compactReceipt0]

private theorem alignedRows494 :
    localRows494.map (fun row => row.record.core) = localKeys494 := by rfl

private def localPlan494 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  outerSeeds[0]'(by decide), outerSeeds[1]'(by decide), outerSeeds[2]'(by decide), outerSeeds[3]'(by decide), outerSeeds[4]'(by decide), outerSeeds[9]'(by decide),
  outerSeeds[10]'(by decide), outerSeeds[11]'(by decide), outerSeeds[12]'(by decide), outerSeeds[13]'(by decide), outerSeeds[14]'(by decide), outerSeeds[15]'(by decide),
  outerSeeds[16]'(by decide), outerSeeds[17]'(by decide), outerSeeds[18]'(by decide), outerSeeds[19]'(by decide), outerSeeds[20]'(by decide), outerSeeds[21]'(by decide),
  outerSeeds[22]'(by decide), outerSeeds[23]'(by decide), outerSeeds[24]'(by decide), outerSeeds[25]'(by decide), outerSeeds[36]'(by decide), outerSeeds[38]'(by decide),
  outerSeeds[42]'(by decide), outerSeeds[45]'(by decide), outerSeeds[47]'(by decide), outerSeeds[51]'(by decide), outerSeeds[54]'(by decide), outerSeeds[56]'(by decide),
  outerSeeds[57]'(by decide), outerSeeds[60]'(by decide), outerSeeds[61]'(by decide), outerSeeds[62]'(by decide), outerSeeds[64]'(by decide), outerSeeds[66]'(by decide),
  outerSeeds[70]'(by decide), outerSeeds[78]'(by decide)
]
  ears := #[]
  accepted := localKeys494.contains
  exactCore := true

private def localIndex494 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26698188866063, 3, [2, 9], 19⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩,
  ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095876639, 3, [7, 8, 9], 32⟩, ⟨17902095876655, 2, [0, 1, 3, 7, 9], 29⟩, ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩,
  ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902096400911, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902097941071, 3, [1, 6, 7, 9], 35⟩,
  ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097943055, 2, [1, 4, 6, 9], 31⟩, ⟨17902097973783, 3, [6, 7, 9], 33⟩, ⟨17902098203151, 3, [1, 5, 6, 9], 43⟩, ⟨17902129431055, 3, [1, 3, 7, 9], 41⟩, ⟨17904243360271, 2, [0, 1, 3, 7, 9], 22⟩,
  ⟨17906390843919, 3, [1, 3, 7, 9], 41⟩, ⟨17910687875599, 3, [1, 6, 7, 9], 28⟩, ⟨17918740939279, 3, [1, 3, 7, 9], 21⟩, ⟨19001607504399, 2, [2, 3, 5, 7, 9], 17⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨17902097977871, 3, [1, 6, 7, 9], 38⟩,
  ⟨17903169619471, 3, [1, 2, 7, 9], 39⟩, ⟨17902112653839, 3, [4, 5, 9], 35⟩
]

private theorem localIndexSound494 : checkSeedIndex localPlan494 localIndex494 = true :=
  compact_index_of_summary_map localPlan494 (by decide +kernel)

private def localTags494 : Array Nat :=
  #[
  478910794450826953201532638431650909094371805115383818, 3831295851486814617343983044943342565509482891107762189, 395198319310107224663615539057894707278732728338811060265, 4405930526064280608861414353280723319232662232025337885,
  394042983174306193949921682904777027431322501644012752915, 393851421231697957842658043149078122720612667044357672977, 287354606081560066618430532037075075985988988564934679, 383128269901192153604605836814957401661552772187553796,
  383128269899792572193436239120871677535432728816779310, 4405930526062884770633844301293608948214168524497616942, 394719407055045412703028045641955829706870208356456075269, 293354161891977564409393215883283336249147710398267395,
  293342469834277426788986340121474556233219801613205508, 574789685986913354185369333856154662596046528340426756, 393282682254972180581996993748609692858950661848433164295, 4405930526062884749282801918977448035107869911356211208,
  392797830547352659231191146632793964333452165107551899664, 395772988970380887307731900001012670972909973309401468937, 293354161646669367225556361326390693501336541022388227, 293362930634192607444534960293775401470981647201337348,
  574789686165319315773614318988440408781174027112546308, 394623599776711822693128447949105007251590301267127697415, 676470739354954927300552104646399953674027769257984008, 392797830547352659231190829403239794519787527880787034120,
  293345392926755069388945240057282860735787537036283916, 383128361311940916453933193053739670693160561819910148, 383128361267339085774505025832204769619490486358573102, 1604894618066534924334
]

private theorem localCoverage494 :
    indexedCliqueCoverage localPlan494 localIndex494 17903171715591 34977932443647 localTags494 = true := by decide +kernel

theorem localCovered494 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903171715591 x) (upper : packedSubset x 34977932443647)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan494 localIndex494 localIndexSound494
    localCoverage494 h (by decide) F lower upper correct sorted present noClique absent
  exact compact_receipt_excludes h F alignedRows494 kept (equal rfl ▸ correct) noClique

private def localKeys495 : List Nat := []

private def localRows495 : List (CompactReceipt compactLiftSeed) := []

private theorem alignedRows495 :
    localRows495.map (fun row => row.record.core) = localKeys495 := by rfl

private def localPlan495 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  outerSeeds[9]'(by decide), outerSeeds[10]'(by decide), outerSeeds[11]'(by decide), outerSeeds[12]'(by decide), outerSeeds[13]'(by decide), outerSeeds[14]'(by decide),
  outerSeeds[15]'(by decide), outerSeeds[16]'(by decide), outerSeeds[20]'(by decide), outerSeeds[21]'(by decide), outerSeeds[22]'(by decide), outerSeeds[23]'(by decide),
  outerSeeds[24]'(by decide), outerSeeds[25]'(by decide), outerSeeds[31]'(by decide), outerSeeds[42]'(by decide), outerSeeds[45]'(by decide), outerSeeds[47]'(by decide),
  outerSeeds[49]'(by decide)
]
  ears := #[]
  accepted := localKeys495.contains
  exactCore := true

private def localIndex495 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩,
  ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩,
  ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097943055, 2, [1, 4, 6, 9], 31⟩, ⟨17902097973783, 3, [6, 7, 9], 33⟩,
  ⟨17902098072079, 3, [5, 6, 7, 9], 39⟩
]

private theorem localIndexSound495 : checkSeedIndex localPlan495 localIndex495 = true :=
  compact_index_of_summary_map localPlan495 (by decide +kernel)

private def localTags495 : Array Nat :=
  #[
  293355623371314150113780796426504719898980044040241162, 383128361267340446903972709586058624273093521881038852, 383128361378843492331891983416810287731947153130127406, 670475569723400150428822318987775096894259834716160046,
  772256095253187954450825897471188965188003595521556488, 766258092445760494708171034829970888180117227010523139, 287354697582912093199086312644155214868250140279570435, 4405930526062884749282794308122011929545611379347423236,
  393276735403873249499428129761859741267177597563185401873, 393085173461265013392133012023361440559902220642758627337, 392707968658616362972956841877963607254461563339335208964, 4405930526064281289415442722402756459651939402904895559,
  287354606081592754660995316242659985032046630452662283, 383128269901185347900152152601805030246842897089298436, 4405930526062884749282794308122010821614785592400805934, 392510487633440305070248957040556540411454686904135585804,
  392414706662136187016601235198988015847773528203825713161, 393186873515136953241193825323960168003411357090797785102, 293338085240162453286109236500833533139502365328867399, 383128361200435489049445472653743762455474199090561028,
  383128361155833658370017305432208861383211498512449582, 2748592750615051960366
]

private theorem localCoverage495 :
    indexedCliqueCoverage localPlan495 localIndex495 17903171846663 34977932574719 localTags495 = true := by decide +kernel

theorem localCovered495 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903171846663 x) (upper : packedSubset x 34977932574719)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan495 localIndex495 localIndexSound495
    localCoverage495 h (by decide) F lower upper correct sorted present noClique absent
  exact compact_receipt_excludes h F alignedRows495 kept (equal rfl ▸ correct) noClique

private def localKeys496 : List Nat := []

private def localRows496 : List (CompactReceipt compactLiftSeed) := []

private theorem alignedRows496 :
    localRows496.map (fun row => row.record.core) = localKeys496 := by rfl

private def localPlan496 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  outerSeeds[5]'(by decide), outerSeeds[7]'(by decide), outerSeeds[8]'(by decide), outerSeeds[9]'(by decide), outerSeeds[10]'(by decide), outerSeeds[11]'(by decide),
  outerSeeds[12]'(by decide), outerSeeds[13]'(by decide), outerSeeds[14]'(by decide), outerSeeds[16]'(by decide), outerSeeds[17]'(by decide), outerSeeds[20]'(by decide),
  outerSeeds[21]'(by decide), outerSeeds[22]'(by decide), outerSeeds[23]'(by decide), outerSeeds[24]'(by decide), outerSeeds[25]'(by decide), outerSeeds[26]'(by decide),
  outerSeeds[27]'(by decide), outerSeeds[29]'(by decide), outerSeeds[30]'(by decide), outerSeeds[42]'(by decide), outerSeeds[47]'(by decide), outerSeeds[48]'(by decide)
]
  ears := #[]
  accepted := localKeys496.contains
  exactCore := true

private def localIndex496 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩,
  ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩,
  ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩,
  ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095911439, 2, [5, 6, 7, 9], 31⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097973783, 3, [6, 7, 9], 33⟩, ⟨17902098006543, 3, [5, 6, 7, 9], 43⟩
]

private theorem localIndexSound496 : checkSeedIndex localPlan496 localIndex496 = true :=
  compact_index_of_summary_map localPlan496 (by decide +kernel)

private def localTags496 : Array Nat :=
  #[
  394527839266430627272121579448822710193785787084486344721, 293346854272287183902149081751441366383585059127164931, 293354161735872348019678853892457695134698170022232068, 574789686053814909216227361403834890667028480416153604,
  394240484660505174463956369226007615316877514406541918215, 676466354983847405782981232437489447682479525229428744, 772259018011154419072825450282752368021111490841083912, 383128269899792550894309531518674029730962664514125827,
  4405930526062884770555959689959261505257535875291938862, 4405930526062884749283118990084964005439820099916402701, 392414706662136187016601559717530719195904971073122668545, 383128361490349940583480466632196586092030809470341127,
  766258003220478636201086388418062162776446318981021742, 287354697426804154550436583145697350833673314788179971, 383128269899792550894309531446064638238982628495458308, 4405930526062884770607882024719309667428140085937111086,
  4405930526062884749283119306987942655940253440694554629, 392606268604744423123896353888206132986500689398835777540, 383128361468047153690748317859880087571737857355091980, 4405930526064278907397335900965233595001461049592774702,
  287354608179227675870310625040712143988968035768143877, 9428329053157216147945252847620
]

private theorem localCoverage496 :
    indexedCliqueCoverage localPlan496 localIndex496 17903171781127 34977932640255 localTags496 = true := by decide +kernel

theorem localCovered496 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903171781127 x) (upper : packedSubset x 34977932640255)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan496 localIndex496 localIndexSound496
    localCoverage496 h (by decide) F lower upper correct sorted present noClique absent
  exact compact_receipt_excludes h F alignedRows496 kept (equal rfl ▸ correct) noClique

private def localKeys497 : List Nat := [17903180071439, 17903180071471, 17905327555087, 17905327555119]

private def localRows497 : List (CompactReceipt compactLiftSeed) := [compactReceipt1, compactReceipt3, compactReceipt2, compactReceipt4]

private theorem alignedRows497 :
    localRows497.map (fun row => row.record.core) = localKeys497 := by rfl

private def localPlan497 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  outerSeeds[0]'(by decide), outerSeeds[1]'(by decide), outerSeeds[2]'(by decide), outerSeeds[3]'(by decide), outerSeeds[4]'(by decide), outerSeeds[9]'(by decide),
  outerSeeds[10]'(by decide), outerSeeds[11]'(by decide), outerSeeds[12]'(by decide), outerSeeds[13]'(by decide), outerSeeds[14]'(by decide), outerSeeds[15]'(by decide),
  outerSeeds[16]'(by decide), outerSeeds[17]'(by decide), outerSeeds[34]'(by decide), outerSeeds[35]'(by decide), outerSeeds[37]'(by decide), outerSeeds[38]'(by decide),
  outerSeeds[39]'(by decide), outerSeeds[40]'(by decide), outerSeeds[41]'(by decide), outerSeeds[42]'(by decide), outerSeeds[43]'(by decide), outerSeeds[44]'(by decide),
  outerSeeds[45]'(by decide), outerSeeds[46]'(by decide), outerSeeds[51]'(by decide), outerSeeds[52]'(by decide), outerSeeds[53]'(by decide), outerSeeds[55]'(by decide),
  outerSeeds[58]'(by decide), outerSeeds[59]'(by decide), outerSeeds[60]'(by decide), outerSeeds[61]'(by decide), outerSeeds[63]'(by decide), outerSeeds[64]'(by decide),
  outerSeeds[67]'(by decide), outerSeeds[68]'(by decide), outerSeeds[69]'(by decide), outerSeeds[71]'(by decide), outerSeeds[72]'(by decide), outerSeeds[74]'(by decide),
  outerSeeds[75]'(by decide), outerSeeds[76]'(by decide), outerSeeds[77]'(by decide), outerSeeds[79]'(by decide)
]
  ears := #[]
  accepted := localKeys497.contains
  exactCore := true

private def localIndex497 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26698188866063, 3, [2, 9], 19⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩,
  ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902096106031, 3, [1, 4, 7, 9], 39⟩, ⟨17902096368175, 2, [1, 3, 4, 5, 9], 26⟩, ⟨17902097941023, 3, [1, 6, 9], 33⟩, ⟨17902097941071, 3, [1, 6, 7, 9], 35⟩,
  ⟨17902097941079, 2, [0, 3, 5, 6], 30⟩, ⟨17902097941135, 3, [1, 5, 6, 9], 42⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097941271, 2, [0, 3, 5, 8, 9], 30⟩, ⟨17902097942039, 2, [0, 3, 4, 6], 30⟩,
  ⟨17902097943055, 2, [1, 4, 6, 9], 31⟩, ⟨17902097945111, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902098203151, 3, [1, 5, 6, 9], 43⟩, ⟨17902098465295, 2, [1, 5, 6, 7, 9], 26⟩, ⟨17902129398319, 3, [1, 6, 7, 9], 39⟩, ⟨17902131495439, 3, [1, 5, 6, 9], 35⟩,
  ⟨17906392908303, 3, [3, 7, 9], 23⟩, ⟨17910685778479, 3, [1, 4, 7, 9], 39⟩, ⟨17910687875599, 3, [1, 6, 7, 9], 28⟩, ⟨17918740939279, 3, [1, 3, 7, 9], 21⟩, ⟨19001609568783, 2, [1, 3, 5, 9], 17⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩,
  ⟨17902097943063, 3, [2, 3, 6, 9], 38⟩, ⟨17902114718247, 3, [0, 3, 4, 9], 29⟩, ⟨17902123106831, 3, [1, 3, 4, 8], 29⟩, ⟨17903171683855, 3, [1, 6, 7, 9], 35⟩, ⟨17903171686927, 3, [1, 6, 7, 9], 39⟩, ⟨17903180071447, 3, [0, 6, 7, 8], 37⟩,
  ⟨17906399199791, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17907472941583, 3, [1, 3, 7, 9], 45⟩, ⟨17919284101647, 3, [1, 7, 9], 27⟩, ⟨22302828806663, 3, [1, 3, 7, 9], 33⟩
]

private theorem localIndexSound497 : checkSeedIndex localPlan497 localIndex497 = true :=
  compact_index_of_summary_map localPlan497 (by decide +kernel)

private def localTags497 : Array Nat :=
  #[
  478910794785338131179491985554686683184097227705090058, 3831295851486814617343983044943342565509482891107762189, 395198320771631162739722180181580819466736541481753509929, 392612238930276787168104200697067402523558689675042422816,
  1251139029585116789776444905635916512236172036148432930, 3927078284404074068174510350563953649944489787382759442, 3071038867543637217605515036037416701153786330123796522, 395581402273567761959873770923315371921270971290934706209,
  293352699990309748797180904855982335071678486192852994, 383128361490351301712948150386050440747340351727861764, 383128361445749130751153062226052076295966598280511534, 670475569723402872713719170788156942033771783393509422,
  772264864508320137052171974163674753277704234040754184, 766258092557267623524493359922284205525968470537404419, 287354697649817731618347391453397058775316513375387651, 4405930526062884749282794308122011929547018775705812996,
  394234545116914430035902097049982795262276758403192197156, 394042983174306193928606978915336428613229446477092425747, 393186880822645139895708416342378287269323031477649346569, 4405930526064284011736685652212882098191164813001228359,
  287354606081592754686957592816959265818075047538593814, 383128269901187049363909725879470623406592437055782916, 4405930526062884749282794308122010821614785613875445806, 392989392489960895338485940961916031746019641586956570647,
  392893611518656777284838218644984576818084250839802908691, 393953128593078084324887589855963113046328389187624177681, 4405930526064289115909881903987416117267910333573759047, 392989392489960895359774356967808728072534252486881775624,
  383128269899824558761887340891161201719115064512286732, 394521888030826784196843962356364228667268143083013079086, 393378445688256650664809046128142950091193587071866572811, 393186882284146777226611334541108941830393292346863386627,
  6892969898122178252056364843011
]

private theorem localCoverage497 :
    indexedCliqueCoverage localPlan497 localIndex497 17903180071431 34977940799487 localTags497 = true := by decide +kernel

theorem localCovered497 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903180071431 x) (upper : packedSubset x 34977940799487)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan497 localIndex497 localIndexSound497
    localCoverage497 h (by decide) F lower upper correct sorted present noClique absent
  exact compact_receipt_excludes h F alignedRows497 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys498 : List Nat := []

private def localRows498 : List LiftReceipt := []

private theorem alignedRows498 :
    localRows498.map (fun row => row.record.core) = localKeys498 := by rfl

private def localPlan498 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide),
  batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch11[13]'(by decide), batch11[14]'(by decide), batch11[15]'(by decide),
  batch11[18]'(by decide), batch11[63]'(by decide), batch12[0]'(by decide), batch12[1]'(by decide), batch12[4]'(by decide), batch12[7]'(by decide),
  batch12[11]'(by decide), batch12[12]'(by decide)
]
  ears := #[]
  accepted := localKeys498.contains
  exactCore := true

private def localIndex498 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩,
  ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩,
  ⟨17902095975959, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097941271, 2, [0, 3, 5, 8, 9], 30⟩, ⟨17902097943055, 2, [1, 4, 6, 9], 31⟩, ⟨17902097945111, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17902098072079, 3, [5, 6, 7, 9], 39⟩, ⟨17902098072087, 3, [0, 8, 9], 37⟩
]

private theorem localIndexSound498 : checkSeedIndex localPlan498 localIndex498 = true :=
  index_of_summary_map localPlan498 (by decide +kernel)

private def localTags498 : Array Nat :=
  #[
  293355623415915640510842042709576156444276767052201994, 383128361311942958148134718684520450941931082400792580, 383128361267340446903972709586058623117920217726779438, 670475569723400150428822318987775096894259813241454638,
  772254633840753604342030186352499195782553680451141640, 766258092445761515555271797645361278304783947245289475, 287354697582912773763820154521082049384307585221656579, 4405930526062884749282794308122011929545611379347423236,
  393564078317785603660370319829455259942384569665293651987, 393276735403873249499427805401755229263194795254160232459, 392707968658616362972956841877963607291355051486754312196, 4405930526064281289436211909836895770166061388221775943,
  287354606081592754660995553927147527825059411084513295, 383128269901185688192903667257338148878511330105884676, 4405930526062884749282794308122010821614785592400937006, 392510487633440305070248956961328377897190349310591635468,
  392414706662136187016601235198990433699412757462175125515, 393186873515136953241193825323954123374313283944924254217, 4405930526064281969954215079987009248258501784795217991, 392606268604744423145158808330587664067165227256969564163,
  383128269899824558720348569882070009369183126158774279, 393468297346481485606722598775198391103530259915036753966, 392899533524227873742057471663728270168565839302100193286, 392707970120118000303859760076700306536862210348086984707,
  6892969898029943124312933531651
]

private theorem localCoverage498 :
    indexedCliqueCoverage localPlan498 localIndex498 17903180202503 34977940930559 localTags498 = true := by decide +kernel

theorem localCovered498 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903180202503 x) (upper : packedSubset x 34977940930559)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan498 localIndex498 localIndexSound498
    localCoverage498 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows498 kept (equal rfl ▸ correct) noClique

private def localKeys499 : List Nat := []

private def localRows499 : List LiftReceipt := []

private theorem alignedRows499 :
    localRows499.map (fun row => row.record.core) = localKeys499 := by rfl

private def localPlan499 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide), batch6[19]'(by decide),
  batch10[37]'(by decide), batch11[1]'(by decide), batch11[5]'(by decide), batch11[8]'(by decide), batch11[62]'(by decide), batch11[63]'(by decide),
  batch12[0]'(by decide), batch12[1]'(by decide), batch12[7]'(by decide), batch12[10]'(by decide), batch43[59]'(by decide), batch55[46]'(by decide)
]
  ears := #[]
  accepted := localKeys499.contains
  exactCore := true

private def localIndex499 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902097941135, 3, [1, 5, 6, 9], 42⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩,
  ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097941271, 2, [0, 3, 5, 8, 9], 30⟩, ⟨17902097945111, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902098006543, 3, [5, 6, 7, 9], 43⟩, ⟨17901561137687, 3, [0, 3, 8, 9], 33⟩, ⟨17903171748375, 3, [0, 3, 7, 8], 42⟩
]

private theorem localIndexSound499 : checkSeedIndex localPlan499 localIndex499 = true :=
  index_of_summary_map localPlan499 (by decide +kernel)

private def localTags499 : Array Nat :=
  #[
  293351238866402157405026185372006571049921076242612234, 383128361289641532384870253666057805919504898815033348, 383128361222736574530343016733742942950371468042240046, 670475569723399469879665367686452653030636430102102062,
  772247326287965459430377921634383790105394794075455496, 766258092423460089792007332626898614835613698539913219, 287354697426804154550436583145697350833954789764890627, 4405930526062884749282794308122011929545329912960647172,
  393372516375177367553075526451059053442792998016670568464, 392414706662136187016601235198983180310515766350512852997, 392803751091422118357507156770846543072966416229902520325, 4405930526064277546314598888938193190159788149783789639,
  287354606081592754650610801753752844039323231338172429, 383128269901185688140980698671989872593487803135688708, 4405930526062884749282794308122010821614785596695314478, 392702049576048541177543749864354400385376280768774934532,
  392606268604744423123896028577380595606799744112343060488, 392995315957033629126607786556612415005124027190389968903, 4405930526064278567109776683168235303998305481796223047, 392702049576048541198801012881382348592041543142864326660,
  383128269899824558709964055393162868376459727044284422, 392702049576048541177543425261623236511720890349650051118, 392803755475927030350215911381901041295602451492538355717, 392803751091422118357507156765897200860838944493176881155,
  6892969898048389586911666372611
]

private theorem localCoverage499 :
    indexedCliqueCoverage localPlan499 localIndex499 17903180136967 34977940865023 localTags499 = true := by decide +kernel

theorem localCovered499 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903180136967 x) (upper : packedSubset x 34977940865023)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan499 localIndex499 localIndexSound499
    localCoverage499 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows499 kept (equal rfl ▸ correct) noClique

private def localKeys500 : List Nat := []

private def localRows500 : List LiftReceipt := []

private theorem alignedRows500 :
    localRows500.map (fun row => row.record.core) = localKeys500 := by rfl

private def localPlan500 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide), batch6[19]'(by decide),
  batch10[37]'(by decide), batch11[1]'(by decide), batch11[5]'(by decide), batch11[8]'(by decide), batch11[15]'(by decide), batch11[63]'(by decide),
  batch12[0]'(by decide), batch12[1]'(by decide), batch12[7]'(by decide), batch12[10]'(by decide), batch12[12]'(by decide)
]
  ears := #[]
  accepted := localKeys500.contains
  exactCore := true

private def localIndex500 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩,
  ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097941271, 2, [0, 3, 5, 8, 9], 30⟩, ⟨17902097945111, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902098006543, 3, [5, 6, 7, 9], 43⟩, ⟨17902098072087, 3, [0, 8, 9], 37⟩
]

private theorem localIndexSound500 : checkSeedIndex localPlan500 localIndex500 = true :=
  index_of_summary_map localPlan500 (by decide +kernel)

private def localTags500 : Array Nat :=
  #[
  293351238844101412206495562230470852777272714736631818, 383128361289641532384870253666057805919504898815033348, 383128361222736574530343016733742942950371468042240046, 670475569723399469879665367686452653030636430102102062,
  772247326287965459430377921634383790105394794075455496, 766258092423460089792007332626898614835613698539913219, 287354697471405644947497829428768787379251512776851459, 4405930526062884749282794308122011929545329912960647172,
  393372516375177367553075526451059053442792998016670568464, 392414706662136187016601235198983180310515766350512852997, 392803751091422118357507156770846543072966416229902520325, 393091098389839384511158101444542306441048865350662619207,
  293341008065031153503700658738288796987183473851891715, 293339546541093077402251831911844786122188780087410692, 574789685942311183223574245696156299300971923119144964, 393091098389839384511158425968044098985325836832954908679,
  676461970278228706287451013105542890900044752967893000, 392510487633440305070248639335629768660958203933744103432, 293336623560119160794946047683715070675295817345339398, 383128361178135424415648691389134970932040705415970820,
  383128361178134403568547928573744579655859860018561070, 2767039494693056413742
]

private theorem localCoverage500 :
    indexedCliqueCoverage localPlan500 localIndex500 17903180268039 34977940996095 localTags500 = true := by decide +kernel

theorem localCovered500 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903180268039 x) (upper : packedSubset x 34977940996095)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan500 localIndex500 localIndexSound500
    localCoverage500 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows500 kept (equal rfl ▸ correct) noClique

private def localKeys501 : List Nat := []

private def localRows501 : List LiftReceipt := []

private theorem alignedRows501 :
    localRows501.map (fun row => row.record.core) = localKeys501 := by rfl

private def localPlan501 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide),
  batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch10[47]'(by decide), batch10[50]'(by decide), batch10[51]'(by decide),
  batch10[52]'(by decide), batch10[54]'(by decide), batch10[56]'(by decide), batch10[60]'(by decide), batch11[58]'(by decide), batch11[60]'(by decide),
  batch12[0]'(by decide), batch12[4]'(by decide), batch12[9]'(by decide), batch48[38]'(by decide), batch49[8]'(by decide), batch55[27]'(by decide),
  batch93[31]'(by decide)
]
  ears := #[]
  accepted := localKeys501.contains
  exactCore := true

private def localIndex501 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩,
  ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095876655, 2, [0, 1, 3, 7, 9], 29⟩, ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩,
  ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902097941023, 3, [1, 6, 9], 33⟩, ⟨17902097941071, 3, [1, 6, 7, 9], 35⟩,
  ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097943055, 2, [1, 4, 6, 9], 31⟩, ⟨17902097973783, 3, [6, 7, 9], 33⟩, ⟨17902095877711, 3, [1, 2, 7, 9], 39⟩, ⟨17902097977871, 3, [1, 6, 7, 9], 38⟩, ⟨17903169619471, 3, [1, 2, 7, 9], 39⟩,
  ⟨17903180104207, 3, [1, 3, 7, 8], 31⟩
]

private theorem localIndexSound501 : checkSeedIndex localPlan501 localIndex501 = true :=
  index_of_summary_map localPlan501 (by decide +kernel)

private def localTags501 : Array Nat :=
  #[
  389139426981561851278366996232901599275279786026074129, 383128269901190111879250530032967655637377127772848133, 383128269899792572188243466893361764320876666928496686, 4405930526062884770602690044773424896856959959488397358,
  293361469333261983328392364882764148485762198429962240, 383128361222739637071645305179914114477856095925567492, 383128361445746408492217694718344369299107092594688046, 574703367429105401634201010022950143866991728818520110,
  392803768629441766328342500605146040929966047746717122567, 676460508954997336972777794559040697470237724633137160, 772240018712876569320195033779568350987301989183062024, 4405930526062884749282794308193412874832759756981272579,
  393468297346481485606722923140255947766769169211807961103, 4405930526064277206011462780565590416271058732704993287, 574703366089699219993403800563212212297640796628455434, 394048906641378927716729475844762736480965739323293433863,
  676469277741813870404980785252679627974431308073074696, 772260479535092495174274277109120784130035434570055688, 4405930526062884749282794308193413003959968272948133891, 392510487633440305070248957278241027954247699684767698952,
  392414706662136187016601235198985597996134298945476300807, 670475568406293693155031147376324347980288132737470485, 772241480058408683833398875476068964787988667761360904, 766258092401156282052174421039191726188965176329633795,
  8333089283554815877784090062518453999803272522235117571, 245
]

private theorem localCoverage501 :
    indexedCliqueCoverage localPlan501 localIndex501 17903180104199 34977940963327 localTags501 = true := by decide +kernel

theorem localCovered501 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903180104199 x) (upper : packedSubset x 34977940963327)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan501 localIndex501 localIndexSound501
    localCoverage501 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows501 kept (equal rfl ▸ correct) noClique

private def localKeys502 : List Nat := []

private def localRows502 : List LiftReceipt := []

private theorem alignedRows502 :
    localRows502.map (fun row => row.record.core) = localKeys502 := by rfl

private def localPlan502 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide), batch6[19]'(by decide),
  batch10[37]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide), batch10[54]'(by decide), batch10[60]'(by decide), batch11[1]'(by decide),
  batch11[5]'(by decide), batch11[8]'(by decide), batch12[0]'(by decide), batch12[9]'(by decide), batch12[10]'(by decide), batch12[43]'(by decide)
]
  ears := #[]
  accepted := localKeys502.contains
  exactCore := true

private def localIndex502 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩,
  ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097973783, 3, [6, 7, 9], 33⟩, ⟨17902098006543, 3, [5, 6, 7, 9], 43⟩, ⟨17902104265239, 3, [5, 6, 7, 9], 39⟩
]

private theorem localIndexSound502 : checkSeedIndex localPlan502 localIndex502 = true :=
  index_of_summary_map localPlan502 (by decide +kernel)

private def localTags502 : Array Nat :=
  #[
  393857362236790339580269375198650620911971451127003217937, 293339546652596803394904947619599064476629081084133379, 293345392547642401013924646651175651253985946020741124, 574789685942311183223574245696156299302097823025987588,
  393570010553868161433910000828600800312861166831067987975, 676461970367431687081573505671685837777614493830021128, 772250249001330433655316228166502515405305780197589000, 383128269899792550894309531518673974390730443385470979,
  4405930526062884770540382403242844451050256358454657070, 4405930526062884749283118752394431833548734173410562056, 392414706662136187016601559559074394167376295886034636801, 383128361178137466109850217019915750027309157777346565,
  766258003220477275045657220371534171135364097376845870, 287354697382202664153375336862625877394888444357115907, 383128269899792550894309531446064638238419678542036996, 4405930526062884770576728085111775673128281895103365166,
  4405930526062884749283118910845921158798950843799769092, 392606268604744423123896353412837157900914663837571682307, 383128361334240640805363053379884997688203097709940743, 4405930526064277886545042841291308377249108232188985390,
  287354608179225634176109099409931363741323445158678532, 19411077529954521840306860457988
]

private theorem localCoverage502 :
    indexedCliqueCoverage localPlan502 localIndex502 17903180169735 34977941028863 localTags502 = true := by decide +kernel

theorem localCovered502 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903180169735 x) (upper : packedSubset x 34977941028863)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan502 localIndex502 localIndexSound502
    localCoverage502 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows502 kept (equal rfl ▸ correct) noClique

private def localKeys503 : List Nat := []

private def localRows503 : List LiftReceipt := []

private theorem alignedRows503 :
    localRows503.map (fun row => row.record.core) = localKeys503 := by rfl

private def localPlan503 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch5[47]'(by decide), batch5[48]'(by decide),
  batch5[49]'(by decide), batch5[51]'(by decide), batch5[52]'(by decide), batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide),
  batch11[60]'(by decide), batch11[61]'(by decide), batch11[62]'(by decide), batch11[63]'(by decide), batch12[0]'(by decide), batch12[3]'(by decide),
  batch12[23]'(by decide), batch49[27]'(by decide), batch55[51]'(by decide), batch55[52]'(by decide)
]
  ears := #[]
  accepted := localKeys503.contains
  exactCore := true

private def localIndex503 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901565264655, 3, [1, 6, 8, 9], 33⟩, ⟨17901565264663, 2, [0, 3, 6, 8, 9], 30⟩,
  ⟨17901565266447, 3, [4, 6, 8, 9], 44⟩, ⟨17901565268495, 3, [4, 6, 8, 9], 35⟩, ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩,
  ⟨17902097941071, 3, [1, 6, 7, 9], 35⟩, ⟨17902097941079, 2, [0, 3, 5, 6], 30⟩, ⟨17902097941135, 3, [1, 5, 6, 9], 42⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902097941263, 3, [1, 5, 6, 9], 40⟩, ⟨17902097942039, 2, [0, 3, 4, 6], 30⟩,
  ⟨17902100039183, 3, [2, 6, 9], 33⟩, ⟨17902097943063, 3, [2, 3, 6, 9], 38⟩, ⟨17903175877135, 3, [1, 6, 8], 33⟩, ⟨17903175877143, 3, [0, 6, 7, 8], 37⟩
]

private theorem localIndexSound503 : checkSeedIndex localPlan503 localIndex503 = true :=
  index_of_summary_map localPlan503 (by decide +kernel)

private def localTags503 : Array Nat :=
  #[
  293367315607420249322432657320523632889620906560389130, 383128361512652387193845694466049622391499873013596164, 383128361468050216232050606306051257943222395849080878, 670475569723403213048009060311968681693684182748430382,
  772253172249913292644989490095478921970635211492491272, 766258092423460089792007332626898614836458123470045187, 287354697560610327153454926687229088024190984829272067, 4405930526062884749282794308122011929545329925845549060,
  394330326088218548089549493184569253802386805522598465561, 394138764145610311982254375604523651364628003975445286914, 392420647667228568775558424865641788304659732926518464513, 4405930526064278907444066572692047043658217876856635463,
  287354606081592754635034148862635903946744522982232075, 383128269901184327037474499210810157236584674981969924, 4405930526062884749282794308122010821614785579515707438, 393947202203002075874959907933103466093488774098466639895,
  393851421231697957821312185536954728854538368904375504916, 394048924179398575687564168582009543348273907129003479058, 4405930526064278226848178949663911151137820035344891975, 392318925690832068984211426441507421353194208736494161920,
  383128269899824558709964293077650411169472507676135430, 394521888030826784196843962356364228667268143057243275310, 392516431561535961491011657962210765709926987881064370180, 392420649128730206106461343064382114253838196430583627779,
  6892969897974602610616828166147
]

private theorem localCoverage503 :
    indexedCliqueCoverage localPlan503 localIndex503 17903175877127 34977936605183 localTags503 = true := by decide +kernel

theorem localCovered503 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903175877127 x) (upper : packedSubset x 34977936605183)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan503 localIndex503 localIndexSound503
    localCoverage503 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows503 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys504 : List Nat := []

private def localRows504 : List LiftReceipt := []

private theorem alignedRows504 :
    localRows504.map (fun row => row.record.core) = localKeys504 := by rfl

private def localPlan504 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch5[4]'(by decide), batch5[7]'(by decide),
  batch5[9]'(by decide), batch5[48]'(by decide), batch5[49]'(by decide), batch5[51]'(by decide), batch5[52]'(by decide), batch10[12]'(by decide),
  batch11[13]'(by decide), batch11[14]'(by decide), batch11[15]'(by decide), batch11[63]'(by decide), batch12[11]'(by decide), batch12[12]'(by decide)
]
  ears := #[]
  accepted := localKeys504.contains
  exactCore := true

private def localIndex504 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩,
  ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901565264663, 2, [0, 3, 6, 8, 9], 30⟩, ⟨17901565266447, 3, [4, 6, 8, 9], 44⟩, ⟨17901565268495, 3, [4, 6, 8, 9], 35⟩, ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩,
  ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902098072079, 3, [5, 6, 7, 9], 39⟩, ⟨17902098072087, 3, [0, 8, 9], 37⟩
]

private theorem localIndexSound504 : checkSeedIndex localPlan504 localIndex504 = true :=
  index_of_summary_map localPlan504 (by decide +kernel)

private def localTags504 : Array Nat :=
  #[
  293361469511667944916637350015049894666948836806295562, 383128361512652387193845694466049622391781356580241412, 383128361289644254643805621173765511762035465146662958, 670475569723400490799458286521330629953885686901571630,
  772250249291240121236214329011302814482610028407881736, 766258092423460770356741174503825541586235936959889411, 287354697516008836756393680404157596138662040688656387, 4405930526062884749282794308122011929545329925845549060,
  394330326088218548089549493184571671654026034780948008983, 394138764145610311982254375604523651401521492122864390146, 392420650590231843437364261273011453774119260385802653697, 4405930526064278907454451166409116698915278869515075655,
  287354606081592754635034307318960932475419710070132749, 383128269901184327037474499210810157236584674981969924, 4405930526062884749282794308122010821614785579515707438, 393468297346481485606722923615609206816700204593800679436,
  393468297346481485606722598780156271226257152461257248788, 394048919794893663694855413970946582718687545756982906890, 4405930526064278226848178949663911151137820035344891975, 392318925690832068984211426441507421353194208736494161920,
  383128269899824558709964293077650411169472507676135430, 393468297346481485606722598775198391103530259910742048814, 392516424254027774836497066943786602128511889601401655300, 392420643282723656782849670249642783388706117806853455875,
  6892969897974602610616828166147
]

private theorem localCoverage504 :
    indexedCliqueCoverage localPlan504 localIndex504 17903176008199 34977936736255 localTags504 = true := by decide +kernel

theorem localCovered504 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903176008199 x) (upper : packedSubset x 34977936736255)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan504 localIndex504 localIndexSound504
    localCoverage504 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows504 kept (equal rfl ▸ correct) noClique

private def localKeys505 : List Nat := []

private def localRows505 : List LiftReceipt := []

private theorem alignedRows505 :
    localRows505.map (fun row => row.record.core) = localKeys505 := by rfl

private def localPlan505 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide),
  batch4[57]'(by decide), batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch5[0]'(by decide),
  batch5[48]'(by decide), batch5[52]'(by decide), batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch11[6]'(by decide),
  batch11[61]'(by decide), batch11[63]'(by decide), batch12[10]'(by decide), batch43[59]'(by decide), batch55[46]'(by decide)
]
  ears := #[]
  accepted := localKeys505.contains
  exactCore := true

private def localIndex505 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩,
  ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩,
  ⟨17901565264663, 2, [0, 3, 6, 8, 9], 30⟩, ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095910423, 3, [2, 3, 4, 9], 34⟩,
  ⟨17902097941079, 2, [0, 3, 5, 6], 30⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902098006543, 3, [5, 6, 7, 9], 43⟩, ⟨17901561137687, 3, [0, 3, 8, 9], 33⟩, ⟨17903171748375, 3, [0, 3, 7, 8], 42⟩
]

private theorem localIndexSound505 : checkSeedIndex localPlan505 localIndex505 = true :=
  index_of_summary_map localPlan505 (by decide +kernel)

private def localTags505 : Array Nat :=
  #[
  293367315629720994520963280462059351162269268066369546, 383128361356548531933599016229153447982516999516192772, 383128361334247446452701472149154265180369355589943342, 670475569723401171379769018973862039588692048014737454,
  772254633907655839937622055775897461674372283213479944, 766258092468063962165637025479214331898902391162142723, 287354697538307880543089698853376034430916965842550787, 4405930526062884749282794308122011929545892862914068484,
  394713449973435020304139080179049781121821805487999422491, 392414706662136187016601235198983180439642974866479714309, 392707970120118000303859760081648439823170630405591339012, 4405930526064279588034761898861648108550085222039158855,
  287354606081592754650611435579052958154023979689840658, 383128269901185347858613777733526409218598896390766596, 4405930526062884749282794308122010821614785592400347182, 394426107059522666143196890745266264376713773213320941591,
  394330326088218548089549168982930738049022154696963592205, 393474245659082054020194379465245087430914290462799106060, 4405930526064278907423297385257907733144095891539755079, 392606268604744423145164001261271499008908458501650059267,
  383128269899824558720348649110232523633520719702724616, 394521888030826784196843962356364228667268143065833013294, 392803781782956502306468439048229239096069675854789283847, 392707970120118000303859760076700306536862491823063695363,
  6892969898029942842837956820995
]

private theorem localCoverage505 :
    indexedCliqueCoverage localPlan505 localIndex505 17903175942663 34977936670719 localTags505 = true := by decide +kernel

theorem localCovered505 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903175942663 x) (upper : packedSubset x 34977936670719)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan505 localIndex505 localIndexSound505
    localCoverage505 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows505 kept (equal rfl ▸ correct) noClique

private def localKeys506 : List Nat := []

private def localRows506 : List LiftReceipt := []

private theorem alignedRows506 :
    localRows506.map (fun row => row.record.core) = localKeys506 := by rfl

private def localPlan506 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[57]'(by decide),
  batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch5[0]'(by decide), batch5[9]'(by decide),
  batch5[48]'(by decide), batch5[52]'(by decide), batch10[12]'(by decide), batch11[14]'(by decide), batch11[63]'(by decide), batch12[10]'(by decide),
  batch12[12]'(by decide)
]
  ears := #[]
  accepted := localKeys506.contains
  exactCore := true

private def localIndex506 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩,
  ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17901565264663, 2, [0, 3, 6, 8, 9], 30⟩, ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902097941143, 3, [0, 3, 8, 9], 37⟩, ⟨17902098006543, 3, [5, 6, 7, 9], 43⟩,
  ⟨17902098072087, 3, [0, 8, 9], 37⟩
]

private theorem localIndexSound506 : checkSeedIndex localPlan506 localIndex506 = true :=
  index_of_summary_map localPlan506 (by decide +kernel)

private def localTags506 : Array Nat :=
  #[
  293362931035606021018086176841418329222616854244818954, 383128361334246765887967630272227339585764867728867332, 383128361311945680407070086192228156783898694484361262, 670475569723400831097402098035398576214084611951558702,
  772253172406018509034703852089855819571737998106230792, 766258092468063962165637025479214331898902391162142723, 287354697516007135344559075711840297711524530627018755, 4405930526062884749282794308122011929545892862914068484,
  394426107059522666143196890111459098149893291902589931544, 392414706662136187016601235198983180439642974866479714309, 392707970120118000303859760081648439823170630405591339012, 393665803217185378134780418227626497696585148048604528711,
  293346854361490164696271574317584091897129690730856451, 293345392859852833793353370632675707072470360513183748, 574789686031518927970833631400787659637195313804869636, 393570001784858337448492491289579153958105698521296928775,
  676470739265751946506429612075421561772416543630753800, 392510487633440305070248639335634604364236662450442928136, 293339546853303510181680555893344840785763828788170763, 383128361178139848086418663589159994802218789084463108,
  383128361155833658370017305432208861383211498512515118, 2767039494697351381038
]

private theorem localCoverage506 :
    indexedCliqueCoverage localPlan506 localIndex506 17903176073735 34977936801791 localTags506 = true := by decide +kernel

theorem localCovered506 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903176073735 x) (upper : packedSubset x 34977936801791)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan506 localIndex506 localIndexSound506
    localCoverage506 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows506 kept (equal rfl ▸ correct) noClique

private def localKeys507 : List Nat := []

private def localRows507 : List LiftReceipt := []

private theorem alignedRows507 :
    localRows507.map (fun row => row.record.core) = localKeys507 := by rfl

private def localPlan507 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide),
  batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[49]'(by decide),
  batch5[52]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide), batch11[60]'(by decide), batch12[9]'(by decide), batch49[28]'(by decide),
  batch55[27]'(by decide)
]
  ears := #[]
  accepted := localKeys507.contains
  exactCore := true

private def localIndex507 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩,
  ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901565266447, 3, [4, 6, 8, 9], 44⟩,
  ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902097941071, 3, [1, 6, 7, 9], 35⟩, ⟨17902097973783, 3, [6, 7, 9], 33⟩, ⟨17902102168079, 3, [1, 5, 6, 8], 33⟩,
  ⟨17903169619471, 3, [1, 2, 7, 9], 39⟩
]

private theorem localIndexSound507 : checkSeedIndex localPlan507 localIndex507 = true :=
  index_of_summary_map localPlan507 (by decide +kernel)

private def localTags507 : Array Nat :=
  #[
  293362930991004530621024930558346892677320131232858122, 383128361311942617865767797746056987567042171360903172, 383128361534949389286340187284487242389700555798609966, 670475569723400831045479129450050299928779657249947694,
  772253172316815528240581359523712928034400478372757512, 766258092423461110639108095442289004961406318681522179, 287354697560610327153454926687229143364423205957926915, 4405930526062884749282794308122011929545329925845549060,
  394234545116914430035902096495375986255869478214986436630, 393276735403873249499427805401751602504182695440345665538, 392420640359720382121043833847217624704797890573146198017, 4405930526064278907464835760126186354172339862173515847,
  287354606081592754635034465775285961004094897158033422, 383128269901184327037474499210810157236584674981969924, 4405930526062884749282794308122010821614785579515707438, 393755640260393839767665113841656214817157393366298136591,
  393276735403873249499427805401764900429944039329333710859, 394144697843194507086696974252776229461736906898603708437, 4405930526064278226848178949663911151137820035344891975, 392318925690832068984211426441507421353194208736494161920,
  383128269899824558709964293077650411169472507676135430, 393755640260393839767664788842789074075458773496151474222, 392516428638532686829205821554841100277360948569199284228, 392420640359720382121043833842273117956140078494988369923,
  6892969897974602610616828166147
]

private theorem localCoverage507 :
    indexedCliqueCoverage localPlan507 localIndex507 17903175909895 34977936637951 localTags507 = true := by decide +kernel

theorem localCovered507 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903175909895 x) (upper : packedSubset x 34977936637951)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan507 localIndex507 localIndexSound507
    localCoverage507 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows507 kept (equal rfl ▸ correct) noClique

private def localKeys508 : List Nat := []

private def localRows508 : List LiftReceipt := []

private theorem alignedRows508 :
    localRows508.map (fun row => row.record.core) = localKeys508 := by rfl

private def localPlan508 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide),
  batch4[49]'(by decide), batch4[51]'(by decide), batch5[4]'(by decide), batch5[49]'(by decide), batch5[52]'(by decide), batch10[51]'(by decide),
  batch10[52]'(by decide), batch11[13]'(by decide), batch12[9]'(by decide), batch12[11]'(by decide), batch12[12]'(by decide)
]
  ears := #[]
  accepted := localKeys508.contains
  exactCore := true

private def localIndex508 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩,
  ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901565266447, 3, [4, 6, 8, 9], 44⟩, ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩,
  ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902097973783, 3, [6, 7, 9], 33⟩, ⟨17902098072079, 3, [5, 6, 7, 9], 39⟩, ⟨17902098072087, 3, [0, 8, 9], 37⟩
]

private theorem localIndexSound508 : checkSeedIndex localPlan508 localIndex508 = true :=
  index_of_summary_map localPlan508 (by decide +kernel)

private def localTags508 : Array Nat :=
  #[
  293360007943128378418127276905610023565984096355811338, 383128361267343169162908077093766331268545601143177220, 383128361378843492331891983416810287731947157425160238, 670475569723402872729296061363761424919363242315743278,
  772248787745001299936234879040980810015064391113965576, 766258092423460089792007332626898614837021073423466499, 287354697493708091557863057262621933206245900311330819, 4405930526062884749282794308122011929545329925845549060,
  394042983174306193928607303116978570830458291937189236758, 393085173461265013392133012023357813800890120828944060418, 392420637436717107459237997439847959235338363113862008833, 4405930526064278226889717324532189772166064005978652743,
  287354606081592754635034465775285961004094897158033419, 383128269901185007617785231663341566871391027506053124, 4405930526062884749282794308122010821614785583810871342, 393468297346481485606722923536381044302435867000256663564,
  393085173461265013392133012023367485004532853051536642065, 393953132977582996317596344467009148603759681308941553683, 293335162236887791480272829131168100573463053463781447, 383128361111235911078992189472235523110392107910430724,
  383128361088933804750993882576845950187518423486955566, 2748592750610756927534
]

private theorem localCoverage508 :
    indexedCliqueCoverage localPlan508 localIndex508 17903176040967 34977936769023 localTags508 = true := by decide +kernel

theorem localCovered508 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903176040967 x) (upper : packedSubset x 34977936769023)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan508 localIndex508 localIndexSound508
    localCoverage508 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows508 kept (equal rfl ▸ correct) noClique

private def localKeys509 : List Nat := []

private def localRows509 : List LiftReceipt := []

private theorem alignedRows509 :
    localRows509.map (fun row => row.record.core) = localKeys509 := by rfl

private def localPlan509 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys509.contains
  exactCore := true

private def localIndex509 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound509 : checkSeedIndex localPlan509 localIndex509 = true :=
  index_of_summary_map localPlan509 (by decide +kernel)

private def localTags509 : Array Nat :=
  #[
  243
]

private theorem localCoverage509 :
    indexedCliqueCoverage localPlan509 localIndex509 17903175975431 34977936834559 localTags509 = true := by decide +kernel

theorem localCovered509 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903175975431 x) (upper : packedSubset x 34977936834559)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan509 localIndex509 localIndexSound509
    localCoverage509 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows509 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys510 : List Nat := []

private def localRows510 : List LiftReceipt := []

private theorem alignedRows510 :
    localRows510.map (fun row => row.record.core) = localKeys510 := by rfl

private def localPlan510 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys510.contains
  exactCore := true

private def localIndex510 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound510 : checkSeedIndex localPlan510 localIndex510 = true :=
  index_of_summary_map localPlan510 (by decide +kernel)

private def localTags510 : Array Nat :=
  #[
  438
]

private theorem localCoverage510 :
    indexedCliqueCoverage localPlan510 localIndex510 17903184265735 34977945223167 localTags510 = true := by decide +kernel

theorem localCovered510 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903184265735 x) (upper : packedSubset x 34977945223167)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan510 localIndex510 localIndexSound510
    localCoverage510 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows510 kept (equal rfl ▸ correct) noClique

private def localKeys511 : List Nat := []

private def localRows511 : List LiftReceipt := []

private theorem alignedRows511 :
    localRows511.map (fun row => row.record.core) = localKeys511 := by rfl

private def localPlan511 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys511.contains
  exactCore := true

private def localIndex511 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound511 : checkSeedIndex localPlan511 localIndex511 = true :=
  index_of_summary_map localPlan511 (by decide +kernel)

private def localTags511 : Array Nat :=
  #[
  45
]

private theorem localCoverage511 :
    indexedCliqueCoverage localPlan511 localIndex511 17901827408391 34977676787711 localTags511 = true := by decide +kernel

theorem localCovered511 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901827408391 x) (upper : packedSubset x 34977676787711)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan511 localIndex511 localIndexSound511
    localCoverage511 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows511 kept (equal rfl ▸ correct) noClique

private def localKeys512 : List Nat := [17902364279319, 17902364279351, 17902364279439, 17902364279575, 17902364283415, 17902364541463, 17902381056535, 17902397833751, 17904511762967, 17904511762999, 17906659246615, 17906659246871, 17908806730263, 17910954213911, 17910987768343]

private def localRows512 : List LiftReceipt := [liftRows164[20]'(by decide), liftRows164[29]'(by decide), liftRows165[1]'(by decide), liftRows164[31]'(by decide), liftRows165[2]'(by decide), liftRows164[28]'(by decide), liftRows164[27]'(by decide), liftRows164[25]'(by decide), liftRows164[23]'(by decide), liftRows164[30]'(by decide), liftRows164[22]'(by decide), liftRows165[0]'(by decide), liftRows164[24]'(by decide), liftRows164[21]'(by decide), liftRows164[26]'(by decide)]

private theorem alignedRows512 :
    localRows512.map (fun row => row.record.core) = localKeys512 := by rfl

private def localPlan512 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[9]'(by decide), batch0[26]'(by decide), batch0[32]'(by decide), batch0[34]'(by decide), batch0[35]'(by decide), batch0[40]'(by decide),
  batch0[57]'(by decide), batch1[0]'(by decide), batch1[7]'(by decide), batch1[22]'(by decide), batch1[27]'(by decide), batch1[31]'(by decide),
  batch1[32]'(by decide), batch1[33]'(by decide), batch3[2]'(by decide), batch3[30]'(by decide), batch6[57]'(by decide), batch10[6]'(by decide),
  batch10[9]'(by decide), batch10[12]'(by decide), batch10[13]'(by decide), batch10[14]'(by decide), batch10[15]'(by decide), batch10[37]'(by decide),
  batch10[41]'(by decide), batch10[43]'(by decide), batch11[25]'(by decide), batch11[27]'(by decide), batch11[29]'(by decide), batch11[35]'(by decide),
  batch11[41]'(by decide), batch11[44]'(by decide), batch11[49]'(by decide), batch12[52]'(by decide), batch12[54]'(by decide), batch12[60]'(by decide),
  batch13[4]'(by decide), batch13[9]'(by decide), batch13[12]'(by decide), batch13[27]'(by decide), batch13[28]'(by decide), batch13[37]'(by decide),
  batch13[38]'(by decide), batch13[39]'(by decide), batch13[42]'(by decide), batch13[45]'(by decide), batch13[47]'(by decide), batch17[12]'(by decide),
  batch18[60]'(by decide), batch19[1]'(by decide), batch19[7]'(by decide), batch20[44]'(by decide), batch20[47]'(by decide), batch20[56]'(by decide),
  batch21[12]'(by decide), batch21[22]'(by decide), batch22[5]'(by decide), batch22[10]'(by decide), batch22[11]'(by decide), batch22[25]'(by decide),
  batch28[58]'(by decide), batch28[59]'(by decide), batch28[60]'(by decide), batch29[3]'(by decide), batch31[39]'(by decide), batch31[46]'(by decide),
  batch31[51]'(by decide), batch31[58]'(by decide), batch31[61]'(by decide), batch34[24]'(by decide), batch34[35]'(by decide), batch34[37]'(by decide),
  batch34[41]'(by decide), batch34[43]'(by decide), batch34[45]'(by decide), batch37[23]'(by decide), batch37[24]'(by decide), batch37[30]'(by decide),
  batch37[31]'(by decide), batch39[43]'(by decide), batch39[45]'(by decide), batch39[47]'(by decide), batch39[51]'(by decide), batch39[55]'(by decide),
  batch39[56]'(by decide), batch39[58]'(by decide), batch48[31]'(by decide), batch49[38]'(by decide), batch50[9]'(by decide), batch50[37]'(by decide),
  batch50[38]'(by decide), batch50[39]'(by decide), batch50[40]'(by decide), batch50[45]'(by decide), batch50[46]'(by decide), batch50[47]'(by decide),
  batch50[48]'(by decide), batch50[56]'(by decide), batch50[58]'(by decide), batch50[59]'(by decide), batch50[60]'(by decide), batch50[61]'(by decide),
  batch51[12]'(by decide), batch51[14]'(by decide), batch51[17]'(by decide), batch51[18]'(by decide), batch51[20]'(by decide), batch51[22]'(by decide),
  batch57[39]'(by decide), batch57[40]'(by decide), batch57[42]'(by decide), batch57[43]'(by decide), batch57[44]'(by decide), batch57[45]'(by decide),
  batch59[8]'(by decide), batch59[9]'(by decide), batch59[10]'(by decide), batch59[14]'(by decide), batch61[12]'(by decide), batch61[13]'(by decide),
  batch61[14]'(by decide), batch61[15]'(by decide), batch61[57]'(by decide), batch63[8]'(by decide), batch63[10]'(by decide), batch63[12]'(by decide),
  batch63[59]'(by decide), batch76[7]'(by decide)
]
  ears := #[]
  accepted := localKeys512.contains
  exactCore := true

private def localIndex512 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901626081935, 2, [0, 1, 3, 5, 6], 22⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17902095843871, 3, [1, 4, 9], 26⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩,
  ⟨17918738842255, 3, [1, 2, 3, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨18451314786959, 3, [2, 3, 8], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26697651995279, 2, [1, 2, 3, 8, 9], 13⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩,
  ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17902095843935, 2, [0, 1, 4, 5, 9], 30⟩,
  ⟨17902095843999, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844127, 3, [1, 4, 5, 9], 42⟩, ⟨17902095844143, 3, [0, 1, 7, 9], 39⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩,
  ⟨17902095852087, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902095852311, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902096106015, 3, [1, 4, 9], 30⟩, ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096106135, 3, [3, 4, 5, 7], 29⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩,
  ⟨17902096368183, 3, [0, 1, 3, 9], 31⟩, ⟨17902096368271, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902096372247, 3, [3, 4, 5, 9], 29⟩, ⟨17902112621207, 3, [0, 6, 9], 26⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩, ⟨17902112625175, 3, [0, 3, 4, 9], 33⟩,
  ⟨17902113145367, 3, [0, 5, 9], 28⟩, ⟨17902129398327, 3, [0, 1, 3, 9], 39⟩, ⟨17902129398415, 3, [3, 5, 9], 26⟩, ⟨17902146175511, 3, [0, 3, 6, 9], 26⟩, ⟨17902162952759, 3, [0, 6, 9], 24⟩, ⟨17902179729943, 3, [0, 6, 9], 24⟩,
  ⟨17902196507159, 3, [0, 3, 6], 24⟩, ⟨17901827408535, 3, [0, 2, 7, 9], 15⟩, ⟨17901827416599, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17901827932695, 3, [0, 2, 7, 9], 25⟩, ⟨17901894517271, 2, [0, 2, 6, 7, 9], 23⟩, ⟨17904243327639, 3, [0, 3, 7, 9], 25⟩,
  ⟨17906390815255, 3, [0, 3, 7, 9], 41⟩, ⟨17906391073303, 3, [0, 5, 7, 9], 33⟩, ⟨17906424365591, 3, [0, 3, 5, 9], 27⟩, ⟨17910685778487, 3, [0, 1, 3, 9], 23⟩, ⟨17910685778575, 3, [3, 7, 9], 26⟩, ⟨17910702555671, 3, [0, 4, 9], 26⟩,
  ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17914980745751, 3, [0, 3, 7, 9], 27⟩, ⟨17919275713079, 3, [0, 1, 3, 9], 23⟩, ⟨17919292490263, 2, [0, 5, 6, 7, 9], 19⟩, ⟨17919007277591, 3, [0, 2, 7, 9], 19⟩, ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩,
  ⟨18451851657783, 3, [2, 7, 9], 21⟩, ⟨18451851657879, 3, [0, 3, 9], 19⟩, ⟨18451851661847, 3, [0, 4, 9], 19⟩, ⟨18451583222295, 3, [1, 7, 9], 28⟩, ⟨19001607471671, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19001607475735, 3, [0, 3, 8], 19⟩,
  ⟨19001607733783, 3, [3, 5, 7], 19⟩, ⟨19001624248855, 2, [0, 2, 6, 8, 9], 17⟩, ⟨19001875907095, 2, [0, 2, 3, 7, 9], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119099447, 2, [0, 1, 3, 6, 9], 16⟩, ⟨20101119099671, 3, [0, 3, 6], 17⟩,
  ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨20101135876631, 3, [2, 6, 9], 17⟩, ⟨20100850663959, 3, [6, 7, 9], 22⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨22300142354999, 2, [0, 1, 3, 7, 9], 15⟩, ⟨22300159132183, 3, [4, 5, 8], 18⟩,
  ⟨22299873919511, 3, [5, 7, 9], 18⟩, ⟨26698188866103, 3, [7, 8, 9], 28⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩, ⟨26698189128215, 2, [0, 2, 5, 8, 9], 14⟩, ⟨26698205643287, 3, [0, 8, 9], 17⟩,
  ⟨26698222420503, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26697920430615, 3, [2, 9], 19⟩, ⟨17902095848119, 3, [0, 3, 4, 9], 45⟩, ⟨17902095847967, 3, [1, 7, 9], 35⟩, ⟨17902129402519, 3, [0, 3, 6, 9], 36⟩, ⟨17901827408559, 3, [1, 3, 4, 5], 35⟩,
  ⟨17901827408567, 2, [0, 3, 4, 5, 9], 30⟩, ⟨17902364279695, 3, [1, 2, 7, 9], 29⟩, ⟨17901827408791, 3, [0, 3, 5, 9], 35⟩, ⟨17901827412535, 3, [0, 6, 7, 9], 35⟩, ⟨17901827412631, 3, [0, 3, 7, 9], 25⟩, ⟨17902364283663, 3, [1, 6, 7, 9], 47⟩,
  ⟨17901827412759, 3, [0, 3, 7, 9], 48⟩, ⟨17901827670807, 3, [0, 1, 5, 9], 31⟩, ⟨17902096368159, 2, [0, 1, 5, 7, 9], 27⟩, ⟨17901827932823, 3, [0, 1, 3, 9], 29⟩, ⟨17901827932951, 2, [0, 3, 5, 7, 9], 27⟩, ⟨17901828194839, 3, [0, 5, 7, 9], 41⟩,
  ⟨17902381056567, 3, [1, 6, 7, 9], 37⟩, ⟨17901844447767, 3, [4, 8, 9], 28⟩, ⟨17901860962967, 3, [0, 2, 7, 9], 25⟩, ⟨17902397834007, 3, [0, 3, 7, 9], 41⟩, ⟨17901860966935, 3, [0, 3, 9], 31⟩, ⟨17901861224983, 3, [0, 2, 5, 9], 37⟩,
  ⟨17903974892175, 3, [1, 2, 3, 7], 29⟩, ⟨17903974892311, 2, [0, 1, 3, 7, 9], 23⟩, ⟨17903974896151, 3, [0, 6, 7, 9], 30⟩, ⟨17903975154199, 3, [0, 2, 7, 9], 33⟩, ⟨17903991669271, 3, [6, 7, 9], 17⟩, ⟨17904008446487, 3, [0, 2, 7, 9], 33⟩,
  ⟨17906659246647, 3, [0, 1, 3, 7], 27⟩, ⟨17906659246735, 3, [1, 2, 3, 7], 29⟩, ⟨17906122375831, 3, [0, 3, 7, 9], 33⟩, ⟨17906139152919, 3, [5, 6, 9], 25⟩, ⟨17910417343127, 3, [0, 3, 7, 9], 23⟩, ⟨17910954214167, 3, [3, 7, 9], 21⟩,
  ⟨17910417347095, 3, [0, 6, 7, 9], 15⟩, ⟨17910417605143, 3, [0, 7, 9], 21⟩, ⟨17912564826647, 3, [0, 2, 7, 9], 30⟩, ⟨17919007277847, 3, [0, 5, 7, 9], 41⟩, ⟨17919007281687, 3, [0, 2, 7, 9], 31⟩, ⟨17919007539735, 3, [0, 5, 7, 9], 33⟩,
  ⟨17921154761239, 3, [0, 2, 7, 9], 31⟩, ⟨19001875907087, 2, [1, 2, 3, 7, 9], 18⟩
]

private theorem localIndexSound512 : checkSeedIndex localPlan512 localIndex512 = true :=
  index_of_summary_map localPlan512 (by decide +kernel)

private def localTags512 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 4118643150060188369397556852833271337385086432907759701, 3735507572653613190432028795983425189101231710034264111,
  397592884515447366830085722203604022653146439661157679144, 399412750737595679422284562750485456353945228265373368352, 4501768496800599000376152045404177442107144673389645892, 3160818821779622329260284992376833176780303950811107339,
  398359145439528855111457608487620888993281256097497677858, 398838051757751767277570672651325588084508952032733958151, 3735507572652208823695905100241805026337490200328343615, 397401319649835855720697533120901241500553221108782399528,
  397784452304151357283677492240644807433177186069330792565, 2969248110027757063384223358056723672521575436163289141, 399221188796570796224085443615140703703350919542025027616, 1251203337329741101212795018146617801966780911384989762,
  3927078284404074068174510350563953649944489787382759442, 3071144096107544030275796810158542416116152362068541482, 398454929333992330222922209010062845141592775321572212769, 4310149646572334961313255644149094607269297246931783740,
  4405930526062903486070564406751797536777097989965283333, 3735507572652208823695905100241729135252973076922302469, 403722960215015711441290298457541155702582857424467197992, 398838059065259976731003847372626803712022748240866836513,
  389142440861798661703151827976794297519341584294547519, 2394559359065967566777140790297240270102682377668263981, 399412750738309301567215323334146469375689819935920291866, 401807209254700313653882797516236447726799111072379637828,
  2969248110027757063383897408405693854016616044339925020, 393186983218300793197296492718491291428372393252198875168, 392803749720931214978985221374816509976180319275035660415, 394336252570641945469144173607191285094306428737945735257,
  6806460119830258729097387631190547356319070128758525970, 2394559359065967566777140790297240270102682377398976518, 400077185828837010973222241163489807498733209539774971930, 403812637863668764656372949307256691335265405058652180558,
  395389887100372280212037226308277161615049117783261319181, 772373017279737768559385159371683234978376681257701405, 393857469018824159984932050811427475803601305372266332163, 4310154031054968305992426022333636659547949497597169679,
  5630179179872125437893148868616
]

private theorem localCoverage512 :
    indexedCliqueCoverage localPlan512 localIndex512 17902364279303 34977125004287 localTags512 = true := by decide +kernel

theorem localCovered512 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902364279303 x) (upper : packedSubset x 34977125004287)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan512 localIndex512 localIndexSound512
    localCoverage512 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows512 kept (equal rfl ▸ correct) noClique

private def localKeys513 : List Nat := [17910954220055]

private def localRows513 : List LiftReceipt := [liftRows165[3]'(by decide)]

private theorem alignedRows513 :
    localRows513.map (fun row => row.record.core) = localKeys513 := by rfl

private def localPlan513 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[33]'(by decide), batch3[31]'(by decide), batch6[59]'(by decide), batch10[12]'(by decide), batch10[27]'(by decide), batch10[28]'(by decide),
  batch10[29]'(by decide), batch11[29]'(by decide), batch11[35]'(by decide), batch11[47]'(by decide), batch12[58]'(by decide), batch13[40]'(by decide),
  batch13[41]'(by decide), batch13[42]'(by decide), batch13[47]'(by decide), batch15[26]'(by decide), batch17[44]'(by decide), batch27[32]'(by decide),
  batch27[37]'(by decide), batch29[3]'(by decide), batch31[44]'(by decide), batch31[61]'(by decide), batch34[45]'(by decide), batch37[31]'(by decide),
  batch39[47]'(by decide), batch48[28]'(by decide), batch48[33]'(by decide), batch50[8]'(by decide), batch50[40]'(by decide), batch50[41]'(by decide),
  batch50[42]'(by decide), batch50[43]'(by decide), batch50[44]'(by decide), batch50[57]'(by decide), batch51[19]'(by decide), batch57[41]'(by decide),
  batch59[10]'(by decide), batch59[11]'(by decide), batch61[12]'(by decide), batch62[54]'(by decide), batch63[9]'(by decide), batch91[6]'(by decide),
  batch91[22]'(by decide)
]
  ears := #[]
  accepted := localKeys513.contains
  exactCore := true

private def localIndex513 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846031, 3, [7, 8, 9], 33⟩,
  ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902096106135, 3, [3, 4, 5, 7], 29⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902096370199, 3, [0, 3, 5, 7], 41⟩, ⟨17902112623127, 3, [0, 6, 9], 26⟩, ⟨17902364281359, 3, [1, 6, 7, 9], 35⟩,
  ⟨17901827410455, 3, [0, 3, 4, 9], 15⟩, ⟨17901827416599, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17901894517271, 2, [0, 2, 6, 7, 9], 23⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩,
  ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨18451583222295, 3, [1, 7, 9], 28⟩, ⟨19001607473687, 3, [0, 3, 8], 19⟩, ⟨19001875907095, 2, [0, 2, 3, 7, 9], 17⟩, ⟨20100850663959, 3, [6, 7, 9], 22⟩, ⟨22299873919511, 3, [5, 7, 9], 18⟩,
  ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩, ⟨17902095846071, 3, [0, 3, 9], 31⟩, ⟨17902095848023, 3, [0, 3, 7, 9], 56⟩, ⟨17902129400471, 3, [0, 3, 5, 6], 36⟩, ⟨17901827408791, 3, [0, 3, 5, 9], 35⟩, ⟨17901827410487, 3, [0, 6, 7, 9], 35⟩,
  ⟨17901827410519, 3, [0, 3, 4, 9], 47⟩, ⟨17901827410583, 3, [0, 3, 4, 9], 19⟩, ⟨17902364281623, 3, [0, 3, 7, 9], 47⟩, ⟨17901827672599, 3, [0, 4, 5, 9], 28⟩, ⟨17901860964887, 3, [0, 5, 6, 9], 35⟩, ⟨17903974894103, 3, [0, 4, 7, 9], 30⟩,
  ⟨17906122375831, 3, [0, 3, 7, 9], 33⟩, ⟨17906122377751, 3, [0, 3, 7, 9], 40⟩, ⟨17910417343127, 3, [0, 3, 7, 9], 23⟩, ⟨17919275719191, 3, [0, 3, 6, 7], 21⟩, ⟨17919007279639, 3, [0, 3, 7, 9], 23⟩, ⟨17902112623127, 3, [0, 3, 6], 30⟩,
  ⟨17901827414679, 2, [0, 3, 6, 7, 9], 32⟩
]

private theorem localIndexSound513 : checkSeedIndex localPlan513 localIndex513 = true :=
  index_of_summary_map localPlan513 (by decide +kernel)

private def localTags513 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 394527824651325063572937968434002856362372880381913989145, 392324862311352649424533934502647028083161074841840521238, 395485630070492952039262945300328781692627395160302817303,
  4405930526062884770545576522349117106758551532065329165, 3735507572652208823695905100241729135252973076922302469, 393570007721385017941354711127791881823694192568211410975, 4405930526062884749283118752418610349941026756904685593,
  392606268604744423123896352858276288075652739558004756510, 1819864762097626364784643439009141756063592405929496580, 4118643150060188369397556847851211903877053527262560280, 4022860717232131899340707846224984149376930026184249356,
  395581418349862769252440592381019689844785892135409745963, 772242942206767625493705150271482417920695498893758466, 394809230944739138357786152424071043947752475502106116099, 392707973043121274965665596489018105735352015633904766980,
  102
]

private theorem localCoverage513 :
    indexedCliqueCoverage localPlan513 localIndex513 17902364281351 34977125006335 localTags513 = true := by decide +kernel

theorem localCovered513 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902364281351 x) (upper : packedSubset x 34977125006335)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan513 localIndex513 localIndexSound513
    localCoverage513 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows513 kept (equal rfl ▸ correct) noClique

private def localKeys514 : List Nat := []

private def localRows514 : List LiftReceipt := []

private theorem alignedRows514 :
    localRows514.map (fun row => row.record.core) = localKeys514 := by rfl

private def localPlan514 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch10[22]'(by decide), batch10[24]'(by decide), batch10[28]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide), batch10[31]'(by decide)
]
  ears := #[]
  accepted := localKeys514.contains
  exactCore := true

private def localIndex514 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095846031, 3, [7, 8, 9], 33⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095846935, 3, [0, 4, 6, 7], 31⟩
]

private theorem localIndexSound514 : checkSeedIndex localPlan514 localIndex514 = true :=
  index_of_summary_map localPlan514 (by decide +kernel)

private def localTags514 : Array Nat :=
  #[
  293335162080782575090558467140418072664924522915102731, 383128361111231827690589138210673962615102930986860548, 6892969823227244690173725769774
]

private theorem localCoverage514 :
    indexedCliqueCoverage localPlan514 localIndex514 17902364280327 34977125007359 localTags514 = true := by decide +kernel

theorem localCovered514 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902364280327 x) (upper : packedSubset x 34977125007359)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan514 localIndex514 localIndexSound514
    localCoverage514 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows514 kept (equal rfl ▸ correct) noClique

private def localKeys515 : List Nat := []

private def localRows515 : List LiftReceipt := []

private theorem alignedRows515 :
    localRows515.map (fun row => row.record.core) = localKeys515 := by rfl

private def localPlan515 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch10[12]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[28]'(by decide), batch10[29]'(by decide),
  batch10[30]'(by decide), batch10[37]'(by decide), batch11[13]'(by decide), batch11[14]'(by decide), batch11[15]'(by decide), batch11[18]'(by decide),
  batch11[19]'(by decide), batch13[40]'(by decide), batch13[43]'(by decide), batch13[44]'(by decide)
]
  ears := #[]
  accepted := localKeys515.contains
  exactCore := true

private def localIndex515 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846031, 3, [7, 8, 9], 33⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩,
  ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902095975959, 2, [0, 3, 6, 7, 9], 30⟩,
  ⟨17902095976975, 3, [7, 8, 9], 32⟩, ⟨17902364281359, 3, [1, 6, 7, 9], 35⟩, ⟨17902364410383, 3, [1, 2, 7, 9], 37⟩, ⟨17902364410391, 3, [0, 2, 7, 9], 37⟩
]

private theorem localIndexSound515 : checkSeedIndex localPlan515 localIndex515 = true :=
  index_of_summary_map localPlan515 (by decide +kernel)

private def localTags515 : Array Nat :=
  #[
  293349777320163336105046735404102418221604697298108426, 383128361289642893514337937419911659418497584431235076, 6806447056655855820732553031560885077789976468197933102, 393755640260393839788963915708926252433715383788714262534,
  392995333495053277097443129440165500210214305180454227982, 670475568406283484684023439994257932477727586143502343, 772241480326017626215766353181751157424200854590914568, 766258092401160705722944393239216713169032816594518019,
  287354697337604236297616379025725574329822259653640195, 393755640260393839767664788842789075164942010775868669956, 392995333495053277097442805000827990025582194908874346509, 393180954432569131467022419832932028300358495597010288742,
  574703366847893570289251791852023351965902024489832451, 392803752552923755688410399334635888033039911152815439879, 676460508709689139788940939996102964458847791388753928, 373668642861
]

private theorem localCoverage515 :
    indexedCliqueCoverage localPlan515 localIndex515 17902364410375 34977125138431 localTags515 = true := by decide +kernel

theorem localCovered515 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902364410375 x) (upper : packedSubset x 34977125138431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan515 localIndex515 localIndexSound515
    localCoverage515 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows515 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys516 : List Nat := [17902364344855, 17902364606999, 17910954279447]

private def localRows516 : List LiftReceipt := [liftRows165[4]'(by decide), liftRows165[6]'(by decide), liftRows165[5]'(by decide)]

private theorem alignedRows516 :
    localRows516.map (fun row => row.record.core) = localKeys516 := by rfl

private def localPlan516 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[33]'(by decide), batch0[34]'(by decide), batch0[40]'(by decide), batch0[41]'(by decide), batch0[59]'(by decide), batch1[13]'(by decide),
  batch1[33]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[15]'(by decide), batch2[18]'(by decide),
  batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide), batch2[26]'(by decide), batch8[14]'(by decide), batch8[26]'(by decide),
  batch10[12]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide),
  batch10[37]'(by decide), batch10[39]'(by decide), batch10[62]'(by decide), batch10[63]'(by decide), batch11[1]'(by decide), batch11[2]'(by decide),
  batch11[5]'(by decide), batch11[6]'(by decide), batch11[7]'(by decide), batch11[8]'(by decide), batch11[38]'(by decide), batch11[47]'(by decide),
  batch11[53]'(by decide), batch11[54]'(by decide), batch13[0]'(by decide), batch13[21]'(by decide), batch13[32]'(by decide), batch13[42]'(by decide),
  batch15[47]'(by decide), batch17[21]'(by decide), batch17[22]'(by decide), batch18[63]'(by decide), batch19[1]'(by decide), batch20[2]'(by decide),
  batch20[51]'(by decide), batch29[3]'(by decide), batch31[51]'(by decide), batch31[61]'(by decide), batch33[54]'(by decide), batch34[45]'(by decide),
  batch37[31]'(by decide), batch39[10]'(by decide), batch39[49]'(by decide), batch41[10]'(by decide), batch48[44]'(by decide), batch48[45]'(by decide),
  batch48[46]'(by decide), batch50[40]'(by decide), batch50[44]'(by decide), batch50[48]'(by decide), batch50[49]'(by decide), batch50[50]'(by decide),
  batch50[51]'(by decide), batch50[52]'(by decide), batch50[53]'(by decide), batch50[54]'(by decide), batch50[61]'(by decide), batch51[13]'(by decide),
  batch51[14]'(by decide), batch51[21]'(by decide), batch57[43]'(by decide), batch59[11]'(by decide), batch59[12]'(by decide), batch63[11]'(by decide),
  batch91[5]'(by decide), batch91[23]'(by decide), batch91[25]'(by decide), batch93[63]'(by decide)
]
  ears := #[]
  accepted := localKeys516.contains
  exactCore := true

private def localIndex516 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626147343, 3, [9], 29⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902095909391, 3, [5, 7, 9], 18⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩,
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩,
  ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901592855063, 3, [3, 5, 6, 7], 27⟩,
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095909407, 3, [7, 8, 9], 32⟩, ⟨17902095909423, 2, [1, 4, 5, 7, 9], 29⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095909463, 3, [0, 2, 3, 9], 31⟩,
  ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095910423, 3, [2, 3, 4, 9], 34⟩, ⟨17902095911439, 2, [5, 6, 7, 9], 31⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902096171535, 3, [2, 5, 7, 9], 46⟩, ⟨17902096370199, 3, [0, 3, 5, 7], 41⟩,
  ⟨17902096433679, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902096433687, 3, [0, 3, 5, 7], 27⟩, ⟨17902112686607, 2, [5, 7, 8, 9], 25⟩, ⟨17902129463823, 2, [3, 5, 7, 9], 24⟩, ⟨17902163018263, 3, [0, 3, 4], 26⟩, ⟨17901827416599, 2, [0, 1, 3, 4, 9], 28⟩,
  ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17904243393039, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17904243393047, 3, [0, 5, 7, 9], 23⟩, ⟨17906390876687, 2, [1, 2, 5, 7, 9], 21⟩, ⟨17906391073303, 3, [0, 5, 7, 9], 33⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩,
  ⟨17910685843983, 3, [5, 7, 9], 23⟩, ⟨18451583222295, 3, [1, 7, 9], 28⟩, ⟨19001607733783, 3, [3, 5, 7], 19⟩, ⟨19001875907095, 2, [0, 2, 3, 7, 9], 17⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100850663959, 3, [6, 7, 9], 22⟩,
  ⟨22299873919511, 3, [5, 7, 9], 18⟩, ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩, ⟨26698188931607, 3, [0, 3, 8], 17⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17902095909519, 3, [2, 5, 7, 9], 51⟩, ⟨17902095911479, 3, [0, 3, 7, 9], 51⟩,
  ⟨17902095913527, 3, [0, 3, 7, 9], 51⟩, ⟨17901827408791, 3, [0, 3, 5, 9], 35⟩, ⟨17902364281623, 3, [0, 3, 7, 9], 47⟩, ⟨17901827412759, 3, [0, 3, 7, 9], 48⟩, ⟨17901827473975, 2, [0, 1, 3, 7, 9], 30⟩, ⟨17901827474071, 3, [0, 3, 7, 9], 35⟩,
  ⟨17901827474191, 3, [1, 5, 7, 9], 41⟩, ⟨17901827474199, 3, [0, 3, 7, 9], 42⟩, ⟨17901827475991, 3, [0, 3, 4, 9], 21⟩, ⟨17901827478039, 3, [0, 3, 7, 9], 29⟩, ⟨17901828194839, 3, [0, 5, 7, 9], 41⟩, ⟨17901844251159, 3, [5, 6, 9], 26⟩,
  ⟨17901844447767, 3, [4, 8, 9], 28⟩, ⟨17901861028375, 3, [0, 3, 7, 9], 41⟩, ⟨17903975154199, 3, [0, 2, 7, 9], 33⟩, ⟨17906122377751, 3, [0, 3, 7, 9], 40⟩, ⟨17906122441239, 3, [0, 3, 7, 9], 41⟩, ⟨17919007343127, 3, [0, 5, 7, 9], 23⟩,
  ⟨17902112688647, 3, [0, 3, 4], 30⟩, ⟨17901827480087, 2, [0, 3, 6, 7, 9], 32⟩, ⟨17901827738135, 3, [0, 4, 5, 9], 30⟩, ⟨17910417410583, 3, [3, 6, 7, 9], 25⟩
]

private theorem localIndexSound516 : checkSeedIndex localPlan516 localIndex516 = true :=
  index_of_summary_map localPlan516 (by decide +kernel)

private def localTags516 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 3927078284404074089670945215306575931901998432751910955, 396156148023650948811823389639090135628061736225093648426,
  3735507572652208823695905100241729135252990750984966217, 396826663051731677799182810623170331817943068964154834984, 1724076483106915376113480556358121886065066334262792238, 392707976056509481827159853900278915358338063028381548563,
  293367315608799094896940276360301500606432656900296752, 383128362360095677162153895136799305250627447256121348, 383128361691061071041026047106043074415780491803033646, 670475569723399469957549820564475067458593965235241006,
  383128361802575367029069828568379915485713673687859208, 4405930526064284011944377526554275203332402370297397294, 4405930526064285372814230367381387675404289577051492413, 670475568406283484772293675011787716127809927166824456,
  2969248110027757063383897408405693854028420031537414152, 396251981608099680564947106365221771987160412668588785696, 398544688825599742450034948380804046931046397725498150971, 393468297346481485606722598780169570461737325583623458829,
  394336262708806017855797604038549355096386158223815806987, 4405930526064286734276005050081470497128671068924805191, 287354606081592754749268720386690339255632712967786558, 383128269901191132700389808555683907619954328932843524,
  4405930526062884749282794308122010821614785665415512110, 394138764145610311982254701945334644113751963528838647839, 393180954432569131445780408712588558195389454230648721438, 395006725123429932238620626251881579696107600026196447260,
  4405930526064286053430887177843662878438809403610497095, 394138764145610312003605425751211828062962723906998112276, 383128269899824558819002844019531848425963304765558808, 395288135801259728626023135869939383259077512695645143086,
  394527834881925715279412824842738181905500181719305883671, 394336258324301105863088849422526172088320712240533864451, 6892969898343539743890832883715
]

private theorem localCoverage516 :
    indexedCliqueCoverage localPlan516 localIndex516 17902364344839 34977125072895 localTags516 = true := by decide +kernel

theorem localCovered516 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902364344839 x) (upper : packedSubset x 34977125072895)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan516 localIndex516 localIndexSound516
    localCoverage516 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows516 kept (equal rfl ▸ correct) noClique

private def localKeys517 : List Nat := []

private def localRows517 : List LiftReceipt := []

private theorem alignedRows517 :
    localRows517.map (fun row => row.record.core) = localKeys517 := by rfl

private def localPlan517 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch10[12]'(by decide), batch10[22]'(by decide),
  batch10[24]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide),
  batch11[1]'(by decide), batch11[5]'(by decide), batch11[6]'(by decide), batch11[7]'(by decide), batch11[8]'(by decide), batch11[14]'(by decide),
  batch11[15]'(by decide), batch13[43]'(by decide), batch13[44]'(by decide)
]
  ears := #[]
  accepted := localKeys517.contains
  exactCore := true

private def localIndex517 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩,
  ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩,
  ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095910423, 3, [2, 3, 4, 9], 34⟩, ⟨17902095911439, 2, [5, 6, 7, 9], 31⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩,
  ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902364410383, 3, [1, 2, 7, 9], 37⟩, ⟨17902364410391, 3, [0, 2, 7, 9], 37⟩
]

private theorem localIndexSound517 : checkSeedIndex localPlan517 localIndex517 = true :=
  index_of_summary_map localPlan517 (by decide +kernel)

private def localTags517 : Array Nat :=
  #[
  293357084939853716612290869535944590999944784490725386, 383128361468050556514417527244514722474129031678525444, 383128361334245064476133025579910021558117354687430702, 670475569723401171296692269237304797532204106747215918,
  772257556955531992140519709427425423412837762625372168, 766258092512666133127432113639212732087183600106340355, 287354697538307880543089698853376034431198440819261443, 4405930526062884749282794308122011929546455817162457092,
  394234545116914430035902096891524052382108853957754294292, 392510487633440305070248631888183701577971478096559411215, 392995314495531991795704868352927582288841007534457425927, 393570017861376348088424266927375105223759917885670424647,
  293348315595518553216822300303988188909213433521766403, 293346854004678241519781604052936930993397715916685316, 574789686053815249498594282342298354040228537300811780, 393570006169363249441201246217547511089831722492445065223,
  676467816307078775097654450991245196029974328612421640, 392606268604744423123896036024832707632479192348463661064, 293342469789675936391925093838403118533858056135315466, 383128361267338745492138104893741307398086016728170500,
  383128361222736234247976095795279479575764027683700782, 2767039494701646348334
]

private theorem localCoverage517 :
    indexedCliqueCoverage localPlan517 localIndex517 17902364475911 34977125203967 localTags517 = true := by decide +kernel

theorem localCovered517 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902364475911 x) (upper : packedSubset x 34977125203967)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan517 localIndex517 localIndexSound517
    localCoverage517 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows517 kept (equal rfl ▸ correct) noClique

private def localKeys518 : List Nat := []

private def localRows518 : List LiftReceipt := []

private theorem alignedRows518 :
    localRows518.map (fun row => row.record.core) = localKeys518 := by rfl

private def localPlan518 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch8[17]'(by decide), batch9[14]'(by decide), batch10[12]'(by decide),
  batch10[27]'(by decide), batch10[29]'(by decide), batch10[37]'(by decide), batch10[46]'(by decide), batch10[48]'(by decide), batch10[51]'(by decide),
  batch10[52]'(by decide), batch10[54]'(by decide), batch10[60]'(by decide), batch10[61]'(by decide), batch11[7]'(by decide), batch11[8]'(by decide),
  batch11[52]'(by decide), batch12[63]'(by decide), batch15[52]'(by decide), batch18[62]'(by decide), batch19[54]'(by decide), batch21[37]'(by decide),
  batch27[54]'(by decide), batch31[48]'(by decide), batch48[48]'(by decide), batch50[55]'(by decide), batch91[24]'(by decide), batch91[26]'(by decide)
]
  ears := #[]
  accepted := localKeys518.contains
  exactCore := true

private def localIndex518 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901592625687, 2, [0, 2, 3, 5, 9], 24⟩, ⟨17901626114583, 3, [9], 29⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩,
  ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095876639, 3, [7, 8, 9], 32⟩, ⟨17902095876663, 2, [0, 1, 5, 7, 9], 29⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩,
  ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095884823, 3, [0, 4, 7], 37⟩, ⟨17902095911439, 2, [5, 6, 7, 9], 31⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩,
  ⟨17902096400919, 2, [0, 3, 5, 7, 9], 26⟩, ⟨17902112653847, 2, [5, 7, 8, 9], 25⟩, ⟨17903706554903, 3, [0, 5, 7, 9], 31⟩, ⟨17906390843927, 3, [0, 5, 7, 9], 43⟩, ⟨17910149005847, 3, [5, 7, 9], 23⟩, ⟨17918738874903, 3, [0, 5, 7, 9], 21⟩,
  ⟨18451314885143, 3, [5, 7, 8], 32⟩, ⟨19001607504407, 2, [0, 3, 5, 7, 9], 17⟩, ⟨17902095942415, 2, [1, 2, 5, 7, 9], 32⟩, ⟨17901827441175, 3, [5, 7, 9], 18⟩, ⟨17901827443223, 3, [4, 5, 7, 9], 38⟩, ⟨17901827703319, 3, [2, 5, 7, 9], 46⟩
]

private theorem localIndexSound518 : checkSeedIndex localPlan518 localIndex518 = true :=
  index_of_summary_map localPlan518 (by decide +kernel)

private def localTags518 : Array Nat :=
  #[
  4405930526062884749282794308122010821588872357925945360, 3735507572652208823695905100241729135252973076922302469, 394048930115791439118751607681017839631851257683028672552, 772272171815800084779987384276464980890264984804593693,
  4310154030787332141020704869558130748925799001412075523, 383128269899792550894314210859486904364010951862845448, 4405930526062884770602690282457912439649972740120510510, 383128269899805481629769030560187492561712402030661644,
  395000792887347374465080945802348700287140554792214069294, 393378452995764837319323637146563486987383561832552927248, 392899532062726236411154553455094095221710855635546144771, 6806444133674881904125247247332830203088226299423227907,
  393564078317785603681679506845021370926755764797555802118, 383128269899792551393094236459384509037027145846099975, 4405930526062884770545573987047916650299748517182242862, 9428329052123046104100441034753
]

private theorem localCoverage518 :
    indexedCliqueCoverage localPlan518 localIndex518 17902364312071 34977125236735 localTags518 = true := by decide +kernel

theorem localCovered518 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902364312071 x) (upper : packedSubset x 34977125236735)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan518 localIndex518 localIndexSound518
    localCoverage518 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows518 kept (equal rfl ▸ correct) noClique

private def localKeys519 : List Nat := [17902372667927, 17902372667959, 17902389445143, 17902406222359, 17904520151575, 17904520151607]

private def localRows519 : List LiftReceipt := [liftRows165[7]'(by decide), liftRows165[11]'(by decide), liftRows165[10]'(by decide), liftRows165[9]'(by decide), liftRows165[8]'(by decide), liftRows165[12]'(by decide)]

private theorem alignedRows519 :
    localRows519.map (fun row => row.record.core) = localKeys519 := by rfl

private def localPlan519 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[40]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch3[31]'(by decide), batch6[1]'(by decide),
  batch6[9]'(by decide), batch6[29]'(by decide), batch6[30]'(by decide), batch10[9]'(by decide), batch10[12]'(by decide), batch10[13]'(by decide),
  batch10[15]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide),
  batch10[37]'(by decide), batch10[41]'(by decide), batch11[25]'(by decide), batch11[27]'(by decide), batch11[35]'(by decide), batch11[41]'(by decide),
  batch12[34]'(by decide), batch12[39]'(by decide), batch12[40]'(by decide), batch12[42]'(by decide), batch12[54]'(by decide), batch12[60]'(by decide),
  batch13[9]'(by decide), batch13[27]'(by decide), batch13[42]'(by decide), batch13[47]'(by decide), batch16[35]'(by decide), batch18[34]'(by decide),
  batch18[45]'(by decide), batch19[1]'(by decide), batch19[24]'(by decide), batch20[31]'(by decide), batch20[44]'(by decide), batch21[12]'(by decide),
  batch21[19]'(by decide), batch22[5]'(by decide), batch22[10]'(by decide), batch22[25]'(by decide), batch28[24]'(by decide), batch28[45]'(by decide),
  batch28[58]'(by decide), batch29[3]'(by decide), batch31[21]'(by decide), batch31[39]'(by decide), batch31[51]'(by decide), batch31[56]'(by decide),
  batch34[12]'(by decide), batch34[23]'(by decide), batch34[24]'(by decide), batch34[35]'(by decide), batch34[42]'(by decide), batch37[24]'(by decide),
  batch37[30]'(by decide), batch37[31]'(by decide), batch39[23]'(by decide), batch39[55]'(by decide), batch39[56]'(by decide), batch39[58]'(by decide),
  batch44[11]'(by decide), batch49[31]'(by decide), batch49[33]'(by decide), batch49[34]'(by decide), batch49[36]'(by decide), batch49[37]'(by decide),
  batch49[38]'(by decide), batch49[39]'(by decide), batch49[40]'(by decide), batch49[51]'(by decide), batch50[3]'(by decide), batch50[40]'(by decide),
  batch50[44]'(by decide), batch50[48]'(by decide), batch50[56]'(by decide), batch50[61]'(by decide), batch51[6]'(by decide), batch51[7]'(by decide),
  batch51[8]'(by decide), batch51[9]'(by decide), batch51[10]'(by decide), batch51[11]'(by decide), batch51[12]'(by decide), batch51[18]'(by decide),
  batch51[19]'(by decide), batch51[22]'(by decide), batch57[30]'(by decide), batch57[43]'(by decide), batch57[45]'(by decide), batch59[4]'(by decide),
  batch59[8]'(by decide), batch59[13]'(by decide), batch61[2]'(by decide), batch61[9]'(by decide), batch61[17]'(by decide), batch62[36]'(by decide),
  batch62[43]'(by decide), batch63[6]'(by decide), batch91[6]'(by decide), batch91[22]'(by decide), batch91[27]'(by decide), batch91[28]'(by decide),
  batch91[29]'(by decide), batch91[30]'(by decide), batch91[33]'(by decide)
]
  ears := #[]
  accepted := localKeys519.contains
  exactCore := true

private def localIndex519 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩,
  ⟨17901567370007, 3, [0, 4, 6, 9], 33⟩, ⟨17901567887895, 3, [3, 5, 6, 9], 29⟩, ⟨17901567889943, 3, [0, 3, 5, 9], 33⟩, ⟨17902095843999, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844127, 3, [1, 4, 5, 9], 42⟩,
  ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095852087, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902096106015, 3, [1, 4, 9], 30⟩, ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902096368183, 3, [0, 1, 3, 9], 31⟩,
  ⟨17902104232479, 3, [1, 4, 9], 28⟩, ⟨17902104233495, 3, [0, 3, 6, 9], 32⟩, ⟨17902104234511, 3, [6, 7, 9], 33⟩, ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩, ⟨17902112625175, 3, [0, 3, 4, 9], 33⟩,
  ⟨17902129398327, 3, [0, 1, 3, 9], 39⟩, ⟨17902146175511, 3, [0, 3, 6, 9], 26⟩, ⟨17901827416599, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17901894517271, 2, [0, 2, 6, 7, 9], 23⟩, ⟨17903714845463, 3, [0, 7, 8, 9], 33⟩, ⟨17905879106071, 3, [0, 5, 6, 9], 37⟩,
  ⟨17905895883287, 3, [0, 5, 8, 9], 23⟩, ⟨17906391073303, 3, [0, 5, 7, 9], 33⟩, ⟨17908009812503, 3, [0, 7, 9], 23⟩, ⟨17910174073367, 3, [0, 4, 8, 9], 34⟩, ⟨17910685778487, 3, [0, 1, 3, 9], 23⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩,
  ⟨17914452263447, 3, [0, 5, 9], 25⟩, ⟨17919275713079, 3, [0, 1, 3, 9], 23⟩, ⟨17919292490263, 2, [0, 5, 6, 7, 9], 19⟩, ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩, ⟨18451323437591, 3, [0, 4, 9], 20⟩, ⟨18451356729879, 3, [0, 6, 9], 20⟩,
  ⟨18451851657783, 3, [2, 7, 9], 21⟩, ⟨18451583222295, 3, [1, 7, 9], 28⟩, ⟨19001095766551, 2, [0, 2, 6, 8, 9], 17⟩, ⟨19001607471671, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19001607733783, 3, [3, 5, 7], 19⟩, ⟨19001615860247, 3, [0, 3, 8, 9], 32⟩,
  ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩, ⟨20100607394327, 3, [6, 8, 9], 21⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119099447, 2, [0, 1, 3, 6, 9], 16⟩, ⟨20101127488023, 3, [0, 6, 8, 9], 20⟩, ⟨22300142354999, 2, [0, 1, 3, 7, 9], 15⟩,
  ⟨22300159132183, 3, [4, 5, 8], 18⟩, ⟨22299873919511, 3, [5, 7, 9], 18⟩, ⟨26697660383799, 3, [0, 1, 8, 9], 17⟩, ⟨26698205643287, 3, [0, 8, 9], 17⟩, ⟨26698222420503, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26697920430615, 3, [2, 9], 19⟩,
  ⟨17901567365719, 3, [0, 3, 8, 9], 36⟩, ⟨17902104232655, 3, [1, 7, 8, 9], 39⟩, ⟨17902104232791, 3, [0, 3, 8, 9], 35⟩, ⟨17902104232591, 3, [1, 3, 8, 9], 47⟩, ⟨17902104234551, 3, [0, 7, 8, 9], 45⟩, ⟨17902104234583, 3, [3, 5, 6, 9], 35⟩,
  ⟨17902095847967, 3, [1, 7, 9], 35⟩, ⟨17902104236599, 3, [0, 7, 8, 9], 43⟩, ⟨17902104236815, 3, [1, 7, 8, 9], 47⟩, ⟨17902104757015, 3, [0, 3, 5, 9], 33⟩, ⟨17902121271831, 3, [0, 4, 8, 9], 30⟩, ⟨17901827408791, 3, [0, 3, 5, 9], 35⟩,
  ⟨17902364281623, 3, [0, 3, 7, 9], 47⟩, ⟨17901827412759, 3, [0, 3, 7, 9], 48⟩, ⟨17901827670807, 3, [0, 1, 5, 9], 31⟩, ⟨17901828194839, 3, [0, 5, 7, 9], 41⟩, ⟨17901835797143, 3, [0, 1, 3, 9], 31⟩, ⟨17902372668183, 3, [0, 5, 9], 20⟩,
  ⟨17901835799063, 3, [0, 3, 4, 9], 24⟩, ⟨17902372672023, 3, [0, 7, 8, 9], 26⟩, ⟨17901836059159, 3, [0, 5, 9], 17⟩, ⟨17901836321303, 3, [0, 7, 8, 9], 35⟩, ⟨17902381056567, 3, [1, 6, 7, 9], 37⟩, ⟨17902397834007, 3, [0, 3, 7, 9], 41⟩,
  ⟨17901860964887, 3, [0, 5, 6, 9], 35⟩, ⟨17901861224983, 3, [0, 2, 5, 9], 37⟩, ⟨17904268493335, 3, [0, 1, 3, 4], 37⟩, ⟨17903975154199, 3, [0, 2, 7, 9], 33⟩, ⟨17904008446487, 3, [0, 2, 7, 9], 33⟩, ⟨17906399199799, 3, [0, 7, 9], 23⟩,
  ⟨17906659246647, 3, [0, 1, 3, 7], 27⟩, ⟨17906130764311, 3, [0, 5, 9], 20⟩, ⟨17910694429207, 3, [0, 7, 9], 25⟩, ⟨17910727721495, 3, [0, 3, 6, 9], 22⟩, ⟨17910425731607, 3, [0, 7, 8, 9], 26⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩,
  ⟨17918747492887, 3, [0, 5, 7, 9], 23⟩, ⟨17919284101655, 3, [0, 7, 8, 9], 37⟩, ⟨17902112623127, 3, [0, 3, 6], 30⟩, ⟨17901827414679, 2, [0, 3, 6, 7, 9], 32⟩, ⟨17902372668303, 3, [1, 7, 8, 9], 39⟩, ⟨17901835799191, 3, [0, 3, 4, 9], 39⟩,
  ⟨17901835801239, 3, [3, 4, 7, 9], 33⟩, ⟨17901835803159, 3, [0, 3, 6, 9], 28⟩, ⟨17901836061207, 3, [0, 4, 5, 9], 37⟩
]

private theorem localIndexSound519 : checkSeedIndex localPlan519 localIndex519 = true :=
  index_of_summary_map localPlan519 (by decide +kernel)

private def localTags519 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 401609662369960020632399430464062856500963636449010188331, 392606270067115802788725299406132050228591856319399071789,
  3160818821779622329192783786386684371584283038075981885, 396826627975848490817070506711233549297933857170104188962, 3735507572652208823695905100241804860311445452261363714, 396060367051744701450222913753949948563822584840938127400,
  3160818821779622307883271846162134713984338759742394403, 401232529272748369240226256661960845717532222905085526050, 2969248110027757063383897408405769818883306597960585216, 397784446458031901228248434944344752868878010922139975712,
  4022860717232131899340382847367516824908077181447442483, 395198322234537759948909204875857484424931043094312189995, 392420655065589996132891834181823174242656979708466892888, 2969248110027757063383897408405693854028420031537414207,
  396635060187834424202313968975841123582805908384890552352, 393372514913677127102546087980795539388117961451916890153, 399694060481249159115076553233111104264667628102052151304, 670475569723419886858026702004004248906778381254070378,
  393091135019593905985385599187708024594197857908748910600, 772342325366241151223082288565955095105722237551579158, 4310154030943459475764269092549006025338050710618767363, 287354606081560066311764777166428518897887993860915208,
  400945180512515835643481157991855519079925821638278250500, 772257558248975213655295851648587264907384234967502952, 766258092646490000413530345980844361866465334356344835, 287354697605233255339632192093498754081821405120561155,
  478972085685111491453983000340980918786461288171962372, 4405930526064284692535396267056855894636713799327023117, 287354606081592754718118108361981944057953476750086222, 383128269901189091307341500719923129825389907486310404,
  383128269899792550894309531487166436325987991442554926, 4405930526062884770597498064827540126285779837335961646, 127152850236875951598723004817767175994994389487629
]

private theorem localCoverage519 :
    indexedCliqueCoverage localPlan519 localIndex519 17902372667911 34977133395967 localTags519 = true := by decide +kernel

theorem localCovered519 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902372667911 x) (upper : packedSubset x 34977133395967)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan519 localIndex519 localIndexSound519
    localCoverage519 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows519 kept (equal rfl ▸ correct) noClique

private def localKeys520 : List Nat := []

private def localRows520 : List LiftReceipt := []

private theorem alignedRows520 :
    localRows520.map (fun row => row.record.core) = localKeys520 := by rfl

private def localPlan520 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[23]'(by decide), batch10[12]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide),
  batch10[30]'(by decide), batch10[37]'(by decide), batch11[13]'(by decide), batch11[14]'(by decide), batch11[15]'(by decide), batch11[18]'(by decide),
  batch12[45]'(by decide), batch13[44]'(by decide)
]
  ears := #[]
  accepted := localKeys520.contains
  exactCore := true

private def localIndex520 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩,
  ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902095975959, 2, [0, 3, 6, 7, 9], 30⟩,
  ⟨17902104363535, 3, [5, 6, 7, 9], 39⟩, ⟨17902364410391, 3, [0, 2, 7, 9], 37⟩
]

private theorem localIndexSound520 : checkSeedIndex localPlan520 localIndex520 = true :=
  index_of_summary_map localPlan520 (by decide +kernel)

private def localTags520 : Array Nat :=
  #[
  293346854272287183902149081751365549110268662421061642, 383128361289642212949604095542984732668719762351456260, 6806447056678156565931083654702420796062624829703782446, 393564078317785603681658737578359069101977305218694971398,
  392995330572050002435637293032793416926009036610239729676, 670475568406283484684023519222420446742065179687452679, 772241480281416135818705106884172574150040434063376392, 766258092401160025158210551362289897099719445361983491,
  287354697359904981496147002167261311049214694869172227, 393564078317785603660369995464395286516989949864867397636, 392995330572050002435636968593458324556122667449590157324, 393180954432569131467027612129790563127987026093339508838,
  574703366847893570289251871081394792049854247208488964, 392803754014425393019313317538320720749322930808747982855, 676460508731989884987471563137638701178240226604285960, 373668642861
]

private theorem localCoverage520 :
    indexedCliqueCoverage localPlan520 localIndex520 17902372798983 34977133527039 localTags520 = true := by decide +kernel

theorem localCovered520 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902372798983 x) (upper : packedSubset x 34977133527039)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan520 localIndex520 localIndexSound520
    localCoverage520 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows520 kept (equal rfl ▸ correct) noClique

private def localKeys521 : List Nat := [17902372733463]

private def localRows521 : List LiftReceipt := [liftRows165[13]'(by decide)]

private theorem alignedRows521 :
    localRows521.map (fun row => row.record.core) = localKeys521 := by rfl

private def localPlan521 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide),
  batch6[19]'(by decide), batch7[53]'(by decide), batch9[50]'(by decide), batch10[37]'(by decide), batch11[1]'(by decide), batch11[5]'(by decide),
  batch11[8]'(by decide), batch12[42]'(by decide), batch12[44]'(by decide), batch16[39]'(by decide), batch29[3]'(by decide), batch31[5]'(by decide),
  batch34[10]'(by decide), batch37[31]'(by decide), batch39[49]'(by decide), batch41[10]'(by decide), batch49[46]'(by decide), batch50[40]'(by decide),
  batch50[44]'(by decide), batch50[48]'(by decide), batch50[50]'(by decide), batch50[52]'(by decide), batch51[11]'(by decide), batch51[21]'(by decide),
  batch59[12]'(by decide), batch61[17]'(by decide), batch62[40]'(by decide), batch91[23]'(by decide), batch91[31]'(by decide), batch91[32]'(by decide),
  batch91[34]'(by decide)
]
  ears := #[]
  accepted := localKeys521.contains
  exactCore := true

private def localIndex521 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩,
  ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩, ⟨17901634535959, 3, [3, 6, 8, 9], 25⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩,
  ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17902104297999, 3, [5, 6, 7, 9], 43⟩, ⟨17903714910743, 3, [0, 7, 9], 31⟩, ⟨18451583222295, 3, [1, 7, 9], 28⟩, ⟨19001079054871, 3, [0, 3, 8, 9], 36⟩,
  ⟨20100590682647, 2, [0, 3, 4, 6, 8], 16⟩, ⟨22299873919511, 3, [5, 7, 9], 18⟩, ⟨26698188931607, 3, [0, 3, 8], 17⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17902104298039, 3, [0, 7, 8, 9], 45⟩, ⟨17901827408791, 3, [0, 3, 5, 9], 35⟩,
  ⟨17902364281623, 3, [0, 3, 7, 9], 47⟩, ⟨17901827412759, 3, [0, 3, 7, 9], 48⟩, ⟨17901827474071, 3, [0, 3, 7, 9], 35⟩, ⟨17901827474199, 3, [0, 3, 7, 9], 42⟩, ⟨17901836321303, 3, [0, 7, 8, 9], 35⟩, ⟨17901861028375, 3, [0, 3, 7, 9], 41⟩,
  ⟨17906122441239, 3, [0, 3, 7, 9], 41⟩, ⟨17910425731607, 3, [0, 7, 8, 9], 26⟩, ⟨17918747296279, 3, [0, 7, 8, 9], 29⟩, ⟨17901827480087, 2, [0, 3, 6, 7, 9], 32⟩, ⟨17901835864599, 3, [3, 6, 7, 9], 33⟩, ⟨17901835866647, 3, [0, 7, 8, 9], 35⟩,
  ⟨17901836124695, 3, [5, 6, 7, 9], 33⟩
]

private theorem localIndexSound521 : checkSeedIndex localPlan521 localIndex521 = true :=
  index_of_summary_map localPlan521 (by decide +kernel)

private def localTags521 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 393091114557345838566712508830625104070320850603521015851, 393665817832201751443809925263367428104314522862229065757,
  676473662715041512282878482283055080729807524049649672, 772248787499693102752398024480460910196159642509443080, 4405930526062884749282794308193412985514350099145424899, 394809230944739138357786477343624113012121304648622280739,
  392606268604744423123896028577381804883107496141999247369, 393186877899641865233902579935009830430535213468187037706, 383128361200446378085186942684574589290535881716531271, 4405930526064277886659273372179074585076779125663334446,
  4405930526064277886534658247574238721992029625869799445, 766258001078234398037962455624560864001172959201202176, 287354697404511576128712062527284735113866441264463875, 392899533524227873742057471658778854132569165035991859204,
  9775654244124842312393075235578089964622181710159937539, 383128361311940235889199351176812742790162167968301067, 4405930526064279587962069742842160521750675883064361006, 4405930526064279247658933634469557747861928856613752837,
  766258001078234398058731801515025203043970131606245376, 287354697516008836756393680404157614585406114398208003, 287354606082954904965073572804251403401974651961606148, 9679877657347936996652963780577155702347511089683365892,
  4405930526064277886550235138149843204877621114589020172, 392797830547352659252448409649807405430282051931544621061, 392318925690832068984211425966138446267608183174962024454, 373668646918
]

private theorem localCoverage521 :
    indexedCliqueCoverage localPlan521 localIndex521 17902372733447 34977133461503 localTags521 = true := by decide +kernel

theorem localCovered521 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902372733447 x) (upper : packedSubset x 34977133461503)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan521 localIndex521 localIndexSound521
    localCoverage521 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows521 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys522 : List Nat := []

private def localRows522 : List LiftReceipt := []

private theorem alignedRows522 :
    localRows522.map (fun row => row.record.core) = localKeys522 := by rfl

private def localPlan522 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide), batch6[19]'(by decide),
  batch10[37]'(by decide), batch11[1]'(by decide), batch11[5]'(by decide), batch11[8]'(by decide), batch11[15]'(by decide), batch12[44]'(by decide),
  batch13[44]'(by decide)
]
  ears := #[]
  accepted := localKeys522.contains
  exactCore := true

private def localIndex522 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902104297999, 3, [5, 6, 7, 9], 43⟩,
  ⟨17902364410391, 3, [0, 2, 7, 9], 37⟩
]

private theorem localIndexSound522 : checkSeedIndex localPlan522 localIndex522 = true :=
  index_of_summary_map localPlan522 (by decide +kernel)

private def localTags522 : Array Nat :=
  #[
  293345392748349107800700254924997114554600644982538250, 383128361289641872667237174604521269293830851311566852, 383128361222736574530343016733742942950371468042305582, 670475569723399469879665367686452653030636430102102062,
  772247326265664714231847298492848034939258285150371848, 766258092423460430074374253565362078210502605284835331, 287354697426804154550436583145697350833954789764890627, 4405930526062884749282794308122011929545329912960647172,
  393468297346481485606722923140254738840949554582632337420, 392414706662136187016601235198983180328962510424222404613, 392803751091422118357507156770846543072966416229902520325, 393091098389839384511158101444542306441048865350662619207,
  293341008065031153503700658738288796987183473851891715, 293339546541093077402251831911844786122188780087410692, 574789685942311183223574245696156299300971923119144964, 393091098389839384511158425968044098985325836832954908679,
  676461970278228706287451013105542890900044752967893000, 392510487633440305070248639335629768660958203933744103432, 293336623560119160794946047683715070675295817345339398, 383128361178135424415648691389134970932040705415970820,
  383128361178134403568547928573744579655859860018561070, 2767039494693056413742
]

private theorem localCoverage522 :
    indexedCliqueCoverage localPlan522 localIndex522 17902372864519 34977133592575 localTags522 = true := by decide +kernel

theorem localCovered522 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902372864519 x) (upper : packedSubset x 34977133592575)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan522 localIndex522 localIndexSound522
    localCoverage522 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows522 kept (equal rfl ▸ correct) noClique

private def localKeys523 : List Nat := []

private def localRows523 : List LiftReceipt := []

private theorem alignedRows523 :
    localRows523.map (fun row => row.record.core) = localKeys523 := by rfl

private def localPlan523 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[19]'(by decide), batch10[37]'(by decide),
  batch10[51]'(by decide), batch10[52]'(by decide), batch10[54]'(by decide), batch10[60]'(by decide), batch11[8]'(by decide), batch12[43]'(by decide),
  batch12[44]'(by decide)
]
  ears := #[]
  accepted := localKeys523.contains
  exactCore := true

private def localIndex523 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩,
  ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902104265239, 3, [5, 6, 7, 9], 39⟩,
  ⟨17902104297999, 3, [5, 6, 7, 9], 43⟩
]

private theorem localIndexSound523 : checkSeedIndex localPlan523 localIndex523 = true :=
  index_of_summary_map localPlan523 (by decide +kernel)

private def localTags523 : Array Nat :=
  #[
  4405930526062884749282794308122010821588872357925945360, 392989392489960895338485940248862569117640603245059248139, 4405930526062884749480101672919078872048084799337992198, 293343931179809541302190181815557243453636158203236355,
  383128361178136445262749454204525361057270392784027652, 6806442672195545318420859666789458365486214201936904238, 4405930526064277206016655077424125243899589229027917836, 392989392489960895359732818592940449451506008516246900744,
  392318925690832068984201041293193214098086784588759633924, 287354606081560066618429502066126687271141755794755588, 383128269901185347900152152601805030246842901384265732, 293335161991579594296435974574275199601370232747655214,
  1053739848946755793290696294608908042387432859725856772, 511110742061
]

private theorem localCoverage523 :
    indexedCliqueCoverage localPlan523 localIndex523 17902372700679 34977133625343 localTags523 = true := by decide +kernel

theorem localCovered523 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902372700679 x) (upper : packedSubset x 34977133625343)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan523 localIndex523 localIndexSound523
    localCoverage523 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows523 kept (equal rfl ▸ correct) noClique

private def localKeys524 : List Nat := [17902368473623, 17902368473655, 17904515957271, 17904515957303]

private def localRows524 : List LiftReceipt := [liftRows165[14]'(by decide), liftRows165[16]'(by decide), liftRows165[15]'(by decide), liftRows165[17]'(by decide)]

private theorem alignedRows524 :
    localRows524.map (fun row => row.record.core) = localKeys524 := by rfl

private def localPlan524 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[61]'(by decide), batch1[31]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide),
  batch4[27]'(by decide), batch9[32]'(by decide), batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[41]'(by decide),
  batch11[27]'(by decide), batch11[41]'(by decide), batch12[17]'(by decide), batch12[18]'(by decide), batch12[19]'(by decide), batch12[20]'(by decide),
  batch12[21]'(by decide), batch12[22]'(by decide), batch12[23]'(by decide), batch12[24]'(by decide), batch12[25]'(by decide), batch12[26]'(by decide),
  batch12[31]'(by decide), batch12[32]'(by decide), batch13[9]'(by decide), batch13[27]'(by decide), batch13[42]'(by decide), batch13[46]'(by decide),
  batch13[47]'(by decide), batch18[33]'(by decide), batch19[3]'(by decide), batch20[44]'(by decide), batch20[56]'(by decide), batch22[5]'(by decide),
  batch28[5]'(by decide), batch28[35]'(by decide), batch29[1]'(by decide), batch29[3]'(by decide), batch31[20]'(by decide), batch31[39]'(by decide),
  batch31[61]'(by decide), batch33[57]'(by decide), batch34[45]'(by decide), batch37[24]'(by decide), batch37[29]'(by decide), batch39[14]'(by decide),
  batch39[58]'(by decide), batch49[63]'(by decide), batch50[40]'(by decide), batch50[44]'(by decide), batch50[48]'(by decide), batch50[62]'(by decide),
  batch50[63]'(by decide), batch51[0]'(by decide), batch51[1]'(by decide), batch51[4]'(by decide), batch51[5]'(by decide), batch51[15]'(by decide),
  batch51[16]'(by decide), batch51[23]'(by decide), batch61[16]'(by decide), batch98[35]'(by decide)
]
  ears := #[]
  accepted := localKeys524.contains
  exactCore := true

private def localIndex524 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩,
  ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095852087, 2, [0, 1, 3, 4, 9], 28⟩,
  ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096368183, 3, [0, 1, 3, 9], 31⟩, ⟨17902100038175, 3, [1, 6, 9], 33⟩, ⟨17902100038191, 2, [0, 1, 6, 9], 29⟩, ⟨17902100038223, 2, [1, 2, 6, 7, 9], 31⟩, ⟨17902100038231, 3, [0, 3, 5, 9], 48⟩,
  ⟨17902100038287, 3, [7, 8, 9], 33⟩, ⟨17902100038415, 3, [7, 8, 9], 33⟩, ⟨17902100039183, 3, [2, 6, 9], 33⟩, ⟨17902100039191, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902100040207, 3, [7, 8, 9], 33⟩, ⟨17902100042255, 3, [6, 8, 9], 33⟩,
  ⟨17902100300303, 2, [1, 5, 8, 9], 27⟩, ⟨17902100562447, 2, [1, 3, 5, 9], 26⟩, ⟨17902129398327, 3, [0, 1, 3, 9], 39⟩, ⟨17902146175511, 3, [0, 3, 6, 9], 26⟩, ⟨17901827416599, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902368473615, 3, [1, 2, 6], 25⟩,
  ⟨17901894517271, 2, [0, 2, 6, 7, 9], 23⟩, ⟨17905874911767, 3, [5, 6, 9], 24⟩, ⟨17906395005463, 3, [0, 3, 5, 9], 29⟩, ⟨17910685778487, 3, [0, 1, 3, 9], 23⟩, ⟨17910702555671, 3, [0, 4, 9], 26⟩, ⟨17919275713079, 3, [0, 1, 3, 9], 23⟩,
  ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨18451335758359, 3, [0, 6, 8], 26⟩, ⟨18451855852055, 3, [0, 8, 9], 19⟩, ⟨18451583222295, 3, [1, 7, 9], 28⟩, ⟨19001091572247, 3, [0, 6, 8], 24⟩, ⟨19001607471671, 2, [0, 3, 7, 8, 9], 17⟩,
  ⟨19001875907095, 2, [0, 2, 3, 7, 9], 17⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100850663959, 3, [6, 7, 9], 22⟩, ⟨22300142354999, 2, [0, 1, 3, 7, 9], 15⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26697656189495, 3, [6, 8, 9], 17⟩,
  ⟨26697920430615, 3, [2, 9], 19⟩, ⟨17902116815415, 3, [6, 7, 8, 9], 37⟩, ⟨17901827408791, 3, [0, 3, 5, 9], 35⟩, ⟨17902364281623, 3, [0, 3, 7, 9], 47⟩, ⟨17901827412759, 3, [0, 3, 7, 9], 48⟩, ⟨17901831602839, 3, [0, 6, 7, 9], 35⟩,
  ⟨17901831602967, 3, [0, 5, 6, 9], 40⟩, ⟨17901831604759, 3, [0, 3, 6, 9], 36⟩, ⟨17901831606807, 3, [0, 3, 6, 9], 36⟩, ⟨17901831864855, 3, [0, 5, 6, 9], 43⟩, ⟨17901832126999, 2, [0, 5, 6, 7, 9], 27⟩, ⟨17901848379919, 3, [1, 3, 4, 8], 26⟩,
  ⟨17901848379927, 3, [3, 4, 9], 17⟩, ⟨17901865157143, 3, [0, 5, 6, 9], 35⟩, ⟨17910421537303, 3, [0, 6, 7, 9], 28⟩, ⟨17902100039183, 3, [1, 2, 9], 35⟩
]

private theorem localIndexSound524 : checkSeedIndex localPlan524 localIndex524 = true :=
  index_of_summary_map localPlan524 (by decide +kernel)

private def localTags524 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 3160818913280987967032096355302543369562560437966274603, 396635058725598260521206713881891052275590168672807092258,
  3735507572652208823695905100241805487484418418324803585, 395485669449327230587207631396619417370370344470824157224, 3160818821779622307883271846162057882137283709565341760, 396347714350161967944145515206320813614786434950981156898,
  4501768496800599000376152045404177440928890042920144897, 394144763701801225758296212832002940837433320861387132930, 395198319310843160463170456152374976297366893892505505810, 4405930526062884770644232381049829231102083620205301760,
  4405930526062884749283120257787548043912650651132760123, 393659859289089721714017717865540588415411396984075325463, 383128361713373045557665061216873084050456285867872278, 4405930526064278907677719931326114286942107881438838830,
  4405930526064283331083682763740863101756931512136699960, 670475568406283484694408667536627701849489327420477448, 772242942764286255456970728830427702822513151209308168, 766258092401174657299988151716218729987066491776008195,
  287354697359909745449283895305749798297659389298081795, 398161564940383270235445036545846214067846167287252779012, 392803835858517083549876412584568050594665583104609161228, 393085173461265013413380215361365506289746517304659083366,
  670475568406263046967628774507076596067813981275295748, 772270710091155301891762949196902046648347328130514952, 766258093828404315040501223035941491058401720926470147, 287354697761316353375496693084123791752322787999744003,
  393372516375177367553075202086001497869042674080009814020, 393186889591654963881125925564488492216139602936776036362, 393282666178454169942064567637675501568487632880248553475, 766258001078214300603934948760330533758879566467170405,
  287354697404504430199006722819552022692165597981310979, 287354606082953543825221295333327894645358079568117764, 127152851616742196019726927252126784157660339896324
]

private theorem localCoverage524 :
    indexedCliqueCoverage localPlan524 localIndex524 17902368473607 34977129201663 localTags524 = true := by decide +kernel

theorem localCovered524 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902368473607 x) (upper : packedSubset x 34977129201663)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan524 localIndex524 localIndexSound524
    localCoverage524 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows524 kept (equal rfl ▸ correct) noClique

private def localKeys525 : List Nat := []

private def localRows525 : List LiftReceipt := []

private theorem alignedRows525 :
    localRows525.map (fun row => row.record.core) = localKeys525 := by rfl

private def localPlan525 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch5[4]'(by decide), batch5[6]'(by decide),
  batch5[7]'(by decide), batch5[9]'(by decide), batch10[12]'(by decide), batch11[14]'(by decide), batch11[15]'(by decide), batch12[23]'(by decide),
  batch12[25]'(by decide), batch12[26]'(by decide), batch12[30]'(by decide), batch13[44]'(by decide)
]
  ears := #[]
  accepted := localKeys525.contains
  exactCore := true

private def localIndex525 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298447, 3, [5, 8, 9], 33⟩,
  ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902100039183, 3, [2, 6, 9], 33⟩,
  ⟨17902100040207, 3, [7, 8, 9], 33⟩, ⟨17902100042255, 3, [6, 8, 9], 33⟩, ⟨17902100169231, 3, [6, 7, 9], 33⟩, ⟨17902364410391, 3, [0, 2, 7, 9], 37⟩
]

private theorem localIndexSound525 : checkSeedIndex localPlan525 localIndex525 = true :=
  index_of_summary_map localPlan525 (by decide +kernel)

private def localTags525 : Array Nat :=
  #[
  293358546463791792713739696362313025555612801929248778, 383128361311945680407070086192228157938227612362866692, 383128361289642893514337937419911658263605742369308718, 670475569723400490783881395945726147068294197914042414,
  772251710971283413727377517833257072458995461634850824, 766258092423463492615676542011533248584502765989134339, 287354697493708091557863057262621877866013679182675971, 4405930526062884749282794308122011929545329925845549060,
  394330326088218548089549493184581343060582951814345920533, 393755640260393839767664788847736074253190759931994902530, 392420646205726931444655506661956955662163689565424128001, 4405930526064278907480412650701790837057931351161176135,
  287354606081592754635034703459773503797107677789884437, 383128269901184327037474499210810157236584674981969924, 4405930526062884749282794308122010821614785579515707438, 393564078317785603660370320384034263654940713382480777229,
  393564078317785603660369995469354374476052938285568430096, 393282673485962356596579158661055051917341581222648942602, 4405930526064278226848178949663911151137820035344891975, 392318925690832068984211426441507421353194208736494161920,
  383128269899824558709964293077650411169472507676135430, 393564078317785603660369995464395285427506431105878523950, 392516425715529412167399985147471434844794909257334198276, 392420644744225294113752588453327616104989137462785998851,
  6892969897974602610616828166147
]

private theorem localCoverage525 :
    indexedCliqueCoverage localPlan525 localIndex525 17902368604679 34977129332735 localTags525 = true := by decide +kernel

theorem localCovered525 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902368604679 x) (upper : packedSubset x 34977129332735)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan525 localIndex525 localIndexSound525
    localCoverage525 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows525 kept (equal rfl ▸ correct) noClique

private def localKeys526 : List Nat := [17902368539159]

private def localRows526 : List LiftReceipt := [liftRows165[18]'(by decide)]

private theorem alignedRows526 :
    localRows526.map (fun row => row.record.core) = localKeys526 := by rfl

private def localPlan526 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide),
  batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide),
  batch4[26]'(by decide), batch4[27]'(by decide), batch4[57]'(by decide), batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide),
  batch4[63]'(by decide), batch5[0]'(by decide), batch8[43]'(by decide), batch10[12]'(by decide), batch10[22]'(by decide), batch11[6]'(by decide),
  batch12[20]'(by decide), batch12[29]'(by decide), batch13[32]'(by decide), batch13[42]'(by decide), batch16[26]'(by decide), batch19[3]'(by decide),
  batch28[12]'(by decide), batch31[61]'(by decide), batch34[45]'(by decide), batch37[29]'(by decide), batch39[49]'(by decide), batch41[10]'(by decide),
  batch49[15]'(by decide), batch50[40]'(by decide), batch50[44]'(by decide), batch50[48]'(by decide), batch50[50]'(by decide), batch50[52]'(by decide),
  batch51[0]'(by decide), batch51[1]'(by decide), batch51[4]'(by decide), batch51[5]'(by decide), batch61[16]'(by decide), batch91[35]'(by decide)
]
  ears := #[]
  accepted := localKeys526.contains
  exactCore := true

private def localIndex526 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩,
  ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩,
  ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901596787223, 3, [0, 3, 5, 6], 28⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095910423, 3, [2, 3, 4, 9], 34⟩,
  ⟨17902100038231, 3, [0, 3, 5, 9], 48⟩, ⟨17902100103695, 3, [6, 7, 9], 33⟩, ⟨17902163018263, 3, [0, 3, 4], 26⟩, ⟨17901827416599, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17903710716439, 3, [0, 5, 7, 9], 33⟩, ⟨17906395005463, 3, [0, 3, 5, 9], 29⟩,
  ⟨18451319046679, 2, [0, 2, 6, 7, 8], 18⟩, ⟨19001875907095, 2, [0, 2, 3, 7, 9], 17⟩, ⟨20100850663959, 3, [6, 7, 9], 22⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26698188931607, 3, [0, 3, 8], 17⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩,
  ⟨17902100103735, 3, [0, 7, 8, 9], 45⟩, ⟨17901827408791, 3, [0, 3, 5, 9], 35⟩, ⟨17902364281623, 3, [0, 3, 7, 9], 47⟩, ⟨17901827412759, 3, [0, 3, 7, 9], 48⟩, ⟨17901827474071, 3, [0, 3, 7, 9], 35⟩, ⟨17901827474199, 3, [0, 3, 7, 9], 42⟩,
  ⟨17901831604759, 3, [0, 3, 6, 9], 36⟩, ⟨17901831606807, 3, [0, 3, 6, 9], 36⟩, ⟨17901831864855, 3, [0, 5, 6, 9], 43⟩, ⟨17901832126999, 2, [0, 5, 6, 7, 9], 27⟩, ⟨17910421537303, 3, [0, 6, 7, 9], 28⟩, ⟨17901844251159, 3, [4, 5, 9], 35⟩
]

private theorem localIndexSound526 : checkSeedIndex localPlan526 localIndex526 = true :=
  index_of_summary_map localPlan526 (by decide +kernel)

private def localTags526 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 394815191040318953192974406684745529381238363735381180459, 393857400235832910183745574364875587656868127677751431188,
  676475124528889275965225409950597036903935902174347272, 772254633528543171562601462366163565814226618635452424, 4405930526062884749282794308193413059306111468587712515, 396150164542996791108850031309310208566319656563155079211,
  392702049576048541177543425266579908391157698998244151306, 393282660332447620618452894827896393192519606909664432142, 383128361468058042726489787890710915559175673933987911, 4405930526064278227014332449137025635250813514631479342,
  4405930526064277886539850544432773549620560122199085091, 766258001078234398037962534852723378265510552745152513, 287354697449117830478910201948844788033408999788642307, 392899534985729511072960389862463686848852466227030654980,
  9775654244147143057591605858719625682895111546642628611, 383128361445750832162987666918369393168986108831989771, 4405930526064280949179806473191106444934124069208784942, 4405930526064280608793593615081946428988889080016080901,
  766258001078234398079502335827927256051831207170543617, 287354697516008836756393680404157614587376439235182595, 287354606082955245247440493742714866776863588771299332, 9679879118871875072754412607403524136903460586393567236,
  4405930526064278907490797244418860492314992343819616268, 392797830547352659252453603293544703000404321518121127941, 392414706662136187037858822734563503105848691963642449927, 373668646918
]

private theorem localCoverage526 :
    indexedCliqueCoverage localPlan526 localIndex526 17902368539143 34977129267199 localTags526 = true := by decide +kernel

theorem localCovered526 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902368539143 x) (upper : packedSubset x 34977129267199)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan526 localIndex526 localIndexSound526
    localCoverage526 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows526 kept (equal rfl ▸ correct) noClique

private def localKeys527 : List Nat := []

private def localRows527 : List LiftReceipt := []

private theorem alignedRows527 :
    localRows527.map (fun row => row.record.core) = localKeys527 := by rfl

private def localPlan527 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[57]'(by decide),
  batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch5[0]'(by decide), batch5[9]'(by decide),
  batch10[12]'(by decide), batch11[14]'(by decide), batch12[29]'(by decide), batch13[44]'(by decide)
]
  ears := #[]
  accepted := localKeys527.contains
  exactCore := true

private def localIndex527 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩,
  ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902100103695, 3, [6, 7, 9], 33⟩, ⟨17902364410391, 3, [0, 2, 7, 9], 37⟩
]

private theorem localIndexSound527 : checkSeedIndex localPlan527 localIndex527 = true :=
  index_of_summary_map localPlan527 (by decide +kernel)

private def localTags527 : Array Nat :=
  #[
  293358546463791792713739696362313025555612801929248778, 383128361334246425605600709333763876211157448845557764, 383128361311944999842336244315301230034683830948134958, 670475569723400831087017504318328920957023619293118510,
  772253172472920744630295721514463011283171230043275272, 766258092468064983012737788294604722023287636420198403, 287354697516007135344559075711840297711524530627018755, 4405930526062884749282794308122011929545892862914068484,
  394330326088218548089549493422265830603375964594977574933, 392414706662136187016601235198983180494983207087608369157, 392707970120118000303859760081648439823170630405591339012, 393665803217185378134780418227626497696585148048604528711,
  293346854361490164696271574317584091897129690730856451, 293345392859852833793353370632675707072470360513183748, 574789686031518927970833631400787659637195313804869636, 393186877899641865233902904532791576662201013740751028231,
  676464893259202622894756797336090567513129403933720584, 392510487633440305070248639335632186512597433192093515784, 293339546853303510181680555893344840785763828788170760, 383128361178139848086418663589159994802218789084463108,
  383128361155833658370017305432208861383211498512515118, 2767039494688761446446
]

private theorem localCoverage527 :
    indexedCliqueCoverage localPlan527 localIndex527 17902368670215 34977129398271 localTags527 = true := by decide +kernel

theorem localCovered527 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902368670215 x) (upper : packedSubset x 34977129398271)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan527 localIndex527 localIndexSound527
    localCoverage527 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows527 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys528 : List Nat := []

private def localRows528 : List LiftReceipt := []

private theorem alignedRows528 :
    localRows528.map (fun row => row.record.core) = localKeys528 := by rfl

private def localPlan528 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide),
  batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch10[52]'(by decide),
  batch10[60]'(by decide), batch12[19]'(by decide), batch12[23]'(by decide), batch12[25]'(by decide), batch49[14]'(by decide), batch51[2]'(by decide),
  batch51[3]'(by decide)
]
  ears := #[]
  accepted := localKeys528.contains
  exactCore := true

private def localIndex528 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩,
  ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩,
  ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902100038223, 2, [1, 2, 6, 7, 9], 31⟩, ⟨17902100039183, 3, [2, 6, 9], 33⟩, ⟨17902100040207, 3, [7, 8, 9], 33⟩, ⟨17902100072983, 3, [3, 7, 8, 9], 33⟩, ⟨17902368506383, 3, [1, 2, 5, 6], 33⟩,
  ⟨17901831635479, 3, [5, 6, 7, 9], 43⟩
]

private theorem localIndexSound528 : checkSeedIndex localPlan528 localIndex528 = true :=
  index_of_summary_map localPlan528 (by decide +kernel)

private def localTags528 : Array Nat :=
  #[
  293362931035606021018086176841418329222616854244818954, 383128361311942617865767797746056987567042171360903172, 383128361490347898889278941001415805844403832786518062, 670475569723400831045479129450050299928779657249947694,
  772253172316815528240581359523712928034400478372757512, 766258092423461110639108095442289004959717468821258243, 287354697560610327153454926687229143364423205957926915, 4405930526062884749282794308122011929545329925845549060,
  393468297346481485606722922981800831664060108653894897686, 393276735403873249499427805401751602504182695440345665538, 392420640359720382121043833847217624704797890573146198017, 4405930526064278907464835760126186354172339862173515847,
  287354606081592754635034386547123446739757303614083086, 383128269901184327037474499210810157236584674981969924, 4405930526062884749282794308122010821614785579515707438, 393468297346481485606722923774065531845228879780888449039,
  393276735403873249499427805401762482578304810070984298507, 393378450072761562657517800739201074869927537337511907347, 4405930526064278226848178949663911151137820035344891975, 392318925690832068984211426441507421353194208736494161920,
  383128269899824558709964293077650411169472507676135430, 393755640260393839767664788842789074075458773496151474222, 392516428638532686829205821554841100277360948569199284228, 392420640359720382121043833842273117956140078494988369923,
  6892969897974602610616828166147
]

private theorem localCoverage528 :
    indexedCliqueCoverage localPlan528 localIndex528 17902368506375 34977129234431 localTags528 = true := by decide +kernel

theorem localCovered528 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902368506375 x) (upper : packedSubset x 34977129234431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan528 localIndex528 localIndexSound528
    localCoverage528 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows528 kept (equal rfl ▸ correct) noClique

private def localKeys529 : List Nat := []

private def localRows529 : List LiftReceipt := []

private theorem alignedRows529 :
    localRows529.map (fun row => row.record.core) = localKeys529 := by rfl

private def localPlan529 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide),
  batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[4]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide),
  batch10[60]'(by decide), batch12[30]'(by decide), batch13[40]'(by decide), batch13[43]'(by decide), batch13[44]'(by decide)
]
  ears := #[]
  accepted := localKeys529.contains
  exactCore := true

private def localIndex529 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩,
  ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩,
  ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902100169231, 3, [6, 7, 9], 33⟩, ⟨17902364281359, 3, [1, 6, 7, 9], 35⟩, ⟨17902364410383, 3, [1, 2, 7, 9], 37⟩, ⟨17902364410391, 3, [0, 2, 7, 9], 37⟩
]

private theorem localIndexSound529 : checkSeedIndex localPlan529 localIndex529 = true :=
  index_of_summary_map localPlan529 (by decide +kernel)

private def localTags529 : Array Nat :=
  #[
  293357084984455207009352115819016027545241507502686218, 383128361267340446903972709586058624271967626269163524, 383128361401144237530422606558346006004595514636238894, 670475569723400150470360693856053717922503792465018926,
  772250249268939376037683705868558207283835185146298376, 766258092423460430074374253565362078211909980168388611, 287354697516008836756393680404157669925638335526862851, 4405930526062884749282794308122011929545329925845549060,
  393947202203002075874959906427782885432301735371227795478, 393085173461265013392133012023357813819336864902653612034, 392420637436717107459237997439847959235338363113862008833, 4405930526064278226900101918249259427423124998637092935,
  287354606081592754635034386547123446739757303614083084, 383128269901184327037474499210810157236584674981969924, 4405930526062884749282794308122010821614785579515707438, 393564078317785603660370320304806101140676375788937089037,
  393085173461265013392133012023368693930352467680711348233, 393857352006278878263948947777813463205603124742979784719, 293335162259188536678803452272703818846111414969761863, 383128361111236251361359110410698986484999539678642180,
  383128361088933804750993882576845950187518423486955566, 2748592750602166992942
]

private theorem localCoverage529 :
    indexedCliqueCoverage localPlan529 localIndex529 17902368637447 34977129365503 localTags529 = true := by decide +kernel

theorem localCovered529 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902368637447 x) (upper : packedSubset x 34977129365503)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan529 localIndex529 localIndexSound529
    localCoverage529 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows529 kept (equal rfl ▸ correct) noClique

private def localKeys530 : List Nat := []

private def localRows530 : List LiftReceipt := []

private theorem alignedRows530 :
    localRows530.map (fun row => row.record.core) = localKeys530 := by rfl

private def localPlan530 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide),
  batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide),
  batch4[57]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch10[52]'(by decide), batch10[60]'(by decide), batch12[29]'(by decide),
  batch49[14]'(by decide), batch51[3]'(by decide)
]
  ears := #[]
  accepted := localKeys530.contains
  exactCore := true

private def localIndex530 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩,
  ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩,
  ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902100103695, 3, [6, 7, 9], 33⟩,
  ⟨17902100072983, 3, [3, 7, 8, 9], 33⟩, ⟨17901831635479, 3, [5, 6, 7, 9], 43⟩
]

private theorem localIndexSound530 : checkSeedIndex localPlan530 localIndex530 = true :=
  index_of_summary_map localPlan530 (by decide +kernel)

private def localTags530 : Array Nat :=
  #[
  394527843650935539264830334059877208342634846052283973649, 293346854272287183902149081751441237256658018137014275, 293355623237509678922597057577290411417717834544709636, 574789686053817631475162728911542597663043509631713284,
  393665800294182103472974907056833848101428181886071996423, 676463432025174234374206071348477747596460267703304200, 772254633506242426364070839228254219172052523043454984, 383128269899792550894309531518673992837474517095022595,
  4405930526062884770545575175470354364264812480472547374, 4405930526062884749283118752402894314286036577633505301, 392414706662136187016601559479846231653111958292490620929, 383128361289645275490906383989155901885840146525786116,
  766258003220477275113157079532486930306260553952067630, 287354697359901918954844713721090140675496009141583875, 383128269899792550894309531446064638238138203565326340, 4405930526062884770587112599600682814121005324283412526,
  4405930526062884749283119465441849832829699369433042960, 393372516375177367553075527164096800035517046179295793163, 383128361245039361423075165506059441470646810527076370, 4405930526064278226853371246522445978766368128423362606,
  287354608179224613329008336594540973617501149854109699, 9428329053157215584995299426308
]

private theorem localCoverage530 :
    indexedCliqueCoverage localPlan530 localIndex530 17902368571911 34977129431039 localTags530 = true := by decide +kernel

theorem localCovered530 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902368571911 x) (upper : packedSubset x 34977129431039)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan530 localIndex530 localIndexSound530
    localCoverage530 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows530 kept (equal rfl ▸ correct) noClique

private def localKeys531 : List Nat := [17902376862231, 17902376862263, 17904524345879, 17904524345911]

private def localRows531 : List LiftReceipt := [liftRows165[19]'(by decide), liftRows165[21]'(by decide), liftRows165[20]'(by decide), liftRows165[22]'(by decide)]

private theorem alignedRows531 :
    localRows531.map (fun row => row.record.core) = localKeys531 := by rfl

private def localPlan531 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[61]'(by decide), batch1[31]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide),
  batch4[27]'(by decide), batch6[37]'(by decide), batch6[40]'(by decide), batch6[41]'(by decide), batch6[46]'(by decide), batch8[49]'(by decide),
  batch9[32]'(by decide), batch10[12]'(by decide), batch10[41]'(by decide), batch11[27]'(by decide), batch11[41]'(by decide), batch12[17]'(by decide),
  batch12[18]'(by decide), batch12[19]'(by decide), batch12[20]'(by decide), batch12[22]'(by decide), batch12[23]'(by decide), batch12[26]'(by decide),
  batch12[31]'(by decide), batch12[42]'(by decide), batch12[48]'(by decide), batch13[9]'(by decide), batch13[47]'(by decide), batch18[21]'(by decide),
  batch20[44]'(by decide), batch22[5]'(by decide), batch28[5]'(by decide), batch29[3]'(by decide), batch31[39]'(by decide), batch31[56]'(by decide),
  batch33[57]'(by decide), batch34[13]'(by decide), batch37[24]'(by decide), batch37[29]'(by decide), batch39[14]'(by decide), batch39[43]'(by decide),
  batch39[58]'(by decide), batch45[34]'(by decide), batch49[40]'(by decide), batch49[60]'(by decide), batch49[63]'(by decide), batch50[5]'(by decide),
  batch50[40]'(by decide), batch50[44]'(by decide), batch50[48]'(by decide), batch50[62]'(by decide), batch50[63]'(by decide), batch51[0]'(by decide),
  batch51[1]'(by decide), batch51[4]'(by decide), batch51[23]'(by decide), batch61[16]'(by decide), batch63[6]'(by decide), batch91[36]'(by decide)
]
  ears := #[]
  accepted := localKeys531.contains
  exactCore := true

private def localIndex531 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩,
  ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901571555983, 3, [1, 6, 8, 9], 35⟩, ⟨17901571556887, 3, [4, 6, 8, 9], 36⟩, ⟨17901571557903, 3, [4, 6, 8, 9], 38⟩, ⟨17901572080143, 2, [1, 5, 6, 8, 9], 26⟩, ⟨17901605110287, 3, [1, 6, 8, 9], 31⟩,
  ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095852087, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096368183, 3, [0, 1, 3, 9], 31⟩, ⟨17902100038175, 3, [1, 6, 9], 33⟩,
  ⟨17902100038191, 2, [0, 1, 6, 9], 29⟩, ⟨17902100038223, 2, [1, 2, 6, 7, 9], 31⟩, ⟨17902100038231, 3, [0, 3, 5, 9], 48⟩, ⟨17902100038415, 3, [7, 8, 9], 33⟩, ⟨17902100039183, 3, [2, 6, 9], 33⟩, ⟨17902100042255, 3, [6, 8, 9], 33⟩,
  ⟨17902100300303, 2, [1, 5, 8, 9], 27⟩, ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17902108426767, 3, [1, 6, 8], 25⟩, ⟨17902129398327, 3, [0, 1, 3, 9], 39⟩, ⟨17901894517271, 2, [0, 2, 6, 7, 9], 23⟩, ⟨17905866523159, 3, [0, 3, 8, 9], 35⟩,
  ⟨17910685778487, 3, [0, 1, 3, 9], 23⟩, ⟨17919275713079, 3, [0, 1, 3, 9], 23⟩, ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨18451583222295, 3, [1, 7, 9], 28⟩, ⟨19001607471671, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19001615860247, 3, [0, 3, 8, 9], 32⟩,
  ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100594811415, 3, [0, 6, 8, 9], 29⟩, ⟨22300142354999, 2, [0, 1, 3, 7, 9], 15⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26697656189495, 3, [6, 8, 9], 17⟩, ⟨26698188866103, 3, [7, 8, 9], 28⟩,
  ⟨26697920430615, 3, [2, 9], 19⟩, ⟨17901571557135, 3, [1, 6, 8, 9], 39⟩, ⟨17902104236815, 3, [1, 7, 8, 9], 47⟩, ⟨17902108951063, 3, [0, 3, 8, 9], 31⟩, ⟨17902116815415, 3, [6, 7, 8, 9], 37⟩, ⟨17902125203983, 3, [1, 3, 4, 8], 33⟩,
  ⟨17901827408791, 3, [0, 3, 5, 9], 35⟩, ⟨17902364281623, 3, [0, 3, 7, 9], 47⟩, ⟨17901827412759, 3, [0, 3, 7, 9], 48⟩, ⟨17901831602839, 3, [0, 6, 7, 9], 35⟩, ⟨17901831602967, 3, [0, 5, 6, 9], 40⟩, ⟨17901831604759, 3, [0, 3, 6, 9], 36⟩,
  ⟨17901831606807, 3, [0, 3, 6, 9], 36⟩, ⟨17901831864855, 3, [0, 5, 6, 9], 43⟩, ⟨17901865157143, 3, [0, 5, 6, 9], 35⟩, ⟨17910421537303, 3, [0, 6, 7, 9], 28⟩, ⟨17919284101655, 3, [0, 7, 8, 9], 37⟩, ⟨17901856768535, 3, [0, 3, 4, 8], 29⟩
]

private theorem localIndexSound531 : checkSeedIndex localPlan531 localIndex531 = true :=
  index_of_summary_map localPlan531 (by decide +kernel)

private def localTags531 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 3160818913214084030024669485036343716683408956090941483, 396060362667105983284635623512355863046221213357541097506,
  1819864762099029030046952180096300877341019665560703040, 4118643150060188369397556847851211903877053527262560280, 3256601254609075318073416566074951688537929538576711727, 395868796339925931928407783877284535613328592691175882791,
  1724076483106915375885017909961310376851092622960431167, 293362931036984186007089182025013155864179230352343059, 383128361356559420969340486259984275973614162594889732, 383128361624157814598333414866045529474012918706470958,
  670475569723401511656943643053790675334769039290007598, 772307248814028069986841067822740408375600206200373256, 766258092490376957529376802405434750114858419148292099, 287354697828220290382923167201048318781566927650422787,
  4405930526062884749282794308122011929546174363660582916, 397778441055166798020855774233395129744385025011830689851, 394809230944739138357786152428905539203130041398435450885, 392707996427147472260112287747975429195880330128825454596,
  4405930526064279928524820694141504677065912506976174151, 287354606081592754650614446249228500198852534359953463, 383128269901185347900152152601805030246842897089298436, 4405930526062884749282794308122010821614785592400805934,
  393659859289089721714017720004676797784156219426268254222, 393659859289089721714017392158552477781188956331008266253, 393570017861376348088424266932348701548187566122740158489, 4405930526064279247710856603054906024147233819637186631,
  392606268604744423145169193637358196350801326591523295235, 383128269899824558725541421337742436848076777295646729, 393659859289089721714017392153592179751482602313900097582, 392803770090943403659245093418750577365805518607328940039,
  392707989119639285605597696724603131848541747350186754051, 6892969898029943687262886952963
]

private theorem localCoverage531 :
    indexedCliqueCoverage localPlan531 localIndex531 17902376862215 34977137590271 localTags531 = true := by decide +kernel

theorem localCovered531 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902376862215 x) (upper : packedSubset x 34977137590271)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan531 localIndex531 localIndexSound531
    localCoverage531 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows531 kept (equal rfl ▸ correct) noClique

private def localKeys532 : List Nat := []

private def localRows532 : List LiftReceipt := []

private theorem alignedRows532 :
    localRows532.map (fun row => row.record.core) = localKeys532 := by rfl

private def localPlan532 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch5[4]'(by decide), batch5[7]'(by decide),
  batch5[9]'(by decide), batch6[37]'(by decide), batch6[41]'(by decide), batch10[12]'(by decide), batch11[13]'(by decide), batch11[14]'(by decide),
  batch12[30]'(by decide), batch12[45]'(by decide), batch13[44]'(by decide)
]
  ears := #[]
  accepted := localKeys532.contains
  exactCore := true

private def localIndex532 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩,
  ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901571555983, 3, [1, 6, 8, 9], 35⟩, ⟨17901571557903, 3, [4, 6, 8, 9], 38⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩,
  ⟨17902100169231, 3, [6, 7, 9], 33⟩, ⟨17902104363535, 3, [5, 6, 7, 9], 39⟩, ⟨17902364410391, 3, [0, 2, 7, 9], 37⟩
]

private theorem localIndexSound532 : checkSeedIndex localPlan532 localIndex532 = true :=
  index_of_summary_map localPlan532 (by decide +kernel)

private def localTags532 : Array Nat :=
  #[
  293355623438216385709372665851111874716925128558182410, 383128361356546830521764411536836131108635424334938116, 383128361289643574079071779296838585012820601610698798, 670475569723400490789073692804260974696824694243393582,
  772250249447345337625928691006888619456583370486775816, 766258092423463152333309621073069785209613859244212227, 287354697516008836756393680404157596138662040688656387, 4405930526062884749282794308122011929545329925845549060,
  394234545116914430035902096495383239810787165990034477076, 393947202203002075874959582226129862882696358248558301186, 392420647667228568775558424865641788415340197368775774209, 4405930526064278907475220353843256009429400854831956039,
  287354606081592754635034624231610989532770084245934100, 383128269901184327037474499210810157236584674981969924, 4405930526062884749282794308122010821614785579515707438, 393468297346481485606722923615609206816700204593800482828,
  393468297346481485606722598780156271226257152461257248781, 393857357852285427587560620592552794070735203366709956618, 4405930526064278226848178949663911151137820035344891975, 392318925690832068984211426441507421353194208736494161920,
  383128269899824558709964293077650411169472507676135430, 393468297346481485606722598775198391103530259910742048814, 392516424254027774836497066943786602128511889601401655300, 392420643282723656782849670249642783388706117806853455875,
  6892969897974602610616828166147
]

private theorem localCoverage532 :
    indexedCliqueCoverage localPlan532 localIndex532 17902376993287 34977137721343 localTags532 = true := by decide +kernel

theorem localCovered532 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902376993287 x) (upper : packedSubset x 34977137721343)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan532 localIndex532 localIndexSound532
    localCoverage532 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows532 kept (equal rfl ▸ correct) noClique

private def localKeys533 : List Nat := [17902376927767]

private def localRows533 : List LiftReceipt := [liftRows165[23]'(by decide)]

private theorem alignedRows533 :
    localRows533.map (fun row => row.record.core) = localKeys533 := by rfl

private def localPlan533 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide),
  batch4[57]'(by decide), batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch5[0]'(by decide),
  batch6[14]'(by decide), batch6[18]'(by decide), batch8[43]'(by decide), batch12[29]'(by decide), batch13[32]'(by decide), batch13[42]'(by decide),
  batch16[26]'(by decide), batch18[21]'(by decide), batch28[12]'(by decide), batch31[5]'(by decide), batch34[10]'(by decide), batch37[29]'(by decide),
  batch39[49]'(by decide), batch41[10]'(by decide), batch49[15]'(by decide), batch49[60]'(by decide), batch50[40]'(by decide), batch50[44]'(by decide),
  batch50[48]'(by decide), batch50[50]'(by decide), batch50[52]'(by decide), batch51[0]'(by decide), batch51[1]'(by decide), batch51[4]'(by decide),
  batch61[16]'(by decide), batch62[40]'(by decide), batch91[35]'(by decide)
]
  ears := #[]
  accepted := localKeys533.contains
  exactCore := true

private def localIndex533 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩,
  ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩,
  ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩, ⟨17901596787223, 3, [0, 3, 5, 6], 28⟩, ⟨17902100103695, 3, [6, 7, 9], 33⟩, ⟨17902163018263, 3, [0, 3, 4], 26⟩, ⟨17901827416599, 2, [0, 1, 3, 4, 9], 28⟩,
  ⟨17903710716439, 3, [0, 5, 7, 9], 33⟩, ⟨17905866523159, 3, [0, 3, 8, 9], 35⟩, ⟨18451319046679, 2, [0, 2, 6, 7, 8], 18⟩, ⟨19001079054871, 3, [0, 3, 8, 9], 36⟩, ⟨20100590682647, 2, [0, 3, 4, 6, 8], 16⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩,
  ⟨26698188931607, 3, [0, 3, 8], 17⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17902100103735, 3, [0, 7, 8, 9], 45⟩, ⟨17902108951063, 3, [0, 3, 8, 9], 31⟩, ⟨17901827408791, 3, [0, 3, 5, 9], 35⟩, ⟨17902364281623, 3, [0, 3, 7, 9], 47⟩,
  ⟨17901827412759, 3, [0, 3, 7, 9], 48⟩, ⟨17901827474071, 3, [0, 3, 7, 9], 35⟩, ⟨17901827474199, 3, [0, 3, 7, 9], 42⟩, ⟨17901831604759, 3, [0, 3, 6, 9], 36⟩, ⟨17901831606807, 3, [0, 3, 6, 9], 36⟩, ⟨17901831864855, 3, [0, 5, 6, 9], 43⟩,
  ⟨17910421537303, 3, [0, 6, 7, 9], 28⟩, ⟨17918747296279, 3, [0, 7, 8, 9], 29⟩, ⟨17901844251159, 3, [4, 5, 9], 35⟩
]

private theorem localIndexSound533 : checkSeedIndex localPlan533 localIndex533 = true :=
  index_of_summary_map localPlan533 (by decide +kernel)

private def localTags533 : Array Nat :=
  #[
  1245159935487556992208201850657653875567015003570176017, 3927078284404074068174510350563953649944489787382759442, 394623624713495713759839655513955607674606410835576946730, 395958602600388555022890386990267359525905798612542296086,
  393570047091409094706482955920754259217066253217098633230, 393474216429049307402136340227021920434630398172392325127, 383128269899792550894314210860696069991298539261722632, 4405930526062884770587115214130045784844145902645411886,
  4405930526062884749283118990110351447651727312584970277, 392510487633440305070248956802868426091202830235979223042, 293352700858655882675618098170625089331204685310660616, 383128361178146653733757082358429262294367561887645700,
  383128361155833658370017305432208861383211498514350126, 670475569723398449022180011153992607649753129254125614, 772242942273669861089297019696089756062430880497598472, 392414706662136187016601235194148685848346788248810684419,
  392707970120118000303859760081648439823170630405591339012, 293351238911003647802087431655078007595217799254573158, 383128361356546490239397490598372667734872344482414596, 383128361334245404758499946518373484932724764979691566,
  670475569723401171369384425256792384331631055356297262, 772247326064958007445071690219026533591934884177444872, 766258092468058857930133211402262381277257639848574979, 393091095466836109849352265037286355649880666221826015235,
  383128361222742019048213751749158356944072766699339877, 4405930526064277546340560373230867328302458219589206062, 4405930526064277205964732108838776967614284266004090883, 4537923530880993988608
]

private theorem localCoverage533 :
    indexedCliqueCoverage localPlan533 localIndex533 17902376927751 34977137786879 localTags533 = true := by decide +kernel

theorem localCovered533 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902376927751 x) (upper : packedSubset x 34977137786879)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan533 localIndex533 localIndexSound533
    localCoverage533 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows533 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8
end
