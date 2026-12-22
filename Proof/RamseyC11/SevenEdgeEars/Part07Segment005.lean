module
import all RamseyC11.TriangleSevenEarLifts
import Lean
import all RamseyC11.SevenEdgeEars.Part04
import all RamseyC11.SevenEdgeEars.Part05
import all RamseyC11.SevenEdgeEars.Part06
import all RamseyC11.SevenEdgeEars.Part01
import all RamseyC11.SevenEdgeEars.Part02
import all RamseyC11.SevenEdgeEars.Part03

import all RamseyC11.SevenEdgeEars.Part07Segment004


section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def group55_sharedEarTable : Array Nat := #[
  15446009154, 15443060034, 15476483394, 15441831234, 15439587234, 15443056194, 15446009153, 15443060033, 15476483393,
  15441831233, 15443056193, 15693355074, 15693355073, 9757566817, 9757555297, 15389468513, 15389456993, 15695701314,
  15439587233, 15194350914, 15194350913, 10899383617, 14049323154, 14049507474, 14049376914, 14049388434, 14051604114,
  14051419794, 15693334674, 14103831954, 14100882834, 11151041857, 11148092737, 11181516097, 11146863937, 11144619937,
  11148088897, 14300981394, 14301165714, 14623982994, 14671168914, 14584096914, 14052534114, 14052522594, 15389468514,
  15389456994, 14052534113, 14052522593, 11094501217, 11094489697, 14938359954, 14049323393, 9754356097
]

private def localKeys48 : List Nat := [4433615276695, 4433615800983, 4433682385559, 4437910243991, 4437977352855, 4442205211287, 4450795145879, 4450795670167]

private def localRows48 : List SemanticReceipt := [(ofCompact SevenBitmap.row6 SevenBitmap.bank6 SevenBitmap.checked6), (ofCompact SevenBitmap.row1273 SevenBitmap.bank1273 SevenBitmap.checked1273), (ofCompact SevenBitmap.row330 SevenBitmap.bank330 SevenBitmap.checked330), (ofCompact SevenBitmap.row817 SevenBitmap.bank817 SevenBitmap.checked817), (ofCompact SevenBitmap.row865 SevenBitmap.bank865 SevenBitmap.checked865), (ofCompact SevenBitmap.row1033 SevenBitmap.bank1033 SevenBitmap.checked1033), (ofCompact SevenBitmap.row1123 SevenBitmap.bank1123 SevenBitmap.checked1123), (ofCompact SevenBitmap.row1155 SevenBitmap.bank1155 SevenBitmap.checked1155)]

private theorem alignedRows48 :
    localRows48.map SemanticReceipt.core = localKeys48.map (fun c => c % 2^36) := by rfl

private def localPlan48 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide),
  batch0[22]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide), batch0[49]'(by decide), batch0[62]'(by decide), batch1[4]'(by decide),
  batch1[14]'(by decide), batch1[36]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch1[55]'(by decide),
  batch1[61]'(by decide), batch2[0]'(by decide), batch2[3]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide), batch2[10]'(by decide),
  batch2[12]'(by decide), batch2[28]'(by decide), batch2[45]'(by decide), batch3[55]'(by decide), batch4[12]'(by decide), batch5[59]'(by decide),
  batch5[63]'(by decide), batch6[63]'(by decide), batch7[13]'(by decide), batch7[19]'(by decide), batch7[49]'(by decide), batch7[51]'(by decide),
  batch8[12]'(by decide), batch10[52]'(by decide), batch10[57]'(by decide), batch11[19]'(by decide), batch12[54]'(by decide), batch12[60]'(by decide),
  batch13[35]'(by decide), batch14[21]'(by decide), batch15[7]'(by decide), batch15[46]'(by decide), batch15[59]'(by decide), batch16[55]'(by decide),
  batch17[26]'(by decide), batch17[38]'(by decide), batch18[6]'(by decide), batch25[22]'(by decide), batch26[7]'(by decide), batch27[47]'(by decide),
  batch35[40]'(by decide), batch37[19]'(by decide), batch37[55]'(by decide), batch51[45]'(by decide), batch52[8]'(by decide), batch53[51]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys48.contains
  exactCore := true

private def localIndex48 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615536791, 3, [3, 4, 5, 7, 9], 33⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648830999, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩,
  ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615276727, 3, [3, 4, 8, 9], 16⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩, ⟨4433649091223, 3, [3, 5, 6, 7], 31⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682383543, 3, [0, 3, 8, 9], 19⟩, ⟨4433682385551, 3, [3, 4, 6, 8], 27⟩,
  ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762760343, 3, [0, 6, 7], 26⟩, ⟨4435763020439, 2, [2, 3, 4, 5, 7], 25⟩, ⟨4437910504087, 3, [3, 5, 7], 31⟩, ⟨4437910768151, 3, [3, 5, 6, 7], 35⟩,
  ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩, ⟨4442272318103, 3, [3, 4, 7, 9], 19⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩,
  ⟨4455090111127, 2, [0, 3, 5, 7, 9], 21⟩, ⟨4459385078423, 2, [3, 4, 5, 7, 9], 21⟩, ⟨4571054230167, 3, [3, 4, 7, 9], 18⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433648831127, 3, [3, 5, 8, 9], 27⟩, ⟨4433715939991, 3, [3, 5, 6, 8], 27⟩,
  ⟨4437910244007, 3, [3, 7, 8, 9], 31⟩, ⟨4442205211319, 2, [3, 4, 7, 8, 9], 22⟩, ⟨4442205473415, 2, [2, 3, 4, 5, 7], 24⟩, ⟨4437977352871, 3, [3, 6, 7, 8], 31⟩, ⟨4442272320183, 2, [3, 4, 6, 7, 8], 25⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound48 : checkSeedIndex localPlan48 localIndex48 = true :=
  index_of_summary_map localPlan48 (by decide +kernel)

private def localTags48 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394713451435828701054448924112543724611502980617331671073, 3454101369022304886706113986287860393378198176469681200, 394619169988131038242808542678606614001284667315692372005,
  4118641688536249953008549040915959536607805752903536642, 397012178760973529577923542856573297845260120741142003756, 4501769958324537076477600872235381652551101162167799808, 396634988573473667906366737750351510041266586678794915865,
  4118641688536249953008549040915959535464155373025300518, 3262608116968728371196082259871770826832849586510299180, 3256601346287426919261694169298513220928011732341030948, 102774549030975277248229369577420846487526009393098588196,
  3160818821779622329218745825212421141114639263546937368, 395964583156679066383885390108056093928121887305274490914, 3639730985919905678927973802494165374348972149926924341, 392420628758560883180035376581882848968763605651699531815,
  394713451435828701054448924112543724611502980617597882386, 395485669531081763846010171422809223278850149049259066416, 392324853542186717500426236542336323760126583379261067294, 2490341791984624578650046506602005107762882128824893476,
  396156102715405310737361394747059910577284649995984699423, 2969248110027757063383897408405695718298007093895630887, 394523389084842804692586162668006128772880100295375388704, 3256601346265126174249764482514277605211056657932554242,
  3543948553069548463693038371263295713846931211880366116, 397209728477061065461471691525686744708985186101349515302, 2490341791983227017628437837893517658781885498262294557, 3448164658741252223614361944081249434171633842371166239,
  1251144875123343658415867468375111113397429859230158851, 393857344698547694366075828958432134794896263533647036434, 395294106126949590343183856623952083674988948276952895502, 2969248110027757063383897408405693855169537183872126984,
  392606253990397082400743476258680741428417372270056505376, 92166037602680150463649016238705861087127527100416
]

private theorem localCoverage48 :
    indexedCliqueCoverage localPlan48 localIndex48 4433615276679 35183551867583 localTags48 = true := by decide +kernel

theorem localCovered48 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615276679 x) (upper : packedSubset x 35183551867583)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan48 localIndex48 localIndexSound48
    localCoverage48 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows48 kept (equal rfl ▸ correct) noClique absent

private def localKeys49 : List Nat := [4433615276951, 4433615801239]

private def localRows49 : List SemanticReceipt := [(ofCompact SevenBitmap.row8 SevenBitmap.bank8 SevenBitmap.checked8), (ofCompact SevenBitmap.row1275 SevenBitmap.bank1275 SevenBitmap.checked1275)]

private theorem alignedRows49 :
    localRows49.map SemanticReceipt.core = localKeys49.map (fun c => c % 2^36) := by rfl

private def localPlan49 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide),
  batch0[27]'(by decide), batch0[41]'(by decide), batch0[58]'(by decide), batch0[62]'(by decide), batch1[4]'(by decide), batch1[32]'(by decide),
  batch1[36]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch2[0]'(by decide), batch2[4]'(by decide),
  batch2[12]'(by decide), batch2[13]'(by decide), batch2[28]'(by decide), batch3[57]'(by decide), batch5[61]'(by decide), batch6[63]'(by decide),
  batch7[13]'(by decide), batch7[19]'(by decide), batch7[51]'(by decide), batch8[12]'(by decide), batch10[55]'(by decide), batch12[36]'(by decide),
  batch12[54]'(by decide), batch12[60]'(by decide), batch13[33]'(by decide), batch14[21]'(by decide), batch15[44]'(by decide), batch15[63]'(by decide),
  batch16[55]'(by decide), batch17[27]'(by decide), batch17[39]'(by decide), batch25[23]'(by decide), batch36[8]'(by decide), batch44[2]'(by decide),
  batch47[15]'(by decide), batch52[54]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys49.contains
  exactCore := true

private def localIndex49 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682383639, 3, [0, 3, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209367, 3, [0, 3, 8, 9], 19⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩,
  ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615537047, 3, [3, 5, 7, 8], 25⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433649091223, 3, [3, 5, 6, 7], 31⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682385551, 3, [3, 4, 6, 8], 27⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4437910244119, 3, [3, 7, 8, 9], 31⟩,
  ⟨4437910504087, 3, [3, 5, 7], 31⟩, ⟨4437910768151, 3, [3, 5, 6, 7], 35⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795144087, 3, [0, 3, 7, 8], 23⟩,
  ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4433648831255, 3, [0, 3, 8, 9], 23⟩, ⟨4437977352983, 3, [3, 6, 7, 8], 31⟩, ⟨4571054228375, 3, [0, 3, 5, 8], 26⟩,
  ⟨4433715940247, 3, [3, 5, 6, 8], 35⟩, ⟨4450795670295, 3, [0, 3, 7, 8], 25⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound49 : checkSeedIndex localPlan49 localIndex49 = true :=
  index_of_summary_map localPlan49 (by decide +kernel)

private def localTags49 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394234546579308110786211940666559252991622124641649295393, 3639730985919905700206328316986271479514182878971888688, 392324887156724376111193680225924468596671524812630982695,
  393085163231511788982308487542568961394431876740925231141, 393085164693035727398697495745649937707133870440672464940, 3160818821779622329166822460472962109491041175660662803, 395006758828599211793116210696936335029639690035937935394,
  3639730985919905678927973802494165374348972149926400042, 392420690141495846606766757001655796171692853064110702631, 2394559359067362745811798399361821294008387962597806121, 2490341791984621856349572684985766822799985002460151834,
  7471070772730635972421797057479362099649378917382357023, 3256601254607680139049144342970379946981235082668605444, 395485635916610994518960154677274119095336645408342605860, 2394559359065967566777465234525005977013728366445596682,
  3256601345975220910132266383559582713669871388350939162, 392899540922568391449843473009763279050758323967627558948, 3160818821779622307883271846162057882137265992821379077, 393569997490738356634624732326764454612513772178875088930,
  114088562162643689044328192360240492199481430380577
]

private theorem localCoverage49 :
    indexedCliqueCoverage localPlan49 localIndex49 4433615276935 35183551867839 localTags49 = true := by decide +kernel

theorem localCovered49 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615276935 x) (upper : packedSubset x 35183551867839)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan49 localIndex49 localIndexSound49
    localCoverage49 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows49 kept (equal rfl ▸ correct) noClique absent

private def localKeys50 : List Nat := []

private def localRows50 : List SemanticReceipt := []

private theorem alignedRows50 :
    localRows50.map SemanticReceipt.core = localKeys50.map (fun c => c % 2^36) := by rfl

private def localPlan50 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[4]'(by decide), batch0[5]'(by decide), batch0[27]'(by decide),
  batch0[49]'(by decide), batch1[6]'(by decide), batch1[14]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide), batch1[50]'(by decide),
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[13]'(by decide), batch2[14]'(by decide), batch2[15]'(by decide),
  batch2[42]'(by decide), batch2[43]'(by decide), batch2[44]'(by decide), batch2[47]'(by decide), batch2[55]'(by decide), batch2[58]'(by decide),
  batch3[56]'(by decide), batch3[59]'(by decide), batch4[12]'(by decide), batch4[13]'(by decide), batch5[60]'(by decide), batch5[62]'(by decide),
  batch6[61]'(by decide), batch6[62]'(by decide), batch7[19]'(by decide), batch7[50]'(by decide), batch8[12]'(by decide), batch10[53]'(by decide),
  batch12[33]'(by decide), batch12[34]'(by decide), batch12[60]'(by decide), batch13[33]'(by decide), batch13[35]'(by decide), batch14[16]'(by decide),
  batch14[20]'(by decide), batch15[44]'(by decide), batch15[45]'(by decide), batch15[46]'(by decide), batch15[60]'(by decide), batch16[1]'(by decide),
  batch17[47]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch18[4]'(by decide), batch19[24]'(by decide), batch19[25]'(by decide),
  batch25[21]'(by decide), batch26[55]'(by decide), batch26[56]'(by decide), batch26[57]'(by decide), batch26[58]'(by decide), batch26[62]'(by decide),
  batch27[45]'(by decide), batch34[26]'(by decide), batch36[6]'(by decide), batch37[17]'(by decide), batch37[18]'(by decide), batch38[37]'(by decide),
  batch43[59]'(by decide), batch47[12]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys50.contains
  exactCore := true

private def localIndex50 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615274583, 3, [3, 4, 5, 9], 15⟩, ⟨4433615276623, 3, [3, 4, 8, 9], 17⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433648830999, 3, [0, 3, 8, 9], 21⟩, ⟨4435762760207, 3, [1, 4, 7], 25⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334753295, 3, [3, 4, 8], 21⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩,
  ⟨4433615276639, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276655, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276663, 3, [3, 4, 8, 9], 24⟩, ⟨4433615276879, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615284815, 3, [1, 3, 4, 8], 25⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615800919, 3, [3, 7, 8, 9], 25⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682383447, 3, [3, 4, 5, 6], 23⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩,
  ⟨4437910241879, 3, [3, 7, 8, 9], 27⟩, ⟨4437910243919, 3, [3, 7, 8, 9], 21⟩, ⟨4437910768151, 3, [3, 5, 6, 7], 35⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩,
  ⟨4442205211215, 3, [3, 4, 7, 8], 23⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500178447, 3, [3, 6, 7], 24⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450795145807, 3, [3, 4, 7, 8], 33⟩,
  ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4571054228055, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4433615284847, 3, [1, 3, 4, 8], 35⟩, ⟨4433615285071, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩, ⟨4433682385503, 3, [3, 4, 6, 8], 27⟩, ⟨4433682385519, 3, [3, 4, 6, 8], 27⟩, ⟨4433682385527, 3, [3, 4, 6, 8], 27⟩, ⟨4433682385743, 3, [3, 4, 6, 8], 27⟩, ⟨4433682393679, 3, [3, 4, 6, 8], 29⟩,
  ⟨4433715937879, 3, [3, 5, 6, 8], 27⟩, ⟨4435762760263, 3, [3, 6, 7], 28⟩, ⟨4437977350743, 3, [3, 6, 7, 8], 31⟩, ⟨4442205211215, 3, [3, 4, 6, 7], 33⟩, ⟨4442205211255, 3, [3, 4, 7, 8], 31⟩, ⟨4442272318039, 3, [3, 6, 7, 8], 31⟩,
  ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4433715939927, 3, [3, 5, 6, 8], 35⟩
]

private theorem localIndexSound50 : checkSeedIndex localPlan50 localIndex50 = true :=
  index_of_summary_map localPlan50 (by decide +kernel)

private def localTags50 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 393948703256505179231135578200569441308752160809918988320, 3256601346265126174177072326494790018411629855352360962, 398263360082915589107135286516186107961960318199673389092,
  3448164749572172785045951085429330759017752659567972387, 3065036388862362857053069460243364431660463942105305118, 395006758829045229419340888614775759824780716191267291169, 3256601254607680139049144342970379946981235082938159128,
  396635055801479937689347493978067174295527304208028270628, 1819864762097626364566892920588486169567569231004373027, 392702039346295316767718900785781384098527174359334322200, 396826623590918462340532171130523592822693546333708292110,
  392702040807819255184107908988862284796881295691561242668, 395862808476283335365017743043374297379234739440560508944, 2298771080232758313194535052703873867301879021906759692, 1724076574898176749941069309460305245482152594803130393,
  396826620667513774265152783501642359191721821113140379667, 395102538339338344571548298051276135227061394950643060799, 3065036388862362857052744223633632370134438434920009733, 392324871080206365471261581966150981848279139572737245217,
  383128271127732458985339027195014911130053831757205550, 3256601254607680139049144342970379946981235082668605486, 392516428661435915590932293784115707997172183367109902372, 3448164658741253244388772526669349453273059198464364545,
  398550675228296834321209590005833534084890669263251050532, 3262554041408150849807905323152766423632875103832969278, 2969248110027757084698604418403215606194306045269901348, 395389885637287287249255276352717335108524846975524339744,
  3160818821779622307883271846162057882137283658023178268, 396730769544153365073363843663705551823513051773825974306, 478910794363010304152451016877246102161893091249950763, 394330311473871207345071530289627003267510386494719262733,
  397880230352362988506779423693323792973341021722647662658, 2394559359065967566777140790334793433424052941571821599, 3256601346644254495328410204319363852748473940102283290, 392803790642977071813955353215469477430466417703146094628,
  330982363160
]

private theorem localCoverage50 :
    indexedCliqueCoverage localPlan50 localIndex50 4433615276615 35183551867775 localTags50 = true := by decide +kernel

theorem localCovered50 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615276615 x) (upper : packedSubset x 35183551867775)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan50 localIndex50 localIndexSound50
    localCoverage50 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows50 kept (equal rfl ▸ correct) noClique absent

private def localKeys51 : List Nat := []

private def localRows51 : List SemanticReceipt := []

private theorem alignedRows51 :
    localRows51.map SemanticReceipt.core = localKeys51.map (fun c => c % 2^36) := by rfl

private def localPlan51 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[4]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide),
  batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[36]'(by decide), batch1[42]'(by decide),
  batch1[48]'(by decide), batch1[49]'(by decide), batch2[12]'(by decide), batch2[44]'(by decide), batch2[55]'(by decide), batch3[55]'(by decide),
  batch3[56]'(by decide), batch4[12]'(by decide), batch4[13]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch6[61]'(by decide),
  batch6[62]'(by decide), batch7[19]'(by decide), batch7[50]'(by decide), batch7[51]'(by decide), batch8[12]'(by decide), batch10[52]'(by decide),
  batch10[53]'(by decide), batch12[33]'(by decide), batch12[60]'(by decide), batch13[35]'(by decide), batch14[16]'(by decide), batch14[21]'(by decide),
  batch15[46]'(by decide), batch15[59]'(by decide), batch15[60]'(by decide), batch18[4]'(by decide), batch25[21]'(by decide), batch26[57]'(by decide),
  batch36[6]'(by decide), batch37[18]'(by decide), batch38[37]'(by decide), batch47[12]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys51.contains
  exactCore := true

private def localIndex51 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615274583, 3, [3, 4, 5, 9], 15⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨4433615276663, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615800919, 3, [3, 7, 8, 9], 25⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩,
  ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682383447, 3, [3, 4, 5, 6], 23⟩, ⟨4433682385551, 3, [3, 4, 6, 8], 27⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910241879, 3, [3, 7, 8, 9], 27⟩, ⟨4437910768151, 3, [3, 5, 6, 7], 35⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩,
  ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4571054228055, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩, ⟨4433682385527, 3, [3, 4, 6, 8], 27⟩,
  ⟨4437977350743, 3, [3, 6, 7, 8], 31⟩, ⟨4442205211255, 3, [3, 4, 7, 8], 31⟩, ⟨4442272318039, 3, [3, 6, 7, 8], 31⟩, ⟨4433715939927, 3, [3, 5, 6, 8], 35⟩
]

private theorem localIndexSound51 : checkSeedIndex localPlan51 localIndex51 = true :=
  index_of_summary_map localPlan51 (by decide +kernel)

private def localTags51 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 102683191934184918876392523241048728255771280983516577824, 395964521774032631076964423788728996903986967012344464433, 3256601254607680160337886857995379634739061917449584673,
  394521873416479443452366323668020867566718180921881006106, 2304761867390151839355228739199996694961927861989806080, 395389850561314880612507678287742212872399903186115756057, 2490341791983227017628437842858651817186588063010918430,
  3448164658741252223733783504191457351233809311336497183, 393953149144888746728889703613502456938131003632988983311, 3160818821779622307883271846162057882137265992552943632, 393378454547673706574266406219417444809262733967153692706,
  2298771080231360433231222015219213298975620049790373923, 3166809607890268502218557516222777485506253411621404697, 393091127710392257513267321110069928721328341463190470690, 1309739957470561177607
]

private theorem localCoverage51 :
    indexedCliqueCoverage localPlan51 localIndex51 4433615276743 35183551867903 localTags51 = true := by decide +kernel

theorem localCovered51 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615276743 x) (upper : packedSubset x 35183551867903)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan51 localIndex51 localIndexSound51
    localCoverage51 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows51 kept (equal rfl ▸ correct) noClique absent

private def localKeys52 : List Nat := []

private def localRows52 : List SemanticReceipt := []

private theorem alignedRows52 :
    localRows52.map SemanticReceipt.core = localKeys52.map (fun c => c % 2^36) := by rfl

private def localPlan52 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group55_sharedEarTable
  accepted := localKeys52.contains
  exactCore := true

private def localIndex52 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound52 : checkSeedIndex localPlan52 localIndex52 = true :=
  index_of_summary_map localPlan52 (by decide +kernel)

private def localTags52 : Array Nat :=
  #[
  46
]

private theorem localCoverage52 :
    indexedCliqueCoverage localPlan52 localIndex52 4433615280647 35183551871527 localTags52 = true := by decide +kernel

theorem localCovered52 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615280647 x) (upper : packedSubset x 35183551871527)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan52 localIndex52 localIndexSound52
    localCoverage52 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows52 kept (equal rfl ▸ correct) noClique absent

private def localKeys53 : List Nat := [4433615280663, 4433632057879, 4433682389527, 4433699166743, 4437910247959, 4437927025175, 4437977356823, 4437994134039, 4442205215255, 4442272324119]

private def localRows53 : List SemanticReceipt := [(ofCompact SevenBitmap.row250 SevenBitmap.bank250 SevenBitmap.checked250), (ofCompact SevenBitmap.row240 SevenBitmap.bank240 SevenBitmap.checked240), (ofCompact SevenBitmap.row339 SevenBitmap.bank339 SevenBitmap.checked339), (ofCompact SevenBitmap.row391 SevenBitmap.bank391 SevenBitmap.checked391), (ofCompact SevenBitmap.row825 SevenBitmap.bank825 SevenBitmap.checked825), (ofCompact SevenBitmap.row848 SevenBitmap.bank848 SevenBitmap.checked848), (ofCompact SevenBitmap.row874 SevenBitmap.bank874 SevenBitmap.checked874), (ofCompact SevenBitmap.row893 SevenBitmap.bank893 SevenBitmap.checked893), (ofCompact SevenBitmap.row1038 SevenBitmap.bank1038 SevenBitmap.checked1038), (ofCompact SevenBitmap.row1066 SevenBitmap.bank1066 SevenBitmap.checked1066)]

private theorem alignedRows53 :
    localRows53.map SemanticReceipt.core = localKeys53.map (fun c => c % 2^36) := by rfl

private def localPlan53 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[49]'(by decide), batch0[62]'(by decide),
  batch1[23]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[58]'(by decide), batch2[15]'(by decide), batch2[31]'(by decide),
  batch3[1]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide), batch4[35]'(by decide), batch6[26]'(by decide), batch6[35]'(by decide),
  batch7[19]'(by decide), batch7[55]'(by decide), batch10[63]'(by decide), batch11[3]'(by decide), batch11[21]'(by decide), batch11[43]'(by decide),
  batch11[51]'(by decide), batch11[59]'(by decide), batch13[35]'(by decide), batch14[29]'(by decide), batch14[62]'(by decide), batch15[46]'(by decide),
  batch16[8]'(by decide), batch16[13]'(by decide), batch16[58]'(by decide), batch17[28]'(by decide), batch17[35]'(by decide), batch24[44]'(by decide),
  batch25[31]'(by decide), batch26[50]'(by decide), batch37[58]'(by decide), batch38[28]'(by decide), batch41[4]'(by decide), batch41[48]'(by decide),
  batch43[33]'(by decide), batch43[36]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys53.contains
  exactCore := true

private def localIndex53 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433648830999, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩,
  ⟨4433615288855, 3, [0, 3, 4, 9], 16⟩, ⟨4433615804951, 3, [3, 5, 7, 8], 27⟩, ⟨4433615809047, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433632578055, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682393623, 3, [0, 3, 4, 9], 19⟩, ⟨4435762764311, 3, [0, 4, 7], 25⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435763024407, 3, [4, 7, 8], 26⟩, ⟨4435779537431, 2, [0, 4, 6, 7, 8], 25⟩,
  ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829869079, 3, [0, 4, 6, 7], 30⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442205221399, 3, [0, 3, 4, 9], 19⟩, ⟨4442221988375, 3, [4, 6, 7, 8], 31⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩,
  ⟨4450795149847, 3, [3, 4, 7, 9], 16⟩, ⟨4450795155991, 2, [0, 4, 7, 8, 9], 21⟩, ⟨4450862254615, 3, [3, 4, 7, 9], 22⟩, ⟨4455090113047, 3, [2, 3, 7, 9], 27⟩, ⟨4455157219863, 3, [0, 6, 7, 8], 28⟩, ⟨4433632066071, 3, [0, 4, 6, 8], 35⟩,
  ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433665612311, 3, [3, 4, 6, 8], 33⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩, ⟨4442238769687, 3, [3, 4, 6, 8], 25⟩, ⟨4450795418135, 3, [4, 7, 8], 26⟩, ⟨4450862262807, 2, [0, 3, 4, 6, 7], 23⟩,
  ⟨4459385084439, 3, [3, 4, 7, 9], 22⟩, ⟨4459385088535, 2, [0, 3, 4, 6, 7], 23⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound53 : checkSeedIndex localPlan53 localIndex53 = true :=
  index_of_summary_map localPlan53 (by decide +kernel)

private def localTags53 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516421353927728936459241457476099926642318499453009958, 393278236457978472975964128201012645434280485651049156609, 4118641688536249953008549040915959536607805697068961794,
  396341711961844699119003362980916551055457028325392711724, 4501769958324537076477600872235381652551101162167799808, 395102493032273267870030430504568377426646467955364204555, 4118641688536249953008549040915959535464155373025300500,
  395383902248803518582529396088947607815695316374027960364, 393372517837571048303385370463787204075836583885421023232, 3543948553069548466268739675543339967524144854990914608, 396635003120004805243297299092942555857617679890321440806,
  3448164658739854662753715037602881971720588018382868481, 3543948553069548463693038371247579327701833341646934020, 3160818821779622307883596369676014893139755815320227844, 102683203626287221525272669174943270649197401016988074018,
  3543948553069548484940239733420837534755208803641852977, 396635003120004805243297299092942555857617679890321440806, 3543948553069548463693038371246370438766699626277441537, 396635003120004805243297299092942555857617679890321440806,
  3831295851576018959288342646390504240495055310680559617, 392324858018259886839130981649394022555550269705762308137, 2394559359067361044363616602510022362450648390946263047, 395964521773341307996901081532815856986497155619778134042,
  2496298963957635841280494887464492991569996328315519009, 392803784796859019784954412157928580635711384776947531807, 3448164658739854662753715032651046163324459491781447696, 392324858017256338673055326011341210092059613997019037733,
  393186875067961543783335917696592872133233226153642098724, 3735513418747962489246745536482261420728042433211469824, 3831295851576018959288342651351935287685222334058008595, 393665829615337094575085077111953632898932347111549308947,
  396156083715949544083104442930127557049941305478327304211, 325632719112819783723762037035046
]

private theorem localCoverage53 :
    indexedCliqueCoverage localPlan53 localIndex53 4433615280663 35183551871511 localTags53 = true := by decide +kernel

theorem localCovered53 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615280663 x) (upper : packedSubset x 35183551871511)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan53 localIndex53 localIndexSound53
    localCoverage53 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows53 kept (equal rfl ▸ correct) noClique absent

private def localKeys54 : List Nat := [4433615280695, 4433632057911, 4433682389559, 4433699166775, 4437910247991, 4437927025207, 4437977356855, 4437994134071]

private def localRows54 : List SemanticReceipt := [(ofCompact SevenBitmap.row253 SevenBitmap.bank253 SevenBitmap.checked253), (ofCompact SevenBitmap.row243 SevenBitmap.bank243 SevenBitmap.checked243), (ofCompact SevenBitmap.row342 SevenBitmap.bank342 SevenBitmap.checked342), (ofCompact SevenBitmap.row394 SevenBitmap.bank394 SevenBitmap.checked394), (ofCompact SevenBitmap.row828 SevenBitmap.bank828 SevenBitmap.checked828), (ofCompact SevenBitmap.row851 SevenBitmap.bank851 SevenBitmap.checked851), (ofCompact SevenBitmap.row877 SevenBitmap.bank877 SevenBitmap.checked877), (ofCompact SevenBitmap.row896 SevenBitmap.bank896 SevenBitmap.checked896)]

private theorem alignedRows54 :
    localRows54.map SemanticReceipt.core = localKeys54.map (fun c => c % 2^36) := by rfl

private def localPlan54 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch4[12]'(by decide), batch6[26]'(by decide),
  batch7[1]'(by decide), batch11[43]'(by decide), batch11[51]'(by decide), batch11[59]'(by decide), batch13[35]'(by decide), batch14[19]'(by decide),
  batch14[62]'(by decide), batch15[46]'(by decide), batch16[0]'(by decide), batch16[54]'(by decide), batch26[48]'(by decide), batch34[30]'(by decide),
  batch37[53]'(by decide), batch38[22]'(by decide), batch43[29]'(by decide), batch47[14]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys54.contains
  exactCore := true

private def localIndex54 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩, ⟨4435779537431, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829869079, 3, [0, 4, 6, 7], 30⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442205211191, 3, [4, 7, 8, 9], 19⟩,
  ⟨4442221988375, 3, [4, 6, 7, 8], 31⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450795145783, 3, [4, 7, 8, 9], 28⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4433665608247, 3, [3, 4, 6, 8], 33⟩, ⟨4435762764311, 3, [0, 4, 7, 8], 32⟩,
  ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442238765623, 3, [4, 6, 7, 8], 31⟩, ⟨4459385080375, 3, [3, 4, 6, 7], 33⟩, ⟨4433715939895, 3, [3, 4, 6, 8], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound54 : checkSeedIndex localPlan54 localIndex54 = true :=
  index_of_summary_map localPlan54 (by decide +kernel)

private def localTags54 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516418430924454274643020456389364838819218194929483814, 393947191973248851465135057750252951251815860118416199681, 3831295851576018959288342646390504203599596868488728604,
  392324855094253072858580644950984301231196178645990965289, 3639730985919905678927973802494240878023715986974441508, 392420666757246641860334758639773327871530341425146757159, 395006723752625437880493886577418372232605318511180386311,
  3927078284404075429324747538668223778752257371513753629, 394336245261261895480433184735845361059490054247912570923, 394719377915332080658023896679228195308369537231047561235, 3639730985919905678927973802494165374348989754996822032,
  392420666757246641860334758639773327871530341425146757159, 3927078284404075429324747538668223778751412968057999367, 392803749720394971483114664213889196290315507686829719595, 3927078284404075429324747538668223777602414632609058834,
  392803749720396006622074837708695051875871315125728968747, 4501769958324537076477600872235381652551101162167799826, 394432045232332598866080164437401410688217327228020592649, 392324849157681805507717481931281825611277524411463438346,
  392324849157683187755803794127039299941333970625218412580, 392899530691609530259092955497433150034751502345947254803, 7452411201518117376966702141464
]

private theorem localCoverage54 :
    indexedCliqueCoverage localPlan54 localIndex54 4433615280695 35183551871543 localTags54 = true := by decide +kernel

theorem localCovered54 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615280695 x) (upper : packedSubset x 35183551871543)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan54 localIndex54 localIndexSound54
    localCoverage54 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows54 kept (equal rfl ▸ correct) noClique absent

private def localKeys55 : List Nat := [4433615280655, 4433632057871, 4433682389519, 4433699166735, 4437910247951, 4437927025167, 4437977356815, 4437994134031, 4442205215247, 4442272324111]

private def localRows55 : List SemanticReceipt := [(ofCompact SevenBitmap.row249 SevenBitmap.bank249 SevenBitmap.checked249), (ofCompact SevenBitmap.row239 SevenBitmap.bank239 SevenBitmap.checked239), (ofCompact SevenBitmap.row338 SevenBitmap.bank338 SevenBitmap.checked338), (ofCompact SevenBitmap.row390 SevenBitmap.bank390 SevenBitmap.checked390), (ofCompact SevenBitmap.row824 SevenBitmap.bank824 SevenBitmap.checked824), (ofCompact SevenBitmap.row847 SevenBitmap.bank847 SevenBitmap.checked847), (ofCompact SevenBitmap.row873 SevenBitmap.bank873 SevenBitmap.checked873), (ofCompact SevenBitmap.row892 SevenBitmap.bank892 SevenBitmap.checked892), (ofCompact SevenBitmap.row1037 SevenBitmap.bank1037 SevenBitmap.checked1037), (ofCompact SevenBitmap.row1065 SevenBitmap.bank1065 SevenBitmap.checked1065)]

private theorem alignedRows55 :
    localRows55.map SemanticReceipt.core = localKeys55.map (fun c => c % 2^36) := by rfl

private def localPlan55 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[11]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch1[6]'(by decide), batch1[44]'(by decide),
  batch1[50]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[14]'(by decide), batch4[0]'(by decide),
  batch6[5]'(by decide), batch6[26]'(by decide), batch8[7]'(by decide), batch8[36]'(by decide), batch12[37]'(by decide), batch13[34]'(by decide),
  batch14[28]'(by decide), batch14[61]'(by decide), batch15[2]'(by decide), batch15[45]'(by decide), batch16[11]'(by decide), batch16[50]'(by decide),
  batch16[52]'(by decide), batch16[57]'(by decide), batch17[40]'(by decide), batch17[51]'(by decide), batch18[47]'(by decide), batch25[32]'(by decide),
  batch26[47]'(by decide), batch34[27]'(by decide), batch37[56]'(by decide), batch40[15]'(by decide), batch40[33]'(by decide), batch51[46]'(by decide),
  batch53[53]'(by decide), batch55[44]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys55.contains
  exactCore := true

private def localIndex55 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615284751, 3, [1, 3, 4, 9], 27⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4435762760207, 3, [1, 4, 7], 25⟩, ⟨4450795145743, 3, [4, 7, 8, 9], 21⟩,
  ⟨4502334753295, 3, [3, 4, 8], 21⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨4433615546895, 3, [4, 7, 8], 30⟩,
  ⟨4433632061967, 3, [1, 4, 6, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433715939855, 3, [4, 5, 6, 8], 27⟩, ⟨4437910249999, 3, [1, 7], 25⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩,
  ⟨4442205219343, 3, [1, 3, 4, 6], 31⟩, ⟨4442221988367, 3, [4, 6, 7, 8], 39⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4446500178447, 3, [3, 6, 7], 24⟩, ⟨4450795153935, 3, [4, 6, 7], 23⟩, ⟨4450811922951, 3, [3, 4], 25⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩, ⟨4459385080335, 3, [4, 5, 6, 7], 24⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨22025801320975, 3, [6, 7, 9], 19⟩, ⟨4433648839183, 2, [1, 3, 4, 6, 8], 28⟩,
  ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205473295, 3, [4, 7, 8], 30⟩, ⟨4446500180495, 3, [3, 4, 6, 7], 31⟩, ⟨4450795145743, 3, [3, 4, 7, 9], 31⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩,
  ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound55 : checkSeedIndex localPlan55 localIndex55 = true :=
  index_of_summary_map localPlan55 (by decide +kernel)

private def localTags55 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 393186888153190361824964672592929447354044070062650228774, 3831295851576018959288342651335010417299016235396567048, 394910941319620359058095483492553690848592709971073499177,
  4501769958324537076477600872235381652551101162167799834, 394336284722406832120568770970357819820057436625718087708, 4118641688536249953008549040915959535464155373025300484, 3262575964534823128340152184955310443930258861106069548,
  103349243627876711791126850804135815883899099584030638116, 3735513418747962489246745541425634581205070106985762826, 392995323355664056506174609614871327753704644819206864936, 394910935382892992956197192539597972359788774665724956699,
  3448164658739854662753715032651121556323805534937681944, 393278245159017014969200782753623694463076100983717494821, 3735513418747962489246745541418380952506035532336730121, 392995323355664056506174609614871327753704644819206864936,
  3735513418747962489246745536482261420730857238811840539, 392995323355664056506174609614871327753704644819206864936, 4118641688536249953008549040915959535464172909644681243, 394144716933637325401710783138169279044483366320430055468,
  3448164658739854662753715032651046163324477015248998431, 3454140829565130572759747481020076293099794802730012673, 392414692047788846272123596505689192144091413173241581569, 2394559359065967587987998614704120261487792455398461467,
  395294078358574579126555918362821766251606844269429456922, 395102538338870014290040068499704278799445607245699612703, 75595913231872966135820
]

private theorem localCoverage55 :
    indexedCliqueCoverage localPlan55 localIndex55 4433615280655 35183551871503 localTags55 = true := by decide +kernel

theorem localCovered55 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615280655 x) (upper : packedSubset x 35183551871503)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan55 localIndex55 localIndexSound55
    localCoverage55 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows55 kept (equal rfl ▸ correct) noClique absent

private def localKeys56 : List Nat := [4433615280687, 4433632057903, 4433682389551, 4433699166767, 4437910247983, 4437927025199, 4437977356847, 4437994134063]

private def localRows56 : List SemanticReceipt := [(ofCompact SevenBitmap.row252 SevenBitmap.bank252 SevenBitmap.checked252), (ofCompact SevenBitmap.row242 SevenBitmap.bank242 SevenBitmap.checked242), (ofCompact SevenBitmap.row341 SevenBitmap.bank341 SevenBitmap.checked341), (ofCompact SevenBitmap.row393 SevenBitmap.bank393 SevenBitmap.checked393), (ofCompact SevenBitmap.row827 SevenBitmap.bank827 SevenBitmap.checked827), (ofCompact SevenBitmap.row850 SevenBitmap.bank850 SevenBitmap.checked850), (ofCompact SevenBitmap.row876 SevenBitmap.bank876 SevenBitmap.checked876), (ofCompact SevenBitmap.row895 SevenBitmap.bank895 SevenBitmap.checked895)]

private theorem alignedRows56 :
    localRows56.map SemanticReceipt.core = localKeys56.map (fun c => c % 2^36) := by rfl

private def localPlan56 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[11]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide),
  batch2[8]'(by decide), batch2[14]'(by decide), batch4[0]'(by decide), batch6[5]'(by decide), batch6[26]'(by decide), batch8[7]'(by decide),
  batch13[34]'(by decide), batch14[18]'(by decide), batch14[28]'(by decide), batch14[61]'(by decide), batch15[2]'(by decide), batch16[50]'(by decide),
  batch16[51]'(by decide), batch16[52]'(by decide), batch16[57]'(by decide), batch17[40]'(by decide), batch17[47]'(by decide), batch18[47]'(by decide),
  batch25[32]'(by decide), batch26[47]'(by decide), batch34[27]'(by decide), batch37[54]'(by decide), batch40[15]'(by decide), batch40[33]'(by decide),
  batch47[13]'(by decide), batch51[37]'(by decide), batch51[46]'(by decide), batch52[43]'(by decide), batch53[53]'(by decide), batch55[44]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys56.contains
  exactCore := true

private def localIndex56 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615284751, 3, [1, 3, 4, 9], 27⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩,
  ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨4433615546895, 3, [4, 7, 8], 30⟩, ⟨4433632061967, 3, [1, 4, 6, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4442205211183, 3, [4, 7, 8, 9], 21⟩, ⟨4442205219343, 3, [1, 3, 4, 6], 31⟩, ⟨4442221988367, 3, [4, 6, 7, 8], 39⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450811922951, 3, [3, 4], 25⟩,
  ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩, ⟨4459385080335, 3, [4, 5, 6, 7], 24⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨22025801320975, 3, [6, 7, 9], 19⟩,
  ⟨4433648839183, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205473319, 3, [4, 7, 8], 26⟩, ⟨4446500180495, 3, [3, 4, 6, 7], 31⟩, ⟨4450795145743, 3, [3, 4, 7, 9], 31⟩,
  ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩, ⟨4437910252071, 3, [1, 3, 6, 7], 26⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4450795153935, 3, [3, 4, 7], 28⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound56 : checkSeedIndex localPlan56 localIndex56 = true :=
  index_of_summary_map localPlan56 (by decide +kernel)

private def localTags56 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392899540854773095671287766429991592095123845027797073958, 394432032078704976233341033169561589319043237126720458757, 4501769958324537076477600872235381652551101162167799829,
  395006744213915968115567341938623449917885543172487385111, 4118641688536249953008549040915959535464155373025300506, 3262568656915131726970232378132909477292100919220961324, 3543948553069548484898702546979832810589193431201153060,
  395581408051288401173414873727504633166456638491618377766, 3448164658739854662753715037604090879089518018663026723, 3160818821779622307883596845044989480665943267844952067, 103257906992131577817992067754342629188450664058997440546,
  3543948553069548484872740666568106194026615797442872375, 395581408051288401173414873727504633166456638491618377766, 3543948553069548463693038371249996976420685399833445436, 395581408051288401173414873727504633166456638491618377766,
  3831295851576018959288342646390504000690197196712448035, 394432032079196985424553668393222167482470174724924833833, 3160818821779622307883271846162133146009403614500425746, 392414692047788846293365606764376829630370684139519344674,
  3256601254607680139049467757284016889379785736181780502, 1819864853197566019855225549867099135213830777910394916, 393665826692021602313260595255405065325776159566370242584, 395389856406920024008654026209409400450295064875322970143,
  1394498454345762516713436412817308296679450
]

private theorem localCoverage56 :
    indexedCliqueCoverage localPlan56 localIndex56 4433615280687 35183551871535 localTags56 = true := by decide +kernel

theorem localCovered56 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615280687 x) (upper : packedSubset x 35183551871535)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan56 localIndex56 localIndexSound56
    localCoverage56 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows56 kept (equal rfl ▸ correct) noClique absent

private def localKeys57 : List Nat := [4433615280671, 4433632057887, 4433682389535, 4433699166751, 4437910247967, 4437927025183, 4437977356831, 4437994134047]

private def localRows57 : List SemanticReceipt := [(ofCompact SevenBitmap.row251 SevenBitmap.bank251 SevenBitmap.checked251), (ofCompact SevenBitmap.row241 SevenBitmap.bank241 SevenBitmap.checked241), (ofCompact SevenBitmap.row340 SevenBitmap.bank340 SevenBitmap.checked340), (ofCompact SevenBitmap.row392 SevenBitmap.bank392 SevenBitmap.checked392), (ofCompact SevenBitmap.row826 SevenBitmap.bank826 SevenBitmap.checked826), (ofCompact SevenBitmap.row849 SevenBitmap.bank849 SevenBitmap.checked849), (ofCompact SevenBitmap.row875 SevenBitmap.bank875 SevenBitmap.checked875), (ofCompact SevenBitmap.row894 SevenBitmap.bank894 SevenBitmap.checked894)]

private theorem alignedRows57 :
    localRows57.map SemanticReceipt.core = localKeys57.map (fun c => c % 2^36) := by rfl

private def localPlan57 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[11]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide),
  batch0[48]'(by decide), batch0[62]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[14]'(by decide),
  batch2[31]'(by decide), batch4[0]'(by decide), batch6[5]'(by decide), batch6[26]'(by decide), batch11[3]'(by decide), batch11[43]'(by decide),
  batch11[51]'(by decide), batch11[59]'(by decide), batch13[34]'(by decide), batch14[17]'(by decide), batch14[28]'(by decide), batch14[61]'(by decide),
  batch15[2]'(by decide), batch15[46]'(by decide), batch16[57]'(by decide), batch17[28]'(by decide), batch17[40]'(by decide), batch25[31]'(by decide),
  batch26[47]'(by decide), batch34[27]'(by decide), batch37[52]'(by decide), batch40[33]'(by decide), batch40[36]'(by decide), batch47[13]'(by decide),
  batch51[39]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys57.contains
  exactCore := true

private def localIndex57 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615284751, 3, [1, 3, 4, 9], 27⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩,
  ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩, ⟨4433615546895, 3, [4, 7, 8], 30⟩, ⟨4433632061967, 3, [1, 4, 6, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435779537431, 2, [0, 4, 6, 7, 8], 25⟩,
  ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829869079, 3, [0, 4, 6, 7], 30⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4442205211167, 3, [4, 7, 8, 9], 21⟩, ⟨4442205219343, 3, [1, 3, 4, 6], 31⟩, ⟨4442221988367, 3, [4, 6, 7, 8], 39⟩,
  ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩, ⟨4455090113047, 3, [2, 3, 7, 9], 27⟩, ⟨4459385080335, 3, [4, 5, 6, 7], 24⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩,
  ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4450795145743, 3, [3, 4, 7, 9], 31⟩, ⟨4450795155999, 3, [1, 4, 7, 8], 32⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩,
  ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound57 : checkSeedIndex localPlan57 localIndex57 = true :=
  index_of_summary_map localPlan57 (by decide +kernel)

private def localTags57 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 393374026130321127578330308707805173373058553270562586661, 393282685177774759426212755239661391381446057311154016258, 4214425582865943753947872057650424778259874019307950080,
  392324884233722483697510498844008461438780866137332383791, 3927078284404075429324747538668223777602414632610238489, 394815150117849378456406217174396017516748631108433477675, 3448164658741246438741431656781295569268057739320623138,
  393374026130321127578330308707805173373058553270562586661, 3256601254607680139049468391108108059221935371084763173, 3065036388862362878377831865915919123684340685752107044, 393468298808875166357032767152984098399812755080557494305,
  3448164658741245417935868476518708366797669898342827062, 393374026130321127578330308707805173373058553270562586661, 3448164658739854662754038843100659531037907919801421861, 393374026130321127578330308707805173373058553270562586661,
  3735513418747962489246745541423216379075733131907960869, 393282710114647831679685243337067648582657169809071472680, 3065036388862362857052744228569752364235643602403332096, 3448164658741248480435632702088922868910652213923282977,
  3160818821779622329057783513376969916893706159365558276, 1730051193368578709592997446522035030744028004657397794, 395581397888124835761220062794946191106084278307508453395, 394432064231452470052598768396887995491729967427612839958,
  92166059906487921127085885828541400629197426135076
]

private theorem localCoverage57 :
    indexedCliqueCoverage localPlan57 localIndex57 4433615280671 35183551871551 localTags57 = true := by decide +kernel

theorem localCovered57 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615280671 x) (upper : packedSubset x 35183551871551)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan57 localIndex57 localIndexSound57
    localCoverage57 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows57 kept (equal rfl ▸ correct) noClique absent

private def localKeys58 : List Nat := []

private def localRows58 : List SemanticReceipt := []

private theorem alignedRows58 :
    localRows58.map SemanticReceipt.core = localKeys58.map (fun c => c % 2^36) := by rfl

private def localPlan58 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[58]'(by decide), batch0[62]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch1[58]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide), batch2[46]'(by decide),
  batch2[53]'(by decide), batch2[60]'(by decide), batch3[63]'(by decide), batch4[12]'(by decide), batch4[17]'(by decide), batch4[21]'(by decide),
  batch4[35]'(by decide), batch6[1]'(by decide), batch6[25]'(by decide), batch6[26]'(by decide), batch6[34]'(by decide), batch7[1]'(by decide),
  batch7[4]'(by decide), batch7[19]'(by decide), batch7[39]'(by decide), batch8[12]'(by decide), batch10[62]'(by decide), batch11[3]'(by decide),
  batch11[43]'(by decide), batch11[51]'(by decide), batch11[58]'(by decide), batch12[36]'(by decide), batch12[55]'(by decide), batch13[33]'(by decide),
  batch14[26]'(by decide), batch15[44]'(by decide), batch16[3]'(by decide), batch16[10]'(by decide), batch16[25]'(by decide), batch16[54]'(by decide),
  batch16[56]'(by decide), batch17[27]'(by decide), batch17[39]'(by decide), batch24[41]'(by decide), batch24[44]'(by decide), batch25[30]'(by decide),
  batch34[30]'(by decide), batch36[8]'(by decide), batch37[53]'(by decide), batch37[58]'(by decide), batch38[22]'(by decide), batch38[27]'(by decide),
  batch38[42]'(by decide), batch47[14]'(by decide), batch47[17]'(by decide), batch51[39]'(by decide), batch52[42]'(by decide), batch53[51]'(by decide),
  batch55[43]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys58.contains
  exactCore := true

private def localIndex58 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682383639, 3, [0, 3, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨4433615276855, 3, [3, 4, 8, 9], 16⟩,
  ⟨4433615280919, 3, [3, 4, 8, 9], 16⟩, ⟨4433615285015, 2, [0, 3, 4, 8, 9], 21⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615804951, 3, [3, 5, 7, 8], 27⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩,
  ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632054039, 3, [3, 4, 6, 8], 27⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433648833303, 3, [4, 5, 8, 9], 27⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4435762762519, 3, [0, 4, 8], 26⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩,
  ⟨4435779537431, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4437910244119, 3, [3, 7, 8, 9], 31⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩,
  ⟨4442205213463, 3, [3, 4, 8, 9], 23⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795146007, 3, [0, 3, 7, 8], 23⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩,
  ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩, ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4433632054071, 3, [3, 4, 6, 8], 31⟩, ⟨4433632066071, 3, [0, 4, 6, 8], 35⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩,
  ⟨4435762764311, 3, [0, 4, 7, 8], 32⟩, ⟨4437977352983, 3, [3, 6, 7, 8], 31⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩, ⟨4442238765623, 3, [4, 6, 7, 8], 31⟩, ⟨4442238767895, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442272326423, 2, [1, 3, 4, 6, 8], 24⟩, ⟨4433715939895, 3, [3, 4, 6, 8], 33⟩, ⟨4433715942167, 3, [3, 4, 6, 8], 31⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4450795150103, 3, [3, 4, 7, 8], 31⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound58 : checkSeedIndex localPlan58 localIndex58 = true :=
  index_of_summary_map localPlan58 (by decide +kernel)

private def localTags58 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 392420628758248672763019437869501564821695303621976260642, 395479683129520624010170568122295277156014722138924650504, 3735513418747962489246745536482261420730012891192430592,
  397018173840689866024843278660093475449209365273075453956, 395677256319084016155943140360685698970287636393750040608, 2490341791984623217510194937224321200964597460552388639, 3256601254607680139049144342970379948135300131177828368,
  3160818821779622329047400266549544277301014215442759716, 1730070193001367056826354336643480907698295999962546210, 396060302744868433481442352472346019908691617898250633235, 3448164658739854662754039793879713751925922732081152034,
  1724076574652872636233905820374398206952105325090574349, 3735513418747962489246745536482261419576510792636825619, 397880141199514253937641549731696216242868726290975359016, 395868803646542085691130335825637546209790943123357302818,
  393186879361009710003678889315436698919448333447579242544, 396251864687344258914136447404099525850194731491829485627, 397305464140543271849609643417867440152846841249183830065, 3160818821779622307883271846162133385822706196813910051,
  3065036388863749869372902737940816895718341314387116066, 394048933038839324458651106653625947275147335255195779105, 108
]

private theorem localCoverage58 :
    indexedCliqueCoverage localPlan58 localIndex58 4433615280903 35183551871799 localTags58 = true := by decide +kernel

theorem localCovered58 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615280903 x) (upper : packedSubset x 35183551871799)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan58 localIndex58 localIndexSound58
    localCoverage58 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows58 kept (equal rfl ▸ correct) noClique absent

private def localKeys59 : List Nat := []

private def localRows59 : List SemanticReceipt := []

private theorem alignedRows59 :
    localRows59.map SemanticReceipt.core = localKeys59.map (fun c => c % 2^36) := by rfl

private def localPlan59 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[7]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide),
  batch0[62]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[13]'(by decide), batch2[14]'(by decide),
  batch2[59]'(by decide), batch3[63]'(by decide), batch6[0]'(by decide), batch6[5]'(by decide), batch6[26]'(by decide), batch8[7]'(by decide),
  batch11[3]'(by decide), batch11[51]'(by decide), batch11[58]'(by decide), batch12[35]'(by decide), batch12[55]'(by decide), batch13[33]'(by decide),
  batch13[34]'(by decide), batch14[26]'(by decide), batch15[2]'(by decide), batch15[44]'(by decide), batch16[2]'(by decide), batch17[47]'(by decide),
  batch17[51]'(by decide), batch20[44]'(by decide), batch24[39]'(by decide), batch24[40]'(by decide), batch25[30]'(by decide), batch25[32]'(by decide),
  batch26[47]'(by decide), batch34[27]'(by decide), batch35[58]'(by decide), batch36[7]'(by decide), batch37[20]'(by decide), batch37[52]'(by decide),
  batch37[54]'(by decide), batch37[56]'(by decide), batch38[38]'(by decide), batch40[12]'(by decide), batch46[35]'(by decide), batch47[13]'(by decide),
  batch53[51]'(by decide), batch53[53]'(by decide), batch55[43]'(by decide), batch55[44]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys59.contains
  exactCore := true

private def localIndex59 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615276815, 3, [3, 4, 8, 9], 19⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩,
  ⟨4433615285007, 3, [1, 3, 4, 8], 27⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433632054031, 3, [3, 4, 6, 8], 27⟩, ⟨4433632061967, 3, [1, 4, 6, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4436836502287, 3, [2, 3, 8, 9], 27⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩,
  ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4442205213463, 3, [3, 4, 8, 9], 23⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩,
  ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433615547143, 3, [0, 3, 4, 8], 37⟩, ⟨4433632054047, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054063, 3, [3, 4, 6, 8], 31⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433648839183, 2, [1, 3, 4, 6, 8], 28⟩,
  ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4437910506247, 2, [0, 3, 5, 7, 8], 25⟩, ⟨4436903611151, 3, [2, 3, 6, 8], 27⟩, ⟨4442205211407, 3, [3, 4, 8, 9], 25⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩,
  ⟨4442205473319, 3, [4, 7, 8], 26⟩, ⟨4442205473295, 3, [4, 7, 8], 30⟩, ⟨4442272320271, 3, [3, 4, 6, 8], 25⟩, ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩, ⟨4433682393871, 3, [3, 4, 6, 8], 31⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound59 : checkSeedIndex localPlan59 localIndex59 = true :=
  index_of_summary_map localPlan59 (by decide +kernel)

private def localTags59 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 395198332372365928381789366956814809168256664916946386980, 3160818821781019868936034850592294918833358890854322204, 396539248523815365973142866894796318263869326593001521186,
  394815191040341239965514844097168236695129339679503355943, 1825830703639385289956533811670076039456719077934174232, 396443467552511246196955853971638513275975035133017784344, 395006755905349247366423228770309806650717858372761489446,
  393468268116917061783820199269084808291566059229571190810, 2969248110027757063383897408405769892648609057595396142, 395102504723752546852744781761897734765900336532845297696, 395006754444249023449093861788119616839332654217169080348,
  392510478865211019076813115610468496148928953301290258477, 2496345732389142758494670082083784876551671349857292299, 396826604591108657766201393689346161875224873993280421919, 392606253990397082379418389884082905435939304982530232353,
  3448164658739854662753715037593210712738749654958346269, 1245159936871597012427481677694045994392843889900589059, 3639730985919905678927973802494165374348972149657763858, 395006712060790743833703680496204606485278977784557994023,
  3256601254607680160374232222939571541560776008344404001, 395006712060413029747197043622356892923711834047446843428, 392797815933005318486713183262476769550678814178679717922, 2490341791983227038823719643324041113452350569638727680,
  392899584767595221180496569702448244340970650275072180255, 394144715472113387325417216708127411653975672658654593050, 396730795851004429366574752726514165671410459616193024006, 1163301474932641173538
]

private theorem localCoverage59 :
    indexedCliqueCoverage localPlan59 localIndex59 4433615280911 35183551871807 localTags59 = true := by decide +kernel

theorem localCovered59 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615280911 x) (upper : packedSubset x 35183551871807)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan59 localIndex59 localIndexSound59
    localCoverage59 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows59 kept (equal rfl ▸ correct) noClique absent

private def localKeys60 : List Nat := [4433615280791, 4433682389655]

private def localRows60 : List SemanticReceipt := [(ofCompact SevenBitmap.row254 SevenBitmap.bank254 SevenBitmap.checked254), (ofCompact SevenBitmap.row343 SevenBitmap.bank343 SevenBitmap.checked343)]

private theorem alignedRows60 :
    localRows60.map SemanticReceipt.core = localKeys60.map (fun c => c % 2^36) := by rfl

private def localPlan60 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide),
  batch0[27]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide),
  batch1[55]'(by decide), batch1[58]'(by decide), batch2[10]'(by decide), batch2[12]'(by decide), batch2[28]'(by decide), batch2[45]'(by decide),
  batch3[55]'(by decide), batch3[61]'(by decide), batch4[12]'(by decide), batch4[16]'(by decide), batch5[59]'(by decide), batch5[63]'(by decide),
  batch6[63]'(by decide), batch7[19]'(by decide), batch7[49]'(by decide), batch7[51]'(by decide), batch8[12]'(by decide), batch10[52]'(by decide),
  batch10[57]'(by decide), batch11[51]'(by decide), batch11[57]'(by decide), batch13[35]'(by decide), batch14[21]'(by decide), batch14[25]'(by decide),
  batch15[46]'(by decide), batch15[59]'(by decide), batch16[6]'(by decide), batch16[55]'(by decide), batch25[22]'(by decide), batch25[28]'(by decide),
  batch27[51]'(by decide), batch35[40]'(by decide), batch35[42]'(by decide), batch38[26]'(by decide), batch38[40]'(by decide), batch43[32]'(by decide),
  batch51[45]'(by decide), batch53[26]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys60.contains
  exactCore := true

private def localIndex60 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615276727, 3, [3, 4, 8, 9], 16⟩,
  ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615803031, 3, [3, 4, 5, 8], 27⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682383543, 3, [0, 3, 8, 9], 19⟩, ⟨4433682385551, 3, [3, 4, 6, 8], 27⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762760343, 3, [0, 6, 7], 26⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩, ⟨4442205213335, 2, [3, 4, 7, 8, 9], 21⟩,
  ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795147927, 2, [3, 4, 7, 8, 9], 21⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433648835223, 3, [3, 5, 6, 8], 23⟩,
  ⟨4433715942039, 3, [3, 4, 5, 6, 8], 39⟩, ⟨4437910244007, 3, [3, 7, 8, 9], 31⟩, ⟨4437910248087, 3, [3, 7, 8, 9], 21⟩, ⟨4442238767767, 2, [3, 4, 6, 7, 8], 24⟩, ⟨4442272322199, 2, [3, 4, 6, 7, 8], 24⟩, ⟨4459385082519, 2, [3, 4, 5, 6, 7], 23⟩,
  ⟨4437977352871, 3, [3, 6, 7, 8], 31⟩, ⟨4455090117271, 3, [3, 4, 7, 8], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound60 : checkSeedIndex localPlan60 localIndex60 = true :=
  index_of_summary_map localPlan60 (by decide +kernel)

private def localTags60 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 3262539427237814124523228432694026688552108208633679888, 397018112457911010536765740024031526753212401465942016036,
  3927078284404075429324747538668223777602414632610172964, 396060302744869815389485466179446600033888022238782554155, 395773016829231411529569785599209980644413906879372136494, 396347690965778956684605187729724943136362286694551654432,
  1724076485360689541762600032775223377256383095563096087, 3735513418747962489246745536482261419576510792636825619, 395868740802239278536992142098683113153398975351256317992, 395773013906228147054889099123716290092735519790045855778,
  393665816370566321551780073242487490297555621853777563677, 394048931577716802858638549689092751488512765920732713010, 3160818821779622307883271846162057882137265992552939626, 393186889682039895059967245810511246047758038172667478050,
  2298771080231360433226029639131307012816393257032880162, 3166808146344029000348651927519411578300191672811257881, 392995346739065838714421393718502127202101518582161866786, 3065036388862362857052744223633632370134438228760268806,
  392324849157681805507717806613217047935038091116859752481, 6040193440329246000498142155793050718214499494688591881, 102
]

private theorem localCoverage60 :
    indexedCliqueCoverage localPlan60 localIndex60 4433615280775 35183551871935 localTags60 = true := by decide +kernel

theorem localCovered60 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615280775 x) (upper : packedSubset x 35183551871935)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan60 localIndex60 localIndexSound60
    localCoverage60 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows60 kept (equal rfl ▸ correct) noClique absent

private def localKeys61 : List Nat := []

private def localRows61 : List SemanticReceipt := []

private theorem alignedRows61 :
    localRows61.map SemanticReceipt.core = localKeys61.map (fun c => c % 2^36) := by rfl

private def localPlan61 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[5]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide),
  batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide),
  batch2[8]'(by decide), batch2[14]'(by decide), batch2[42]'(by decide), batch2[43]'(by decide), batch2[44]'(by decide), batch2[47]'(by decide),
  batch2[51]'(by decide), batch2[55]'(by decide), batch2[58]'(by decide), batch3[55]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide),
  batch4[12]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch7[51]'(by decide),
  batch10[52]'(by decide), batch10[53]'(by decide), batch12[34]'(by decide), batch13[45]'(by decide), batch14[21]'(by decide), batch15[44]'(by decide),
  batch15[46]'(by decide), batch15[47]'(by decide), batch15[59]'(by decide), batch15[60]'(by decide), batch16[1]'(by decide), batch17[47]'(by decide),
  batch17[51]'(by decide), batch19[24]'(by decide), batch19[25]'(by decide), batch20[61]'(by decide), batch25[21]'(by decide), batch25[26]'(by decide),
  batch26[55]'(by decide), batch26[56]'(by decide), batch26[57]'(by decide), batch26[58]'(by decide), batch26[59]'(by decide), batch26[62]'(by decide),
  batch34[26]'(by decide), batch36[6]'(by decide), batch37[17]'(by decide), batch37[18]'(by decide), batch37[25]'(by decide), batch51[40]'(by decide),
  batch53[52]'(by decide), batch55[44]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys61.contains
  exactCore := true

private def localIndex61 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276623, 3, [3, 4, 8, 9], 17⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩,
  ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨4433615276639, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276655, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276663, 3, [3, 4, 8, 9], 24⟩, ⟨4433615276879, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615284815, 3, [1, 3, 4, 8], 25⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433682385551, 3, [3, 4, 6, 8], 27⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910243919, 3, [3, 7, 8, 9], 21⟩, ⟨4437977350799, 3, [3, 6, 7, 8], 31⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩,
  ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450795145807, 3, [3, 4, 7, 8], 33⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩,
  ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433615284847, 3, [1, 3, 4, 8], 35⟩, ⟨4433615285071, 3, [1, 3, 4, 8], 35⟩, ⟨4433615802967, 3, [3, 4, 5, 8], 35⟩, ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433682385503, 3, [3, 4, 6, 8], 27⟩, ⟨4433682385519, 3, [3, 4, 6, 8], 27⟩, ⟨4433682385527, 3, [3, 4, 6, 8], 27⟩, ⟨4433682385743, 3, [3, 4, 6, 8], 27⟩, ⟨4433682387543, 3, [3, 4, 6, 8], 27⟩, ⟨4433682393679, 3, [3, 4, 6, 8], 29⟩,
  ⟨4435762760263, 3, [3, 6, 7], 28⟩, ⟨4437977350743, 3, [3, 6, 7, 8], 31⟩, ⟨4442205211215, 3, [3, 4, 6, 7], 33⟩, ⟨4442205211255, 3, [3, 4, 7, 8], 31⟩, ⟨4442205213271, 3, [3, 4, 7, 8], 31⟩, ⟨4437910252103, 3, [1, 3, 7, 8], 32⟩,
  ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound61 : checkSeedIndex localPlan61 localIndex61 = true :=
  index_of_summary_map localPlan61 (by decide +kernel)

private def localTags61 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 3448164658741257327979671911989105734568825668042227743, 1251166798027029221158066723840099909922139634338369554, 392324868157203090809455418579184650922956779938586492946,
  397107952425460789182643608780968895690125177959661244455, 2298771080231360411963249405665083245349041319934038047, 392414697893906901023165718921271601824952782105884622873, 395383903619762745096780759042784225549638446431337189389,
  3639730985919905678927973802494241449883197017908973578, 397688637717752040210704132394192572974937491055583952935, 397497099159125410796489518280896445251960720146772918305, 394234524656493635350203953837081582678000009581610864668,
  2394559359065967566777466739860094135423679295043014715, 3256601346488147237457378250213273434569028387817324570, 392803789181408538712790660859062604228090473427093094436, 3160818821779622307883271846162057882137265992823934999,
  396060302744890734226640883100468405710359837663700451362, 287435080284473803860467552070065079513244914769924132, 3160818821779622307883271846162057882137265992555692036, 396060302744979937207435005593036966435089660385253654562,
  1724076574764378063633199580146206820719853752584966179, 396060302744935335717037944341770627063509562982768574483, 397107953795618572478932493894676040166378089218469597241, 1819864762097626364566892682901581125622901608189726775,
  397688637717752042571542533746253049189577780923809202200, 395006790982458977397582721180339443101189204584278655009, 2490341791983227017628437837893519006529672917928972315, 3448164658741256647414938070107343104541152287806980127,
  394815191040363557746161676103635350140538780997564502030, 1819864762097626364784643439009141756083313302585085957, 397880198197922010389878489669955968417170479906666643480, 396826595822721862551195245801160057479174116030478942241,
  3065036388862362857052744223633632371291300460353097754, 392324868157203090809455745083402669923569594716257386529, 394336311029236994569448681095320072782098070761527119911, 3160818821779622307883271846162057882137265992552943635,
  393091105787710201599315482090803150554495872276201996322, 1724076574407560015166411574061679563885564824799088674, 393091105787710201599315482085848897410978355775847006227, 395096553398232085185555162566097443546187034492613496866,
  34709191172961308202817541595168049139745
]

private theorem localCoverage61 :
    indexedCliqueCoverage localPlan61 localIndex61 4433615280711 35183551871999 localTags61 = true := by decide +kernel

theorem localCovered61 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615280711 x) (upper : packedSubset x 35183551871999)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan61 localIndex61 localIndexSound61
    localCoverage61 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows61 kept (equal rfl ▸ correct) noClique absent

private def localKeys62 : List Nat := []

private def localRows62 : List SemanticReceipt := []

private theorem alignedRows62 :
    localRows62.map SemanticReceipt.core = localKeys62.map (fun c => c % 2^36) := by rfl

private def localPlan62 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group55_sharedEarTable
  accepted := localKeys62.contains
  exactCore := true

private def localIndex62 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound62 : checkSeedIndex localPlan62 localIndex62 = true :=
  index_of_summary_map localPlan62 (by decide +kernel)

private def localTags62 : Array Nat :=
  #[
  45
]

private theorem localCoverage62 :
    indexedCliqueCoverage localPlan62 localIndex62 4433615275527 35183551870975 localTags62 = true := by decide +kernel

theorem localCovered62 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615275527 x) (upper : packedSubset x 35183551870975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan62 localIndex62 localIndexSound62
    localCoverage62 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows62 kept (equal rfl ▸ correct) noClique absent

private def localKeys63 : List Nat := []

private def localRows63 : List SemanticReceipt := []

private theorem alignedRows63 :
    localRows63.map SemanticReceipt.core = localKeys63.map (fun c => c % 2^36) := by rfl

private def localPlan63 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group55_sharedEarTable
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
    indexedCliqueCoverage localPlan63 localIndex63 4433615277575 35183551868455 localTags63 = true := by decide +kernel

theorem localCovered63 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615277575 x) (upper : packedSubset x 35183551868455)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan63 localIndex63 localIndexSound63
    localCoverage63 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows63 kept (equal rfl ▸ correct) noClique absent

private def localKeys64 : List Nat := [4433615277591, 4433632054807, 4433682386455, 4433699163671, 4437910244887, 4437927022103, 4437977353751, 4437994130967, 4442205212183, 4442272321047]

private def localRows64 : List SemanticReceipt := [(ofCompact SevenBitmap.row9 SevenBitmap.bank9 SevenBitmap.checked9), (ofCompact SevenBitmap.row230 SevenBitmap.bank230 SevenBitmap.checked230), (ofCompact SevenBitmap.row331 SevenBitmap.bank331 SevenBitmap.checked331), (ofCompact SevenBitmap.row384 SevenBitmap.bank384 SevenBitmap.checked384), (ofCompact SevenBitmap.row818 SevenBitmap.bank818 SevenBitmap.checked818), (ofCompact SevenBitmap.row841 SevenBitmap.bank841 SevenBitmap.checked841), (ofCompact SevenBitmap.row866 SevenBitmap.bank866 SevenBitmap.checked866), (ofCompact SevenBitmap.row886 SevenBitmap.bank886 SevenBitmap.checked886), (ofCompact SevenBitmap.row1034 SevenBitmap.bank1034 SevenBitmap.checked1034), (ofCompact SevenBitmap.row1063 SevenBitmap.bank1063 SevenBitmap.checked1063)]

private theorem alignedRows64 :
    localRows64.map SemanticReceipt.core = localKeys64.map (fun c => c % 2^36) := by rfl

private def localPlan64 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[49]'(by decide), batch0[62]'(by decide), batch1[23]'(by decide),
  batch1[26]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch2[0]'(by decide), batch2[3]'(by decide), batch2[4]'(by decide),
  batch2[15]'(by decide), batch2[31]'(by decide), batch2[61]'(by decide), batch3[60]'(by decide), batch4[14]'(by decide), batch6[26]'(by decide),
  batch10[59]'(by decide), batch11[3]'(by decide), batch11[43]'(by decide), batch11[59]'(by decide), batch13[35]'(by decide), batch14[62]'(by decide),
  batch15[46]'(by decide), batch16[4]'(by decide), batch17[28]'(by decide), batch17[35]'(by decide), batch18[8]'(by decide), batch20[45]'(by decide),
  batch24[43]'(by decide), batch25[31]'(by decide), batch26[49]'(by decide), batch27[48]'(by decide), batch34[29]'(by decide), batch37[26]'(by decide),
  batch37[57]'(by decide), batch38[23]'(by decide), batch40[35]'(by decide), batch41[47]'(by decide), batch43[30]'(by decide), batch51[39]'(by decide),
  batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys64.contains
  exactCore := true

private def localIndex64 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648830999, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910250007, 3, [0, 7], 25⟩,
  ⟨4437910503959, 3, [2, 7, 8, 9], 27⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩,
  ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩, ⟨4433615283735, 3, [0, 3, 4, 9], 27⟩, ⟨4433615537687, 3, [4, 7, 8, 9], 29⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435762759191, 3, [0, 4, 7], 25⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435779537431, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4435829869079, 3, [0, 4, 6, 7], 30⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442221988375, 3, [4, 6, 7, 8], 31⟩,
  ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450795144727, 3, [4, 7, 8, 9], 21⟩, ⟨4455090113047, 3, [2, 3, 7, 9], 27⟩, ⟨4455157219863, 3, [0, 6, 7, 8], 28⟩, ⟨4571054229015, 2, [3, 4, 7, 8, 9], 20⟩, ⟨4433615545879, 3, [4, 7, 8], 30⟩,
  ⟨4433632060951, 3, [0, 4, 6, 8], 35⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433665607191, 3, [3, 4, 6, 8], 33⟩, ⟨4433715938839, 3, [4, 5, 6, 8], 27⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4442205218327, 3, [0, 3, 4, 6], 31⟩,
  ⟨4442205472279, 3, [4, 7, 8], 30⟩, ⟨4442238764567, 3, [4, 6, 7, 8], 33⟩, ⟨4450795152919, 3, [4, 6, 7], 23⟩, ⟨4450862253591, 3, [4, 6, 7, 8], 28⟩, ⟨4459385079319, 3, [4, 5, 6, 7], 24⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound64 : checkSeedIndex localPlan64 localIndex64 = true :=
  index_of_summary_map localPlan64 (by decide +kernel)

private def localTags64 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516424276931003598275462458562835014465418803976536102, 3831295851576018959288342651302369789104302696102105089, 392324860940259613334871547008757721432889562323902726185,
  4501769958324537076477600872235381652551101162167799848, 394623588175596572385403732775821318293121974048472764429, 4118641688536249953008549040915959535464155373025300498, 3262596424955626321149067420993967352987242419731759148,
  102774549030707668305847002099722417868254229055026823204, 3735513418747962489246745541442559044618147845162799116, 393186875067894636448941239780786176130016811842015920168, 392324849157681805507717481931281825612429337608618446848,
  3448164658739854662753715032651121888366043308115693576, 393469798332481617515651379356982320553075323792836132901, 3735513418747962489246745541423216360628989135505395714, 393282656039198754502599021222156465137778719216898736168,
  3735513418747962489246745536482261420727761031246843904, 393186875067894636448873738891659110685409526673664704552, 4118641688536249953008549040915959535464172926823501824, 394527817434225480882089239909577597482267113380270506028,
  3448164658739854662753715032651046163324477075378671636, 3454101369132426364373609097242106750041815076294365199, 393755625646046499023187150154445712495291213558625341446, 2394559359065967588060691087624168702490063151166918656,
  394144690626786269955607758274361231963138717675153195034, 395294082743592412682563954845559192702142847005245833247, 75854172715454481567774
]

private theorem localCoverage64 :
    indexedCliqueCoverage localPlan64 localIndex64 4433615277591 35183551868439 localTags64 = true := by decide +kernel

theorem localCovered64 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615277591 x) (upper : packedSubset x 35183551868439)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan64 localIndex64 localIndexSound64
    localCoverage64 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows64 kept (equal rfl ▸ correct) noClique absent

private def localKeys65 : List Nat := [4433615277623, 4433632054839, 4433682386487, 4433699163703, 4437910244919, 4437927022135, 4437977353783, 4437994130999]

private def localRows65 : List SemanticReceipt := [(ofCompact SevenBitmap.row11 SevenBitmap.bank11 SevenBitmap.checked11), (ofCompact SevenBitmap.row232 SevenBitmap.bank232 SevenBitmap.checked232), (ofCompact SevenBitmap.row333 SevenBitmap.bank333 SevenBitmap.checked333), (ofCompact SevenBitmap.row386 SevenBitmap.bank386 SevenBitmap.checked386), (ofCompact SevenBitmap.row820 SevenBitmap.bank820 SevenBitmap.checked820), (ofCompact SevenBitmap.row843 SevenBitmap.bank843 SevenBitmap.checked843), (ofCompact SevenBitmap.row868 SevenBitmap.bank868 SevenBitmap.checked868), (ofCompact SevenBitmap.row888 SevenBitmap.bank888 SevenBitmap.checked888)]

private theorem alignedRows65 :
    localRows65.map SemanticReceipt.core = localKeys65.map (fun c => c % 2^36) := by rfl

private def localPlan65 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[62]'(by decide), batch1[26]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch2[61]'(by decide), batch3[58]'(by decide),
  batch4[12]'(by decide), batch4[14]'(by decide), batch6[26]'(by decide), batch7[27]'(by decide), batch11[3]'(by decide), batch11[43]'(by decide),
  batch11[59]'(by decide), batch13[35]'(by decide), batch14[62]'(by decide), batch15[46]'(by decide), batch16[0]'(by decide), batch16[54]'(by decide),
  batch20[45]'(by decide), batch24[42]'(by decide), batch25[31]'(by decide), batch26[48]'(by decide), batch34[29]'(by decide), batch37[22]'(by decide),
  batch37[26]'(by decide), batch37[53]'(by decide), batch38[22]'(by decide), batch40[34]'(by decide), batch43[29]'(by decide), batch47[14]'(by decide),
  batch51[37]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys65.contains
  exactCore := true

private def localIndex65 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910503959, 3, [2, 7, 8, 9], 27⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615283735, 3, [0, 3, 4, 9], 27⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩,
  ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433648829975, 3, [4, 5, 8, 9], 27⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435779537431, 2, [0, 4, 6, 7, 8], 25⟩,
  ⟨4435829869079, 3, [0, 4, 6, 7], 30⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442221988375, 3, [4, 6, 7, 8], 31⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450795145783, 3, [4, 7, 8, 9], 28⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩,
  ⟨4433615545879, 3, [4, 7, 8], 30⟩, ⟨4433632062007, 3, [1, 4, 6, 8], 35⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433665608247, 3, [3, 4, 6, 8], 33⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4442205210167, 3, [4, 7, 8, 9], 21⟩,
  ⟨4442205218327, 3, [0, 3, 4, 6], 31⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442238765623, 3, [4, 6, 7, 8], 31⟩, ⟨4450795153975, 3, [1, 4, 7, 8], 24⟩, ⟨4459385080375, 3, [3, 4, 6, 7], 33⟩, ⟨4433715939895, 3, [3, 4, 6, 8], 33⟩,
  ⟨4437910252071, 3, [1, 3, 6, 7], 26⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound65 : checkSeedIndex localPlan65 localIndex65 = true :=
  index_of_summary_map localPlan65 (by decide +kernel)

private def localTags65 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516418430924454274643020456389364838819218194929483814, 392324855094876102968983550588522387335620173133311840257, 4501769958324537076477600872235381652551101162167799842,
  394336245261595015243667419977980005569391514990044581897, 4118641688536249953008549040915959535464155373025300508, 3262573040929428346137645172368731775947407894978166828, 3543948553069548484914277694539488830909681644211601444,
  395964533398162618317200969340517549863375706532407083046, 3448164658739854662753715037594419343406236799739564071, 3160818821779622307883597241188220032758572553672331279, 102683200703283946863466832767573605216631361705122988066,
  3543948553069548484898701200096233848304801653119779889, 395964533398207220488162764428677548226670218118955466790, 3543948553069548463693038371239116736274496311599236155, 395964533397872704205949301267477560501961381219842588710,
  3831295851576018959288342646390504092920539771050594343, 392324855095100504578948479028187864760562174041680183337, 3160818821779622307883271846162133330477407262894985221, 392702034961701200454328564276394165857187846537487843362,
  3256601254607680139049467123461134516217657367319547904, 1819864853420574832928461248632819336373979577177538596, 395198322232396878180074937782826223341142709053104390168, 395868784647533706320773143491714954767566121894834868260,
  1398241586344644783085899908367854583025680
]

private theorem localCoverage65 :
    indexedCliqueCoverage localPlan65 localIndex65 4433615277623 35183551868471 localTags65 = true := by decide +kernel

theorem localCovered65 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615277623 x) (upper : packedSubset x 35183551868471)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan65 localIndex65 localIndexSound65
    localCoverage65 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows65 kept (equal rfl ▸ correct) noClique absent

private def localKeys66 : List Nat := [4433615277599, 4433632054815, 4433682386463, 4433699163679, 4437910244895, 4437927022111, 4437977353759, 4437994130975]

private def localRows66 : List SemanticReceipt := [(ofCompact SevenBitmap.row10 SevenBitmap.bank10 SevenBitmap.checked10), (ofCompact SevenBitmap.row231 SevenBitmap.bank231 SevenBitmap.checked231), (ofCompact SevenBitmap.row332 SevenBitmap.bank332 SevenBitmap.checked332), (ofCompact SevenBitmap.row385 SevenBitmap.bank385 SevenBitmap.checked385), (ofCompact SevenBitmap.row819 SevenBitmap.bank819 SevenBitmap.checked819), (ofCompact SevenBitmap.row842 SevenBitmap.bank842 SevenBitmap.checked842), (ofCompact SevenBitmap.row867 SevenBitmap.bank867 SevenBitmap.checked867), (ofCompact SevenBitmap.row887 SevenBitmap.bank887 SevenBitmap.checked887)]

private theorem alignedRows66 :
    localRows66.map SemanticReceipt.core = localKeys66.map (fun c => c % 2^36) := by rfl

private def localPlan66 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide),
  batch0[62]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[14]'(by decide), batch2[31]'(by decide),
  batch6[26]'(by decide), batch11[43]'(by decide), batch11[59]'(by decide), batch13[34]'(by decide), batch14[17]'(by decide), batch14[61]'(by decide),
  batch15[2]'(by decide), batch15[46]'(by decide), batch16[57]'(by decide), batch17[28]'(by decide), batch17[40]'(by decide), batch26[47]'(by decide),
  batch34[27]'(by decide), batch37[52]'(by decide), batch40[31]'(by decide), batch47[13]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys66.contains
  exactCore := true

private def localIndex66 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩,
  ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4435779537431, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4435829869079, 3, [0, 4, 6, 7], 30⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4442205211167, 3, [4, 7, 8, 9], 21⟩, ⟨4442221988367, 3, [4, 6, 7, 8], 39⟩,
  ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩, ⟨4455090113047, 3, [2, 3, 7, 9], 27⟩, ⟨4459385080335, 3, [4, 5, 6, 7], 24⟩, ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩,
  ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4450795144727, 3, [3, 4, 7, 9], 31⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound66 : checkSeedIndex localPlan66 localIndex66 = true :=
  index_of_summary_map localPlan66 (by decide +kernel)

private def localTags66 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 103257889454111929847157049310124636593054428187806924834, 3543948553070931052186332691743874057467150141980542007, 3927078284404075429324747538668223778752538846490595344,
  3454101369200710507898083741789298068919085883806449707, 3735513418747962489246745536482261420728886913973358613, 393186875067582425335560730582318449902561214029934166056, 3166787685120398980491610278098154595983251286963523584,
  103257889454111929847157049310124636593054428187806924834, 3065036388863752931763627308234756002340062635372446775, 2490341883395377105644600825320073059057979176714895393, 4214425582865943753947872057650424778259874019039772703,
  3166783300771589141527420619934846997176183750719635503, 103257889454111929847157049310124636593054428187806924834, 3160818821781011702013842772202515829038472749296256055, 103257889454111929847157049310124636593054428187806924834,
  3543948553069548484883124467976954430849254755037479991, 395006726607968604844176940641075347439906304332646514726, 2490341791983227038823718930229474970308422977087672349, 3166794992628583572080696653601474730867806039388979231,
  2969248200949289055636127150338221842371882187145609250, 393474225288913764887394084490519217478351857942712614944, 270588907524
]

private theorem localCoverage66 :
    indexedCliqueCoverage localPlan66 localIndex66 4433615277583 35183551868479 localTags66 = true := by decide +kernel

theorem localCovered66 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615277583 x) (upper : packedSubset x 35183551868479)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan66 localIndex66 localIndexSound66
    localCoverage66 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows66 kept (equal rfl ▸ correct) noClique absent

private def localKeys67 : List Nat := []

private def localRows67 : List SemanticReceipt := []

private theorem alignedRows67 :
    localRows67.map SemanticReceipt.core = localKeys67.map (fun c => c % 2^36) := by rfl

private def localPlan67 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[7]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide),
  batch0[58]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch2[0]'(by decide),
  batch2[10]'(by decide), batch2[13]'(by decide), batch2[49]'(by decide), batch3[58]'(by decide), batch3[60]'(by decide), batch3[63]'(by decide),
  batch4[12]'(by decide), batch4[14]'(by decide), batch6[1]'(by decide), batch6[25]'(by decide), batch6[26]'(by decide), batch7[27]'(by decide),
  batch7[39]'(by decide), batch11[3]'(by decide), batch11[43]'(by decide), batch11[58]'(by decide), batch12[35]'(by decide), batch12[36]'(by decide),
  batch12[55]'(by decide), batch13[33]'(by decide), batch15[2]'(by decide), batch15[44]'(by decide), batch16[2]'(by decide), batch16[3]'(by decide),
  batch16[25]'(by decide), batch16[54]'(by decide), batch16[56]'(by decide), batch17[27]'(by decide), batch17[39]'(by decide), batch18[8]'(by decide),
  batch19[26]'(by decide), batch24[39]'(by decide), batch24[41]'(by decide), batch24[43]'(by decide), batch25[30]'(by decide), batch34[27]'(by decide),
  batch34[29]'(by decide), batch36[7]'(by decide), batch36[8]'(by decide), batch37[20]'(by decide), batch37[21]'(by decide), batch37[24]'(by decide),
  batch37[52]'(by decide), batch37[53]'(by decide), batch37[57]'(by decide), batch38[22]'(by decide), batch38[23]'(by decide), batch38[38]'(by decide),
  batch46[36]'(by decide), batch47[13]'(by decide), batch47[14]'(by decide), batch47[16]'(by decide), batch52[9]'(by decide), batch52[41]'(by decide),
  batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys67.contains
  exactCore := true

private def localIndex67 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615276815, 3, [3, 4, 8, 9], 19⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433682383639, 3, [0, 3, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩,
  ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨4433615275799, 3, [3, 4, 8, 9], 19⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩, ⟨4433615537687, 3, [4, 7, 8, 9], 29⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩,
  ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433632054039, 3, [3, 4, 6, 8], 27⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433648829975, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435779537431, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4436836502287, 3, [2, 3, 8, 9], 27⟩, ⟨4437910244119, 3, [3, 7, 8, 9], 31⟩,
  ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450795146007, 3, [0, 3, 7, 8], 23⟩,
  ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩, ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4571054229015, 2, [3, 4, 7, 8, 9], 20⟩,
  ⟨4433615283991, 3, [0, 3, 4, 8], 27⟩, ⟨4433632054047, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054071, 3, [3, 4, 6, 8], 31⟩, ⟨4433632060951, 3, [0, 4, 6, 8], 35⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩,
  ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4436903611151, 3, [2, 3, 6, 8], 27⟩, ⟨4437977352983, 3, [3, 6, 7, 8], 31⟩, ⟨4442205211407, 3, [3, 4, 8, 9], 25⟩, ⟨4442205211447, 3, [3, 4, 8, 9], 23⟩, ⟨4442205210391, 3, [3, 4, 8, 9], 25⟩,
  ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442205472279, 3, [4, 7, 8], 30⟩, ⟨4442238765623, 3, [4, 6, 7, 8], 31⟩, ⟨4442238764567, 3, [4, 6, 7, 8], 33⟩, ⟨4442272320271, 3, [3, 4, 6, 8], 25⟩,
  ⟨4433682392855, 3, [3, 4, 6, 8], 31⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩, ⟨4433715939895, 3, [3, 4, 6, 8], 33⟩, ⟨4433715938839, 3, [3, 4, 6, 8], 33⟩, ⟨4442272319255, 3, [3, 4, 6, 8], 25⟩, ⟨4450795144983, 3, [3, 4, 7, 8], 31⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound67 : checkSeedIndex localPlan67 localIndex67 = true :=
  index_of_summary_map localPlan67 (by decide +kernel)

private def localTags67 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 3448164750129691415191268804511994843291852731731542049, 2975266665293942938350469215770449385419794181615783989, 392324860940259635112911794244498029961141692275013779488,
  392324878387714552125775846004978479938091419688801144870, 394623626174505336816380110409430330831835550699346333704, 392324868157203090809455418579184650922956779938586497043, 393851406617350617076834546843642606874611557650337894436,
  2394559359065967588076268295116050278148517819501252608, 2394559359065967566777466264508044343358718448641900570, 392420722294442313048500280616371546106865013883645394970, 395096559244304151795560212178092903362709749555821285386,
  3735513418747962489246745536482261420735642373546512384, 397113947505911650660815564260275856597627936775982153768, 395294138279918694755357095368061989148431796463617052699, 3256601254607680139049144342970379948134174312877658160,
  3160818821779622329057784860261778303065467086334525476, 1730071654547606558779336358175589740075442021521948706, 393953149145401665910311069411317521485935894782985895955, 3160818821779622307883271846162057882137265992555626500,
  3262589117447439666634481473160096352069169004432064546, 396826598745325107047233163192748915955643075638093611044, 398646407969355599395631592438201484351025179242526670879, 3065036388863757355590167295456352581430146752198545475,
  392708031594866540163071760800197050246965522141951426593, 395581397888124835761220062794946191106084278307508453395, 392324849157681805507717481931281825612425397057728942134, 21438261939873694608203910822819100889096
]

private theorem localCoverage67 :
    indexedCliqueCoverage localPlan67 localIndex67 4433615277831 35183551868735 localTags67 = true := by decide +kernel

theorem localCovered67 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615277831 x) (upper : packedSubset x 35183551868735)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan67 localIndex67 localIndexSound67
    localCoverage67 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows67 kept (equal rfl ▸ correct) noClique absent

private def localKeys68 : List Nat := []

private def localRows68 : List SemanticReceipt := []

private theorem alignedRows68 :
    localRows68.map SemanticReceipt.core = localKeys68.map (fun c => c % 2^36) := by rfl

private def localPlan68 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide),
  batch0[27]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch2[0]'(by decide),
  batch2[3]'(by decide), batch2[12]'(by decide), batch2[48]'(by decide), batch3[55]'(by decide), batch4[12]'(by decide), batch4[14]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[63]'(by decide), batch7[51]'(by decide), batch10[52]'(by decide),
  batch10[55]'(by decide), batch10[57]'(by decide), batch11[57]'(by decide), batch12[36]'(by decide), batch13[45]'(by decide), batch14[21]'(by decide),
  batch15[44]'(by decide), batch15[46]'(by decide), batch15[59]'(by decide), batch16[55]'(by decide), batch17[27]'(by decide), batch18[8]'(by decide),
  batch19[22]'(by decide), batch19[23]'(by decide), batch20[43]'(by decide), batch25[22]'(by decide), batch25[24]'(by decide), batch35[41]'(by decide),
  batch37[23]'(by decide), batch40[32]'(by decide), batch46[33]'(by decide), batch46[34]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys68.contains
  exactCore := true

private def localIndex68 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩,
  ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨4433615275671, 3, [3, 4, 8, 9], 17⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩, ⟨4433682385551, 3, [3, 4, 6, 8], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762760343, 3, [0, 6, 7], 26⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩, ⟨4437910244119, 3, [3, 7, 8, 9], 31⟩, ⟨4437977350799, 3, [3, 6, 7, 8], 31⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩,
  ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩, ⟨4571054229015, 2, [3, 4, 7, 8, 9], 20⟩,
  ⟨4433615275703, 3, [3, 4, 8, 9], 27⟩, ⟨4433615275927, 3, [3, 4, 8, 9], 27⟩, ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4437910242967, 3, [3, 7, 8, 9], 21⟩,
  ⟨4442205210263, 3, [3, 4, 6, 7], 33⟩, ⟨4450795144855, 3, [3, 4, 7, 8], 33⟩, ⟨4433682384567, 3, [3, 4, 6, 8], 27⟩, ⟨4433682384791, 3, [3, 4, 6, 8], 27⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound68 : checkSeedIndex localPlan68 localIndex68 = true :=
  index_of_summary_map localPlan68 (by decide +kernel)

private def localTags68 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 392420628758316608415041104850061288535272004363590107168, 396443426630064000448835728502893234700957496448110301219, 3927078284404075429324747538668223777602414632609845279,
  3448164658741251883430647395814093787450621422723993614, 393953150606814093454621950728544032480187368867153444901, 3256601254607680139049144342970379946981235082675228710, 395294101742199367750160956212738410740060040930070364196,
  1245159934550960424001622266641591920090102516013797399, 393282658870722986044191448823250768851039236362828185618, 394336277414320217505397262361855570257756853626281463817, 3065036388862362857052744223633632371287078262685437959,
  393282658870722986044191773109045178787945555837600268321, 484897104690398888949133944688692292569837027593097225, 392606253990397082379418389884082905435939304982262710285, 2975208205139236512968608887724868588897414065857040384,
  478972085685111491739883613380192912434424802989051926, 395862807014737096203429877316777312451129125616902864909, 2975231589187743059673005694761214694407665017380605952, 1724076483106915354918205411057173866060711672560488493,
  393186888220538257729064327601872160169510194988422004755, 393091124696535740468540017865064302258868404781668438045, 2969248110027757063383897408405769394586800503757672469, 392606253990397082400670783706532530528492403645474734112,
  392899540922523789278892386315895306757199997553613541386, 3160818821779622307883271846162057882137265992821379077, 393186873605521884420035145569972041539543652586792157218, 392707976056577766991495083079813334290676751358270902301,
  78
]

private theorem localCoverage68 :
    indexedCliqueCoverage localPlan68 localIndex68 4433615277703 35183551868863 localTags68 = true := by decide +kernel

theorem localCovered68 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615277703 x) (upper : packedSubset x 35183551868863)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan68 localIndex68 localIndexSound68
    localCoverage68 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows68 kept (equal rfl ▸ correct) noClique absent

private def localKeys69 : List Nat := []

private def localRows69 : List SemanticReceipt := []

private theorem alignedRows69 :
    localRows69.map SemanticReceipt.core = localKeys69.map (fun c => c % 2^36) := by rfl

private def localPlan69 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group55_sharedEarTable
  accepted := localKeys69.contains
  exactCore := true

private def localIndex69 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound69 : checkSeedIndex localPlan69 localIndex69 = true :=
  index_of_summary_map localPlan69 (by decide +kernel)

private def localTags69 : Array Nat :=
  #[
  425204711431
]

private theorem localCoverage69 :
    indexedCliqueCoverage localPlan69 localIndex69 4433615277639 35183551868927 localTags69 = true := by decide +kernel

theorem localCovered69 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615277639 x) (upper : packedSubset x 35183551868927)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan69 localIndex69 localIndexSound69
    localCoverage69 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows69 kept (equal rfl ▸ correct) noClique absent

private def localKeys70 : List Nat := []

private def localRows70 : List SemanticReceipt := []

private theorem alignedRows70 :
    localRows70.map SemanticReceipt.core = localKeys70.map (fun c => c % 2^36) := by rfl

private def localPlan70 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group55_sharedEarTable
  accepted := localKeys70.contains
  exactCore := true

private def localIndex70 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound70 : checkSeedIndex localPlan70 localIndex70 = true :=
  index_of_summary_map localPlan70 (by decide +kernel)

private def localTags70 : Array Nat :=
  #[
  87
]

private theorem localCoverage70 :
    indexedCliqueCoverage localPlan70 localIndex70 4433615281671 35183551873023 localTags70 = true := by decide +kernel

theorem localCovered70 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615281671 x) (upper : packedSubset x 35183551873023)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan70 localIndex70 localIndexSound70
    localCoverage70 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows70 kept (equal rfl ▸ correct) noClique absent

private def localKeys71 : List Nat := []

private def localRows71 : List SemanticReceipt := []

private theorem alignedRows71 :
    localRows71.map SemanticReceipt.core = localKeys71.map (fun c => c % 2^36) := by rfl

private def localPlan71 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group55_sharedEarTable
  accepted := localKeys71.contains
  exactCore := true

private def localIndex71 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound71 : checkSeedIndex localPlan71 localIndex71 = true :=
  index_of_summary_map localPlan71 (by decide +kernel)

private def localTags71 : Array Nat :=
  #[
  46
]

private theorem localCoverage71 :
    indexedCliqueCoverage localPlan71 localIndex71 4433615405575 35183551996455 localTags71 = true := by decide +kernel

theorem localCovered71 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615405575 x) (upper : packedSubset x 35183551996455)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan71 localIndex71 localIndexSound71
    localCoverage71 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows71 kept (equal rfl ▸ correct) noClique absent

private def localKeys72 : List Nat := [4433615405591, 4433615667735, 4433615929879, 4433616192023, 4433632182807, 4433682514455, 4442205340183, 4450795274775, 4450795799063, 4459385209367, 4571054359063, 22025801450007, 22034391384599, 22042981319191, 22051571253783]

private def localRows72 : List SemanticReceipt := [(ofOriginal (liftPart3_0[2]'(by decide))), (ofCompact SevenBitmap.row1252 SevenBitmap.bank1252 SevenBitmap.checked1252), (ofCompact SevenBitmap.row1289 SevenBitmap.bank1289 SevenBitmap.checked1289), (ofCompact SevenBitmap.row1304 SevenBitmap.bank1304 SevenBitmap.checked1304), (ofCompact SevenBitmap.row244 SevenBitmap.bank244 SevenBitmap.checked244), (ofCompact SevenBitmap.row344 SevenBitmap.bank344 SevenBitmap.checked344), (ofOriginal (liftPart50_2[1]'(by decide))), (ofCompact SevenBitmap.row1135 SevenBitmap.bank1135 SevenBitmap.checked1135), (ofCompact SevenBitmap.row1160 SevenBitmap.bank1160 SevenBitmap.checked1160), (ofCompact SevenBitmap.row1237 SevenBitmap.bank1237 SevenBitmap.checked1237), (ofOriginal (liftPart3_0[2]'(by decide))), (ofOriginal (liftPart3_0[2]'(by decide))), (ofOriginal (liftPart50_2[1]'(by decide))), (ofCompact SevenBitmap.row1135 SevenBitmap.bank1135 SevenBitmap.checked1135), (ofCompact SevenBitmap.row1237 SevenBitmap.bank1237 SevenBitmap.checked1237)]

private theorem alignedRows72 :
    localRows72.map SemanticReceipt.core = localKeys72.map (fun c => c % 2^36) := by rfl

private def localPlan72 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[54]'(by decide), batch0[62]'(by decide), batch1[12]'(by decide),
  batch1[14]'(by decide), batch1[25]'(by decide), batch1[35]'(by decide), batch1[36]'(by decide), batch1[39]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[60]'(by decide), batch1[61]'(by decide), batch2[0]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide),
  batch2[18]'(by decide), batch2[34]'(by decide), batch2[35]'(by decide), batch2[37]'(by decide), batch2[40]'(by decide), batch6[31]'(by decide),
  batch6[39]'(by decide), batch7[44]'(by decide), batch8[16]'(by decide), batch8[32]'(by decide), batch8[38]'(by decide), batch11[46]'(by decide),
  batch11[53]'(by decide), batch11[62]'(by decide), batch12[57]'(by decide), batch13[39]'(by decide), batch13[47]'(by decide), batch14[6]'(by decide),
  batch15[10]'(by decide), batch15[33]'(by decide), batch15[50]'(by decide), batch16[28]'(by decide), batch16[61]'(by decide), batch17[20]'(by decide),
  batch17[21]'(by decide), batch17[31]'(by decide), batch25[63]'(by decide), batch53[51]'(by decide), batch53[56]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys72.contains
  exactCore := true

private def localIndex72 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648960023, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762889239, 3, [0, 7, 8, 9], 25⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910372887, 3, [5, 7, 8, 9], 31⟩, ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩,
  ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨22025801581079, 3, [0, 7, 8, 9], 15⟩, ⟨22025801843223, 3, [0, 7, 8, 9], 15⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨22163240272407, 3, [0, 4, 9], 14⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩,
  ⟨4433632707095, 3, [5, 7, 8, 9], 28⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩, ⟨4433716068887, 3, [4, 5, 6, 8], 27⟩, ⟨4435779666455, 3, [0, 4, 8], 26⟩,
  ⟨4434722701847, 3, [0, 5, 8], 23⟩, ⟨4435829998103, 2, [1, 4, 6, 7, 8], 25⟩, ⟨4437910635031, 3, [2, 5, 7, 8], 43⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4436903739927, 3, [3, 5, 7, 8], 29⟩, ⟨4440057856535, 2, [0, 3, 4, 5, 7], 24⟩,
  ⟨4442272449047, 3, [4, 7, 8, 9], 19⟩, ⟨4443279082007, 3, [0, 4, 7], 23⟩, ⟨4445426565655, 3, [5, 7, 8], 26⟩, ⟨4450795536919, 3, [0, 5, 7, 8], 15⟩, ⟨4450862383639, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4452942758423, 3, [0, 4, 5], 23⟩,
  ⟨4452942889495, 3, [0, 4, 5, 7], 30⟩, ⟨4455090242071, 3, [2, 5, 7, 8], 39⟩, ⟨4433649746455, 3, [0, 3, 5, 8], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨22025801843223, 3, [4, 5, 7, 9], 19⟩
]

private theorem localIndexSound72 : checkSeedIndex localPlan72 localIndex72 = true :=
  index_of_summary_map localPlan72 (by decide +kernel)

private def localTags72 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628758427078708843870067499551546216359384609980455, 392516433045940827583739702352398644760820311206534774822, 4501774342851750494954812324396248732581531631598178305,
  3735513418747962489247067445440258151035042394075628592, 393857341866131435058158492311096066323309811462333595688, 102677269929639658059424762214522442540137597930863595520, 396443426629951101224840755495197532708182732408305615921,
  3065036480408319798340503432154024659863382117461266470, 102868831872180991590831212129606719456109349036491931681, 3639730985919905700232289801247513546346855002075628592, 3256601254607680139049469341856938821024935209590657060,
  3160818913169465185221700116861369796755143645685022756, 3256601254607680139049144347927051624670607965170044958, 102774549030886074267435247084854703614435415947074666532, 3166774531605663321416088423796674305419648578107871250,
  2490341791984622877212251922952100888798266059198300194, 4214425582865943753947872057650424778259874019039772703, 3639730985921287927071723014176643047012971737685164079, 392420628758427078708844192446892822087806027514943897639,
  394815158886836915988292491150839575989188769795587182606, 392899578921298752300969974000387155427636678350377779226, 393186889681974382537568543721763611266661185569477431322, 2298771171732716203053239435634494304035031019990155297,
  3927078284404075429324747538668223777602414632341471257, 3454101369289913488557207149851581872186686756130390059, 392420628758427078708844193952223074100208906620931276837, 3262599347958899600739196613920994045194519137994412045,
  392324849157681805507717481931281825612424552568375087112, 3448164749616784462791756101659797450071262568466485260, 3160818821779622307883271851118729043324841642921299973, 102683215318300320172496014804421932379461558264448417826,
  3927078284404075429324747543578955646950096028359066673, 393186873605835476760831726749497726592352301936825597995, 75983304163622859968544
]

private theorem localCoverage72 :
    indexedCliqueCoverage localPlan72 localIndex72 4433615405591 35183551988247 localTags72 = true := by decide +kernel

theorem localCovered72 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615405591 x) (upper : packedSubset x 35183551988247)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan72 localIndex72 localIndexSound72
    localCoverage72 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows72 kept (equal rfl ▸ correct) noClique absent

private def localKeys73 : List Nat := [4433615413783, 4442205348375]

private def localRows73 : List SemanticReceipt := [(ofCompact SevenBitmap.row770 SevenBitmap.bank770 SevenBitmap.checked770), (ofCompact SevenBitmap.row1050 SevenBitmap.bank1050 SevenBitmap.checked1050)]

private theorem alignedRows73 :
    localRows73.map SemanticReceipt.core = localKeys73.map (fun c => c % 2^36) := by rfl

private def localPlan73 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[51]'(by decide), batch0[62]'(by decide),
  batch1[14]'(by decide), batch1[23]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[59]'(by decide), batch2[18]'(by decide),
  batch2[32]'(by decide), batch4[10]'(by decide), batch4[32]'(by decide), batch6[31]'(by decide), batch7[44]'(by decide), batch8[5]'(by decide),
  batch8[14]'(by decide), batch8[30]'(by decide), batch11[16]'(by decide), batch11[46]'(by decide), batch11[62]'(by decide), batch16[24]'(by decide),
  batch16[61]'(by decide), batch24[57]'(by decide), batch25[47]'(by decide), batch34[33]'(by decide), batch37[59]'(by decide), batch41[8]'(by decide),
  batch53[51]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys73.contains
  exactCore := true

private def localIndex73 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433648837143, 3, [4, 5, 6, 8], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩,
  ⟨22025801327127, 2, [4, 5, 6, 7, 9], 13⟩, ⟨4433615675927, 3, [0, 4, 5, 8], 15⟩, ⟨4433615938071, 3, [4, 5, 7, 8], 23⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433682522647, 3, [0, 4, 8, 9], 19⟩,
  ⟨4433682915863, 2, [4, 5, 6, 8], 26⟩, ⟨4433699168791, 3, [0, 4, 6, 8], 27⟩, ⟨4435762897431, 3, [0, 4, 5], 25⟩, ⟨4435779666455, 3, [0, 4, 8], 26⟩, ⟨4435829998103, 2, [1, 4, 6, 7, 8], 25⟩, ⟨4450795282967, 2, [4, 5, 7, 8, 9], 21⟩,
  ⟨4450862383639, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4433632584215, 3, [0, 4, 5], 32⟩, ⟨4433648968215, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4435762897431, 3, [0, 4, 7, 8], 37⟩, ⟨4442205479447, 3, [0, 4, 7], 30⟩, ⟨4450795545111, 2, [0, 4, 5, 7, 8], 23⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound73 : checkSeedIndex localPlan73 localIndex73 = true :=
  index_of_summary_map localPlan73 (by decide +kernel)

private def localTags73 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628758270973492454477451076771945782788236050432039, 3927078284404075429324747538668298727873974365807710218, 3454101369223011252961614725829837117516408191967821867,
  393947190511724913048740857324629737299649209948526612503, 392420669680450271371590817153142175476644657039422394369, 3256601254607680139049144347898037202084264653784879114, 394144714010188036516306950506630327218407732557824327716,
  394048911116359358158905783855528347515047586037929349136, 3543948553069548463693038366298161444731910338169606170, 393282656038306724354297543734256112741317335244140380198, 57188783501686542302868742799226757255168
]

private theorem localCoverage73 :
    indexedCliqueCoverage localPlan73 localIndex73 4433615413783 35183551996439 localTags73 = true := by decide +kernel

theorem localCovered73 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615413783 x) (upper : packedSubset x 35183551996439)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan73 localIndex73 localIndexSound73
    localCoverage73 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows73 kept (equal rfl ▸ correct) noClique absent

private def localKeys74 : List Nat := [4433615405623, 4433615413815, 4433615667767, 4433615929911, 4433632182839, 4442205340215, 4450795274807, 4450796061239]

private def localRows74 : List SemanticReceipt := [(ofCompact SevenBitmap.row757 SevenBitmap.bank757 SevenBitmap.checked757), (ofCompact SevenBitmap.row772 SevenBitmap.bank772 SevenBitmap.checked772), (ofCompact SevenBitmap.row1254 SevenBitmap.bank1254 SevenBitmap.checked1254), (ofCompact SevenBitmap.row1291 SevenBitmap.bank1291 SevenBitmap.checked1291), (ofCompact SevenBitmap.row246 SevenBitmap.bank246 SevenBitmap.checked246), (ofCompact SevenBitmap.row1045 SevenBitmap.bank1045 SevenBitmap.checked1045), (ofCompact SevenBitmap.row1137 SevenBitmap.bank1137 SevenBitmap.checked1137), (ofCompact SevenBitmap.row1169 SevenBitmap.bank1169 SevenBitmap.checked1169)]

private theorem alignedRows74 :
    localRows74.map SemanticReceipt.core = localKeys74.map (fun c => c % 2^36) := by rfl

private def localPlan74 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[54]'(by decide), batch0[62]'(by decide),
  batch1[14]'(by decide), batch1[23]'(by decide), batch1[25]'(by decide), batch1[36]'(by decide), batch1[39]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch4[10]'(by decide), batch4[32]'(by decide),
  batch6[31]'(by decide), batch6[32]'(by decide), batch7[44]'(by decide), batch7[63]'(by decide), batch8[14]'(by decide), batch8[16]'(by decide),
  batch8[32]'(by decide), batch8[38]'(by decide), batch11[12]'(by decide), batch11[46]'(by decide), batch11[62]'(by decide), batch12[57]'(by decide),
  batch13[39]'(by decide), batch13[47]'(by decide), batch14[6]'(by decide), batch15[50]'(by decide), batch16[24]'(by decide), batch16[28]'(by decide),
  batch16[54]'(by decide), batch17[21]'(by decide), batch17[31]'(by decide), batch17[37]'(by decide), batch21[24]'(by decide), batch24[57]'(by decide),
  batch25[43]'(by decide), batch25[47]'(by decide), batch25[63]'(by decide), batch27[9]'(by decide), batch34[33]'(by decide), batch34[40]'(by decide),
  batch37[47]'(by decide), batch37[53]'(by decide), batch38[44]'(by decide), batch39[56]'(by decide), batch41[8]'(by decide), batch41[14]'(by decide),
  batch43[35]'(by decide), batch47[8]'(by decide), batch51[5]'(by decide), batch51[39]'(by decide), batch52[57]'(by decide), batch53[51]'(by decide),
  batch55[50]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys74.contains
  exactCore := true

private def localIndex74 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433648960023, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4437910372887, 3, [5, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615675927, 3, [0, 4, 5, 8], 15⟩, ⟨4433615938071, 3, [4, 5, 7, 8], 23⟩,
  ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433632576055, 3, [5, 7, 8, 9], 28⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433682514487, 3, [4, 5, 8, 9], 19⟩, ⟨4433682915863, 2, [4, 5, 6, 8], 26⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩,
  ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩, ⟨4433716068887, 3, [4, 5, 6, 8], 27⟩, ⟨4435762889271, 3, [0, 4, 5], 23⟩, ⟨4435779666455, 3, [0, 4, 8], 26⟩, ⟨4435829998103, 2, [1, 4, 6, 7, 8], 25⟩, ⟨4437910635031, 3, [2, 5, 7, 8], 43⟩,
  ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4436903739927, 3, [3, 5, 7, 8], 29⟩, ⟨4440057856535, 2, [0, 3, 4, 5, 7], 24⟩, ⟨4445426565655, 3, [5, 7, 8], 26⟩, ⟨4450795282967, 2, [4, 5, 7, 8, 9], 21⟩, ⟨4450795536919, 3, [0, 5, 7, 8], 15⟩,
  ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4452942889495, 3, [0, 4, 5, 7], 30⟩, ⟨4455090242071, 3, [2, 5, 7, 8], 39⟩, ⟨4459385078327, 3, [0, 7, 8, 9], 27⟩, ⟨4433616192055, 3, [5, 7, 8, 9], 15⟩, ⟨4433632584215, 3, [0, 4, 5], 32⟩,
  ⟨4433648960055, 3, [1, 3, 8, 9], 27⟩, ⟨4433648968215, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433649746455, 3, [0, 3, 5, 8], 33⟩, ⟨4433682522679, 3, [4, 5, 6, 8], 23⟩, ⟨4435762897431, 3, [0, 4, 7, 8], 37⟩, ⟨4434722701879, 3, [0, 5, 8], 28⟩,
  ⟨4442205348407, 3, [4, 7, 8, 9], 19⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442272449079, 3, [4, 6, 7, 8], 31⟩, ⟨4443279082039, 3, [0, 4, 7], 28⟩, ⟨4450795545111, 2, [0, 4, 5, 7, 8], 23⟩, ⟨4450795799095, 3, [5, 7, 8, 9], 15⟩,
  ⟨4459385086519, 3, [0, 4, 6, 7], 27⟩, ⟨4433699299863, 3, [4, 5, 6, 8], 39⟩, ⟨4435763413527, 3, [0, 5, 7, 8], 37⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4450795807255, 2, [0, 4, 5, 7, 8], 24⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4725673050647, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound74 : checkSeedIndex localPlan74 localIndex74 = true :=
  index_of_summary_map localPlan74 (by decide +kernel)

private def localTags74 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516427199934278260091683459649570102288519108500062246, 4501769958324537076477600872235381652551118608592080897, 3639730985919905700024598956855308183617527768966762511,
  392420628758337875728050069558185866643393746101200224295, 395485672453817418314966985026964217936460194957894881293, 3639730985919905678927973802494241044053419961016713248, 3160818821779622329166821747436425106664890558685712405,
  396826594360329578660229427028600194762067709899898617890, 3831295851576018959288342646390428755272122105245274137, 392324863863262887996687768009844456557606150775845355561, 393378435548241624253322592064051747948088274095379189771,
  3448164658739854662753715032651046164477680089321639969, 393661360275089854303510906577253036127776881046645506085, 4214425582865943753947872057650424779403242880991563778, 3256601345439998601686376708768946407684918373033906229,
  3256601254607680139049468707997788212122654544042131492, 3065036388862362878315526601242303087303594553612304420, 392324856465189992162232395650939566511488482415900491809, 3160818821779622307883271846162133478050234120167559179,
  102683209472293770848884341989682601514329479640718245922, 3927078284404075429324747543578955646950096028358804529, 397018112457910995926006163663914194208041907129236062251, 3065036388863749869274250286035376589688549757350318109,
  2304756020491578492581802398775496380273482311456129057, 3927078284404075429324747538668223777602414632341471257, 3454101369289913488853167753875416989954466334934564907, 393661360275089854303510906577253036127776881046645506085,
  1819864853554389512601039427753646454272694187263266875, 3831295851576018959288342646390428755272122105245270040, 392324863863262887996687768009844456557606150775845355561, 393569998953490233576634638517069682215821744062404362276,
  395294128050031669596091503927660339805226219376219656192, 393378435548130120527329938943417621654632340819639210012, 2490341791984621175945802977200491078590499824962109474, 396251927532249178745135374973158398051768613053178839071,
  3735513418747962489246745536482261419576510792636825619, 393569998953490222012403080083732214956352337351025426472, 57188799079923996670444616459746157006848
]

private theorem localCoverage74 :
    indexedCliqueCoverage localPlan74 localIndex74 4433615405623 35183551996471 localTags74 = true := by decide +kernel

theorem localCovered74 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615405623 x) (upper : packedSubset x 35183551996471)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan74 localIndex74 localIndexSound74
    localCoverage74 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows74 kept (equal rfl ▸ correct) noClique absent

private def localKeys75 : List Nat := [4433615405599, 4433615413791, 4433615667743, 4433615929887, 4433632182815, 4442205340191, 4450795274783, 4450796061215, 22025801450015, 22042981319199]

private def localRows75 : List SemanticReceipt := [(ofOriginal (liftPart3_0[3]'(by decide))), (ofCompact SevenBitmap.row771 SevenBitmap.bank771 SevenBitmap.checked771), (ofCompact SevenBitmap.row1253 SevenBitmap.bank1253 SevenBitmap.checked1253), (ofCompact SevenBitmap.row1290 SevenBitmap.bank1290 SevenBitmap.checked1290), (ofCompact SevenBitmap.row245 SevenBitmap.bank245 SevenBitmap.checked245), (ofCompact SevenBitmap.row1044 SevenBitmap.bank1044 SevenBitmap.checked1044), (ofCompact SevenBitmap.row1136 SevenBitmap.bank1136 SevenBitmap.checked1136), (ofCompact SevenBitmap.row1168 SevenBitmap.bank1168 SevenBitmap.checked1168), (ofOriginal (liftPart3_0[3]'(by decide))), (ofCompact SevenBitmap.row1136 SevenBitmap.bank1136 SevenBitmap.checked1136)]

private theorem alignedRows75 :
    localRows75.map SemanticReceipt.core = localKeys75.map (fun c => c % 2^36) := by rfl

private def localPlan75 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[54]'(by decide), batch0[62]'(by decide),
  batch1[14]'(by decide), batch1[23]'(by decide), batch1[25]'(by decide), batch1[36]'(by decide), batch1[39]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[54]'(by decide), batch2[18]'(by decide), batch2[32]'(by decide), batch2[34]'(by decide), batch2[35]'(by decide),
  batch2[37]'(by decide), batch4[10]'(by decide), batch4[32]'(by decide), batch6[31]'(by decide), batch6[39]'(by decide), batch7[44]'(by decide),
  batch7[62]'(by decide), batch8[14]'(by decide), batch8[16]'(by decide), batch8[32]'(by decide), batch8[38]'(by decide), batch11[11]'(by decide),
  batch11[46]'(by decide), batch11[62]'(by decide), batch12[57]'(by decide), batch13[39]'(by decide), batch13[47]'(by decide), batch14[6]'(by decide),
  batch15[50]'(by decide), batch16[24]'(by decide), batch16[28]'(by decide), batch16[53]'(by decide), batch16[61]'(by decide), batch17[21]'(by decide),
  batch17[31]'(by decide), batch19[16]'(by decide), batch21[23]'(by decide), batch24[57]'(by decide), batch25[44]'(by decide), batch25[47]'(by decide),
  batch25[63]'(by decide), batch27[8]'(by decide), batch34[33]'(by decide), batch34[39]'(by decide), batch37[46]'(by decide), batch37[52]'(by decide),
  batch38[43]'(by decide), batch39[55]'(by decide), batch41[8]'(by decide), batch41[13]'(by decide), batch43[34]'(by decide), batch43[41]'(by decide),
  batch47[8]'(by decide), batch51[5]'(by decide), batch51[39]'(by decide), batch52[57]'(by decide), batch53[51]'(by decide), batch53[56]'(by decide),
  batch53[57]'(by decide), batch55[38]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys75.contains
  exactCore := true

private def localIndex75 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433648960023, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4437910372887, 3, [5, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨22025801327127, 2, [4, 5, 6, 7, 9], 13⟩, ⟨22025801581079, 3, [0, 7, 8, 9], 15⟩, ⟨22025801843223, 3, [0, 7, 8, 9], 15⟩,
  ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4433615675927, 3, [0, 4, 5, 8], 15⟩, ⟨4433615938071, 3, [4, 5, 7, 8], 23⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433632707095, 3, [5, 7, 8, 9], 28⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩,
  ⟨4433682514463, 3, [4, 5, 8, 9], 19⟩, ⟨4433682915863, 2, [4, 5, 6, 8], 26⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩, ⟨4433716068887, 3, [4, 5, 6, 8], 27⟩, ⟨4435762889247, 3, [1, 4, 5], 23⟩,
  ⟨4435779666455, 3, [0, 4, 8], 26⟩, ⟨4435829998103, 2, [1, 4, 6, 7, 8], 25⟩, ⟨4437910635031, 3, [2, 5, 7, 8], 43⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4436903739927, 3, [3, 5, 7, 8], 29⟩, ⟨4440057856535, 2, [0, 3, 4, 5, 7], 24⟩,
  ⟨4445426565655, 3, [5, 7, 8], 26⟩, ⟨4450795282967, 2, [4, 5, 7, 8, 9], 21⟩, ⟨4450795536919, 3, [0, 5, 7, 8], 15⟩, ⟨4450862252575, 3, [2, 6, 7, 8], 23⟩, ⟨4450862383639, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4452942889495, 3, [0, 4, 5, 7], 30⟩,
  ⟨4455090242071, 3, [2, 5, 7, 8], 39⟩, ⟨22034391253535, 3, [1, 6, 9], 16⟩, ⟨4433616192031, 3, [5, 7, 8, 9], 15⟩, ⟨4433632584215, 3, [0, 4, 5], 32⟩, ⟨4433648960031, 3, [1, 3, 8, 9], 27⟩, ⟨4433648968215, 2, [1, 3, 4, 6, 8], 28⟩,
  ⟨4433649746455, 3, [0, 3, 5, 8], 33⟩, ⟨4433682522655, 3, [4, 5, 6, 8], 23⟩, ⟨4435762897431, 3, [0, 4, 7, 8], 37⟩, ⟨4434722701855, 3, [1, 5, 8], 28⟩, ⟨4442205348383, 3, [4, 7, 8, 9], 19⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩,
  ⟨4442272449055, 3, [4, 6, 7, 8], 31⟩, ⟨4443279082015, 3, [1, 4, 7], 28⟩, ⟨4450795545111, 2, [0, 4, 5, 7, 8], 23⟩, ⟨4450795799071, 3, [5, 7, 8, 9], 15⟩, ⟨4459385086495, 3, [1, 4, 6, 7], 27⟩, ⟨4458311467551, 3, [1, 7, 8], 16⟩,
  ⟨4433699299863, 3, [4, 5, 6, 8], 39⟩, ⟨4435763413527, 3, [0, 5, 7, 8], 37⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4450795807255, 2, [0, 4, 5, 7, 8], 24⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨22025801843223, 3, [4, 5, 7, 9], 19⟩,
  ⟨22025801581079, 3, [4, 5, 7, 9], 19⟩, ⟨4708493705743, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound75 : checkSeedIndex localPlan75 localIndex75 = true :=
  index_of_summary_map localPlan75 (by decide +kernel)

private def localTags75 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 103251955757464366381309142349703808483994625101682442274, 3927078284404075429324747543578955646950096028358804535, 3262539426681677381262413454552396831630106003728236587,
  103349243628211222969104810151258851657988825006620344356, 4118641688536249953008549040916034467285892245605191694, 393085158846917672668757190860521262998224815978924347451, 3256601254607680160363849847612186261253803094775042048,
  2496336963267823894400408029152484435028189776435281956, 392324912002252210757701896376430632312459022483169738783, 3543948553069548463693038366298161445885975472308817932, 392516427200068084772992645614705169675057645357132873766,
  3448164658741241334505927837750090292957482062527139841, 3065036388862362857053069064062657216056646947460616200, 393947203665395756625269750598968570019693611056239869985, 3831295851576018959288664476114218324920091497198978102,
  392324863863262909094194517583405420850828464821637939241, 2969248201395297834472215395270519452652031709435465737, 2400548684834624708527967620195991145020271928348311584, 3256601345440002344724914638742863904971552681067741210,
  2490341791983227038922372808284152529812190698590961700, 4214425582865943753947872057650424778259874019039772703, 3639730985921287927066530717318108145599153822147543087, 392420719371439392285756357539004652851205999045368086567,
  392803796489474239573493901779361703132733023241572978701, 397209721169463660172935257635601127007644406904239620122, 3639730985919905678927973802494165374348972149926334469, 392420719371439392285756357459783743891859349226872373287,
  398544690287993423200344791680419497570549828423056887821, 396922338795185510844896586504576884533303273019151942710, 3543948553069548463693038366298161444731910337900711957, 392516427200068084772977068724129565192172053868145213478,
  397299525968892983342793941872144252904576501201255600129, 397012175747360937099907037367649457829071858954292760640, 3448164658739854662753715032651122146619615966660005928, 394527894894927314714669725844622241095890921928507002883,
  397113984042227446612144293074458740340586157138364661784, 3448164658739854662753715032651046163324477199933706265, 393661369044233482781241863158730925527972948218543996965, 16097220273726107217103592633911847516724377229103009856,
  63
]

private theorem localCoverage75 :
    indexedCliqueCoverage localPlan75 localIndex75 4433615405583 35183551996479 localTags75 = true := by decide +kernel

theorem localCovered75 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615405583 x) (upper : packedSubset x 35183551996479)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan75 localIndex75 localIndexSound75
    localCoverage75 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows75 kept (equal rfl ▸ correct) noClique absent

private def localKeys76 : List Nat := [4433615405847, 4433615405879, 4433615667991, 4433615668023, 4433615930135, 4571054359319]

private def localRows76 : List SemanticReceipt := [(ofOriginal (liftPart3_1[1]'(by decide))), (ofCompact SevenBitmap.row761 SevenBitmap.bank761 SevenBitmap.checked761), (ofCompact SevenBitmap.row1255 SevenBitmap.bank1255 SevenBitmap.checked1255), (ofCompact SevenBitmap.row1257 SevenBitmap.bank1257 SevenBitmap.checked1257), (ofCompact SevenBitmap.row1293 SevenBitmap.bank1293 SevenBitmap.checked1293), (ofOriginal (liftPart3_1[1]'(by decide)))]

private theorem alignedRows76 :
    localRows76.map SemanticReceipt.core = localKeys76.map (fun c => c % 2^36) := by rfl

private def localPlan76 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[54]'(by decide), batch0[62]'(by decide), batch1[12]'(by decide),
  batch1[14]'(by decide), batch1[23]'(by decide), batch1[35]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide),
  batch1[55]'(by decide), batch1[60]'(by decide), batch1[61]'(by decide), batch1[63]'(by decide), batch2[5]'(by decide), batch2[10]'(by decide),
  batch2[13]'(by decide), batch2[27]'(by decide), batch2[29]'(by decide), batch3[51]'(by decide), batch3[63]'(by decide), batch4[21]'(by decide),
  batch4[33]'(by decide), batch6[4]'(by decide), batch6[19]'(by decide), batch6[25]'(by decide), batch6[34]'(by decide), batch7[14]'(by decide),
  batch7[39]'(by decide), batch8[2]'(by decide), batch8[16]'(by decide), batch8[32]'(by decide), batch8[38]'(by decide), batch11[2]'(by decide),
  batch11[12]'(by decide), batch11[42]'(by decide), batch11[53]'(by decide), batch11[58]'(by decide), batch12[50]'(by decide), batch14[38]'(by decide),
  batch14[60]'(by decide), batch15[33]'(by decide), batch16[10]'(by decide), batch16[21]'(by decide), batch16[25]'(by decide), batch16[54]'(by decide),
  batch16[56]'(by decide), batch17[15]'(by decide), batch17[39]'(by decide), batch21[13]'(by decide), batch25[30]'(by decide), batch25[43]'(by decide),
  batch25[59]'(by decide), batch25[62]'(by decide), batch27[3]'(by decide), batch27[10]'(by decide), batch34[33]'(by decide), batch34[40]'(by decide),
  batch37[42]'(by decide), batch37[48]'(by decide), batch37[53]'(by decide), batch38[44]'(by decide), batch38[45]'(by decide), batch39[56]'(by decide),
  batch40[55]'(by decide), batch41[15]'(by decide), batch47[18]'(by decide), batch51[5]'(by decide), batch51[14]'(by decide), batch52[56]'(by decide),
  batch53[47]'(by decide), batch53[51]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys76.contains
  exactCore := true

private def localIndex76 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648960023, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762889239, 3, [0, 7, 8, 9], 25⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩,
  ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615414039, 3, [4, 5, 8, 9], 22⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩,
  ⟨4433616061207, 3, [5, 7, 8, 9], 15⟩, ⟨4433632060183, 3, [1, 3, 4, 8], 29⟩, ⟨4433632183063, 3, [4, 5, 8, 9], 24⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433649091351, 3, [0, 5, 8, 9], 23⟩,
  ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682514711, 3, [4, 5, 8, 9], 21⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩, ⟨4433716068887, 3, [4, 5, 6, 8], 27⟩, ⟨4435762766615, 3, [0, 4, 8], 26⟩,
  ⟨4435762889271, 3, [0, 4, 5], 23⟩, ⟨4435779535639, 3, [0, 7, 8], 26⟩, ⟨4434722701847, 3, [0, 5, 8], 23⟩, ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442205340439, 3, [0, 3, 8, 9], 21⟩,
  ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4443279082007, 3, [0, 4, 7], 23⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450795275031, 3, [0, 3, 7, 8], 15⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩,
  ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩, ⟨4451868885783, 3, [0, 3, 7, 8], 26⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4433615930167, 3, [5, 7, 8, 9], 19⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433648960055, 3, [1, 3, 8, 9], 27⟩,
  ⟨4433649484311, 3, [5, 7, 8, 9], 23⟩, ⟨4433649615639, 3, [0, 3, 5, 8], 33⟩, ⟨4433682514711, 3, [3, 4, 8, 9], 31⟩, ⟨4433682522903, 3, [0, 3, 4, 8], 31⟩, ⟨4435762897431, 3, [0, 4, 7, 8], 37⟩, ⟨4434722701879, 3, [0, 5, 8], 28⟩,
  ⟨4442205340471, 3, [0, 3, 8, 9], 27⟩, ⟨4441131606807, 3, [1, 3, 4, 8], 25⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442272449079, 3, [4, 6, 7, 8], 31⟩, ⟨4442272449303, 3, [4, 6, 7, 8], 31⟩, ⟨4443279082039, 3, [0, 4, 7], 28⟩,
  ⟨4450795275063, 3, [1, 3, 7, 8], 23⟩, ⟨4450795799319, 3, [3, 5, 7, 8], 23⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4435763413527, 3, [0, 5, 7, 8], 37⟩, ⟨4435779666455, 3, [0, 4, 5], 30⟩, ⟨4450795275063, 3, [0, 3, 7, 8], 25⟩,
  ⟨4571054490391, 3, [5, 7, 8, 9], 23⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound76 : checkSeedIndex localPlan76 localIndex76 = true :=
  index_of_summary_map localPlan76 (by decide +kernel)

private def localTags76 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683216779801957503398933008106765095744577920380960802, 394234546579308110786211940666559252992764930493519103025, 3927078284404075429324747543578955425589448687341339696,
  396245930899954951006461157175995642527767445215812321323, 396437490011238275963052068865948100218252939538040229888, 396156177253059248362486856297157574430132653242515460145, 3448164749594473530228904817995261994404809532086292519,
  3262555503755824062793969681951832603473792220906324005, 3256601254607680139049144347934305308715222652625944612, 2490341791984624578655240942623345709048297207681908772, 4214425582865943753947872057650424778259874019039772703,
  396156096870892909321510489638066981851906277675726274607, 393186889681974392746039551349917515167899408522792669190, 3256601254607680139049144342970379948136989011105615912, 102774549030863773522236716461713167896162767585568686116,
  3160818913325581971253106108111460061908637349635559442, 392708027210027100998978477633028492420126259505797529634, 393085158846919058979120028026562489148736259318280552474, 3448164749594473530239289411712331649661888155852935168,
  3160818821779622307883271851123564746605551955138842629, 102683216870632892697014161063581745620241354334239195170, 397592804132991108573372629122390065250752024897735754801, 394330311473871207345071530289627003267510386494719266843,
  1724076574831280639407314493282895589185047708098629632, 3735513418747962489246745536482261419576510792636825619, 393474217980914962503286538638287935798222830732724207656, 395767023120407402423805259012366836587512700684730503168,
  398359114746455712236068761741080713375550593189588045873, 3262555502909796007205262708422258797531865690434637864, 3160818821779622307883599855755060091265481192661909540, 395198331002141240127843265769001472351154319447296311330,
  397203744997588865289146545178035417325407220530748653592, 3065036388863759057105848312627971485862774484060147785, 1825865779589485737179842962038551484603431150411710497, 3831295851576018959288342646390428755272122105245270040,
  392324862401761274825848478083366134297592826559281692713, 396156174330011372210148958925182932042679541933920882734, 396156174329230846128325002239834017766221563562001305604, 3160818821779622307883271846162057882173031001538957371,
  394713419374316336651238687564110663771594440689062248482, 17686945271838
]

private theorem localCoverage76 :
    indexedCliqueCoverage localPlan76 localIndex76 4433615405831 35183551996727 localTags76 = true := by decide +kernel

theorem localCovered76 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615405831 x) (upper : packedSubset x 35183551996727)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan76 localIndex76 localIndexSound76
    localCoverage76 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows76 kept (equal rfl ▸ correct) noClique absent

private def localKeys77 : List Nat := [4433615405855, 4433615667999]

private def localRows77 : List SemanticReceipt := [(ofCompact SevenBitmap.row760 SevenBitmap.bank760 SevenBitmap.checked760), (ofCompact SevenBitmap.row1256 SevenBitmap.bank1256 SevenBitmap.checked1256)]

private theorem alignedRows77 :
    localRows77.map SemanticReceipt.core = localKeys77.map (fun c => c % 2^36) := by rfl

private def localPlan77 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[62]'(by decide), batch1[12]'(by decide), batch1[36]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[13]'(by decide), batch2[29]'(by decide), batch3[51]'(by decide),
  batch3[63]'(by decide), batch4[21]'(by decide), batch6[4]'(by decide), batch6[19]'(by decide), batch6[25]'(by decide), batch6[31]'(by decide),
  batch6[34]'(by decide), batch7[14]'(by decide), batch7[39]'(by decide), batch8[16]'(by decide), batch8[32]'(by decide), batch11[11]'(by decide),
  batch11[58]'(by decide), batch12[50]'(by decide), batch14[60]'(by decide), batch16[10]'(by decide), batch16[25]'(by decide), batch17[15]'(by decide),
  batch17[39]'(by decide), batch21[12]'(by decide), batch21[18]'(by decide), batch25[30]'(by decide), batch25[44]'(by decide), batch25[62]'(by decide),
  batch27[2]'(by decide), batch27[10]'(by decide), batch34[33]'(by decide), batch34[39]'(by decide), batch37[41]'(by decide), batch37[48]'(by decide),
  batch37[52]'(by decide), batch39[55]'(by decide), batch40[54]'(by decide), batch47[18]'(by decide), batch51[5]'(by decide), batch51[14]'(by decide),
  batch53[51]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys77.contains
  exactCore := true

private def localIndex77 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762889239, 3, [0, 7, 8, 9], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615414039, 3, [4, 5, 8, 9], 22⟩,
  ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433632060183, 3, [1, 3, 4, 8], 29⟩, ⟨4433632183063, 3, [4, 5, 8, 9], 24⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩,
  ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433649091351, 3, [0, 5, 8, 9], 23⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩, ⟨4435762889247, 3, [1, 4, 5], 23⟩,
  ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4451868885783, 3, [0, 3, 7, 8], 26⟩,
  ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4433615930143, 3, [5, 7, 8, 9], 19⟩, ⟨4433616061215, 3, [5, 7, 8, 9], 25⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433648960031, 3, [1, 3, 8, 9], 27⟩, ⟨4433649615639, 3, [0, 3, 5, 8], 33⟩,
  ⟨4433682514719, 3, [4, 5, 6, 8], 27⟩, ⟨4433682522903, 3, [0, 3, 4, 8], 31⟩, ⟨4435762897431, 3, [0, 4, 7, 8], 37⟩, ⟨4434722701855, 3, [1, 5, 8], 28⟩, ⟨4442205340447, 3, [1, 3, 8, 9], 27⟩, ⟨4441131606807, 3, [1, 3, 4, 8], 25⟩,
  ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4443279082015, 3, [1, 4, 7], 28⟩, ⟨4450795275039, 3, [1, 3, 7, 8], 25⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4435763413527, 3, [0, 5, 7, 8], 37⟩, ⟨4435779666455, 3, [0, 4, 5], 30⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound77 : checkSeedIndex localPlan77 localIndex77 = true :=
  index_of_summary_map localPlan77 (by decide +kernel)

private def localTags77 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 103257887992610292516254131106439803876771408531874381858, 395198274003733491118976434489372031135550446896555820087, 3065036388863760418006855172314958096304083341057986585,
  394719379376833725475138887148479627273447142654772117537, 392899530691877139201475322975131578654023265182028730407, 3065036388862362857053068826374542747076508964758294554, 396539207601278901931719413182406875262816067551316017185,
  392324894464232562765707946245511639817202947037016428549, 3065036388862362857052744228585468233876129576365920263, 393276736866266930249737973774590309751860412690284544033, 3160818912991069432249846839155460765941636925501146166,
  3160818821779622329037013850594407776234732927196594210, 2394559450344306378105359417416797456860711400851636258, 396730806081361178263366246478850252110988284583418462234, 3256601254607680139049144342970379946981252692304924675,
  394240484660038262500994962463063870815162531599247671332, 270852165645
]

private theorem localCoverage77 :
    indexedCliqueCoverage localPlan77 localIndex77 4433615405839 35183551996735 localTags77 = true := by decide +kernel

theorem localCovered77 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615405839 x) (upper : packedSubset x 35183551996735)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan77 localIndex77 localIndexSound77
    localCoverage77 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows77 kept (equal rfl ▸ correct) noClique absent

private def localKeys78 : List Nat := [4433615405719, 4433615405751, 4433615930007, 4442205340311, 4450795274903, 4450795799191]

private def localRows78 : List SemanticReceipt := [(ofCompact SevenBitmap.row758 SevenBitmap.bank758 SevenBitmap.checked758), (ofCompact SevenBitmap.row759 SevenBitmap.bank759 SevenBitmap.checked759), (ofCompact SevenBitmap.row1292 SevenBitmap.bank1292 SevenBitmap.checked1292), (ofCompact SevenBitmap.row1046 SevenBitmap.bank1046 SevenBitmap.checked1046), (ofCompact SevenBitmap.row1138 SevenBitmap.bank1138 SevenBitmap.checked1138), (ofCompact SevenBitmap.row1161 SevenBitmap.bank1161 SevenBitmap.checked1161)]

private theorem alignedRows78 :
    localRows78.map SemanticReceipt.core = localKeys78.map (fun c => c % 2^36) := by rfl

private def localPlan78 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[22]'(by decide), batch0[54]'(by decide), batch0[62]'(by decide),
  batch1[14]'(by decide), batch1[23]'(by decide), batch1[25]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide),
  batch1[61]'(by decide), batch1[63]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide), batch2[10]'(by decide), batch2[12]'(by decide),
  batch2[27]'(by decide), batch2[28]'(by decide), batch3[50]'(by decide), batch3[55]'(by decide), batch3[62]'(by decide), batch4[20]'(by decide),
  batch5[59]'(by decide), batch6[3]'(by decide), batch6[18]'(by decide), batch6[24]'(by decide), batch6[33]'(by decide), batch7[13]'(by decide),
  batch7[44]'(by decide), batch8[1]'(by decide), batch8[16]'(by decide), batch10[52]'(by decide), batch11[13]'(by decide), batch12[54]'(by decide),
  batch13[39]'(by decide), batch15[50]'(by decide), batch15[59]'(by decide), batch16[9]'(by decide), batch17[31]'(by decide), batch17[38]'(by decide),
  batch18[10]'(by decide), batch20[30]'(by decide), batch21[10]'(by decide), batch25[43]'(by decide), batch25[47]'(by decide), batch25[59]'(by decide),
  batch35[55]'(by decide), batch37[40]'(by decide), batch37[63]'(by decide), batch46[40]'(by decide), batch53[51]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys78.contains
  exactCore := true

private def localIndex78 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615536791, 3, [3, 4, 5, 7, 9], 33⟩, ⟨4433648960023, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4437910372887, 3, [5, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩,
  ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615413911, 3, [3, 4, 5, 8, 9], 25⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615544983, 2, [3, 4, 5, 6, 7], 30⟩, ⟨4433615807127, 2, [3, 4, 5, 6, 7], 29⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632060055, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632182935, 3, [3, 4, 5, 8], 27⟩, ⟨4433632313991, 3, [0, 3, 5], 30⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩, ⟨4433649091223, 3, [3, 5, 6, 7], 31⟩,
  ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433682514583, 3, [3, 4, 5, 6, 8], 27⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910504087, 3, [3, 5, 7], 31⟩,
  ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4445426565655, 3, [5, 7, 8], 26⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795152023, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4455090242071, 3, [2, 5, 7, 8], 39⟩, ⟨4459385078423, 2, [3, 4, 5, 7, 9], 21⟩,
  ⟨4571054359191, 3, [0, 3, 5, 8], 24⟩, ⟨4433615413943, 3, [0, 3, 4, 8], 31⟩, ⟨4433615930039, 3, [3, 5, 8, 9], 23⟩, ⟨4433648960055, 3, [1, 3, 8, 9], 27⟩, ⟨4433648968215, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433649484311, 3, [5, 7, 8, 9], 23⟩,
  ⟨4437910373047, 3, [3, 5, 7, 8], 39⟩, ⟨4442205340343, 3, [3, 7, 8, 9], 27⟩, ⟨4442205471383, 2, [2, 3, 4, 5, 7], 24⟩, ⟨4433682514615, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound78 : checkSeedIndex localPlan78 localIndex78 = true :=
  index_of_summary_map localPlan78 (by decide +kernel)

private def localTags78 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683215318300320172496014804421932379461558264448417826, 3927078284404075429324747543578956181905674165935998001, 3262539426726278871659474938512702146515303495325450283,
  102774549030841472777038185838571632177890119224062705700, 393085158846917672668757193074000364463579651764671090705, 392702034961701200433065786573279875429615420458119204864, 395294104666005460412853403214133583438834574338208436224,
  3543948553069548463693038366298161444731927977600352281, 392516431584439190252821207258138207561651700061614571558, 4501769958324537076477600872235381652551118608592015361, 3448164658741240653941194396923499580891759352262692883,
  3448164658739854662753715037610135102356125395491753992, 2490341791983227038948334767913161254472800836937322543, 395677251934445300691685284074595232292292855106977660959, 3448164658739854662753715032651046164479650435632009250,
  1730083346716809741754970747833788820745785346589986819, 396060302745024538697832066834336769936600156428792496147, 394432059847505091343237067936465861253816951670942466082, 3543948553069548463693038366298161444731910337900707853,
  392516430122937552921913096757594840017740149909352808486, 395294103204771441552239129121724932244727913191022727169, 396629054785171426623791339873559715900709387603265126426, 3160818821779622307883271851119938836141709314501513216,
  3065036388863759056918926259546017196607823069317431330, 394336280337858711413237493344336761989744847080701165601, 17682651611154
]

private theorem localCoverage78 :
    indexedCliqueCoverage localPlan78 localIndex78 4433615405703 35183551996599 localTags78 = true := by decide +kernel

theorem localCovered78 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615405703 x) (upper : packedSubset x 35183551996599)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan78 localIndex78 localIndexSound78
    localCoverage78 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows78 kept (equal rfl ▸ correct) noClique absent

private def localKeys79 : List Nat := []

private def localRows79 : List SemanticReceipt := []

private theorem alignedRows79 :
    localRows79.map SemanticReceipt.core = localKeys79.map (fun c => c % 2^36) := by rfl

private def localPlan79 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[19]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide),
  batch1[4]'(by decide), batch1[31]'(by decide), batch1[36]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch8[0]'(by decide),
  batch8[10]'(by decide), batch12[49]'(by decide), batch14[41]'(by decide), batch20[15]'(by decide), batch20[16]'(by decide), batch46[39]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys79.contains
  exactCore := true

private def localIndex79 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615405711, 3, [3, 5, 8, 9], 21⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433682514575, 3, [4, 5, 6, 8], 27⟩,
  ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4433615405727, 3, [3, 5, 8, 9], 27⟩, ⟨4433615405743, 3, [3, 5, 8, 9], 27⟩, ⟨4433682514575, 3, [3, 5, 6, 8], 39⟩
]

private theorem localIndexSound79 : checkSeedIndex localPlan79 localIndex79 = true :=
  index_of_summary_map localPlan79 (by decide +kernel)

private def localTags79 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 393378444317364336594827110565989081954009925739478122532, 392797815933006704137665024946519839641206720806940246042, 3160818821779622307883271851095759581872053859469824010,
  3065036388863751910849026131678200214664237404932800546, 392612193623905815737812047105320084750448339697709219873, 3448164658739854662753715032651046163324459491512881153, 2496307732610642459050374635534079844866738482204774402,
  393282661793726260727140640819028663770194327616926777375, 3256601254607680139049144342970455229296457483369123849, 3160818821779622329083743016951074346848385139651641380, 392420630219617538379683945906508096723268138188306382882,
  3448164658739854662753715032651046163324459491512877061, 2496307732610642459050373843252454702223362546764615682, 392324852080685080190666673134778095387789239730122522655, 3256601254607680139049144342970455229296457483369123849,
  3160818821779622329083743016951074236167920654444593188, 392420630219617538379683945906500843168347635663491039266, 63
]

private theorem localCoverage79 :
    indexedCliqueCoverage localPlan79 localIndex79 4433615405711 35183551996607 localTags79 = true := by decide +kernel

theorem localCovered79 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615405711 x) (upper : packedSubset x 35183551996607)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan79 localIndex79 localIndexSound79
    localCoverage79 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows79 kept (equal rfl ▸ correct) noClique absent

private def localKeys80 : List Nat := [4433615405975]

private def localRows80 : List SemanticReceipt := [(ofCompact SevenBitmap.row762 SevenBitmap.bank762 SevenBitmap.checked762)]

private theorem alignedRows80 :
    localRows80.map SemanticReceipt.core = localKeys80.map (fun c => c % 2^36) := by rfl

private def localPlan80 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[19]'(by decide), batch0[21]'(by decide),
  batch0[41]'(by decide), batch0[46]'(by decide), batch0[54]'(by decide), batch0[62]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide),
  batch1[36]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch1[63]'(by decide), batch2[4]'(by decide),
  batch2[12]'(by decide), batch2[28]'(by decide), batch3[57]'(by decide), batch3[62]'(by decide), batch5[61]'(by decide), batch7[13]'(by decide),
  batch8[0]'(by decide), batch8[1]'(by decide), batch8[10]'(by decide), batch8[16]'(by decide), batch10[55]'(by decide), batch12[49]'(by decide),
  batch12[50]'(by decide), batch14[38]'(by decide), batch14[41]'(by decide), batch15[63]'(by decide), batch17[39]'(by decide), batch18[10]'(by decide),
  batch20[15]'(by decide), batch20[16]'(by decide), batch20[31]'(by decide), batch21[14]'(by decide), batch21[15]'(by decide), batch25[53]'(by decide),
  batch46[38]'(by decide), batch46[39]'(by decide), batch52[50]'(by decide), batch53[51]'(by decide), batch56[52]'(by decide), batch56[53]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys80.contains
  exactCore := true

private def localIndex80 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615405711, 3, [3, 5, 8, 9], 21⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4433648960023, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩,
  ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615537047, 3, [3, 5, 7, 8], 25⟩, ⟨4433615544983, 2, [3, 4, 5, 6, 7], 30⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433649091223, 3, [3, 5, 6, 7], 31⟩,
  ⟨4433682514575, 3, [4, 5, 6, 8], 27⟩, ⟨4433682514583, 3, [3, 4, 5, 6, 8], 27⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442205340439, 3, [0, 3, 8, 9], 21⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4450795144087, 3, [0, 3, 7, 8], 23⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4571054359191, 3, [0, 3, 5, 8], 24⟩,
  ⟨4433615405727, 3, [3, 5, 8, 9], 27⟩, ⟨4433615405743, 3, [3, 5, 8, 9], 27⟩, ⟨4433615414167, 3, [0, 3, 4, 8], 31⟩, ⟨4433615929999, 3, [3, 5, 8, 9], 25⟩, ⟨4433615930263, 3, [3, 5, 8, 9], 15⟩, ⟨4433649353623, 3, [3, 5, 8, 9], 25⟩,
  ⟨4433682514839, 3, [3, 4, 5, 6, 8], 41⟩, ⟨4433682514575, 3, [3, 5, 6, 8], 39⟩, ⟨4450795275159, 3, [0, 3, 7, 8], 25⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4442205733399, 3, [0, 5, 7], 30⟩, ⟨4442205733391, 3, [1, 5, 7], 30⟩
]

private theorem localIndexSound80 : checkSeedIndex localPlan80 localIndex80 = true :=
  index_of_summary_map localPlan80 (by decide +kernel)

private def localTags80 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394138765608003992732564543977362358667645953446512820257, 395288122648458627064401005849362839007903451024312042544, 3448164658739854662753715037602881953272718190794772497,
  393852945669338761177064847994957306052318078975202557989, 3160818821779622307883271851117520818480375992113041408, 102683215409488067289287732830161484396320708462402338850, 2496331117127461932680556843883811012458025361184261169,
  394910972011645360422292548464362827600586568800344735775, 394527820357853183555263890961107600995197708979372494870, 393186914528171235456670239930983002697029002731902734358, 2298771080231360411963249400784649693121962291062247447,
  3448164749639080124866662175213820209197748227950641177, 3448164658739854662753715037601672695411428669678096395, 392899593536337432140065425131146501461717281172850937863, 395389854945306888715477967141861833875387999268594319384,
  393570019413352119578962627869650043919920589091403075613, 2394559359065967566777465155296843462754738741624770592, 393372501760831413820704837022733421575956645960516304922, 392989377875613554594007976640870558622898107494240686095,
  2304738483319346248843368707002489326292697875187830799, 395102539799881034205790195983351500722185742907692679193, 396826569514868648631153176009784417907043129379327184906, 2394559359065967566777140795197092194465028009817149469,
  393372501760831413820626952490627236647264350922034053146, 392989377875613554594007976640870558604451363420531134464, 2304738483297045503644838083842819720725830076061257728, 395102510569848282483491135798719359618277707816189427737,
  396730788543230019399527819973464487808977232761601003530, 6184752138698470771625011318813
]

private theorem localCoverage80 :
    indexedCliqueCoverage localPlan80 localIndex80 4433615405959 35183551996863 localTags80 = true := by decide +kernel

theorem localCovered80 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615405959 x) (upper : packedSubset x 35183551996863)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan80 localIndex80 localIndexSound80
    localCoverage80 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows80 kept (equal rfl ▸ correct) noClique absent

private def localKeys81 : List Nat := []

private def localRows81 : List SemanticReceipt := []

private theorem alignedRows81 :
    localRows81.map SemanticReceipt.core = localKeys81.map (fun c => c % 2^36) := by rfl

private def localPlan81 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide), batch2[55]'(by decide), batch3[41]'(by decide), batch3[55]'(by decide),
  batch3[56]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch6[61]'(by decide), batch8[1]'(by decide), batch8[16]'(by decide),
  batch10[52]'(by decide), batch10[53]'(by decide), batch13[39]'(by decide), batch14[16]'(by decide), batch15[59]'(by decide), batch15[60]'(by decide),
  batch20[14]'(by decide), batch21[11]'(by decide), batch35[55]'(by decide), batch35[56]'(by decide), batch46[37]'(by decide), batch56[52]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys81.contains
  exactCore := true

private def localIndex81 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615405655, 3, [3, 5, 8, 9], 21⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433682514583, 3, [3, 4, 5, 6, 8], 27⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4433615405687, 3, [3, 5, 8, 9], 27⟩, ⟨4433615929943, 3, [3, 5, 8, 9], 25⟩, ⟨4437910373047, 3, [3, 5, 7, 8], 39⟩, ⟨4437910372951, 3, [3, 5, 7, 8], 41⟩, ⟨4433682514519, 3, [3, 5, 6, 8], 39⟩, ⟨4442205733399, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound81 : checkSeedIndex localPlan81 localIndex81 = true :=
  index_of_summary_map localPlan81 (by decide +kernel)

private def localTags81 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377401466887, 393755625646047887396346004395867467340208662436246388762, 393180939818221790701302770019264346662108739842669088768, 2304741405854306282249277466809351143520541626607996928,
  394336246722986530395085715490582095950760697048266833945, 392420628758026697026027602560948010277685527628737089549, 2490341791983227017628437842842935560166728289420644366, 392324866695701453499732201249651882379674139943023673375,
  392324857926691629493134991153390821910127736967650349072, 2394559450143606136543362420235196631737102493684994050, 393474245749423770720657641374709701881096756732257828890, 393665812076559214121388256831561771390778900726945550347,
  24160437477216293242431268869743873560588
]

private theorem localCoverage81 :
    indexedCliqueCoverage localPlan81 localIndex81 4433615405639 35183551996927 localTags81 = true := by decide +kernel

theorem localCovered81 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615405639 x) (upper : packedSubset x 35183551996927)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan81 localIndex81 localIndexSound81
    localCoverage81 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows81 kept (equal rfl ▸ correct) noClique absent

private def localKeys82 : List Nat := [4433615409687, 4433615409719, 4433682518551, 4442205344279, 4450795278871]

private def localRows82 : List SemanticReceipt := [(ofCompact SevenBitmap.row767 SevenBitmap.bank767 SevenBitmap.checked767), (ofCompact SevenBitmap.row769 SevenBitmap.bank769 SevenBitmap.checked769), (ofCompact SevenBitmap.row345 SevenBitmap.bank345 SevenBitmap.checked345), (ofCompact SevenBitmap.row1049 SevenBitmap.bank1049 SevenBitmap.checked1049), (ofCompact SevenBitmap.row1139 SevenBitmap.bank1139 SevenBitmap.checked1139)]

private theorem alignedRows82 :
    localRows82.map SemanticReceipt.core = localKeys82.map (fun c => c % 2^36) := by rfl

private def localPlan82 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[28]'(by decide), batch0[43]'(by decide),
  batch0[54]'(by decide), batch0[62]'(by decide), batch1[14]'(by decide), batch1[23]'(by decide), batch1[36]'(by decide), batch1[39]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch1[58]'(by decide), batch2[10]'(by decide), batch2[16]'(by decide),
  batch2[27]'(by decide), batch3[54]'(by decide), batch4[23]'(by decide), batch4[35]'(by decide), batch6[22]'(by decide), batch6[31]'(by decide),
  batch6[36]'(by decide), batch7[1]'(by decide), batch7[20]'(by decide), batch7[44]'(by decide), batch7[63]'(by decide), batch8[5]'(by decide),
  batch8[13]'(by decide), batch8[32]'(by decide), batch8[38]'(by decide), batch11[15]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide),
  batch11[60]'(by decide), batch12[53]'(by decide), batch14[29]'(by decide), batch15[10]'(by decide), batch16[13]'(by decide), batch16[29]'(by decide),
  batch16[54]'(by decide), batch16[61]'(by decide), batch18[50]'(by decide), batch20[36]'(by decide), batch20[57]'(by decide), batch25[33]'(by decide),
  batch34[33]'(by decide), batch37[44]'(by decide), batch37[53]'(by decide), batch37[58]'(by decide), batch38[25]'(by decide), batch38[30]'(by decide),
  batch38[44]'(by decide), batch40[37]'(by decide), batch40[60]'(by decide), batch41[7]'(by decide), batch47[7]'(by decide), batch47[18]'(by decide),
  batch51[2]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys82.contains
  exactCore := true

private def localIndex82 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩,
  ⟨4433648960023, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩,
  ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615417879, 3, [0, 4, 8, 9], 16⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632186903, 3, [4, 5, 8, 9], 20⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩,
  ⟨4433632580119, 3, [5, 6, 7, 8], 31⟩, ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433682514487, 3, [4, 5, 8, 9], 19⟩, ⟨4433682522647, 3, [0, 4, 8, 9], 19⟩,
  ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩, ⟨4433716068887, 3, [4, 5, 6, 8], 27⟩, ⟨4435762893335, 3, [4, 7, 8], 26⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩,
  ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4442205221399, 3, [0, 3, 4, 9], 19⟩, ⟨4442272449047, 3, [4, 7, 8, 9], 19⟩, ⟨4450795155991, 2, [0, 4, 7, 8, 9], 21⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩,
  ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4450862383639, 2, [4, 5, 6, 7, 8], 22⟩, ⟨22025801454103, 3, [4, 5, 8, 9], 19⟩, ⟨4433615417911, 3, [0, 4, 8, 9], 24⟩, ⟨4433615680023, 3, [0, 4, 5, 8], 35⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩,
  ⟨4435762897431, 3, [0, 4, 7, 8], 37⟩, ⟨4441131602487, 3, [4, 7, 8, 9], 27⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩, ⟨4442238767671, 3, [4, 6, 7, 8], 31⟩, ⟨4441165156887, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442272449079, 3, [4, 6, 7, 8], 31⟩, ⟨4450795156023, 3, [1, 4, 7, 8], 24⟩, ⟨4450795278903, 3, [4, 5, 7, 8], 27⟩, ⟨4450795541015, 3, [4, 5, 7, 8], 39⟩, ⟨4433699172887, 3, [0, 4, 6, 8], 35⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩,
  ⟨4435762893335, 3, [4, 5, 8], 30⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound82 : checkSeedIndex localPlan82 localIndex82 = true :=
  index_of_summary_map localPlan82 (by decide +kernel)

private def localTags82 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683251855841253445068969896542750286537049662761992226, 3927078284404075429324747543578955683843584175778104369, 3262539426726278871659474938512702146522340369743216683,
  102774549031398991407001451417110025134706328261712216100, 3256601254607680160353463823289853324721938020828319761, 102774549031398991407001451417110025134706328261712216100, 396054373341939448645377784912636609821747184526130548753,
  3256601254607680139049469500316890682352686505331331133, 3065036388862362878362256163783304628653965833377546276, 392324860849694904176099759247474860726179248766657364001, 3256601254607680139049144342970455653575511944328450060,
  2298771171710415457979323857901064190369785659521237028, 395868815339826315606448120877898912437379865486049280025, 397209693399750608306635335735695105575359659010209288225, 3065036388862362857052744223633708076730104799834607653,
  392516431584440225710910329717608456530765590300723380257, 395958592370635330591730388223387732424250336690473734145, 3448164658739854662754040110734266544839631904390058045, 3543948553070945684193433428539352976467340822931963941,
  395773013907187064487443074758905638176905282531503833126, 3262556964411417004554568707060845271833728621223677999, 1724076575366497503335333754922601921491631432148516900, 3735513418747962489246745536482261419576510792636825619,
  393665779923523198270298965095742052056980951062054240296, 3160818821781018507765031010322445585628533001274527744, 397497078697210448827954434045638732385115294983287734306, 397305474371054733846494804685538196093577193704248315941,
  3639730985919905678927973802494165374348989892437151781, 395581451963887505278972736292219817907874176611662237718, 3448164658739854662753715032651046164479650457108545567, 2394559359067363426381724775820456328086715720399851524,
  398071757218642022047104968101854136625143311331024109594, 395868813877343445486809855255986508117100317923853602823, 3160818821779622307883271846162057883292456966737563683, 396922385563126390818948175452394094980117133427418071074,
  396826603129896939650858337231229402176893513029258313759, 3448164749616774275437820034853867367934518886250709017, 1409470935607059581016169414951191625863173
]

private theorem localCoverage82 :
    indexedCliqueCoverage localPlan82 localIndex82 4433615409671 35183552000567 localTags82 = true := by decide +kernel

theorem localCovered82 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615409671 x) (upper : packedSubset x 35183552000567)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan82 localIndex82 localIndexSound82
    localCoverage82 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows82 kept (equal rfl ▸ correct) noClique absent

private def localKeys83 : List Nat := [4433615409695]

private def localRows83 : List SemanticReceipt := [(ofCompact SevenBitmap.row768 SevenBitmap.bank768 SevenBitmap.checked768)]

private theorem alignedRows83 :
    localRows83.map SemanticReceipt.core = localKeys83.map (fun c => c % 2^36) := by rfl

private def localPlan83 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[28]'(by decide), batch0[43]'(by decide),
  batch0[62]'(by decide), batch1[36]'(by decide), batch1[39]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide),
  batch2[16]'(by decide), batch4[23]'(by decide), batch4[35]'(by decide), batch6[22]'(by decide), batch6[31]'(by decide), batch6[36]'(by decide),
  batch7[0]'(by decide), batch7[20]'(by decide), batch7[44]'(by decide), batch7[62]'(by decide), batch8[13]'(by decide), batch8[32]'(by decide),
  batch11[15]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide), batch11[60]'(by decide), batch12[53]'(by decide), batch16[29]'(by decide),
  batch16[61]'(by decide), batch18[50]'(by decide), batch20[35]'(by decide), batch20[57]'(by decide), batch25[33]'(by decide), batch34[33]'(by decide),
  batch37[43]'(by decide), batch37[52]'(by decide), batch38[24]'(by decide), batch38[43]'(by decide), batch40[36]'(by decide), batch40[59]'(by decide),
  batch47[7]'(by decide), batch47[18]'(by decide), batch51[2]'(by decide), batch53[51]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys83.contains
  exactCore := true

private def localIndex83 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632186903, 3, [4, 5, 8, 9], 20⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433632580119, 3, [5, 6, 7, 8], 31⟩,
  ⟨4433648833055, 3, [4, 5, 8, 9], 27⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433682514463, 3, [4, 5, 8, 9], 19⟩, ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩,
  ⟨4435762893335, 3, [4, 7, 8], 26⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩,
  ⟨4450862383639, 2, [4, 5, 6, 7, 8], 22⟩, ⟨22025801454103, 3, [4, 5, 8, 9], 19⟩, ⟨4433615417887, 3, [1, 4, 8, 9], 24⟩, ⟨4433615680023, 3, [0, 4, 5, 8], 35⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4435762897431, 3, [0, 4, 7, 8], 37⟩,
  ⟨4442205344287, 3, [4, 5, 8, 9], 19⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4442238767647, 3, [4, 6, 7, 8], 31⟩, ⟨4442272449055, 3, [4, 6, 7, 8], 31⟩, ⟨4450795155999, 3, [1, 4, 7, 8], 32⟩, ⟨4450795278879, 3, [4, 5, 7, 8], 27⟩,
  ⟨4433699172887, 3, [0, 4, 6, 8], 35⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4435762893335, 3, [4, 5, 8], 30⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound83 : checkSeedIndex localPlan83 localIndex83 = true :=
  index_of_summary_map localPlan83 (by decide +kernel)

private def localTags83 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 103257918684144676465215413383821290918714821306457784354, 3735513418747962489247070693774369681406594227005817911, 3256601254607680160306732443022497332306410021243916324,
  395006769059467485032468065531488789259001843855814623268, 395006767597519832797630559192449881865528553656855171099, 393755628569116676941446063946235948650545617388633264154, 2975233050644770393119688123366301619903953803535912961,
  392702034961701200433065786573279799759915493774149095447, 2490341791983227038891218472488658502866501712498987008, 392899594998240485606946213042498386570260144760842879007, 394815191040497346904397440371986951510629943232075595802,
  3256601254607680139049144342970379946981252679418777606, 2975247665661154250902246610782896489699808717010108452, 2400560376312503769730514021448448147227405882558054432, 392797815933006704137613102215618978907714428624279896090,
  21459228435301509287590286626201793007616
]

private theorem localCoverage83 :
    indexedCliqueCoverage localPlan83 localIndex83 4433615409679 35183552000575 localTags83 = true := by decide +kernel

theorem localCovered83 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615409679 x) (upper : packedSubset x 35183552000575)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan83 localIndex83 localIndexSound83
    localCoverage83 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows83 kept (equal rfl ▸ correct) noClique absent

private def localKeys84 : List Nat := []

private def localRows84 : List SemanticReceipt := []

private theorem alignedRows84 :
    localRows84.map SemanticReceipt.core = localKeys84.map (fun c => c % 2^36) := by rfl

private def localPlan84 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch1[58]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide), batch2[29]'(by decide),
  batch3[48]'(by decide), batch3[51]'(by decide), batch3[63]'(by decide), batch4[21]'(by decide), batch4[35]'(by decide), batch6[4]'(by decide),
  batch6[19]'(by decide), batch6[25]'(by decide), batch6[31]'(by decide), batch7[0]'(by decide), batch7[1]'(by decide), batch7[4]'(by decide),
  batch7[39]'(by decide), batch8[32]'(by decide), batch10[62]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide), batch11[58]'(by decide),
  batch12[50]'(by decide), batch14[26]'(by decide), batch14[60]'(by decide), batch16[10]'(by decide), batch16[25]'(by decide), batch16[54]'(by decide),
  batch16[56]'(by decide), batch17[39]'(by decide), batch20[27]'(by decide), batch20[28]'(by decide), batch25[30]'(by decide), batch27[2]'(by decide),
  batch27[3]'(by decide), batch27[10]'(by decide), batch34[33]'(by decide), batch37[48]'(by decide), batch37[52]'(by decide), batch37[53]'(by decide),
  batch37[58]'(by decide), batch38[24]'(by decide), batch38[25]'(by decide), batch38[27]'(by decide), batch38[44]'(by decide), batch38[45]'(by decide),
  batch40[54]'(by decide), batch40[60]'(by decide), batch40[62]'(by decide), batch47[17]'(by decide), batch51[2]'(by decide), batch53[51]'(by decide),
  batch55[29]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys84.contains
  exactCore := true

private def localIndex84 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩,
  ⟨4433615409943, 3, [4, 5, 8, 9], 14⟩, ⟨4433615414039, 3, [4, 5, 8, 9], 22⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632060183, 3, [1, 3, 4, 8], 29⟩,
  ⟨4433632183063, 3, [4, 5, 8, 9], 24⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433648833055, 3, [4, 5, 8, 9], 27⟩, ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩, ⟨4433648833303, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩, ⟨4435762762519, 3, [0, 4, 8], 26⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442205213463, 3, [3, 4, 8, 9], 23⟩, ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩,
  ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4433615409951, 3, [4, 5, 8, 9], 24⟩, ⟨4433615409975, 3, [4, 5, 8, 9], 18⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433682514719, 3, [4, 5, 6, 8], 27⟩,
  ⟨4433682514711, 3, [3, 4, 8, 9], 31⟩, ⟨4433682522903, 3, [0, 3, 4, 8], 31⟩, ⟨4435762897431, 3, [0, 4, 7, 8], 37⟩, ⟨4441131606807, 3, [1, 3, 4, 8], 25⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩,
  ⟨4442205475351, 3, [4, 7, 8], 30⟩, ⟨4442238767647, 3, [4, 6, 7, 8], 31⟩, ⟨4442238767671, 3, [4, 6, 7, 8], 31⟩, ⟨4442238767895, 3, [4, 6, 7, 8], 31⟩, ⟨4442272449079, 3, [4, 6, 7, 8], 31⟩, ⟨4442272449303, 3, [4, 6, 7, 8], 31⟩,
  ⟨4450795275039, 3, [1, 3, 7, 8], 25⟩, ⟨4450795278903, 3, [4, 5, 7, 8], 27⟩, ⟨4450795279127, 3, [4, 5, 7, 8], 29⟩, ⟨4433715942167, 3, [3, 4, 6, 8], 31⟩, ⟨4435762893335, 3, [4, 5, 8], 30⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4441131606807, 3, [0, 3, 4, 8], 31⟩
]

private theorem localIndexSound84 : checkSeedIndex localPlan84 localIndex84 = true :=
  index_of_summary_map localPlan84 (by decide +kernel)

private def localTags84 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393378452995720249100136195627892864901179406627478044705, 392324890079727650794386584382938584600519143132677342256, 397401288956896516295709557715440121769431160918078525477,
  397209683169239153795962246728670545828870670054047158302, 392324871080206365471261254986554316355522836984640573470, 2394559359066017269327800711815049947863724521731133445, 397880185045477715646880613790737251332423171127310745626,
  395198344155055239233082527662247832388792541715491328004, 3160818821779622307883271846162057883291049574673944604, 393947171603615778515651316731378136327797964949135032354, 3160818821779622307883271846162057882137283623662850072,
  392324855094253083407339454392321135650533016642521399330, 3256601254607680160483270694664170796932275624229343287, 3256601254607680139049469183395778310588581950081597476, 3065036388862362878492063189097400211966035323700772900,
  394713429513015619776592146942116060810580386906667876385, 3256601254607680139049144342970379947022348068968927262, 3160818821779622329042208761967798815248735993155747876, 10350354687368716882988275828562750926391656438749724706,
  3160818821779622307883271846162057882137265992555626500, 397880185045232395880256940922860542953471217866257989666, 392899530692010943672666506713980792963659172960430260255, 394042968559958853184129340222036320296744100719258112049,
  15714100772568540598181189103814254411020747668078268416, 395581397888124835761220062794946191106084278307508453395, 392324849157681805507717481931281825612424552680043450414, 2490341791983227017628762599101633231732114355764727814,
  396443490936537462908749852595825241434198014685054238751, 21459129781819658286615596155148177051688
]

private theorem localCoverage84 :
    indexedCliqueCoverage localPlan84 localIndex84 4433615409927 35183552000831 localTags84 = true := by decide +kernel

theorem localCovered84 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615409927 x) (upper : packedSubset x 35183552000831)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan84 localIndex84 localIndexSound84
    localCoverage84 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows84 kept (equal rfl ▸ correct) noClique absent

private def localKeys85 : List Nat := []

private def localRows85 : List SemanticReceipt := []

private theorem alignedRows85 :
    localRows85.map SemanticReceipt.core = localKeys85.map (fun c => c % 2^36) := by rfl

private def localPlan85 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch3[0]'(by decide), batch3[46]'(by decide), batch3[47]'(by decide),
  batch3[55]'(by decide), batch3[61]'(by decide), batch4[16]'(by decide), batch4[20]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide),
  batch6[2]'(by decide), batch7[20]'(by decide), batch8[1]'(by decide), batch8[13]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide),
  batch11[13]'(by decide), batch12[50]'(by decide), batch12[53]'(by decide), batch15[59]'(by decide), batch16[9]'(by decide), batch20[24]'(by decide),
  batch20[25]'(by decide), batch20[30]'(by decide), batch20[31]'(by decide), batch20[60]'(by decide), batch25[25]'(by decide), batch25[27]'(by decide),
  batch25[33]'(by decide), batch25[46]'(by decide), batch27[51]'(by decide), batch40[61]'(by decide), batch46[38]'(by decide), batch46[40]'(by decide),
  batch46[41]'(by decide), batch52[3]'(by decide), batch52[4]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys85.contains
  exactCore := true

private def localIndex85 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615286935, 2, [0, 3, 4, 8, 9], 21⟩, ⟨4433615409807, 3, [3, 4, 5, 8], 31⟩, ⟨4433615409815, 3, [3, 4, 5, 8, 9], 28⟩,
  ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615803031, 3, [3, 4, 5, 8], 27⟩, ⟨4433615807127, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433682514583, 3, [3, 4, 5, 6, 8], 27⟩, ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795152023, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4433615409823, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615409839, 3, [3, 4, 5, 8], 35⟩, ⟨4433615413943, 3, [0, 3, 4, 8], 31⟩, ⟨4433615414167, 3, [0, 3, 4, 8], 31⟩, ⟨4433615803063, 3, [3, 4, 5, 8], 31⟩, ⟨4433648833207, 3, [3, 5, 6, 8], 27⟩, ⟨4433648833431, 3, [3, 5, 6, 8], 27⟩,
  ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433648964247, 3, [3, 5, 6, 8], 27⟩, ⟨4433715942039, 3, [3, 4, 5, 6, 8], 39⟩, ⟨4450795278999, 2, [3, 4, 5, 7, 8], 23⟩, ⟨4433682514839, 3, [3, 4, 5, 6, 8], 41⟩, ⟨4433682514615, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4433682522775, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4441131602615, 3, [3, 4, 7, 8], 31⟩, ⟨4441131602839, 3, [3, 4, 7, 8], 27⟩
]

private theorem localIndexSound85 : checkSeedIndex localPlan85 localIndex85 = true :=
  index_of_summary_map localPlan85 (by decide +kernel)

private def localTags85 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 395485616916865319197970051875499176254545234743707893792, 393761571034528752452370007035014515125079377971501994004, 3256601254607680139049144342970379946981252649353744397,
  395772986138143045546855607684963021938571568394608508964, 3065036388862362857052744223633632371287922704795832350, 2969248201596007944139775082257433379226239184484302881, 389119056478764922061002526761612315670998592126980124,
  478972085685111491739885113763520858355022384356720645, 392797815933005318486713183262476694083891647372535660557, 393378482316496116963585512462472381597080908795111084032, 1724076483106915354918522085987684696717006293766176932,
  6184776241657004404736388108292
]

private theorem localCoverage85 :
    indexedCliqueCoverage localPlan85 localIndex85 4433615409799 35183552000959 localTags85 = true := by decide +kernel

theorem localCovered85 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615409799 x) (upper : packedSubset x 35183552000959)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan85 localIndex85 localIndexSound85
    localCoverage85 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows85 kept (equal rfl ▸ correct) noClique absent

private def localKeys86 : List Nat := []

private def localRows86 : List SemanticReceipt := []

private theorem alignedRows86 :
    localRows86.map SemanticReceipt.core = localKeys86.map (fun c => c % 2^36) := by rfl

private def localPlan86 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch2[55]'(by decide), batch3[56]'(by decide), batch20[26]'(by decide), batch44[26]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys86.contains
  exactCore := true

private def localIndex86 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615409751, 3, [3, 4, 5, 8], 31⟩, ⟨4433615409783, 3, [3, 4, 5, 8], 35⟩
]

private theorem localIndexSound86 : checkSeedIndex localPlan86 localIndex86 = true :=
  index_of_summary_map localPlan86 (by decide +kernel)

private def localTags86 : Array Nat :=
  #[
  392324846325264152397721317913501881431967342974133403655, 1309739940049905258499
]

private theorem localCoverage86 :
    indexedCliqueCoverage localPlan86 localIndex86 4433615409735 35183552001023 localTags86 = true := by decide +kernel

theorem localCovered86 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615409735 x) (upper : packedSubset x 35183552001023)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan86 localIndex86 localIndexSound86
    localCoverage86 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows86 kept (equal rfl ▸ correct) noClique absent

private def localKeys87 : List Nat := [4433615407639, 4433615669783, 4442205342231]

private def localRows87 : List SemanticReceipt := [(ofCompact SevenBitmap.row763 SevenBitmap.bank763 SevenBitmap.checked763), (ofCompact SevenBitmap.row1258 SevenBitmap.bank1258 SevenBitmap.checked1258), (ofCompact SevenBitmap.row1047 SevenBitmap.bank1047 SevenBitmap.checked1047)]

private theorem alignedRows87 :
    localRows87.map SemanticReceipt.core = localKeys87.map (fun c => c % 2^36) := by rfl

private def localPlan87 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[49]'(by decide), batch0[62]'(by decide), batch1[12]'(by decide),
  batch1[14]'(by decide), batch1[23]'(by decide), batch1[35]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide), batch1[59]'(by decide),
  batch1[60]'(by decide), batch2[0]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide), batch2[15]'(by decide), batch2[31]'(by decide),
  batch3[42]'(by decide), batch3[53]'(by decide), batch4[12]'(by decide), batch4[22]'(by decide), batch4[31]'(by decide), batch6[21]'(by decide),
  batch7[19]'(by decide), batch8[4]'(by decide), batch8[12]'(by decide), batch8[38]'(by decide), batch11[3]'(by decide), batch11[14]'(by decide),
  batch11[59]'(by decide), batch12[52]'(by decide), batch16[23]'(by decide), batch16[61]'(by decide), batch17[16]'(by decide), batch18[11]'(by decide),
  batch20[32]'(by decide), batch21[25]'(by decide), batch25[31]'(by decide), batch25[45]'(by decide), batch27[4]'(by decide), batch27[11]'(by decide),
  batch34[32]'(by decide), batch34[36]'(by decide), batch34[38]'(by decide), batch37[49]'(by decide), batch37[53]'(by decide), batch37[59]'(by decide),
  batch38[22]'(by decide), batch38[46]'(by decide), batch40[56]'(by decide), batch41[0]'(by decide), batch41[16]'(by decide), batch43[29]'(by decide),
  batch43[42]'(by decide), batch44[27]'(by decide), batch51[5]'(by decide), batch52[11]'(by decide), batch52[52]'(by decide), batch52[58]'(by decide),
  batch53[32]'(by decide), batch53[51]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys87.contains
  exactCore := true

private def localIndex87 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648830999, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762889239, 3, [0, 7, 8, 9], 25⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩,
  ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩,
  ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615415831, 3, [0, 3, 4, 8], 15⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615809047, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433615931927, 3, [3, 5, 7, 8, 9], 33⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682516503, 3, [3, 4, 8, 9], 19⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433716068887, 3, [4, 5, 6, 8], 27⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435762891287, 3, [0, 7, 8], 23⟩,
  ⟨4435829869079, 3, [0, 4, 6, 7], 30⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4450795276823, 3, [0, 3, 7, 8], 15⟩, ⟨4450862383639, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4452942629399, 3, [0, 3, 6, 7], 37⟩, ⟨4571054361111, 3, [3, 7, 8, 9], 18⟩,
  ⟨4433615415863, 3, [0, 3, 4, 8], 31⟩, ⟨4433616194071, 3, [3, 5, 7, 8], 23⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433648962071, 3, [0, 3, 8, 9], 23⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4433682524695, 2, [0, 3, 4, 8, 9], 22⟩,
  ⟨4435762891303, 3, [0, 4, 7], 26⟩, ⟨4435763022375, 3, [4, 7, 8], 30⟩, ⟨4435796314663, 2, [1, 3, 4, 6, 8], 26⟩, ⟨4442205350423, 2, [0, 3, 4, 8, 9], 22⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442205479447, 3, [0, 4, 7], 30⟩,
  ⟨4442238765623, 3, [4, 6, 7, 8], 31⟩, ⟨4442272451095, 3, [3, 4, 8, 9], 23⟩, ⟨4450795276855, 3, [3, 7, 8], 23⟩, ⟨4450795285015, 2, [0, 3, 4, 7, 8], 23⟩, ⟨4450795801111, 3, [3, 5, 7, 8], 23⟩, ⟨4459385080375, 3, [3, 4, 6, 7], 33⟩,
  ⟨4459385211415, 2, [0, 3, 7, 8, 9], 22⟩, ⟨4433615677991, 3, [0, 3, 4, 8], 35⟩, ⟨4435763413527, 3, [0, 5, 7, 8], 37⟩, ⟨4442272459287, 2, [0, 3, 4, 6, 8], 25⟩, ⟨4450795538983, 3, [3, 4, 7, 8], 39⟩, ⟨4450796063255, 2, [0, 3, 5, 7, 8], 24⟩,
  ⟨4459385342471, 3, [0, 3, 4, 7], 30⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound87 : checkSeedIndex localPlan87 localIndex87 = true :=
  index_of_summary_map localPlan87 (by decide +kernel)

private def localTags87 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683212395297045510690178397052266946895518952583331874, 3543948643656558388775800123416398120632417323087561777, 393761560894827316323946361784955871268643906332983230502,
  393947203665395756625269750598968570019693611056239874048, 3071022790334306858251522154388586434082107880029357104, 3543948553069548463693038371256041956010256105264185377, 395294103203701009504734644393575027862585879182521729062,
  3448164749572172785030374194853726276132161170580312094, 392797815933006704478045723524514380046055471524022849575, 3256601254607680139049144342970455579787409740991696896, 2298771171688114032195290046984883632943789638061260836,
  3927078284404075429324747538668223777602414632341471257, 3454101369267612743358676368253721125384800257583087659, 393852922217698091112560197277204383254511393820002091045, 395096556321278576048226752308552983383886754905900257341,
  3160818821779622329042206622812245766384927807660757026, 3071022790557295956110956604379205999502124754481184802, 395294069589163335921543381187503677705740294385309974561, 393186959834876711599487434551276344401952502990184583172,
  3065036388862362857052744223633708113623874409346895903, 102774549030841471415893141026555268410179804863058280481, 392995386199431646812320183835444459791506194954149040144, 395006757368056517734866043016520787872545111305604763676,
  3448164658739854662753715032651046163324477096852918310, 393852922217698091112492697418043430495340497367722229797, 394336278876490868685295581540481731034118606784613650493, 394042968559958853184129340222036320295581872909309837325,
  2969248201707520517531084675434258239157801499766165504, 394527865664760753076858919259027867309244846711939072032, 392324871080206365471261254986554316355522819250451582996, 394042968559958853184129340222036395467222260448892948538,
  6066785443245884796423108945954520633991708164100096
]

private theorem localCoverage87 :
    indexedCliqueCoverage localPlan87 localIndex87 4433615407623 35183551998519 localTags87 = true := by decide +kernel

theorem localCovered87 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615407623 x) (upper : packedSubset x 35183551998519)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan87 localIndex87 localIndexSound87
    localCoverage87 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows87 kept (equal rfl ▸ correct) noClique absent

private def localKeys88 : List Nat := []

private def localRows88 : List SemanticReceipt := []

private theorem alignedRows88 :
    localRows88.map SemanticReceipt.core = localKeys88.map (fun c => c % 2^36) := by rfl

private def localPlan88 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch0[62]'(by decide), batch1[6]'(by decide), batch1[48]'(by decide),
  batch1[50]'(by decide), batch3[52]'(by decide), batch6[20]'(by decide), batch8[3]'(by decide), batch12[51]'(by decide), batch15[2]'(by decide),
  batch16[22]'(by decide), batch17[47]'(by decide), batch17[55]'(by decide), batch18[1]'(by decide), batch34[27]'(by decide), batch37[52]'(by decide),
  batch37[54]'(by decide), batch37[56]'(by decide), batch43[59]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys88.contains
  exactCore := true

private def localIndex88 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762760207, 3, [1, 4, 7], 25⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4502334753295, 3, [3, 4, 8], 21⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩,
  ⟨4450795276815, 3, [4, 5, 7, 8], 27⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩,
  ⟨4442205473319, 3, [4, 7, 8], 26⟩, ⟨4442205473295, 3, [4, 7, 8], 30⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩
]

private theorem localIndexSound88 : checkSeedIndex localPlan88 localIndex88 = true :=
  index_of_summary_map localPlan88 (by decide +kernel)

private def localTags88 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 393186879451685924611003951078680922732676580543979126820, 393857355019846875717146575451451180187704986699827183642, 3448164658739854662753715032651046163324477015247556617,
  3256601254607680139049467598815602289059470626866335745, 1251149259561353755816588239349339538967526313801351204, 393569998861632065543327802483471786390401710636372525074, 3065036388863751230336215020699716243552511039597842444,
  392516418498541348174988823442566083577651722298593509409, 393474235518910922392318211034234269853742470818617098259, 393569998861632065543327802483471786391550146099446157330, 1819864762097626385850116159140151206915460605038759948,
  3262556964411415643425101023306991418335298894150828056, 3256601254607680139049467598815602289057500250488504356, 2298771171219792938420007971658363802851164246830546980, 393282679422555925373324928709212276358874337655230431257,
  393378442855572786832951388696463743959299439093753253904, 4996334536632444496868591800330
]

private theorem localCoverage88 :
    indexedCliqueCoverage localPlan88 localIndex88 4433615407631 35183551998527 localTags88 = true := by decide +kernel

theorem localCovered88 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615407631 x) (upper : packedSubset x 35183551998527)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan88 localIndex88 localIndexSound88
    localCoverage88 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows88 kept (equal rfl ▸ correct) noClique absent

private def localKeys89 : List Nat := [4433615407895, 4433615670039]

private def localRows89 : List SemanticReceipt := [(ofCompact SevenBitmap.row765 SevenBitmap.bank765 SevenBitmap.checked765), (ofCompact SevenBitmap.row1259 SevenBitmap.bank1259 SevenBitmap.checked1259)]

private theorem alignedRows89 :
    localRows89.map SemanticReceipt.core = localKeys89.map (fun c => c % 2^36) := by rfl

private def localPlan89 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch0[62]'(by decide),
  batch1[12]'(by decide), batch1[35]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide), batch2[4]'(by decide), batch2[13]'(by decide),
  batch2[29]'(by decide), batch3[42]'(by decide), batch3[52]'(by decide), batch3[63]'(by decide), batch4[12]'(by decide), batch4[21]'(by decide),
  batch4[31]'(by decide), batch6[20]'(by decide), batch6[21]'(by decide), batch7[14]'(by decide), batch7[19]'(by decide), batch8[3]'(by decide),
  batch8[12]'(by decide), batch10[58]'(by decide), batch12[50]'(by decide), batch12[51]'(by decide), batch13[34]'(by decide), batch14[38]'(by decide),
  batch15[2]'(by decide), batch16[2]'(by decide), batch16[3]'(by decide), batch16[25]'(by decide), batch17[15]'(by decide), batch17[39]'(by decide),
  batch17[47]'(by decide), batch17[55]'(by decide), batch18[1]'(by decide), batch18[7]'(by decide), batch20[32]'(by decide), batch20[33]'(by decide),
  batch21[20]'(by decide), batch25[23]'(by decide), batch27[4]'(by decide), batch27[6]'(by decide), batch34[27]'(by decide), batch34[36]'(by decide),
  batch34[38]'(by decide), batch37[52]'(by decide), batch37[53]'(by decide), batch37[54]'(by decide), batch37[56]'(by decide), batch38[22]'(by decide),
  batch43[59]'(by decide), batch47[18]'(by decide), batch51[1]'(by decide), batch51[5]'(by decide), batch52[48]'(by decide), batch53[46]'(by decide),
  batch53[51]'(by decide), batch55[31]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys89.contains
  exactCore := true

private def localIndex89 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435762889239, 3, [0, 7, 8, 9], 25⟩, ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩,
  ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩,
  ⟨4433615931927, 3, [3, 5, 7, 8, 9], 33⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433649091351, 3, [0, 5, 8, 9], 23⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4435762760471, 3, [0, 4, 7], 23⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4442205340439, 3, [0, 3, 8, 9], 21⟩,
  ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450795146007, 3, [0, 3, 7, 8], 23⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4451868885783, 3, [0, 3, 7, 8], 26⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4571054230295, 3, [3, 7, 8, 9], 20⟩, ⟨4433615415863, 3, [0, 3, 4, 8], 31⟩, ⟨4433615416087, 3, [0, 3, 4, 8], 31⟩,
  ⟨4433616063255, 3, [3, 5, 7, 8], 25⟩, ⟨4433648831255, 3, [0, 3, 8, 9], 23⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4433682516759, 3, [3, 4, 6, 8], 27⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4435763022375, 3, [4, 7, 8], 30⟩,
  ⟨4435796314663, 2, [1, 3, 4, 6, 8], 26⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442205473319, 3, [4, 7, 8], 26⟩, ⟨4442205473295, 3, [4, 7, 8], 30⟩, ⟨4442238765623, 3, [4, 6, 7, 8], 31⟩,
  ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4435762891303, 3, [0, 3, 4], 30⟩, ⟨4435763413527, 3, [0, 5, 7, 8], 37⟩, ⟨4450795277079, 3, [0, 3, 7, 8], 25⟩, ⟨4571054492423, 3, [3, 7, 8, 9], 23⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4442205473287, 3, [0, 4, 7, 9], 29⟩
]

private theorem localIndexSound89 : checkSeedIndex localPlan89 localIndex89 = true :=
  index_of_summary_map localPlan89 (by decide +kernel)

private def localTags89 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393468298808875166357032767152984098399812755080557494305, 3448164750062789179387988066493499064384028901683299376, 3262589118003572985980190265846096221686068546887286821,
  3448164658739854662753715037627060432772648380748136484, 3256601254609072255391919331012296140707845772612210731, 394240544672971537979425648198485200085979903703912939556, 393091177401247216994664101080123073827739293612561203224,
  3160818821779622307883271846162133478049952507755040794, 102683205087788858856175587378628103365480420672920616994, 395485616916909920688367113121782248688357799031579804721, 392324853542186717521694206463068972892976605927131058202,
  393186873605923297833608696781571475935587686442759491617, 392324853542186717500426236547282114533585010375535099938, 2490341791984621175686186549652470769623207525839147017, 396245904683957128436765594605425883548820163058154340383,
  3448164658739854662753715032651046163324459491512881167, 2496355963279716062578975412457904350324806770885660685, 396539277753758924923113616035991020498018321394250547231, 393564063703438262915892356776051848675701016933895770132,
  3448164658739854662753715037578703787367437176596926464, 396150125082764840247264891325731750602563634902777991181, 3065036388862362857052744223633632370134420636574879761, 394910976396328675292894506545624406257725969496069505057,
  395198319310218728708638165985124135241042407094851407918, 3160818821779622307883271846162133182901202899176394779, 3065036388863755994445122166521369666987583182454652962, 392707996517979815563554423965581585935775112306488377377,
  3448164658739854662753715032651046163324459491512881166, 2496325271522325001893987489367145533835402787567177731, 394527874433391464053530773980132977785757042410434592799, 392606253990397082379418389884082905435939304982530232339,
  3448164658739854662753715037600464433674037907303632932, 1245160026119179296962612856075450496167837557288341507, 392324849157681805507717481931281825611277524411463434258, 3065036388863755994445122087267819138647899416981278751,
  392707996517979815563549231668696454057585529241062211617, 395294054974212481600277872727355508134155764722099027987, 392324849157681805507717481931281825612424834103480291377, 21459129780948142453628622274039136522249
]

private theorem localCoverage89 :
    indexedCliqueCoverage localPlan89 localIndex89 4433615407879 35183551998783 localTags89 = true := by decide +kernel

theorem localCovered89 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615407879 x) (upper : packedSubset x 35183551998783)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan89 localIndex89 localIndexSound89
    localCoverage89 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows89 kept (equal rfl ▸ correct) noClique absent

private def localKeys90 : List Nat := [4433615407767, 4433615408023, 4442205342359]

private def localRows90 : List SemanticReceipt := [(ofCompact SevenBitmap.row764 SevenBitmap.bank764 SevenBitmap.checked764), (ofCompact SevenBitmap.row766 SevenBitmap.bank766 SevenBitmap.checked766), (ofCompact SevenBitmap.row1048 SevenBitmap.bank1048 SevenBitmap.checked1048)]

private theorem alignedRows90 :
    localRows90.map SemanticReceipt.core = localKeys90.map (fun c => c % 2^36) := by rfl

private def localPlan90 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[22]'(by decide),
  batch0[62]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide), batch2[4]'(by decide), batch2[12]'(by decide), batch2[28]'(by decide),
  batch3[42]'(by decide), batch3[44]'(by decide), batch3[55]'(by decide), batch3[57]'(by decide), batch4[12]'(by decide), batch4[31]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch7[13]'(by decide), batch7[19]'(by decide), batch8[1]'(by decide),
  batch8[12]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch10[57]'(by decide), batch11[13]'(by decide), batch12[50]'(by decide),
  batch12[52]'(by decide), batch14[38]'(by decide), batch15[59]'(by decide), batch16[25]'(by decide), batch17[38]'(by decide), batch17[39]'(by decide),
  batch18[10]'(by decide), batch20[20]'(by decide), batch20[21]'(by decide), batch20[56]'(by decide), batch25[22]'(by decide), batch25[23]'(by decide),
  batch25[45]'(by decide), batch26[7]'(by decide), batch27[4]'(by decide), batch37[55]'(by decide), batch40[57]'(by decide), batch46[38]'(by decide),
  batch47[18]'(by decide), batch52[2]'(by decide), batch52[48]'(by decide), batch52[53]'(by decide), batch53[51]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys90.contains
  exactCore := true

private def localIndex90 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615536791, 3, [3, 4, 5, 7, 9], 33⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩,
  ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615407759, 3, [3, 4, 5, 8], 31⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615537047, 3, [3, 5, 7, 8], 25⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615931927, 3, [3, 5, 7, 8, 9], 33⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433649091223, 3, [3, 5, 6, 7], 31⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682514583, 3, [3, 4, 5, 6, 8], 27⟩,
  ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762760343, 3, [0, 6, 7], 26⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩,
  ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4442205340439, 3, [0, 3, 8, 9], 21⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4459385078423, 2, [3, 4, 5, 7, 9], 21⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4571054359191, 3, [0, 3, 5, 8], 24⟩, ⟨4433615407775, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407791, 3, [3, 4, 5, 8], 35⟩, ⟨4433615669911, 3, [3, 5, 7, 8], 23⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433648831255, 3, [0, 3, 8, 9], 23⟩,
  ⟨4433648962071, 3, [0, 3, 8, 9], 23⟩, ⟨4433648831127, 3, [3, 5, 8, 9], 27⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4442205473415, 2, [2, 3, 4, 5, 7], 24⟩, ⟨4450795276951, 2, [3, 5, 7, 8, 9], 22⟩, ⟨4433682514839, 3, [3, 4, 5, 6, 8], 41⟩,
  ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4441131600567, 3, [3, 4, 7, 8], 31⟩, ⟨4450795277079, 3, [0, 3, 7, 8], 25⟩, ⟨4450795539095, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound90 : checkSeedIndex localPlan90 localIndex90 = true :=
  index_of_summary_map localPlan90 (by decide +kernel)

private def localTags90 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 3262539427416220086111475240074050262811652377308827659, 102774549030663066815449940853439346431708932332014862372,
  2496325271098611863808045046510661881598371066253938698, 392324906156245661434069454374303101317958177782761521183, 3256601254607680139049144342970455524453088481490374664, 394240496443372911034753026718325976230091901452476809252,
  395198339771553874024213274041531536892518462214112804883, 3448164658739854662753715032651046164477680076435361820, 1724076485360689882034580854661529581519803104895176709, 395389835945717306360712045024826223922585771170789326867,
  1245159934550960423996429969783057110914226986569044017, 1724076483106929646393377957518786470183058884526280717, 3735513418747962489246745536482261419576510792636825619, 395772961293328830668774021889511269837104188435523502120,
  395102544184096034453418823452972920084467553672056934400, 3262551118404879931108105046106199088187517541418995738, 2969248110027757084651872162102271355406244357807472676, 394432061309029023634413665250375652288440484969788276768,
  394815192502177391877203813808326392345512509840305623059, 395485638748692747418231970575683054008529556353924272134, 1724076483106915354918205411034204349271350778252824621, 6184793166618482950203098009613
]

private theorem localCoverage90 :
    indexedCliqueCoverage localPlan90 localIndex90 4433615407751 35183551998911 localTags90 = true := by decide +kernel

theorem localCovered90 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615407751 x) (upper : packedSubset x 35183551998911)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan90 localIndex90 localIndexSound90
    localCoverage90 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows90 kept (equal rfl ▸ correct) noClique absent

private def localKeys91 : List Nat := []

private def localRows91 : List SemanticReceipt := []

private theorem alignedRows91 :
    localRows91.map SemanticReceipt.core = localKeys91.map (fun c => c % 2^36) := by rfl

private def localPlan91 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch1[48]'(by decide), batch2[55]'(by decide),
  batch3[41]'(by decide), batch3[43]'(by decide), batch3[44]'(by decide), batch3[52]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide),
  batch5[60]'(by decide), batch5[62]'(by decide), batch6[61]'(by decide), batch6[62]'(by decide), batch8[3]'(by decide), batch10[53]'(by decide),
  batch12[50]'(by decide), batch12[51]'(by decide), batch12[52]'(by decide), batch14[16]'(by decide), batch15[60]'(by decide), batch18[4]'(by decide),
  batch20[17]'(by decide), batch20[18]'(by decide), batch20[19]'(by decide), batch20[21]'(by decide), batch20[22]'(by decide), batch21[16]'(by decide),
  batch27[5]'(by decide), batch34[26]'(by decide), batch37[17]'(by decide), batch46[37]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys91.contains
  exactCore := true

private def localIndex91 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615405655, 3, [3, 5, 8, 9], 21⟩, ⟨4433615407695, 3, [3, 4, 5, 8], 23⟩, ⟨4433615407759, 3, [3, 4, 5, 8], 31⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4571054228055, 2, [3, 5, 7, 8, 9], 20⟩,
  ⟨4433615407711, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407727, 3, [3, 4, 5, 8], 29⟩, ⟨4433615407735, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407791, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407951, 3, [3, 4, 5, 8], 25⟩, ⟨4433615931991, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433682514519, 3, [4, 5, 6, 8], 27⟩, ⟨4435762760263, 3, [3, 6, 7], 28⟩, ⟨4442205211215, 3, [3, 4, 6, 7], 33⟩, ⟨4433682514519, 3, [3, 5, 6, 8], 39⟩
]

private theorem localIndexSound91 : checkSeedIndex localPlan91 localIndex91 = true :=
  index_of_summary_map localPlan91 (by decide +kernel)

private def localTags91 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 392324875464711277485180864252897580533308065306497777695, 392324865234199816147649582171814985491545087068601585686, 393282696960575584573561455549954746019008597058121764868,
  3065036388862362857052744223633632370134420636575600645, 1251152182765333423018134758513739839218687763538182177, 287435080394577948498742846858996930126944930865807378, 3160818821779622307883271846162057882137265992555692036,
  394432026232876832531025177393088122859447882447281455138, 392707968749246602348981998973596254287798292056793747474, 392803764335902990540697417999725822004039766810133004322, 395000772426926579779383127350656737268653625295872725018,
  7381156177274423399922154276945395535595287787822059539, 2969248110027757063383897408405693854028420031537414152, 394330311473872597419642220645991730809855299922245517344, 393659844674742380969539753465248818706265835409283354624,
  395102510570294303172179231155930585475961831742272442368, 7189598710427116913115298232577048177421561292002758666, 71
]

private theorem localCoverage91 :
    indexedCliqueCoverage localPlan91 localIndex91 4433615407687 35183551998975 localTags91 = true := by decide +kernel

theorem localCovered91 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615407687 x) (upper : packedSubset x 35183551998975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan91 localIndex91 localIndexSound91
    localCoverage91 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows91 kept (equal rfl ▸ correct) noClique absent

private def localKeys92 : List Nat := []

private def localRows92 : List SemanticReceipt := []

private theorem alignedRows92 :
    localRows92.map SemanticReceipt.core = localKeys92.map (fun c => c % 2^36) := by rfl

private def localPlan92 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[20]'(by decide), batch0[24]'(by decide), batch0[27]'(by decide),
  batch0[62]'(by decide), batch1[48]'(by decide), batch1[58]'(by decide), batch2[15]'(by decide), batch3[42]'(by decide), batch3[49]'(by decide),
  batch3[52]'(by decide), batch4[12]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide), batch4[35]'(by decide), batch6[20]'(by decide),
  batch6[21]'(by decide), batch7[19]'(by decide), batch8[3]'(by decide), batch8[4]'(by decide), batch8[12]'(by decide), batch11[3]'(by decide),
  batch11[15]'(by decide), batch11[51]'(by decide), batch11[59]'(by decide), batch12[51]'(by decide), batch12[52]'(by decide), batch13[34]'(by decide),
  batch15[2]'(by decide), batch16[22]'(by decide), batch16[61]'(by decide), batch17[47]'(by decide), batch17[51]'(by decide), batch20[37]'(by decide),
  batch20[57]'(by decide), batch25[31]'(by decide), batch25[45]'(by decide), batch27[4]'(by decide), batch34[27]'(by decide), batch34[30]'(by decide),
  batch37[45]'(by decide), batch37[52]'(by decide), batch37[53]'(by decide), batch37[54]'(by decide), batch37[56]'(by decide), batch37[58]'(by decide),
  batch38[22]'(by decide), batch38[28]'(by decide), batch40[60]'(by decide), batch40[63]'(by decide), batch41[0]'(by decide), batch41[7]'(by decide),
  batch47[18]'(by decide), batch52[11]'(by decide), batch53[51]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys92.contains
  exactCore := true

private def localIndex92 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615411735, 3, [3, 4, 8, 9], 16⟩,
  ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615804951, 3, [3, 5, 7, 8], 27⟩, ⟨4433615809047, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4433682516503, 3, [3, 4, 8, 9], 19⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩,
  ⟨4435762893335, 3, [4, 7, 8], 26⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829869079, 3, [0, 4, 6, 7], 30⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩,
  ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450795276815, 3, [4, 5, 7, 8], 27⟩, ⟨4450862383639, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433615419927, 3, [0, 3, 4, 8, 9], 40⟩,
  ⟨4433615680023, 3, [0, 4, 5, 8], 35⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433648962071, 3, [0, 3, 8, 9], 23⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4435762764311, 3, [0, 4, 7, 8], 32⟩,
  ⟨4442205346327, 3, [3, 4, 8, 9], 23⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442205473319, 3, [4, 7, 8], 26⟩, ⟨4442205473295, 3, [4, 7, 8], 30⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩,
  ⟨4442238765623, 3, [4, 6, 7, 8], 31⟩, ⟨4442238769687, 3, [3, 4, 6, 8], 25⟩, ⟨4450795278903, 3, [4, 5, 7, 8], 27⟩, ⟨4450795280919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4450795285015, 2, [0, 3, 4, 7, 8], 23⟩, ⟨4450795541015, 3, [4, 5, 7, 8], 39⟩,
  ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4442272459287, 2, [0, 3, 4, 6, 8], 25⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound92 : checkSeedIndex localPlan92 localIndex92 = true :=
  index_of_summary_map localPlan92 (by decide +kernel)

private def localTags92 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 392516419892427124341428048720622087093504573599117344801, 395001316196189595348445577153373338880377112637995487233, 392420707679582044955860812941513968971943355854861832216,
  2969248201395305320803707156130890926315794903852912648, 394048981268839370261648800121300532333792523945282437152, 2969248110027757063384221931918441865416701629431349272, 2496300425882986990917169928567542403695278330944225312,
  392899567229709379722437898288682224381078423369787899935, 3448164658739854662753715032651046163324459491781513234, 3065036480140707793473948931489575748722426902394966051, 393761585741135679429063053163023237108967143363575939105,
  3448164658739854662753715032651046163324459491512881188, 2496348655437018910729043341662027558538311455224107018, 396060339282745275833084355953125454090584368016108027935, 392702034961701200433065786573279799759915476177667297298,
  3448164658739854662753715037579912602507150287699054592, 478910704624808902964748009906895153284681460812353540, 392606253990397082379418389884082905435939304982262710285, 2969248201261504932974967440314005523791806649121837090,
  393953150606814093794899125194208739416541680066166325280, 395581402182021819331728969363976232626467345046103592965, 392606253990397082379418389884082980902726753259088646175, 1819864762099022564391209364375617173325294206248226850,
  3262584733678450202696791298866418657459283150102921240, 3256601254607680139049468470354404479235962299018838052, 2298771171286698236614019296469477663727418509518635044, 394910996857195502938712956953110338516193223448284758041,
  395198319310129525727844043492557992367951813648827289640, 2394559359065967566777140795207972526844655871365484573, 392606253990398475516530380939415061425474774545819697178, 392606253990397082379418389884082980902726753259087663104,
  2490341791983227038828910751727497340667812534435647488, 392899589152211637579778288161662952490817757402923794463, 394719410069037122613513228557983916768621411211092623386, 1163301193461959561222
]

private theorem localCoverage92 :
    indexedCliqueCoverage localPlan92 localIndex92 4433615411719 35183552002623 localTags92 = true := by decide +kernel

theorem localCovered92 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615411719 x) (upper : packedSubset x 35183552002623)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan92 localIndex92 localIndexSound92
    localCoverage92 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows92 kept (equal rfl ▸ correct) noClique absent

private def localKeys93 : List Nat := []

private def localRows93 : List SemanticReceipt := []

private theorem alignedRows93 :
    localRows93.map SemanticReceipt.core = localKeys93.map (fun c => c % 2^36) := by rfl

private def localPlan93 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[24]'(by decide), batch0[27]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide),
  batch3[42]'(by decide), batch3[52]'(by decide), batch3[63]'(by decide), batch4[21]'(by decide), batch4[35]'(by decide), batch6[20]'(by decide),
  batch6[21]'(by decide), batch6[26]'(by decide), batch7[4]'(by decide), batch8[3]'(by decide), batch11[51]'(by decide), batch11[58]'(by decide),
  batch12[50]'(by decide), batch12[51]'(by decide), batch13[34]'(by decide), batch14[26]'(by decide), batch15[2]'(by decide), batch16[2]'(by decide),
  batch16[25]'(by decide), batch17[39]'(by decide), batch17[47]'(by decide), batch17[51]'(by decide), batch17[55]'(by decide), batch20[29]'(by decide),
  batch20[33]'(by decide), batch27[4]'(by decide), batch27[6]'(by decide), batch34[27]'(by decide), batch34[30]'(by decide), batch35[58]'(by decide),
  batch37[52]'(by decide), batch37[53]'(by decide), batch37[56]'(by decide), batch37[58]'(by decide), batch38[22]'(by decide), batch38[27]'(by decide),
  batch40[60]'(by decide), batch40[62]'(by decide), batch47[17]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys93.contains
  exactCore := true

private def localIndex93 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433648833303, 3, [4, 5, 8, 9], 27⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4442205213463, 3, [3, 4, 8, 9], 23⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩,
  ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4433615411991, 3, [3, 4, 8, 9], 24⟩,
  ⟨4433615416087, 3, [0, 3, 4, 8], 31⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4433682516759, 3, [3, 4, 6, 8], 27⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4435762764311, 3, [0, 4, 7, 8], 32⟩, ⟨4437910506247, 2, [0, 3, 5, 7, 8], 25⟩,
  ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442205473295, 3, [4, 7, 8], 30⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩, ⟨4442238765623, 3, [4, 6, 7, 8], 31⟩, ⟨4442238767895, 3, [4, 6, 7, 8], 31⟩,
  ⟨4450795278903, 3, [4, 5, 7, 8], 27⟩, ⟨4450795279127, 3, [4, 5, 7, 8], 29⟩, ⟨4433715942167, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound93 : checkSeedIndex localPlan93 localIndex93 = true :=
  index_of_summary_map localPlan93 (by decide +kernel)

private def localTags93 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394048938884734366632188868018271852204343120758021685281, 392324865234199816147649582171814985491541427958061142050, 2969248110027757063383908980668048446374854856263929861,
  2496297502723603709856409277337500737887103840027738144, 392707992133363397462762214884482388889959270755908714527, 2394559359065967566777465551442492178921833607801212940, 392893596904310833420578607375013330037316982661311299610,
  392893596904309436540360579951673664077567762766786793472, 2490341791983227018386837623548366413814091544271327232, 392708018440392868738548662349244612581246489129413247007, 393857366712439791357482457076161851333958010343176208410,
  2490341791983227017628437837893517658782448375200288772, 394910932459889718315607405223529951038671866832674095135, 394910932459889718294391356132228306927218231754232107031, 2969248110027757063384220743486332615772877763854602263,
  2496313579219313944867153439613531998892261949682286624, 393761607663281126383923475080460543560580845360197402655, 3160818821779622307883271846162057882137283593597292555, 395485644685799232313546265767067529566178774953085894690,
  394240496443350609608838863418562326128790073088797184015, 3256601254607680139049144342970379948129952046489997345, 3160818821779622329099322046713663525628411983591178276, 392995316047642954429342394982565924132339347111459160098,
  3448164658739854662753715032651046163324459491512877061, 2496313579219313604506900243517801309471723323687702529, 393761582817708690268083340809693138650509212933175640095, 392414692047788846272123596505689116787986962592257216523,
  3448164658739854662753715037577494603291153655544614912, 92166104504235212475140784343641757877323159310337
]

private theorem localCoverage93 :
    indexedCliqueCoverage localPlan93 localIndex93 4433615411975 35183552002879 localTags93 = true := by decide +kernel

theorem localCovered93 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615411975 x) (upper : packedSubset x 35183552002879)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan93 localIndex93 localIndexSound93
    localCoverage93 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows93 kept (equal rfl ▸ correct) noClique absent

private def localKeys94 : List Nat := []

private def localRows94 : List SemanticReceipt := []

private theorem alignedRows94 :
    localRows94.map SemanticReceipt.core = localKeys94.map (fun c => c % 2^36) := by rfl

private def localPlan94 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch3[42]'(by decide), batch3[44]'(by decide), batch3[47]'(by decide),
  batch3[55]'(by decide), batch3[61]'(by decide), batch4[12]'(by decide), batch4[16]'(by decide), batch5[59]'(by decide), batch5[63]'(by decide),
  batch7[19]'(by decide), batch8[1]'(by decide), batch8[12]'(by decide), batch10[52]'(by decide), batch11[13]'(by decide), batch12[52]'(by decide),
  batch15[59]'(by decide), batch20[20]'(by decide), batch20[21]'(by decide), batch25[22]'(by decide), batch27[4]'(by decide), batch40[61]'(by decide),
  batch46[13]'(by decide), batch52[2]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys94.contains
  exactCore := true

private def localIndex94 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615407759, 3, [3, 4, 5, 8], 31⟩, ⟨4433615409815, 3, [3, 4, 5, 8, 9], 28⟩,
  ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615803031, 3, [3, 4, 5, 8], 27⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682514583, 3, [3, 4, 5, 6, 8], 27⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4433615407775, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407791, 3, [3, 4, 5, 8], 35⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4450795278999, 2, [3, 4, 5, 7, 8], 23⟩,
  ⟨4433648966295, 3, [3, 5, 6, 8], 35⟩, ⟨4441131600567, 3, [3, 4, 7, 8], 31⟩
]

private theorem localIndexSound94 : checkSeedIndex localPlan94 localIndex94 = true :=
  index_of_summary_map localPlan94 (by decide +kernel)

private def localTags94 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 394527807203824138661496084191248607872140146856903639072, 393180932510535195362899783212271661564110121265588604945, 2490341791983227017628437838015694780893102497753600016,
  394432048155313579588428269429223791484720691287626350623, 392702008654203403299592463669704454127893175559560761365, 8081348814689951444547531771906
]

private theorem localCoverage94 :
    indexedCliqueCoverage localPlan94 localIndex94 4433615411847 35183552003007 localTags94 = true := by decide +kernel

theorem localCovered94 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615411847 x) (upper : packedSubset x 35183552003007)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan94 localIndex94 localIndexSound94
    localCoverage94 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows94 kept (equal rfl ▸ correct) noClique absent

private def localKeys95 : List Nat := []

private def localRows95 : List SemanticReceipt := []

private theorem alignedRows95 :
    localRows95.map SemanticReceipt.core = localKeys95.map (fun c => c % 2^36) := by rfl

private def localPlan95 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch2[55]'(by decide), batch3[43]'(by decide), batch3[44]'(by decide),
  batch3[52]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch8[3]'(by decide),
  batch12[51]'(by decide), batch16[1]'(by decide), batch20[17]'(by decide), batch20[18]'(by decide), batch20[19]'(by decide), batch20[21]'(by decide),
  batch20[22]'(by decide), batch20[26]'(by decide), batch20[61]'(by decide), batch34[26]'(by decide), batch37[17]'(by decide)
]
  ears := group55_sharedEarTable
  accepted := localKeys95.contains
  exactCore := true

private def localIndex95 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615407695, 3, [3, 4, 5, 8], 23⟩, ⟨4433615407759, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩,
  ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4450795145807, 3, [3, 4, 7, 8], 33⟩, ⟨4433615407711, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407727, 3, [3, 4, 5, 8], 29⟩, ⟨4433615407735, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407791, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615407951, 3, [3, 4, 5, 8], 25⟩, ⟨4433615409751, 3, [3, 4, 5, 8], 31⟩, ⟨4433615802967, 3, [3, 4, 5, 8], 35⟩, ⟨4435762760263, 3, [3, 6, 7], 28⟩, ⟨4442205211215, 3, [3, 4, 6, 7], 33⟩
]

private theorem localIndexSound95 : checkSeedIndex localPlan95 localIndex95 = true :=
  index_of_summary_map localPlan95 (by decide +kernel)

private def localTags95 : Array Nat :=
  #[
  393857344789246213780761391666682753153698697153209696263, 3256601254607680139049144342970379946981235082668605444, 1251147798193518854410651773515174376773782075662471172, 393659799458912440489799801038540175094004576008715567122,
  392612198008589138094542998315711440193887429368414928959, 3160818821779622307883271846162057882137265992552943632, 479017483625718092246502550596930671564072051405099026, 394240491967411245762115367569442561970452454100756664334,
  392324846325265541770656610916325629508096818990519881735, 438091583505
]

private theorem localCoverage95 :
    indexedCliqueCoverage localPlan95 localIndex95 4433615411783 35183552003071 localTags95 = true := by decide +kernel

theorem localCovered95 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615411783 x) (upper : packedSubset x 35183552003071)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan95 localIndex95 localIndexSound95
    localCoverage95 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows95 kept (equal rfl ▸ correct) noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def group56_sharedEarTable : Array Nat := #[
  15446009154, 15443060034, 15476483394, 15441831234, 15439587234, 15443056194, 15446009153, 15443060033, 15476483393,
  15441831233, 15443056193, 15693355074, 15693355073, 9757566817, 9757555297, 15389468513, 15389456993, 15695701314,
  15439587233, 15194350914, 15194350913, 10899383617, 14049323154, 14049507474, 14049376914, 14049388434, 14051604114,
  14051419794, 15693334674, 14103831954, 14100882834, 11151041857, 11148092737, 11181516097, 11146863937, 11144619937,
  11148088897, 14300981394, 14301165714, 14623982994, 14671168914, 14584096914, 14052534114, 14052522594, 15389468514,
  15389456994, 14052534113, 14052522593, 11094501217, 11094489697, 14938359954, 14049323393, 9754356097
]

private def localKeys96 : List Nat := []

private def localRows96 : List SemanticReceipt := []

private theorem alignedRows96 :
    localRows96.map SemanticReceipt.core = localKeys96.map (fun c => c % 2^36) := by rfl

private def localPlan96 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group56_sharedEarTable
  accepted := localKeys96.contains
  exactCore := true

private def localIndex96 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound96 : checkSeedIndex localPlan96 localIndex96 = true :=
  index_of_summary_map localPlan96 (by decide +kernel)

private def localTags96 : Array Nat :=
  #[
  45
]

private theorem localCoverage96 :
    indexedCliqueCoverage localPlan96 localIndex96 4433615406599 35183552002047 localTags96 = true := by decide +kernel

theorem localCovered96 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615406599 x) (upper : packedSubset x 35183552002047)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan96 localIndex96 localIndexSound96
    localCoverage96 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows96 kept (equal rfl ▸ correct) noClique absent

private def localKeys97 : List Nat := []

private def localRows97 : List SemanticReceipt := []

private theorem alignedRows97 :
    localRows97.map SemanticReceipt.core = localKeys97.map (fun c => c % 2^36) := by rfl

private def localPlan97 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch3[42]'(by decide),
  batch3[45]'(by decide), batch3[52]'(by decide), batch4[12]'(by decide), batch4[14]'(by decide), batch6[20]'(by decide), batch6[21]'(by decide),
  batch6[26]'(by decide), batch8[3]'(by decide), batch12[50]'(by decide), batch12[51]'(by decide), batch12[52]'(by decide), batch15[2]'(by decide),
  batch16[2]'(by decide), batch16[22]'(by decide), batch16[25]'(by decide), batch17[39]'(by decide), batch20[34]'(by decide), batch27[4]'(by decide),
  batch27[7]'(by decide), batch34[27]'(by decide), batch34[29]'(by decide), batch37[52]'(by decide), batch37[53]'(by decide), batch37[57]'(by decide),
  batch38[22]'(by decide), batch38[23]'(by decide), batch40[58]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys97.contains
  exactCore := true

private def localIndex97 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩,
  ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩,
  ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450795276815, 3, [4, 5, 7, 8], 27⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4433615414807, 3, [0, 3, 4, 8], 35⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442205472279, 3, [4, 7, 8], 30⟩,
  ⟨4442238765623, 3, [4, 6, 7, 8], 31⟩, ⟨4442238764567, 3, [4, 6, 7, 8], 33⟩, ⟨4450795275799, 3, [4, 5, 7, 8], 27⟩
]

private theorem localIndexSound97 : checkSeedIndex localPlan97 localIndex97 = true :=
  index_of_summary_map localPlan97 (by decide +kernel)

private def localTags97 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 395389835945583501889521185730215655153024118390243000352, 392707968749068196387393753988463968541617105126091788304, 3065036388862362857052744228574587717027935056343076895,
  2969248200882387500589694529866783787634785596205039649, 393378439933149336671774476306020593007643249241132957728, 3256601254607680139049144342970379946981235082938159113, 394527845203113409918692343230156874246332470913808007204,
  394815173502321591675478506198603753135606199426821849114, 3448164658739854662753715032651046163324477041017557015, 3256601254607680139049467123458716572352589160295436293, 389142440504957473739453227793591830841919348039548964,
  3256601254607680139049144342970379946981235082668605485, 393570034028548286882446157222248887491084184783144681508, 394719391069225926603347292887969411700745229501999284250, 3448164658739854662753715032651046163324477015247687693,
  3256601254607680139049467123457507628085948926599892993, 6040197824767257118720003472980489992729056655444082724, 3065036388862362857052744223633632370134420816694345731, 393665809153511339989752104632654693908665011031836327969,
  395294060820153512276408238881409115039412880499392647194, 3160818821779622307883271846162133275132671472204124174, 3065036388863749188693936780587485664707914986753884194, 393186889682041285474882610962065655239353179833362415649,
  3448164658739854662753715032651046163324459491512881174, 2496325271076305674200679233539625206350309876228427781, 394527845203068807747751316938204486114704973082084245535, 392797815933005318486713183262476694083891647372803510283,
  3448164658739854662753715037576285548343204576136269824, 4310149646527727345740120633918666356842782170080612357, 3448164658739854662753715032651046163324459491512877061, 2496310656037631619957389682969322139083414889580990465,
  393570034028525985456703661870345849431511886345101377567, 392414692047788846272123596505689116787986962592257150986, 3448164658739854662753715037576285529896460498131619840, 92166104503894924915843770063095078549790073556993
]

private theorem localCoverage97 :
    indexedCliqueCoverage localPlan97 localIndex97 4433615408647 35183551999807 localTags97 = true := by decide +kernel

theorem localCovered97 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615408647 x) (upper : packedSubset x 35183551999807)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan97 localIndex97 localIndexSound97
    localCoverage97 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows97 kept (equal rfl ▸ correct) noClique absent

private def localKeys98 : List Nat := []

private def localRows98 : List SemanticReceipt := []

private theorem alignedRows98 :
    localRows98.map SemanticReceipt.core = localKeys98.map (fun c => c % 2^36) := by rfl

private def localPlan98 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch3[44]'(by decide), batch3[55]'(by decide), batch4[14]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide), batch12[50]'(by decide),
  batch12[52]'(by decide), batch20[20]'(by decide), batch20[21]'(by decide), batch20[23]'(by decide), batch20[34]'(by decide), batch20[43]'(by decide),
  batch25[22]'(by decide), batch25[24]'(by decide), batch27[7]'(by decide), batch37[23]'(by decide), batch40[32]'(by decide), batch44[24]'(by decide),
  batch44[25]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys98.contains
  exactCore := true

private def localIndex98 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433615407759, 3, [3, 4, 5, 8], 31⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩,
  ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4433615407775, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407791, 3, [3, 4, 5, 8], 35⟩, ⟨4433615406743, 3, [3, 4, 5, 8], 23⟩, ⟨4433615414807, 3, [0, 3, 4, 8], 35⟩, ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩, ⟨4442205210263, 3, [3, 4, 6, 7], 33⟩, ⟨4450795144855, 3, [3, 4, 7, 8], 33⟩, ⟨4433615406775, 3, [3, 4, 5, 8], 29⟩,
  ⟨4433615406999, 3, [3, 4, 5, 8], 25⟩
]

private theorem localIndexSound98 : checkSeedIndex localPlan98 localIndex98 = true :=
  index_of_summary_map localPlan98 (by decide +kernel)

private def localTags98 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 392803761412676711149045787504565020598470655786721804320, 392707976056577770734611180627221934885193571555876016145, 6040206502500132367665561068470348852523789119410933776,
  3065036388862362857052744223633632370134420816694345731, 7476925548178273378144111098598117536770062515741130785, 393564018487786725675476521115503648416917816204553682948, 78
]

private theorem localCoverage98 :
    indexedCliqueCoverage localPlan98 localIndex98 4433615408775 35183551999935 localTags98 = true := by decide +kernel

theorem localCovered98 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615408775 x) (upper : packedSubset x 35183551999935)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan98 localIndex98 localIndexSound98
    localCoverage98 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows98 kept (equal rfl ▸ correct) noClique absent

private def localKeys99 : List Nat := []

private def localRows99 : List SemanticReceipt := []

private theorem alignedRows99 :
    localRows99.map SemanticReceipt.core = localKeys99.map (fun c => c % 2^36) := by rfl

private def localPlan99 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group56_sharedEarTable
  accepted := localKeys99.contains
  exactCore := true

private def localIndex99 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound99 : checkSeedIndex localPlan99 localIndex99 = true :=
  index_of_summary_map localPlan99 (by decide +kernel)

private def localTags99 : Array Nat :=
  #[
  425204711431
]

private theorem localCoverage99 :
    indexedCliqueCoverage localPlan99 localIndex99 4433615408711 35183551999999 localTags99 = true := by decide +kernel

theorem localCovered99 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615408711 x) (upper : packedSubset x 35183551999999)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan99 localIndex99 localIndexSound99
    localCoverage99 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows99 kept (equal rfl ▸ correct) noClique absent

private def localKeys100 : List Nat := []

private def localRows100 : List SemanticReceipt := []

private theorem alignedRows100 :
    localRows100.map SemanticReceipt.core = localKeys100.map (fun c => c % 2^36) := by rfl

private def localPlan100 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group56_sharedEarTable
  accepted := localKeys100.contains
  exactCore := true

private def localIndex100 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound100 : checkSeedIndex localPlan100 localIndex100 = true :=
  index_of_summary_map localPlan100 (by decide +kernel)

private def localTags100 : Array Nat :=
  #[
  87
]

private theorem localCoverage100 :
    indexedCliqueCoverage localPlan100 localIndex100 4433615412743 35183552004095 localTags100 = true := by decide +kernel

theorem localCovered100 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615412743 x) (upper : packedSubset x 35183552004095)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan100 localIndex100 localIndexSound100
    localCoverage100 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows100 kept (equal rfl ▸ correct) noClique absent

private def localKeys101 : List Nat := []

private def localRows101 : List SemanticReceipt := []

private theorem alignedRows101 :
    localRows101.map SemanticReceipt.core = localKeys101.map (fun c => c % 2^36) := by rfl

private def localPlan101 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group56_sharedEarTable
  accepted := localKeys101.contains
  exactCore := true

private def localIndex101 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound101 : checkSeedIndex localPlan101 localIndex101 = true :=
  index_of_summary_map localPlan101 (by decide +kernel)

private def localTags101 : Array Nat :=
  #[
  46
]

private theorem localCoverage101 :
    indexedCliqueCoverage localPlan101 localIndex101 4433615340039 35183551930919 localTags101 = true := by decide +kernel

theorem localCovered101 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615340039 x) (upper : packedSubset x 35183551930919)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan101 localIndex101 localIndexSound101
    localCoverage101 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows101 kept (equal rfl ▸ correct) noClique absent

private def localKeys102 : List Nat := [4433615340055, 4433615602199, 4433615864343, 4433616126487, 4433632117271, 4433632641559, 4437910307351, 4450795209239, 4450795471383, 4450795733527, 4450795995671, 4571054293527, 5533126967831, 5533127492119, 5533143745047, 5533144269335, 22025801384471, 22042981253655]

private def localRows102 : List SemanticReceipt := [(ofOriginal (liftPart1_2[4]'(by decide))), (ofCompact SevenBitmap.row1249 SevenBitmap.bank1249 SevenBitmap.checked1249), (ofCompact SevenBitmap.row1277 SevenBitmap.bank1277 SevenBitmap.checked1277), (ofCompact SevenBitmap.row1303 SevenBitmap.bank1303 SevenBitmap.checked1303), (ofOriginal (liftPart19_3[1]'(by decide))), (ofCompact SevenBitmap.row266 SevenBitmap.bank266 SevenBitmap.checked266), (ofCompact SevenBitmap.row829 SevenBitmap.bank829 SevenBitmap.checked829), (ofOriginal (liftPart54_1[0]'(by decide))), (ofCompact SevenBitmap.row1146 SevenBitmap.bank1146 SevenBitmap.checked1146), (ofCompact SevenBitmap.row1156 SevenBitmap.bank1156 SevenBitmap.checked1156), (ofCompact SevenBitmap.row1167 SevenBitmap.bank1167 SevenBitmap.checked1167), (ofOriginal (liftPart1_2[4]'(by decide))), (ofOriginal (liftPart1_2[4]'(by decide))), (ofCompact SevenBitmap.row1277 SevenBitmap.bank1277 SevenBitmap.checked1277), (ofOriginal (liftPart19_3[1]'(by decide))), (ofCompact SevenBitmap.row266 SevenBitmap.bank266 SevenBitmap.checked266), (ofOriginal (liftPart1_2[4]'(by decide))), (ofOriginal (liftPart54_1[0]'(by decide)))]

private theorem alignedRows102 :
    localRows102.map SemanticReceipt.core = localKeys102.map (fun c => c % 2^36) := by rfl

private def localPlan102 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[53]'(by decide), batch0[61]'(by decide), batch0[62]'(by decide),
  batch1[11]'(by decide), batch1[14]'(by decide), batch1[26]'(by decide), batch1[34]'(by decide), batch1[35]'(by decide), batch1[36]'(by decide),
  batch1[39]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[60]'(by decide), batch1[61]'(by decide), batch1[63]'(by decide),
  batch2[0]'(by decide), batch2[3]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide), batch2[25]'(by decide), batch2[26]'(by decide),
  batch2[34]'(by decide), batch2[35]'(by decide), batch2[37]'(by decide), batch2[40]'(by decide), batch2[41]'(by decide), batch6[30]'(by decide),
  batch6[40]'(by decide), batch7[16]'(by decide), batch7[22]'(by decide), batch7[43]'(by decide), batch8[15]'(by decide), batch8[31]'(by decide),
  batch8[37]'(by decide), batch11[22]'(by decide), batch11[45]'(by decide), batch11[52]'(by decide), batch11[61]'(by decide), batch12[62]'(by decide),
  batch12[63]'(by decide), batch13[26]'(by decide), batch13[38]'(by decide), batch13[41]'(by decide), batch13[46]'(by decide), batch14[5]'(by decide),
  batch15[4]'(by decide), batch15[9]'(by decide), batch15[32]'(by decide), batch15[49]'(by decide), batch16[60]'(by decide), batch17[19]'(by decide),
  batch17[30]'(by decide), batch17[32]'(by decide), batch17[42]'(by decide), batch18[30]'(by decide), batch18[31]'(by decide), batch18[41]'(by decide),
  batch19[14]'(by decide), batch53[51]'(by decide), batch53[56]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys102.contains
  exactCore := true

private def localIndex102 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648894487, 3, [3, 4, 5, 9], 15⟩, ⟨4433682448919, 3, [3, 7, 8, 9], 17⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435762823703, 3, [0, 7, 9], 20⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910503959, 3, [2, 7, 8, 9], 27⟩, ⟨4442205274647, 3, [3, 4, 7, 9], 17⟩, ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩,
  ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5550306771479, 2, [0, 5, 7, 8, 9], 16⟩, ⟨5670565855767, 2, [3, 5, 7, 8, 9], 16⟩,
  ⟨22025801581079, 3, [0, 7, 8, 9], 15⟩, ⟨22025801843223, 3, [0, 7, 8, 9], 15⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨22163240272407, 3, [0, 4, 9], 14⟩, ⟨23125312946711, 2, [5, 7, 8, 9], 13⟩, ⟨4433632379415, 3, [0, 4, 5], 28⟩,
  ⟨4433632838167, 3, [0, 4, 5], 30⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433649418775, 3, [3, 5, 7, 9], 21⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682973207, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433699226135, 3, [3, 6, 7, 8], 27⟩,
  ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435763085847, 3, [4, 5, 7], 30⟩, ⟨4435779600903, 3, [4, 5, 7], 26⟩, ⟨4435796378135, 2, [2, 3, 5, 7], 25⟩, ⟨4435829932551, 3, [3, 4], 25⟩, ⟨4437910831639, 3, [3, 5, 7, 9], 35⟩,
  ⟨4437911028247, 3, [3, 4, 5, 7], 43⟩, ⟨4437927084567, 3, [5, 7, 8, 9], 31⟩, ⟨4437943861783, 3, [2, 5, 8, 9], 23⟩, ⟨4437944320535, 3, [3, 5, 6, 7], 27⟩, ⟨4437977416215, 3, [3, 7, 8, 9], 21⟩, ⟨4440057790999, 3, [0, 3, 7], 30⟩,
  ⟨4442238829079, 3, [3, 4, 7, 9], 31⟩, ⟨4442272383511, 3, [3, 4, 6, 7], 29⟩, ⟨4444352758295, 3, [0, 6, 7], 26⟩, ⟨4446500241943, 3, [3, 4, 7], 24⟩, ⟨4450862318103, 2, [2, 3, 6, 7, 8], 22⟩, ⟨4435762823703, 3, [0, 7, 8, 9], 27⟩,
  ⟨4455090176535, 3, [0, 3, 7, 9], 35⟩, ⟨4455090635287, 3, [0, 3, 5, 7], 35⟩, ⟨4459385143831, 3, [3, 4, 7, 9], 22⟩, ⟨5533127229975, 3, [3, 4, 7, 9], 21⟩, ⟨5533160522263, 2, [3, 5, 6, 7, 9], 17⟩, ⟨5537421935127, 3, [5, 8, 9], 19⟩,
  ⟨22030096351767, 3, [6, 7, 9], 19⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨22025801843223, 3, [4, 5, 7, 9], 19⟩
]

private theorem localIndexSound102 : checkSeedIndex localPlan102 localIndex102 = true :=
  index_of_summary_map localPlan102 (by decide +kernel)

private def localTags102 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 4214425582866295270996544755015211418653024276156252199, 4214425582865943753947872062558738536862152840087076911, 3735513418747962510338177364018757010072931391260786735,
  394336246722652026687524943440834391796689097165088817192, 3454101369446018704946920797538820899153433160182796288, 4214425582865943753947872057650424778259874019306115128, 392324923694266691631936021015183446708834685955790864431,
  396826623590094734349572390391884764126196124924550058035, 394048903808739666396131231922694225505678898983723859999, 2496350117117070369737401429650675294000790484460769280, 102778972905444435099355299386936181393667758276866998303,
  3166778916110588244854786030516410840817473344891916346, 3065036388862362878383025826603343266802040327746355234, 394809232407132819108096320801740618935479151812468146209, 103066312986827989385979386684494640232733479128955683888,
  392324907617747298743834533096808063674648552272982511616, 3256601254607680139049144342970455764257102307968356365, 102774549030975277248229369577420846487526009393098588196, 3454101369356815724152526315939662246312660755475529769,
  394427608045522802135513749300212825353332324925419421733, 393378515930654666989391975718243993480061032857096753154, 393378456009087533359831027078719605770459446381962727431, 3639730985919905678927973802494165374348989785061134381,
  4214425582866295270996867530549294531564380374209921063, 3256601345484604515686709256443409903882830317604175919, 2490341791983227038974296410629518962847057532175319076, 4214425582865943753947872057650424778259874019039772703,
  3639730985921287927076915311035178594064521108687159343, 392420628758516281689638315256371615017953971335143620647, 397209674400406346420309892004223974360872328429765136399, 3448164658739854662753715032651046164480213394175365157,
  397779942041166933672890266501165663229123709323427840037, 4214425582865943753947872057650424779403242889581498370, 392995373046162203739861330798324019065307921528114774063, 17721305534469
]

private theorem localCoverage102 :
    indexedCliqueCoverage localPlan102 localIndex102 4433615340055 35183551922711 localTags102 = true := by decide +kernel

theorem localCovered102 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615340055 x) (upper : packedSubset x 35183551922711)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan102 localIndex102 localIndexSound102
    localCoverage102 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows102 kept (equal rfl ▸ correct) noClique absent

private def localKeys103 : List Nat := [4433615348247, 4433615610391, 4433615872535, 4450795217431]

private def localRows103 : List SemanticReceipt := [(ofCompact SevenBitmap.row511 SevenBitmap.bank511 SevenBitmap.checked511), (ofCompact SevenBitmap.row1251 SevenBitmap.bank1251 SevenBitmap.checked1251), (ofCompact SevenBitmap.row1285 SevenBitmap.bank1285 SevenBitmap.checked1285), (ofCompact SevenBitmap.row1134 SevenBitmap.bank1134 SevenBitmap.checked1134)]

private theorem alignedRows103 :
    localRows103.map SemanticReceipt.core = localKeys103.map (fun c => c % 2^36) := by rfl

private def localPlan103 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[51]'(by decide), batch0[62]'(by decide),
  batch1[14]'(by decide), batch1[23]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[59]'(by decide), batch2[25]'(by decide),
  batch2[32]'(by decide), batch7[16]'(by decide), batch7[43]'(by decide), batch7[60]'(by decide), batch11[9]'(by decide), batch14[36]'(by decide),
  batch16[26]'(by decide), batch18[30]'(by decide), batch24[54]'(by decide), batch24[57]'(by decide), batch25[40]'(by decide), batch37[59]'(by decide),
  batch41[11]'(by decide), batch43[39]'(by decide), batch53[51]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys103.contains
  exactCore := true

private def localIndex103 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433648837143, 3, [4, 5, 6, 8], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩, ⟨5550306771479, 2, [0, 5, 7, 8, 9], 16⟩,
  ⟨22025801327127, 2, [4, 5, 6, 7, 9], 13⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682457111, 2, [3, 4, 6, 7, 8], 26⟩, ⟨4435762831895, 3, [0, 4, 7], 32⟩, ⟨4442205282839, 3, [3, 4, 7, 9], 29⟩,
  ⟨4450795414039, 3, [0, 4, 5, 7], 15⟩, ⟨5533127229975, 3, [3, 4, 7, 9], 21⟩, ⟨4433632379415, 3, [4, 5, 7, 8], 40⟩, ⟨4433632584215, 3, [0, 4, 5], 32⟩, ⟨4433648902679, 2, [3, 4, 6, 8], 28⟩, ⟨4442205479447, 3, [0, 4, 7], 30⟩,
  ⟨4450795741719, 2, [0, 3, 4, 5, 7], 23⟩, ⟨4459385152023, 3, [3, 4, 7], 26⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound103 : checkSeedIndex localPlan103 localIndex103 = true :=
  index_of_summary_map localPlan103 (by decide +kernel)

private def localTags103 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628690699715540906689332223545579658252872929771559, 393468298808875166357032767152984098399812755080823705610, 394719369146699983711173243225105176496837043779514991664,
  392606253990397082379418389884082905437086614562609827847, 2304750174708026072087827566330381499204128565212286976, 3927078284404075429324747538668223777602414632341471257, 394623588175241142348929453344613838015256660691162759211,
  3065036388862362857052744228589095029774962056554287112, 393468298808875166357032767152984098399812755080557494305, 3831295851576018959288664476110591547461247631149302832, 392324859478757984170740242610737476992666605190650724393,
  13315307316868768274811686686743
]

private theorem localCoverage103 :
    indexedCliqueCoverage localPlan103 localIndex103 4433615348247 35183551930903 localTags103 = true := by decide +kernel

theorem localCovered103 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615348247 x) (upper : packedSubset x 35183551930903)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan103 localIndex103 localIndexSound103
    localCoverage103 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows103 kept (equal rfl ▸ correct) noClique absent

private def localKeys104 : List Nat := [4433615340087]

private def localRows104 : List SemanticReceipt := [(ofCompact SevenBitmap.row260 SevenBitmap.bank260 SevenBitmap.checked260)]

private theorem alignedRows104 :
    localRows104.map SemanticReceipt.core = localKeys104.map (fun c => c % 2^36) := by rfl

private def localPlan104 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[62]'(by decide), batch1[14]'(by decide),
  batch1[23]'(by decide), batch1[36]'(by decide), batch1[39]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide),
  batch2[10]'(by decide), batch2[27]'(by decide), batch3[29]'(by decide), batch4[1]'(by decide), batch4[26]'(by decide), batch6[7]'(by decide),
  batch6[32]'(by decide), batch6[40]'(by decide), batch7[6]'(by decide), batch7[16]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide),
  batch11[4]'(by decide), batch12[38]'(by decide), batch12[63]'(by decide), batch14[30]'(by decide), batch15[49]'(by decide), batch15[53]'(by decide),
  batch16[14]'(by decide), batch17[32]'(by decide), batch20[51]'(by decide), batch21[6]'(by decide), batch24[54]'(by decide), batch25[40]'(by decide),
  batch25[55]'(by decide), batch35[59]'(by decide), batch36[4]'(by decide), batch37[53]'(by decide), batch40[47]'(by decide), batch41[5]'(by decide),
  batch43[14]'(by decide), batch43[37]'(by decide), batch51[39]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys104.contains
  exactCore := true

private def localIndex104 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩,
  ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615348279, 3, [4, 7, 8, 9], 19⟩, ⟨4433615602231, 3, [5, 7, 8, 9], 25⟩, ⟨4433615864375, 3, [5, 7, 8, 9], 19⟩, ⟨4433632117303, 3, [4, 5, 8, 9], 20⟩,
  ⟨4433632576055, 3, [5, 7, 8, 9], 28⟩, ⟨4433632838167, 3, [0, 4, 5], 30⟩, ⟨4433648894519, 3, [3, 7, 8, 9], 27⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4437910307383, 3, [5, 7, 8, 9], 39⟩, ⟨4437911028247, 3, [3, 4, 5, 7], 43⟩, ⟨4442205274679, 3, [3, 4, 7, 9], 29⟩, ⟨4446500241943, 3, [3, 4, 7], 24⟩, ⟨4446516953623, 3, [4, 7], 25⟩,
  ⟨4450795209271, 3, [5, 7, 8, 9], 25⟩, ⟨4455090635287, 3, [0, 3, 5, 7], 35⟩, ⟨4433615610423, 3, [4, 5, 7, 8], 33⟩, ⟨4433615872567, 3, [4, 5, 7, 8], 33⟩, ⟨4433632379415, 3, [4, 5, 7, 8], 40⟩, ⟨4433648902679, 2, [3, 4, 6, 8], 28⟩,
  ⟨4433649418807, 3, [3, 5, 7, 8], 29⟩, ⟨4437910569527, 3, [5, 7, 8], 31⟩, ⟨4437943861815, 3, [3, 5, 8], 31⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4450795217463, 3, [4, 5, 7, 8], 33⟩, ⟨4450795471415, 3, [1, 5, 7, 8], 33⟩,
  ⟨4455090176567, 3, [5, 7, 8], 31⟩, ⟨4459385143863, 3, [0, 7, 8], 30⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩
]

private theorem localIndexSound104 : checkSeedIndex localPlan104 localIndex104 = true :=
  index_of_summary_map localPlan104 (by decide +kernel)

private def localTags104 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516424276931003598275462458562835014465418803976536102, 3166821299658063695109708597651902472938431218300162049, 3160818821779622329140859708520017111320817573919195170,
  394623643712303360583051357029379449359613473938265604130, 392324860940615043350212855920651348602988523049243447319, 393186873606012500814402819279061648659131161642405072905, 3448164658739854662753715032651046164478243034979897373,
  3256601345395397111377262763441669935503370749206724645, 3065036388862362878383024558897132321751882908606988324, 392324871080206365471261577529329150794150493054811897889, 3160818821779622307883271846162133514943722130147577865,
  2304779404874573078037243592645479852175644983044603938, 394815160349052162533484173926638281796369109650371117081, 3160818821779622307883271846162057883291894008194011160, 394904997301697311866609204407321519427774311778333491234,
  3256601254607680139049144347935513920943847229207613440, 394527842280734548295950924930709224239249465681889132580, 17729895600150
]

private theorem localCoverage104 :
    indexedCliqueCoverage localPlan104 localIndex104 4433615340087 35183551930935 localTags104 = true := by decide +kernel

theorem localCovered104 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615340087 x) (upper : packedSubset x 35183551930935)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan104 localIndex104 localIndexSound104
    localCoverage104 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows104 kept (equal rfl ▸ correct) noClique absent

private def localKeys105 : List Nat := [4433615340047, 4433615340079, 4433615864335]

private def localRows105 : List SemanticReceipt := [(ofCompact SevenBitmap.row257 SevenBitmap.bank257 SevenBitmap.checked257), (ofCompact SevenBitmap.row259 SevenBitmap.bank259 SevenBitmap.checked259), (ofCompact SevenBitmap.row1276 SevenBitmap.bank1276 SevenBitmap.checked1276)]

private theorem alignedRows105 :
    localRows105.map SemanticReceipt.core = localKeys105.map (fun c => c % 2^36) := by rfl

private def localPlan105 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[18]'(by decide), batch0[25]'(by decide), batch0[44]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide),
  batch1[24]'(by decide), batch1[33]'(by decide), batch1[45]'(by decide), batch1[51]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide),
  batch2[8]'(by decide), batch2[17]'(by decide), batch2[33]'(by decide), batch4[8]'(by decide), batch4[25]'(by decide), batch4[30]'(by decide),
  batch4[36]'(by decide), batch6[29]'(by decide), batch6[38]'(by decide), batch7[5]'(by decide), batch7[15]'(by decide), batch7[21]'(by decide),
  batch7[42]'(by decide), batch10[4]'(by decide), batch12[37]'(by decide), batch12[56]'(by decide), batch13[37]'(by decide), batch14[40]'(by decide),
  batch14[41]'(by decide), batch15[48]'(by decide), batch16[19]'(by decide), batch16[27]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide),
  batch17[29]'(by decide), batch17[41]'(by decide), batch17[47]'(by decide), batch17[52]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide),
  batch18[0]'(by decide), batch18[1]'(by decide), batch18[2]'(by decide), batch18[14]'(by decide), batch24[55]'(by decide), batch24[56]'(by decide),
  batch25[41]'(by decide), batch37[60]'(by decide), batch41[1]'(by decide), batch51[42]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys105.contains
  exactCore := true

private def localIndex105 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615348239, 3, [4, 7, 8, 9], 21⟩, ⟨4433615602191, 3, [5, 7, 8, 9], 23⟩, ⟨4433632117263, 3, [4, 5, 8, 9], 20⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4437910307343, 3, [5, 7, 8, 9], 31⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4450795209231, 3, [5, 7, 8, 9], 21⟩, ⟨4502334816783, 3, [5, 7, 8, 9], 15⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩,
  ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433615610383, 3, [4, 5, 7, 8], 45⟩, ⟨4433615864367, 3, [5, 7, 8, 9], 21⟩, ⟨4433615872527, 3, [4, 5, 7, 8], 49⟩,
  ⟨4433616126479, 3, [3, 4, 5, 7], 23⟩, ⟨4433632379407, 3, [5, 7, 8], 28⟩, ⟨4433632641551, 3, [5, 7, 8, 9], 36⟩, ⟨4433648837135, 3, [4, 5, 6, 8], 27⟩, ⟨4433649156623, 3, [3, 5, 7, 8], 51⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433665671695, 3, [3, 6, 7, 8], 43⟩, ⟨4433632059919, 3, [1, 4, 8, 9], 24⟩, ⟨4437910249999, 3, [1, 7], 25⟩, ⟨4437910569487, 3, [3, 5, 7], 31⟩, ⟨4437943861775, 3, [3, 5, 8], 25⟩, ⟨4442205471247, 3, [1, 4, 7], 23⟩,
  ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4445426500111, 3, [5, 7, 8], 26⟩, ⟨4450795217423, 3, [4, 7, 8], 23⟩, ⟨4450795471375, 3, [1, 5, 7, 8], 35⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4455090176527, 3, [3, 5, 7], 27⟩, ⟨4459385143823, 3, [3, 4, 7], 30⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334759439, 3, [3, 4, 7, 8], 23⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩,
  ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4519514685967, 3, [1, 5, 7, 8], 31⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨4433632379431, 3, [1, 4, 5, 8], 30⟩, ⟨4433632379407, 3, [4, 5, 8], 33⟩,
  ⟨4433648902695, 3, [3, 4, 7, 8], 33⟩, ⟨4442205536807, 3, [0, 7, 8], 30⟩, ⟨4450795209263, 3, [5, 7, 8, 9], 37⟩, ⟨4436836573735, 3, [5, 7, 8], 26⟩
]

private theorem localIndexSound105 : checkSeedIndex localPlan105 localIndex105 = true :=
  index_of_summary_map localPlan105 (by decide +kernel)

private def localTags105 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 393565588072929364366189835928075888947760110524371959845, 393474235451608657992140138324302648581285056960495554572, 3256601346064434099355536225384713302804623288425058315,
  3256601254607680139049467202661491921108432489577578532, 392707976057068392913872876111291816962479327828441759780, 3448164750106367780994952512370877782977251455150981145, 392707976057135294809191293594320983023190724273530146823,
  3735513418747962489246745536482261419576510792636829720, 393282670653546105795907920100918117064587874183129137192, 395198326617793818619595449635788371889524982815247306792, 396156112855374362278962958961799754747135723955934203909,
  394527813049832079761256112923748099217273738659092107298, 392414693599898412365513922048429611585548548714800873491, 2969248110027757084651870181371611688049773057446842413, 2298771080232765799494874379209666576111253456083288096,
  3448164750062802450394780929991982666854523473684463641, 3160818821779622307883596131964930355130989373741797376, 392803787720040700748625346503256444565491686482108481570, 3065036388862362857052744223633632371290174538970042372,
  393659860751483402464327560531377887047765097470830444577, 3448164750196596351752189556030233985952662316515787830, 392707976057135295489735258248763770639425817164634263559, 392606253990398476877857155903793238728857363133402906650,
  3448164658739854662753715032651121353402302421983760422, 3256601345997530162348109751267788646654662037785935909, 2969248110027757084677830239558569974871279764414791716, 3256601345908327181777256028575238888815964279508369440,
  3065036388862362878315523194401092215835093412402823204, 395964530451743203539027635096871104184395730730602332193, 3160818821779622307883271846162133533385118097696755746, 2304796942916521793972138227423310408891963541102526498,
  392707976057046090467220973697009705149030705343621627929, 3448164658739854662753715032651046163324459491783479318, 396922337332435029741327139202037091843356137329397207040, 3448164750107403600639282676799961330738475173158715417,
  1398922166655382163274249912689168346386439
]

private theorem localCoverage105 :
    indexedCliqueCoverage localPlan105 localIndex105 4433615340047 35183551930927 localTags105 = true := by decide +kernel

theorem localCovered105 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615340047 x) (upper : packedSubset x 35183551930927)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan105 localIndex105 localIndexSound105
    localCoverage105 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows105 kept (equal rfl ▸ correct) noClique absent

private def localKeys106 : List Nat := [4433615340063]

private def localRows106 : List SemanticReceipt := [(ofCompact SevenBitmap.row258 SevenBitmap.bank258 SevenBitmap.checked258)]

private theorem alignedRows106 :
    localRows106.map SemanticReceipt.core = localKeys106.map (fun c => c % 2^36) := by rfl

private def localPlan106 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[18]'(by decide), batch0[25]'(by decide), batch0[43]'(by decide),
  batch0[44]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[23]'(by decide), batch1[24]'(by decide),
  batch1[33]'(by decide), batch1[36]'(by decide), batch1[45]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide),
  batch2[17]'(by decide), batch2[33]'(by decide), batch4[8]'(by decide), batch4[24]'(by decide), batch4[30]'(by decide), batch4[36]'(by decide),
  batch6[38]'(by decide), batch6[40]'(by decide), batch7[15]'(by decide), batch7[21]'(by decide), batch7[42]'(by decide), batch12[56]'(by decide),
  batch13[37]'(by decide), batch15[48]'(by decide), batch16[19]'(by decide), batch16[27]'(by decide), batch17[29]'(by decide), batch17[41]'(by decide),
  batch24[54]'(by decide), batch25[40]'(by decide), batch37[52]'(by decide), batch40[49]'(by decide), batch51[39]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys106.contains
  exactCore := true

private def localIndex106 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615348239, 3, [4, 7, 8, 9], 21⟩, ⟨4433615602191, 3, [5, 7, 8, 9], 23⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩,
  ⟨4433632117263, 3, [4, 5, 8, 9], 20⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4437910307343, 3, [5, 7, 8, 9], 31⟩,
  ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795209231, 3, [5, 7, 8, 9], 21⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433615610383, 3, [4, 5, 7, 8], 45⟩, ⟨4433615864351, 3, [5, 7, 8, 9], 21⟩, ⟨4433615872527, 3, [4, 5, 7, 8], 49⟩, ⟨4433616126479, 3, [3, 4, 5, 7], 23⟩,
  ⟨4433632641551, 3, [5, 7, 8, 9], 36⟩, ⟨4433632838167, 3, [0, 4, 5], 30⟩, ⟨4433649156623, 3, [3, 5, 7, 8], 51⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433665671695, 3, [3, 6, 7, 8], 43⟩, ⟨4437910569487, 3, [3, 5, 7], 31⟩,
  ⟨4437943861775, 3, [3, 5, 8], 25⟩, ⟨4445426500111, 3, [5, 7, 8], 26⟩, ⟨4450795217423, 3, [4, 7, 8], 23⟩, ⟨4450795471375, 3, [1, 5, 7, 8], 35⟩, ⟨4455090176527, 3, [3, 5, 7], 27⟩, ⟨4459385143823, 3, [3, 4, 7], 30⟩,
  ⟨4433632379415, 3, [4, 5, 7, 8], 40⟩, ⟨4433648902679, 2, [3, 4, 6, 8], 28⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4450795209247, 3, [5, 7, 8, 9], 37⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩
]

private theorem localIndexSound106 : checkSeedIndex localPlan106 localIndex106 = true :=
  index_of_summary_map localPlan106 (by decide +kernel)

private def localTags106 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 394044492929449956335838653978752677884514003658895392805, 395677178859629660521654557001371201936285726181574119426, 3065036388863750890017503685569517914555943231334514721,
  395198297386869042533878227562299960161129706714306838561, 393953130054379025838200437099789896272689841488758575113, 392324860849694904154941150737349741782120598470229168128, 3256601254607680139049144342970455672015781990494048271,
  392324860849694904154941150578893417251654030719456706596, 3448164658739854662753715032651121777678260460627759138, 393186892605312160231713374043286006602016928887956574232, 392702034961701200433065786573279799759915476177668214792,
  2969248110027757084740139544884189591858139669364543488, 1730080423646633865070835337027397159212977715809419296, 395389835945516599653925269416552402458131935917235503123, 2969248110029155304840432022115241013273896106015850530,
  393761559433391194232316910043848153166216076547460235296, 4996350253037039998043062603816
]

private theorem localCoverage106 :
    indexedCliqueCoverage localPlan106 localIndex106 4433615340063 35183551930943 localTags106 = true := by decide +kernel

theorem localCovered106 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615340063 x) (upper : packedSubset x 35183551930943)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan106 localIndex106 localIndexSound106
    localCoverage106 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows106 kept (equal rfl ▸ correct) noClique absent

private def localKeys107 : List Nat := [4433615340311, 4433615340343, 4433615864599, 4450795209495, 4450795733783, 4571054293783]

private def localRows107 : List SemanticReceipt := [(ofCompact SevenBitmap.row264 SevenBitmap.bank264 SevenBitmap.checked264), (ofCompact SevenBitmap.row499 SevenBitmap.bank499 SevenBitmap.checked499), (ofCompact SevenBitmap.row1281 SevenBitmap.bank1281 SevenBitmap.checked1281), (ofCompact SevenBitmap.row1130 SevenBitmap.bank1130 SevenBitmap.checked1130), (ofCompact SevenBitmap.row1158 SevenBitmap.bank1158 SevenBitmap.checked1158), (ofCompact SevenBitmap.row264 SevenBitmap.bank264 SevenBitmap.checked264)]

private theorem alignedRows107 :
    localRows107.map SemanticReceipt.core = localKeys107.map (fun c => c % 2^36) := by rfl

private def localPlan107 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[47]'(by decide), batch0[62]'(by decide), batch1[14]'(by decide),
  batch1[23]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch1[60]'(by decide),
  batch1[61]'(by decide), batch1[63]'(by decide), batch2[5]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide), batch2[27]'(by decide),
  batch2[29]'(by decide), batch3[32]'(by decide), batch3[63]'(by decide), batch4[1]'(by decide), batch4[3]'(by decide), batch4[21]'(by decide),
  batch4[26]'(by decide), batch6[4]'(by decide), batch6[11]'(by decide), batch6[25]'(by decide), batch6[34]'(by decide), batch7[6]'(by decide),
  batch7[16]'(by decide), batch7[39]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch11[2]'(by decide), batch11[4]'(by decide),
  batch11[6]'(by decide), batch12[42]'(by decide), batch12[55]'(by decide), batch13[25]'(by decide), batch13[33]'(by decide), batch14[30]'(by decide),
  batch14[31]'(by decide), batch14[60]'(by decide), batch15[44]'(by decide), batch16[10]'(by decide), batch16[25]'(by decide), batch17[27]'(by decide),
  batch17[39]'(by decide), batch25[30]'(by decide), batch25[55]'(by decide), batch25[57]'(by decide), batch35[47]'(by decide), batch37[36]'(by decide),
  batch37[53]'(by decide), batch37[61]'(by decide), batch40[41]'(by decide), batch45[57]'(by decide), batch52[45]'(by decide), batch53[47]'(by decide),
  batch53[51]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys107.contains
  exactCore := true

private def localIndex107 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648829207, 3, [0, 3, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩,
  ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩,
  ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩,
  ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615348503, 3, [4, 7, 8, 9], 28⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615602231, 3, [5, 7, 8, 9], 25⟩, ⟨4433615602455, 3, [5, 7, 8, 9], 15⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩,
  ⟨4433615864375, 3, [5, 7, 8, 9], 19⟩, ⟨4433632060183, 3, [1, 3, 4, 8], 29⟩, ⟨4433632117527, 3, [4, 5, 8, 9], 24⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433648894519, 3, [3, 7, 8, 9], 27⟩,
  ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762766615, 3, [0, 4, 8], 26⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4437910307607, 3, [3, 7, 8, 9], 27⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4442205274679, 3, [3, 4, 7, 9], 29⟩,
  ⟨4442205274903, 3, [3, 7, 8, 9], 31⟩, ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩,
  ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433649418807, 3, [3, 5, 7, 8], 29⟩, ⟨4433649419031, 2, [3, 5, 7, 8, 9], 22⟩, ⟨4437910307639, 3, [3, 5, 8], 27⟩, ⟨4441131541271, 3, [2, 3, 4, 8], 25⟩,
  ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442205536791, 3, [0, 7, 8], 26⟩, ⟨4450795209527, 3, [1, 3, 7, 8], 23⟩, ⟨4433632125703, 3, [3, 4, 7, 8], 33⟩, ⟨4450795209527, 3, [0, 3, 7, 8], 25⟩, ⟨4571054490391, 3, [5, 7, 8, 9], 23⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound107 : checkSeedIndex localPlan107 localIndex107 = true :=
  index_of_summary_map localPlan107 (by decide +kernel)

private def localTags107 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683213856798682841593096600737099663178538608515874850, 394042984636699874678917147288165464344812588103246021681, 3927078284404075429324747543578955425589448678751405104,
  3262539426703978126460944236143003913978036065298808875, 395773024137787728784671528624683016057223552523064442916, 393569998952239994646107961495635679859829928280129671201, 2490341883529185660353994323831086358585520867055833088,
  395485669531683884646909270605219701250709016441396396063, 3735513418747962489246745536482261419576510792636829727, 393474217980914962163004171717348263409028608671781290024, 102683213856798682841593096600737099663178538608515878912,
  392324898848737474758417023399330092329400984507820016689, 392324919309760397391057555708153795994017658711495348271, 3065036388862362857052744228597557713432360392122109961, 102774549030908373651488732895979875564997749947576221729,
  394910974934068823875838014254735581150703106074119114768, 3831295851576018959288342646390428755272122105245270040, 392324931092338224954609671387494712094095463835274772521, 2490341791983227017628763470623510146838226010666111022,
  395485666607944688796567707827321317890409981477474271263, 3065036388862362857052744223633632371291581939623465009, 393947203665395756625269750598968570019693611056239869985, 392324904694744024103415766419789329614988568971827020848,
  392324887156724376111193355227087476235790944934854660144, 2969248110029153603568791888675192413118135824134836233, 395294101742979894874260945259609247394235708147104808992, 394617658772377677840666834569719270578050598262063824920,
  1825865779990889963103529235761160244238362105994088508, 397497084543217000512456431101777610525370755012953178136, 3256601254607680139049144342970455653575230344797556774, 1819864853777392200628014805391447818071045105060741156,
  397401302110411244447341382367018956558362349298347737112, 326108096550773501062221643583540
]

private theorem localCoverage107 :
    indexedCliqueCoverage localPlan107 localIndex107 4433615340295 35183551931191 localTags107 = true := by decide +kernel

theorem localCovered107 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615340295 x) (upper : packedSubset x 35183551931191)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan107 localIndex107 localIndexSound107
    localCoverage107 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows107 kept (equal rfl ▸ correct) noClique absent

private def localKeys108 : List Nat := [4433615340303, 4433615340319, 4433615340335, 4433615864591]

private def localRows108 : List SemanticReceipt := [(ofCompact SevenBitmap.row263 SevenBitmap.bank263 SevenBitmap.checked263), (ofCompact SevenBitmap.row497 SevenBitmap.bank497 SevenBitmap.checked497), (ofCompact SevenBitmap.row498 SevenBitmap.bank498 SevenBitmap.checked498), (ofCompact SevenBitmap.row1280 SevenBitmap.bank1280 SevenBitmap.checked1280)]

private theorem alignedRows108 :
    localRows108.map SemanticReceipt.core = localKeys108.map (fun c => c % 2^36) := by rfl

private def localPlan108 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[25]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide),
  batch1[10]'(by decide), batch1[33]'(by decide), batch1[36]'(by decide), batch1[45]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide),
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[13]'(by decide), batch2[17]'(by decide), batch2[29]'(by decide),
  batch2[33]'(by decide), batch3[31]'(by decide), batch4[24]'(by decide), batch4[25]'(by decide), batch6[10]'(by decide), batch6[25]'(by decide),
  batch6[34]'(by decide), batch7[15]'(by decide), batch7[21]'(by decide), batch7[39]'(by decide), batch7[42]'(by decide), batch12[41]'(by decide),
  batch14[41]'(by decide), batch14[60]'(by decide), batch16[25]'(by decide), batch16[27]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide),
  batch17[39]'(by decide), batch17[41]'(by decide), batch17[47]'(by decide), batch17[49]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide),
  batch18[1]'(by decide), batch18[2]'(by decide), batch18[14]'(by decide), batch21[21]'(by decide), batch24[55]'(by decide), batch24[56]'(by decide),
  batch24[58]'(by decide), batch37[52]'(by decide), batch37[60]'(by decide), batch37[62]'(by decide), batch38[20]'(by decide), batch40[39]'(by decide),
  batch40[40]'(by decide), batch41[10]'(by decide), batch44[32]'(by decide), batch44[33]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys108.contains
  exactCore := true

private def localIndex108 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615602191, 3, [5, 7, 8, 9], 23⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795209231, 3, [5, 7, 8, 9], 21⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩,
  ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433615864351, 3, [5, 7, 8, 9], 21⟩, ⟨4433615864367, 3, [5, 7, 8, 9], 21⟩, ⟨4433632117519, 3, [4, 5, 8, 9], 24⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩,
  ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433649156623, 3, [3, 5, 7, 8], 51⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433665671695, 3, [3, 6, 7, 8], 43⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩,
  ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450795471375, 3, [1, 5, 7, 8], 35⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4459385143823, 3, [3, 4, 7], 30⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334817039, 3, [5, 7, 8, 9], 17⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩,
  ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4519514685967, 3, [1, 5, 7, 8], 31⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨4433616126735, 3, [3, 5, 7, 8], 29⟩, ⟨4433632379431, 3, [1, 4, 5, 8], 30⟩, ⟨4433632379407, 3, [4, 5, 8], 33⟩,
  ⟨4433632576271, 3, [5, 6, 7, 8], 31⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4442205536807, 3, [0, 7, 8], 30⟩, ⟨4442205536783, 3, [5, 7, 8], 32⟩, ⟨4442221986575, 2, [1, 3, 4, 6, 8], 24⟩, ⟨4450795209503, 3, [1, 3, 7, 8], 25⟩,
  ⟨4450795209519, 3, [1, 3, 7, 8], 25⟩, ⟨4450795733775, 3, [3, 5, 7, 8], 25⟩, ⟨4433616126751, 3, [3, 5, 7, 8], 35⟩, ⟨4433616126767, 3, [3, 5, 7, 8], 35⟩
]

private theorem localIndexSound108 : checkSeedIndex localPlan108 localIndex108 = true :=
  index_of_summary_map localPlan108 (by decide +kernel)

private def localTags108 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 103349243627653704339141544572720458701172615968970833956, 393570017952052583772299648457528206758711609062566268944, 392803758489896449724191648082963191532448514437166665772,
  392702034961702594931520129562793900049983463411070992410, 3448164658739854662753715032651121371849327974964989993, 2969248110027757084698599506222080688580932357234757654, 4501769958324537076477600872235381652551101162167795744,
  392899573075760533258876914464292889358225963074983432210, 3448164658739854662753715032651046163324477212817231877, 2304798404485061700758207676788491451165659513538023427, 3160818821779622307883271846162057882137283645139783725,
  103257899684623391163477476735918465607035565779334725666, 395868796339188611477267593282430820316720082148427564087, 395677234396513473134376881847308264367087862296141500445, 3065036388862362878222062009432804658955253937963532322,
  2304770635507937850033940914857906156539954092189024289, 397497072851471510807620645405313446214802223986317590553, 3065036388862362857052744228621736100688718589343895582, 396730806081361170777304752258156700187210238855575896097,
  3160818821779622307883271846162057882137265992822362169, 103257898223121753832574558532233632890752546123402182690, 395772959830822274849309304773936181078576092774411469879, 393378435548152421272528469566559157372905006687429464093,
  3065036388862362878222062009432804216222700119819288610, 2304769174006300519131021047352645720058819070677614625, 397401236343105173839379990055154445208696698433976270873, 3065036388862362857052744228592721881017967489150947336,
  394527843741366455543414628327398758594698074343755350049, 270852624440
]

private theorem localCoverage108 :
    indexedCliqueCoverage localPlan108 localIndex108 4433615340303 35183551931199 localTags108 = true := by decide +kernel

theorem localCovered108 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615340303 x) (upper : packedSubset x 35183551931199)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan108 localIndex108 localIndexSound108
    localCoverage108 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows108 kept (equal rfl ▸ correct) noClique absent

private def localKeys109 : List Nat := [4433615340183, 4433615348375, 4433615864471, 4450795209367, 4450795733655]

private def localRows109 : List SemanticReceipt := [(ofCompact SevenBitmap.row262 SevenBitmap.bank262 SevenBitmap.checked262), (ofCompact SevenBitmap.row512 SevenBitmap.bank512 SevenBitmap.checked512), (ofCompact SevenBitmap.row1279 SevenBitmap.bank1279 SevenBitmap.checked1279), (ofCompact SevenBitmap.row1129 SevenBitmap.bank1129 SevenBitmap.checked1129), (ofCompact SevenBitmap.row1157 SevenBitmap.bank1157 SevenBitmap.checked1157)]

private theorem alignedRows109 :
    localRows109.map SemanticReceipt.core = localKeys109.map (fun c => c % 2^36) := by rfl

private def localPlan109 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[13]'(by decide), batch0[21]'(by decide),
  batch0[22]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch0[53]'(by decide), batch0[60]'(by decide), batch0[62]'(by decide),
  batch1[4]'(by decide), batch1[14]'(by decide), batch1[23]'(by decide), batch1[31]'(by decide), batch1[34]'(by decide), batch1[36]'(by decide),
  batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch1[55]'(by decide), batch1[56]'(by decide), batch1[59]'(by decide),
  batch1[61]'(by decide), batch1[63]'(by decide), batch2[0]'(by decide), batch2[3]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide),
  batch2[12]'(by decide), batch2[28]'(by decide), batch3[5]'(by decide), batch3[55]'(by decide), batch3[62]'(by decide), batch4[20]'(by decide),
  batch4[27]'(by decide), batch5[59]'(by decide), batch6[3]'(by decide), batch6[9]'(by decide), batch6[24]'(by decide), batch6[33]'(by decide),
  batch7[6]'(by decide), batch7[13]'(by decide), batch7[22]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[58]'(by decide),
  batch7[60]'(by decide), batch8[15]'(by decide), batch8[37]'(by decide), batch10[52]'(by decide), batch11[5]'(by decide), batch11[52]'(by decide),
  batch12[39]'(by decide), batch12[40]'(by decide), batch12[54]'(by decide), batch12[59]'(by decide), batch13[32]'(by decide), batch13[41]'(by decide),
  batch14[30]'(by decide), batch15[4]'(by decide), batch15[9]'(by decide), batch15[49]'(by decide), batch15[54]'(by decide), batch15[59]'(by decide),
  batch16[9]'(by decide), batch16[55]'(by decide), batch17[32]'(by decide), batch17[38]'(by decide), batch19[55]'(by decide), batch21[1]'(by decide),
  batch25[40]'(by decide), batch25[55]'(by decide), batch35[46]'(by decide), batch37[35]'(by decide), batch37[61]'(by decide), batch43[15]'(by decide),
  batch53[51]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys109.contains
  exactCore := true

private def localIndex109 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340175, 3, [3, 7, 8, 9], 21⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615536791, 3, [3, 4, 5, 7, 9], 33⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4433648894487, 3, [3, 4, 5, 9], 15⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4442205274647, 3, [3, 4, 7, 9], 17⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228119, 3, [3, 4, 7, 9], 14⟩, ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩,
  ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩,
  ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615340215, 3, [3, 7, 8, 9], 19⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615544983, 2, [3, 4, 5, 6, 7], 30⟩, ⟨4433615807127, 2, [3, 4, 5, 6, 7], 29⟩,
  ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632060055, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632117399, 3, [3, 4, 5, 8], 27⟩, ⟨4433632313991, 3, [0, 3, 5], 30⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433648894519, 3, [3, 7, 8, 9], 27⟩, ⟨4433649091223, 3, [3, 5, 6, 7], 31⟩, ⟨4433649418775, 3, [3, 5, 7, 9], 21⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449047, 3, [3, 7, 8, 9], 21⟩,
  ⟨4433682457111, 2, [3, 4, 6, 7, 8], 26⟩, ⟨4433682973207, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762823831, 3, [2, 3, 7], 26⟩, ⟨4435796378135, 2, [2, 3, 5, 7], 25⟩,
  ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910307479, 3, [3, 4, 5, 9], 17⟩, ⟨4437910504087, 3, [3, 5, 7], 31⟩, ⟨4437910766231, 3, [3, 5, 7, 9], 27⟩, ⟨4437943796375, 3, [2, 5, 8, 9], 23⟩, ⟨4437944320535, 3, [3, 5, 6, 7], 27⟩,
  ⟨4442205274679, 3, [3, 4, 7, 9], 29⟩, ⟨4442238829079, 3, [3, 4, 7, 9], 31⟩, ⟨4442272383511, 3, [3, 4, 6, 7], 29⟩, ⟨4446500241943, 3, [3, 4, 7], 24⟩, ⟨4446533730839, 3, [0, 3, 6, 7], 35⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩,
  ⟨4450795152023, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4455090635287, 3, [0, 3, 5, 7], 35⟩, ⟨4459385078423, 2, [3, 4, 5, 7, 9], 21⟩, ⟨4433615348407, 3, [3, 4, 7, 8], 31⟩, ⟨4433615864503, 3, [3, 5, 7, 8], 27⟩,
  ⟨4433648902679, 2, [3, 4, 6, 8], 28⟩, ⟨4433649418807, 3, [3, 5, 7, 8], 29⟩, ⟨4437910307511, 3, [3, 5, 8], 27⟩, ⟨4442205282967, 3, [3, 4, 6, 7], 33⟩, ⟨4442205536791, 3, [0, 7, 8], 26⟩, ⟨4455090176663, 3, [0, 3, 5, 7], 25⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound109 : checkSeedIndex localPlan109 localIndex109 = true :=
  index_of_summary_map localPlan109 (by decide +kernel)

private def localTags109 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395288137263653409376333304247725090555360007788150521889, 394426104137389133475029522592792249454468344754010653744, 3831295851576018959288664476099711233539328276343820319,
  392324887247289085291217536018538337555338858391386390569, 392324885785787447960314858587991698832243181577719513122, 395198354294979693006323048176497948253381948453022924836, 3448164658739854662754041616134705835899650019998896130,
  398742169941675046210846879293230979312455956385692127279, 3831295851576018959288342646390428755272122105515479102, 3262567194922885147608574082334489106073631517336862761, 397305548908061943395638420511596210835059508290321711140,
  3448164658739854662753715032651046164484717027895349298, 395193855815955748606387124339418760725389339077120491557, 4214425582865943753947872057650424779403242928236204034, 3256601345618404563357698443660759281643176340022558767,
  3256601254607680139049470767938476211315131219388727332, 1825884779489881665697252951863836472275897771729682468, 392893596994896448145763741876326597965816718910857740312, 2394559359065967567426505194101649217487936568056090624,
  4118641688536249953008549040915959535464155373025296410, 399508514170636226958761099021196518134046574856717140012, 2394559359065967566777467611406149769846401387573022734, 392324875555275996831239006377894316951378317972183384090,
  3065036388863763820965526556138057096977668785018376257, 399412664508755160796955278730867656560510253891705765921, 1730092115905062828023985988475571303106725449181302835, 3065036388862362857052744223633632370134420636576059462,
  397497043621617164366345096210412831565026265951872614433, 3262565733867255553660323471062092471610206355437785100, 1251143413621716195696396011227966707150227613667557412, 394240470045265803911568333918904544807083967970125479954,
  3065036388863751570597816240250444708092687542672035858, 397497043621617165727474563894166685418525821578852302881, 2394559359065967566777140795197092194473472177514090508, 393755625646047887736628371316805930803583269868014600218,
  393085158846917672647655373330067452338132287314289889280, 395772970061402024052394917227321502553626281097638842368, 270851575813
]

private theorem localCoverage109 :
    indexedCliqueCoverage localPlan109 localIndex109 4433615340167 35183551931071 localTags109 = true := by decide +kernel

theorem localCovered109 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615340167 x) (upper : packedSubset x 35183551931071)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan109 localIndex109 localIndexSound109
    localCoverage109 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows109 kept (equal rfl ▸ correct) noClique absent

private def localKeys110 : List Nat := [4433615340439, 4433615864727]

private def localRows110 : List SemanticReceipt := [(ofCompact SevenBitmap.row501 SevenBitmap.bank501 SevenBitmap.checked501), (ofCompact SevenBitmap.row1282 SevenBitmap.bank1282 SevenBitmap.checked1282)]

private theorem alignedRows110 :
    localRows110.map SemanticReceipt.core = localKeys110.map (fun c => c % 2^36) := by rfl

private def localPlan110 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[13]'(by decide), batch0[21]'(by decide),
  batch0[41]'(by decide), batch0[46]'(by decide), batch0[47]'(by decide), batch0[60]'(by decide), batch0[62]'(by decide), batch1[4]'(by decide),
  batch1[31]'(by decide), batch1[36]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch1[63]'(by decide),
  batch2[12]'(by decide), batch2[28]'(by decide), batch3[57]'(by decide), batch3[62]'(by decide), batch4[27]'(by decide), batch5[61]'(by decide),
  batch7[13]'(by decide), batch7[59]'(by decide), batch10[55]'(by decide), batch12[39]'(by decide), batch12[42]'(by decide), batch12[54]'(by decide),
  batch13[33]'(by decide), batch14[31]'(by decide), batch15[44]'(by decide), batch15[63]'(by decide), batch17[27]'(by decide), batch17[39]'(by decide),
  batch19[27]'(by decide), batch19[28]'(by decide), batch19[56]'(by decide), batch25[53]'(by decide), batch44[2]'(by decide), batch53[51]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys110.contains
  exactCore := true

private def localIndex110 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340175, 3, [3, 7, 8, 9], 21⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4433648829207, 3, [0, 3, 8, 9], 19⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩,
  ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615537047, 3, [3, 5, 7, 8], 25⟩, ⟨4433615544983, 2, [3, 4, 5, 6, 7], 30⟩, ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433649091223, 3, [3, 5, 6, 7], 31⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910307607, 3, [3, 7, 8, 9], 27⟩, ⟨4437910504087, 3, [3, 5, 7], 31⟩,
  ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4442205274903, 3, [3, 7, 8, 9], 31⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795144087, 3, [0, 3, 7, 8], 23⟩, ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4433615340207, 3, [3, 7, 8, 9], 27⟩, ⟨4433615340191, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348631, 3, [3, 4, 7, 8], 31⟩, ⟨4433649353623, 3, [3, 5, 8, 9], 25⟩, ⟨4571054228375, 3, [0, 3, 5, 8], 26⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound110 : checkSeedIndex localPlan110 localIndex110 = true :=
  index_of_summary_map localPlan110 (by decide +kernel)

private def localTags110 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394138765608003992732564543977362358667645953446512820257, 392324890079727650794267161555230969191290609885055616048, 2969248201373003895040445384819254292147914124705206307,
  392324869709269450591280515036862509329731685409062191136, 2394559450500419080639646577000962364913309647156416527, 4118641688536249953008549040915959535464155373025296410, 395479683220107647184930170417144878967150401169950441516,
  2496328194079579995791648579159585228563757091733180416, 394719407146033849993479477896393953959432095767954718751, 394623602790614337109134777686767793135536995675661340695, 2298771080231360411963249400784649693121962290801414167,
  3448164749661381210347559719293819390845004021224833049, 3448164658739854662753715037583538826563390360108666892, 392899543845304062954005195363213495241510914463282237447, 3160818821779622307883271846162057882137283576417554454,
  393378475008921023670973554681999943008657580533100052514, 3448164749661381210363136609869423873730595510212497417, 1245160025873871440076718466109132230013930380758880263, 392324898848737474758416700856566137964900192713169895442,
  3065036388863751230310254883288222459738250173067956238, 394910951549953413711130201087337193904995924558682914849, 6184752138698475275138739277835
]

private theorem localCoverage110 :
    indexedCliqueCoverage localPlan110 localIndex110 4433615340423 35183551931327 localTags110 = true := by decide +kernel

theorem localCovered110 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615340423 x) (upper : packedSubset x 35183551931327)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan110 localIndex110 localIndexSound110
    localCoverage110 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows110 kept (equal rfl ▸ correct) noClique absent

private def localKeys111 : List Nat := [4433615340111, 4433615864399]

private def localRows111 : List SemanticReceipt := [(ofCompact SevenBitmap.row261 SevenBitmap.bank261 SevenBitmap.checked261), (ofCompact SevenBitmap.row1278 SevenBitmap.bank1278 SevenBitmap.checked1278)]

private theorem alignedRows111 :
    localRows111.map SemanticReceipt.core = localKeys111.map (fun c => c % 2^36) := by rfl

private def localPlan111 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[12]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide),
  batch1[14]'(by decide), batch1[24]'(by decide), batch1[33]'(by decide), batch1[36]'(by decide), batch1[45]'(by decide), batch1[48]'(by decide),
  batch1[54]'(by decide), batch1[61]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[17]'(by decide), batch2[33]'(by decide),
  batch2[55]'(by decide), batch3[2]'(by decide), batch3[3]'(by decide), batch3[4]'(by decide), batch3[30]'(by decide), batch3[56]'(by decide),
  batch4[2]'(by decide), batch5[60]'(by decide), batch6[8]'(by decide), batch6[61]'(by decide), batch7[21]'(by decide), batch7[56]'(by decide),
  batch7[57]'(by decide), batch10[53]'(by decide), batch12[33]'(by decide), batch13[37]'(by decide), batch14[16]'(by decide), batch14[41]'(by decide),
  batch15[48]'(by decide), batch15[49]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide), batch17[29]'(by decide), batch17[41]'(by decide),
  batch17[47]'(by decide), batch17[48]'(by decide), batch18[4]'(by decide), batch20[62]'(by decide), batch20[63]'(by decide), batch21[0]'(by decide),
  batch25[56]'(by decide), batch35[43]'(by decide), batch35[44]'(by decide), batch35[45]'(by decide), batch36[3]'(by decide), batch40[38]'(by decide),
  batch41[9]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys111.contains
  exactCore := true

private def localIndex111 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615340119, 3, [3, 7, 8, 9], 19⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910307343, 3, [5, 7, 8, 9], 31⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795209231, 3, [5, 7, 8, 9], 21⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩,
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340127, 3, [3, 7, 8, 9], 27⟩, ⟨4433615340143, 3, [3, 7, 8, 9], 19⟩, ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910241879, 3, [3, 7, 8, 9], 27⟩, ⟨4437943861775, 3, [3, 5, 8], 25⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩,
  ⟨4445426500111, 3, [5, 7, 8], 26⟩, ⟨4446500241943, 3, [3, 4, 7], 24⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4455090176527, 3, [3, 5, 7], 27⟩, ⟨4459385143823, 3, [3, 4, 7], 30⟩,
  ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4571054228055, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864431, 3, [3, 5, 7, 8], 29⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433649418839, 3, [3, 5, 7, 8], 33⟩, ⟨4437910307423, 3, [3, 5, 8], 27⟩, ⟨4437910307439, 3, [3, 5, 8], 27⟩, ⟨4437910307447, 3, [3, 5, 8], 27⟩, ⟨4437943796311, 3, [0, 3, 5, 8], 39⟩, ⟨4450795143791, 3, [1, 3, 7, 8], 27⟩,
  ⟨4450795733519, 3, [5, 7, 8, 9], 23⟩
]

private theorem localIndexSound111 : checkSeedIndex localPlan111 localIndex111 = true :=
  index_of_summary_map localPlan111 (by decide +kernel)

private def localTags111 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 392324894464232562787001877650582977198864436529541021729, 2969248201484509322470894906424574469371172241736273958, 393378435548665338412094996679261712021080674967480238112,
  3448164658739854662753715032651046164479087489975259188, 395383902158216505956341444053676393212310930371140517925, 1819864762099024606178872867319174703477046294226538496, 3262594963453993052548312737881911309185958583761174552,
  3256601254607680139049469183396987217962296930475507748, 395102538339226823831110182121659021408504023472059777060, 2490341791983227017628437837893517659910037187739979801, 4214425582865943753947872057650424778259874019039772703,
  396443441154271740011151110240843276182948661178815021103, 395773018291691978840969461376072139519621670361817677858, 3262596425914556301905443159760437570449924012890132485, 2969248110027757084688214833275639667023236300850528292,
  4501769958324537076477600872235381652551101162167795744, 395677241705136697070132705486787001660683132058822119441, 394623626174685127386841797476869441365461542527224119329, 3448164658739854662753715032651046163324459491512881174,
  396251926070433933760667383397875937385043896337844011045, 396060364127714193927379610795693636809851977334616559666, 394815217255893062284426277635618314544317740129427128354, 3160818821779622307883271846162057882137265992822558744,
  392803821334667549069179470060832199779780059671719837730, 3448164749594473530228904817995261994404809532086292484, 92166349819238209805577360525744277774623867670531
]

private theorem localCoverage111 :
    indexedCliqueCoverage localPlan111 localIndex111 4433615340103 35183551931007 localTags111 = true := by decide +kernel

theorem localCovered111 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615340103 x) (upper : packedSubset x 35183551931007)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan111 localIndex111 localIndexSound111
    localCoverage111 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows111 kept (equal rfl ▸ correct) noClique absent

private def localKeys112 : List Nat := [4433615340367]

private def localRows112 : List SemanticReceipt := [(ofCompact SevenBitmap.row500 SevenBitmap.bank500 SevenBitmap.checked500)]

private theorem alignedRows112 :
    localRows112.map SemanticReceipt.core = localKeys112.map (fun c => c % 2^36) := by rfl

private def localPlan112 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[12]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide),
  batch1[33]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide),
  batch2[17]'(by decide), batch2[33]'(by decide), batch2[55]'(by decide), batch3[2]'(by decide), batch3[4]'(by decide), batch3[30]'(by decide),
  batch3[56]'(by decide), batch4[2]'(by decide), batch5[60]'(by decide), batch6[8]'(by decide), batch6[61]'(by decide), batch7[21]'(by decide),
  batch7[56]'(by decide), batch7[57]'(by decide), batch10[53]'(by decide), batch12[33]'(by decide), batch12[41]'(by decide), batch13[33]'(by decide),
  batch14[16]'(by decide), batch14[41]'(by decide), batch15[44]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide), batch17[41]'(by decide),
  batch17[48]'(by decide), batch18[4]'(by decide), batch20[62]'(by decide), batch21[0]'(by decide), batch21[2]'(by decide), batch25[56]'(by decide),
  batch35[45]'(by decide), batch40[42]'(by decide), batch41[10]'(by decide), batch53[51]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys112.contains
  exactCore := true

private def localIndex112 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615340119, 3, [3, 7, 8, 9], 19⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩,
  ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340127, 3, [3, 7, 8, 9], 27⟩, ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910241879, 3, [3, 7, 8, 9], 27⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩,
  ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4459385143823, 3, [3, 4, 7], 30⟩,
  ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4571054228055, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433615864655, 3, [3, 5, 7, 8], 23⟩, ⟨4433649418839, 3, [3, 5, 7, 8], 33⟩,
  ⟨4437910307447, 3, [3, 5, 8], 27⟩, ⟨4450795144015, 3, [1, 3, 7, 8], 23⟩, ⟨4450795733775, 3, [3, 5, 7, 8], 25⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound112 : checkSeedIndex localPlan112 localIndex112 = true :=
  index_of_summary_map localPlan112 (by decide +kernel)

private def localTags112 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 3448164750085089924773438370780276986397058473306226721, 394719407146078458289445995242773273162684581690015223838, 394426092445176710709336480357906481694428470600078917658,
  3160818821779622307883271851115102653245934526452469760, 392995359892402172154894963734123832069764660983903813666, 394048931578140511913159547575758993899173601917003759649, 3448164658739854662753715032651046163324459491512881166,
  2496326732577952533072178785817151012680464502838267920, 392324868157203090830593581078466018623289686369973043231, 1724076483106915375853863891146165016922001961186562056, 3735513418747962489246745536482261419576510792636825619,
  393186888220718049325876707663955181916861812909611221032, 2969248200904681099920827850976815604983515103122624548, 395581450502183779673725442730338660735041792925818224672, 396150147005623874617080140739917774466779861537945620508,
  1245159936180278334959379539977792961338185902217695276, 392324866695701453478552500375499818206673760282653949970, 3065036388863749528867266576695828281929356734254682145, 395006723752247706418230620870663984522856734416196206625,
  6105537274608038875084097851397
]

private theorem localCoverage112 :
    indexedCliqueCoverage localPlan112 localIndex112 4433615340359 35183551931263 localTags112 = true := by decide +kernel

theorem localCovered112 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615340359 x) (upper : packedSubset x 35183551931263)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan112 localIndex112 localIndexSound112
    localCoverage112 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows112 kept (equal rfl ▸ correct) noClique absent

private def localKeys113 : List Nat := []

private def localRows113 : List SemanticReceipt := []

private theorem alignedRows113 :
    localRows113.map SemanticReceipt.core = localKeys113.map (fun c => c % 2^36) := by rfl

private def localPlan113 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[9]'(by decide), batch0[12]'(by decide), batch0[13]'(by decide), batch0[21]'(by decide),
  batch0[41]'(by decide), batch0[46]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide), batch1[36]'(by decide),
  batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch2[55]'(by decide), batch3[4]'(by decide), batch3[55]'(by decide),
  batch3[56]'(by decide), batch4[27]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch6[61]'(by decide), batch7[56]'(by decide),
  batch7[57]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[33]'(by decide), batch12[39]'(by decide), batch14[16]'(by decide),
  batch15[59]'(by decide), batch15[60]'(by decide), batch18[4]'(by decide), batch19[27]'(by decide), batch21[0]'(by decide), batch25[56]'(by decide),
  batch35[45]'(by decide), batch36[3]'(by decide), batch40[9]'(by decide), batch53[51]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys113.contains
  exactCore := true

private def localIndex113 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340119, 3, [3, 7, 8, 9], 19⟩, ⟨4433615340175, 3, [3, 7, 8, 9], 21⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910241879, 3, [3, 7, 8, 9], 27⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4571054228055, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4433615340207, 3, [3, 7, 8, 9], 27⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433649418839, 3, [3, 5, 7, 8], 33⟩,
  ⟨4437910307447, 3, [3, 5, 8], 27⟩, ⟨4437943796311, 3, [0, 3, 5, 8], 39⟩, ⟨4446500176471, 3, [3, 7, 8], 26⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound113 : checkSeedIndex localPlan113 localIndex113 = true :=
  index_of_summary_map localPlan113 (by decide +kernel)

private def localTags113 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 3262584732942535500420161047407780597653367014469730336, 394815205655379912339551639571755156751111258814111612964, 3448164749639075020724619704590495155892185685353435160,
  3065036388862362857053068905602705336282433061577035798, 395294054974860585119021258288128742441611175604491780129, 394336296414198313709474974474712507740867559416670523403, 3256601254607680139049144342970379946981235082937700370,
  394527843742057786811195304518935616625660354203489402916, 393851406617352004088863934352048457981858455026837422106, 1245159934552323254891526645014175203899891419007750144, 393665784217441095589683953783723178863226940799306629138,
  3065036388863750890017503447858434261985544165816143884, 395006729598566467535751190093143505258838321276622340129, 2490341791983227017628437842841726615903465789805039625, 393665792986450919596260395801762509110406262157190627359,
  393665788601946007582392708394777677013224153725137588236, 392803777488904808018003395563777839500192289078085029900, 304947597314
]

private theorem localCoverage113 :
    indexedCliqueCoverage localPlan113 localIndex113 4433615340231 35183551931391 localTags113 = true := by decide +kernel

theorem localCovered113 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615340231 x) (upper : packedSubset x 35183551931391)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan113 localIndex113 localIndexSound113
    localCoverage113 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows113 kept (equal rfl ▸ correct) noClique absent

private def localKeys114 : List Nat := [4433615344151, 4433615352343, 4450795213335]

private def localRows114 : List SemanticReceipt := [(ofCompact SevenBitmap.row506 SevenBitmap.bank506 SevenBitmap.checked506), (ofCompact SevenBitmap.row514 SevenBitmap.bank514 SevenBitmap.checked514), (ofCompact SevenBitmap.row1133 SevenBitmap.bank1133 SevenBitmap.checked1133)]

private theorem alignedRows114 :
    localRows114.map SemanticReceipt.core = localKeys114.map (fun c => c % 2^36) := by rfl

private def localPlan114 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[17]'(by decide), batch0[28]'(by decide), batch0[60]'(by decide),
  batch0[61]'(by decide), batch0[62]'(by decide), batch1[10]'(by decide), batch1[14]'(by decide), batch1[23]'(by decide), batch1[36]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch1[58]'(by decide), batch2[16]'(by decide), batch2[32]'(by decide),
  batch3[22]'(by decide), batch3[23]'(by decide), batch3[24]'(by decide), batch3[36]'(by decide), batch4[6]'(by decide), batch4[7]'(by decide),
  batch4[23]'(by decide), batch4[29]'(by decide), batch4[30]'(by decide), batch4[35]'(by decide), batch6[15]'(by decide), batch6[16]'(by decide),
  batch6[36]'(by decide), batch7[9]'(by decide), batch7[10]'(by decide), batch7[16]'(by decide), batch7[20]'(by decide), batch7[43]'(by decide),
  batch7[56]'(by decide), batch7[60]'(by decide), batch8[13]'(by decide), batch8[31]'(by decide), batch8[37]'(by decide), batch11[4]'(by decide),
  batch11[8]'(by decide), batch11[9]'(by decide), batch11[21]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide), batch11[60]'(by decide),
  batch12[46]'(by decide), batch12[47]'(by decide), batch12[61]'(by decide), batch13[36]'(by decide), batch14[4]'(by decide), batch14[34]'(by decide),
  batch14[35]'(by decide), batch15[9]'(by decide), batch15[47]'(by decide), batch16[18]'(by decide), batch16[29]'(by decide), batch16[60]'(by decide),
  batch17[47]'(by decide), batch17[51]'(by decide), batch18[48]'(by decide), batch19[59]'(by decide), batch19[60]'(by decide), batch19[61]'(by decide),
  batch20[48]'(by decide), batch20[52]'(by decide), batch21[3]'(by decide), batch21[4]'(by decide), batch24[49]'(by decide), batch24[54]'(by decide),
  batch24[59]'(by decide), batch25[33]'(by decide), batch25[37]'(by decide), batch35[51]'(by decide), batch35[60]'(by decide), batch36[1]'(by decide),
  batch37[31]'(by decide), batch37[38]'(by decide), batch37[58]'(by decide), batch38[21]'(by decide), batch38[29]'(by decide), batch40[37]'(by decide),
  batch40[44]'(by decide), batch40[48]'(by decide), batch43[16]'(by decide), batch45[58]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys114.contains
  exactCore := true

private def localIndex114 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615344143, 3, [4, 5, 8, 9], 20⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433682448919, 3, [3, 7, 8, 9], 17⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801327127, 2, [4, 5, 6, 7, 9], 13⟩,
  ⟨4433615344159, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344175, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344183, 3, [4, 5, 8, 9], 18⟩, ⟨4433615352335, 3, [3, 4, 7, 8], 29⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615606295, 3, [3, 4, 7, 8], 23⟩,
  ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433615802895, 3, [5, 7, 8, 9], 24⟩, ⟨4433615872527, 3, [4, 5, 7, 8], 49⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632121359, 3, [4, 5, 8, 9], 24⟩, ⟨4433632121367, 3, [4, 5, 8, 9], 24⟩,
  ⟨4433632580119, 3, [5, 6, 7, 8], 31⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4433648898583, 2, [3, 4, 5, 8, 9], 21⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682457111, 2, [3, 4, 6, 7, 8], 26⟩, ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433699226135, 3, [3, 6, 7, 8], 27⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435762827799, 3, [0, 3, 7, 8], 24⟩, ⟨4435762831895, 3, [0, 4, 7], 32⟩, ⟨4435763024407, 3, [4, 7, 8], 26⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩,
  ⟨4436836569615, 3, [3, 5, 8], 27⟩, ⟨4437910311447, 3, [3, 7, 8, 9], 21⟩, ⟨4437910770199, 3, [3, 5, 7, 8], 39⟩, ⟨4437943800343, 3, [3, 6, 7, 8], 27⟩, ⟨4438983987735, 3, [0, 7], 25⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩,
  ⟨4442205278743, 3, [3, 4, 7, 8], 23⟩, ⟨4442272383511, 3, [3, 4, 6, 7], 29⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795213327, 3, [4, 5, 7, 8], 39⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩, ⟨4450862318103, 2, [2, 3, 6, 7, 8], 22⟩,
  ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨22025801388567, 2, [3, 4, 7, 8, 9], 14⟩, ⟨4433615352351, 3, [3, 4, 7, 8], 33⟩, ⟨4433615352367, 3, [3, 4, 7, 8], 33⟩, ⟨4433615352375, 3, [4, 7, 8, 9], 28⟩,
  ⟨4433615606327, 3, [4, 5, 7, 8], 33⟩, ⟨4433615614487, 3, [3, 4, 7, 8], 28⟩, ⟨4433615868447, 3, [3, 5, 7, 8], 23⟩, ⟨4433615868463, 3, [3, 5, 7, 8], 23⟩, ⟨4433632129543, 3, [3, 4, 7, 8], 33⟩, ⟨4433632379415, 3, [4, 5, 7, 8], 40⟩,
  ⟨4433632645639, 3, [1, 3, 5, 8], 29⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433648898615, 3, [3, 6, 7, 8], 27⟩, ⟨4436836569655, 3, [3, 5, 8], 35⟩, ⟨4436836831767, 3, [3, 7, 8], 35⟩, ⟨4437927088647, 2, [1, 3, 5, 6, 8], 25⟩,
  ⟨4442205278775, 3, [3, 4, 8], 25⟩, ⟨4442205286935, 3, [3, 4, 7, 8], 33⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩, ⟨4442222055943, 3, [3, 4, 8], 35⟩, ⟨4442238833175, 2, [3, 4, 6, 7, 8], 24⟩, ⟨4450795156023, 3, [1, 4, 7, 8], 24⟩,
  ⟨4450795213367, 3, [4, 5, 7, 8], 33⟩, ⟨4450795221527, 2, [0, 3, 4, 7, 8], 23⟩, ⟨4454016438807, 3, [3, 4, 7, 8], 33⟩, ⟨4433632580111, 3, [5, 6, 7, 8], 31⟩
]

private theorem localIndexSound114 : checkSeedIndex localPlan114 localIndex114 = true :=
  index_of_summary_map localPlan114 (by decide +kernel)

private def localTags114 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 398257347374081069039402601612828814598621314837381251105, 3831295851576018959288664476116636176559320764137931824, 392324866786266162658503989010931192512426222544717807657,
  2975272511499802790488214173259539811457474416351449142, 392420628758383507928377761351978187983093089993962356768, 397975922170996794265048602766975858746394699352374251535, 400178903510178277837893273808014270056484581580720771127,
  392324887156724376111193355227087476234636053126885281843, 3160818821779622307883271851133236798799919226727501836, 1825868702637354743292077321723640121097662623388008482, 395485627148247917006409251396155473028368654417241112600,
  3448164658739854662753715032651046163324459491782234183, 393852922217698091091370433797523751702478438300454879269, 394623690481760714710019490171307891970547616737323454466, 2394559359065967566777466819166836938654392038576357395,
  392420628758471328341904699319391466574387646072998527002, 2490341883596100805339191239549118022026838960498544654, 395773019753907264199416765544613820967952195305412231199, 397880141199445969793956113958813190599785035352289841187,
  2490341791983227017628766560521848756549714383054442507, 395773019753907264199785418621613315059083987195076280351, 2490341791983227017628437837893517659923547990918565961, 392803761413323443989365325801148114851723033237994340383,
  397401319649791240937828071111316799138761602107316965407, 3448164658739854662753715032651046164480776232459833392, 1819864853643602021436431384256996869938901381363339289, 3160818821779622307883271846162057882137283658023309333,
  2490341883484573621037408118944944475924014908353806370, 392803761413323443989365325721939295150572529711245688863, 396922408947174912316751951443557414665227814096111931423, 2394559359065967566777140795270836983078969137124675592,
  393091162787412796473250400482934299989653241818630783002, 393474216519768749758955294979737551752698237437364604933, 3256601254607680139049144342970455727355169782398718005, 92167353352431783432720283331255489976951524364356
]

private theorem localCoverage114 :
    indexedCliqueCoverage localPlan114 localIndex114 4433615344135 35183551935039 localTags114 = true := by decide +kernel

theorem localCovered114 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615344135 x) (upper : packedSubset x 35183551935039)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan114 localIndex114 localIndexSound114
    localCoverage114 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows114 kept (equal rfl ▸ correct) noClique absent

private def localKeys115 : List Nat := [4433615344407]

private def localRows115 : List SemanticReceipt := [(ofCompact SevenBitmap.row508 SevenBitmap.bank508 SevenBitmap.checked508)]

private theorem alignedRows115 :
    localRows115.map SemanticReceipt.core = localKeys115.map (fun c => c % 2^36) := by rfl

private def localPlan115 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[17]'(by decide), batch0[28]'(by decide), batch0[60]'(by decide),
  batch1[10]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch1[58]'(by decide),
  batch2[10]'(by decide), batch2[13]'(by decide), batch2[29]'(by decide), batch3[22]'(by decide), batch3[23]'(by decide), batch3[24]'(by decide),
  batch3[31]'(by decide), batch3[32]'(by decide), batch3[63]'(by decide), batch4[6]'(by decide), batch4[21]'(by decide), batch4[29]'(by decide),
  batch6[10]'(by decide), batch6[11]'(by decide), batch6[34]'(by decide), batch7[9]'(by decide), batch7[20]'(by decide), batch7[39]'(by decide),
  batch7[56]'(by decide), batch7[59]'(by decide), batch10[62]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch12[41]'(by decide),
  batch12[42]'(by decide), batch12[61]'(by decide), batch13[25]'(by decide), batch14[34]'(by decide), batch14[60]'(by decide), batch15[44]'(by decide),
  batch16[10]'(by decide), batch16[18]'(by decide), batch16[29]'(by decide), batch17[27]'(by decide), batch17[47]'(by decide), batch17[51]'(by decide),
  batch20[48]'(by decide), batch20[49]'(by decide), batch24[49]'(by decide), batch24[58]'(by decide), batch25[30]'(by decide), batch25[37]'(by decide),
  batch25[38]'(by decide), batch35[47]'(by decide), batch37[31]'(by decide), batch37[33]'(by decide), batch40[44]'(by decide), batch40[45]'(by decide),
  batch51[39]'(by decide), batch53[51]'(by decide), batch54[47]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys115.contains
  exactCore := true

private def localIndex115 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615344143, 3, [4, 5, 8, 9], 20⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩,
  ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615344159, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344175, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344183, 3, [4, 5, 8, 9], 18⟩,
  ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433615348503, 3, [4, 7, 8, 9], 28⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433615802895, 3, [5, 7, 8, 9], 24⟩,
  ⟨4433632117519, 3, [4, 5, 8, 9], 24⟩, ⟨4433632117527, 3, [4, 5, 8, 9], 24⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762762519, 3, [0, 4, 8], 26⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910307607, 3, [3, 7, 8, 9], 27⟩, ⟨4437910770199, 3, [3, 5, 7, 8], 39⟩, ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩, ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩,
  ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450795213327, 3, [4, 5, 7, 8], 39⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩, ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩,
  ⟨4433615606327, 3, [4, 5, 7, 8], 33⟩, ⟨4433615606551, 3, [4, 5, 7, 8], 33⟩, ⟨4433632129543, 3, [3, 4, 7, 8], 33⟩, ⟨4433632576271, 3, [5, 6, 7, 8], 31⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433648898615, 3, [3, 6, 7, 8], 27⟩,
  ⟨4433648898839, 3, [3, 6, 7, 8], 27⟩, ⟨4437910307639, 3, [3, 5, 8], 27⟩, ⟨4442205278775, 3, [3, 4, 8], 25⟩, ⟨4442205278999, 3, [3, 4, 7, 8], 41⟩, ⟨4450795213367, 3, [4, 5, 7, 8], 33⟩, ⟨4450795213591, 3, [3, 4, 7, 8], 29⟩,
  ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433649357335, 3, [3, 5, 6, 8], 33⟩
]

private theorem localIndexSound115 : checkSeedIndex localPlan115 localIndex115 = true :=
  index_of_summary_map localPlan115 (by decide +kernel)

private def localTags115 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393659860751483402464327560531377887047765097470830444577, 3448164658741256987801150928212951256399140904831616048, 2969248110029153263384752980327554006588825888362598436,
  395102538338847720350566759242875022347020754744927911968, 392995375968920171544422712646200032988556343189614166040, 2969248110027757063383897413401051287069291907094024229, 397305500678842443070757227095402405436706087907801235488,
  3160818821779622307883271846162057882137283649433112626, 392324859478757996080628517992808589895201454904876204066, 2490341883462282403978478770297630153862918977950847034, 395198322233244316727212694540616385095715358602204020767,
  396539207601188317042892560310056670064118638620379189277, 1724076483106915355074294240118945014583033254421794823, 393186877899441169416312508975160243532031412959601754131, 3160818821779622307883596607335114384985906942745186351,
  2394559450589615255682585109796967002148099908929060898, 392899581844971059867729143188009646956822684090589184026, 2969248110027757063383897408405769652845721328593604613, 394910938396572491753384944834079956167256786439296319520,
  395677235858886236748595258553635903212617048477119676441, 393851406617350617076834546843642531647629548145850257414, 1245160026208388062723126820931670423365921591553364014, 392324866695701453478552500375499818206673760282653949970,
  3256601254607680139049144347925842182340470444011229227, 2490341791984623557662753411689897518692287298340323364, 392803758490030243986917015940832973735276217839598436383, 1163302882380539891739
]

private theorem localCoverage115 :
    indexedCliqueCoverage localPlan115 localIndex115 4433615344391 35183551935295 localTags115 = true := by decide +kernel

theorem localCovered115 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615344391 x) (upper : packedSubset x 35183551935295)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan115 localIndex115 localIndexSound115
    localCoverage115 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows115 kept (equal rfl ▸ correct) noClique absent

private def localKeys116 : List Nat := [4433615344279]

private def localRows116 : List SemanticReceipt := [(ofCompact SevenBitmap.row507 SevenBitmap.bank507 SevenBitmap.checked507)]

private theorem alignedRows116 :
    localRows116.map SemanticReceipt.core = localKeys116.map (fun c => c % 2^36) := by rfl

private def localPlan116 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch1[48]'(by decide),
  batch1[58]'(by decide), batch2[12]'(by decide), batch2[28]'(by decide), batch3[0]'(by decide), batch3[26]'(by decide), batch3[55]'(by decide),
  batch3[61]'(by decide), batch4[16]'(by decide), batch4[20]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide),
  batch7[3]'(by decide), batch7[20]'(by decide), batch7[56]'(by decide), batch7[58]'(by decide), batch7[59]'(by decide), batch7[60]'(by decide),
  batch8[13]'(by decide), batch8[37]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[5]'(by decide), batch11[9]'(by decide),
  batch11[51]'(by decide), batch11[57]'(by decide), batch12[42]'(by decide), batch12[47]'(by decide), batch13[36]'(by decide), batch15[9]'(by decide),
  batch15[44]'(by decide), batch15[47]'(by decide), batch15[59]'(by decide), batch16[6]'(by decide), batch16[9]'(by decide), batch16[55]'(by decide),
  batch17[27]'(by decide), batch19[46]'(by decide), batch19[47]'(by decide), batch19[48]'(by decide), batch19[49]'(by decide), batch19[55]'(by decide),
  batch19[56]'(by decide), batch20[60]'(by decide), batch25[25]'(by decide), batch25[27]'(by decide), batch25[33]'(by decide), batch35[46]'(by decide),
  batch37[31]'(by decide), batch37[32]'(by decide), batch40[45]'(by decide), batch43[15]'(by decide), batch51[39]'(by decide), batch54[47]'(by decide),
  batch55[37]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys116.contains
  exactCore := true

private def localIndex116 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615286935, 2, [0, 3, 4, 8, 9], 21⟩, ⟨4433615344271, 3, [3, 4, 5, 8], 31⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615803031, 3, [3, 4, 5, 8], 27⟩, ⟨4433615807127, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433648833175, 2, [3, 4, 5, 8, 9], 21⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449047, 3, [3, 7, 8, 9], 21⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682457111, 2, [3, 4, 6, 7, 8], 26⟩,
  ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762823831, 3, [2, 3, 7], 26⟩, ⟨4435762831895, 3, [0, 4, 7], 32⟩,
  ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩, ⟨4437910307607, 3, [3, 7, 8, 9], 27⟩, ⟨4437910311447, 3, [3, 7, 8, 9], 21⟩, ⟨4437943800343, 3, [3, 6, 7, 8], 27⟩, ⟨4442272383511, 3, [3, 4, 6, 7], 29⟩,
  ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795147927, 2, [3, 4, 7, 8, 9], 21⟩, ⟨4450795152023, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩,
  ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩, ⟨4433615344287, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344303, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344311, 3, [3, 7, 8, 9], 28⟩, ⟨4433615344535, 3, [3, 7, 8, 9], 24⟩, ⟨4433615348407, 3, [3, 4, 7, 8], 31⟩,
  ⟨4433615348631, 3, [3, 4, 7, 8], 31⟩, ⟨4433615803063, 3, [3, 4, 5, 8], 31⟩, ⟨4433648833207, 3, [3, 5, 6, 8], 27⟩, ⟨4433648833431, 3, [3, 5, 6, 8], 27⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4437910307511, 3, [3, 5, 8], 27⟩,
  ⟨4442205278775, 3, [3, 4, 8], 25⟩, ⟨4442205278871, 3, [3, 4, 6, 7], 29⟩, ⟨4450795213591, 3, [3, 4, 7, 8], 29⟩, ⟨4455090176663, 3, [0, 3, 5, 7], 25⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4433649357335, 3, [3, 5, 6, 8], 33⟩,
  ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound116 : checkSeedIndex localPlan116 localIndex116 = true :=
  index_of_summary_map localPlan116 (by decide +kernel)

private def localTags116 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 397592798286314141736053927924852356616868951992386457608, 3065036480252214582033865819901116302355284288371556385,
  3448164658741249501495617324107083903537949426430640161, 3065036388863758716646943377716604865984459853940523045, 2304754559435950280875220961620685895059723784829403169, 2490341791983227017628762282185356673915955226517045273,
  394527849588554961036441514677860231949821302134901047327, 3065036388862362857052744223633632371289330101154549812, 2969248201261500169156832087749996032062541243726561313, 389126364098462788780318921545695717618552269048516658,
  478972085685111491739886698326771512577218705149984773, 396724835756474158686256447519549361366914666373131141133, 394432065693756947502742148556020549521822836154688868352, 394910949997797859816933247089471036243038850702985068570,
  478910704267995618638024491078066641612552206513016854, 26563515536931821642776591379910668451853
]

private theorem localCoverage116 :
    indexedCliqueCoverage localPlan116 localIndex116 4433615344263 35183551935423 localTags116 = true := by decide +kernel

theorem localCovered116 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615344263 x) (upper : packedSubset x 35183551935423)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan116 localIndex116 localIndexSound116
    localCoverage116 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows116 kept (equal rfl ▸ correct) noClique absent

private def localKeys117 : List Nat := []

private def localRows117 : List SemanticReceipt := []

private theorem alignedRows117 :
    localRows117.map SemanticReceipt.core = localKeys117.map (fun c => c % 2^36) := by rfl

private def localPlan117 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch2[51]'(by decide),
  batch2[55]'(by decide), batch3[25]'(by decide), batch3[26]'(by decide), batch3[30]'(by decide), batch3[56]'(by decide), batch4[2]'(by decide),
  batch5[60]'(by decide), batch6[8]'(by decide), batch7[9]'(by decide), batch7[57]'(by decide), batch10[53]'(by decide), batch12[41]'(by decide),
  batch12[46]'(by decide), batch14[34]'(by decide), batch15[44]'(by decide), batch15[47]'(by decide), batch15[60]'(by decide), batch16[18]'(by decide),
  batch19[43]'(by decide), batch19[44]'(by decide), batch19[45]'(by decide), batch19[47]'(by decide), batch20[61]'(by decide), batch21[5]'(by decide),
  batch25[26]'(by decide), batch37[25]'(by decide), batch44[28]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys117.contains
  exactCore := true

private def localIndex117 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩,
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615344207, 3, [3, 4, 5, 8], 23⟩, ⟨4433615344271, 3, [3, 4, 5, 8], 31⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩,
  ⟨4436836569615, 3, [3, 5, 8], 27⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450795213327, 3, [4, 5, 7, 8], 39⟩,
  ⟨4433615344223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344239, 3, [3, 4, 5, 8], 27⟩, ⟨4433615344247, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344303, 3, [3, 4, 5, 8], 35⟩, ⟨4433615802967, 3, [3, 4, 5, 8], 35⟩, ⟨4433615868495, 3, [3, 5, 7, 8], 29⟩,
  ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4442205213271, 3, [3, 4, 7, 8], 31⟩, ⟨4433615802991, 3, [3, 4, 5, 8], 31⟩
]

private theorem localIndexSound117 : checkSeedIndex localPlan117 localIndex117 = true :=
  index_of_summary_map localPlan117 (by decide +kernel)

private def localTags117 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 3448164658741248140267496000039784118114416393432596511, 394815158886859211629317827349380763458365927623231541253, 392989373491064040430306272685133384206021828092985933828,
  1251152182765336825924556912131108825615508347890569235, 393186889682688002661969227001063253037333261955110207506, 2394559359065967566777140790297240270102682613891727365, 3256601345930622482198623131300985061596759293402480666,
  392899545307184807849130707016746833541843891278315847716, 3160818821779622307883271846162057882137265992552943642, 395096543167564520694435375970626091809403947001829589026, 4405930526062884749646581032871571176971330997703217166,
  3448164658739854662753715032651046163324459491512877061, 393857371096610190470827057077982469662256706633584349189, 393085132539419875514182368606792688709383283052793171983, 1309739957565050130434
]

private theorem localCoverage117 :
    indexedCliqueCoverage localPlan117 localIndex117 4433615344199 35183551935487 localTags117 = true := by decide +kernel

theorem localCovered117 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615344199 x) (upper : packedSubset x 35183551935487)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan117 localIndex117 localIndexSound117
    localCoverage117 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows117 kept (equal rfl ▸ correct) noClique absent

private def localKeys118 : List Nat := [4433615342103, 4433615350295, 4433615604247, 4433615866391, 4437910309399, 4450795211287, 4450795473431, 4450795735575]

private def localRows118 : List SemanticReceipt := [(ofCompact SevenBitmap.row502 SevenBitmap.bank502 SevenBitmap.checked502), (ofCompact SevenBitmap.row513 SevenBitmap.bank513 SevenBitmap.checked513), (ofCompact SevenBitmap.row1250 SevenBitmap.bank1250 SevenBitmap.checked1250), (ofCompact SevenBitmap.row1283 SevenBitmap.bank1283 SevenBitmap.checked1283), (ofCompact SevenBitmap.row830 SevenBitmap.bank830 SevenBitmap.checked830), (ofCompact SevenBitmap.row1131 SevenBitmap.bank1131 SevenBitmap.checked1131), (ofCompact SevenBitmap.row1147 SevenBitmap.bank1147 SevenBitmap.checked1147), (ofCompact SevenBitmap.row1159 SevenBitmap.bank1159 SevenBitmap.checked1159)]

private theorem alignedRows118 :
    localRows118.map SemanticReceipt.core = localKeys118.map (fun c => c % 2^36) := by rfl

private def localPlan118 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[49]'(by decide), batch0[61]'(by decide), batch0[62]'(by decide),
  batch1[14]'(by decide), batch1[23]'(by decide), batch1[26]'(by decide), batch1[34]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch1[57]'(by decide), batch1[59]'(by decide), batch1[60]'(by decide), batch1[61]'(by decide),
  batch2[0]'(by decide), batch2[3]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide), batch2[15]'(by decide), batch2[31]'(by decide),
  batch3[16]'(by decide), batch4[12]'(by decide), batch4[22]'(by decide), batch4[34]'(by decide), batch6[14]'(by decide), batch6[26]'(by decide),
  batch6[35]'(by decide), batch7[16]'(by decide), batch7[19]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[60]'(by decide),
  batch8[12]'(by decide), batch8[31]'(by decide), batch8[37]'(by decide), batch11[3]'(by decide), batch11[4]'(by decide), batch11[7]'(by decide),
  batch11[22]'(by decide), batch12[60]'(by decide), batch13[35]'(by decide), batch13[46]'(by decide), batch14[62]'(by decide), batch15[4]'(by decide),
  batch15[9]'(by decide), batch15[46]'(by decide), batch16[12]'(by decide), batch16[60]'(by decide), batch17[28]'(by decide), batch19[57]'(by decide),
  batch20[47]'(by decide), batch24[42]'(by decide), batch24[45]'(by decide), batch24[48]'(by decide), batch25[31]'(by decide), batch25[35]'(by decide),
  batch35[49]'(by decide), batch36[0]'(by decide), batch37[29]'(by decide), batch37[37]'(by decide), batch37[61]'(by decide), batch40[34]'(by decide),
  batch40[43]'(by decide), batch43[38]'(by decide), batch53[51]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys118.contains
  exactCore := true

private def localIndex118 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648830999, 3, [0, 3, 8, 9], 21⟩, ⟨4433682448919, 3, [3, 7, 8, 9], 17⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4437910503959, 3, [2, 7, 8, 9], 27⟩, ⟨4442205274647, 3, [3, 4, 7, 9], 17⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054230039, 3, [3, 4, 7, 9], 14⟩, ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩,
  ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩,
  ⟨4433615342135, 3, [4, 5, 8, 9], 18⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615809047, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433616062999, 2, [3, 4, 5, 7, 9], 21⟩, ⟨4433632119303, 3, [4, 5, 8, 9], 15⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433632578055, 3, [3, 4, 6, 8], 31⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682457111, 2, [3, 4, 6, 7, 8], 26⟩,
  ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433699226135, 3, [3, 6, 7, 8], 27⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762825751, 3, [3, 6, 7], 26⟩,
  ⟨4435763085847, 3, [4, 5, 7], 30⟩, ⟨4437910768151, 3, [3, 5, 6, 7], 35⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4437977416215, 3, [3, 7, 8, 9], 21⟩, ⟨4442221988375, 3, [4, 6, 7, 8], 31⟩, ⟨4442238829079, 3, [3, 4, 7, 9], 31⟩,
  ⟨4442272383511, 3, [3, 4, 6, 7], 29⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450795153943, 3, [0, 3, 4, 7], 15⟩, ⟨4450862318103, 2, [2, 3, 6, 7, 8], 22⟩, ⟨4455090113047, 3, [2, 3, 7, 9], 27⟩, ⟨4433615350327, 3, [4, 7, 8, 9], 28⟩,
  ⟨4433615604279, 3, [4, 5, 7, 8], 33⟩, ⟨4433632062007, 3, [1, 4, 6, 8], 35⟩, ⟨4433632119351, 3, [4, 5, 6, 8], 27⟩, ⟨4433632127511, 3, [4, 6, 7, 8], 31⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433648896567, 3, [3, 6, 7, 8], 39⟩,
  ⟨4437910309415, 3, [3, 5, 6, 7], 27⟩, ⟨4437927086599, 3, [5, 6, 7, 8], 31⟩, ⟨4442205276727, 3, [3, 4, 6, 7], 33⟩, ⟨4442205284887, 3, [3, 4, 6, 7], 29⟩, ⟨4442205536791, 3, [0, 7, 8], 26⟩, ⟨4450795153975, 3, [1, 4, 7, 8], 24⟩,
  ⟨4450795211319, 3, [4, 5, 7, 8], 33⟩, ⟨4459385145879, 3, [0, 3, 6, 7], 26⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound118 : checkSeedIndex localPlan118 localIndex118 = true :=
  index_of_summary_map localPlan118 (by decide +kernel)

private def localTags118 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683221164306869496107687619161263244593636888178589730, 394527827574372940405710792305625262222602306132850902065, 3927078284404075429324747543578955425589448704494011440,
  3262539426860083342850659073502729027474007531987927083, 398742169941541226107753058148003301053695477534805000228, 394521889493220464947154130734149935963550638227058720801, 396251936300768388356502725132095892951708076030152475696,
  392516438959451381430721529409046813499642696380197109791, 392324871171750925532092140794408253582774014341540876289, 393474216519434238580977335632614515978608529675681534003, 3065036388862362878393410578768275432956985968735551522,
  102774549031042178122679916634829089874633640116612104225, 2304777943729760260950507130733767343634369664195366934, 3927078284404075429324747538668223777602414632341471257, 3454101369379116469351329959330374802335756476236955691,
  394427608045522801454949015458335898426583110061882998821, 2298771171844221970895862745083196772401975601251029060, 3927078284404075429324747538668223777602414632341471257, 3454101369356815724152799336188839084063108114730975275,
  394427608045522801454949015458335898426583110061882998821, 393085158937504684933623269096597389689822025789003075652, 3160818821779622307883271851125983096297019708313505792, 395294062282591793517229989375738984135021054345380888610,
  3543948553069548463693038366298161444731910337900711965, 392516438891947376907356567463996510453580920326594166822, 397107971333904438977156629890305215630876847473003794433, 395677235858083415706165639886432126427033357614547210263,
  3065036388862362857052744223633632370176378094782844986, 398646388970081002837715947250356489310892309665896595489, 397497053852418545600088922596161282265734139376979152958, 392324922232763672052863392115523461425428507208090583058,
  1412193220506129769948413956478902764179521
]

private theorem localCoverage118 :
    indexedCliqueCoverage localPlan118 localIndex118 4433615342087 35183551932983 localTags118 = true := by decide +kernel

theorem localCovered118 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615342087 x) (upper : packedSubset x 35183551932983)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan118 localIndex118 localIndexSound118
    localCoverage118 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows118 kept (equal rfl ▸ correct) noClique absent

private def localKeys119 : List Nat := []

private def localRows119 : List SemanticReceipt := []

private theorem alignedRows119 :
    localRows119.map SemanticReceipt.core = localKeys119.map (fun c => c % 2^36) := by rfl

private def localPlan119 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[16]'(by decide), batch0[27]'(by decide), batch0[60]'(by decide), batch1[6]'(by decide), batch1[10]'(by decide),
  batch1[50]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[14]'(by decide), batch3[14]'(by decide),
  batch3[15]'(by decide), batch3[35]'(by decide), batch4[5]'(by decide), batch6[5]'(by decide), batch6[13]'(by decide), batch7[8]'(by decide),
  batch12[45]'(by decide), batch14[33]'(by decide), batch16[17]'(by decide), batch17[47]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys119.contains
  exactCore := true

private def localIndex119 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615342095, 3, [4, 5, 8, 9], 15⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762760207, 3, [1, 4, 7], 25⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4502334753295, 3, [3, 4, 8], 21⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨4433615342111, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433615342127, 3, [4, 5, 8, 9], 27⟩, ⟨4433615350287, 3, [3, 4, 6, 7], 27⟩, ⟨4433615604239, 3, [4, 5, 7, 8], 41⟩, ⟨4433632061967, 3, [1, 4, 6, 8], 35⟩, ⟨4433632119311, 3, [4, 5, 6, 8], 27⟩, ⟨4433648896527, 3, [3, 6, 7, 8], 39⟩,
  ⟨4437910309391, 3, [3, 5, 6, 7], 39⟩, ⟨4442205276687, 3, [3, 4, 6, 7], 33⟩, ⟨4450795211279, 3, [4, 5, 7, 8], 31⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩
]

private theorem localIndexSound119 : checkSeedIndex localPlan119 localIndex119 = true :=
  index_of_summary_map localPlan119 (by decide +kernel)

private def localTags119 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 392995323355061936385814521974936449673763187135080628260, 393665781385359346773738556471629567949009489906485170182, 1819864762099023244940366157216987311985806443241734162,
  394144712548998610617949514481606737476200400834642116632, 1730064346593408402884147613490109733794215201398394898, 1245160026119178616377109351343425085219819964276932627, 392324860849694904154940827560760487341541681658923778066,
  392516431651922279660739008944704928207764302987156197396, 393665781385314745644777279226119167642490957044106006542, 63
]

private theorem localCoverage119 :
    indexedCliqueCoverage localPlan119 localIndex119 4433615342095 35183551932991 localTags119 = true := by decide +kernel

theorem localCovered119 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615342095 x) (upper : packedSubset x 35183551932991)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan119 localIndex119 localIndexSound119
    localCoverage119 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows119 kept (equal rfl ▸ correct) noClique absent

private def localKeys120 : List Nat := [4433615342359, 4433615866647]

private def localRows120 : List SemanticReceipt := [(ofCompact SevenBitmap.row504 SevenBitmap.bank504 SevenBitmap.checked504), (ofCompact SevenBitmap.row1284 SevenBitmap.bank1284 SevenBitmap.checked1284)]

private theorem alignedRows120 :
    localRows120.map SemanticReceipt.core = localKeys120.map (fun c => c % 2^36) := by rfl

private def localPlan120 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[27]'(by decide), batch0[60]'(by decide), batch0[62]'(by decide),
  batch1[10]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide), batch2[13]'(by decide), batch2[29]'(by decide), batch3[14]'(by decide),
  batch3[15]'(by decide), batch3[20]'(by decide), batch3[31]'(by decide), batch3[63]'(by decide), batch4[3]'(by decide), batch4[5]'(by decide),
  batch4[12]'(by decide), batch4[21]'(by decide), batch6[25]'(by decide), batch6[26]'(by decide), batch6[34]'(by decide), batch7[8]'(by decide),
  batch7[16]'(by decide), batch7[19]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide),
  batch12[36]'(by decide), batch12[41]'(by decide), batch12[55]'(by decide), batch12[60]'(by decide), batch13[33]'(by decide), batch14[31]'(by decide),
  batch14[33]'(by decide), batch15[44]'(by decide), batch16[2]'(by decide), batch16[3]'(by decide), batch16[25]'(by decide), batch17[27]'(by decide),
  batch17[39]'(by decide), batch17[47]'(by decide), batch18[7]'(by decide), batch19[41]'(by decide), batch19[58]'(by decide), batch20[47]'(by decide),
  batch21[20]'(by decide), batch24[39]'(by decide), batch24[40]'(by decide), batch24[41]'(by decide), batch24[46]'(by decide), batch25[23]'(by decide),
  batch25[35]'(by decide), batch35[47]'(by decide), batch37[29]'(by decide), batch37[61]'(by decide), batch40[43]'(by decide), batch43[59]'(by decide),
  batch52[44]'(by decide), batch53[46]'(by decide), batch53[48]'(by decide), batch53[51]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys120.contains
  exactCore := true

private def localIndex120 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615342111, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433615342127, 3, [4, 5, 8, 9], 27⟩, ⟨4433615342351, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615602455, 3, [5, 7, 8, 9], 15⟩, ⟨4433615604239, 3, [4, 5, 7, 8], 41⟩,
  ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433648896527, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩,
  ⟨4437910244119, 3, [3, 7, 8, 9], 31⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437910768151, 3, [3, 5, 6, 7], 35⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4442205274903, 3, [3, 7, 8, 9], 31⟩,
  ⟨4442205276687, 3, [3, 4, 6, 7], 33⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450795146007, 3, [0, 3, 7, 8], 23⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩,
  ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4571054230295, 3, [3, 7, 8, 9], 20⟩, ⟨4433615342391, 3, [3, 7, 8, 9], 28⟩, ⟨4433615350551, 3, [3, 4, 7, 8], 31⟩, ⟨4433615604279, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433616063255, 3, [3, 5, 7, 8], 25⟩, ⟨4433632054047, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054063, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054071, 3, [3, 4, 6, 8], 31⟩, ⟨4433632119559, 3, [3, 4, 6, 8], 31⟩, ⟨4433648831255, 3, [0, 3, 8, 9], 23⟩,
  ⟨4433648896567, 3, [3, 6, 7, 8], 39⟩, ⟨4437910307639, 3, [3, 5, 8], 27⟩, ⟨4442205276727, 3, [3, 4, 6, 7], 33⟩, ⟨4442205536791, 3, [0, 7, 8], 26⟩, ⟨4450795211319, 3, [4, 5, 7, 8], 33⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩,
  ⟨4450795211543, 3, [0, 3, 7, 8], 25⟩, ⟨4571054492423, 3, [3, 7, 8, 9], 23⟩, ⟨4571054752279, 3, [3, 4, 5, 7], 27⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound120 : checkSeedIndex localPlan120 localIndex120 = true :=
  index_of_summary_map localPlan120 (by decide +kernel)

private def localTags120 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393276736866266930249737973774590309751860412690284544033, 3448164750218894395777702824625061663614255391354979376, 394910973473303112837701131953121433800639097129047953443,
  395671245072130245406752639773539145848313161536715554842, 3160818821779622307883271851153788316367935253867139072, 102683202164785584194369750971258437932914381361055531042, 394719408607513193384789670274480920391424379184384377905,
  3639730985919905678927973802494165374348972149657767958, 392420717909826249187135426476026454630706482933016297511, 2490341791984621175784838526197398801716673267315511357, 396724809540500020130765840298047520950794062190847459359,
  3448164658739854662753715032651046163324459491512881167, 1730112576504263815722221554283074089989097803487383597, 2490341791983227017628437837893517659909192745629909011, 392707977518636932820638180656465171511902865919735496735,
  2969248110027757063383897408405769579057618927691763735, 394527813049854380846747394903133648396117552636675293216, 2969248110027757063383897408405693855172351985178578994, 394527813049854380846747394903081664567427379508453376032,
  1163301756463451672625
]

private theorem localCoverage120 :
    indexedCliqueCoverage localPlan120 localIndex120 4433615342343 35183551933247 localTags120 = true := by decide +kernel

theorem localCovered120 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615342343 x) (upper : packedSubset x 35183551933247)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan120 localIndex120 localIndexSound120
    localCoverage120 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows120 kept (equal rfl ▸ correct) noClique absent

private def localKeys121 : List Nat := [4433615342231, 4433615342487, 4450795211415]

private def localRows121 : List SemanticReceipt := [(ofCompact SevenBitmap.row503 SevenBitmap.bank503 SevenBitmap.checked503), (ofCompact SevenBitmap.row505 SevenBitmap.bank505 SevenBitmap.checked505), (ofCompact SevenBitmap.row1132 SevenBitmap.bank1132 SevenBitmap.checked1132)]

private theorem alignedRows121 :
    localRows121.map SemanticReceipt.core = localKeys121.map (fun c => c % 2^36) := by rfl

private def localPlan121 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[22]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide),
  batch2[0]'(by decide), batch2[3]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide), batch2[12]'(by decide), batch2[28]'(by decide),
  batch3[19]'(by decide), batch3[55]'(by decide), batch3[57]'(by decide), batch4[12]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide),
  batch5[63]'(by decide), batch7[13]'(by decide), batch7[56]'(by decide), batch7[58]'(by decide), batch7[59]'(by decide), batch8[37]'(by decide),
  batch10[52]'(by decide), batch10[55]'(by decide), batch10[57]'(by decide), batch11[19]'(by decide), batch11[52]'(by decide), batch11[57]'(by decide),
  batch12[36]'(by decide), batch12[54]'(by decide), batch13[33]'(by decide), batch13[35]'(by decide), batch14[31]'(by decide), batch15[4]'(by decide),
  batch15[9]'(by decide), batch15[44]'(by decide), batch15[46]'(by decide), batch15[59]'(by decide), batch16[55]'(by decide), batch17[27]'(by decide),
  batch17[39]'(by decide), batch18[6]'(by decide), batch19[40]'(by decide), batch25[22]'(by decide), batch25[23]'(by decide), batch25[36]'(by decide),
  batch35[46]'(by decide), batch35[50]'(by decide), batch37[29]'(by decide), batch37[30]'(by decide), batch37[55]'(by decide), batch43[15]'(by decide),
  batch43[38]'(by decide), batch44[2]'(by decide), batch52[44]'(by decide), batch53[51]'(by decide), batch55[37]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys121.contains
  exactCore := true

private def localIndex121 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615536791, 3, [3, 4, 5, 7, 9], 33⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩,
  ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615537047, 3, [3, 5, 7, 8], 25⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433649091223, 3, [3, 5, 6, 7], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449047, 3, [3, 7, 8, 9], 21⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762760343, 3, [0, 6, 7], 26⟩, ⟨4435763020439, 2, [2, 3, 4, 5, 7], 25⟩, ⟨4435796378135, 2, [2, 3, 5, 7], 25⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩,
  ⟨4437910244119, 3, [3, 7, 8, 9], 31⟩, ⟨4437910504087, 3, [3, 5, 7], 31⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442205274903, 3, [3, 7, 8, 9], 31⟩, ⟨4442238829079, 3, [3, 4, 7, 9], 31⟩,
  ⟨4442272383511, 3, [3, 4, 6, 7], 29⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩,
  ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4571054230167, 3, [3, 4, 7, 9], 18⟩, ⟨4433615342263, 2, [3, 4, 5, 8, 9], 22⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433648831255, 3, [0, 3, 8, 9], 23⟩, ⟨4433648896535, 3, [3, 7, 8, 9], 31⟩,
  ⟨4437910307511, 3, [3, 5, 8], 27⟩, ⟨4437910309527, 3, [3, 4, 5, 9], 21⟩, ⟨4442205276727, 3, [3, 4, 6, 7], 33⟩, ⟨4442205276823, 3, [3, 4, 7, 9], 21⟩, ⟨4442205473415, 2, [2, 3, 4, 5, 7], 24⟩, ⟨4455090176663, 3, [0, 3, 5, 7], 25⟩,
  ⟨4459385145879, 3, [0, 3, 6, 7], 26⟩, ⟨4571054228375, 3, [0, 3, 5, 8], 26⟩, ⟨4450795211543, 3, [0, 3, 7, 8], 25⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound121 : checkSeedIndex localPlan121 localIndex121 = true :=
  index_of_summary_map localPlan121 (by decide +kernel)

private def localTags121 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 397784374844027955473236023178086215495025154769751642123, 393372517837571048303385370463787204075836583885687230465,
  393091167080215643246005507971783644914557280906627843120, 394815205655870528733815792892221643944349066291276288000, 3166811070038623020218801742664038208644598250956914719, 2496334040309145958835996872867920789504838275076194338,
  392324895925734200117733450057939712450189521848119590943, 3065036388862362857052744223807793339414379270057824261, 392708008210171322213920021946536769750787683929053855777, 3065036388862362857052744223633632370162850287827685395,
  393857406172604893089100433220281317487313188192935608353, 478972085685111491739884242253732978934285737350991887, 3543948553069548463693038366298161444731910337900707853, 397784374775654221887066059363305287745331734231959142438,
  3448164658741251883259304288318357999927081066351235073, 3448164658739854662753715037599255120475612437043744798, 393953153529482858980009026981611202809861586342226432046, 394719414454032653361469600967551450018636309055807881378,
  114088739174808733210169406019975379098183295766532
]

private theorem localCoverage121 :
    indexedCliqueCoverage localPlan121 localIndex121 4433615342215 35183551933375 localTags121 = true := by decide +kernel

theorem localCovered121 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615342215 x) (upper : packedSubset x 35183551933375)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan121 localIndex121 localIndexSound121
    localCoverage121 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows121 kept (equal rfl ▸ correct) noClique absent

private def localKeys122 : List Nat := []

private def localRows122 : List SemanticReceipt := []

private theorem alignedRows122 :
    localRows122.map SemanticReceipt.core = localKeys122.map (fun c => c % 2^36) := by rfl

private def localPlan122 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide), batch2[55]'(by decide), batch3[17]'(by decide),
  batch3[18]'(by decide), batch3[19]'(by decide), batch3[30]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch5[60]'(by decide),
  batch5[62]'(by decide), batch6[62]'(by decide), batch7[19]'(by decide), batch7[57]'(by decide), batch10[53]'(by decide), batch12[60]'(by decide),
  batch13[33]'(by decide), batch13[35]'(by decide), batch15[44]'(by decide), batch15[46]'(by decide), batch15[60]'(by decide), batch19[37]'(by decide),
  batch19[38]'(by decide), batch19[39]'(by decide), batch19[42]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys122.contains
  exactCore := true

private def localIndex122 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615342159, 3, [3, 4, 5, 8], 27⟩,
  ⟨4433615342167, 3, [3, 7, 8, 9], 25⟩, ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910768151, 3, [3, 5, 6, 7], 35⟩,
  ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615342191, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342415, 3, [3, 4, 5, 8], 35⟩
]

private theorem localIndexSound122 : checkSeedIndex localPlan122 localIndex122 = true :=
  index_of_summary_map localPlan122 (by decide +kernel)

private def localTags122 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 392324853542186717521637091197625089789062770467509633055, 2969248201149993040174353727837428794761099988204326934, 392612187777764078333746679445889006844049363518510661664,
  3448164658739854662753715032651046164475146775875817491, 394719374992529512383876209379014629991735750182490345478, 393282656038529732502569775738367240059367824178964398084, 1819864762097626364784643439009142771791941560159440904,
  3262571579427790653866117664847635898038532612317315096, 393857369635108553139929331171156171773599684104701739044, 3448164749416067568656236723438580731109214129026109455, 3065036388862362857053068113310199676789736658962485254,
  393378456009422039114460431971264713284181827000268357665, 4405930526062884749646580953643483278632442739934105609, 3448164658739854662753715032651046163324459491512877061, 392893596904309436561576626983055096426241990007036317702,
  392893596904309436540360579951673663782414791050737881088, 15522519830171405482782123151380742960363267142063427584, 5625290283636231144359749488649
]

private theorem localCoverage122 :
    indexedCliqueCoverage localPlan122 localIndex122 4433615342151 35183551933439 localTags122 = true := by decide +kernel

theorem localCovered122 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615342151 x) (upper : packedSubset x 35183551933439)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan122 localIndex122 localIndexSound122
    localCoverage122 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows122 kept (equal rfl ▸ correct) noClique absent

private def localKeys123 : List Nat := [4433615346199, 4433615346327]

private def localRows123 : List SemanticReceipt := [(ofCompact SevenBitmap.row509 SevenBitmap.bank509 SevenBitmap.checked509), (ofCompact SevenBitmap.row510 SevenBitmap.bank510 SevenBitmap.checked510)]

private theorem alignedRows123 :
    localRows123.map SemanticReceipt.core = localKeys123.map (fun c => c % 2^36) := by rfl

private def localPlan123 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[27]'(by decide), batch0[60]'(by decide), batch0[61]'(by decide),
  batch1[10]'(by decide), batch1[58]'(by decide), batch2[12]'(by decide), batch2[15]'(by decide), batch2[28]'(by decide), batch2[31]'(by decide),
  batch3[14]'(by decide), batch3[15]'(by decide), batch3[19]'(by decide), batch3[20]'(by decide), batch3[28]'(by decide), batch3[31]'(by decide),
  batch3[55]'(by decide), batch3[61]'(by decide), batch3[63]'(by decide), batch4[5]'(by decide), batch4[12]'(by decide), batch4[17]'(by decide),
  batch4[21]'(by decide), batch4[22]'(by decide), batch5[59]'(by decide), batch5[63]'(by decide), batch6[34]'(by decide), batch6[35]'(by decide),
  batch7[8]'(by decide), batch7[19]'(by decide), batch7[56]'(by decide), batch7[58]'(by decide), batch7[59]'(by decide), batch7[60]'(by decide),
  batch8[12]'(by decide), batch8[37]'(by decide), batch10[52]'(by decide), batch11[3]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide),
  batch11[7]'(by decide), batch11[51]'(by decide), batch11[57]'(by decide), batch11[59]'(by decide), batch12[36]'(by decide), batch12[41]'(by decide),
  batch12[45]'(by decide), batch12[47]'(by decide), batch14[33]'(by decide), batch15[9]'(by decide), batch15[44]'(by decide), batch15[46]'(by decide),
  batch15[59]'(by decide), batch16[2]'(by decide), batch16[6]'(by decide), batch16[17]'(by decide), batch16[55]'(by decide), batch16[60]'(by decide),
  batch17[27]'(by decide), batch17[47]'(by decide), batch17[51]'(by decide), batch19[40]'(by decide), batch19[41]'(by decide), batch19[52]'(by decide),
  batch19[54]'(by decide), batch19[58]'(by decide), batch19[59]'(by decide), batch19[60]'(by decide), batch19[62]'(by decide), batch19[63]'(by decide),
  batch20[47]'(by decide), batch20[49]'(by decide), batch20[50]'(by decide), batch24[39]'(by decide), batch24[40]'(by decide), batch24[41]'(by decide),
  batch24[44]'(by decide), batch24[46]'(by decide), batch24[47]'(by decide), batch25[22]'(by decide), batch25[31]'(by decide), batch25[35]'(by decide),
  batch25[39]'(by decide), batch34[30]'(by decide), batch35[46]'(by decide), batch35[47]'(by decide), batch35[49]'(by decide), batch37[29]'(by decide),
  batch37[32]'(by decide), batch37[33]'(by decide), batch37[34]'(by decide), batch40[43]'(by decide), batch40[45]'(by decide), batch40[46]'(by decide),
  batch40[48]'(by decide), batch43[15]'(by decide), batch43[16]'(by decide), batch46[12]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide),
  batch55[37]'(by decide), batch56[6]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys123.contains
  exactCore := true

private def localIndex123 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448919, 3, [3, 7, 8, 9], 17⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩,
  ⟨4433615342111, 3, [4, 5, 8, 9], 27⟩, ⟨4433615342127, 3, [4, 5, 8, 9], 27⟩, ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615342351, 3, [3, 7, 8, 9], 27⟩, ⟨4433615346191, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩,
  ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615604239, 3, [4, 5, 7, 8], 41⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615804951, 3, [3, 5, 7, 8], 27⟩,
  ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433615809047, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433632578055, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433648896527, 3, [3, 6, 7, 8], 39⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449047, 3, [3, 7, 8, 9], 21⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682457111, 2, [3, 4, 6, 7, 8], 26⟩,
  ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩,
  ⟨4435762825751, 3, [3, 6, 7], 26⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩, ⟨4435829869079, 3, [0, 4, 6, 7], 30⟩, ⟨4437910244119, 3, [3, 7, 8, 9], 31⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910309391, 3, [3, 5, 6, 7], 39⟩, ⟨4437910311447, 3, [3, 7, 8, 9], 21⟩, ⟨4442205276687, 3, [3, 4, 6, 7], 33⟩, ⟨4442272383511, 3, [3, 4, 6, 7], 29⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450795147927, 2, [3, 4, 7, 8, 9], 21⟩, ⟨4450795211279, 3, [4, 5, 7, 8], 31⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4450862318103, 2, [2, 3, 6, 7, 8], 22⟩,
  ⟨4455090111255, 3, [0, 3, 7, 8], 27⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433615342263, 2, [3, 4, 5, 8, 9], 22⟩, ⟨4433615342391, 3, [3, 7, 8, 9], 28⟩, ⟨4433615346231, 3, [3, 7, 8, 9], 28⟩,
  ⟨4433615346455, 3, [3, 7, 8, 9], 24⟩, ⟨4433615350551, 3, [3, 4, 7, 8], 31⟩, ⟨4433615352351, 3, [3, 4, 7, 8], 33⟩, ⟨4433615352367, 3, [3, 4, 7, 8], 33⟩, ⟨4433615354383, 3, [3, 4, 7, 8], 39⟩, ⟨4433615354391, 2, [3, 4, 7, 8, 9], 22⟩,
  ⟨4433615604279, 3, [4, 5, 7, 8], 33⟩, ⟨4433615606551, 3, [4, 5, 7, 8], 33⟩, ⟨4433615608343, 3, [3, 4, 7, 8], 33⟩, ⟨4433632054047, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054063, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054071, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632066071, 3, [0, 4, 6, 8], 35⟩, ⟨4433632119559, 3, [3, 4, 6, 8], 31⟩, ⟨4433632123399, 3, [3, 4, 6, 8], 31⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433648896567, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433648900631, 3, [3, 6, 7, 8], 27⟩, ⟨4435762764311, 3, [0, 4, 7, 8], 32⟩, ⟨4437910307511, 3, [3, 5, 8], 27⟩, ⟨4437910307639, 3, [3, 5, 8], 27⟩, ⟨4437910309415, 3, [3, 5, 6, 7], 27⟩, ⟨4442205276727, 3, [3, 4, 6, 7], 33⟩,
  ⟨4442205278871, 3, [3, 4, 6, 7], 29⟩, ⟨4442205278999, 3, [3, 4, 7, 8], 41⟩, ⟨4442205280791, 3, [3, 4, 6, 7], 29⟩, ⟨4450795211319, 3, [4, 5, 7, 8], 33⟩, ⟨4450795213591, 3, [3, 4, 7, 8], 29⟩, ⟨4450795215383, 2, [3, 4, 7, 8, 9], 22⟩,
  ⟨4450795221527, 2, [0, 3, 4, 7, 8], 23⟩, ⟨4455090176663, 3, [0, 3, 5, 7], 25⟩, ⟨4454016438807, 3, [3, 4, 7, 8], 33⟩, ⟨4433648900887, 3, [3, 6, 7, 8], 39⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩, ⟨4433632643591, 2, [3, 4, 5, 6, 8], 32⟩
]

private theorem localIndexSound123 : checkSeedIndex localPlan123 localIndex123 = true :=
  index_of_summary_map localPlan123 (by decide +kernel)

private def localTags123 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 4214425582865943753947872057650424778259874019039772703, 392324983615833822198893359803959169222558922207593693231, 2975257896730153933563219053809412726598625199202046044,
  393182455486116836292353465933277358153488087971839148064, 397012181593456690765457551383905161488967817725466447973, 2394559451771565640645123529695040101000476062724329574, 2969248110027757063383897413431274487900734303994576922,
  400178935664084051341259865207664278843974330719676727328, 3160818821779622307883271846162057882137283881361543246, 394432143154391857662311779745718631386781757265940840482, 3065036388862362857052744223633632370134420636311621704,
  399987366413187070510730953726474911452880856882547392545, 3160818821779622307883271846162057882137283864181411843, 392612304698431665619406304575835435707321005250953084962, 3160818821779622307883271846162057882137265992825638933,
  392612304698431665619406304575835435707303835273078767650, 2394559359065967566777140790297240270102682613894615061, 3256601347268691694440883660280410891051989277253500954, 2490341791984641252833911423588075605395190456528011300,
  394240499367333720859649519202620664621417300533628567583, 398448893239948283651909587925093459198485747885587693581, 399221225332773676979696635934782833857642278133830586368, 3160818821779622307883271846162057882137265992552939628,
  392612303236930028288503386292922440439880441337624133666, 3256601254607680139049144342970379946981235082937831445, 394336249647305559231998303985254585312434210143422185508, 3256601254607680139049144342970379946981235082668609606,
  394336249647283258486799773362113049594161561519923134500, 2394559359065967566777140790297240270102682377402650694, 4118641688536249953008549040915959535464155373025296410, 397682645560102351189502190631381815724904402691973644332,
  401615599080374892398356834434385144628334391792437432320, 392995460736749679101374238626868489808737337203949375541, 402094651549139257207261565193916196545544329092742647808, 15522543214688228359557571975509694118835293356898127879,
  3256601254607680139049144342970379946981235082675228691, 394043152800332013400886714668649673509175236662615015460, 8081348814597717724152945967210
]

private theorem localCoverage123 :
    indexedCliqueCoverage localPlan123 localIndex123 4433615346183 35183551937471 localTags123 = true := by decide +kernel

theorem localCovered123 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615346183 x) (upper : packedSubset x 35183551937471)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan123 localIndex123 localIndexSound123
    localCoverage123 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows123 kept (equal rfl ▸ correct) noClique absent

private def localKeys124 : List Nat := []

private def localRows124 : List SemanticReceipt := []

private theorem alignedRows124 :
    localRows124.map SemanticReceipt.core = localKeys124.map (fun c => c % 2^36) := by rfl

private def localPlan124 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch2[51]'(by decide), batch2[55]'(by decide), batch3[19]'(by decide), batch3[56]'(by decide), batch5[60]'(by decide),
  batch7[57]'(by decide), batch10[53]'(by decide), batch15[44]'(by decide), batch15[46]'(by decide), batch15[47]'(by decide), batch15[60]'(by decide),
  batch19[37]'(by decide), batch19[39]'(by decide), batch19[42]'(by decide), batch19[53]'(by decide), batch20[61]'(by decide), batch25[26]'(by decide),
  batch37[25]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys124.contains
  exactCore := true

private def localIndex124 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342415, 3, [3, 4, 5, 8], 35⟩, ⟨4433615346255, 3, [3, 4, 5, 8], 35⟩, ⟨4433615802967, 3, [3, 4, 5, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩,
  ⟨4442205213271, 3, [3, 4, 7, 8], 31⟩
]

private theorem localIndexSound124 : checkSeedIndex localPlan124 localIndex124 = true :=
  index_of_summary_map localPlan124 (by decide +kernel)

private def localTags124 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 3448164658741243716539610762391040287052225804125601823, 393570000413765319053674063676984293534175735849173389313, 1819864762097626364784643439009142771788845335415029764,
  394048918423711437193900674742951000524830755395036839960, 393857347712472491492092621127754455885598280780053872673, 4405930526062884749646580082133695400363800274896293892, 3448164658739854662753715032651046163324459491512877061,
  392995326278109809150863780592686228655841036478273556481, 149074840958459430557179138016368098683978647670790
]

private theorem localCoverage124 :
    indexedCliqueCoverage localPlan124 localIndex124 4433615346247 35183551937535 localTags124 = true := by decide +kernel

theorem localCovered124 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615346247 x) (upper : packedSubset x 35183551937535)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan124 localIndex124 localIndexSound124
    localCoverage124 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows124 kept (equal rfl ▸ correct) noClique absent

private def localKeys125 : List Nat := []

private def localRows125 : List SemanticReceipt := []

private theorem alignedRows125 :
    localRows125.map SemanticReceipt.core = localKeys125.map (fun c => c % 2^36) := by rfl

private def localPlan125 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[14]'(by decide), batch0[15]'(by decide), batch0[25]'(by decide),
  batch0[52]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[33]'(by decide), batch1[54]'(by decide), batch2[0]'(by decide),
  batch2[6]'(by decide), batch2[8]'(by decide), batch3[6]'(by decide), batch3[7]'(by decide), batch3[8]'(by decide), batch3[12]'(by decide),
  batch3[13]'(by decide), batch3[31]'(by decide), batch3[33]'(by decide), batch3[34]'(by decide), batch4[4]'(by decide), batch4[14]'(by decide),
  batch4[28]'(by decide), batch6[12]'(by decide), batch7[7]'(by decide), batch7[15]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide),
  batch10[59]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch12[41]'(by decide), batch12[43]'(by decide), batch12[44]'(by decide),
  batch14[32]'(by decide), batch15[9]'(by decide), batch15[44]'(by decide), batch15[49]'(by decide), batch16[15]'(by decide), batch16[16]'(by decide),
  batch17[47]'(by decide), batch17[50]'(by decide), batch17[55]'(by decide), batch18[1]'(by decide), batch18[8]'(by decide), batch18[14]'(by decide),
  batch20[46]'(by decide), batch25[34]'(by decide), batch34[29]'(by decide), batch35[47]'(by decide), batch35[48]'(by decide), batch37[27]'(by decide),
  batch37[28]'(by decide), batch37[62]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys125.contains
  exactCore := true

private def localIndex125 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615341071, 3, [3, 7, 8, 9], 17⟩, ⟨4433615341079, 3, [3, 7, 8, 9], 17⟩, ⟨4433615602191, 3, [5, 7, 8, 9], 23⟩,
  ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩,
  ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4433615341087, 3, [3, 7, 8, 9], 39⟩, ⟨4433615341103, 3, [3, 7, 8, 9], 36⟩, ⟨4433615341111, 3, [3, 7, 8, 9], 39⟩, ⟨4433615341327, 3, [3, 7, 8, 9], 19⟩,
  ⟨4433615341335, 3, [3, 7, 8, 9], 35⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615349271, 3, [3, 4, 6, 7], 35⟩, ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433648895511, 3, [3, 6, 7, 8], 39⟩, ⟨4433649156623, 3, [3, 5, 7, 8], 51⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩,
  ⟨4435762759191, 3, [0, 4, 7], 25⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910308367, 3, [3, 5, 7, 8], 43⟩, ⟨4437910308375, 3, [3, 7, 8, 9], 21⟩,
  ⟨4442205275671, 3, [3, 4, 7, 8], 23⟩, ⟨4442272383511, 3, [3, 4, 6, 7], 29⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500241943, 3, [3, 4, 7], 24⟩, ⟨4450795210255, 3, [1, 3, 7, 8], 31⟩, ⟨4450795210263, 3, [3, 4, 7, 8], 29⟩,
  ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334817807, 3, [3, 7, 8, 9], 23⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4571054229015, 2, [3, 4, 7, 8, 9], 20⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩,
  ⟨4433615603239, 3, [3, 4, 7, 8], 41⟩, ⟨4433648895535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4437910307639, 3, [3, 5, 8], 27⟩, ⟨4436836566567, 3, [3, 5, 8], 27⟩, ⟨4442205275671, 3, [3, 4, 6, 7], 33⟩,
  ⟨4442205275687, 3, [3, 4, 7, 8], 41⟩, ⟨4442205536783, 3, [5, 7, 8], 32⟩
]

private theorem localIndexSound125 : checkSeedIndex localPlan125 localIndex125 = true :=
  index_of_summary_map localPlan125 (by decide +kernel)

private def localTags125 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 392324912092816919916432063839688443719815443606828810272, 3065036480296816752912584158359540769837794048977670185, 393378437009609810687525436960432666446182802142563270689,
  395868800723538803564374883031009842298592979971673231360, 2490341791983227017628437842864696520071918978699235378, 395006757367945020814733609247355225074248925290428366879, 2394559359065967566777140790246541258295530305491636250,
  393474235518955524903583142547684356806603723289156059162, 393091142326099960069686652058522854160401157641455603722, 3448164750241210113426014300967794695679930502548688903, 2490341791983227038927565025849242830476923648497946630,
  395581478271541414094024212993611169431789848291279110175, 2490341791983227017628437842863487631146355455485743112, 392995323355619470004074786824583194176360848834116452383, 2490341791983227017628437837893593512930112535011070001,
  392995323355619469663792416576060696188064447844327620639, 1724076483106929646393377957518786157746116146251763738, 396251864687588173314729798966447487148007202096053485587, 394719407146011555713765344847137115284428956364905189429,
  3160818821779622307883271846162057882137283653728079895, 394527843741834778678806228426215987754978376930145075234, 3065036388862362857052744223633632370134420636575272982, 396156152407418528804908546017564277039053252393277980705,
  3160818821779622329057781691138904233252179439635398690, 393091140864598322398485790043323953497857094480923197474, 3448164658739854662753715032651046163324477109737951239, 394623624713161190331603026144995876607351876781592612869,
  3448164658739854662753715032651046163324459491512881171, 394144753471111362563833056202441175567155308885275447311, 3448164658739854662753715032651046163324459491512877061, 394144715472046491215039229455747688190067666578971824142,
  63
]

private theorem localCoverage125 :
    indexedCliqueCoverage localPlan125 localIndex125 4433615341063 35183551932223 localTags125 = true := by decide +kernel

theorem localCovered125 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615341063 x) (upper : packedSubset x 35183551932223)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan125 localIndex125 localIndexSound125
    localCoverage125 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows125 kept (equal rfl ▸ correct) noClique absent

private def localKeys126 : List Nat := []

private def localRows126 : List SemanticReceipt := []

private theorem alignedRows126 :
    localRows126.map SemanticReceipt.core = localKeys126.map (fun c => c % 2^36) := by rfl

private def localPlan126 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[13]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide),
  batch0[60]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch2[0]'(by decide),
  batch2[3]'(by decide), batch3[11]'(by decide), batch3[13]'(by decide), batch3[34]'(by decide), batch4[4]'(by decide), batch4[14]'(by decide),
  batch4[27]'(by decide), batch5[61]'(by decide), batch6[12]'(by decide), batch7[7]'(by decide), batch7[59]'(by decide), batch10[55]'(by decide),
  batch11[5]'(by decide), batch11[57]'(by decide), batch12[39]'(by decide), batch15[9]'(by decide), batch15[44]'(by decide), batch16[16]'(by decide),
  batch19[32]'(by decide), batch19[33]'(by decide), batch19[34]'(by decide), batch19[35]'(by decide), batch37[23]'(by decide), batch55[37]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys126.contains
  exactCore := true

private def localIndex126 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340175, 3, [3, 7, 8, 9], 21⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩,
  ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩,
  ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨4433615341207, 3, [3, 7, 8, 9], 21⟩, ⟨4433615341335, 3, [3, 7, 8, 9], 35⟩, ⟨4433615349271, 3, [3, 4, 6, 7], 35⟩, ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433648895511, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435762823831, 3, [2, 3, 7], 26⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4442272383511, 3, [3, 4, 6, 7], 29⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795210263, 3, [3, 4, 7, 8], 29⟩,
  ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341239, 3, [3, 4, 5, 8], 33⟩, ⟨4433615341199, 3, [3, 7, 8, 9], 25⟩, ⟨4442205210263, 3, [3, 4, 6, 7], 33⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound126 : checkSeedIndex localPlan126 localIndex126 = true :=
  index_of_summary_map localPlan126 (by decide +kernel)

private def localTags126 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 3543948553069548484971395257591621886985707798986293280, 3543948553069548463693038371247579475272971147197288461, 395677197768386913205665287148154338880460862635228467213,
  389157055655136955444345288840007695158759596350246923, 3448164658739854662753715032651046163324459491512877061, 2496300425124760973405084212452685931413799806209495042, 393282661793726260727140640819028663770194327616926777375,
  6040231348027972777820600642399452950915152394566897673, 3065036388862362857052744223633632370134420816694345731, 392324865234199816147649906853774386330546696140355665953, 478910704267996639495507396489324515147264109492047901,
  395479683129520623988840290559989735155224440836356964365, 2969248200949283270872236285456086907731696053744373770, 393186888220582859219461711470158228557799366666450173984, 114089140588222405739311996160169491738246464868378
]

private theorem localCoverage126 :
    indexedCliqueCoverage localPlan126 localIndex126 4433615341191 35183551932351 localTags126 = true := by decide +kernel

theorem localCovered126 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615341191 x) (upper : packedSubset x 35183551932351)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan126 localIndex126 localIndexSound126
    localCoverage126 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows126 kept (equal rfl ▸ correct) noClique absent

private def localKeys127 : List Nat := []

private def localRows127 : List SemanticReceipt := []

private theorem alignedRows127 :
    localRows127.map SemanticReceipt.core = localKeys127.map (fun c => c % 2^36) := by rfl

private def localPlan127 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch0[52]'(by decide),
  batch0[60]'(by decide), batch1[4]'(by decide), batch1[10]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch2[55]'(by decide), batch3[9]'(by decide), batch3[10]'(by decide), batch3[30]'(by decide), batch3[56]'(by decide),
  batch4[2]'(by decide), batch4[14]'(by decide), batch4[27]'(by decide), batch4[28]'(by decide), batch5[60]'(by decide), batch6[8]'(by decide),
  batch7[7]'(by decide), batch7[57]'(by decide), batch10[53]'(by decide), batch12[39]'(by decide), batch12[41]'(by decide), batch12[43]'(by decide),
  batch15[44]'(by decide), batch15[60]'(by decide), batch16[15]'(by decide), batch17[48]'(by decide), batch19[29]'(by decide), batch19[30]'(by decide),
  batch19[31]'(by decide), batch19[35]'(by decide), batch19[36]'(by decide), batch37[23]'(by decide), batch37[27]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys127.contains
  exactCore := true

private def localIndex127 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩,
  ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615341135, 3, [3, 7, 8, 9], 21⟩, ⟨4433615275607, 3, [3, 4, 8, 9], 27⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩, ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433648895511, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910308367, 3, [3, 5, 7, 8], 43⟩,
  ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450795210255, 3, [1, 3, 7, 8], 31⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615341175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341199, 3, [3, 7, 8, 9], 25⟩, ⟨4433615341391, 3, [3, 7, 8, 9], 23⟩, ⟨4442205210263, 3, [3, 4, 6, 7], 33⟩, ⟨4442205275671, 3, [3, 4, 6, 7], 33⟩
]

private theorem localIndexSound127 : checkSeedIndex localPlan127 localIndex127 = true :=
  index_of_summary_map localPlan127 (by decide +kernel)

private def localTags127 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 3448164658741251202855528960224857995338804038056542239, 395772978830567955636012556233916577203014063304835338255, 3256601254607680139049144342970379946981235082668605444,
  392899542384203840738186316140795108066250829977598427172, 392797815933006711964278887193535287877071905933813022746, 395575418885641525895847135961580528394442648472877273121, 2969248110027757063383897408405693854028420031537414207,
  393755625646046499044496660985346631797100503097468321824, 389162901617085128951708530411752048364447525427417088, 3448164658739854662753715032651046163324459491512877061, 2496300425147062399287773327467605291610858455469985830,
  395485624133720975961150189320551272085182231172148625439, 7381170792292176213703180430953245461552060117678821408, 2969248110027757063383897408405693854028420031537414152, 393755625646046499044491468688488096969471972601139101728,
  389162901617085128951708530411752048364447564082122752, 3448164658739854662753715032651046163324459491512877061, 2496300425124761313697835885565753004393758055488819237, 393474222274832859503542900745909805459829771901838819359,
  103768290212111727904505434055464283624918094647307
]

private theorem localCoverage127 :
    indexedCliqueCoverage localPlan127 localIndex127 4433615341127 35183551932415 localTags127 = true := by decide +kernel

theorem localCovered127 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615341127 x) (upper : packedSubset x 35183551932415)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan127 localIndex127 localIndexSound127
    localCoverage127 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows127 kept (equal rfl ▸ correct) noClique absent

private def localKeys128 : List Nat := []

private def localRows128 : List SemanticReceipt := []

private theorem alignedRows128 :
    localRows128.map SemanticReceipt.core = localKeys128.map (fun c => c % 2^36) := by rfl

private def localPlan128 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[15]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide),
  batch1[58]'(by decide), batch2[16]'(by decide), batch2[51]'(by decide), batch2[55]'(by decide), batch3[6]'(by decide), batch3[7]'(by decide),
  batch3[8]'(by decide), batch3[11]'(by decide), batch3[13]'(by decide), batch3[27]'(by decide), batch3[31]'(by decide), batch3[33]'(by decide),
  batch3[34]'(by decide), batch3[56]'(by decide), batch3[61]'(by decide), batch4[4]'(by decide), batch4[6]'(by decide), batch4[14]'(by decide),
  batch4[28]'(by decide), batch5[60]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide), batch6[12]'(by decide), batch7[7]'(by decide),
  batch7[9]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide), batch7[59]'(by decide), batch10[53]'(by decide), batch10[55]'(by decide),
  batch11[4]'(by decide), batch11[6]'(by decide), batch11[57]'(by decide), batch11[60]'(by decide), batch12[41]'(by decide), batch12[43]'(by decide),
  batch12[44]'(by decide), batch14[34]'(by decide), batch15[9]'(by decide), batch15[44]'(by decide), batch15[47]'(by decide), batch15[60]'(by decide),
  batch16[15]'(by decide), batch16[16]'(by decide), batch17[47]'(by decide), batch17[51]'(by decide), batch19[29]'(by decide), batch19[31]'(by decide),
  batch19[32]'(by decide), batch19[34]'(by decide), batch19[50]'(by decide), batch19[51]'(by decide), batch34[29]'(by decide), batch35[47]'(by decide),
  batch35[48]'(by decide), batch37[23]'(by decide), batch37[25]'(by decide), batch37[27]'(by decide), batch53[51]'(by decide), batch55[37]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys128.contains
  exactCore := true

private def localIndex128 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615341079, 3, [3, 7, 8, 9], 17⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615341087, 3, [3, 7, 8, 9], 39⟩, ⟨4433615341103, 3, [3, 7, 8, 9], 36⟩,
  ⟨4433615341111, 3, [3, 7, 8, 9], 39⟩, ⟨4433615341207, 3, [3, 7, 8, 9], 21⟩, ⟨4433615341335, 3, [3, 7, 8, 9], 35⟩, ⟨4433615345167, 3, [3, 7, 8, 9], 32⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩,
  ⟨4433615349271, 3, [3, 4, 6, 7], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433648895511, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩, ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910308367, 3, [3, 5, 7, 8], 43⟩,
  ⟨4437910308375, 3, [3, 7, 8, 9], 21⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩, ⟨4442272383511, 3, [3, 4, 6, 7], 29⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4450795210255, 3, [1, 3, 7, 8], 31⟩, ⟨4450795210263, 3, [3, 4, 7, 8], 29⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341175, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341239, 3, [3, 4, 5, 8], 33⟩, ⟨4433615345231, 3, [3, 4, 5, 8], 35⟩, ⟨4433615345295, 3, [3, 4, 5, 8], 35⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4437910307639, 3, [3, 5, 8], 27⟩,
  ⟨4436836566567, 3, [3, 5, 8], 27⟩, ⟨4442205210263, 3, [3, 4, 6, 7], 33⟩, ⟨4442205213271, 3, [3, 4, 7, 8], 31⟩, ⟨4442205275671, 3, [3, 4, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound128 : checkSeedIndex localPlan128 localIndex128 = true :=
  index_of_summary_map localPlan128 (by decide +kernel)

private def localTags128 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 392995315956899836565481177733358077555212971401373745178, 392899591984092671160584128856267349243740980466730209282, 3735513418747962489246745536482261420738457179148849152,
  3166822762252428374228921400837747295547572709292048424, 395102550031083830192673755201373001715332345428898480162, 3065036388862362857052744223633632371291018981079978012, 395006754444473424719057050729785800251159242961951260705,
  2969248110027757063383897408405693854016615735100772375, 395198279848960909879940657184056047977364415623077101600, 3065036388862362857052744223633632371290737510398300188, 395006755905372931380747612334680181195756402752599752737,
  3065036388862362857052744223633632370134438284595957784, 395006754443871294049844694130995347557135897936212918305, 2298771080231360411963252728277938890521672377586487319, 3166850530783537661425583895161774088206849865265315865,
  394336278876267869740395410292187191770953269613519175714, 3448164658739854662753715032651046163324459491512881170, 394048933039240736851351594117766706767729362079011835916, 3256601254607680139049144342970379946981235082668605444,
  394432061309073625465077512961802627077135853879334731812, 3448164658739854662753715032651046163324459491512881168, 393953153529460556873810836413056850769898453963233169419, 3448164658739854662753715032651046163324459491512877061,
  393953152067936618797704195289371947507714255449462149130, 2490341791983227017628437837893518433516408450903965759, 3166847607780262999578531809233377466059224154472710175, 2975281280600229337784216745582531867854564588322553890,
  396539279214680726885874262403010667800036182526158503968, 397018112457754912487713893645799569087424913694628380705, 397778379763755504380178021278078790879330809161774927916, 2394559359065967566777140790297240270102682613893693445,
  3256601346599654025778449403939032749269649138219155482, 394048931577739098839883942230660062969147830225395908644, 478972085685111491453983000428098820912055197498605646, 393085158846917672647655373330067377055820160957945085965,
  395389885637532598508933681808415095932821104256491655168, 9673970268822568071746188715378427880581747095249686557, 2969248110027757063383897408405693854028420031537414152, 393085158846917672669073923662648203008568638135162961952,
  389187747055717454092698767489363890369071390116483072, 433796616248
]

private theorem localCoverage128 :
    indexedCliqueCoverage localPlan128 localIndex128 4433615345159 35183551936511 localTags128 = true := by decide +kernel

theorem localCovered128 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615345159 x) (upper : packedSubset x 35183551936511)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan128 localIndex128 localIndexSound128
    localCoverage128 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows128 kept (equal rfl ▸ correct) noClique absent

private def localKeys129 : List Nat := []

private def localRows129 : List SemanticReceipt := []

private theorem alignedRows129 :
    localRows129.map SemanticReceipt.core = localKeys129.map (fun c => c % 2^36) := by rfl

private def localPlan129 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[15]'(by decide), batch0[27]'(by decide), batch0[60]'(by decide),
  batch1[10]'(by decide), batch2[0]'(by decide), batch2[3]'(by decide), batch2[15]'(by decide), batch2[55]'(by decide), batch3[6]'(by decide),
  batch3[7]'(by decide), batch3[8]'(by decide), batch3[10]'(by decide), batch3[11]'(by decide), batch3[13]'(by decide), batch3[17]'(by decide),
  batch3[19]'(by decide), batch3[20]'(by decide), batch3[21]'(by decide), batch3[30]'(by decide), batch3[31]'(by decide), batch3[33]'(by decide),
  batch3[34]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch4[4]'(by decide), batch4[5]'(by decide), batch4[12]'(by decide),
  batch4[14]'(by decide), batch5[60]'(by decide), batch5[61]'(by decide), batch5[62]'(by decide), batch5[63]'(by decide), batch6[12]'(by decide),
  batch6[62]'(by decide), batch7[7]'(by decide), batch7[8]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide), batch7[59]'(by decide),
  batch10[53]'(by decide), batch10[55]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch11[7]'(by decide), batch11[57]'(by decide),
  batch11[59]'(by decide), batch12[41]'(by decide), batch12[43]'(by decide), batch12[44]'(by decide), batch14[33]'(by decide), batch15[9]'(by decide),
  batch15[44]'(by decide), batch15[46]'(by decide), batch15[60]'(by decide), batch16[2]'(by decide), batch16[15]'(by decide), batch16[16]'(by decide),
  batch17[47]'(by decide), batch18[8]'(by decide), batch19[29]'(by decide), batch19[30]'(by decide), batch19[31]'(by decide), batch19[34]'(by decide),
  batch19[42]'(by decide), batch34[29]'(by decide), batch35[47]'(by decide), batch35[48]'(by decide), batch37[23]'(by decide), batch37[27]'(by decide),
  batch43[59]'(by decide), batch53[51]'(by decide), batch55[37]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys129.contains
  exactCore := true

private def localIndex129 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615341079, 3, [3, 7, 8, 9], 17⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615341087, 3, [3, 7, 8, 9], 39⟩,
  ⟨4433615341103, 3, [3, 7, 8, 9], 36⟩, ⟨4433615341111, 3, [3, 7, 8, 9], 39⟩, ⟨4433615275607, 3, [3, 4, 8, 9], 27⟩, ⟨4433615341207, 3, [3, 7, 8, 9], 21⟩, ⟨4433615341335, 3, [3, 7, 8, 9], 35⟩, ⟨4433615342159, 3, [3, 4, 5, 8], 27⟩,
  ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615342351, 3, [3, 7, 8, 9], 27⟩, ⟨4433615343119, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩,
  ⟨4433615349271, 3, [3, 4, 6, 7], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩, ⟨4433615604239, 3, [4, 5, 7, 8], 41⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩,
  ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩,
  ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433648895511, 3, [3, 6, 7, 8], 39⟩, ⟨4433648896527, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435762825751, 3, [3, 6, 7], 26⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩,
  ⟨4435829869079, 3, [0, 4, 6, 7], 30⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910308367, 3, [3, 5, 7, 8], 43⟩, ⟨4437910308375, 3, [3, 7, 8, 9], 21⟩, ⟨4442205276687, 3, [3, 4, 6, 7], 33⟩, ⟨4442272383511, 3, [3, 4, 6, 7], 29⟩,
  ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450795210255, 3, [1, 3, 7, 8], 31⟩, ⟨4450795210263, 3, [3, 4, 7, 8], 29⟩,
  ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4571054229015, 2, [3, 4, 7, 8, 9], 20⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341239, 3, [3, 4, 5, 8], 33⟩,
  ⟨4433615342415, 3, [3, 4, 5, 8], 35⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4437910307639, 3, [3, 5, 8], 27⟩, ⟨4436836566567, 3, [3, 5, 8], 27⟩, ⟨4442205210263, 3, [3, 4, 6, 7], 33⟩, ⟨4442205275671, 3, [3, 4, 6, 7], 33⟩,
  ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound129 : checkSeedIndex localPlan129 localIndex129 = true :=
  index_of_summary_map localPlan129 (by decide +kernel)

private def localTags129 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 392606259836515137130460512299665390472905124496157573145, 397203742074540988116081297325970624234974545081469636617, 3639730985919905678927973802494241302308963034857476104,
  397401322571434163017680079323229749650004021198113472551, 396922408947219490348793478834347772137824915923908296737, 2969248110027757063383897408405769763527874530517389349, 395868797801516781427868924409687430879038329325787086880,
  2490341791983227017628437837893517659911726054778933283, 392803758490364770477679376887511931615797375938655682591, 2969248110027757063383897408405769745081411820115398694, 395964529080917795447809313276923061042437369931367514144,
  2969248110027757063383897408405693855174885307213680675, 395868748109613677394161916587653631150837576912039116832, 1819864762097626364784643439009142771791959246833455139, 399125380054908291024788276861335322027771883698555256856,
  395198325156225290984294486507910721038708907020516458529, 3256601254607680139049144342970379946981235082938290203, 394910974934760147317280021918436996729014491549728047140, 3160818821779622307883271846162057882137265992552943640,
  392708019902340510084292994084516187374023749355348164642, 3256601254607680139049144342970379946981235082938159132, 395006717907021695107557371128883374270530515645466673188, 3256601254607680139049144342970379946981235082668609559,
  394910936935717576713627607518748016483179736760863883300, 2394559359065967566777140790297240270102682377402650647, 399029599083604188305006001550586820499060727265858879514, 398742250325001008029905044633273443224060611789406208033,
  397975922170818396831672948365435999203380841412275732511, 392324855095881042570816156037386864222191970530560643125, 389145364755680750761868522294157397661277388440670267, 2298771080231360411963252728277938890521672381611970578,
  3166860761518006429741702146088029940171532064511361049, 394910974934693245081694814563484371532337129216190709794, 4405930526062884749282800017508725451155096774065917976, 3448164658739854662753715032651046163324459491512877061,
  396347726042331154453155361780925062309197903912102793230, 1819864762097626364566896248154386788748962128862711848, 484983333643820141029560411323858611912502484229750808, 2490341791983227017628437837893518433516408450907574334,
  3448164658741261751738710930779387124845282201926893599, 398454841642756758850171921737541564285338894999413067790, 6892969823818708885577165570052
]

private theorem localCoverage129 :
    indexedCliqueCoverage localPlan129 localIndex129 4433615343111 35183551938559 localTags129 = true := by decide +kernel

theorem localCovered129 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615343111 x) (upper : packedSubset x 35183551938559)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan129 localIndex129 localIndexSound129
    localCoverage129 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows129 kept (equal rfl ▸ correct) noClique absent

private def localKeys130 : List Nat := []

private def localRows130 : List SemanticReceipt := []

private theorem alignedRows130 :
    localRows130.map SemanticReceipt.core = localKeys130.map (fun c => c % 2^36) := by rfl

private def localPlan130 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group56_sharedEarTable
  accepted := localKeys130.contains
  exactCore := true

private def localIndex130 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound130 : checkSeedIndex localPlan130 localIndex130 = true :=
  index_of_summary_map localPlan130 (by decide +kernel)

private def localTags130 : Array Nat :=
  #[
  46
]

private theorem localCoverage130 :
    indexedCliqueCoverage localPlan130 localIndex130 4433615471111 35183552061991 localTags130 = true := by decide +kernel

theorem localCovered130 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615471111 x) (upper : packedSubset x 35183552061991)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan130 localIndex130 localIndexSound130
    localCoverage130 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows130 kept (equal rfl ▸ correct) noClique absent

private def localKeys131 : List Nat := [4433615471127, 4433615479319, 4433615733271, 4433615995415, 4433616257559, 4450795340311, 4450795864599, 4450796126743, 4571054424599]

private def localRows131 : List SemanticReceipt := [(ofCompact SevenBitmap.row774 SevenBitmap.bank774 SevenBitmap.checked774), (ofCompact SevenBitmap.row1026 SevenBitmap.bank1026 SevenBitmap.checked1026), (ofCompact SevenBitmap.row1260 SevenBitmap.bank1260 SevenBitmap.checked1260), (ofCompact SevenBitmap.row1295 SevenBitmap.bank1295 SevenBitmap.checked1295), (ofCompact SevenBitmap.row1305 SevenBitmap.bank1305 SevenBitmap.checked1305), (ofCompact SevenBitmap.row1140 SevenBitmap.bank1140 SevenBitmap.checked1140), (ofCompact SevenBitmap.row1162 SevenBitmap.bank1162 SevenBitmap.checked1162), (ofCompact SevenBitmap.row1170 SevenBitmap.bank1170 SevenBitmap.checked1170), (ofCompact SevenBitmap.row774 SevenBitmap.bank774 SevenBitmap.checked774)]

private theorem alignedRows131 :
    localRows131.map SemanticReceipt.core = localKeys131.map (fun c => c % 2^36) := by rfl

private def localPlan131 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[54]'(by decide), batch0[62]'(by decide),
  batch1[14]'(by decide), batch1[23]'(by decide), batch1[25]'(by decide), batch1[36]'(by decide), batch1[39]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[59]'(by decide), batch1[60]'(by decide), batch1[61]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide),
  batch2[18]'(by decide), batch2[32]'(by decide), batch2[34]'(by decide), batch2[35]'(by decide), batch4[32]'(by decide), batch6[23]'(by decide),
  batch6[31]'(by decide), batch6[39]'(by decide), batch7[16]'(by decide), batch7[43]'(by decide), batch7[60]'(by decide), batch8[6]'(by decide),
  batch8[15]'(by decide), batch8[31]'(by decide), batch8[37]'(by decide), batch11[9]'(by decide), batch11[17]'(by decide), batch12[57]'(by decide),
  batch13[39]'(by decide), batch13[47]'(by decide), batch14[36]'(by decide), batch14[39]'(by decide), batch15[4]'(by decide), batch15[9]'(by decide),
  batch15[49]'(by decide), batch15[50]'(by decide), batch16[24]'(by decide), batch16[28]'(by decide), batch17[31]'(by decide), batch17[42]'(by decide),
  batch18[51]'(by decide), batch20[59]'(by decide), batch24[57]'(by decide), batch25[40]'(by decide), batch25[60]'(by decide), batch37[59]'(by decide),
  batch37[61]'(by decide), batch41[8]'(by decide), batch41[11]'(by decide), batch43[39]'(by decide), batch51[39]'(by decide), batch53[48]'(by decide),
  batch53[51]'(by decide), batch55[37]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys131.contains
  exactCore := true

private def localIndex131 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433648960023, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4437910372887, 3, [5, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩,
  ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨22025801327127, 2, [4, 5, 6, 7, 9], 13⟩, ⟨22025801581079, 3, [0, 7, 8, 9], 15⟩, ⟨22025801843223, 3, [0, 7, 8, 9], 15⟩, ⟨4433615938071, 3, [4, 5, 7, 8], 23⟩, ⟨4433632248343, 3, [4, 5, 8, 9], 20⟩,
  ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433632707095, 3, [5, 7, 8, 9], 28⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682457111, 2, [3, 4, 6, 7, 8], 26⟩, ⟨4433682579991, 3, [3, 6, 7, 8], 23⟩,
  ⟨4433682973207, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433699226135, 3, [3, 6, 7, 8], 27⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762831895, 3, [0, 4, 7], 32⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩, ⟨4437910635031, 3, [2, 5, 7, 8], 43⟩,
  ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4436903739927, 3, [3, 5, 7, 8], 29⟩, ⟨4442205282839, 3, [3, 4, 7, 9], 29⟩, ⟨4442205405719, 3, [3, 4, 7, 9], 19⟩, ⟨4442238829079, 3, [3, 4, 7, 9], 31⟩, ⟨4442272383511, 3, [3, 4, 6, 7], 29⟩,
  ⟨4446500241943, 3, [3, 4, 7], 24⟩, ⟨4445426565655, 3, [5, 7, 8], 26⟩, ⟨4450795282967, 2, [4, 5, 7, 8, 9], 21⟩, ⟨4450795536919, 3, [0, 5, 7, 8], 15⟩, ⟨4455090242071, 3, [2, 5, 7, 8], 39⟩, ⟨4459385143831, 3, [3, 4, 7, 9], 22⟩,
  ⟨22025801515543, 3, [0, 7, 8, 9], 19⟩, ⟨4433615741463, 3, [4, 5, 7, 8], 23⟩, ⟨4433632584215, 3, [0, 4, 5], 32⟩, ⟨4433648902679, 2, [3, 4, 6, 8], 28⟩, ⟨4433649549847, 3, [3, 5, 7, 8], 23⟩, ⟨4442205479447, 3, [0, 4, 7], 30⟩,
  ⟨4442205536791, 3, [0, 7, 8], 26⟩, ⟨4450795545111, 2, [0, 4, 5, 7, 8], 23⟩, ⟨4450795741719, 2, [0, 3, 4, 5, 7], 23⟩, ⟨4459385152023, 3, [3, 4, 7], 26⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4571054752279, 3, [3, 4, 5, 7], 27⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound131 : checkSeedIndex localPlan131 localIndex131 = true :=
  index_of_summary_map localPlan131 (by decide +kernel)

private def localTags131 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516433045940827583874702070720550279162104111094497318, 394044484160306337747418601725009907715043611075542388737, 4501769958324537076477600872235381652551118608591294466,
  3639730985919905700024599273767958240676004043049406512, 392324856465189992162232394937929550318829300945510273063, 2969248201573714344979987394090233641885139888207695918, 393474216520259366153323291548526732772590498760418721824,
  394521874878025682613953862415019901521103637128427999268, 393085158846917672668814305096009837673558955407142028340, 3160818821779622307883271851123565244665953232876146688, 102683218241303594834301851211791597812027597576313503778,
  3927078284404075429324747543578955683843584175778169905, 393186873605835476760909611202375749006780804773891014699, 3065036388863758376213997312635041421930819308446941217, 3065036388862362878351871649293187750184607309963067425,
  392324856465189992162232395650939566511490171265760755745, 3160818821779622307883271846162133607179412866482114571, 102683216779801957503398933008106765095744577920380960802, 3927078284404075429324747543578955665396840102068618289,
  397497017314520789175042462216235993585708526138628505643, 3256601254607680139049144342970455598233872228056961059, 102774549031488194387795573909676168007796921707736137764, 4118641688536249953008549040916034467298840094537682962,
  395677192012878174910016234724385507941827996800714211372, 3160818821779622307883271846162057883293301404552466466, 102683215318300320172496014804421932379461558264448417826, 395958587986042596845664029674873546358941061844883866673,
  3256601254607680139049144347954856826293934943637147648, 395006760291082085655658334775715617288244353435537965092, 397880154354121733555027741466144399891657463531832872987, 3256601254607680139049144342970379948143181542194941985,
  57188830232358269116428087919542701330481
]

private theorem localCoverage131 :
    indexedCliqueCoverage localPlan131 localIndex131 4433615471127 35183552061975 localTags131 = true := by decide +kernel

theorem localCovered131 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615471127 x) (upper : packedSubset x 35183552061975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan131 localIndex131 localIndexSound131
    localCoverage131 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows131 kept (equal rfl ▸ correct) noClique absent

private def localKeys132 : List Nat := [4433615471159]

private def localRows132 : List SemanticReceipt := [(ofCompact SevenBitmap.row1010 SevenBitmap.bank1010 SevenBitmap.checked1010)]

private theorem alignedRows132 :
    localRows132.map SemanticReceipt.core = localKeys132.map (fun c => c % 2^36) := by rfl

private def localPlan132 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch1[25]'(by decide), batch1[36]'(by decide),
  batch1[39]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide),
  batch3[29]'(by decide), batch4[26]'(by decide), batch6[7]'(by decide), batch6[32]'(by decide), batch7[6]'(by decide), batch7[43]'(by decide),
  batch7[56]'(by decide), batch11[4]'(by decide), batch13[39]'(by decide), batch14[30]'(by decide), batch15[50]'(by decide), batch16[14]'(by decide),
  batch17[31]'(by decide), batch20[51]'(by decide), batch21[6]'(by decide), batch25[40]'(by decide), batch25[55]'(by decide), batch40[47]'(by decide),
  batch43[37]'(by decide), batch51[39]'(by decide), batch52[38]'(by decide), batch53[51]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys132.contains
  exactCore := true

private def localIndex132 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4437910372887, 3, [5, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩,
  ⟨4433615348279, 3, [4, 7, 8, 9], 19⟩, ⟨4433615864375, 3, [5, 7, 8, 9], 19⟩, ⟨4433632117303, 3, [4, 5, 8, 9], 20⟩, ⟨4433632576055, 3, [5, 7, 8, 9], 28⟩, ⟨4433648894519, 3, [3, 7, 8, 9], 27⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4442205274679, 3, [3, 4, 7, 9], 29⟩, ⟨4445426565655, 3, [5, 7, 8], 26⟩, ⟨4450795209271, 3, [5, 7, 8, 9], 25⟩,
  ⟨4455090242071, 3, [2, 5, 7, 8], 39⟩, ⟨4433615610423, 3, [4, 5, 7, 8], 33⟩, ⟨4433615872567, 3, [4, 5, 7, 8], 33⟩, ⟨4433648902679, 2, [3, 4, 6, 8], 28⟩, ⟨4433649418807, 3, [3, 5, 7, 8], 29⟩, ⟨4450795217463, 3, [4, 5, 7, 8], 33⟩,
  ⟨4459385143863, 3, [0, 7, 8], 30⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4446500241943, 3, [0, 3, 7], 28⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound132 : checkSeedIndex localPlan132 localIndex132 = true :=
  index_of_summary_map localPlan132 (by decide +kernel)

private def localTags132 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516421353927728936459241457476099926642318499453009958, 3166802300136776351677570424118296251884322584600842241, 3160818821779622329114897828079276514897395932538863650,
  394144712548708696868144015483350778062685357282869641250, 392420646205548536712556717919144689114771680075307356178, 392702034961701200454203949151783285363861690107400556553, 3160818821779622307883271851111475746657911768059678720,
  394521873507066456099702828342252204545338650083073458210, 395006738367687794587802280784125875638070723121307258880, 3166765762751941170723234206355511203969009134255865881, 1819864764619008473304504401693254943792389036005654562,
  393468287116728261196898074299356538690336543920426123288, 394144728625695023157271220294148862551048467089501261857, 392995311662913648312740352186630044358727656039092260882, 6022940172511962005727099396418989158022564064526370
]

private theorem localCoverage132 :
    indexedCliqueCoverage localPlan132 localIndex132 4433615471159 35183552062007 localTags132 = true := by decide +kernel

theorem localCovered132 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615471159 x) (upper : packedSubset x 35183552062007)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan132 localIndex132 localIndexSound132
    localCoverage132 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows132 kept (equal rfl ▸ correct) noClique absent

private def localKeys133 : List Nat := [4433615471119, 4433615471151, 4433615995407]

private def localRows133 : List SemanticReceipt := [(ofCompact SevenBitmap.row773 SevenBitmap.bank773 SevenBitmap.checked773), (ofCompact SevenBitmap.row1009 SevenBitmap.bank1009 SevenBitmap.checked1009), (ofCompact SevenBitmap.row1294 SevenBitmap.bank1294 SevenBitmap.checked1294)]

private theorem alignedRows133 :
    localRows133.map SemanticReceipt.core = localKeys133.map (fun c => c % 2^36) := by rfl

private def localPlan133 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[18]'(by decide), batch0[25]'(by decide), batch0[44]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide),
  batch1[24]'(by decide), batch1[33]'(by decide), batch1[45]'(by decide), batch1[51]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide),
  batch2[8]'(by decide), batch2[17]'(by decide), batch2[33]'(by decide), batch4[8]'(by decide), batch4[25]'(by decide), batch4[30]'(by decide),
  batch4[36]'(by decide), batch6[38]'(by decide), batch7[15]'(by decide), batch7[21]'(by decide), batch7[42]'(by decide), batch10[4]'(by decide),
  batch12[37]'(by decide), batch12[56]'(by decide), batch13[37]'(by decide), batch14[41]'(by decide), batch15[48]'(by decide), batch16[19]'(by decide),
  batch16[27]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide), batch17[29]'(by decide), batch17[41]'(by decide), batch17[47]'(by decide),
  batch17[52]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch18[0]'(by decide), batch18[1]'(by decide), batch18[2]'(by decide),
  batch18[14]'(by decide), batch20[41]'(by decide), batch24[55]'(by decide), batch24[56]'(by decide), batch25[41]'(by decide), batch25[49]'(by decide),
  batch36[53]'(by decide), batch37[60]'(by decide), batch37[62]'(by decide), batch41[1]'(by decide), batch41[9]'(by decide), batch51[42]'(by decide),
  batch51[43]'(by decide), batch52[51]'(by decide), batch56[53]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys133.contains
  exactCore := true

private def localIndex133 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615348239, 3, [4, 7, 8, 9], 21⟩, ⟨4433615602191, 3, [5, 7, 8, 9], 23⟩, ⟨4433632117263, 3, [4, 5, 8, 9], 20⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4437910307343, 3, [5, 7, 8, 9], 31⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4450795209231, 3, [5, 7, 8, 9], 21⟩, ⟨4502334816783, 3, [5, 7, 8, 9], 15⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩,
  ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433615610383, 3, [4, 5, 7, 8], 45⟩, ⟨4433615864367, 3, [5, 7, 8, 9], 21⟩, ⟨4433615872527, 3, [4, 5, 7, 8], 49⟩,
  ⟨4433616126479, 3, [3, 4, 5, 7], 23⟩, ⟨4433632641551, 3, [5, 7, 8, 9], 36⟩, ⟨4433649156623, 3, [3, 5, 7, 8], 51⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433665671695, 3, [3, 6, 7, 8], 43⟩, ⟨4433632059919, 3, [1, 4, 8, 9], 24⟩,
  ⟨4437910249999, 3, [1, 7], 25⟩, ⟨4437910569487, 3, [3, 5, 7], 31⟩, ⟨4437943861775, 3, [3, 5, 8], 25⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4445426500111, 3, [5, 7, 8], 26⟩, ⟨4450795217423, 3, [4, 7, 8], 23⟩,
  ⟨4450795471375, 3, [1, 5, 7, 8], 35⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4455090176527, 3, [3, 5, 7], 27⟩, ⟨4459385143823, 3, [3, 4, 7], 30⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩,
  ⟨4502334759439, 3, [3, 4, 7, 8], 23⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4519514685967, 3, [1, 5, 7, 8], 31⟩,
  ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨4433615348271, 3, [4, 7, 8, 9], 31⟩, ⟨4433632379431, 3, [1, 4, 5, 8], 30⟩, ⟨4433632379407, 3, [4, 5, 8], 33⟩, ⟨4433648902695, 3, [3, 4, 7, 8], 33⟩, ⟨4433648968207, 2, [1, 3, 4, 6, 8], 28⟩,
  ⟨4437943927311, 3, [3, 5, 7, 8], 33⟩, ⟨4442205536807, 3, [0, 7, 8], 30⟩, ⟨4442205536783, 3, [5, 7, 8], 32⟩, ⟨4450795209263, 3, [5, 7, 8, 9], 37⟩, ⟨4450795733519, 3, [5, 7, 8, 9], 23⟩, ⟨4436836573735, 3, [5, 7, 8], 26⟩,
  ⟨4437927092743, 2, [4, 5, 7, 8], 26⟩, ⟨4450795217423, 3, [4, 5, 7, 8], 47⟩, ⟨4442205733391, 3, [1, 5, 7], 30⟩
]

private theorem localIndexSound133 : checkSeedIndex localPlan133 localIndex133 = true :=
  index_of_summary_map localPlan133 (by decide +kernel)

private def localTags133 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 393565588072929364366189835928075888947760110524371959845, 103349243627452996271209724152430273469008483835196411916, 395581456348279531978131238592207347202199074899715952653,
  3065036388863749528867266576695829001352375608927191073, 394815196886526194570150028060113553280704527406687453217, 393282657409243650139056987460672305139724564499072815109, 396060311423047321592675031865303414004556443096033723458,
  3256601254607680139049144342970455561334191631149830175, 103349243627564501358347422080154315828082022522946912292, 3448164658741246779215916884114195541512684971565518861, 3160818821779622307883596131964930355131270853013344262,
  395294109049839965079281438138064716878508646239935135778, 3256601254607680139049144342970379948135018566005362715, 396635017802526564983641097819017877085985161064107540516, 392803786258382955138848526756120964241475290353817419800,
  3256601254607680139049144342970379946981252812563025924, 392707976056979189592770425530407186544927135971844030500, 3262584733745359243939721587060295079769376869985095727, 1724076574675173381307817912071095821330000600491294756,
  3735513418747962489246745536482261419576510792636825619, 393282670653546105795907920100918117064587874183129137192, 3448164658741249161182097171698981374785763202304315427, 3448164658739854662753715037577494086785134328560160774,
  2400516530772774253886286938693570195534224282179801091, 395677193474625115312480088862513911692919354248715501594, 395294106126836690417475601730699887222999579971134033951, 3448164658739854662753715032651046164478242953374273564,
  392893596904309436561602591240387860226672319503627452453, 3256601254607680139049144347918588608975757085916598307, 397688624564081197633920519420775782084784328421915426852, 3448164658739854662753715032651046163324477096851673093,
  2490341791984629342540875362029205749128580591970881537, 392707976057001487955961236149126267242404767443068125215, 3448164658739854662753715032651046163324459491783413780, 396730775389826802821640675560721724680839591426030506027,
  3448164750040500344186205450842894130539646800677699609, 1398922166655223706949221384858393303519239
]

private theorem localCoverage133 :
    indexedCliqueCoverage localPlan133 localIndex133 4433615471119 35183552061999 localTags133 = true := by decide +kernel

theorem localCovered133 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615471119 x) (upper : packedSubset x 35183552061999)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan133 localIndex133 localIndexSound133
    localCoverage133 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows133 kept (equal rfl ▸ correct) noClique absent

private def localKeys134 : List Nat := [4433615471135]

private def localRows134 : List SemanticReceipt := [(ofCompact SevenBitmap.row775 SevenBitmap.bank775 SevenBitmap.checked775)]

private theorem alignedRows134 :
    localRows134.map SemanticReceipt.core = localKeys134.map (fun c => c % 2^36) := by rfl

private def localPlan134 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[25]'(by decide), batch0[43]'(by decide), batch0[44]'(by decide),
  batch0[52]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[24]'(by decide), batch1[33]'(by decide), batch1[36]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[17]'(by decide), batch2[33]'(by decide), batch4[8]'(by decide),
  batch4[24]'(by decide), batch4[30]'(by decide), batch6[31]'(by decide), batch6[38]'(by decide), batch7[15]'(by decide), batch7[21]'(by decide),
  batch7[42]'(by decide), batch12[56]'(by decide), batch13[39]'(by decide), batch15[48]'(by decide), batch16[27]'(by decide), batch17[29]'(by decide),
  batch17[41]'(by decide), batch20[7]'(by decide), batch25[40]'(by decide), batch37[52]'(by decide), batch40[49]'(by decide), batch51[39]'(by decide),
  batch52[38]'(by decide), batch52[51]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys134.contains
  exactCore := true

private def localIndex134 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615602191, 3, [5, 7, 8, 9], 23⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433632117263, 3, [4, 5, 8, 9], 20⟩,
  ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437910307343, 3, [5, 7, 8, 9], 31⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433615610383, 3, [4, 5, 7, 8], 45⟩,
  ⟨4433615864351, 3, [5, 7, 8, 9], 21⟩, ⟨4433615872527, 3, [4, 5, 7, 8], 49⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433632641551, 3, [5, 7, 8, 9], 36⟩, ⟨4433649156623, 3, [3, 5, 7, 8], 51⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433665671695, 3, [3, 6, 7, 8], 43⟩, ⟨4437910569487, 3, [3, 5, 7], 31⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4445426500111, 3, [5, 7, 8], 26⟩, ⟨4450795471375, 3, [1, 5, 7, 8], 35⟩, ⟨4455090176527, 3, [3, 5, 7], 27⟩,
  ⟨4459385143823, 3, [3, 4, 7], 30⟩, ⟨4433615348255, 3, [4, 7, 8, 9], 31⟩, ⟨4433648902679, 2, [3, 4, 6, 8], 28⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4450795209247, 3, [5, 7, 8, 9], 37⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩,
  ⟨4446500241943, 3, [0, 3, 7], 28⟩, ⟨4450795217423, 3, [4, 5, 7, 8], 47⟩
]

private theorem localIndexSound134 : checkSeedIndex localPlan134 localIndex134 = true :=
  index_of_summary_map localPlan134 (by decide +kernel)

private def localTags134 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 393757150015537601154049363148346604522461667778181333029, 395198274003064468763020512309127837396251866053489004546, 3065036388863750549729944150853824937396818833234329633,
  394815169117147657986297519273515794475542230171694268449, 392797818856075496404972097054267005410783905437266153480, 3448164658741241674788294758688553756332370969272127489, 3065036388862362857053069143266640808097789065404878857,
  3166774531605671488193216351119557477357299187436355617, 2969248110029150540882102752891263999275674145420214306, 393180939818221790722461702735932668191674141698024341536, 3065036388862362857052744228591512604711060013272797184,
  394240496442993791560704708281824000595193031378377768993, 393378476470110446124283241223091823360558106043471167512, 3065036388862362857052744223633708058283079251146575897, 395677222704412556455603166622712867641315322780459335713,
  392324850619183442838620400134966658327560561694209413128, 393953149144955637735058148387488353367405977696676745228, 63
]

private theorem localCoverage134 :
    indexedCliqueCoverage localPlan134 localIndex134 4433615471135 35183552062015 localTags134 = true := by decide +kernel

theorem localCovered134 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615471135 x) (upper : packedSubset x 35183552062015)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan134 localIndex134 localIndexSound134
    localCoverage134 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows134 kept (equal rfl ▸ correct) noClique absent

private def localKeys135 : List Nat := [4433615471383, 4433615471415, 4433615995671, 4433616257815, 4571054424855]

private def localRows135 : List SemanticReceipt := [(ofCompact SevenBitmap.row1014 SevenBitmap.bank1014 SevenBitmap.checked1014), (ofCompact SevenBitmap.row1017 SevenBitmap.bank1017 SevenBitmap.checked1017), (ofCompact SevenBitmap.row1299 SevenBitmap.bank1299 SevenBitmap.checked1299), (ofCompact SevenBitmap.row1306 SevenBitmap.bank1306 SevenBitmap.checked1306), (ofCompact SevenBitmap.row1014 SevenBitmap.bank1014 SevenBitmap.checked1014)]

private theorem alignedRows135 :
    localRows135.map SemanticReceipt.core = localKeys135.map (fun c => c % 2^36) := by rfl

private def localPlan135 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[54]'(by decide), batch0[62]'(by decide), batch1[36]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch1[63]'(by decide), batch2[5]'(by decide), batch2[10]'(by decide),
  batch2[13]'(by decide), batch2[27]'(by decide), batch2[29]'(by decide), batch3[32]'(by decide), batch3[63]'(by decide), batch4[3]'(by decide),
  batch4[21]'(by decide), batch4[26]'(by decide), batch6[11]'(by decide), batch6[25]'(by decide), batch6[31]'(by decide), batch6[34]'(by decide),
  batch7[6]'(by decide), batch7[16]'(by decide), batch7[39]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch11[4]'(by decide),
  batch11[6]'(by decide), batch12[50]'(by decide), batch14[30]'(by decide), batch14[31]'(by decide), batch14[60]'(by decide), batch16[10]'(by decide),
  batch16[21]'(by decide), batch16[25]'(by decide), batch17[39]'(by decide), batch25[30]'(by decide), batch25[55]'(by decide), batch25[57]'(by decide),
  batch37[36]'(by decide), batch37[61]'(by decide), batch41[15]'(by decide), batch45[57]'(by decide), batch52[45]'(by decide), batch53[47]'(by decide),
  batch53[48]'(by decide), batch53[51]'(by decide), batch55[29]'(by decide), batch55[37]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys135.contains
  exactCore := true

private def localIndex135 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648960023, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩,
  ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615348503, 3, [4, 7, 8, 9], 28⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615602455, 3, [5, 7, 8, 9], 15⟩,
  ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433615864375, 3, [5, 7, 8, 9], 19⟩, ⟨4433632117527, 3, [4, 5, 8, 9], 24⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩,
  ⟨4433648894519, 3, [3, 7, 8, 9], 27⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442205274679, 3, [3, 4, 7, 9], 29⟩, ⟨4442205274903, 3, [3, 7, 8, 9], 31⟩, ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩,
  ⟨4450795275031, 3, [0, 3, 7, 8], 15⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433649418807, 3, [3, 5, 7, 8], 29⟩, ⟨4433649419031, 2, [3, 5, 7, 8, 9], 22⟩,
  ⟨4441131541271, 3, [2, 3, 4, 8], 25⟩, ⟨4442205536791, 3, [0, 7, 8], 26⟩, ⟨4450795799319, 3, [3, 5, 7, 8], 23⟩, ⟨4433632125703, 3, [3, 4, 7, 8], 33⟩, ⟨4450795209527, 3, [0, 3, 7, 8], 25⟩, ⟨4571054490391, 3, [5, 7, 8, 9], 23⟩,
  ⟨4571054752279, 3, [3, 4, 5, 7], 27⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4441131606807, 3, [0, 3, 4, 8], 31⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound135 : checkSeedIndex localPlan135 localIndex135 = true :=
  index_of_summary_map localPlan135 (by decide +kernel)

private def localTags135 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683208010792133517981423785997768798046459984785702946, 393659860751483402464327560531377887048907903322699858993, 3927078284404075429324747543578955425602677985476936752,
  3262539426614775145910859379015347882369917217606991915, 3256601254607680139049469104167615408943463233566605348, 395294065204658433456740900362722529753922542969857310756, 392899530691988642927467976090839257245386506989557518366,
  3256601254607680139049144342970455635127923432803471394, 102774549030729969051045532722863953586526877416532803620, 395006755905975051500895055062563611981308827438406504460, 395198319309505106244495704047154669122579945671593230362,
  3543948553069548463693038366298161444731910338169475100, 397018129928224552119708621289384186067770650821422153766, 2394559450455817590128354799849468326865877528904404993, 4118641688536249953008549040915959535464155373025296410,
  392803803795800488774295127539705508691594927852424724524, 3065036388862362857052744223633708095177411810612351007, 396635045571592900662651604815220095224266525921983463457, 3256601254607680139049144342970379946981235082937765906,
  102774549030707668305847002099722417868254229055026823204, 395294110511209190374448997756061028602286233926514053131, 3262549656903236815404949186467487494536171545425547293, 3160818821779622307883596607364129065817378418824052772,
  2394559450567321996815549258129233144874832873507782690, 393378463226142506074517455749102978311645970676840333338, 394910989458231958183465402751268941999334465659949223985, 3448164658739854662753715032651046163324459491520286743,
  6009786479379550306530935229729856329210426619334671
]

private theorem localCoverage135 :
    indexedCliqueCoverage localPlan135 localIndex135 4433615471367 35183552062263 localTags135 = true := by decide +kernel

theorem localCovered135 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615471367 x) (upper : packedSubset x 35183552062263)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan135 localIndex135 localIndexSound135
    localCoverage135 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows135 kept (equal rfl ▸ correct) noClique absent

private def localKeys136 : List Nat := [4433615471375, 4433615471391, 4433615471407, 4433615995663]

private def localRows136 : List SemanticReceipt := [(ofCompact SevenBitmap.row1013 SevenBitmap.bank1013 SevenBitmap.checked1013), (ofCompact SevenBitmap.row1015 SevenBitmap.bank1015 SevenBitmap.checked1015), (ofCompact SevenBitmap.row1016 SevenBitmap.bank1016 SevenBitmap.checked1016), (ofCompact SevenBitmap.row1298 SevenBitmap.bank1298 SevenBitmap.checked1298)]

private theorem alignedRows136 :
    localRows136.map SemanticReceipt.core = localKeys136.map (fun c => c % 2^36) := by rfl

private def localPlan136 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[25]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide),
  batch1[33]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide),
  batch2[8]'(by decide), batch2[13]'(by decide), batch2[17]'(by decide), batch2[29]'(by decide), batch2[33]'(by decide), batch3[31]'(by decide),
  batch4[24]'(by decide), batch4[25]'(by decide), batch6[10]'(by decide), batch6[31]'(by decide), batch6[34]'(by decide), batch7[15]'(by decide),
  batch7[21]'(by decide), batch7[39]'(by decide), batch7[42]'(by decide), batch12[41]'(by decide), batch14[41]'(by decide), batch14[60]'(by decide),
  batch16[25]'(by decide), batch16[27]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide), batch17[39]'(by decide), batch17[41]'(by decide),
  batch17[47]'(by decide), batch17[49]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch18[1]'(by decide), batch18[2]'(by decide),
  batch18[14]'(by decide), batch21[21]'(by decide), batch24[56]'(by decide), batch24[58]'(by decide), batch37[52]'(by decide), batch37[60]'(by decide),
  batch37[62]'(by decide), batch38[20]'(by decide), batch40[39]'(by decide), batch40[40]'(by decide), batch41[2]'(by decide), batch41[10]'(by decide),
  batch44[32]'(by decide), batch44[33]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide), batch55[37]'(by decide), batch55[38]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys136.contains
  exactCore := true

private def localIndex136 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615602191, 3, [5, 7, 8, 9], 23⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩,
  ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩,
  ⟨4433615864351, 3, [5, 7, 8, 9], 21⟩, ⟨4433615864367, 3, [5, 7, 8, 9], 21⟩, ⟨4433632117519, 3, [4, 5, 8, 9], 24⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433649156623, 3, [3, 5, 7, 8], 51⟩,
  ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433665671695, 3, [3, 6, 7, 8], 43⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩,
  ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450795471375, 3, [1, 5, 7, 8], 35⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4459385143823, 3, [3, 4, 7], 30⟩,
  ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334817039, 3, [5, 7, 8, 9], 17⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4519514685967, 3, [1, 5, 7, 8], 31⟩,
  ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨4433616126735, 3, [3, 5, 7, 8], 29⟩, ⟨4433632379407, 3, [4, 5, 8], 33⟩, ⟨4433632576271, 3, [5, 6, 7, 8], 31⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4442205536807, 3, [0, 7, 8], 30⟩,
  ⟨4442205536783, 3, [5, 7, 8], 32⟩, ⟨4442221986575, 2, [1, 3, 4, 6, 8], 24⟩, ⟨4450795209503, 3, [1, 3, 7, 8], 25⟩, ⟨4450795209519, 3, [1, 3, 7, 8], 25⟩, ⟨4450795209487, 3, [5, 7, 8, 9], 23⟩, ⟨4450795733775, 3, [3, 5, 7, 8], 25⟩,
  ⟨4433616126751, 3, [3, 5, 7, 8], 35⟩, ⟨4433616126767, 3, [3, 5, 7, 8], 35⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩, ⟨4708493705743, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound136 : checkSeedIndex localPlan136 localIndex136 = true :=
  index_of_summary_map localPlan136 (by decide +kernel)

private def localTags136 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 103349243627609102848744483326437387264627319245958873124, 393661369112360874392360938541899969056937430100189384718, 394910982242379827127750341369474288169686210070291615801,
  3262587656815529335693811445085298399661212631270952965, 3160818821779622307883594785087376944287204889178865700, 2394559450567314170196494635045221933180231230838538274, 4118641688536249953008549040915959535464155373025296410,
  395006789520668817029520839014332935724370206051527491628, 3160818821779622307883271846162133939219117214544498715, 394527813049832078740481703603942330045751720912693231650, 2394559359065967566777466264538267083019852388689776684,
  4118641688536249953008549040915959535464155373025296410, 3262613963778101459465482545382413792718681908467138604, 3256601254607680139049467202661491847321174693992857636, 392707976057046091488083650161980680179314249150324998180,
  394911002703224354028458530200401687559406791166422286361, 3543948553069548463693038366298161444731927960419045381, 396635023648533114307263153484480089624092867354407665702, 395294107588249124767584397436867950202071823974164594707,
  1819864762097626385902043326861634326967823987189157935, 3831295851576018959288342646390428755272122105245270040, 392324859478757994379221635307984679243861075963513864233, 3065036388863749528867266497468874693484633769885438002,
  394910944242445225695486142385153131840983197506166980641, 393091092634596879034762769469233045893338849379828895749, 3256601254607680139049144342970455616674423852278419485, 392707976057046082640814802140836034261993754808222548004,
  392510473019092964325770993194886011111963133787394936856, 92166327529041640034220250196498998357249025249280
]

private theorem localCoverage136 :
    indexedCliqueCoverage localPlan136 localIndex136 4433615471375 35183552062271 localTags136 = true := by decide +kernel

theorem localCovered136 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615471375 x) (upper : packedSubset x 35183552062271)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan136 localIndex136 localIndexSound136
    localCoverage136 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows136 kept (equal rfl ▸ correct) noClique absent

private def localKeys137 : List Nat := [4433615471255, 4433615995543, 4450795340439, 4450795864727]

private def localRows137 : List SemanticReceipt := [(ofCompact SevenBitmap.row1012 SevenBitmap.bank1012 SevenBitmap.checked1012), (ofCompact SevenBitmap.row1297 SevenBitmap.bank1297 SevenBitmap.checked1297), (ofCompact SevenBitmap.row1141 SevenBitmap.bank1141 SevenBitmap.checked1141), (ofCompact SevenBitmap.row1163 SevenBitmap.bank1163 SevenBitmap.checked1163)]

private theorem alignedRows137 :
    localRows137.map SemanticReceipt.core = localKeys137.map (fun c => c % 2^36) := by rfl

private def localPlan137 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[13]'(by decide), batch0[21]'(by decide),
  batch0[22]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch0[54]'(by decide), batch0[60]'(by decide), batch0[62]'(by decide),
  batch1[4]'(by decide), batch1[25]'(by decide), batch1[31]'(by decide), batch1[36]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide),
  batch1[49]'(by decide), batch1[55]'(by decide), batch1[63]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide), batch2[12]'(by decide),
  batch2[18]'(by decide), batch2[28]'(by decide), batch3[5]'(by decide), batch3[50]'(by decide), batch3[55]'(by decide), batch3[62]'(by decide),
  batch4[20]'(by decide), batch4[27]'(by decide), batch5[59]'(by decide), batch6[3]'(by decide), batch6[24]'(by decide), batch6[33]'(by decide),
  batch7[6]'(by decide), batch7[13]'(by decide), batch7[56]'(by decide), batch7[60]'(by decide), batch8[1]'(by decide), batch8[15]'(by decide),
  batch8[37]'(by decide), batch10[52]'(by decide), batch11[5]'(by decide), batch11[9]'(by decide), batch11[13]'(by decide), batch12[39]'(by decide),
  batch12[54]'(by decide), batch13[39]'(by decide), batch14[30]'(by decide), batch14[39]'(by decide), batch15[4]'(by decide), batch15[50]'(by decide),
  batch15[59]'(by decide), batch16[9]'(by decide), batch17[31]'(by decide), batch18[10]'(by decide), batch19[27]'(by decide), batch19[28]'(by decide),
  batch19[55]'(by decide), batch21[1]'(by decide), batch24[52]'(by decide), batch25[40]'(by decide), batch25[55]'(by decide), batch25[59]'(by decide),
  batch35[46]'(by decide), batch37[35]'(by decide), batch37[61]'(by decide), batch51[39]'(by decide), batch53[31]'(by decide), batch53[51]'(by decide),
  batch55[37]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys137.contains
  exactCore := true

private def localIndex137 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340175, 3, [3, 7, 8, 9], 21⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615536791, 3, [3, 4, 5, 7, 9], 33⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4433648960023, 3, [0, 3, 8, 9], 21⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437910372887, 3, [5, 7, 8, 9], 31⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩,
  ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615340215, 3, [3, 7, 8, 9], 19⟩, ⟨4433615413911, 3, [3, 4, 5, 8, 9], 25⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615544983, 2, [3, 4, 5, 6, 7], 30⟩,
  ⟨4433615807127, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632060055, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632313991, 3, [0, 3, 5], 30⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433648894519, 3, [3, 7, 8, 9], 27⟩, ⟨4433649091223, 3, [3, 5, 6, 7], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682457111, 2, [3, 4, 6, 7, 8], 26⟩, ⟨4433682514583, 3, [3, 4, 5, 6, 8], 27⟩, ⟨4433682973207, 2, [3, 5, 6, 7, 8], 26⟩,
  ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762823831, 3, [2, 3, 7], 26⟩, ⟨4435762831895, 3, [0, 4, 7], 32⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910504087, 3, [3, 5, 7], 31⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4442205274679, 3, [3, 4, 7, 9], 29⟩, ⟨4442205405719, 3, [3, 4, 7, 9], 19⟩, ⟨4442238829079, 3, [3, 4, 7, 9], 31⟩, ⟨4445426565655, 3, [5, 7, 8], 26⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795152023, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4455090242071, 3, [2, 5, 7, 8], 39⟩, ⟨4571054359191, 3, [0, 3, 5, 8], 24⟩, ⟨4433615340207, 3, [3, 7, 8, 9], 27⟩, ⟨4433615340191, 3, [3, 7, 8, 9], 27⟩,
  ⟨4433615348407, 3, [3, 4, 7, 8], 31⟩, ⟨4433615864503, 3, [3, 5, 7, 8], 27⟩, ⟨4433632248471, 3, [3, 4, 5, 8], 39⟩, ⟨4433648902679, 2, [3, 4, 6, 8], 28⟩, ⟨4433649418807, 3, [3, 5, 7, 8], 29⟩, ⟨4433649484311, 3, [5, 7, 8, 9], 23⟩,
  ⟨4437910307511, 3, [3, 5, 8], 27⟩, ⟨4442205282967, 3, [3, 4, 6, 7], 33⟩, ⟨4442205536791, 3, [0, 7, 8], 26⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4459385275031, 3, [3, 4, 5, 7], 26⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound137 : checkSeedIndex localPlan137 localIndex137 = true :=
  index_of_summary_map localPlan137 (by decide +kernel)

private def localTags137 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394713451435828701054448924112543724611502980617331671073, 3831295851576018959288664476167411060983135219540362288, 392324877016777647454344080059488743610125455675303329833,
  3166860760202269608880543564078791311259799401366028322, 3160818821779622329229130339708582870037370592156712994, 393953121377047565363942642868350445879358049914366197794, 3448164658739854662753715032651046164489502115654144049,
  394523389016826920189161145989409719677308496120555896869, 4214425582865943753947872057650424779403243069970124871, 3256601345573803072924296744559019973048368437845884975, 3256601254607680139049470134153070612350847386659913764,
  2394559359067367169565646626658878478022596017707352100, 398837950912531751841918574315831781403393249339022180378, 2969248110027757063383897408556885675449958582614626352, 398359103055446151567878999447601429911374373433282461728,
  3160818821779622307883271846162057882137283688088342561, 3262618347480189687516515152411212102468075508677738530, 3256601254607680139049469896464957232882375527740080164, 395964584618938934836068912236419209977354900720096378916,
  395389891483939160303811602394639985710027697963780280352, 2298771080231360411963249405675963725309641048823304220, 3448164749705983381309354807453817754139515607773216793, 3448164658739854662753715037584747770835378571117203470,
  392995326278132125889411764050180630877140253128732577800, 3160818821779622307883271846162057882137283576417554463, 393474285210302490513651495126770559713739768617956016162, 3448164749705983381330123994887957064653637593090101258,
  1245160025873871440123449217065317137207030652274348040, 392324931001773496038280901337632457723126625143685840914, 3065036388863751570597815685650888887667932180347228176, 396826573899039049786166338199585627132099505938371837985,
  4996329700984512744514665451532
]

private theorem localCoverage137 :
    indexedCliqueCoverage localPlan137 localIndex137 4433615471239 35183552062143 localTags137 = true := by decide +kernel

theorem localCovered137 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615471239 x) (upper : packedSubset x 35183552062143)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan137 localIndex137 localIndexSound137
    localCoverage137 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows137 kept (equal rfl ▸ correct) noClique absent

private def localKeys138 : List Nat := [4433615471511]

private def localRows138 : List SemanticReceipt := [(ofCompact SevenBitmap.row1019 SevenBitmap.bank1019 SevenBitmap.checked1019)]

private theorem alignedRows138 :
    localRows138.map SemanticReceipt.core = localKeys138.map (fun c => c % 2^36) := by rfl

private def localPlan138 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[9]'(by decide), batch0[13]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide),
  batch0[46]'(by decide), batch0[54]'(by decide), batch0[60]'(by decide), batch0[62]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide),
  batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch1[54]'(by decide), batch1[63]'(by decide), batch2[12]'(by decide),
  batch2[28]'(by decide), batch3[57]'(by decide), batch3[62]'(by decide), batch4[20]'(by decide), batch4[27]'(by decide), batch5[61]'(by decide),
  batch7[13]'(by decide), batch7[59]'(by decide), batch10[55]'(by decide), batch12[39]'(by decide), batch12[50]'(by decide), batch14[31]'(by decide),
  batch17[39]'(by decide), batch18[10]'(by decide), batch19[27]'(by decide), batch19[28]'(by decide), batch19[56]'(by decide), batch37[61]'(by decide),
  batch52[50]'(by decide), batch53[51]'(by decide), batch53[58]'(by decide), batch53[59]'(by decide), batch55[37]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys138.contains
  exactCore := true

private def localIndex138 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340175, 3, [3, 7, 8, 9], 21⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4433648960023, 3, [0, 3, 8, 9], 21⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩,
  ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615537047, 3, [3, 5, 7, 8], 25⟩, ⟨4433615544983, 2, [3, 4, 5, 6, 7], 30⟩, ⟨4433615807127, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433649091223, 3, [3, 5, 6, 7], 31⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442205274903, 3, [3, 7, 8, 9], 31⟩,
  ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4571054359191, 3, [0, 3, 5, 8], 24⟩, ⟨4433615340207, 3, [3, 7, 8, 9], 27⟩, ⟨4433615340191, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348631, 3, [3, 4, 7, 8], 31⟩, ⟨4442205536791, 3, [0, 7, 8], 26⟩,
  ⟨4450795275159, 3, [0, 3, 7, 8], 25⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433615864479, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864495, 3, [3, 5, 7, 8], 37⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound138 : checkSeedIndex localPlan138 localIndex138 = true :=
  index_of_summary_map localPlan138 (by decide +kernel)

private def localTags138 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394042984636699874678917147288165464343669782251376345121, 392324887156724376132476902038426027909243482019495740464, 3639730985919905678927973802494165375501911255309619230,
  394815191039962125616959290912076331503550571524911534087, 395677206537285231763652346531735617996748719934571745305, 7476931394274035529532882140271868084777763646784278556, 3256601254607680139049144342970379946981235082668605444,
  394910948627262350843233261087700464788362849058824716324, 3262556964723627777616364351980808791025413114342936586, 1251141952097773355631425539087296751861311247590228004, 393665825139486940854965663486898494919151491165417832466,
  3065036388863750890022695665488806575350018543578124300, 394910948627262349141821426483008147471487261174740942881, 2394559359065967566777140795195883250207957890969899018, 393372501760831413480344585332004285641096730709633990682,
  392893596904309436540360579951673663653285893710679904256, 395964529080962383326781886619636211937268235479926181888, 335276019716
]

private theorem localCoverage138 :
    indexedCliqueCoverage localPlan138 localIndex138 4433615471495 35183552062399 localTags138 = true := by decide +kernel

theorem localCovered138 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615471495 x) (upper : packedSubset x 35183552062399)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan138 localIndex138 localIndexSound138
    localCoverage138 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows138 kept (equal rfl ▸ correct) noClique absent

private def localKeys139 : List Nat := [4433615471183, 4433615995471]

private def localRows139 : List SemanticReceipt := [(ofCompact SevenBitmap.row1011 SevenBitmap.bank1011 SevenBitmap.checked1011), (ofCompact SevenBitmap.row1296 SevenBitmap.bank1296 SevenBitmap.checked1296)]

private theorem alignedRows139 :
    localRows139.map SemanticReceipt.core = localKeys139.map (fun c => c % 2^36) := by rfl

private def localPlan139 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[24]'(by decide), batch1[33]'(by decide),
  batch1[45]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[17]'(by decide),
  batch2[33]'(by decide), batch2[55]'(by decide), batch3[2]'(by decide), batch3[3]'(by decide), batch3[4]'(by decide), batch3[30]'(by decide),
  batch3[41]'(by decide), batch3[56]'(by decide), batch4[2]'(by decide), batch5[60]'(by decide), batch6[8]'(by decide), batch6[61]'(by decide),
  batch7[21]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide), batch10[53]'(by decide), batch13[39]'(by decide), batch14[16]'(by decide),
  batch14[41]'(by decide), batch15[48]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide), batch17[29]'(by decide), batch17[41]'(by decide),
  batch17[47]'(by decide), batch17[48]'(by decide), batch20[62]'(by decide), batch20[63]'(by decide), batch21[0]'(by decide), batch21[17]'(by decide),
  batch35[43]'(by decide), batch35[44]'(by decide), batch35[45]'(by decide), batch35[56]'(by decide), batch36[53]'(by decide), batch40[38]'(by decide),
  batch41[9]'(by decide), batch53[52]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys139.contains
  exactCore := true

private def localIndex139 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437910307343, 3, [5, 7, 8, 9], 31⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩,
  ⟨4450795209231, 3, [5, 7, 8, 9], 21⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩,
  ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340127, 3, [3, 7, 8, 9], 27⟩, ⟨4433615340143, 3, [3, 7, 8, 9], 19⟩, ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩,
  ⟨4433615405655, 3, [3, 5, 8, 9], 21⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩,
  ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩,
  ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4445426500111, 3, [5, 7, 8], 26⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4455090176527, 3, [3, 5, 7], 27⟩, ⟨4459385143823, 3, [3, 4, 7], 30⟩,
  ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864431, 3, [3, 5, 7, 8], 29⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433615995479, 3, [3, 5, 7, 8], 29⟩,
  ⟨4437910307423, 3, [3, 5, 8], 27⟩, ⟨4437910307439, 3, [3, 5, 8], 27⟩, ⟨4437910307447, 3, [3, 5, 8], 27⟩, ⟨4437910372951, 3, [3, 5, 7, 8], 41⟩, ⟨4437943927311, 3, [3, 5, 7, 8], 33⟩, ⟨4450795143791, 3, [1, 3, 7, 8], 27⟩,
  ⟨4450795733519, 3, [5, 7, 8, 9], 23⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩
]

private theorem localIndexSound139 : checkSeedIndex localPlan139 localIndex139 = true :=
  index_of_summary_map localPlan139 (by decide +kernel)

private def localTags139 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 396635035340457018119247941419876237488658882926714421281, 3262549656903236475122582265529024031161564113657270299, 394144714010944873160826627404791072088131440836519329828,
  3448164658739854662753715032651046163324459491512881165, 2496328194101891289733169157661911546356816883189026832, 392324868157203090830588388781607483795661155873643823135, 1724076483106915375848671673517001647824449240557162503,
  3735513418747962489246745536482261419576510792636825619, 393091105787889992855845495226992246769135751636093304872, 3166809608470085134019923763808595975162731327280910373, 3160818821779622329031819810702999561465893468374302754,
  392612255007442909833594498952389638650852872135519764514, 3639730985919905678927973802494165374348972149926400002, 393186945219280874515796161844621053948912909194556342311, 395581451963707717749826566959375955302034250137954750472,
  2394559359065967566777466264509252844897026683898630174, 393186945219369723597528375290446080240135697655389945882, 2496294579029014453934528339351595182315180688903770120, 395772961201626780798485899107940810859121750894090125343,
  393953150606412679360524878887686036970147991837280505889, 3448164658739854662753715032651046163324459491512877061, 2496294579029014113636581675623676722538828336138817550, 392324846234678530867044615726316859164121641597035085855,
  21459124589839729326400667005581879152647
]

private theorem localCoverage139 :
    indexedCliqueCoverage localPlan139 localIndex139 4433615471175 35183552062079 localTags139 = true := by decide +kernel

theorem localCovered139 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615471175 x) (upper : packedSubset x 35183552062079)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan139 localIndex139 localIndexSound139
    localCoverage139 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows139 kept (equal rfl ▸ correct) noClique absent

private def localKeys140 : List Nat := [4433615471439]

private def localRows140 : List SemanticReceipt := [(ofCompact SevenBitmap.row1018 SevenBitmap.bank1018 SevenBitmap.checked1018)]

private theorem alignedRows140 :
    localRows140.map SemanticReceipt.core = localKeys140.map (fun c => c % 2^36) := by rfl

private def localPlan140 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[33]'(by decide), batch1[48]'(by decide),
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[17]'(by decide), batch2[33]'(by decide), batch2[55]'(by decide), batch3[2]'(by decide),
  batch3[4]'(by decide), batch3[30]'(by decide), batch3[41]'(by decide), batch3[56]'(by decide), batch4[2]'(by decide), batch5[60]'(by decide),
  batch6[8]'(by decide), batch6[61]'(by decide), batch7[21]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide), batch10[53]'(by decide),
  batch12[41]'(by decide), batch12[50]'(by decide), batch14[16]'(by decide), batch14[41]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide),
  batch17[41]'(by decide), batch17[48]'(by decide), batch18[4]'(by decide), batch20[62]'(by decide), batch21[0]'(by decide), batch21[2]'(by decide),
  batch21[17]'(by decide), batch25[56]'(by decide), batch41[10]'(by decide), batch52[49]'(by decide), batch53[52]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys140.contains
  exactCore := true

private def localIndex140 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340127, 3, [3, 7, 8, 9], 27⟩,
  ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615405655, 3, [3, 5, 8, 9], 21⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩,
  ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4459385143823, 3, [3, 4, 7], 30⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4571054228055, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433615864655, 3, [3, 5, 7, 8], 23⟩,
  ⟨4433615995479, 3, [3, 5, 7, 8], 29⟩, ⟨4433649418839, 3, [3, 5, 7, 8], 33⟩, ⟨4450795733775, 3, [3, 5, 7, 8], 25⟩, ⟨4450795275087, 3, [1, 3, 7, 8], 25⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩
]

private theorem localIndexSound140 : checkSeedIndex localPlan140 localIndex140 = true :=
  index_of_summary_map localPlan140 (by decide +kernel)

private def localTags140 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 392324882772219464139726609052504460303840527653206622241, 392324872541708002802164173190239149072957933574220746780, 2394559450366613588585784788607851352746793734640898053,
  2969248110027757063383897408405769505270079743028695076, 395006712060500834146122782395364642220378437846814490656, 392803749720506118912232334416510077175229166477379047449, 393282676500043272890791173097609472766799706106504675362,
  3256601254607680139049144342970379946981235082668605444, 103349243627452997632354768964446637236718780715417010212, 394623632020758578924942050833306274987263170386862805000, 3262581810630573369929159803336754861598732251956383747,
  2969248110027757084646676299948617999803576420086644772, 394240467212871847406380477440438128458965766310765592608, 2969248110027757063383897408405693854037163386925486098, 395006712060322428184534537410232356455750506881057095712,
  392803749720260810715048497561953184274230034419207573528, 393282676500020972145493987249591316112478611767445159970, 77
]

private theorem localCoverage140 :
    indexedCliqueCoverage localPlan140 localIndex140 4433615471431 35183552062335 localTags140 = true := by decide +kernel

theorem localCovered140 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615471431 x) (upper : packedSubset x 35183552062335)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan140 localIndex140 localIndexSound140
    localCoverage140 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows140 kept (equal rfl ▸ correct) noClique absent

private def localKeys141 : List Nat := []

private def localRows141 : List SemanticReceipt := []

private theorem alignedRows141 :
    localRows141.map SemanticReceipt.core = localKeys141.map (fun c => c % 2^36) := by rfl

private def localPlan141 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[13]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide),
  batch0[60]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide),
  batch1[54]'(by decide), batch2[55]'(by decide), batch3[4]'(by decide), batch3[41]'(by decide), batch3[55]'(by decide), batch3[56]'(by decide),
  batch4[27]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch6[61]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide),
  batch10[52]'(by decide), batch10[53]'(by decide), batch12[39]'(by decide), batch13[39]'(by decide), batch14[16]'(by decide), batch15[59]'(by decide),
  batch15[60]'(by decide), batch18[4]'(by decide), batch19[27]'(by decide), batch21[0]'(by decide), batch21[17]'(by decide), batch25[56]'(by decide),
  batch35[45]'(by decide), batch35[56]'(by decide), batch53[59]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys141.contains
  exactCore := true

private def localIndex141 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340175, 3, [3, 7, 8, 9], 21⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩,
  ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩, ⟨4433615405655, 3, [3, 5, 8, 9], 21⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4571054228055, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4433615340207, 3, [3, 7, 8, 9], 27⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433615995479, 3, [3, 5, 7, 8], 29⟩, ⟨4433649418839, 3, [3, 5, 7, 8], 33⟩,
  ⟨4437910307447, 3, [3, 5, 8], 27⟩, ⟨4437910372951, 3, [3, 5, 7, 8], 41⟩, ⟨4433615864495, 3, [3, 5, 7, 8], 37⟩
]

private theorem localIndexSound141 : checkSeedIndex localPlan141 localIndex141 = true :=
  index_of_summary_map localPlan141 (by decide +kernel)

private def localTags141 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 395000778273001426517432933471713879231176590153270493216, 394330311473871207345071530289627078789633844910971817984, 2304758943896259081738730078416694112331241125669638144,
  2490341791983227017628437842855025021280437194773889049, 392324865234199816168896782905123166719283558222672166943, 392324865234199816147649582171814985491542835298853720094, 393857388634562943692377533364157229706953324037922754570,
  3160818821779622307883271846162057882137265992552943629, 393186889682151398785960221543268877484990505920326008866, 393186889682084496550364307051840064322338528878215499802, 392420630219929746090204438787627421096337987259053899810,
  395383902158216505935192893870792840831248269641220489229, 2969248200949283270872236285457295833551310682919079947, 393186889682084496550364629673844270199902000951557423136, 24160437798253758302107322466354944479258
]

private theorem localCoverage141 :
    indexedCliqueCoverage localPlan141 localIndex141 4433615471303 35183552062463 localTags141 = true := by decide +kernel

theorem localCovered141 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615471303 x) (upper : packedSubset x 35183552062463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan141 localIndex141 localIndexSound141
    localCoverage141 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows141 kept (equal rfl ▸ correct) noClique absent

private def localKeys142 : List Nat := [4433615475223]

private def localRows142 : List SemanticReceipt := [(ofCompact SevenBitmap.row1024 SevenBitmap.bank1024 SevenBitmap.checked1024)]

private theorem alignedRows142 :
    localRows142.map SemanticReceipt.core = localKeys142.map (fun c => c % 2^36) := by rfl

private def localPlan142 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[17]'(by decide), batch0[28]'(by decide), batch0[60]'(by decide),
  batch1[10]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch1[58]'(by decide),
  batch2[10]'(by decide), batch2[16]'(by decide), batch3[22]'(by decide), batch3[23]'(by decide), batch3[24]'(by decide), batch3[36]'(by decide),
  batch3[54]'(by decide), batch4[6]'(by decide), batch4[23]'(by decide), batch4[29]'(by decide), batch4[30]'(by decide), batch6[15]'(by decide),
  batch6[16]'(by decide), batch6[36]'(by decide), batch7[9]'(by decide), batch7[20]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide),
  batch7[60]'(by decide), batch8[6]'(by decide), batch8[13]'(by decide), batch8[37]'(by decide), batch11[4]'(by decide), batch11[9]'(by decide),
  batch11[15]'(by decide), batch11[17]'(by decide), batch12[46]'(by decide), batch12[53]'(by decide), batch14[34]'(by decide), batch15[9]'(by decide),
  batch16[18]'(by decide), batch16[29]'(by decide), batch16[60]'(by decide), batch17[47]'(by decide), batch17[51]'(by decide), batch18[48]'(by decide),
  batch19[59]'(by decide), batch19[60]'(by decide), batch19[61]'(by decide), batch20[48]'(by decide), batch20[57]'(by decide), batch20[58]'(by decide),
  batch24[49]'(by decide), batch25[33]'(by decide), batch25[37]'(by decide), batch25[48]'(by decide), batch37[31]'(by decide), batch37[38]'(by decide),
  batch37[51]'(by decide), batch40[44]'(by decide), batch40[48]'(by decide), batch41[3]'(by decide), batch45[58]'(by decide), batch47[9]'(by decide),
  batch53[51]'(by decide), batch54[47]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys142.contains
  exactCore := true

private def localIndex142 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615344143, 3, [4, 5, 8, 9], 20⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩,
  ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩, ⟨4433615344159, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344175, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344183, 3, [4, 5, 8, 9], 18⟩, ⟨4433615352335, 3, [3, 4, 7, 8], 29⟩,
  ⟨4433615417879, 3, [0, 4, 8, 9], 16⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433615802895, 3, [5, 7, 8, 9], 24⟩, ⟨4433615872527, 3, [4, 5, 7, 8], 49⟩, ⟨4433632121359, 3, [4, 5, 8, 9], 24⟩,
  ⟨4433632121367, 3, [4, 5, 8, 9], 24⟩, ⟨4433632580119, 3, [5, 6, 7, 8], 31⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433682457111, 2, [3, 4, 6, 7, 8], 26⟩, ⟨4433682579991, 3, [3, 6, 7, 8], 23⟩, ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762831895, 3, [0, 4, 7], 32⟩,
  ⟨4435762893335, 3, [4, 7, 8], 26⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩, ⟨4436836569615, 3, [3, 5, 8], 27⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩, ⟨4442272383511, 3, [3, 4, 6, 7], 29⟩,
  ⟨4450795213327, 3, [4, 5, 7, 8], 39⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩, ⟨4450862318103, 2, [2, 3, 6, 7, 8], 22⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨22025801388567, 2, [3, 4, 7, 8, 9], 14⟩,
  ⟨4433615352351, 3, [3, 4, 7, 8], 33⟩, ⟨4433615352367, 3, [3, 4, 7, 8], 33⟩, ⟨4433615352375, 3, [4, 7, 8, 9], 28⟩, ⟨4433615606327, 3, [4, 5, 7, 8], 33⟩, ⟨4433615680023, 3, [0, 4, 5, 8], 35⟩, ⟨4433615737367, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433632129543, 3, [3, 4, 7, 8], 33⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433648898615, 3, [3, 6, 7, 8], 27⟩, ⟨4433649029655, 3, [3, 6, 7, 8], 27⟩, ⟨4442205278775, 3, [3, 4, 8], 25⟩, ⟨4442205286935, 3, [3, 4, 7, 8], 33⟩,
  ⟨4442205409815, 3, [3, 4, 7, 8], 33⟩, ⟨4450795213367, 3, [4, 5, 7, 8], 33⟩, ⟨4450795221527, 2, [0, 3, 4, 7, 8], 23⟩, ⟨4450795344407, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4433632580111, 3, [5, 6, 7, 8], 31⟩, ⟨4433699230215, 3, [0, 3, 6, 8], 29⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433649357335, 3, [3, 5, 6, 8], 33⟩
]

private theorem localIndexSound142 : checkSeedIndex localPlan142 localIndex142 = true :=
  index_of_summary_map localPlan142 (by decide +kernel)

private def localTags142 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 396820632804519298234691651274875399738978746910334124065, 396060390434678166632246068124548690873432714532535469104, 397778411917215234395709467168361951209591355429546299428,
  398071714833979491280877020259750723640596857553640034337, 3448164658739854662753715032651046164479932065229639719, 1819864854334909129298868369298128615142624008930856964, 3831295851576018959288342646390428755272122105245270040,
  397976012783763784693402681198627165698784625164592807977, 2394559359065967566777469037494941434453378661181755431, 393474239812941712135456097827245374486773082904179179546, 397682638161830139063351376571799551576995047269841571906,
  393091092634686082015556891961799188766429442825854455842, 3256601254607680139049144342970455672021693072379678780, 1730118422666923800111672678403797118993258165230108708, 398167484114384158234030712690914516612255373566974361619,
  1724076483106915376045979033386413200637974939154452539, 393186877899441169416312508975160243532031412959601754131, 3160818821779622307883596528106951870722413778426269742, 2394559450567314510484054724341127734041053404248408098,
  392899586229498272265348869045952357504412578304707461146, 1251166798027032283652311994766330869965296543620272133, 396635010404386765892685351389360062785601464063795331090, 3256601254607680139049144347924633256520855827721490474,
  2490341791984623217380386490755060851232838170287472676, 392803758490097157451825527469648951679738630306537668639, 2969248110027757063383897408405693855182203617957384218, 394815157425268374720589841125273213922172869352794161184,
  395964580233519686505492532058071279790796886211756163097, 392702034961701200433065786573279799759915493799917588486, 92167018840232932410729911418344915785869897109504
]

private theorem localCoverage142 :
    indexedCliqueCoverage localPlan142 localIndex142 4433615475207 35183552066111 localTags142 = true := by decide +kernel

theorem localCovered142 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615475207 x) (upper : packedSubset x 35183552066111)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan142 localIndex142 localIndexSound142
    localCoverage142 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows142 kept (equal rfl ▸ correct) noClique absent

private def localKeys143 : List Nat := [4433615475479]

private def localRows143 : List SemanticReceipt := [(ofCompact SevenBitmap.row1025 SevenBitmap.bank1025 SevenBitmap.checked1025)]

private theorem alignedRows143 :
    localRows143.map SemanticReceipt.core = localKeys143.map (fun c => c % 2^36) := by rfl

private def localPlan143 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[17]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[47]'(by decide),
  batch1[54]'(by decide), batch1[55]'(by decide), batch1[58]'(by decide), batch2[6]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide),
  batch2[29]'(by decide), batch3[22]'(by decide), batch3[23]'(by decide), batch3[24]'(by decide), batch3[31]'(by decide), batch3[32]'(by decide),
  batch3[63]'(by decide), batch4[6]'(by decide), batch4[21]'(by decide), batch6[10]'(by decide), batch6[11]'(by decide), batch7[9]'(by decide),
  batch7[39]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch12[41]'(by decide),
  batch12[50]'(by decide), batch14[34]'(by decide), batch14[60]'(by decide), batch16[10]'(by decide), batch16[18]'(by decide), batch17[47]'(by decide),
  batch17[51]'(by decide), batch20[48]'(by decide), batch20[49]'(by decide), batch24[49]'(by decide), batch25[30]'(by decide), batch25[37]'(by decide),
  batch25[38]'(by decide), batch37[33]'(by decide), batch40[44]'(by decide), batch40[45]'(by decide), batch53[51]'(by decide), batch55[37]'(by decide)
]
  ears := group56_sharedEarTable
  accepted := localKeys143.contains
  exactCore := true

private def localIndex143 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615344143, 3, [4, 5, 8, 9], 20⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩,
  ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615344159, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344175, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344183, 3, [4, 5, 8, 9], 18⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433615348503, 3, [4, 7, 8, 9], 28⟩,
  ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433632117519, 3, [4, 5, 8, 9], 24⟩, ⟨4433632117527, 3, [4, 5, 8, 9], 24⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩, ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450795213327, 3, [4, 5, 7, 8], 39⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩,
  ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433615606327, 3, [4, 5, 7, 8], 33⟩, ⟨4433615606551, 3, [4, 5, 7, 8], 33⟩, ⟨4433632129543, 3, [3, 4, 7, 8], 33⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433648898615, 3, [3, 6, 7, 8], 27⟩,
  ⟨4433648898839, 3, [3, 6, 7, 8], 27⟩, ⟨4442205278999, 3, [3, 4, 7, 8], 41⟩, ⟨4450795213367, 3, [4, 5, 7, 8], 33⟩, ⟨4450795213591, 3, [3, 4, 7, 8], 29⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound143 : checkSeedIndex localPlan143 localIndex143 = true :=
  index_of_summary_map localPlan143 (by decide +kernel)

private def localTags143 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393468298808875166357032767152984098399812755080557494305, 394815191040341252917559487526833060659044390650044810288, 3448164658739854662753715032651121759237146027919081498,
  1819864853999051453979425502719708200869482414527746070, 396443474859350415259467663188955093796455186612256047128, 2394559359065967566777466343737415672760517233213181982, 393755632953688492190618280693882069470528577188206149658,
  2496328194101886525837151015987189001607896863374705713, 3256601254607680139049144347923424736536366232213913631, 10350385290770562612988296741083705337325593490187747364, 3256601254607680139049144342970379946981235082668605444,
  392612193624284936913355280699232958443556682740823031844, 395294104666005464134878391239126334336337922667839033367, 2394559359065967566777466185279808466386725542931206173, 392708011133174590750824985038572524534698165688913035290,
  395581449040927450540006036778472229076989098241981616131, 1819864762097626365106891551409110102398985743177158687, 395294104665202634585472353438523340771525722199478042648, 393564063703438262915892356776051848676853674486991687709,
  394048925640277191054554926816936743462460092625709240320, 63
]

private theorem localCoverage143 :
    indexedCliqueCoverage localPlan143 localIndex143 4433615475463 35183552066367 localTags143 = true := by decide +kernel

theorem localCovered143 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615475463 x) (upper : packedSubset x 35183552066367)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan143 localIndex143 localIndexSound143
    localCoverage143 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows143 kept (equal rfl ▸ correct) noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def group57_sharedEarTable : Array Nat := #[
  15446009154, 15443060034, 15476483394, 15441831234, 15439587234, 15443056194, 15446009153, 15443060033, 15476483393,
  15441831233, 15443056193, 15693355074, 15693355073, 9757566817, 9757555297, 15389468513, 15389456993, 15695701314,
  15439587233, 15194350914, 15194350913, 10899383617, 14049323154, 14049507474, 14049376914, 14049388434, 14051604114,
  14051419794, 15693334674, 14103831954, 14100882834, 11151041857, 11148092737, 11181516097, 11146863937, 11144619937,
  11148088897, 14300981394, 14301165714, 14623982994, 14671168914, 14584096914, 14052534114, 14052522594, 15389468514,
  15389456994, 14052534113, 14052522593, 11094501217, 11094489697, 14938359954, 14049323393, 9754356097
]

private def localKeys144 : List Nat := []

private def localRows144 : List SemanticReceipt := []

private theorem alignedRows144 :
    localRows144.map SemanticReceipt.core = localKeys144.map (fun c => c % 2^36) := by rfl

private def localPlan144 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch3[0]'(by decide), batch3[26]'(by decide), batch3[47]'(by decide),
  batch3[55]'(by decide), batch3[61]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[20]'(by decide), batch5[59]'(by decide),
  batch5[61]'(by decide), batch6[2]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch7[60]'(by decide), batch8[13]'(by decide),
  batch8[37]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[9]'(by decide), batch11[13]'(by decide), batch12[50]'(by decide),
  batch12[53]'(by decide), batch13[39]'(by decide), batch15[59]'(by decide), batch16[9]'(by decide), batch19[46]'(by decide), batch19[47]'(by decide),
  batch19[55]'(by decide), batch19[56]'(by decide), batch20[60]'(by decide), batch25[25]'(by decide), batch25[27]'(by decide), batch25[33]'(by decide),
  batch25[46]'(by decide), batch37[32]'(by decide), batch40[45]'(by decide), batch40[61]'(by decide), batch46[42]'(by decide), batch54[47]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys144.contains
  exactCore := true

private def localIndex144 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615286935, 2, [0, 3, 4, 8, 9], 21⟩, ⟨4433615344271, 3, [3, 4, 5, 8], 31⟩, ⟨4433615409815, 3, [3, 4, 5, 8, 9], 28⟩,
  ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433615803031, 3, [3, 4, 5, 8], 27⟩, ⟨4433615807127, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682457111, 2, [3, 4, 6, 7, 8], 26⟩, ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩,
  ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762831895, 3, [0, 4, 7], 32⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩,
  ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795152023, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4433615344287, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344303, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615348407, 3, [3, 4, 7, 8], 31⟩, ⟨4433615348631, 3, [3, 4, 7, 8], 31⟩, ⟨4433615803063, 3, [3, 4, 5, 8], 31⟩, ⟨4433648833207, 3, [3, 5, 6, 8], 27⟩, ⟨4433648833431, 3, [3, 5, 6, 8], 27⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩,
  ⟨4433648964247, 3, [3, 5, 6, 8], 27⟩, ⟨4442205278871, 3, [3, 4, 6, 7], 29⟩, ⟨4450795213591, 3, [3, 4, 7, 8], 29⟩, ⟨4450795278999, 2, [3, 4, 5, 7, 8], 23⟩, ⟨4433682580119, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433649357335, 3, [3, 5, 6, 8], 33⟩
]

private theorem localIndexSound144 : checkSeedIndex localPlan144 localIndex144 = true :=
  index_of_summary_map localPlan144 (by decide +kernel)

private def localTags144 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 2496350116514940721662915252629198799099910837766258720, 393953153529124652898816329685119029434751811550431150111, 3256601254607680139049144342970379946981252649353809961,
  392995326278154422551221891859764510968285880255529549860, 392797815933005318486713183262476694083891647372535660557, 394144719856773019223892941119363144595505899255994388480, 393282670653946129150508680631933733190157576602462654478,
  6040228425024697435450030313907697815100678153970126855, 3065036388862362857052744223633632370134420816694345731, 2969248201149994401314207193776729089090741866395205665, 395288103648558223649634866629553774430286590856094941216,
  392516418498428451652041929002979442287495008755959599116, 1440006840575044947969
]

private theorem localCoverage144 :
    indexedCliqueCoverage localPlan144 localIndex144 4433615475335 35183552066495 localTags144 = true := by decide +kernel

theorem localCovered144 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615475335 x) (upper : packedSubset x 35183552066495)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan144 localIndex144 localIndexSound144
    localCoverage144 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows144 kept (equal rfl ▸ correct) noClique absent

private def localKeys145 : List Nat := []

private def localRows145 : List SemanticReceipt := []

private theorem alignedRows145 :
    localRows145.map SemanticReceipt.core = localKeys145.map (fun c => c % 2^36) := by rfl

private def localPlan145 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch2[55]'(by decide), batch3[25]'(by decide),
  batch3[26]'(by decide), batch3[30]'(by decide), batch3[56]'(by decide), batch4[2]'(by decide), batch4[15]'(by decide), batch6[8]'(by decide),
  batch7[9]'(by decide), batch12[41]'(by decide), batch12[46]'(by decide), batch14[34]'(by decide), batch16[18]'(by decide), batch17[48]'(by decide),
  batch19[43]'(by decide), batch19[44]'(by decide), batch19[45]'(by decide), batch19[47]'(by decide), batch20[26]'(by decide), batch20[61]'(by decide),
  batch21[5]'(by decide), batch53[61]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys145.contains
  exactCore := true

private def localIndex145 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615344207, 3, [3, 4, 5, 8], 23⟩,
  ⟨4433615344271, 3, [3, 4, 5, 8], 31⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4436836569615, 3, [3, 5, 8], 27⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩, ⟨4450795213327, 3, [4, 5, 7, 8], 39⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433615344223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344239, 3, [3, 4, 5, 8], 27⟩, ⟨4433615344247, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344303, 3, [3, 4, 5, 8], 35⟩, ⟨4433615409751, 3, [3, 4, 5, 8], 31⟩, ⟨4433615802967, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615868495, 3, [3, 5, 7, 8], 29⟩, ⟨4433615868527, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound145 : checkSeedIndex localPlan145 localIndex145 = true :=
  index_of_summary_map localPlan145 (by decide +kernel)

private def localTags145 : Array Nat :=
  #[
  394240470135986625092299528013112089274282872246498754567, 3256601254607680139049144342970379946981235082668605444, 393474251504620294521593758755662589349374210470017241093, 392612215455508850514813235765906359752818618191078559755,
  4405930526062903486137738083457666913473538852307865602, 1245159934552324956235859330616941148586726483009798149, 393953128592855087081529062054998694551438474040648597522, 479017483648019157300904411659660676714496522292498448,
  394527839265828511915766312248087743091230026653963718674, 392324846325443948072527222822396378717652613331515871240, 304947597333
]

private theorem localCoverage145 :
    indexedCliqueCoverage localPlan145 localIndex145 4433615475271 35183552066559 localTags145 = true := by decide +kernel

theorem localCovered145 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615475271 x) (upper : packedSubset x 35183552066559)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan145 localIndex145 localIndexSound145
    localCoverage145 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows145 kept (equal rfl ▸ correct) noClique absent

private def localKeys146 : List Nat := [4433615473175, 4433615735319, 4450795604503]

private def localRows146 : List SemanticReceipt := [(ofCompact SevenBitmap.row1020 SevenBitmap.bank1020 SevenBitmap.checked1020), (ofCompact SevenBitmap.row1261 SevenBitmap.bank1261 SevenBitmap.checked1261), (ofCompact SevenBitmap.row1148 SevenBitmap.bank1148 SevenBitmap.checked1148)]

private theorem alignedRows146 :
    localRows146.map SemanticReceipt.core = localKeys146.map (fun c => c % 2^36) := by rfl

private def localPlan146 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch0[60]'(by decide),
  batch0[62]'(by decide), batch1[10]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide), batch1[60]'(by decide), batch2[5]'(by decide),
  batch2[15]'(by decide), batch2[31]'(by decide), batch3[42]'(by decide), batch3[52]'(by decide), batch4[5]'(by decide), batch4[12]'(by decide),
  batch4[22]'(by decide), batch4[31]'(by decide), batch6[20]'(by decide), batch6[21]'(by decide), batch7[8]'(by decide), batch7[16]'(by decide),
  batch7[19]'(by decide), batch7[56]'(by decide), batch7[60]'(by decide), batch8[6]'(by decide), batch8[12]'(by decide), batch8[37]'(by decide),
  batch11[3]'(by decide), batch11[4]'(by decide), batch11[7]'(by decide), batch11[17]'(by decide), batch12[45]'(by decide), batch12[52]'(by decide),
  batch14[33]'(by decide), batch15[4]'(by decide), batch15[9]'(by decide), batch16[17]'(by decide), batch16[23]'(by decide), batch16[60]'(by decide),
  batch17[47]'(by decide), batch18[11]'(by decide), batch20[32]'(by decide), batch20[42]'(by decide), batch20[47]'(by decide), batch25[31]'(by decide),
  batch25[35]'(by decide), batch25[36]'(by decide), batch37[29]'(by decide), batch37[37]'(by decide), batch37[50]'(by decide), batch37[61]'(by decide),
  batch40[43]'(by decide), batch41[0]'(by decide), batch43[38]'(by decide), batch43[59]'(by decide), batch52[58]'(by decide), batch53[51]'(by decide),
  batch55[37]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys146.contains
  exactCore := true

private def localIndex146 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩,
  ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615604239, 3, [4, 5, 7, 8], 41⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩,
  ⟨4433615809047, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433615931927, 3, [3, 5, 7, 8, 9], 33⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433648896527, 3, [3, 6, 7, 8], 39⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩,
  ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682457111, 2, [3, 4, 6, 7, 8], 26⟩, ⟨4433682579991, 3, [3, 6, 7, 8], 23⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩,
  ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762825751, 3, [3, 6, 7], 26⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩, ⟨4437910309391, 3, [3, 5, 6, 7], 39⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩,
  ⟨4442205276687, 3, [3, 4, 6, 7], 33⟩, ⟨4442238829079, 3, [3, 4, 7, 9], 31⟩, ⟨4442272383511, 3, [3, 4, 6, 7], 29⟩, ⟨4450795211279, 3, [4, 5, 7, 8], 31⟩, ⟨4450795276823, 3, [0, 3, 7, 8], 15⟩, ⟨4450862318103, 2, [2, 3, 6, 7, 8], 22⟩,
  ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4571054361111, 3, [3, 7, 8, 9], 18⟩, ⟨4433615415863, 3, [0, 3, 4, 8], 31⟩, ⟨4433615481367, 2, [3, 4, 7, 8, 9], 22⟩, ⟨4433615604279, 3, [4, 5, 7, 8], 33⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩,
  ⟨4433648896567, 3, [3, 6, 7, 8], 39⟩, ⟨4433648896535, 3, [3, 7, 8, 9], 31⟩, ⟨4442205276727, 3, [3, 4, 6, 7], 33⟩, ⟨4442205284887, 3, [3, 4, 6, 7], 29⟩, ⟨4442205407767, 3, [3, 4, 7, 9], 23⟩, ⟨4442205536791, 3, [0, 7, 8], 26⟩,
  ⟨4450795211319, 3, [4, 5, 7, 8], 33⟩, ⟨4450795285015, 2, [0, 3, 4, 7, 8], 23⟩, ⟨4459385145879, 3, [0, 3, 6, 7], 26⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4450796063255, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound146 : checkSeedIndex localPlan146 localIndex146 = true :=
  index_of_summary_map localPlan146 (by decide +kernel)

private def localTags146 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393564079780179284410680163842180992723788926275693969441, 392420712063887645399497552544170732977919400025460376624, 102683206640478243303870223608052488098622590526807085056,
  395677260703455141350938450597889253673987362942247240753, 2969248201551412919201146994178623324267603117580685344, 393186873606280109756785509373826955933154510626789326880, 3448164658739854662753715032651046164477961585773580323,
  1825855548899607910481451983938924159832926203393609747, 3831295851576018959288342646390428755272122105245270040, 393276723803138513823466257600634759529396917896538161193, 393564079780179284410680163842180992723788926275960180796,
  394527815973459776990131291854964863863559177650505319472, 397880141199780480971934073305936226373874760774879547413, 2969248110027757063383897413367201308773657628175962120, 396826588514724454660121204363780944977234906066771312672,
  3160818821779622307883271846162057882137266632772423701, 393953152068494136406830747154939459591983140358829899810, 2298771080231360411963249405697724168697271889826025518, 395581450502988007464483521031980513204651010165332115481,
  2394559359065967566777466106048091781047373839332610055, 392995361354706636993722599051487323132770056465677221914, 2394559359065967566777140795211599507214025394996252677, 392995361354706636993504522583428860372371775619849977882,
  4996344208297254705107031166981
]

private theorem localCoverage146 :
    indexedCliqueCoverage localPlan146 localIndex146 4433615473159 35183552064063 localTags146 = true := by decide +kernel

theorem localCovered146 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615473159 x) (upper : packedSubset x 35183552064063)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan146 localIndex146 localIndexSound146
    localCoverage146 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows146 kept (equal rfl ▸ correct) noClique absent

private def localKeys147 : List Nat := [4433615473431, 4433615735575]

private def localRows147 : List SemanticReceipt := [(ofCompact SevenBitmap.row1022 SevenBitmap.bank1022 SevenBitmap.checked1022), (ofCompact SevenBitmap.row1262 SevenBitmap.bank1262 SevenBitmap.checked1262)]

private theorem alignedRows147 :
    localRows147.map SemanticReceipt.core = localKeys147.map (fun c => c % 2^36) := by rfl

private def localPlan147 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch0[60]'(by decide), batch0[62]'(by decide),
  batch1[10]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide), batch2[13]'(by decide), batch2[29]'(by decide), batch3[31]'(by decide),
  batch3[42]'(by decide), batch3[52]'(by decide), batch3[63]'(by decide), batch4[5]'(by decide), batch4[12]'(by decide), batch4[21]'(by decide),
  batch4[31]'(by decide), batch6[20]'(by decide), batch6[21]'(by decide), batch6[26]'(by decide), batch7[8]'(by decide), batch7[16]'(by decide),
  batch7[19]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch11[17]'(by decide),
  batch12[41]'(by decide), batch12[50]'(by decide), batch14[31]'(by decide), batch14[33]'(by decide), batch16[2]'(by decide), batch16[25]'(by decide),
  batch17[39]'(by decide), batch17[47]'(by decide), batch18[7]'(by decide), batch19[58]'(by decide), batch20[47]'(by decide), batch21[20]'(by decide),
  batch24[42]'(by decide), batch25[23]'(by decide), batch25[35]'(by decide), batch37[29]'(by decide), batch37[61]'(by decide), batch40[43]'(by decide),
  batch43[59]'(by decide), batch52[44]'(by decide), batch53[46]'(by decide), batch53[51]'(by decide), batch55[37]'(by decide), batch56[6]'(by decide),
  batch56[49]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys147.contains
  exactCore := true

private def localIndex147 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩,
  ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615604239, 3, [4, 5, 7, 8], 41⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩,
  ⟨4433615931927, 3, [3, 5, 7, 8, 9], 33⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433648896527, 3, [3, 6, 7, 8], 39⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩,
  ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩,
  ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442205274903, 3, [3, 7, 8, 9], 31⟩, ⟨4442205276687, 3, [3, 4, 6, 7], 33⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩,
  ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4571054230295, 3, [3, 7, 8, 9], 20⟩, ⟨4433615350551, 3, [3, 4, 7, 8], 31⟩, ⟨4433615604279, 3, [4, 5, 7, 8], 33⟩, ⟨4433616063255, 3, [3, 5, 7, 8], 25⟩,
  ⟨4433632062007, 3, [1, 4, 6, 8], 35⟩, ⟨4433648831255, 3, [0, 3, 8, 9], 23⟩, ⟨4433648896567, 3, [3, 6, 7, 8], 39⟩, ⟨4442205276727, 3, [3, 4, 6, 7], 33⟩, ⟨4442205536791, 3, [0, 7, 8], 26⟩, ⟨4450795211319, 3, [4, 5, 7, 8], 33⟩,
  ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4450795211543, 3, [0, 3, 7, 8], 25⟩, ⟨4571054492423, 3, [3, 7, 8, 9], 23⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩, ⟨4433632643591, 2, [3, 4, 5, 6, 8], 32⟩,
  ⟨4442205997575, 3, [0, 3, 4, 7], 41⟩
]

private theorem localIndexSound147 : checkSeedIndex localPlan147 localIndex147 = true :=
  index_of_summary_map localPlan147 (by decide +kernel)

private def localTags147 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393276736866266930249737973774590309751860412690284544033, 397018112458780742002757843240227251017197895839177049136, 3160818821779622329156436916011898318042138912414236706,
  395006757366963769990985762676392544099640602311587528738, 392324871080206365471261254986554316355522819250720083994, 2969248110027757063384222090380811596834384520833077297, 4501769958324537076477600872235381652551101162167795744,
  395006757367811210218246940721865463369534133444543516682, 395677238690343554129002637249882493279840409802738438149, 1251159490407336777652300237301231008652223287633317942, 392324862311196541485843745764445320057824701314856321042,
  1730102346773316650044106391932442376239888302378651695, 2298771080231360411963249405659038524022314410658234387, 395198322233155116468646031963126053170534027227215560729, 2394559359065967566777465789134232779723383287295774726,
  392899574537329065679430141509913336819563834328261525530, 2394559359065967566777140795209181637127770583665610756, 392899574537329065679238026526147548197308205964080381978, 4996341790427168450295700525060
]

private theorem localCoverage147 :
    indexedCliqueCoverage localPlan147 localIndex147 4433615473415 35183552064319 localTags147 = true := by decide +kernel

theorem localCovered147 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615473415 x) (upper : packedSubset x 35183552064319)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan147 localIndex147 localIndexSound147
    localCoverage147 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows147 kept (equal rfl ▸ correct) noClique absent

private def localKeys148 : List Nat := [4433615473303, 4433615473559]

private def localRows148 : List SemanticReceipt := [(ofCompact SevenBitmap.row1021 SevenBitmap.bank1021 SevenBitmap.checked1021), (ofCompact SevenBitmap.row1023 SevenBitmap.bank1023 SevenBitmap.checked1023)]

private theorem alignedRows148 :
    localRows148.map SemanticReceipt.core = localKeys148.map (fun c => c % 2^36) := by rfl

private def localPlan148 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[22]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch2[12]'(by decide),
  batch2[13]'(by decide), batch2[28]'(by decide), batch3[19]'(by decide), batch3[42]'(by decide), batch3[55]'(by decide), batch3[57]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch7[13]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide),
  batch8[37]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide), batch12[50]'(by decide), batch12[52]'(by decide),
  batch14[31]'(by decide), batch15[4]'(by decide), batch15[59]'(by decide), batch16[25]'(by decide), batch17[39]'(by decide), batch18[10]'(by decide),
  batch25[22]'(by decide), batch25[36]'(by decide), batch37[29]'(by decide), batch37[50]'(by decide), batch37[55]'(by decide), batch40[57]'(by decide),
  batch43[38]'(by decide), batch46[42]'(by decide), batch52[44]'(by decide), batch52[53]'(by decide), batch53[51]'(by decide), batch55[37]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys148.contains
  exactCore := true

private def localIndex148 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615536791, 3, [3, 4, 5, 7, 9], 33⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩,
  ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615537047, 3, [3, 5, 7, 8], 25⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433649091223, 3, [3, 5, 6, 7], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩,
  ⟨4442205274903, 3, [3, 7, 8, 9], 31⟩, ⟨4442238829079, 3, [3, 4, 7, 9], 31⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4571054359191, 3, [0, 3, 5, 8], 24⟩,
  ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433648896535, 3, [3, 7, 8, 9], 31⟩, ⟨4442205276727, 3, [3, 4, 6, 7], 33⟩, ⟨4442205407767, 3, [3, 4, 7, 9], 23⟩, ⟨4442205473415, 2, [2, 3, 4, 5, 7], 24⟩, ⟨4450795276951, 2, [3, 5, 7, 8, 9], 22⟩,
  ⟨4459385145879, 3, [0, 3, 6, 7], 26⟩, ⟨4433682580119, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4450795211543, 3, [0, 3, 7, 8], 25⟩, ⟨4450795539095, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound148 : checkSeedIndex localPlan148 localIndex148 = true :=
  index_of_summary_map localPlan148 (by decide +kernel)

private def localTags148 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 3262539427170911888927637830920020462937024672014798855, 3256601254607680139049469817210197557371454373259968548,
  394048933039240728684424210926025262383734917671027671076, 392510473019092964325770993194886011111963133787135676430, 1724076485359344405519430098990490921794783894839955456, 394815150117825695803232073020220250823910798915452534803,
  484902859329435365857891221653882169161800771788279840, 2490341791983227017628437837893518433516408450907574280, 4214425582865943753947872057650424778259874019039772703, 3448164750196593650724556280792191676310444041942007855,
  3448164658739854662753715037593210399139596742137221144, 393570022336646692982083334584436524621607810364434550815, 395581437348847448976617173061604126905211296479330893986, 393085113631130938479734756092441775672720282130159243286,
  78
]

private theorem localCoverage148 :
    indexedCliqueCoverage localPlan148 localIndex148 4433615473287 35183552064447 localTags148 = true := by decide +kernel

theorem localCovered148 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615473287 x) (upper : packedSubset x 35183552064447)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan148 localIndex148 localIndexSound148
    localCoverage148 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows148 kept (equal rfl ▸ correct) noClique absent

private def localKeys149 : List Nat := []

private def localRows149 : List SemanticReceipt := []

private theorem alignedRows149 :
    localRows149.map SemanticReceipt.core = localKeys149.map (fun c => c % 2^36) := by rfl

private def localPlan149 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[48]'(by decide), batch2[55]'(by decide), batch3[18]'(by decide), batch3[19]'(by decide), batch3[56]'(by decide),
  batch5[60]'(by decide), batch7[57]'(by decide), batch10[53]'(by decide), batch12[50]'(by decide), batch12[52]'(by decide), batch15[60]'(by decide),
  batch19[37]'(by decide), batch19[39]'(by decide), batch19[42]'(by decide), batch20[40]'(by decide), batch21[16]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys149.contains
  exactCore := true

private def localIndex149 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615342167, 3, [3, 7, 8, 9], 25⟩, ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342415, 3, [3, 4, 5, 8], 35⟩, ⟨4433615473231, 3, [3, 4, 5, 8], 35⟩, ⟨4433615931991, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound149 : checkSeedIndex localPlan149 localIndex149 = true :=
  index_of_summary_map localPlan149 (by decide +kernel)

private def localTags149 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 392324849157681805528871221321123081758841032152566464543, 392324849157681805507717481931281825612425396890223906827, 392803773104399895685007080308806119361310711645636530177,
  1245159935487556992208206213164396929052198719988764674, 392324849157681805507717481931281825611277524411463434258, 3065036388863750549729942724725139015883989974438252555, 393186875066958002082609656350120700872591041712852434977,
  7381138639256147766579318719154338580522648191958978568, 2969248110027757063383897408405693854028420031537414152, 393378435548130120527330261723864854339815256522307469344, 392420625835088939990855972051448678414870646383148797962,
  392516414114192537995830536855855190724286101106647629858, 1309739957465997643789
]

private theorem localCoverage149 :
    indexedCliqueCoverage localPlan149 localIndex149 4433615473223 35183552064511 localTags149 = true := by decide +kernel

theorem localCovered149 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615473223 x) (upper : packedSubset x 35183552064511)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan149 localIndex149 localIndexSound149
    localCoverage149 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows149 kept (equal rfl ▸ correct) noClique absent

private def localKeys150 : List Nat := []

private def localRows150 : List SemanticReceipt := []

private theorem alignedRows150 :
    localRows150.map SemanticReceipt.core = localKeys150.map (fun c => c % 2^36) := by rfl

private def localPlan150 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group57_sharedEarTable
  accepted := localKeys150.contains
  exactCore := true

private def localIndex150 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound150 : checkSeedIndex localPlan150 localIndex150 = true :=
  index_of_summary_map localPlan150 (by decide +kernel)

private def localTags150 : Array Nat :=
  #[
  150
]

private theorem localCoverage150 :
    indexedCliqueCoverage localPlan150 localIndex150 4433615477255 35183552068607 localTags150 = true := by decide +kernel

theorem localCovered150 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615477255 x) (upper : packedSubset x 35183552068607)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan150 localIndex150 localIndexSound150
    localCoverage150 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows150 kept (equal rfl ▸ correct) noClique absent

private def localKeys151 : List Nat := []

private def localRows151 : List SemanticReceipt := []

private theorem alignedRows151 :
    localRows151.map SemanticReceipt.core = localKeys151.map (fun c => c % 2^36) := by rfl

private def localPlan151 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[14]'(by decide), batch0[21]'(by decide), batch0[25]'(by decide), batch0[41]'(by decide),
  batch0[46]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide), batch1[10]'(by decide), batch1[31]'(by decide),
  batch1[33]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide),
  batch2[17]'(by decide), batch3[6]'(by decide), batch3[7]'(by decide), batch3[8]'(by decide), batch3[12]'(by decide), batch3[13]'(by decide),
  batch3[31]'(by decide), batch3[33]'(by decide), batch3[34]'(by decide), batch3[45]'(by decide), batch4[4]'(by decide), batch4[14]'(by decide),
  batch4[27]'(by decide), batch4[28]'(by decide), batch5[61]'(by decide), batch6[12]'(by decide), batch7[7]'(by decide), batch7[15]'(by decide),
  batch7[56]'(by decide), batch7[59]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch11[17]'(by decide), batch12[39]'(by decide),
  batch12[41]'(by decide), batch12[43]'(by decide), batch12[50]'(by decide), batch16[15]'(by decide), batch16[16]'(by decide), batch17[47]'(by decide),
  batch17[50]'(by decide), batch17[55]'(by decide), batch18[1]'(by decide), batch18[14]'(by decide), batch19[32]'(by decide), batch19[33]'(by decide),
  batch19[34]'(by decide), batch19[35]'(by decide), batch20[39]'(by decide), batch20[46]'(by decide), batch25[34]'(by decide), batch27[7]'(by decide),
  batch35[48]'(by decide), batch35[57]'(by decide), batch37[27]'(by decide), batch37[28]'(by decide), batch37[62]'(by decide), batch53[53]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys151.contains
  exactCore := true

private def localIndex151 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615341071, 3, [3, 7, 8, 9], 17⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602191, 3, [5, 7, 8, 9], 23⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩,
  ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩,
  ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨4433615341087, 3, [3, 7, 8, 9], 39⟩, ⟨4433615341103, 3, [3, 7, 8, 9], 36⟩, ⟨4433615341111, 3, [3, 7, 8, 9], 39⟩, ⟨4433615341327, 3, [3, 7, 8, 9], 19⟩, ⟨4433615341335, 3, [3, 7, 8, 9], 35⟩,
  ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615349271, 3, [3, 4, 6, 7], 35⟩, ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩, ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩, ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433648895511, 3, [3, 6, 7, 8], 39⟩, ⟨4433649156623, 3, [3, 5, 7, 8], 51⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910308367, 3, [3, 5, 7, 8], 43⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4450795210255, 3, [1, 3, 7, 8], 31⟩, ⟨4450795210263, 3, [3, 4, 7, 8], 29⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩,
  ⟨4502334817807, 3, [3, 7, 8, 9], 23⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615341239, 3, [3, 4, 5, 8], 33⟩, ⟨4433615341199, 3, [3, 7, 8, 9], 25⟩, ⟨4433615472279, 3, [3, 4, 5, 8], 29⟩, ⟨4433615603239, 3, [3, 4, 7, 8], 41⟩, ⟨4433648895535, 3, [3, 6, 7, 8], 39⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩,
  ⟨4436836566567, 3, [3, 5, 8], 27⟩, ⟨4436836632087, 3, [3, 5, 8], 27⟩, ⟨4442205275671, 3, [3, 4, 6, 7], 33⟩, ⟨4442205275687, 3, [3, 4, 7, 8], 41⟩, ⟨4442205536783, 3, [5, 7, 8], 32⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound151 : checkSeedIndex localPlan151 localIndex151 = true :=
  index_of_summary_map localPlan151 (by decide +kernel)

private def localTags151 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 397975980632088126225283209826648408521041124785087578143, 2969248110027757063383897408405769800421644148618104866, 395581450502965707740438762002053938291734189124272324640,
  2490341791983227017628437837893517659912289009027321889, 393953147682962001421423745685977826057607888960502104095, 396443492398485098788817378190523898165097269991125749776, 3262605195058186119643603804472502031282361844594380810,
  2394559359067365808394637557319422871002838801182031908, 398454892795893875938357818352897108444164268261828919322, 2394559359065967566777466898347851345944769414491148331, 393282717422735849294871544133865182605491288877643530266,
  2394559359065967566777140795223689521734278589043052552, 393282717422713548549428975479144347474413369595120255002, 1245159935487556992208206213180188946849986875318472712, 392324878387714552125775846004978479936937917530114293778,
  1724076574920485321634039272612602061691744823587770414, 396730769544175665818562374281856565922706003156253802515, 1245159934552326998054677644656060072184991883771777086, 3639730985919905678927973802494165374348972149657763858,
  393468282732135542763574898740379472313798423676278145063, 392989377875613554594007976640870557977262064970243051570, 395294103203879402216609706565899890494118546415243038769, 392702036513877668762051703985444901712295007384728240147,
  1724076574875884852104848135003952784941841730413334579, 396635057263426201572153602542705273545759107428440866835, 1724076483108316318581747189676101149698081966709674047, 396634988572826946274517916346376600162184535238105366547,
  287354607331802080720405208153758895976103377682174014, 394815191040318948769594080337734478107999757882715144196, 2969248110027757063383897408405693854016615769462669325, 393570017951939685228854155097451837711145032816114335776,
  393570017951828181502861179042823675485364920996655075369, 392420630220197355372879557938455841823852151370324115490, 2298771080231360411963252728277938890521672527640858677, 1724076483106915354918523591345742114808929086762123289,
  393570017952920918017589179576758925680724673191009058835, 3160818821779622329062974067235272483631148857060229154, 393186933527313408770525197909024140759427159970352988194, 26563562267603559336520730916508269875208
]

private theorem localCoverage151 :
    indexedCliqueCoverage localPlan151 localIndex151 4433615472135 35183552063423 localTags151 = true := by decide +kernel

theorem localCovered151 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615472135 x) (upper : packedSubset x 35183552063423)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan151 localIndex151 localIndexSound151
    localCoverage151 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows151 kept (equal rfl ▸ correct) noClique absent

private def localKeys152 : List Nat := []

private def localRows152 : List SemanticReceipt := []

private theorem alignedRows152 :
    localRows152.map SemanticReceipt.core = localKeys152.map (fun c => c % 2^36) := by rfl

private def localPlan152 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide),
  batch1[4]'(by decide), batch1[10]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide),
  batch1[54]'(by decide), batch3[9]'(by decide), batch3[30]'(by decide), batch4[2]'(by decide), batch4[28]'(by decide), batch6[8]'(by decide),
  batch12[39]'(by decide), batch12[41]'(by decide), batch12[43]'(by decide), batch16[15]'(by decide), batch17[48]'(by decide), batch19[29]'(by decide),
  batch19[30]'(by decide), batch19[35]'(by decide), batch19[36]'(by decide), batch20[38]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys152.contains
  exactCore := true

private def localIndex152 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615341135, 3, [3, 7, 8, 9], 21⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩,
  ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910308367, 3, [3, 5, 7, 8], 43⟩, ⟨4450795210255, 3, [1, 3, 7, 8], 31⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341199, 3, [3, 7, 8, 9], 25⟩, ⟨4433615341391, 3, [3, 7, 8, 9], 23⟩, ⟨4433615472215, 3, [3, 4, 5, 8], 35⟩
]

private theorem localIndexSound152 : checkSeedIndex localPlan152 localIndex152 = true :=
  index_of_summary_map localPlan152 (by decide +kernel)

private def localTags152 : Array Nat :=
  #[
  2298771080231360411963249405674679535605521512655224839, 394336277414409415020550928035350902356063400597747531801, 3160818821779622329047397018177955677581179349216002082, 392995340893349197398105918012171789015028594539931893794,
  4405930526062903486163699567770892882780545670179786757, 3160818821779622307883271846162057882137265992552943643, 392995339431847560067228961292779630436888227460134731810, 3448164749817488468431475606915350199001187142375968773,
  484926334923855276382306269915875591644495246051905540, 1819864762097626364566893311804058986927186235991330839, 3262554041653457345579907573017342007758969921288601624, 3256601254607680139049467281890863121377393271533731876,
  392803758489651132339222942843540555406783897377102299172, 5625290283950977589114433441794
]

private theorem localCoverage152 :
    indexedCliqueCoverage localPlan152 localIndex152 4433615472199 35183552063487 localTags152 = true := by decide +kernel

theorem localCovered152 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615472199 x) (upper : packedSubset x 35183552063487)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan152 localIndex152 localIndexSound152
    localCoverage152 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows152 kept (equal rfl ▸ correct) noClique absent

private def localKeys153 : List Nat := []

private def localRows153 : List SemanticReceipt := []

private theorem alignedRows153 :
    localRows153.map SemanticReceipt.core = localKeys153.map (fun c => c % 2^36) := by rfl

private def localPlan153 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch3[6]'(by decide), batch3[7]'(by decide), batch3[8]'(by decide),
  batch3[13]'(by decide), batch3[27]'(by decide), batch3[33]'(by decide), batch3[34]'(by decide), batch3[45]'(by decide), batch3[61]'(by decide),
  batch4[4]'(by decide), batch4[6]'(by decide), batch4[14]'(by decide), batch4[28]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide),
  batch6[12]'(by decide), batch7[7]'(by decide), batch7[9]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch11[4]'(by decide),
  batch11[6]'(by decide), batch11[17]'(by decide), batch12[41]'(by decide), batch12[43]'(by decide), batch12[50]'(by decide), batch12[53]'(by decide),
  batch14[34]'(by decide), batch16[15]'(by decide), batch16[16]'(by decide), batch17[47]'(by decide), batch17[51]'(by decide), batch19[29]'(by decide),
  batch19[30]'(by decide), batch19[31]'(by decide), batch19[32]'(by decide), batch19[33]'(by decide), batch19[34]'(by decide), batch19[50]'(by decide),
  batch19[51]'(by decide), batch20[38]'(by decide), batch20[39]'(by decide), batch27[7]'(by decide), batch37[27]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys153.contains
  exactCore := true

private def localIndex153 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4433615341087, 3, [3, 7, 8, 9], 39⟩, ⟨4433615341103, 3, [3, 7, 8, 9], 36⟩, ⟨4433615341111, 3, [3, 7, 8, 9], 39⟩,
  ⟨4433615341335, 3, [3, 7, 8, 9], 35⟩, ⟨4433615345167, 3, [3, 7, 8, 9], 32⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615349271, 3, [3, 4, 6, 7], 35⟩, ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433648895511, 3, [3, 6, 7, 8], 39⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910308367, 3, [3, 5, 7, 8], 43⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩,
  ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩, ⟨4450795210255, 3, [1, 3, 7, 8], 31⟩, ⟨4450795210263, 3, [3, 4, 7, 8], 29⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341239, 3, [3, 4, 5, 8], 33⟩, ⟨4433615345231, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615345295, 3, [3, 4, 5, 8], 35⟩, ⟨4433615472215, 3, [3, 4, 5, 8], 35⟩, ⟨4433615472279, 3, [3, 4, 5, 8], 29⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩, ⟨4442205275671, 3, [3, 4, 6, 7], 33⟩
]

private theorem localIndexSound153 : checkSeedIndex localPlan153 localIndex153 = true :=
  index_of_summary_map localPlan153 (by decide +kernel)

private def localTags153 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 394719411530895580374651810309992045161482353600133791770, 2490341791983227017628437842850189225766569386651619373, 394336278876290176270388983342933625679585869952112918559,
  2394559359065967566777140790246541036931786632554745875, 392516446267540778215673531015396471918304419678827511834, 2490341791983227017628437842848980318393980306163240961, 392420628758628824313559645617985384524855013104943104031,
  2490341791983227017628437837893593291559331987656413204, 392420628758628824313559643003454812628312257888818036767, 1724076483106929646393377957518785936382372473314873363, 395389835945583501889520861285977009612949881001753444371,
  1819864762099021543580454441883064794785910397712732206, 396730816311761128006118532001599382491605391360514392088, 1724076483106915375827901931454292610808062645131218972, 395294104665357353831771214145205963360869026469829410835,
  1819864762099021203303279897031298691745004060526907422, 395198319310129526068126410413496455831326421080327389208, 1819864762097626385855309327516936338210829559211888666, 395198319309393601136292532928887313664954417718861824024,
  383128269899811627985214153784861578602722330507612186, 393378456009466641625844463294288277344146826656202686510, 287435080706788381449192294028603789136803786495168521, 394144715472513413386642667892681433467598516108091326468,
  7476957609602844952226391783473072470970433478035640336, 9673970268443455403293283669082134120831264718280196103, 7189611864832489902166888499154996615122381148814245896, 101
]

private theorem localCoverage153 :
    indexedCliqueCoverage localPlan153 localIndex153 4433615476231 35183552067583 localTags153 = true := by decide +kernel

theorem localCovered153 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615476231 x) (upper : packedSubset x 35183552067583)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan153 localIndex153 localIndexSound153
    localCoverage153 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows153 kept (equal rfl ▸ correct) noClique absent

private def localKeys154 : List Nat := []

private def localRows154 : List SemanticReceipt := []

private theorem alignedRows154 :
    localRows154.map SemanticReceipt.core = localKeys154.map (fun c => c % 2^36) := by rfl

private def localPlan154 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch3[8]'(by decide),
  batch3[13]'(by decide), batch3[19]'(by decide), batch3[33]'(by decide), batch3[34]'(by decide), batch3[45]'(by decide), batch4[4]'(by decide),
  batch4[5]'(by decide), batch4[14]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[12]'(by decide), batch7[7]'(by decide),
  batch7[8]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch11[17]'(by decide),
  batch12[41]'(by decide), batch12[43]'(by decide), batch12[50]'(by decide), batch12[52]'(by decide), batch14[33]'(by decide), batch16[2]'(by decide),
  batch16[15]'(by decide), batch16[16]'(by decide), batch17[47]'(by decide), batch19[29]'(by decide), batch19[30]'(by decide), batch19[31]'(by decide),
  batch19[32]'(by decide), batch19[33]'(by decide), batch19[34]'(by decide), batch19[42]'(by decide), batch20[38]'(by decide), batch20[39]'(by decide),
  batch20[40]'(by decide), batch27[7]'(by decide), batch37[27]'(by decide), batch43[59]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys154.contains
  exactCore := true

private def localIndex154 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4433615341111, 3, [3, 7, 8, 9], 39⟩,
  ⟨4433615341335, 3, [3, 7, 8, 9], 35⟩, ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615349271, 3, [3, 4, 6, 7], 35⟩, ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩, ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩,
  ⟨4433615604239, 3, [4, 5, 7, 8], 41⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433648895511, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433648896527, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩,
  ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910308367, 3, [3, 5, 7, 8], 43⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4442205276687, 3, [3, 4, 6, 7], 33⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩,
  ⟨4450795210255, 3, [1, 3, 7, 8], 31⟩, ⟨4450795210263, 3, [3, 4, 7, 8], 29⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341175, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341239, 3, [3, 4, 5, 8], 33⟩, ⟨4433615342415, 3, [3, 4, 5, 8], 35⟩, ⟨4433615472215, 3, [3, 4, 5, 8], 35⟩, ⟨4433615472279, 3, [3, 4, 5, 8], 29⟩,
  ⟨4433615473231, 3, [3, 4, 5, 8], 35⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩, ⟨4442205275671, 3, [3, 4, 6, 7], 33⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩
]

private theorem localIndexSound154 : checkSeedIndex localPlan154 localIndex154 = true :=
  index_of_summary_map localPlan154 (by decide +kernel)

private def localTags154 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 394910995395693854378528276436465955301947872018305777689, 2394559359065967566777465630673072232382845874202152983, 394336284722631231667576958582472454961770037385222881306,
  2298771080231360411963249405652993784235613949686517779, 394719410069037135544248041946477349878395126734212694041, 2394559359065967566777465551446118441023938103320186884, 392708005287101137830472674750113015492927732048533061658,
  2394559359065967566777140795203136952689183728801550339, 392708005287101137830306521250639901008814756165998018586, 1245159935487556992208206213159636894314289028899344387, 392324853542186717500426236542336323760126583379261063186,
  1724076574541366868375702926616743936605286205464776735, 395294054974257083090674933973638579570701061445110988819, 1245159934552321213166169674435936844369362512760148012, 396634989943363843260044496537772404757639188880739729426,
  1724076574519066463402423958970997190013308634046140445, 395102539799612038591479400620593294970714754598655492115, 1724076483108310533547853877450889638575474034054008860, 395102493031559644002586018102678648049658125608814116883,
  287354607331796295831896366423848011256138224652259356, 393570019413576522528887945484908072049409997584200499204, 6040197733490305979024605288502641102728260762045321227, 394240524120603374640402967233673184546896289013080260611,
  395766980828294360409662214635773920231994849119565647889, 6040235732532888492383323268318026947880241682717278286, 395479637914315114902160174173689237850828358791112949763, 644251582541
]

private theorem localCoverage154 :
    indexedCliqueCoverage localPlan154 localIndex154 4433615474183 35183552069631 localTags154 = true := by decide +kernel

theorem localCovered154 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615474183 x) (upper : packedSubset x 35183552069631)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan154 localIndex154 localIndexSound154
    localCoverage154 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows154 kept (equal rfl ▸ correct) noClique absent

private def localKeys155 : List Nat := []

private def localRows155 : List SemanticReceipt := []

private theorem alignedRows155 :
    localRows155.map SemanticReceipt.core = localKeys155.map (fun c => c % 2^36) := by rfl

private def localPlan155 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group57_sharedEarTable
  accepted := localKeys155.contains
  exactCore := true

private def localIndex155 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound155 : checkSeedIndex localPlan155 localIndex155 = true :=
  index_of_summary_map localPlan155 (by decide +kernel)

private def localTags155 : Array Nat :=
  #[
  45
]

private theorem localCoverage155 :
    indexedCliqueCoverage localPlan155 localIndex155 4433615307271 35183552036863 localTags155 = true := by decide +kernel

theorem localCovered155 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615307271 x) (upper : packedSubset x 35183552036863)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan155 localIndex155 localIndexSound155
    localCoverage155 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows155 kept (equal rfl ▸ correct) noClique absent

private def localKeys156 : List Nat := [4433615372823, 4433615372855, 4433615897111]

private def localRows156 : List SemanticReceipt := [(ofCompact SevenBitmap.row515 SevenBitmap.bank515 SevenBitmap.checked515), (ofCompact SevenBitmap.row517 SevenBitmap.bank517 SevenBitmap.checked517), (ofCompact SevenBitmap.row1286 SevenBitmap.bank1286 SevenBitmap.checked1286)]

private theorem alignedRows156 :
    localRows156.map SemanticReceipt.core = localKeys156.map (fun c => c % 2^36) := by rfl

private def localPlan156 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[62]'(by decide), batch1[14]'(by decide),
  batch1[23]'(by decide), batch1[36]'(by decide), batch1[39]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide),
  batch1[61]'(by decide), batch2[10]'(by decide), batch2[26]'(by decide), batch2[27]'(by decide), batch2[35]'(by decide), batch3[40]'(by decide),
  batch4[1]'(by decide), batch4[9]'(by decide), batch6[7]'(by decide), batch6[17]'(by decide), batch6[32]'(by decide), batch6[40]'(by decide),
  batch7[6]'(by decide), batch7[11]'(by decide), batch7[16]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[60]'(by decide),
  batch7[61]'(by decide), batch11[4]'(by decide), batch11[9]'(by decide), batch11[10]'(by decide), batch12[38]'(by decide), batch12[48]'(by decide),
  batch12[63]'(by decide), batch14[30]'(by decide), batch14[36]'(by decide), batch14[37]'(by decide), batch15[49]'(by decide), batch15[53]'(by decide),
  batch16[14]'(by decide), batch16[20]'(by decide), batch17[32]'(by decide), batch18[9]'(by decide), batch18[29]'(by decide), batch18[49]'(by decide),
  batch20[8]'(by decide), batch20[51]'(by decide), batch20[55]'(by decide), batch21[6]'(by decide), batch21[7]'(by decide), batch21[9]'(by decide),
  batch21[22]'(by decide), batch24[54]'(by decide), batch24[60]'(by decide), batch25[40]'(by decide), batch25[55]'(by decide), batch25[58]'(by decide),
  batch35[59]'(by decide), batch35[61]'(by decide), batch36[4]'(by decide), batch36[5]'(by decide), batch37[53]'(by decide), batch37[61]'(by decide),
  batch40[18]'(by decide), batch40[47]'(by decide), batch40[53]'(by decide), batch41[5]'(by decide), batch41[6]'(by decide), batch41[12]'(by decide),
  batch43[14]'(by decide), batch43[17]'(by decide), batch43[37]'(by decide), batch43[39]'(by decide), batch43[40]'(by decide), batch51[39]'(by decide),
  batch52[38]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys156.contains
  exactCore := true

private def localIndex156 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩,
  ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5670565855767, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801843223, 3, [0, 7, 8, 9], 15⟩, ⟨4433615315479, 3, [4, 7, 8, 9], 21⟩,
  ⟨4433615602231, 3, [5, 7, 8, 9], 25⟩, ⟨4433615569431, 3, [5, 7, 8, 9], 23⟩, ⟨4433632117303, 3, [4, 5, 8, 9], 20⟩, ⟨4433632084503, 3, [4, 5, 8, 9], 20⟩, ⟨4433632576055, 3, [5, 7, 8, 9], 28⟩, ⟨4433632838167, 3, [0, 4, 5], 30⟩,
  ⟨4433648894519, 3, [3, 7, 8, 9], 27⟩, ⟨4433648861719, 3, [3, 7, 8, 9], 33⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682457111, 2, [3, 4, 6, 7, 8], 26⟩,
  ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762831895, 3, [0, 4, 7], 32⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437910307383, 3, [5, 7, 8, 9], 39⟩, ⟨4437910274583, 3, [5, 7, 8, 9], 31⟩,
  ⟨4437911028247, 3, [3, 4, 5, 7], 43⟩, ⟨4442205274679, 3, [3, 4, 7, 9], 29⟩, ⟨4442205282839, 3, [3, 4, 7, 9], 29⟩, ⟨4442205241879, 3, [3, 4, 7, 9], 29⟩, ⟨4446500241943, 3, [3, 4, 7], 24⟩, ⟨4446516953623, 3, [4, 7], 25⟩,
  ⟨4450795209271, 3, [5, 7, 8, 9], 25⟩, ⟨4450795176471, 3, [5, 7, 8, 9], 21⟩, ⟨4455090635287, 3, [0, 3, 5, 7], 35⟩, ⟨4571054260759, 3, [5, 7, 8, 9], 15⟩, ⟨5533126935063, 3, [5, 8, 9], 23⟩, ⟨22025801351703, 3, [7, 8, 9], 23⟩,
  ⟨4433615315511, 3, [4, 7, 8, 9], 31⟩, ⟨4433615610423, 3, [4, 5, 7, 8], 33⟩, ⟨4433615577623, 3, [4, 5, 7, 8], 45⟩, ⟨4433615872567, 3, [4, 5, 7, 8], 33⟩, ⟨4433615831607, 3, [5, 7, 8, 9], 21⟩, ⟨4433615839767, 3, [4, 5, 7, 8], 49⟩,
  ⟨4433616093719, 3, [3, 4, 5, 7], 23⟩, ⟨4433632379415, 3, [4, 5, 7, 8], 40⟩, ⟨4433632608791, 3, [5, 7, 8, 9], 36⟩, ⟨4433648902679, 2, [3, 4, 6, 8], 28⟩, ⟨4433649418807, 3, [3, 5, 7, 8], 29⟩, ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩,
  ⟨4437910569527, 3, [5, 7, 8], 31⟩, ⟨4437910536727, 3, [3, 5, 7], 31⟩, ⟨4437943861815, 3, [3, 5, 8], 31⟩, ⟨4437943829015, 3, [3, 5, 8], 25⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442205536791, 3, [0, 7, 8], 26⟩,
  ⟨4445426467367, 3, [5, 7, 8], 26⟩, ⟨4450795217463, 3, [4, 5, 7, 8], 33⟩, ⟨4450795184663, 3, [4, 7, 8], 23⟩, ⟨4450795471415, 3, [1, 5, 7, 8], 33⟩, ⟨4450795438615, 3, [0, 5, 7, 8], 35⟩, ⟨4450795700759, 3, [5, 7, 8, 9], 23⟩,
  ⟨4455090176567, 3, [5, 7, 8], 31⟩, ⟨4455090143767, 3, [3, 5, 7], 27⟩, ⟨4459385143863, 3, [0, 7, 8], 30⟩, ⟨4459385152023, 3, [3, 4, 7], 26⟩, ⟨4459385111063, 3, [3, 4, 7], 30⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩,
  ⟨4446500241943, 3, [0, 3, 7], 28⟩
]

private theorem localIndexSound156 : checkSeedIndex localPlan156 localIndex156 = true :=
  index_of_summary_map localPlan156 (by decide +kernel)

private def localTags156 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683256240346165437777724507597248435386108630559621154, 102774549031421290791054937228235197086411468114085413937, 399604198683700620841558148083300392461439075120178139150,
  3065036388863758376354191783921160707232802921286598689, 398359060670895120443907413660573565340475550764575621153, 103066342126297056874600465064094325101303216698273173537, 392324895925734200096611187150416751813540068356507897856,
  3256601254607680139049144342970455653575230469352001545, 102774549030774570541442593969147025023072174139544764452, 3448164658741239973376464986914224740258354429104885806, 3160818821779622307883599142666537968480450313933819939,
  393186873606235508266388125510474588156236878540773261346, 3256601254607680139049144342970379948136707527536611335, 2394559451214043267160763145320901934729639203588735012, 394815155964368856829311172326655026565491587936134561818,
  393947187588654735130481943532839425971605701714173366295, 2400593990894765231852819405172189852614734192232894464, 392606253990398468030318308678768865231233411046919045146, 2298771080231360433464879097601097616459529427127701504,
  3927078284404075429324747538668223777602414632341471257, 3454101369245311998160145507427697864318576165491834923, 392324894464232562765708274096562483059394570418508533802, 392324879849216189456678764208663312654374720738106150984,
  2969248110029152242418556760507983488739218424003170314, 3262552579906507074626256573512490851053917607068500000, 395294151433455731478739005089810902418311922227589152804, 397299523045845106169728366401729836916412584160839536668,
  396539207601857339398848479009224353611121329616860483595, 394426092445175325398718926978823897592649066974780788743, 395006757368524825217258378494634827064257751742537076736, 392324871080206365471261254986554316355522819250451583003,
  3065036388862362857053071599362648267079082230818017349, 397592836284577578352931225736175908993938607626327818273, 392324914925255485398348801097099297844013408928427868178, 2490341884064400822813068627589470667754536029890154563,
  392324849157681805528860836727406012103583971159908024351, 328405747113056707828861220229129
]

private theorem localCoverage156 :
    indexedCliqueCoverage localPlan156 localIndex156 4433615372807 35183551963703 localTags156 = true := by decide +kernel

theorem localCovered156 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615372807 x) (upper : packedSubset x 35183551963703)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan156 localIndex156 localIndexSound156
    localCoverage156 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows156 kept (equal rfl ▸ correct) noClique absent

private def localKeys157 : List Nat := [4433615372831]

private def localRows157 : List SemanticReceipt := [(ofCompact SevenBitmap.row516 SevenBitmap.bank516 SevenBitmap.checked516)]

private theorem alignedRows157 :
    localRows157.map SemanticReceipt.core = localKeys157.map (fun c => c % 2^36) := by rfl

private def localPlan157 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[44]'(by decide), batch0[52]'(by decide),
  batch0[60]'(by decide), batch1[10]'(by decide), batch1[24]'(by decide), batch1[33]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[54]'(by decide), batch2[17]'(by decide), batch2[33]'(by decide), batch4[8]'(by decide), batch4[24]'(by decide),
  batch4[30]'(by decide), batch6[38]'(by decide), batch7[21]'(by decide), batch7[42]'(by decide), batch15[48]'(by decide), batch17[29]'(by decide),
  batch17[41]'(by decide), batch20[7]'(by decide), batch25[40]'(by decide), batch40[49]'(by decide), batch51[39]'(by decide), batch51[44]'(by decide),
  batch52[38]'(by decide), batch52[47]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys157.contains
  exactCore := true

private def localIndex157 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433632117263, 3, [4, 5, 8, 9], 20⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩,
  ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437910307343, 3, [5, 7, 8, 9], 31⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433615610383, 3, [4, 5, 7, 8], 45⟩, ⟨4433615864351, 3, [5, 7, 8, 9], 21⟩,
  ⟨4433615872527, 3, [4, 5, 7, 8], 49⟩, ⟨4433632641551, 3, [5, 7, 8, 9], 36⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433665671695, 3, [3, 6, 7, 8], 43⟩, ⟨4445426500111, 3, [5, 7, 8], 26⟩, ⟨4455090176527, 3, [3, 5, 7], 27⟩,
  ⟨4459385143823, 3, [3, 4, 7], 30⟩, ⟨4433615348255, 3, [4, 7, 8, 9], 31⟩, ⟨4433648902679, 2, [3, 4, 6, 8], 28⟩, ⟨4450795209247, 3, [5, 7, 8, 9], 37⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4437943829015, 3, [3, 5, 7, 8], 45⟩,
  ⟨4446500241943, 3, [0, 3, 7], 28⟩, ⟨4450795184663, 3, [4, 5, 7, 8], 47⟩
]

private theorem localIndexSound157 : checkSeedIndex localPlan157 localIndex157 = true :=
  index_of_summary_map localPlan157 (by decide +kernel)

private def localTags157 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 103257895300118479170768722124863967458186506811537096738, 393180939818223173289801256641568518893947078748329083959, 2496300425124759612348307892436694522071403603200315392,
  392324852080685080190682250025353699870674831219110182943, 3543948553069548463693038366298161445879782833842360332, 3166774531605662981133721502858210842898754750703206438, 2490341791984621515973744262130097528171434788744593442,
  392324884233722483697526076997282830895765068112671539231, 2400539914821258341840233580686159260873153723360153610, 3256601345462303089923445024199912080451188261941870618, 2298771080231397864369467771328217090435105320180645924,
  3448164750040488434313747811713742567685447681448738841, 3160818821779622307883596528108160814985957662821191689, 392995352585139281107126692852730362356222740986224443426, 1163302319417701240838
]

private theorem localCoverage157 :
    indexedCliqueCoverage localPlan157 localIndex157 4433615372815 35183551963711 localTags157 = true := by decide +kernel

theorem localCovered157 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615372815 x) (upper : packedSubset x 35183551963711)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan157 localIndex157 localIndexSound157
    localCoverage157 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows157 kept (equal rfl ▸ correct) noClique absent

private def localKeys158 : List Nat := [4433615373079, 4433615373087, 4433615373111, 4433615897367]

private def localRows158 : List SemanticReceipt := [(ofCompact SevenBitmap.row519 SevenBitmap.bank519 SevenBitmap.checked519), (ofCompact SevenBitmap.row520 SevenBitmap.bank520 SevenBitmap.checked520), (ofCompact SevenBitmap.row755 SevenBitmap.bank755 SevenBitmap.checked755), (ofCompact SevenBitmap.row1288 SevenBitmap.bank1288 SevenBitmap.checked1288)]

private theorem alignedRows158 :
    localRows158.map SemanticReceipt.core = localKeys158.map (fun c => c % 2^36) := by rfl

private def localPlan158 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch0[62]'(by decide),
  batch1[10]'(by decide), batch1[33]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide),
  batch1[55]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide), batch2[27]'(by decide), batch2[29]'(by decide), batch3[31]'(by decide),
  batch4[1]'(by decide), batch4[9]'(by decide), batch4[24]'(by decide), batch6[10]'(by decide), batch6[11]'(by decide), batch6[25]'(by decide),
  batch6[34]'(by decide), batch7[6]'(by decide), batch7[11]'(by decide), batch7[16]'(by decide), batch7[21]'(by decide), batch7[39]'(by decide),
  batch7[56]'(by decide), batch7[59]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch12[41]'(by decide), batch12[55]'(by decide),
  batch13[25]'(by decide), batch13[33]'(by decide), batch14[30]'(by decide), batch14[31]'(by decide), batch14[60]'(by decide), batch16[25]'(by decide),
  batch17[39]'(by decide), batch20[10]'(by decide), batch21[7]'(by decide), batch24[54]'(by decide), batch25[58]'(by decide), batch35[47]'(by decide),
  batch35[52]'(by decide), batch37[53]'(by decide), batch37[61]'(by decide), batch40[39]'(by decide), batch40[50]'(by decide), batch44[4]'(by decide),
  batch44[34]'(by decide), batch52[45]'(by decide), batch52[55]'(by decide), batch53[48]'(by decide), batch53[51]'(by decide), batch53[62]'(by decide),
  batch55[37]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys158.contains
  exactCore := true

private def localIndex158 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩,
  ⟨4433615602231, 3, [5, 7, 8, 9], 25⟩, ⟨4433615569431, 3, [5, 7, 8, 9], 23⟩, ⟨4433615864351, 3, [5, 7, 8, 9], 21⟩, ⟨4433632117519, 3, [4, 5, 8, 9], 24⟩, ⟨4433632117527, 3, [4, 5, 8, 9], 24⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩,
  ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433648894519, 3, [3, 7, 8, 9], 27⟩, ⟨4433648861719, 3, [3, 7, 8, 9], 33⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩,
  ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4442205274679, 3, [3, 4, 7, 9], 29⟩, ⟨4442205274903, 3, [3, 7, 8, 9], 31⟩, ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩,
  ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4433615315735, 3, [3, 4, 7, 8], 33⟩, ⟨4433615831607, 3, [5, 7, 8, 9], 21⟩, ⟨4433632379415, 3, [4, 5, 7, 8], 40⟩, ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩, ⟨4437910307639, 3, [3, 5, 8], 27⟩,
  ⟨4437910274839, 3, [3, 5, 7, 8], 41⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442205536791, 3, [0, 7, 8], 26⟩, ⟨4450795209503, 3, [1, 3, 7, 8], 25⟩, ⟨4450795176727, 3, [5, 7, 8, 9], 23⟩, ⟨4571054261015, 3, [5, 7, 8, 9], 17⟩,
  ⟨4433616093975, 3, [3, 5, 7, 8], 29⟩, ⟨4450795209527, 3, [0, 3, 7, 8], 25⟩, ⟨4450795701015, 3, [3, 5, 7, 8], 25⟩, ⟨4571054752279, 3, [3, 4, 5, 7], 27⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433616094007, 3, [3, 5, 7, 8], 35⟩,
  ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound158 : checkSeedIndex localPlan158 localIndex158 = true :=
  index_of_summary_map localPlan158 (by decide +kernel)

private def localTags158 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393851422694091638571622353909771675695717439861103394849, 393661360343707862330119919290055619145380373422341686320, 396922392869385748992042982733661197589018853571244920890,
  3262554041408149488678437639398912570134445376759861281, 3160818821779622307883596924281614936834496176886251556, 2394559450634225593561378394889899645284937642902028322, 4118641688536249953008549040915959535464155373025296410,
  393091174478243955624956818556821787005238632010608476204, 3160818821779622307883271846162133551843684232097501232, 2304763328490367249625424525183784350216786586567442466, 2969248110027757063383897408405770114015167493185077273,
  4501769958324537076477600872235381652551101162167795744, 395958587986042615560966071881792472269198272317965209615, 394713435359087679559661117046414656214667708575272013824, 2490341883462282063613357959305183068053242906959024128,
  395198320771698077905917907387503388993056728832064618527, 396533276736936100497220567932945884045854582047321362461, 2298771171710422263626664178158323021512635333942710332, 395677250473857992914248885574748909278927067444753858585,
  1819864762097626364779451147150800618172477086061891616, 3831295851576018959288342646390428755272122105245270040, 392324860940259632390694479650404973732968585053021601833, 3065036388863749528872459348934218527520725929396670515,
  395581412503075689401920837413217433750919030157229555745, 393186873605923297833608696781571475935587668936471351302, 3256601254607680139049144342970455690461400151412052008, 392707977518703825528394993924309824259902116649341616164,
  1163302583751463669788
]

private theorem localCoverage158 :
    indexedCliqueCoverage localPlan158 localIndex158 4433615373063 35183551963967 localTags158 = true := by decide +kernel

theorem localCovered158 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615373063 x) (upper : packedSubset x 35183551963967)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan158 localIndex158 localIndexSound158
    localCoverage158 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows158 kept (equal rfl ▸ correct) noClique absent

private def localKeys159 : List Nat := [4433615372951, 4433615373207, 4433615897239]

private def localRows159 : List SemanticReceipt := [(ofCompact SevenBitmap.row518 SevenBitmap.bank518 SevenBitmap.checked518), (ofCompact SevenBitmap.row756 SevenBitmap.bank756 SevenBitmap.checked756), (ofCompact SevenBitmap.row1287 SevenBitmap.bank1287 SevenBitmap.checked1287)]

private theorem alignedRows159 :
    localRows159.map SemanticReceipt.core = localKeys159.map (fun c => c % 2^36) := by rfl

private def localPlan159 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[13]'(by decide), batch0[21]'(by decide),
  batch0[41]'(by decide), batch0[46]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide), batch1[36]'(by decide),
  batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch2[5]'(by decide),
  batch2[12]'(by decide), batch2[28]'(by decide), batch3[5]'(by decide), batch3[55]'(by decide), batch4[27]'(by decide), batch5[59]'(by decide),
  batch5[61]'(by decide), batch6[33]'(by decide), batch7[6]'(by decide), batch7[11]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide),
  batch7[61]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[5]'(by decide), batch11[10]'(by decide), batch12[39]'(by decide),
  batch12[48]'(by decide), batch13[33]'(by decide), batch14[30]'(by decide), batch14[31]'(by decide), batch14[37]'(by decide), batch15[59]'(by decide),
  batch16[20]'(by decide), batch17[32]'(by decide), batch17[39]'(by decide), batch19[27]'(by decide), batch19[28]'(by decide), batch20[9]'(by decide),
  batch20[53]'(by decide), batch24[50]'(by decide), batch25[58]'(by decide), batch35[46]'(by decide), batch35[52]'(by decide), batch41[12]'(by decide),
  batch43[15]'(by decide), batch43[40]'(by decide), batch44[2]'(by decide), batch44[3]'(by decide), batch44[29]'(by decide), batch44[30]'(by decide),
  batch51[44]'(by decide), batch52[38]'(by decide), batch52[46]'(by decide), batch53[51]'(by decide), batch53[58]'(by decide), batch53[59]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys159.contains
  exactCore := true

private def localIndex159 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340175, 3, [3, 7, 8, 9], 21⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩,
  ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615340215, 3, [3, 7, 8, 9], 19⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩, ⟨4433648894519, 3, [3, 7, 8, 9], 27⟩, ⟨4433648861719, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762823831, 3, [2, 3, 7], 26⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910274583, 3, [5, 7, 8, 9], 31⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4442205274679, 3, [3, 4, 7, 9], 29⟩, ⟨4442205274903, 3, [3, 7, 8, 9], 31⟩, ⟨4442205241879, 3, [3, 4, 7, 9], 29⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩,
  ⟨4450795176471, 3, [5, 7, 8, 9], 21⟩, ⟨4455090635287, 3, [0, 3, 5, 7], 35⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4433615340207, 3, [3, 7, 8, 9], 27⟩, ⟨4433615340191, 3, [3, 7, 8, 9], 27⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩,
  ⟨4433615569559, 3, [3, 4, 5, 7], 33⟩, ⟨4433632084631, 3, [3, 4, 5, 8], 39⟩, ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩, ⟨4437910307511, 3, [3, 5, 8], 27⟩, ⟨4437910274839, 3, [3, 5, 7, 8], 41⟩, ⟨4450795700759, 3, [5, 7, 8, 9], 23⟩,
  ⟨4455090176663, 3, [0, 3, 5, 7], 25⟩, ⟨4459385111063, 3, [3, 4, 7], 30⟩, ⟨4571054228375, 3, [0, 3, 5, 8], 26⟩, ⟨4571054260887, 2, [3, 5, 7, 8, 9], 21⟩, ⟨4433615831735, 3, [3, 5, 7, 8], 29⟩, ⟨4433615831959, 3, [3, 5, 7, 8], 23⟩,
  ⟨4437943829015, 3, [3, 5, 7, 8], 45⟩, ⟨4446500241943, 3, [0, 3, 7], 28⟩, ⟨4450795176855, 3, [3, 5, 7, 8], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433615864479, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864495, 3, [3, 5, 7, 8], 37⟩
]

private theorem localIndexSound159 : checkSeedIndex localPlan159 localIndex159 = true :=
  index_of_summary_map localPlan159 (by decide +kernel)

private def localTags159 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 393953182668437969771796928696756261135832600170344747027, 397497017314943121425719507147534396726769277541403463680,
  393569997491273574519389467277208267541128261499715915837, 2490341791984631044004635312218237468921133953504772130, 4214425582865943753947872057650424778259874019039772703, 392324922232765054301230410092196681161115810517931458607,
  394719442222073153081058454343867448134843036445299511307, 3256601254607680139049144342970379946981235082939797552, 3448164750263495886252645121957151053198492868192567332, 3448164658739854662753715037606508786077705304023240742,
  394527848126451202223908609950440192379641489792868290586, 1819864762097626364566894901288922193383125427347324952, 3262556964723627097051630510103881864276198250539188248, 3256601254607680139049467519578977755224462155590533156,
  393091105788447511841829219164957025204889211765449490468, 3065036388862362857052744223633632371286796787709775878, 395677196397695294932130067680337155916806037986997305377, 3262556964723628117898731272919272254400020546111148041,
  484895643188767002558893149195836643990478160767942692, 396724835756474158686256447519549361366914666373131141133, 2969248200993885441880762283015297041173336743559827456, 393474216519523441561771780984856054124933335051850022944,
  478972085685111491739883534152030693317710857986707491, 3543948553069548463693038366298161444731910337900707853, 398359072295492028856215323502833594040481162620872097830, 395102539800750773136529740765561609391194168645454925825,
  394904997301697302678985298804724083202504051702322102298, 3160818821779622307883271851119938430313058222209830912, 396922366563471310914140521704824756684868484657655840802, 3065036388862362857052744223633632370134420636310573103,
  393665792986450919596260395801740823413221958825478848545, 393665788601946007582392708394777677013224153725138046988, 392803781873409720010712150729429475248891711200690311180, 3448164658739854662753715032651046163324459491512881155,
  2496303348172640188164861362042266362478773861398482989, 393665788601946007603551641190676578890247222830850637855, 1819864762097626385829347209459408155569901238076248076, 3262556964411430956131612465537847270192633323720343576,
  3256601254607680139049467519578977755224462095460991012, 393091105788447511841756527008937537618089784756710866980, 1439999821292815519750
]

private theorem localCoverage159 :
    indexedCliqueCoverage localPlan159 localIndex159 4433615372935 35183551964095 localTags159 = true := by decide +kernel

theorem localCovered159 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615372935 x) (upper : packedSubset x 35183551964095)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan159 localIndex159 localIndexSound159
    localCoverage159 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows159 kept (equal rfl ▸ correct) noClique absent

private def localKeys160 : List Nat := []

private def localRows160 : List SemanticReceipt := []

private theorem alignedRows160 :
    localRows160.map SemanticReceipt.core = localKeys160.map (fun c => c % 2^36) := by rfl

private def localPlan160 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[48]'(by decide), batch2[55]'(by decide), batch3[4]'(by decide), batch3[55]'(by decide), batch3[56]'(by decide),
  batch5[59]'(by decide), batch5[60]'(by decide), batch6[61]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide), batch10[52]'(by decide),
  batch10[53]'(by decide), batch14[16]'(by decide), batch15[59]'(by decide), batch15[60]'(by decide), batch18[4]'(by decide), batch20[0]'(by decide),
  batch21[0]'(by decide), batch22[29]'(by decide), batch35[45]'(by decide), batch36[2]'(by decide), batch36[3]'(by decide), batch51[41]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys160.contains
  exactCore := true

private def localIndex160 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4571054228055, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4433615307351, 3, [3, 7, 8, 9], 21⟩,
  ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433615831639, 3, [3, 5, 7, 8], 31⟩, ⟨4437910307447, 3, [3, 5, 8], 27⟩, ⟨4437943796407, 3, [1, 3, 5, 8], 31⟩, ⟨4437943796311, 3, [0, 3, 5, 8], 39⟩, ⟨4437910274647, 3, [3, 5, 7, 8], 41⟩
]

private theorem localIndexSound160 : checkSeedIndex localPlan160 localIndex160 = true :=
  index_of_summary_map localPlan160 (by decide +kernel)

private def localTags160 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377401466887, 3262561348916332761538353978373048116468210664000651290, 3256601254607680139049467678038929339851896710488719396, 393282672115270746511073140846450924494487317034553573412,
  3065036388862362857052744223633632371286515312732868615, 394240486212326223305371874782889912499946190221680443425, 3262540887893405684057734624650758465971297542696669195, 389113210360709511680580028649300139606262756206116900,
  304947593261
]

private theorem localCoverage160 :
    indexedCliqueCoverage localPlan160 localIndex160 4433615372871 35183551964159 localTags160 = true := by decide +kernel

theorem localCovered160 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615372871 x) (upper : packedSubset x 35183551964159)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan160 localIndex160 localIndexSound160
    localCoverage160 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows160 kept (equal rfl ▸ correct) noClique absent

private def localKeys161 : List Nat := []

private def localRows161 : List SemanticReceipt := []

private theorem alignedRows161 :
    localRows161.map SemanticReceipt.core = localKeys161.map (fun c => c % 2^36) := by rfl

private def localPlan161 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[28]'(by decide), batch0[60]'(by decide),
  batch1[10]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[58]'(by decide), batch2[55]'(by decide), batch3[22]'(by decide),
  batch3[26]'(by decide), batch3[31]'(by decide), batch3[39]'(by decide), batch3[55]'(by decide), batch3[56]'(by decide), batch3[61]'(by decide),
  batch3[63]'(by decide), batch4[6]'(by decide), batch4[15]'(by decide), batch4[23]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide),
  batch6[2]'(by decide), batch6[11]'(by decide), batch6[16]'(by decide), batch6[34]'(by decide), batch6[36]'(by decide), batch7[9]'(by decide),
  batch7[20]'(by decide), batch7[39]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch7[61]'(by decide),
  batch10[52]'(by decide), batch10[55]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch11[10]'(by decide), batch12[41]'(by decide),
  batch12[46]'(by decide), batch12[61]'(by decide), batch13[25]'(by decide), batch14[34]'(by decide), batch14[60]'(by decide), batch16[18]'(by decide),
  batch16[29]'(by decide), batch19[45]'(by decide), batch19[46]'(by decide), batch19[47]'(by decide), batch19[49]'(by decide), batch19[59]'(by decide),
  batch20[4]'(by decide), batch20[5]'(by decide), batch20[9]'(by decide), batch20[10]'(by decide), batch20[13]'(by decide), batch20[48]'(by decide),
  batch20[49]'(by decide), batch20[54]'(by decide), batch20[61]'(by decide), batch21[41]'(by decide), batch24[49]'(by decide), batch25[42]'(by decide),
  batch35[47]'(by decide), batch35[51]'(by decide), batch35[52]'(by decide), batch35[54]'(by decide), batch37[31]'(by decide), batch37[32]'(by decide),
  batch37[33]'(by decide), batch37[39]'(by decide), batch40[44]'(by decide), batch40[45]'(by decide), batch40[52]'(by decide), batch44[20]'(by decide),
  batch44[23]'(by decide), batch44[31]'(by decide), batch53[60]'(by decide), batch56[7]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys161.contains
  exactCore := true

private def localIndex161 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615344159, 3, [4, 5, 8, 9], 24⟩,
  ⟨4433615344271, 3, [3, 4, 5, 8], 31⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433615311383, 3, [4, 5, 8, 9], 20⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433632117527, 3, [4, 5, 8, 9], 24⟩, ⟨4433632121367, 3, [4, 5, 8, 9], 24⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433632580119, 3, [5, 6, 7, 8], 31⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩,
  ⟨4436836569615, 3, [3, 5, 8], 27⟩, ⟨4437910770199, 3, [3, 5, 7, 8], 39⟩, ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩, ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4450795213327, 3, [4, 5, 7, 8], 39⟩,
  ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩, ⟨4433615344247, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344287, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344303, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344535, 3, [3, 7, 8, 9], 24⟩, ⟨4433615352351, 3, [3, 4, 7, 8], 33⟩,
  ⟨4433615311415, 3, [4, 5, 8, 9], 24⟩, ⟨4433615311511, 3, [3, 4, 5, 8], 23⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615315735, 3, [3, 4, 7, 8], 33⟩, ⟨4433615319575, 3, [3, 4, 7, 8], 29⟩, ⟨4433615606327, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433615606551, 3, [4, 5, 7, 8], 33⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩, ⟨4433615802967, 3, [3, 4, 5, 8], 35⟩, ⟨4433615311447, 3, [3, 4, 5, 8], 31⟩, ⟨4433632129543, 3, [3, 4, 7, 8], 33⟩, ⟨4433648865815, 3, [3, 6, 7, 8], 39⟩,
  ⟨4437910307639, 3, [3, 5, 8], 27⟩, ⟨4436836569655, 3, [3, 5, 8], 35⟩, ⟨4437910274839, 3, [3, 5, 7, 8], 41⟩, ⟨4436836536855, 3, [3, 5, 8], 27⟩, ⟨4442205278775, 3, [3, 4, 8], 25⟩, ⟨4442205278871, 3, [3, 4, 6, 7], 29⟩,
  ⟨4442205278999, 3, [3, 4, 7, 8], 41⟩, ⟨4442205245975, 3, [3, 4, 7, 8], 41⟩, ⟨4450795213367, 3, [4, 5, 7, 8], 33⟩, ⟨4450795213591, 3, [3, 4, 7, 8], 29⟩, ⟨4450795180567, 3, [4, 5, 7, 8], 39⟩, ⟨4433615311543, 3, [3, 4, 5, 8], 27⟩,
  ⟨4433615319607, 3, [3, 4, 7, 8], 33⟩, ⟨4433615835799, 3, [3, 5, 7, 8], 29⟩, ⟨4433615835831, 3, [3, 5, 7, 8], 33⟩, ⟨4433632580119, 3, [3, 4, 5, 8], 33⟩
]

private theorem localIndexSound161 : checkSeedIndex localPlan161 localIndex161 = true :=
  index_of_summary_map localPlan161 (by decide +kernel)

private def localTags161 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 399316966843044359396609528895161024724692458053845319706, 394809216330391797613308513735611474888555722110229024837, 3065036388862362857053069777125791435469332000369283072,
  395006755906064266391795285626417227899721495685934219297, 2298771080231360433521991827788511053040690164401311805, 398742272247860079171665295157008947185732452261253742617, 392324882772219464118484600616032978085786994266460983334,
  3160818821779622307883271851129609910658640529158901768, 397975963094157671367012138199699725117185870428773810210, 3065036388862362857052744223633632370134420812399382606, 2400553068313693234651755112319163690795297394294652961,
  392899592075616313745113873216717381992615467289264717850, 392324850619183442838620400134966658327560544067665072133, 383128271127743007712753914243654411870472855366340655, 3256601254607680139049144342970379946981235082668605486,
  395581454888139646172559334573292426616857734528406716452, 396730781235721838870095833531932666568305068253497593921, 3448164658739854662753715032651046164480776357015916588, 1251222335936669988133016113850787860068667135516217348,
  392324923694265309383766310319208294141711526864023126034, 3256601254607680139049144347971781880003667748918399050, 2490341791984624918937607942794807463752114094577614884, 395485672454776372157905562086685746731338962731888803871,
  2394559359065967566777140790296031344312640432281555009, 392899590614114689685223264929632624347942137472292421658, 393091092634396172327975993860959224428885014126276710405, 3256601254607680139049144342970455690461681626389221421,
  1730071655863358011481444717762571103100300440618926116, 2298771080231360411963252728277938890506173859249655821, 395677237320967701962031009817863087043815138539521835033, 1819864762099037536877662002621967473352925429825540161,
  397688601181058539339344125923940029096454281560447320088, 287435080974397323878614803543925717633408883554058244, 3160818821779622307883271846162057882137265992555692036, 2304763329337805435379000713766472433079508277867577378,
  1245159934550950896308232730798750501351697806935064601, 4310153940937642666658211304000253184791755730814435346, 393282677962169346718963469666490087464201762818815623176, 1309739940049905258545
]

private theorem localCoverage161 :
    indexedCliqueCoverage localPlan161 localIndex161 4433615376903 35183551968255 localTags161 = true := by decide +kernel

theorem localCovered161 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615376903 x) (upper : packedSubset x 35183551968255)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan161 localIndex161 localIndexSound161
    localCoverage161 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows161 kept (equal rfl ▸ correct) noClique absent

private def localKeys162 : List Nat := []

private def localRows162 : List SemanticReceipt := []

private theorem alignedRows162 :
    localRows162.map SemanticReceipt.core = localKeys162.map (fun c => c % 2^36) := by rfl

private def localPlan162 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[27]'(by decide), batch0[60]'(by decide), batch0[62]'(by decide),
  batch1[10]'(by decide), batch1[48]'(by decide), batch2[15]'(by decide), batch3[14]'(by decide), batch3[15]'(by decide), batch3[19]'(by decide),
  batch3[20]'(by decide), batch3[31]'(by decide), batch3[37]'(by decide), batch3[38]'(by decide), batch4[5]'(by decide), batch4[9]'(by decide),
  batch4[12]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[26]'(by decide), batch7[8]'(by decide), batch7[11]'(by decide),
  batch7[16]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch7[61]'(by decide), batch10[55]'(by decide), batch11[4]'(by decide),
  batch11[6]'(by decide), batch11[7]'(by decide), batch11[10]'(by decide), batch12[41]'(by decide), batch12[45]'(by decide), batch12[55]'(by decide),
  batch13[33]'(by decide), batch13[35]'(by decide), batch14[31]'(by decide), batch14[33]'(by decide), batch14[37]'(by decide), batch16[2]'(by decide),
  batch16[17]'(by decide), batch16[25]'(by decide), batch17[39]'(by decide), batch17[47]'(by decide), batch19[41]'(by decide), batch20[1]'(by decide),
  batch20[2]'(by decide), batch20[3]'(by decide), batch20[9]'(by decide), batch20[10]'(by decide), batch20[11]'(by decide), batch20[12]'(by decide),
  batch20[47]'(by decide), batch20[53]'(by decide), batch21[8]'(by decide), batch24[39]'(by decide), batch24[40]'(by decide), batch24[41]'(by decide),
  batch24[46]'(by decide), batch24[51]'(by decide), batch25[35]'(by decide), batch35[47]'(by decide), batch35[49]'(by decide), batch35[52]'(by decide),
  batch35[53]'(by decide), batch37[29]'(by decide), batch37[61]'(by decide), batch40[43]'(by decide), batch40[51]'(by decide), batch43[59]'(by decide),
  batch44[3]'(by decide), batch44[5]'(by decide), batch44[18]'(by decide), batch44[19]'(by decide), batch53[51]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys162.contains
  exactCore := true

private def localIndex162 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨4433615342111, 3, [4, 5, 8, 9], 27⟩, ⟨4433615342127, 3, [4, 5, 8, 9], 27⟩, ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615342351, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433615374863, 3, [3, 7, 8, 9], 27⟩, ⟨4433615309335, 3, [3, 7, 8, 9], 17⟩, ⟨4433615604239, 3, [4, 5, 7, 8], 41⟩, ⟨4433615569431, 3, [5, 7, 8, 9], 23⟩,
  ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433648896527, 3, [3, 6, 7, 8], 39⟩, ⟨4433648861719, 3, [3, 7, 8, 9], 33⟩,
  ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435762825751, 3, [3, 6, 7], 26⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910309391, 3, [3, 5, 6, 7], 39⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩,
  ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442205274903, 3, [3, 7, 8, 9], 31⟩, ⟨4442205276687, 3, [3, 4, 6, 7], 33⟩, ⟨4442205241879, 3, [3, 4, 7, 9], 29⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩,
  ⟨4450795211279, 3, [4, 5, 7, 8], 31⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4459385078551, 3, [0, 3, 7, 8], 37⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4433615342391, 3, [3, 7, 8, 9], 28⟩, ⟨4433615309367, 3, [3, 7, 8, 9], 36⟩,
  ⟨4433615309463, 3, [3, 7, 8, 9], 21⟩, ⟨4433615309591, 3, [3, 7, 8, 9], 19⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615315735, 3, [3, 4, 7, 8], 33⟩, ⟨4433615317519, 3, [3, 4, 6, 7], 35⟩, ⟨4433615317527, 3, [3, 4, 7, 8], 39⟩,
  ⟨4433615604279, 3, [4, 5, 7, 8], 33⟩, ⟨4433615569559, 3, [3, 4, 5, 7], 33⟩, ⟨4433615833623, 3, [3, 5, 7, 8], 33⟩, ⟨4433632054047, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054063, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054071, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632119559, 3, [3, 4, 6, 8], 31⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩, ⟨4433648896567, 3, [3, 6, 7, 8], 39⟩, ⟨4437910307639, 3, [3, 5, 8], 27⟩, ⟨4437910309415, 3, [3, 5, 6, 7], 27⟩, ⟨4437910274839, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910276631, 3, [3, 5, 7, 8], 43⟩, ⟨4442205276727, 3, [3, 4, 6, 7], 33⟩, ⟨4442205536791, 3, [0, 7, 8], 26⟩, ⟨4450795211319, 3, [4, 5, 7, 8], 33⟩, ⟨4450795178519, 3, [0, 3, 7, 8], 31⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩,
  ⟨4571054260887, 2, [3, 5, 7, 8, 9], 21⟩, ⟨4571054262807, 3, [3, 7, 8, 9], 23⟩, ⟨4433615309495, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309719, 3, [3, 7, 8, 9], 23⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound162 : checkSeedIndex localPlan162 localIndex162 = true :=
  index_of_summary_map localPlan162 (by decide +kernel)

private def localTags162 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 392516418498673766995264511412016048372679553173707292703, 394910976396953118978452997931092700644782266279665405953, 394521873416480828422701510205393075069294371956991131674,
  2969248110027757063384224942639392384124149167265615872, 394623595483239967516508504265263856552138931188764049440, 3160818821779622307883271846162057882137283791169261589, 394048991500175958129363918419431357897140514015815139362,
  3065036388862362857052744223633632370134420636577370166, 398167516266395728844134377974707848602088220725713436705, 3160818821779622307883271846162057882137283786871672835, 392612276929722150370662612611483754691340292947494305826,
  3160818821779622307883271846162057882137265992824524816, 392612276929722150370662612611483754691327626569247359010, 2394559359065967566777140790297240270102682613893566480, 392420736910239212439478034463173623409237903095680139290,
  2496329655670438002223692132808098447898425651774885961, 392324878387714552146908816207409775290379595869394567199, 3065036388862362857052744228631408134440845206456897543, 394336280337256590272024878134342855272266589485893025825,
  3256601254607680139049144342970379946981235082940059704, 397497099159549131760986820456969267918991645800297005092, 3160818821779622307883271846162057882137265992552943669, 392612275468220513039759694328570759442353509982292672546,
  3256601254607680139049144342970379946981235082937569296, 393857344790383552827928833955197837892256093868841893924, 3256601254607680139049144342970379946981235082668609588, 393857344790361252082730303332056302173983445314062319652,
  2394559359065967566777140790297240270102682377402650676, 3262641731506405017172363956207381117496753305516179482, 3256601254607680139049469024941871391963404677461573668, 394910977857808013260809410697671036596046743236743987236,
  383128271127728694513001794389302624588720929567674388, 3256601254607680139049144342970379946981235082668605486, 394815191041121779339556775904843397377415919342164049956, 394521873416480828422701510205393075069294371956991131674,
  393372455085014913963589381277541418281247126737262153728, 335276605445
]

private theorem localCoverage162 :
    indexedCliqueCoverage localPlan162 localIndex162 4433615374855 35183551966143 localTags162 = true := by decide +kernel

theorem localCovered162 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615374855 x) (upper : packedSubset x 35183551966143)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan162 localIndex162 localIndexSound162
    localCoverage162 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows162 kept (equal rfl ▸ correct) noClique absent

private def localKeys163 : List Nat := []

private def localRows163 : List SemanticReceipt := []

private theorem alignedRows163 :
    localRows163.map SemanticReceipt.core = localKeys163.map (fun c => c % 2^36) := by rfl

private def localPlan163 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch0[60]'(by decide), batch1[48]'(by decide), batch2[55]'(by decide), batch3[17]'(by decide),
  batch3[18]'(by decide), batch3[19]'(by decide), batch3[30]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch5[60]'(by decide),
  batch5[62]'(by decide), batch6[62]'(by decide), batch7[57]'(by decide), batch10[53]'(by decide), batch13[35]'(by decide), batch15[60]'(by decide),
  batch19[37]'(by decide), batch19[38]'(by decide), batch19[39]'(by decide), batch19[42]'(by decide), batch21[8]'(by decide), batch35[52]'(by decide),
  batch35[53]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys163.contains
  exactCore := true

private def localIndex163 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615342159, 3, [3, 4, 5, 8], 27⟩,
  ⟨4433615342167, 3, [3, 7, 8, 9], 25⟩, ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342191, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342415, 3, [3, 4, 5, 8], 35⟩, ⟨4433615833623, 3, [3, 5, 7, 8], 33⟩, ⟨4437910274839, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910276631, 3, [3, 5, 7, 8], 43⟩
]

private theorem localIndexSound163 : checkSeedIndex localPlan163 localIndex163 = true :=
  index_of_summary_map localPlan163 (by decide +kernel)

private def localTags163 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 392324853542186717521611129713332415650920117985863532575, 392324853542186717500426236542336323761276426212924198929, 393186905758737697993019744403360752520524820910532857859,
  392516414023070305762244771495475108929136499706933022724, 4405930526062903486137738083472174004857948161094455309, 3448164658739854662753715032651046163324459491512877061, 2496312117316264561411111646832478644480960461616975878,
  392324853542186717521538437557312928064120691037254451231, 484921858852085199856339448300869299236251979391963139, 2394559359065967566777140790297240270102682377403568146, 392893596904310824913519434351551743452951796867106013210,
  392893596904309436540360579951673663763967765514936193024, 394432042309240124626386951179639084945563667819697213440, 5625290283636231144338274652169
]

private theorem localCoverage163 :
    indexedCliqueCoverage localPlan163 localIndex163 4433615374919 35183551966207 localTags163 = true := by decide +kernel

theorem localCovered163 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615374919 x) (upper : packedSubset x 35183551966207)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan163 localIndex163 localIndexSound163
    localCoverage163 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows163 kept (equal rfl ▸ correct) noClique absent

private def localKeys164 : List Nat := []

private def localRows164 : List SemanticReceipt := []

private theorem alignedRows164 :
    localRows164.map SemanticReceipt.core = localKeys164.map (fun c => c % 2^36) := by rfl

private def localPlan164 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch3[14]'(by decide), batch3[15]'(by decide),
  batch3[19]'(by decide), batch3[20]'(by decide), batch3[28]'(by decide), batch4[5]'(by decide), batch7[8]'(by decide), batch7[56]'(by decide),
  batch7[59]'(by decide), batch7[61]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch11[10]'(by decide), batch12[41]'(by decide),
  batch12[45]'(by decide), batch14[33]'(by decide), batch16[2]'(by decide), batch16[17]'(by decide), batch17[47]'(by decide), batch17[51]'(by decide),
  batch19[37]'(by decide), batch19[38]'(by decide), batch19[39]'(by decide), batch19[41]'(by decide), batch19[42]'(by decide), batch19[52]'(by decide),
  batch19[53]'(by decide), batch19[54]'(by decide), batch19[62]'(by decide), batch20[6]'(by decide), batch20[12]'(by decide), batch20[47]'(by decide),
  batch20[49]'(by decide), batch20[50]'(by decide), batch20[54]'(by decide), batch21[8]'(by decide), batch24[46]'(by decide), batch24[47]'(by decide),
  batch24[51]'(by decide), batch25[35]'(by decide), batch25[42]'(by decide), batch35[49]'(by decide), batch35[51]'(by decide), batch35[52]'(by decide),
  batch35[53]'(by decide), batch37[29]'(by decide), batch37[33]'(by decide), batch37[34]'(by decide), batch40[43]'(by decide), batch40[45]'(by decide),
  batch40[51]'(by decide), batch44[21]'(by decide), batch44[22]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys164.contains
  exactCore := true

private def localIndex164 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4433615342111, 3, [4, 5, 8, 9], 27⟩, ⟨4433615342127, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615342351, 3, [3, 7, 8, 9], 27⟩, ⟨4433615346191, 3, [3, 7, 8, 9], 27⟩, ⟨4433615604239, 3, [4, 5, 7, 8], 41⟩, ⟨4433648896527, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910309391, 3, [3, 5, 6, 7], 39⟩, ⟨4442205276687, 3, [3, 4, 6, 7], 33⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450795211279, 3, [4, 5, 7, 8], 31⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩,
  ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342191, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342391, 3, [3, 7, 8, 9], 28⟩, ⟨4433615342415, 3, [3, 4, 5, 8], 35⟩, ⟨4433615346231, 3, [3, 7, 8, 9], 28⟩,
  ⟨4433615346255, 3, [3, 4, 5, 8], 35⟩, ⟨4433615346455, 3, [3, 7, 8, 9], 24⟩, ⟨4433615354383, 3, [3, 4, 7, 8], 39⟩, ⟨4433615313431, 3, [3, 7, 8, 9], 32⟩, ⟨4433615317527, 3, [3, 4, 7, 8], 39⟩, ⟨4433615604279, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433615606551, 3, [4, 5, 7, 8], 33⟩, ⟨4433615608343, 3, [3, 4, 7, 8], 33⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩, ⟨4433615833623, 3, [3, 5, 7, 8], 33⟩, ⟨4433632119559, 3, [3, 4, 6, 8], 31⟩, ⟨4433632123399, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩, ⟨4433648896567, 3, [3, 6, 7, 8], 39⟩, ⟨4433648865815, 3, [3, 6, 7, 8], 39⟩, ⟨4437910309415, 3, [3, 5, 6, 7], 27⟩, ⟨4436836569655, 3, [3, 5, 8], 35⟩, ⟨4437910274839, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910276631, 3, [3, 5, 7, 8], 43⟩, ⟨4442205276727, 3, [3, 4, 6, 7], 33⟩, ⟨4442205278999, 3, [3, 4, 7, 8], 41⟩, ⟨4442205280791, 3, [3, 4, 6, 7], 29⟩, ⟨4450795211319, 3, [4, 5, 7, 8], 33⟩, ⟨4450795213591, 3, [3, 4, 7, 8], 29⟩,
  ⟨4450795178519, 3, [0, 3, 7, 8], 31⟩, ⟨4433615313495, 3, [3, 4, 5, 8], 35⟩, ⟨4433615313559, 3, [3, 4, 5, 8], 35⟩
]

private theorem localIndexSound164 : checkSeedIndex localPlan164 localIndex164 = true :=
  index_of_summary_map localPlan164 (by decide +kernel)

private def localTags164 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 393857410557801138391185413175833430468758556264565243930, 2490341791983227017628437842880412832432573931961716749, 393378456010091072699916189288080860648004538203532951583,
  2394559359065967566777140790246541498106862507133571115, 392612214085084848691130042621272623671338709810245730330, 2490341791983227017628437842877994464273814560627625986, 392516411191233869248165224932176264996166283089907023903,
  2490341791983227017628437837893593734280063796650774538, 392516411191233869248165223189155480756531241402765410335, 1724076483106929646393377957518786379103385761580912650, 397401236343527499646079457337650183373265685137268932627,
  1819864762099030050764244570680146928041576838579818546, 397018188455706236271331158403532915983435661563475329048, 1724076483106915375957711412880112260613081340392116270, 394240497904494044601717750323506965918017927108070211603,
  1819864762099029370059315702952603486085096712050905107, 394144712549020908981171476658179028950850797173770616856, 1819864762097626385979924135192197625482649312048648209, 394144712548530292246521436028126779685477925788870836248,
  383128269899811628109829040689494305958775781039738897, 383128269899792551392774075447410056768101296729751598, 397586819191928062985135706109927616652288201869472759854, 4405930526062884749646581032871645775609695485462581274,
  34709191174704330120423979041106894979077
]

private theorem localCoverage164 :
    indexedCliqueCoverage localPlan164 localIndex164 4433615378951 35183551970303 localTags164 = true := by decide +kernel

theorem localCovered164 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615378951 x) (upper : packedSubset x 35183551970303)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan164 localIndex164 localIndexSound164
    localCoverage164 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows164 kept (equal rfl ▸ correct) noClique absent

private def localKeys165 : List Nat := []

private def localRows165 : List SemanticReceipt := []

private theorem alignedRows165 :
    localRows165.map SemanticReceipt.core = localKeys165.map (fun c => c % 2^36) := by rfl

private def localPlan165 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group57_sharedEarTable
  accepted := localKeys165.contains
  exactCore := true

private def localIndex165 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound165 : checkSeedIndex localPlan165 localIndex165 = true :=
  index_of_summary_map localPlan165 (by decide +kernel)

private def localTags165 : Array Nat :=
  #[
  631363141643
]

private theorem localCoverage165 :
    indexedCliqueCoverage localPlan165 localIndex165 4433615373831 35183551971327 localTags165 = true := by decide +kernel

theorem localCovered165 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615373831 x) (upper : packedSubset x 35183551971327)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan165 localIndex165 localIndexSound165
    localCoverage165 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows165 kept (equal rfl ▸ correct) noClique absent

private def localKeys166 : List Nat := []

private def localRows166 : List SemanticReceipt := []

private theorem alignedRows166 :
    localRows166.map SemanticReceipt.core = localKeys166.map (fun c => c % 2^36) := by rfl

private def localPlan166 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group57_sharedEarTable
  accepted := localKeys166.contains
  exactCore := true

private def localIndex166 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound166 : checkSeedIndex localPlan166 localIndex166 = true :=
  index_of_summary_map localPlan166 (by decide +kernel)

private def localTags166 : Array Nat :=
  #[
  119
]

private theorem localCoverage166 :
    indexedCliqueCoverage localPlan166 localIndex166 4433615503879 35183552102399 localTags166 = true := by decide +kernel

theorem localCovered166 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433615503879 x) (upper : packedSubset x 35183552102399)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan166 localIndex166 localIndexSound166
    localCoverage166 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows166 kept (equal rfl ▸ correct) noClique absent

private def localKeys167 : List Nat := []

private def localRows167 : List SemanticReceipt := []

private theorem alignedRows167 :
    localRows167.map SemanticReceipt.core = localKeys167.map (fun c => c % 2^36) := by rfl

private def localPlan167 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group57_sharedEarTable
  accepted := localKeys167.contains
  exactCore := true

private def localIndex167 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound167 : checkSeedIndex localPlan167 localIndex167 = true :=
  index_of_summary_map localPlan167 (by decide +kernel)

private def localTags167 : Array Nat :=
  #[
  46
]

private theorem localCoverage167 :
    indexedCliqueCoverage localPlan167 localIndex167 4433623663111 35183560253991 localTags167 = true := by decide +kernel

theorem localCovered167 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623663111 x) (upper : packedSubset x 35183560253991)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan167 localIndex167 localIndexSound167
    localCoverage167 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows167 kept (equal rfl ▸ correct) noClique absent

private def localKeys168 : List Nat := [4433623663127, 4433623925271, 4433624187415, 4433640440343, 4433657217559, 4433690771991, 4433707549207, 4433724326423, 4450803532311, 4450804056599]

private def localRows168 : List SemanticReceipt := [(ofOriginal (liftPart11_3[0]'(by decide))), (ofCompact SevenBitmap.row142 SevenBitmap.bank142 SevenBitmap.checked142), (ofCompact SevenBitmap.row155 SevenBitmap.bank155 SevenBitmap.checked155), (ofCompact SevenBitmap.row275 SevenBitmap.bank275 SevenBitmap.checked275), (ofCompact SevenBitmap.row315 SevenBitmap.bank315 SevenBitmap.checked315), (ofCompact SevenBitmap.row354 SevenBitmap.bank354 SevenBitmap.checked354), (ofCompact SevenBitmap.row395 SevenBitmap.bank395 SevenBitmap.checked395), (ofCompact SevenBitmap.row418 SevenBitmap.bank418 SevenBitmap.checked418), (ofCompact SevenBitmap.row1173 SevenBitmap.bank1173 SevenBitmap.checked1173), (ofCompact SevenBitmap.row1178 SevenBitmap.bank1178 SevenBitmap.checked1178)]

private theorem alignedRows168 :
    localRows168.map SemanticReceipt.core = localKeys168.map (fun c => c % 2^36) := by rfl

private def localPlan168 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[45]'(by decide), batch0[62]'(by decide), batch0[63]'(by decide),
  batch1[14]'(by decide), batch1[16]'(by decide), batch1[29]'(by decide), batch1[35]'(by decide), batch1[36]'(by decide), batch1[38]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[60]'(by decide), batch1[61]'(by decide), batch1[62]'(by decide), batch2[21]'(by decide),
  batch2[34]'(by decide), batch2[35]'(by decide), batch2[37]'(by decide), batch2[38]'(by decide), batch5[55]'(by decide), batch6[40]'(by decide),
  batch6[59]'(by decide), batch7[36]'(by decide), batch7[37]'(by decide), batch7[45]'(by decide), batch7[46]'(by decide), batch7[48]'(by decide),
  batch8[33]'(by decide), batch11[39]'(by decide), batch11[55]'(by decide), batch11[63]'(by decide), batch12[63]'(by decide), batch13[21]'(by decide),
  batch13[22]'(by decide), batch13[29]'(by decide), batch13[43]'(by decide), batch14[9]'(by decide), batch15[0]'(by decide), batch15[35]'(by decide),
  batch15[52]'(by decide), batch16[48]'(by decide), batch16[62]'(by decide), batch17[0]'(by decide), batch17[23]'(by decide), batch17[34]'(by decide),
  batch17[44]'(by decide), batch26[43]'(by decide), batch38[17]'(by decide), batch53[51]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys168.contains
  exactCore := true

private def localIndex168 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632313879, 3, [4, 7, 8, 9], 30⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4433682907671, 3, [5, 6, 7, 8], 17⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4435771146775, 3, [1, 7, 8, 9], 21⟩, ⟨4437918630423, 3, [3, 7, 8, 9], 19⟩, ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442213597719, 3, [4, 7, 8, 9], 19⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩,
  ⟨22025801581079, 3, [0, 7, 8, 9], 15⟩, ⟨22025801843223, 3, [0, 7, 8, 9], 15⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨22025834873367, 2, [5, 7, 8, 9], 13⟩, ⟨4433624449559, 2, [4, 5, 7, 8, 9], 21⟩, ⟨4433632838167, 3, [0, 4, 5], 30⟩,
  ⟨4433640964631, 3, [5, 7, 8, 9], 28⟩, ⟨4433657479703, 3, [4, 5, 8, 9], 21⟩, ⟨4433657741847, 3, [5, 7, 8, 9], 17⟩, ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩, ⟨4433666130455, 3, [5, 6, 7, 8], 31⟩, ⟨4433673994775, 3, [4, 5, 8, 9], 15⟩,
  ⟨4433699684887, 3, [5, 6, 7, 8], 31⟩, ⟨4435771408919, 3, [0, 4, 8], 26⟩, ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩, ⟨4435838255639, 3, [0, 6, 7, 8], 26⟩, ⟨4437911028247, 3, [3, 4, 5, 7], 43⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩,
  ⟨4437919154711, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩, ⟨4437952184855, 3, [3, 5, 6, 8], 27⟩, ⟨4438992372247, 3, [0, 5], 25⟩, ⟨4442230374935, 3, [4, 6, 7, 8], 39⟩, ⟨4444361081367, 2, [1, 4, 6, 7, 8], 23⟩,
  ⟨4445434823191, 3, [2, 5, 6, 8], 26⟩, ⟨4450803794455, 2, [4, 5, 7, 8, 9], 21⟩, ⟨4450862776855, 2, [3, 5, 6, 7], 22⟩, ⟨4450870641175, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4451877274135, 3, [4, 5, 8], 26⟩, ⟨4454024757783, 3, [2, 5, 7, 8], 35⟩,
  ⟨4459393466903, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4433658003991, 3, [5, 6, 7, 8], 31⟩, ⟨4442213859863, 2, [1, 4, 6, 7, 8], 24⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound168 : checkSeedIndex localPlan168 localIndex168 = true :=
  index_of_summary_map localPlan168 (by decide +kernel)

private def localTags168 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628758404777963645422158559680719912158682988150823, 104497108384350998502836955845953922963704259354078220304, 393857356390583094439067953337973953335767685540986553392,
  3071038867900434168430550576186125801123999769447895040, 3256601254607680160384617925872677061267685986088910881, 102774548963404019296681581458567620121401474029977927716, 392420641821043624719847963313056533201616150177855442961,
  392324868247767802009947609256947030248972658978370621456, 3735513418747962489246745536482261419576528419452227629, 393857341866131434717876125395077930945766744771619520552, 395964540772797078053976188987157404706981895107559362560,
  4118641688536249953008549040915959535464155373025300512, 3262558425913058099649762571763605602349056568096391212, 395389891482803207247805674975485354136581386354425135140, 3927078284404075429324747538668223777602414632341471257,
  393474216519725530176352117349801713743709682317807845419, 2975250588932028327184174728869950709285271154647699496, 4501769958324537076477600872235381652551101162167795744, 395485670993207812174215807775705875714185214175757733908,
  4118641688536249953008549040915959535464155373025296410, 395389890021903694120568411086508981390209042980621258781, 4214425582865943753947872057650424778259874019039772703, 395868799262304771432649964205697955581727147289906253853,
  3735513418747962489246745536482261419576510792636829728, 393761560894827316664228728705878618770151344318133633064, 102683215318300320172496014804421932379461558264448421888, 3160818821781009320135928203629920964679861373223633969,
  392324866786266162658509421209418133104485316069333139490, 3639730985919905678927973802494165375496563273700610092, 392899583305825965379159627111169125651476404339472859175, 393282672114780137922118858614645338306920376420546445600,
  3256601254607680139049144342970379948136989002511552548, 102774549030819172031839655215430096459617470862556725284, 392708014056267059886184042822614815134478853841405218833, 395294106127819309197382851850440182185975614852135059482,
  396156101253903672385611053950844435295338756207508262916, 3448164658739854662753715032651046164479650328259530787, 6020017682150016033018678176682264082756171724754966
]

private theorem localCoverage168 :
    indexedCliqueCoverage localPlan168 localIndex168 4433623663127 35183560245783 localTags168 = true := by decide +kernel

theorem localCovered168 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623663127 x) (upper : packedSubset x 35183560245783)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan168 localIndex168 localIndexSound168
    localCoverage168 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows168 kept (equal rfl ▸ correct) noClique absent

private def localKeys169 : List Nat := [4433623671319, 4433623933463]

private def localRows169 : List SemanticReceipt := [(ofCompact SevenBitmap.row84 SevenBitmap.bank84 SevenBitmap.checked84), (ofCompact SevenBitmap.row146 SevenBitmap.bank146 SevenBitmap.checked146)]

private theorem alignedRows169 :
    localRows169.map SemanticReceipt.core = localKeys169.map (fun c => c % 2^36) := by rfl

private def localPlan169 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[51]'(by decide), batch0[59]'(by decide),
  batch0[62]'(by decide), batch1[23]'(by decide), batch1[38]'(by decide), batch1[47]'(by decide), batch1[59]'(by decide), batch2[21]'(by decide),
  batch2[32]'(by decide), batch5[53]'(by decide), batch6[28]'(by decide), batch7[45]'(by decide), batch8[30]'(by decide), batch11[36]'(by decide),
  batch11[39]'(by decide), batch11[63]'(by decide), batch13[21]'(by decide), batch13[29]'(by decide), batch15[0]'(by decide), batch16[47]'(by decide),
  batch25[50]'(by decide), batch37[59]'(by decide), batch51[12]'(by decide), batch53[51]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys169.contains
  exactCore := true

private def localIndex169 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433648837143, 3, [4, 5, 6, 8], 27⟩, ⟨4433682391575, 3, [0, 3, 4, 9], 15⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442213597719, 3, [4, 7, 8, 9], 19⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩, ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩,
  ⟨22025801327127, 2, [4, 5, 6, 7, 9], 13⟩, ⟨4433624195607, 2, [4, 5, 6, 7, 8], 29⟩, ⟨4433632322071, 3, [0, 4, 5, 6], 24⟩, ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩, ⟨4433699168791, 3, [0, 4, 6, 8], 27⟩, ⟨4435771154967, 3, [0, 4, 6, 8], 24⟩,
  ⟨4435771408919, 3, [0, 4, 8], 26⟩, ⟨4435838255639, 3, [0, 6, 7, 8], 26⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩, ⟨4442230374935, 3, [4, 6, 7, 8], 39⟩, ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩,
  ⟨4433649099287, 2, [0, 4, 5, 6, 8], 28⟩, ⟨4442205479447, 3, [0, 4, 7], 30⟩, ⟨4435771408919, 3, [0, 4, 5], 30⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound169 : checkSeedIndex localPlan169 localIndex169 = true :=
  index_of_summary_map localPlan169 (by decide +kernel)

private def localTags169 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628758270973492454477451076771945782788236050432039, 394527807203937024295313128117254834075310585027999305738, 3735513418747962489246745536482261420724101830513004551,
  394527807203937024295282296716749361912221427592178761768, 392995345277385789658241873405837319693979674858093805602, 393186873605521884420035145565023833006679998429363703827, 393564350248434007389298164859235177192782056839581208598,
  3735513418747962489246745536482261419576510792636825619, 393282656038306724354297543734254903889285541347619045416, 3160818821779622307883596369651835989365556316323909632, 325553489740826303360298246344718
]

private theorem localCoverage169 :
    indexedCliqueCoverage localPlan169 localIndex169 4433623671319 35183560253975 localTags169 = true := by decide +kernel

theorem localCovered169 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623671319 x) (upper : packedSubset x 35183560253975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan169 localIndex169 localIndexSound169
    localCoverage169 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows169 kept (equal rfl ▸ correct) noClique absent

private def localKeys170 : List Nat := [4433623663159, 4433623925303, 4433624187447, 4433640440375, 4433657217591, 4433690772023, 4433707549239, 4433724326455, 4433741103671, 4450803532343]

private def localRows170 : List SemanticReceipt := [(ofCompact SevenBitmap.row56 SevenBitmap.bank56 SevenBitmap.checked56), (ofCompact SevenBitmap.row144 SevenBitmap.bank144 SevenBitmap.checked144), (ofCompact SevenBitmap.row157 SevenBitmap.bank157 SevenBitmap.checked157), (ofCompact SevenBitmap.row277 SevenBitmap.bank277 SevenBitmap.checked277), (ofCompact SevenBitmap.row317 SevenBitmap.bank317 SevenBitmap.checked317), (ofCompact SevenBitmap.row356 SevenBitmap.bank356 SevenBitmap.checked356), (ofCompact SevenBitmap.row397 SevenBitmap.bank397 SevenBitmap.checked397), (ofCompact SevenBitmap.row420 SevenBitmap.bank420 SevenBitmap.checked420), (ofCompact SevenBitmap.row423 SevenBitmap.bank423 SevenBitmap.checked423), (ofCompact SevenBitmap.row1175 SevenBitmap.bank1175 SevenBitmap.checked1175)]

private theorem alignedRows170 :
    localRows170.map SemanticReceipt.core = localKeys170.map (fun c => c % 2^36) := by rfl

private def localPlan170 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[45]'(by decide), batch0[62]'(by decide), batch1[14]'(by decide),
  batch1[16]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide),
  batch2[27]'(by decide), batch5[55]'(by decide), batch6[32]'(by decide), batch6[40]'(by decide), batch7[12]'(by decide), batch7[17]'(by decide),
  batch7[38]'(by decide), batch7[45]'(by decide), batch7[46]'(by decide), batch8[9]'(by decide), batch8[33]'(by decide), batch11[39]'(by decide),
  batch11[55]'(by decide), batch11[63]'(by decide), batch12[63]'(by decide), batch13[11]'(by decide), batch13[21]'(by decide), batch13[22]'(by decide),
  batch13[29]'(by decide), batch13[43]'(by decide), batch14[9]'(by decide), batch14[51]'(by decide), batch16[48]'(by decide), batch16[54]'(by decide),
  batch17[23]'(by decide), batch17[34]'(by decide), batch26[43]'(by decide), batch36[11]'(by decide), batch41[40]'(by decide), batch51[6]'(by decide),
  batch51[12]'(by decide), batch51[13]'(by decide), batch53[51]'(by decide), batch55[41]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys170.contains
  exactCore := true

private def localIndex170 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632313879, 3, [4, 7, 8, 9], 30⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩,
  ⟨4435771146775, 3, [1, 7, 8, 9], 21⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩,
  ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433624449559, 2, [4, 5, 7, 8, 9], 21⟩, ⟨4433632576055, 3, [5, 7, 8, 9], 28⟩, ⟨4433632838167, 3, [0, 4, 5], 30⟩, ⟨4433649091127, 3, [1, 5, 8, 9], 21⟩, ⟨4433649353271, 3, [5, 7, 8, 9], 21⟩,
  ⟨4433665606199, 3, [4, 5, 8, 9], 15⟩, ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩, ⟨4433666130455, 3, [5, 6, 7, 8], 31⟩, ⟨4433682907703, 3, [5, 7, 8, 9], 21⟩, ⟨4433699684887, 3, [5, 6, 7, 8], 31⟩, ⟨4435771408919, 3, [0, 4, 8], 26⟩,
  ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩, ⟨4435838255639, 3, [0, 6, 7, 8], 26⟩, ⟨4437911028247, 3, [3, 4, 5, 7], 43⟩, ⟨4437918630455, 3, [2, 5, 8, 9], 31⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437919154711, 2, [3, 5, 6, 7, 8], 24⟩,
  ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩, ⟨4437952184855, 3, [3, 5, 6, 8], 27⟩, ⟨4438992372247, 3, [0, 5], 25⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4450803794455, 2, [4, 5, 7, 8, 9], 21⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩,
  ⟨4451877274135, 3, [4, 5, 8], 26⟩, ⟨4454024757783, 3, [2, 5, 7, 8], 35⟩, ⟨4433658003991, 3, [5, 6, 7, 8], 31⟩, ⟨4437985739319, 3, [2, 5, 6, 8], 31⟩, ⟨4450804056631, 3, [5, 7, 8, 9], 15⟩, ⟨4435763544599, 3, [0, 4, 5, 7], 41⟩,
  ⟨4435771408919, 3, [0, 4, 5], 30⟩, ⟨4435771671063, 2, [0, 4, 5, 8], 27⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound170 : checkSeedIndex localPlan170 localIndex170 = true :=
  index_of_summary_map localPlan170 (by decide +kernel)

private def localTags170 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628758270973492454477451076771945782788236050432039, 393468298808875166357032767152984098399812755080823705610, 394904997301695915688229072721638670950305476673621001264,
  395389884175807937732805043570190806323564649201988341760, 4214425582865943753947872057650424778259874019039772703, 396060350974914463363159380709342790294356500153495191599, 3927078284404075429324747538668223777602414632341475353,
  393186873605679371544218743067992841376557001202285150251, 3831295851576018959288342646390428755272139689110212641, 392324859478757990295822847187629819332264780232196292649, 3543948553069548463693038366298161445884849486502629385,
  392516422815429366267367351958019467470553868651714773030, 3448164658739854662753748154980857637091433211071434753, 393374017361177499121721615746846962765724545165931446309, 3160818821779622310059169228779544663966043700889456684,
  102683205178485989578599631695253869580341306917742968866, 3065036480163009219138560389978939458622412218310526001, 393468298808875166357032767152984098399812755080557494305, 2304764790058916343900398190072785546856457226792535088,
  3927078284404075429324747538668223777602414632341471257, 3454101369223011252961614725829837117516408191967821867, 393374017361177499142952917601395872938785744656112418853, 3448164658739854662754037892369962896336800498810163244,
  3160818821779622329244706041806138663873999675430600741, 2394945286954976545239395352570480808077688661344518178, 396443469013499968110785450627405776916486921025595834394, 3543948553069548463693038366298161444731910338169278486,
  392516422815429366267367351958019467470553868651714773030, 2969248200904687225003432269369312104200498547595546625, 394623629097799907476026158139613275822153068289569390624, 395485628608768296686467604311726844162373479217822765060,
  3448164658739854662753715032651046164477398528446566428, 6008325423743171807565950360919708241956408555212813
]

private theorem localCoverage170 :
    indexedCliqueCoverage localPlan170 localIndex170 4433623663159 35183560245815 localTags170 = true := by decide +kernel

theorem localCovered170 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623663159 x) (upper : packedSubset x 35183560245815)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan170 localIndex170 localIndexSound170
    localCoverage170 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows170 kept (equal rfl ▸ correct) noClique absent

private def localKeys171 : List Nat := [4433623671351]

private def localRows171 : List SemanticReceipt := [(ofCompact SevenBitmap.row86 SevenBitmap.bank86 SevenBitmap.checked86)]

private theorem alignedRows171 :
    localRows171.map SemanticReceipt.core = localKeys171.map (fun c => c % 2^36) := by rfl

private def localPlan171 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[51]'(by decide), batch0[59]'(by decide),
  batch0[62]'(by decide), batch1[23]'(by decide), batch1[47]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide),
  batch5[53]'(by decide), batch6[28]'(by decide), batch7[45]'(by decide), batch8[30]'(by decide), batch11[36]'(by decide), batch11[55]'(by decide),
  batch13[21]'(by decide), batch13[29]'(by decide), batch14[51]'(by decide), batch16[47]'(by decide), batch23[54]'(by decide), batch25[50]'(by decide),
  batch36[11]'(by decide), batch51[12]'(by decide), batch51[19]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys171.contains
  exactCore := true

private def localIndex171 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433648837143, 3, [4, 5, 6, 8], 27⟩, ⟨4433682391575, 3, [0, 3, 4, 9], 15⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩,
  ⟨4433624195607, 2, [4, 5, 6, 7, 8], 29⟩, ⟨4433632322071, 3, [0, 4, 5, 6], 24⟩, ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩, ⟨4433699168791, 3, [0, 4, 6, 8], 27⟩, ⟨4435771154967, 3, [0, 4, 6, 8], 24⟩, ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩,
  ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4433623933495, 3, [4, 7, 8, 9], 15⟩, ⟨4433649099287, 2, [0, 4, 5, 6, 8], 28⟩,
  ⟨4437985739319, 3, [2, 5, 6, 8], 31⟩, ⟨4435771408919, 3, [0, 4, 5], 30⟩, ⟨4435838263831, 3, [1, 4, 6, 8], 33⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound171 : checkSeedIndex localPlan171 localIndex171 = true :=
  index_of_summary_map localPlan171 (by decide +kernel)

private def localTags171 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628758248672747255946748707073713245802281000501287, 3065036480229908051821891460661149753642183968765775881, 393378442765208787783815768202099035887198269035950243873,
  2496329655536618218206574123946743315559091122870486064, 392606253990397082379418389884082905437090273689794973700, 393953127131241943323606180394322289105979869719607906304, 3543948553069548463693038366298161444731910338168750312,
  395006726607834798331291877914444947920141112890423181350, 2969248110029150540876911802919954228863399416298016769, 6003940383613974815732842240350074656305698622734368
]

private theorem localCoverage171 :
    indexedCliqueCoverage localPlan171 localIndex171 4433623671351 35183560254007 localTags171 = true := by decide +kernel

theorem localCovered171 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623671351 x) (upper : packedSubset x 35183560254007)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan171 localIndex171 localIndexSound171
    localCoverage171 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows171 kept (equal rfl ▸ correct) noClique absent

private def localKeys172 : List Nat := []

private def localRows172 : List SemanticReceipt := []

private theorem alignedRows172 :
    localRows172.map SemanticReceipt.core = localKeys172.map (fun c => c % 2^36) := by rfl

private def localPlan172 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group57_sharedEarTable
  accepted := localKeys172.contains
  exactCore := true

private def localIndex172 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound172 : checkSeedIndex localPlan172 localIndex172 = true :=
  index_of_summary_map localPlan172 (by decide +kernel)

private def localTags172 : Array Nat :=
  #[
  45
]

private theorem localCoverage172 :
    indexedCliqueCoverage localPlan172 localIndex172 4433623663119 35183560253999 localTags172 = true := by decide +kernel

theorem localCovered172 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623663119 x) (upper : packedSubset x 35183560253999)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan172 localIndex172 localIndexSound172
    localCoverage172 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows172 kept (equal rfl ▸ correct) noClique absent

private def localKeys173 : List Nat := [4433623663135, 4433623925279, 4433624187423, 4433640440351, 4433657217567, 4433690771999, 4433707549215, 4433724326431, 4433741103647, 4450803532319]

private def localRows173 : List SemanticReceipt := [(ofCompact SevenBitmap.row55 SevenBitmap.bank55 SevenBitmap.checked55), (ofCompact SevenBitmap.row143 SevenBitmap.bank143 SevenBitmap.checked143), (ofCompact SevenBitmap.row156 SevenBitmap.bank156 SevenBitmap.checked156), (ofCompact SevenBitmap.row276 SevenBitmap.bank276 SevenBitmap.checked276), (ofCompact SevenBitmap.row316 SevenBitmap.bank316 SevenBitmap.checked316), (ofCompact SevenBitmap.row355 SevenBitmap.bank355 SevenBitmap.checked355), (ofCompact SevenBitmap.row396 SevenBitmap.bank396 SevenBitmap.checked396), (ofCompact SevenBitmap.row419 SevenBitmap.bank419 SevenBitmap.checked419), (ofCompact SevenBitmap.row422 SevenBitmap.bank422 SevenBitmap.checked422), (ofCompact SevenBitmap.row1174 SevenBitmap.bank1174 SevenBitmap.checked1174)]

private theorem alignedRows173 :
    localRows173.map SemanticReceipt.core = localKeys173.map (fun c => c % 2^36) := by rfl

private def localPlan173 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[45]'(by decide), batch0[62]'(by decide), batch1[14]'(by decide),
  batch1[16]'(by decide), batch1[17]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide),
  batch2[21]'(by decide), batch2[34]'(by decide), batch2[35]'(by decide), batch2[37]'(by decide), batch2[38]'(by decide), batch5[55]'(by decide),
  batch6[40]'(by decide), batch6[59]'(by decide), batch7[36]'(by decide), batch7[45]'(by decide), batch7[46]'(by decide), batch7[48]'(by decide),
  batch8[8]'(by decide), batch8[33]'(by decide), batch11[39]'(by decide), batch11[55]'(by decide), batch11[63]'(by decide), batch12[63]'(by decide),
  batch13[10]'(by decide), batch13[21]'(by decide), batch13[22]'(by decide), batch13[29]'(by decide), batch13[43]'(by decide), batch14[9]'(by decide),
  batch14[50]'(by decide), batch16[48]'(by decide), batch16[53]'(by decide), batch16[62]'(by decide), batch17[23]'(by decide), batch17[34]'(by decide),
  batch26[38]'(by decide), batch26[43]'(by decide), batch36[10]'(by decide), batch41[39]'(by decide), batch51[6]'(by decide), batch51[12]'(by decide),
  batch51[13]'(by decide), batch53[51]'(by decide), batch53[56]'(by decide), batch55[41]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys173.contains
  exactCore := true

private def localIndex173 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632313879, 3, [4, 7, 8, 9], 30⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩,
  ⟨4435771146775, 3, [1, 7, 8, 9], 21⟩, ⟨4435779535383, 3, [0, 4, 8, 9], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩, ⟨22025801581079, 3, [0, 7, 8, 9], 15⟩, ⟨22025801843223, 3, [0, 7, 8, 9], 15⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨22025834873367, 2, [5, 7, 8, 9], 13⟩, ⟨4433624449559, 2, [4, 5, 7, 8, 9], 21⟩,
  ⟨4433632838167, 3, [0, 4, 5], 30⟩, ⟨4433640964631, 3, [5, 7, 8, 9], 28⟩, ⟨4433657479703, 3, [4, 5, 8, 9], 21⟩, ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩, ⟨4433666130455, 3, [5, 6, 7, 8], 31⟩, ⟨4433673994775, 3, [4, 5, 8, 9], 15⟩,
  ⟨4433682907679, 3, [5, 6, 7, 8], 21⟩, ⟨4433699684887, 3, [5, 6, 7, 8], 31⟩, ⟨4435771408919, 3, [0, 4, 8], 26⟩, ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩, ⟨4435838255639, 3, [0, 6, 7, 8], 26⟩, ⟨4437911028247, 3, [3, 4, 5, 7], 43⟩,
  ⟨4437918630431, 3, [2, 5, 8, 9], 31⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437919154711, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩, ⟨4437952184855, 3, [3, 5, 6, 8], 27⟩, ⟨4438992372247, 3, [0, 5], 25⟩,
  ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4450803794455, 2, [4, 5, 7, 8, 9], 21⟩, ⟨4450862252575, 3, [2, 6, 7, 8], 23⟩, ⟨4450862776855, 2, [3, 5, 6, 7], 22⟩, ⟨4451877274135, 3, [4, 5, 8], 26⟩, ⟨4454024757783, 3, [2, 5, 7, 8], 35⟩,
  ⟨4433657741855, 3, [5, 7, 8, 9], 21⟩, ⟨4433658003991, 3, [5, 6, 7, 8], 31⟩, ⟨4437985739295, 3, [2, 5, 6, 8], 31⟩, ⟨4450804056607, 3, [5, 7, 8, 9], 15⟩, ⟨4435763544599, 3, [0, 4, 5, 7], 41⟩, ⟨4435771408919, 3, [0, 4, 5], 30⟩,
  ⟨4435771671063, 2, [0, 4, 5, 8], 27⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨22025801843223, 3, [4, 5, 7, 9], 19⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound173 : checkSeedIndex localPlan173 localIndex173 = true :=
  index_of_summary_map localPlan173 (by decide +kernel)

private def localTags173 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628758293276279378124428862154388832082037586788391, 104592889355655116556484352535150817287680430549214695435, 395192340215608269849186839679806167330939196381488153654,
  395677231474314406867250110741402130317432815214104481792, 4214425582865943753947872057650424778259874019039772703, 396539260216006867859705902932664902063981323626964320303, 3927078284404075429324747538668223777602414632341475356,
  393282654577005790343064670459566687598669436469683945515, 3831295851576018959288342646390428755272139701995311140, 392324860940259629328142792768241732907340057174449258537, 3543948553069548463693038366298161445885693924317859850,
  392516424277064810111171232316759899759606014556280127526, 392324855003688354831329154750975410228669955438912671745, 3831295851576018959288342646390428755272139727765245961, 392324860940259629328142792768241732888893313100739706921,
  3448164658739854662753715037612553358677276665246388233, 393469807101625246673967838967771276190534727813587927077, 3256601254607680160322309729732869923433216813666734129, 103349243627586802103545952703295851546354670884452892708,
  2490341791984623557808140100542315329489114412637818892, 4214425582865943753947872057650424778259874019039772703, 3639730985921287927056146123601038453448604682069868591, 392420697448870230831815521969806952922923308390887718951,
  394617655849329800667601259104216871016716800416349687819, 3448164658739854662753715037630687320904638528638423051, 2969248110027846919238276476280705578122333933894500389, 394432062771021278380536546974493532976529768182603382816,
  3735513418747962489246745536482261419576510792636825619, 393378437009610842748258461600911654653813143142937460776, 3160818821779622329042206226667807081685792827558334464, 2400516531263384863474490198580001894455087509983723554,
  396826595822366436938220627912096231281331341504465010714, 392324869618704728140358336782869483639239799594787606532, 1399943148754278788095200225121121669808164
]

private theorem localCoverage173 :
    indexedCliqueCoverage localPlan173 localIndex173 4433623663135 35183560245791 localTags173 = true := by decide +kernel

theorem localCovered173 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623663135 x) (upper : packedSubset x 35183560245791)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan173 localIndex173 localIndexSound173
    localCoverage173 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows173 kept (equal rfl ▸ correct) noClique absent

private def localKeys174 : List Nat := [4433623671327]

private def localRows174 : List SemanticReceipt := [(ofCompact SevenBitmap.row85 SevenBitmap.bank85 SevenBitmap.checked85)]

private theorem alignedRows174 :
    localRows174.map SemanticReceipt.core = localKeys174.map (fun c => c % 2^36) := by rfl

private def localPlan174 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[51]'(by decide), batch0[59]'(by decide),
  batch0[62]'(by decide), batch1[23]'(by decide), batch1[47]'(by decide), batch1[54]'(by decide), batch2[21]'(by decide), batch2[32]'(by decide),
  batch5[53]'(by decide), batch6[28]'(by decide), batch7[45]'(by decide), batch8[30]'(by decide), batch11[36]'(by decide), batch11[55]'(by decide),
  batch13[21]'(by decide), batch13[29]'(by decide), batch14[50]'(by decide), batch16[47]'(by decide), batch23[53]'(by decide), batch25[50]'(by decide),
  batch36[10]'(by decide), batch51[12]'(by decide), batch51[19]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys174.contains
  exactCore := true

private def localIndex174 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433648837143, 3, [4, 5, 6, 8], 27⟩, ⟨4433682391575, 3, [0, 3, 4, 9], 15⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩, ⟨22025801327127, 2, [4, 5, 6, 7, 9], 13⟩,
  ⟨4433624195607, 2, [4, 5, 6, 7, 8], 29⟩, ⟨4433632322071, 3, [0, 4, 5, 6], 24⟩, ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩, ⟨4433699168791, 3, [0, 4, 6, 8], 27⟩, ⟨4435771154967, 3, [0, 4, 6, 8], 24⟩, ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩,
  ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4433623933471, 3, [4, 7, 8, 9], 15⟩, ⟨4433649099287, 2, [0, 4, 5, 6, 8], 28⟩,
  ⟨4437985739295, 3, [2, 5, 6, 8], 31⟩, ⟨4435771408919, 3, [0, 4, 5], 30⟩, ⟨4435838263831, 3, [1, 4, 6, 8], 33⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound174 : checkSeedIndex localPlan174 localIndex174 = true :=
  index_of_summary_map localPlan174 (by decide +kernel)

private def localTags174 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628758248674788981302055489063459264629849585090599, 3065036480229908051821891460661149753642183968765775881, 393378442765208787783815768202099035887198269035950243873,
  2496329655536618218206574123946743315559091122870879286, 392606253990397082379418389884082905437090273689794973700, 2975224281456540105914321286298053484503006562237288448, 2490341791983227038864949345234896108181042815179558927,
  4214425582865943753947872057650424778259874019039772703, 394048931577694488502041492567496581348596967131556024342, 394240475982103288428795234789118856196712840595872550937, 75780381534571344760850
]

private theorem localCoverage174 :
    indexedCliqueCoverage localPlan174 localIndex174 4433623671327 35183560253983 localTags174 = true := by decide +kernel

theorem localCovered174 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623671327 x) (upper : packedSubset x 35183560253983)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan174 localIndex174 localIndexSound174
    localCoverage174 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows174 kept (equal rfl ▸ correct) noClique absent

private def localKeys175 : List Nat := []

private def localRows175 : List SemanticReceipt := []

private theorem alignedRows175 :
    localRows175.map SemanticReceipt.core = localKeys175.map (fun c => c % 2^36) := by rfl

private def localPlan175 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group57_sharedEarTable
  accepted := localKeys175.contains
  exactCore := true

private def localIndex175 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound175 : checkSeedIndex localPlan175 localIndex175 = true :=
  index_of_summary_map localPlan175 (by decide +kernel)

private def localTags175 : Array Nat :=
  #[
  63
]

private theorem localCoverage175 :
    indexedCliqueCoverage localPlan175 localIndex175 4433623663167 35183560254015 localTags175 = true := by decide +kernel

theorem localCovered175 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623663167 x) (upper : packedSubset x 35183560254015)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan175 localIndex175 localIndexSound175
    localCoverage175 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows175 kept (equal rfl ▸ correct) noClique absent

private def localKeys176 : List Nat := [4433623663383, 4433623663415, 4433624187671, 4433624187703, 4433640440599, 4433640440631]

private def localRows176 : List SemanticReceipt := [(ofOriginal (liftPart11_3[5]'(by decide))), (ofCompact SevenBitmap.row60 SevenBitmap.bank60 SevenBitmap.checked60), (ofCompact SevenBitmap.row159 SevenBitmap.bank159 SevenBitmap.checked159), (ofCompact SevenBitmap.row161 SevenBitmap.bank161 SevenBitmap.checked161), (ofCompact SevenBitmap.row278 SevenBitmap.bank278 SevenBitmap.checked278), (ofCompact SevenBitmap.row280 SevenBitmap.bank280 SevenBitmap.checked280)]

private theorem alignedRows176 :
    localRows176.map SemanticReceipt.core = localKeys176.map (fun c => c % 2^36) := by rfl

private def localPlan176 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[47]'(by decide), batch0[58]'(by decide), batch0[62]'(by decide),
  batch1[14]'(by decide), batch1[23]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide),
  batch1[61]'(by decide), batch1[62]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide), batch2[27]'(by decide), batch2[29]'(by decide),
  batch3[63]'(by decide), batch4[21]'(by decide), batch5[38]'(by decide), batch5[48]'(by decide), batch6[4]'(by decide), batch6[25]'(by decide),
  batch6[34]'(by decide), batch7[14]'(by decide), batch7[39]'(by decide), batch8[11]'(by decide), batch8[29]'(by decide), batch11[2]'(by decide),
  batch11[33]'(by decide), batch11[55]'(by decide), batch11[58]'(by decide), batch12[55]'(by decide), batch13[14]'(by decide), batch14[51]'(by decide),
  batch14[54]'(by decide), batch16[10]'(by decide), batch16[25]'(by decide), batch16[43]'(by decide), batch16[54]'(by decide), batch16[56]'(by decide),
  batch23[52]'(by decide), batch24[13]'(by decide), batch25[30]'(by decide), batch25[52]'(by decide), batch26[40]'(by decide), batch27[37]'(by decide),
  batch41[24]'(by decide), batch41[41]'(by decide), batch51[0]'(by decide), batch51[12]'(by decide), batch51[13]'(by decide), batch51[16]'(by decide),
  batch53[51]'(by decide), batch55[41]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys176.contains
  exactCore := true

private def localIndex176 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648829207, 3, [0, 3, 8, 9], 19⟩, ⟨4433682383639, 3, [0, 3, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩,
  ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433623671575, 3, [0, 4, 8, 9], 28⟩, ⟨4433623925527, 3, [4, 7, 8, 9], 21⟩, ⟨4433632060183, 3, [1, 3, 4, 8], 29⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩,
  ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433649091351, 3, [0, 5, 8, 9], 23⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682907927, 3, [3, 5, 6, 8], 25⟩, ⟨4433699160855, 3, [3, 4, 8, 9], 27⟩, ⟨4435762766615, 3, [0, 4, 8], 26⟩,
  ⟨4435771147031, 3, [0, 7, 8], 26⟩, ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩, ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450803532567, 3, [0, 3, 7, 8], 21⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩,
  ⟨4433623925559, 3, [4, 7, 8, 9], 25⟩, ⟨4433624449815, 3, [4, 5, 7, 8], 31⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433649353527, 3, [3, 5, 8, 9], 25⟩, ⟨4433657742103, 3, [3, 5, 8, 9], 25⟩, ⟨4433690780439, 3, [0, 3, 4, 8], 31⟩,
  ⟨4450803532599, 3, [1, 3, 7, 8], 27⟩, ⟨4450804056855, 3, [3, 5, 7, 8], 29⟩, ⟨4435762766615, 3, [0, 3, 4, 8], 33⟩, ⟨4435771408919, 3, [0, 4, 5], 30⟩, ⟨4435771671063, 2, [0, 4, 5, 8], 27⟩, ⟨4435779535639, 3, [0, 6, 7, 8], 29⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound176 : checkSeedIndex localPlan176 localIndex176 = true :=
  index_of_summary_map localPlan176 (by decide +kernel)

private def localTags176 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683212395297045510690178397052266946895518952583331874, 395198323694701338956584514196724231572984496641484457009, 396251864687478051496541091204789399751185472090154205215,
  392606256913467260297677303675873216762831580660655853604, 3448164658739854662754039873080070917001706327677669377, 395294104666005460412853403214130032533977738469653741605, 3927078284404075429324747538668223777602414632341471257,
  393186873605746273779814335254330098588433704035862446123, 395772972984182296685371885606463946434950215863004958756, 3543948553069548463693038366298161444731927960420880418, 392516428661435915591004986257051472473828599757091045414,
  395389885637107485428244501107251637399032587300459253761, 395294104665381039547294548375786871711668631182069661722, 394330311473871207345071530289627003267510386494988091680, 3448164658739854662753715037578703473774758188242309120,
  2298771080232764438370599071573942246497825435450085401, 392995364277732199129600103730483969678081486000444014617, 2490341791983227017628437842861069687272561476675506205, 4214425582865943753947872057650424778259874019039772703,
  395581449041687057444314324068426483327554874906713784367, 392420704756199657625679955940738196328742294397395079198, 3448164658739854662753715037611344544691892437928382475, 395294104665983159667654872432532171787176414921059860517,
  397497037775230120827964280994665120897866792918327492639, 3160818821779622307883596924282823825760622658640875575, 102683210933795408179787260193367434230612499296650788898, 3065036480809732191035800817782561329995787131918615601,
  2394559450567323698253345663996651400784906492426977313, 4118641688536249953008549040915959535464155373025296410, 393091162786230841324744594247261155902685182527634604076, 3065036388863759056924115387299736467174534913058934818,
  1825859847948065323273149637144505072155249253699158049, 395677234396425665991862253717265689370426101125032247320, 393282654577316618868050215963334513132654451083921526817, 2969248110027757063383897413393797676804897986452721699,
  396539276292792499011745463939620516989344998586499268640, 75891063406474384769049
]

private theorem localCoverage176 :
    indexedCliqueCoverage localPlan176 localIndex176 4433623663367 35183560254263 localTags176 = true := by decide +kernel

theorem localCovered176 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623663367 x) (upper : packedSubset x 35183560254263)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan176 localIndex176 localIndexSound176
    localCoverage176 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows176 kept (equal rfl ▸ correct) noClique absent

private def localKeys177 : List Nat := [4433623663391, 4433624187679, 4433640440607]

private def localRows177 : List SemanticReceipt := [(ofCompact SevenBitmap.row59 SevenBitmap.bank59 SevenBitmap.checked59), (ofCompact SevenBitmap.row160 SevenBitmap.bank160 SevenBitmap.checked160), (ofCompact SevenBitmap.row279 SevenBitmap.bank279 SevenBitmap.checked279)]

private theorem alignedRows177 :
    localRows177.map SemanticReceipt.core = localKeys177.map (fun c => c % 2^36) := by rfl

private def localPlan177 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[47]'(by decide), batch0[58]'(by decide), batch0[62]'(by decide),
  batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[13]'(by decide), batch2[29]'(by decide),
  batch3[63]'(by decide), batch4[21]'(by decide), batch5[38]'(by decide), batch6[4]'(by decide), batch6[25]'(by decide), batch6[34]'(by decide),
  batch7[14]'(by decide), batch7[39]'(by decide), batch8[11]'(by decide), batch8[29]'(by decide), batch11[33]'(by decide), batch11[55]'(by decide),
  batch11[58]'(by decide), batch12[55]'(by decide), batch13[14]'(by decide), batch14[50]'(by decide), batch16[10]'(by decide), batch16[25]'(by decide),
  batch16[56]'(by decide), batch23[51]'(by decide), batch24[13]'(by decide), batch25[30]'(by decide), batch26[40]'(by decide), batch27[37]'(by decide),
  batch41[23]'(by decide), batch41[41]'(by decide), batch51[0]'(by decide), batch51[12]'(by decide), batch51[13]'(by decide), batch51[16]'(by decide),
  batch53[51]'(by decide), batch55[41]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys177.contains
  exactCore := true

private def localIndex177 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648829207, 3, [0, 3, 8, 9], 19⟩, ⟨4433682383639, 3, [0, 3, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩,
  ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433623671575, 3, [0, 4, 8, 9], 28⟩, ⟨4433632060183, 3, [1, 3, 4, 8], 29⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩,
  ⟨4433649091351, 3, [0, 5, 8, 9], 23⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682907927, 3, [3, 5, 6, 8], 25⟩, ⟨4433699160855, 3, [3, 4, 8, 9], 27⟩, ⟨4435771147031, 3, [0, 7, 8], 26⟩, ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩,
  ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩,
  ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩, ⟨4433623925535, 3, [4, 7, 8, 9], 25⟩, ⟨4433624449815, 3, [4, 5, 7, 8], 31⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433657742103, 3, [3, 5, 8, 9], 25⟩, ⟨4433690780439, 3, [0, 3, 4, 8], 31⟩,
  ⟨4450803532575, 3, [5, 7, 8], 23⟩, ⟨4450804056855, 3, [3, 5, 7, 8], 29⟩, ⟨4435762766615, 3, [0, 3, 4, 8], 33⟩, ⟨4435771408919, 3, [0, 4, 5], 30⟩, ⟨4435771671063, 2, [0, 4, 5, 8], 27⟩, ⟨4435779535639, 3, [0, 6, 7, 8], 29⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound177 : checkSeedIndex localPlan177 localIndex177 = true :=
  index_of_summary_map localPlan177 (by decide +kernel)

private def localTags177 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 103257889454111929847157049310124636593054428187806924834, 3065036480118406367580879897179355583762211155382764599, 395198274003043549925823234236480293594514021177249366049,
  3735513418747962489246745536482261419576528380796473371, 3160818821781015104884244237886885438114629563512918019, 392324858018192983582688528760326106687294337926325076002, 3543948553069548463693038366298161445884567990050689032,
  396347660206226257595240494289831867975572701064557166630, 3448164658739854662754040744580187001330961734947115009, 3065036388862362857053068747146380307750943098952224789, 393372517837571048303385370463787204075836583885421019169,
  2975254973124727845611413524400013154763443550807327798, 3448164658739854662753715037601672990552859954364088352, 2490341791983227038890915266311925007018560077009260578, 392803806719361275260302656693799518867711699544784764959,
  394527843741857072618196456808471923994341736103431569434, 3256601254607680139049144342970379946981252756728188933, 394144705150235781778240099383835948219777798139603189796, 270852165645
]

private theorem localCoverage177 :
    indexedCliqueCoverage localPlan177 localIndex177 4433623663375 35183560254271 localTags177 = true := by decide +kernel

theorem localCovered177 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623663375 x) (upper : packedSubset x 35183560254271)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan177 localIndex177 localIndexSound177
    localCoverage177 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows177 kept (equal rfl ▸ correct) noClique absent

private def localKeys178 : List Nat := [4433623663255, 4433623663287, 4433623671447, 4433624187543, 4433657217687, 4433690772119, 4433724326551, 4450803532439, 4450804056727]

private def localRows178 : List SemanticReceipt := [(ofCompact SevenBitmap.row57 SevenBitmap.bank57 SevenBitmap.checked57), (ofCompact SevenBitmap.row58 SevenBitmap.bank58 SevenBitmap.checked58), (ofCompact SevenBitmap.row87 SevenBitmap.bank87 SevenBitmap.checked87), (ofCompact SevenBitmap.row158 SevenBitmap.bank158 SevenBitmap.checked158), (ofCompact SevenBitmap.row318 SevenBitmap.bank318 SevenBitmap.checked318), (ofCompact SevenBitmap.row357 SevenBitmap.bank357 SevenBitmap.checked357), (ofCompact SevenBitmap.row421 SevenBitmap.bank421 SevenBitmap.checked421), (ofCompact SevenBitmap.row1176 SevenBitmap.bank1176 SevenBitmap.checked1176), (ofCompact SevenBitmap.row1179 SevenBitmap.bank1179 SevenBitmap.checked1179)]

private theorem alignedRows178 :
    localRows178.map SemanticReceipt.core = localKeys178.map (fun c => c % 2^36) := by rfl

private def localPlan178 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[42]'(by decide), batch0[63]'(by decide), batch1[14]'(by decide),
  batch1[23]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch1[59]'(by decide),
  batch1[61]'(by decide), batch1[62]'(by decide), batch2[10]'(by decide), batch2[12]'(by decide), batch2[27]'(by decide), batch2[28]'(by decide),
  batch3[55]'(by decide), batch3[62]'(by decide), batch4[20]'(by decide), batch5[47]'(by decide), batch5[59]'(by decide), batch6[3]'(by decide),
  batch6[33]'(by decide), batch6[60]'(by decide), batch7[18]'(by decide), batch7[49]'(by decide), batch7[53]'(by decide), batch8[28]'(by decide),
  batch10[52]'(by decide), batch11[32]'(by decide), batch11[49]'(by decide), batch11[55]'(by decide), batch11[57]'(by decide), batch13[13]'(by decide),
  batch13[22]'(by decide), batch13[24]'(by decide), batch13[43]'(by decide), batch14[51]'(by decide), batch14[53]'(by decide), batch15[59]'(by decide),
  batch16[9]'(by decide), batch16[55]'(by decide), batch17[34]'(by decide), batch23[6]'(by decide), batch23[61]'(by decide), batch25[51]'(by decide),
  batch26[28]'(by decide), batch27[12]'(by decide), batch34[31]'(by decide), batch34[37]'(by decide), batch35[62]'(by decide), batch36[12]'(by decide),
  batch53[51]'(by decide), batch55[41]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys178.contains
  exactCore := true

private def localIndex178 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632051863, 2, [3, 4, 5, 8, 9], 20⟩, ⟨4433682907671, 3, [5, 6, 7, 8], 17⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩,
  ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩,
  ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩,
  ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615544983, 2, [3, 4, 5, 6, 7], 30⟩, ⟨4433615807127, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632060055, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩, ⟨4433648829111, 3, [3, 5, 8, 9], 19⟩, ⟨4433649353367, 3, [5, 7, 8, 9], 17⟩, ⟨4433682383543, 3, [0, 3, 8, 9], 19⟩, ⟨4433682391703, 3, [0, 3, 4, 9], 19⟩, ⟨4433699160727, 2, [3, 4, 5, 6, 8], 26⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435771146903, 3, [0, 5], 25⟩, ⟨4435796312727, 3, [0, 5, 6], 26⟩, ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩, ⟨4437918630551, 2, [0, 3, 5, 8, 9], 21⟩,
  ⟨4437919154711, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437927019159, 3, [3, 4, 5, 8], 43⟩, ⟨4437952184855, 3, [3, 5, 6, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩,
  ⟨4450795152023, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4454024757783, 3, [2, 5, 7, 8], 35⟩, ⟨4433623671479, 3, [0, 3, 4, 8], 31⟩, ⟨4433624187575, 3, [3, 5, 8, 9], 15⟩, ⟨4433649353399, 3, [3, 5, 8, 9], 25⟩,
  ⟨4433648837271, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433682907831, 3, [3, 5, 6, 8], 25⟩, ⟨4435762766471, 3, [0, 6, 7], 33⟩, ⟨4435779535495, 3, [0, 5, 8], 33⟩, ⟨4437918630583, 3, [3, 5, 6, 8], 31⟩, ⟨4437985739415, 2, [0, 3, 5, 6, 8], 25⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound178 : checkSeedIndex localPlan178 localIndex178 = true :=
  index_of_summary_map localPlan178 (by decide +kernel)

private def localTags178 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683212395297045510690178397052266946895518952583331874, 3927078284404075429324747543578955646950096028358870065, 396156083716173933442883632619433822631695011085093175339,
  3256601254607680160343079471773818074343756462909685793, 102774549030796871286641124592288560741344822501050744868, 3065036388863759737587505404809443338707228692343558159, 393947203665395756625269750598968570019693611056239869985,
  2975243281379249710225526372493398328176064963424617520, 4501769958324537076477600872235381652551101162167795744, 395485672454709448484271624978890831456781527638697054225, 395868799262215568451788020103430502362906879556998266905,
  396156095407897123061999381136105104430206677584046788659, 3543948553069548463693038366298161444731927973305847845, 392516428661435915591004986257051472473828599757091045414, 4501769958324537076477600872235381652551118608592015361,
  2975203820790429056084835593975342365252513014087684113, 393757141313919243869039315445317188379072466781152018464, 3160818821779622329197975924676462962641540965835280438, 392420704756445317696036529732840032246574994486607478818,
  2298771080232756952163417010805031896937046950654513165, 3927078284404075429324747538668223777602414632341471257, 396347645658737568059781364751544539843102056752354164779, 395000782657594150055256421326506847873955300738142179368,
  394144712549043224379769374249365122484538817970087989302, 3543948553069548463693038366298161444731910337900707853, 392516427199934278260096875756508104929917049604829282342, 3448164658739854662754039873101831637103727598228869121,
  395198350001797727099807500372092614079740439169444741157, 392420704756667973274849099026710446412467909989020663834, 3543948553069548463693038371254833103980450005504757770, 395964578772040349919767701318958603562081943780726341670,
  3639730985919905678927973802494165374348972149926400030, 392420704756423016935001816233975881635697012273658200103, 395772970062270366443110206753605084691397353708873322506, 395772970061379719223771314377551196535519049916079542302,
  325949666745835708438319923728414
]

private theorem localCoverage178 :
    indexedCliqueCoverage localPlan178 localIndex178 4433623663239 35183560254135 localTags178 = true := by decide +kernel

theorem localCovered178 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623663239 x) (upper : packedSubset x 35183560254135)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan178 localIndex178 localIndexSound178
    localCoverage178 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows178 kept (equal rfl ▸ correct) noClique absent

private def localKeys179 : List Nat := []

private def localRows179 : List SemanticReceipt := []

private theorem alignedRows179 :
    localRows179.map SemanticReceipt.core = localKeys179.map (fun c => c % 2^36) := by rfl

private def localPlan179 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[0]'(by decide), batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide),
  batch0[41]'(by decide), batch0[57]'(by decide), batch1[4]'(by decide), batch1[36]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide),
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch5[51]'(by decide), batch7[33]'(by decide),
  batch8[10]'(by decide), batch8[35]'(by decide), batch13[12]'(by decide), batch14[41]'(by decide), batch14[50]'(by decide), batch14[52]'(by decide),
  batch26[39]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys179.contains
  exactCore := true

private def localIndex179 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615274639, 3, [3, 4, 5, 9], 15⟩, ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682383503, 3, [3, 4, 5, 6], 23⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088519, 3, [3, 5, 9], 19⟩, ⟨5533126902415, 2, [1, 3, 5, 8, 9], 16⟩, ⟨4433624187535, 3, [3, 5, 8, 9], 23⟩, ⟨4433657217679, 3, [3, 5, 6, 8], 23⟩,
  ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4433715937935, 3, [3, 5, 6, 8], 27⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4433657741967, 3, [3, 5, 6, 8], 29⟩
]

private theorem localIndexSound179 : checkSeedIndex localPlan179 localIndex179 = true :=
  index_of_summary_map localPlan179 (by decide +kernel)

private def localTags179 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 393474235519202218735970584080516918269031082763252727844, 393091121864697911816797800492997381785372992322612629515, 2394559450121304370476962322238494053072925756206546970,
  393091121864653311368401580662109616245782554863755788314, 2969248110027757063383897408405769394586800503758786578, 103257873377504715205568148765175596050779249186537799712, 3065036479806193893086478400214008305669960979541066807,
  3256601254607680139049467519592275717878731211712626721, 2490341791984616411748625987567285523881843333479927825, 394048914039652546931942841928970363547688844010618617887, 2969248110027757063383897408405693855169537183872061464,
  103257873377504715205568148765175596050779249186537799712, 3065036479806193893081286103343384219842187919476327479, 3256601254607680139049467519592275699431987138003075105, 2490341791984616411748625987567285523881843329184960529,
  394048914039652542848554438085427176844550178893960577055, 1163298941662145155096
]

private theorem localCoverage179 :
    indexedCliqueCoverage localPlan179 localIndex179 4433623663247 35183560254143 localTags179 = true := by decide +kernel

theorem localCovered179 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623663247 x) (upper : packedSubset x 35183560254143)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan179 localIndex179 localIndexSound179
    localCoverage179 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows179 kept (equal rfl ▸ correct) noClique absent

private def localKeys180 : List Nat := [4433623663511, 4433624187799]

private def localRows180 : List SemanticReceipt := [(ofCompact SevenBitmap.row61 SevenBitmap.bank61 SevenBitmap.checked61), (ofCompact SevenBitmap.row162 SevenBitmap.bank162 SevenBitmap.checked162)]

private theorem alignedRows180 :
    localRows180.map SemanticReceipt.core = localKeys180.map (fun c => c % 2^36) := by rfl

private def localPlan180 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[0]'(by decide), batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide),
  batch0[41]'(by decide), batch0[46]'(by decide), batch0[47]'(by decide), batch0[57]'(by decide), batch0[58]'(by decide), batch1[4]'(by decide),
  batch1[36]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch1[54]'(by decide), batch1[62]'(by decide),
  batch2[6]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[12]'(by decide), batch2[13]'(by decide), batch2[28]'(by decide),
  batch3[62]'(by decide), batch5[47]'(by decide), batch5[51]'(by decide), batch5[61]'(by decide), batch7[33]'(by decide), batch8[10]'(by decide),
  batch8[11]'(by decide), batch8[35]'(by decide), batch10[55]'(by decide), batch13[12]'(by decide), batch13[14]'(by decide), batch13[31]'(by decide),
  batch14[41]'(by decide), batch14[50]'(by decide), batch14[52]'(by decide), batch14[53]'(by decide), batch15[63]'(by decide), batch16[55]'(by decide),
  batch18[52]'(by decide), batch23[7]'(by decide), batch25[53]'(by decide), batch26[39]'(by decide), batch41[41]'(by decide), batch53[51]'(by decide),
  batch53[53]'(by decide), batch55[41]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys180.contains
  exactCore := true

private def localIndex180 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615274639, 3, [3, 4, 5, 9], 15⟩, ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4433648829207, 3, [0, 3, 8, 9], 19⟩, ⟨4433682383503, 3, [3, 4, 5, 6], 23⟩, ⟨4433682383639, 3, [0, 3, 8, 9], 19⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩,
  ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088519, 3, [3, 5, 9], 19⟩, ⟨5533126902415, 2, [1, 3, 5, 8, 9], 16⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩,
  ⟨4433615544983, 2, [3, 4, 5, 6, 7], 30⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433624187535, 3, [3, 5, 8, 9], 23⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433657217679, 3, [3, 5, 6, 8], 23⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩,
  ⟨4433682907927, 3, [3, 5, 6, 8], 25⟩, ⟨4433715937935, 3, [3, 5, 6, 8], 27⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437943796367, 3, [1, 3, 5, 8], 39⟩,
  ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795144087, 3, [0, 3, 7, 8], 23⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩,
  ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨4433623671703, 3, [0, 3, 4, 8], 31⟩, ⟨4433649353623, 3, [3, 5, 8, 9], 25⟩, ⟨4433657741967, 3, [3, 5, 6, 8], 29⟩, ⟨4450804056855, 3, [3, 5, 7, 8], 29⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound180 : checkSeedIndex localPlan180 localIndex180 = true :=
  index_of_summary_map localPlan180 (by decide +kernel)

private def localTags180 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394521889493220464947154130734149935963550638227058720801, 2975243281290046389309998240836369884185131156537148464, 392420650680595871431831028468548789807485210548972355616,
  3639730985919905678927973802494165375503881614507053097, 3065036480341416541887427315386472164606342009673220135, 393953192990517679905947078517033568453338485921897644065, 3160818821779622307883271851123565263112697289406025729,
  102683221164306869496107687619161263244593636888178589730, 3065036480341416541747237835507232275094821602191541297, 396533273813865922578961654141155648407109012229912920097, 7476937240769802027718576710661546381825970035380588545,
  3256601254607680139049144342970379946981235082668605444, 394144712481247915670322436892791465693180135234750185508, 393180936895196214954011166709906778516094603068259176466, 395964540773420111226940925560210153384937726708466192397,
  3160818821779622307883271851098177433518302477360500769, 392803758490253258924948243547989536359818101052739420194, 3448164658739854662753715032651046163324459491512881156, 394236054872058200290651496518938643258002296616849375269,
  3256601254607680160239232979998730606807156571713441840, 3256601254607680139049467757292479573028739736815599652, 393378486701311846613346211726507436383800867819643928612, 393570019413775833737734709709339222567100890363268173830,
  1245160025896172185192174161805294582653980231187107876, 3639730985919905678927973802494165374348972149657763858, 392516475497349480185245325097551678013494853827658514471, 393180939818221790701302770024197973356237910565044949008,
  392989377875613554594007976640870558032608771094359117825, 2304738482605730909559623365501014656397212161959333889, 395485634455064755038311166507860052101271695065211338777, 26563313361872846504224286986668506681355
]

private theorem localCoverage180 :
    indexedCliqueCoverage localPlan180 localIndex180 4433623663495 35183560254399 localTags180 = true := by decide +kernel

theorem localCovered180 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623663495 x) (upper : packedSubset x 35183560254399)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan180 localIndex180 localIndexSound180
    localCoverage180 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows180 kept (equal rfl ▸ correct) noClique absent

private def localKeys181 : List Nat := []

private def localRows181 : List SemanticReceipt := []

private theorem alignedRows181 :
    localRows181.map SemanticReceipt.core = localKeys181.map (fun c => c % 2^36) := by rfl

private def localPlan181 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[4]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide),
  batch1[55]'(by decide), batch1[62]'(by decide), batch2[10]'(by decide), batch2[12]'(by decide), batch2[27]'(by decide), batch2[55]'(by decide),
  batch3[55]'(by decide), batch3[56]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch6[61]'(by decide), batch7[50]'(by decide),
  batch10[52]'(by decide), batch10[53]'(by decide), batch13[22]'(by decide), batch13[43]'(by decide), batch14[51]'(by decide), batch14[53]'(by decide),
  batch15[59]'(by decide), batch15[60]'(by decide), batch23[62]'(by decide), batch26[24]'(by decide), batch27[13]'(by decide), batch27[45]'(by decide),
  batch35[62]'(by decide), batch35[63]'(by decide), batch46[29]'(by decide), batch53[51]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys181.contains
  exactCore := true

private def localIndex181 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615274583, 3, [3, 4, 5, 9], 15⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433682383447, 3, [3, 4, 5, 6], 23⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437919154711, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437952184855, 3, [3, 5, 6, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433624187479, 3, [3, 5, 8, 9], 23⟩, ⟨4433657217623, 3, [3, 5, 6, 8], 23⟩, ⟨4433682907735, 3, [3, 5, 6, 8], 33⟩, ⟨4433715937879, 3, [3, 5, 6, 8], 27⟩,
  ⟨4437918630583, 3, [3, 5, 6, 8], 31⟩, ⟨4437918630487, 3, [3, 6, 7, 8], 27⟩, ⟨4433657741911, 3, [3, 5, 6, 8], 29⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound181 : checkSeedIndex localPlan181 localIndex181 = true :=
  index_of_summary_map localPlan181 (by decide +kernel)

private def localTags181 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377401466887, 4118641688536249953008549040915959535464155373025296410, 394144728625561227193030493570580814065674283833927667715, 3065036388863754633237769712944202085461265149138567199,
  2304751636298870786312606219134576964005835192053923873, 394240470136365730295771664475581729315214485187280371737, 2490341791983227017628437842852607095852824253817425939, 4214425582865943753947872057650424778259874019039772703,
  395198306156414082043196104224084025933012310503413387267, 394048946192733170722999281920991190264242117914629443602, 394048933039218428279508046510768727499313062214096584730, 3160818821779622307883271851107848969202164135077347359,
  395006758737522977930114704594970757963951553877043839010, 5625290208779343693186260013070
]

private theorem localCoverage181 :
    indexedCliqueCoverage localPlan181 localIndex181 4433623663175 35183560254463 localTags181 = true := by decide +kernel

theorem localCovered181 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623663175 x) (upper : packedSubset x 35183560254463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan181 localIndex181 localIndexSound181
    localCoverage181 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows181 kept (equal rfl ▸ correct) noClique absent

private def localKeys182 : List Nat := []

private def localRows182 : List SemanticReceipt := []

private theorem alignedRows182 :
    localRows182.map SemanticReceipt.core = localKeys182.map (fun c => c % 2^36) := by rfl

private def localPlan182 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group57_sharedEarTable
  accepted := localKeys182.contains
  exactCore := true

private def localIndex182 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound182 : checkSeedIndex localPlan182 localIndex182 = true :=
  index_of_summary_map localPlan182 (by decide +kernel)

private def localTags182 : Array Nat :=
  #[
  46
]

private theorem localCoverage182 :
    indexedCliqueCoverage localPlan182 localIndex182 4433623667207 35183560258087 localTags182 = true := by decide +kernel

theorem localCovered182 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623667207 x) (upper : packedSubset x 35183560258087)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan182 localIndex182 localIndexSound182
    localCoverage182 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows182 kept (equal rfl ▸ correct) noClique absent

private def localKeys183 : List Nat := [4433623667223, 4433640444439, 4433690776087, 4433707553303]

private def localRows183 : List SemanticReceipt := [(ofCompact SevenBitmap.row73 SevenBitmap.bank73 SevenBitmap.checked73), (ofCompact SevenBitmap.row289 SevenBitmap.bank289 SevenBitmap.checked289), (ofCompact SevenBitmap.row367 SevenBitmap.bank367 SevenBitmap.checked367), (ofCompact SevenBitmap.row406 SevenBitmap.bank406 SevenBitmap.checked406)]

private theorem alignedRows183 :
    localRows183.map SemanticReceipt.core = localKeys183.map (fun c => c % 2^36) := by rfl

private def localPlan183 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[28]'(by decide), batch0[50]'(by decide),
  batch0[62]'(by decide), batch1[14]'(by decide), batch1[23]'(by decide), batch1[36]'(by decide), batch1[38]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[58]'(by decide), batch2[16]'(by decide), batch2[37]'(by decide), batch2[38]'(by decide), batch4[23]'(by decide),
  batch4[35]'(by decide), batch5[39]'(by decide), batch6[27]'(by decide), batch6[36]'(by decide), batch7[20]'(by decide), batch7[41]'(by decide),
  batch7[45]'(by decide), batch8[13]'(by decide), batch11[21]'(by decide), batch11[35]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide),
  batch11[60]'(by decide), batch12[61]'(by decide), batch13[17]'(by decide), batch15[0]'(by decide), batch16[29]'(by decide), batch16[46]'(by decide),
  batch16[47]'(by decide), batch17[0]'(by decide), batch17[44]'(by decide), batch24[53]'(by decide), batch25[12]'(by decide), batch25[33]'(by decide),
  batch27[38]'(by decide), batch27[56]'(by decide), batch37[58]'(by decide), batch41[38]'(by decide), batch47[7]'(by decide), batch51[3]'(by decide),
  batch53[51]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys183.contains
  exactCore := true

private def localIndex183 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433648833047, 3, [4, 5, 8, 9], 15⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442213597719, 3, [4, 7, 8, 9], 19⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨22025834873367, 2, [5, 7, 8, 9], 13⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩,
  ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433623675415, 3, [0, 4, 8, 9], 16⟩, ⟨4433632317975, 3, [0, 4, 8], 28⟩, ⟨4433632580119, 3, [5, 6, 7, 8], 31⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665610263, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩, ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4435763024407, 3, [4, 7, 8], 26⟩, ⟨4435771150871, 3, [1, 4, 8], 26⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩,
  ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩, ⟨4437910770199, 3, [3, 5, 7, 8], 39⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4442230374935, 3, [4, 6, 7, 8], 39⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩, ⟨4450803536407, 2, [4, 5, 7, 8, 9], 21⟩,
  ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450870641175, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4459393466903, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4433632326167, 3, [0, 4, 8], 30⟩, ⟨4433640452631, 3, [0, 4, 6, 8], 23⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩,
  ⟨4433690784279, 3, [0, 4, 8, 9], 19⟩, ⟨4433732719127, 3, [4, 5, 6, 8], 27⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩, ⟨4450803798551, 3, [5, 7, 8], 23⟩, ⟨4433699172887, 3, [0, 4, 6, 8], 35⟩, ⟨4435763024407, 3, [0, 4, 8], 35⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound183 : checkSeedIndex localPlan183 localIndex183 = true :=
  index_of_summary_map localPlan183 (by decide +kernel)

private def localTags183 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516427199934278244410946946874390664126420194255372326, 392420640359541987388945045109317299467939222779528548353, 3639730985919905678927973802494240951814351619717337101,
  392420628758337875728049830289135073565094213598470209575, 3448164658739854662753715037605299877669288292059713549, 392420628758337875728050068765899405742130834994413043749, 393569998953244912448720858666851177706587529730183925773,
  3735513418747962489246745536482261420729731394738851840, 393569998953244913815219243229176530778258635192829280296, 3448164658739854662753715032651121814578488386691796992, 393661360275089854303510906577253036127776881046645506085,
  3256601254607680160322309650501080668603523488607703042, 102774549030752269796244063346005489304799525778038784036, 3065036388863757695784265090513607952182412390425432078, 395006774814152492296112151137205658744685728574933696545,
  393186923296512034342688323987745494473678489020561686552, 3160818821779622307883271846162133496496696585756282911, 3065036388863750209541038969527935660052635233324105762, 394234514516769902575828022265870078498581280288598523937,
  3448164658739854662753715032651046163324459491781644312, 392324863863262887996687768013523142748443117010289033253, 395772959830957461228532891120747986462818850333331165220, 396922392778910231584752162013970106379647378289128574984,
  3065036388862362878408986597819518002961192973440454657, 2298771171554315345908191644281029435592194889326133281, 395389900252325948372721566920148361719792256327213514777, 75872622291964632895535
]

private theorem localCoverage183 :
    indexedCliqueCoverage localPlan183 localIndex183 4433623667223 35183560258071 localTags183 = true := by decide +kernel

theorem localCovered183 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623667223 x) (upper : packedSubset x 35183560258071)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan183 localIndex183 localIndexSound183
    localCoverage183 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows183 kept (equal rfl ▸ correct) noClique absent

private def localKeys184 : List Nat := [4433623667255, 4433640444471, 4433690776119, 4433707553335]

private def localRows184 : List SemanticReceipt := [(ofCompact SevenBitmap.row75 SevenBitmap.bank75 SevenBitmap.checked75), (ofCompact SevenBitmap.row291 SevenBitmap.bank291 SevenBitmap.checked291), (ofCompact SevenBitmap.row369 SevenBitmap.bank369 SevenBitmap.checked369), (ofCompact SevenBitmap.row408 SevenBitmap.bank408 SevenBitmap.checked408)]

private theorem alignedRows184 :
    localRows184.map SemanticReceipt.core = localKeys184.map (fun c => c % 2^36) := by rfl

private def localPlan184 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[28]'(by decide), batch0[43]'(by decide),
  batch0[62]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide),
  batch2[27]'(by decide), batch4[23]'(by decide), batch4[35]'(by decide), batch6[27]'(by decide), batch6[36]'(by decide), batch7[1]'(by decide),
  batch7[20]'(by decide), batch7[45]'(by decide), batch8[13]'(by decide), batch11[35]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide),
  batch11[60]'(by decide), batch12[61]'(by decide), batch13[17]'(by decide), batch13[29]'(by decide), batch14[51]'(by decide), batch16[29]'(by decide),
  batch16[47]'(by decide), batch16[54]'(by decide), batch23[13]'(by decide), batch25[33]'(by decide), batch27[50]'(by decide), batch41[29]'(by decide),
  batch47[7]'(by decide), batch51[3]'(by decide), batch51[4]'(by decide), batch51[10]'(by decide), batch52[62]'(by decide), batch53[51]'(by decide),
  batch54[46]'(by decide), batch55[41]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys184.contains
  exactCore := true

private def localIndex184 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩,
  ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632317975, 3, [0, 4, 8], 28⟩, ⟨4433632580119, 3, [5, 6, 7, 8], 31⟩, ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩, ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4435771150871, 3, [1, 4, 8], 26⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩,
  ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩, ⟨4437910770199, 3, [3, 5, 7, 8], 39⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩,
  ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4433623675447, 3, [0, 4, 8, 9], 24⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433715941943, 3, [4, 5, 6, 8], 27⟩, ⟨4450803536439, 3, [5, 6, 7, 8], 23⟩,
  ⟨4433699172887, 3, [0, 4, 6, 8], 35⟩, ⟨4435763024407, 3, [0, 4, 8], 35⟩, ⟨4434689544727, 3, [0, 7, 8], 35⟩, ⟨4435771150871, 3, [0, 4, 8], 30⟩, ⟨4450803536439, 3, [4, 5, 7, 8], 31⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4433640714775, 3, [0, 4, 6, 8], 33⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound184 : checkSeedIndex localPlan184 localIndex184 = true :=
  index_of_summary_map localPlan184 (by decide +kernel)

private def localTags184 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516422815429366267367351958019467470553868651714773030, 3448164658739854662754039160016936734498835237125623809, 393374017361177499121721615746846962765724545165931446309,
  3160818821779622329146052163834876764563838382372884521, 2400544299949205570377243675159724904457573501298278434, 4118641688536249953008549040915959535464155373025296410, 395006723752247708821293431932897530804617980140518834220,
  3927078284404075429324747538668223777602414632609648666, 393091092634375267782633256635694270791827031498253140011, 393091092634529976799167177599808438738520921874613538844, 2969248110027757084667447468124221455892059830464679964,
  394048931578073609677465303809001905853818309753863995424, 392324849157681805507717481931281825611277524411463438352, 392606253990397082379418389884082980644471491797928644648, 393665806230641872861626830570910171404412765864137920512,
  392324891541229288103902109838141974383485094433507180562, 395198274003555085157387864109263149641242994286689783838, 392797815933005318486713183262476694085047119765862748188, 2490341791983227038870450394265718947698778363872677888,
  392899584767684419737630306816531431845448408100767793183, 17648291811361
]

private theorem localCoverage184 :
    indexedCliqueCoverage localPlan184 localIndex184 4433623667255 35183560258103 localTags184 = true := by decide +kernel

theorem localCovered184 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623667255 x) (upper : packedSubset x 35183560258103)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan184 localIndex184 localIndexSound184
    localCoverage184 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows184 kept (equal rfl ▸ correct) noClique absent

private def localKeys185 : List Nat := [4433623667231, 4433640444447, 4433690776095, 4433707553311]

private def localRows185 : List SemanticReceipt := [(ofCompact SevenBitmap.row74 SevenBitmap.bank74 SevenBitmap.checked74), (ofCompact SevenBitmap.row290 SevenBitmap.bank290 SevenBitmap.checked290), (ofCompact SevenBitmap.row368 SevenBitmap.bank368 SevenBitmap.checked368), (ofCompact SevenBitmap.row407 SevenBitmap.bank407 SevenBitmap.checked407)]

private theorem alignedRows185 :
    localRows185.map SemanticReceipt.core = localKeys185.map (fun c => c % 2^36) := by rfl

private def localPlan185 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[28]'(by decide), batch0[43]'(by decide),
  batch0[62]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[16]'(by decide),
  batch2[37]'(by decide), batch4[23]'(by decide), batch4[35]'(by decide), batch6[27]'(by decide), batch6[36]'(by decide), batch7[0]'(by decide),
  batch7[20]'(by decide), batch7[45]'(by decide), batch8[13]'(by decide), batch11[35]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide),
  batch11[60]'(by decide), batch12[61]'(by decide), batch13[17]'(by decide), batch13[29]'(by decide), batch14[50]'(by decide), batch16[29]'(by decide),
  batch16[47]'(by decide), batch17[0]'(by decide), batch23[12]'(by decide), batch25[33]'(by decide), batch27[49]'(by decide), batch41[28]'(by decide),
  batch47[7]'(by decide), batch51[3]'(by decide), batch51[4]'(by decide), batch51[10]'(by decide), batch53[2]'(by decide), batch53[51]'(by decide),
  batch54[46]'(by decide), batch55[41]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys185.contains
  exactCore := true

private def localIndex185 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩,
  ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632317975, 3, [0, 4, 8], 28⟩, ⟨4433632580119, 3, [5, 6, 7, 8], 31⟩, ⟨4433648833055, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665868311, 3, [0, 5, 6, 8], 30⟩, ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4435771150871, 3, [1, 4, 8], 26⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩,
  ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩, ⟨4437910770199, 3, [3, 5, 7, 8], 39⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩,
  ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450870641175, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4433623675423, 3, [1, 4, 8, 9], 24⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433715941919, 3, [4, 5, 6, 8], 27⟩, ⟨4450803536415, 3, [5, 6, 7, 8], 23⟩,
  ⟨4433699172887, 3, [0, 4, 6, 8], 35⟩, ⟨4435763024407, 3, [0, 4, 8], 35⟩, ⟨4434689544727, 3, [0, 7, 8], 35⟩, ⟨4435771150871, 3, [0, 4, 8], 30⟩, ⟨4450803798551, 3, [5, 6, 7, 8], 35⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4433640714775, 3, [0, 4, 6, 8], 33⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound185 : checkSeedIndex localPlan185 localIndex185 = true :=
  index_of_summary_map localPlan185 (by decide +kernel)

private def localTags185 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 103253483026675377174858665200353996999750165551189852194, 3065036480096105622387541491668192197300499770371671095, 104592889355655116556484352535150817287680430548948484129,
  2496326732577947769108657298954414228643786759622558774, 2975230127596900706328492010374674491768661902654177311, 3735513418747962489246745536482261419576510792905199650, 393282656039176453417071392293294980953276035985591304232,
  3639730985919905678927973802494240859578942358360166400, 396443486551607789692584303647836799233838572581736153127, 3448164658739854662753715037599255138919823094228979722, 2304761866988739765637981963797044594281315990736211985,
  394719379377480435537397294494299075749207322657541455897, 3256601254607680139049144342970379948133611251252334630, 3160818821779622329052591691888619617189800454071189540, 393755611030830803637543435196130260813498955783246970914,
  3256601254607680139049144342970379946981252679418974214, 3448164658739854662754040586123861991255504546034614308, 3160818821779622307883597082727059430077521569024839712, 1825843857087218692246701351768624532687504469504819234,
  395006755905283727698094821346808692300719055672656330776, 4996341790925238984479326146586
]

private theorem localCoverage185 :
    indexedCliqueCoverage localPlan185 localIndex185 4433623667215 35183560258111 localTags185 = true := by decide +kernel

theorem localCovered185 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623667215 x) (upper : packedSubset x 35183560258111)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan185 localIndex185 localIndexSound185
    localCoverage185 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows185 kept (equal rfl ▸ correct) noClique absent

private def localKeys186 : List Nat := [4433623667479, 4433623667487, 4433623667511, 4433640444695, 4433640444703, 4433640444727]

private def localRows186 : List SemanticReceipt := [(ofCompact SevenBitmap.row76 SevenBitmap.bank76 SevenBitmap.checked76), (ofCompact SevenBitmap.row77 SevenBitmap.bank77 SevenBitmap.checked77), (ofCompact SevenBitmap.row78 SevenBitmap.bank78 SevenBitmap.checked78), (ofCompact SevenBitmap.row292 SevenBitmap.bank292 SevenBitmap.checked292), (ofCompact SevenBitmap.row293 SevenBitmap.bank293 SevenBitmap.checked293), (ofCompact SevenBitmap.row294 SevenBitmap.bank294 SevenBitmap.checked294)]

private theorem alignedRows186 :
    localRows186.map SemanticReceipt.core = localKeys186.map (fun c => c % 2^36) := by rfl

private def localPlan186 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[28]'(by decide), batch0[62]'(by decide),
  batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch1[58]'(by decide),
  batch2[10]'(by decide), batch2[13]'(by decide), batch2[27]'(by decide), batch2[29]'(by decide), batch3[63]'(by decide), batch4[21]'(by decide),
  batch4[35]'(by decide), batch5[38]'(by decide), batch6[4]'(by decide), batch6[25]'(by decide), batch6[34]'(by decide), batch7[0]'(by decide),
  batch7[1]'(by decide), batch7[4]'(by decide), batch7[20]'(by decide), batch7[39]'(by decide), batch8[13]'(by decide), batch8[29]'(by decide),
  batch10[62]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide), batch11[58]'(by decide), batch12[55]'(by decide), batch12[61]'(by decide),
  batch13[14]'(by decide), batch13[25]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch16[10]'(by decide),
  batch16[25]'(by decide), batch16[29]'(by decide), batch16[54]'(by decide), batch16[56]'(by decide), batch25[30]'(by decide), batch27[36]'(by decide),
  batch27[37]'(by decide), batch41[24]'(by decide), batch41[31]'(by decide), batch47[17]'(by decide), batch51[0]'(by decide), batch51[3]'(by decide),
  batch51[4]'(by decide), batch51[10]'(by decide), batch53[51]'(by decide), batch54[45]'(by decide), batch54[47]'(by decide), batch55[41]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys186.contains
  exactCore := true

private def localIndex186 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩,
  ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩,
  ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433623671575, 3, [0, 4, 8, 9], 28⟩, ⟨4433632060183, 3, [1, 3, 4, 8], 29⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433648833055, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩, ⟨4433648833303, 3, [4, 5, 8, 9], 27⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433699160855, 3, [3, 4, 8, 9], 27⟩,
  ⟨4435762762519, 3, [0, 4, 8], 26⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437910770199, 3, [3, 5, 7, 8], 39⟩,
  ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩,
  ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433690776343, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433690780439, 3, [0, 3, 4, 8], 31⟩, ⟨4450803532599, 3, [1, 3, 7, 8], 27⟩, ⟨4450803536663, 3, [5, 6, 7, 8], 25⟩, ⟨4433715942167, 3, [3, 4, 6, 8], 31⟩, ⟨4435762766615, 3, [0, 3, 4, 8], 33⟩, ⟨4435763024407, 3, [0, 4, 8], 35⟩,
  ⟨4434689544727, 3, [0, 7, 8], 35⟩, ⟨4435771150871, 3, [0, 4, 8], 30⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433632314135, 3, [1, 4, 5, 8], 42⟩, ⟨4433649357335, 3, [3, 5, 6, 8], 33⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound186 : checkSeedIndex localPlan186 localIndex186 = true :=
  index_of_summary_map localPlan186 (by decide +kernel)

private def localTags186 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393755641722787520517974957220574781371741268665966919713, 2975240358331373558235512890038171540195250011106247728, 2969248201551413259493898825714241300499270234533855264,
  2400585221951844843336902521144950007084736217482330144, 4118641688536249953008549040915959535464155373025296410, 396156093946395488474441642108938749005027915432385773612, 395773018290889149653077092509413977838999852905184301092,
  392324850619183442838620400134966658327560544067664941087, 2969248110027757063384222248839554513903095480263774251, 2496298964648960644054473778692387618177512526695170080, 392803796489050525074330736614416455038905943779992141855,
  3448164658739854662753715032651046163324459491781644309, 393953160836878145730192376247985662415128504857549344787, 3448164658739854662753715032651046163324459491512881168, 393469798332481617855933746277920784016449931224604344357,
  3256601254607680160467694279459960155153690323127963704, 3256601254607680139049469500315681682758480415872188452, 3065036388862362878460909724866094655256268634097975332, 393659860751483402464327560531377887047765097470830444577,
  2975241819833010548632795407866335349183592183540810800, 2304769174586130443098112865222300969312160555192090656, 395677187629332189175747771906564686328503092014057390105, 3256601254607680139049144342970379948135300272911814710,
  3160818821779622329047400662690356627262336248601313316, 10350357611197119457442881717444819396328336031618433058, 3160818821779622307883271846162057882137265992555626500, 103257895300118479170768722124863967458186506811537096738,
  3065036480854334362013176044872827224120243403927389239, 3065036388863759397216869278821980628767709601319747617, 2490341883930597712777310966817119670089358150377537569, 4214425582865943753947872057650424778259874019039772703,
  395773015367885874991167736510653443823066347653284429871, 395294109050554972875112119571393288276079579609494917151, 396443426629884198989245163620859775740142467425242714139, 3065036388862362857052744228590304619681022720130355206,
  2969248200926998178704124698007547519182372119597154337, 397784367536275852397681079720828417443865880090149716000, 394138749531262971237776736911233214619558044104446316562, 394911001241453710534533306013225510376887829190643617792,
  270852427793
]

private theorem localCoverage186 :
    indexedCliqueCoverage localPlan186 localIndex186 4433623667463 35183560258367 localTags186 = true := by decide +kernel

theorem localCovered186 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623667463 x) (upper : packedSubset x 35183560258367)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan186 localIndex186 localIndexSound186
    localCoverage186 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows186 kept (equal rfl ▸ correct) noClique absent

private def localKeys187 : List Nat := []

private def localRows187 : List SemanticReceipt := []

private theorem alignedRows187 :
    localRows187.map SemanticReceipt.core = localKeys187.map (fun c => c % 2^36) := by rfl

private def localPlan187 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide),
  batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch1[58]'(by decide),
  batch2[12]'(by decide), batch3[0]'(by decide), batch3[55]'(by decide), batch3[61]'(by decide), batch4[15]'(by decide), batch4[20]'(by decide),
  batch5[37]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide), batch7[2]'(by decide), batch7[3]'(by decide),
  batch7[52]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[35]'(by decide), batch11[51]'(by decide), batch11[57]'(by decide),
  batch13[12]'(by decide), batch13[14]'(by decide), batch13[17]'(by decide), batch14[24]'(by decide), batch14[51]'(by decide), batch14[53]'(by decide),
  batch15[59]'(by decide), batch16[9]'(by decide), batch16[55]'(by decide), batch20[60]'(by decide), batch23[3]'(by decide), batch23[4]'(by decide),
  batch23[6]'(by decide), batch23[7]'(by decide), batch24[1]'(by decide), batch25[25]'(by decide), batch25[27]'(by decide), batch25[33]'(by decide),
  batch27[35]'(by decide), batch27[51]'(by decide), batch34[31]'(by decide), batch41[30]'(by decide), batch47[1]'(by decide), batch47[2]'(by decide),
  batch53[51]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys187.contains
  exactCore := true

private def localIndex187 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩,
  ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨4433615286935, 2, [0, 3, 4, 8, 9], 21⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433615807127, 2, [3, 4, 5, 6, 7], 29⟩,
  ⟨4433623667351, 3, [3, 4, 8, 9], 16⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833175, 2, [3, 4, 5, 8, 9], 21⟩,
  ⟨4433682387599, 3, [3, 4, 6, 8], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435771150871, 3, [1, 4, 8], 26⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩,
  ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795152023, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4433615803063, 3, [3, 4, 5, 8], 31⟩, ⟨4433623667383, 3, [3, 4, 8, 9], 28⟩, ⟨4433623667607, 3, [3, 4, 8, 9], 24⟩,
  ⟨4433623671479, 3, [0, 3, 4, 8], 31⟩, ⟨4433623671703, 3, [0, 3, 4, 8], 31⟩, ⟨4433624191639, 3, [3, 4, 5, 8], 31⟩, ⟨4433648833207, 3, [3, 5, 6, 8], 27⟩, ⟨4433648833431, 3, [3, 5, 6, 8], 27⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩,
  ⟨4433690776215, 3, [3, 4, 8, 9], 19⟩, ⟨4433715942039, 3, [3, 4, 5, 6, 8], 39⟩, ⟨4435762766471, 3, [0, 6, 7], 33⟩, ⟨4450803536535, 2, [3, 4, 5, 7, 8], 23⟩, ⟨4433690776207, 3, [3, 4, 6, 8], 35⟩, ⟨4433690776247, 3, [3, 4, 6, 8], 31⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound187 : checkSeedIndex localPlan187 localIndex187 = true :=
  index_of_summary_map localPlan187 (by decide +kernel)

private def localTags187 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 393469798400319100140876554101708005462961030256826318880, 3256601254607680160322309650503499258112515686749245442, 395389887098855813885034224458680202266394258557408444452,
  395389887098209092274338822199334099432454183589743562781, 3065036388862362857052744223633707966055551392218681372, 3160818821781024292539305518236966877884846651423719457, 393761584279277238341765641566211380480839634614797729826,
  396150149928649450364372067384367995423057639202312290317, 394144754932635307424220411158860363264026808008908738560, 1819864762097626364566892286754723868707998731577724967, 395485628608991304138452910543142201345099962832882565144,
  2298771080231360433226029639143396252565232512232001566, 395198322232575284162759485062643047714838617917197254681, 2298771080231360411963573924201816599915688658491150343, 395198322232575280759935815853258413081092543599515140121,
  478972085685111491739883613380193096901584069405708295, 396245930899953568418019464073564889747033810397448765453, 392324904694744024082028373671305544389050625245391818752, 393761623739799146211495060498099254124582294733182930982,
  2298771080231360411963249400784649582435604573585604626, 395198322232575284162759485062643047714838617917197254681, 2394559359065967566777465234525006161480887624271138823, 392995355508633174885595806318757903264094226490079510554,
  2394559359065967566777140795198301120287457302860402740, 392995355508633174885543883350172554987808921526787309594, 6184753347624293200918054572084
]

private theorem localCoverage187 :
    indexedCliqueCoverage localPlan187 localIndex187 4433623667335 35183560258495 localTags187 = true := by decide +kernel

theorem localCovered187 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623667335 x) (upper : packedSubset x 35183560258495)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan187 localIndex187 localIndexSound187
    localCoverage187 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows187 kept (equal rfl ▸ correct) noClique absent

private def localKeys188 : List Nat := []

private def localRows188 : List SemanticReceipt := []

private theorem alignedRows188 :
    localRows188.map SemanticReceipt.core = localKeys188.map (fun c => c % 2^36) := by rfl

private def localPlan188 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch2[51]'(by decide), batch2[55]'(by decide), batch3[55]'(by decide), batch3[56]'(by decide), batch5[59]'(by decide),
  batch5[60]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch13[17]'(by decide), batch14[51]'(by decide), batch14[53]'(by decide),
  batch15[59]'(by decide), batch15[60]'(by decide), batch20[61]'(by decide), batch25[26]'(by decide), batch47[2]'(by decide), batch47[3]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys188.contains
  exactCore := true

private def localIndex188 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433615802967, 3, [3, 4, 5, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4433690776247, 3, [3, 4, 6, 8], 31⟩, ⟨4433690776151, 3, [3, 4, 6, 8], 35⟩
]

private theorem localIndexSound188 : checkSeedIndex localPlan188 localIndex188 = true :=
  index_of_summary_map localPlan188 (by decide +kernel)

private def localTags188 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377401466887, 393091105787912294297274158499110168756187777965961969690, 2490341791983227017628437842841726597455314341212393489, 393857350635297361553465641084200899296388796264451407903,
  24160437477216293242412821562750274965519
]

private theorem localCoverage188 :
    indexedCliqueCoverage localPlan188 localIndex188 4433623667271 35183560258559 localTags188 = true := by decide +kernel

theorem localCovered188 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623667271 x) (upper : packedSubset x 35183560258559)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan188 localIndex188 localIndexSound188
    localCoverage188 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows188 kept (equal rfl ▸ correct) noClique absent

private def localKeys189 : List Nat := []

private def localRows189 : List SemanticReceipt := []

private theorem alignedRows189 :
    localRows189.map SemanticReceipt.core = localKeys189.map (fun c => c % 2^36) := by rfl

private def localPlan189 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group57_sharedEarTable
  accepted := localKeys189.contains
  exactCore := true

private def localIndex189 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound189 : checkSeedIndex localPlan189 localIndex189 = true :=
  index_of_summary_map localPlan189 (by decide +kernel)

private def localTags189 : Array Nat :=
  #[
  46
]

private theorem localCoverage189 :
    indexedCliqueCoverage localPlan189 localIndex189 4433623665159 35183560256039 localTags189 = true := by decide +kernel

theorem localCovered189 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623665159 x) (upper : packedSubset x 35183560256039)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan189 localIndex189 localIndexSound189
    localCoverage189 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows189 kept (equal rfl ▸ correct) noClique absent

private def localKeys190 : List Nat := [4433623665175, 4433623673367, 4433623927319, 4433623935511, 4433640442391, 4433690774039, 4433707551255]

private def localRows190 : List SemanticReceipt := [(ofCompact SevenBitmap.row63 SevenBitmap.bank63 SevenBitmap.checked63), (ofCompact SevenBitmap.row88 SevenBitmap.bank88 SevenBitmap.checked88), (ofCompact SevenBitmap.row145 SevenBitmap.bank145 SevenBitmap.checked145), (ofCompact SevenBitmap.row147 SevenBitmap.bank147 SevenBitmap.checked147), (ofCompact SevenBitmap.row282 SevenBitmap.bank282 SevenBitmap.checked282), (ofCompact SevenBitmap.row359 SevenBitmap.bank359 SevenBitmap.checked359), (ofCompact SevenBitmap.row399 SevenBitmap.bank399 SevenBitmap.checked399)]

private theorem alignedRows190 :
    localRows190.map SemanticReceipt.core = localKeys190.map (fun c => c % 2^36) := by rfl

private def localPlan190 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[49]'(by decide), batch0[62]'(by decide), batch1[14]'(by decide),
  batch1[23]'(by decide), batch1[36]'(by decide), batch1[38]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[59]'(by decide),
  batch1[60]'(by decide), batch1[62]'(by decide), batch2[15]'(by decide), batch2[31]'(by decide), batch4[22]'(by decide), batch5[52]'(by decide),
  batch6[6]'(by decide), batch6[26]'(by decide), batch6[35]'(by decide), batch7[19]'(by decide), batch7[55]'(by decide), batch8[12]'(by decide),
  batch11[3]'(by decide), batch11[34]'(by decide), batch12[60]'(by decide), batch13[16]'(by decide), batch14[62]'(by decide), batch16[45]'(by decide),
  batch16[47]'(by decide), batch16[48]'(by decide), batch17[0]'(by decide), batch17[44]'(by decide), batch24[14]'(by decide), batch25[31]'(by decide),
  batch37[59]'(by decide), batch38[16]'(by decide), batch38[33]'(by decide), batch53[51]'(by decide), batch55[41]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys190.contains
  exactCore := true

private def localIndex190 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648830999, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩,
  ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442213597719, 3, [4, 7, 8, 9], 19⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩,
  ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩, ⟨4433615809047, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433624189463, 3, [3, 5, 6, 7, 8], 23⟩,
  ⟨4433632061975, 3, [0, 4, 6, 8], 27⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433632578055, 3, [3, 4, 6, 8], 31⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682393623, 3, [0, 3, 4, 9], 19⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩,
  ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437910768151, 3, [3, 5, 6, 7], 35⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4442221988375, 3, [4, 6, 7, 8], 31⟩, ⟨4450803534359, 3, [0, 3, 7, 8], 15⟩,
  ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450803794455, 2, [4, 5, 7, 8, 9], 21⟩, ⟨4450870641175, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4459393466903, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4433624451607, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩,
  ⟨4442205479447, 3, [0, 4, 7], 30⟩, ⟨4442213861895, 3, [0, 4, 8], 26⟩, ⟨4442247154199, 3, [3, 4, 6, 8], 25⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound190 : checkSeedIndex localPlan190 localIndex190 = true :=
  index_of_summary_map localPlan190 (by decide +kernel)

private def localTags190 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516427199934278260091683459649570102288519108500062246, 102683229933227489479868396536854378879129809484186980353, 392420637436538712727139208701947633630687883735065297969,
  3639730985919905678927973802494240914919456075939844109, 392420628758337875728050069558185866643393746101200224295, 393569998953044205061369349216700429315384479698993025037, 392324849157681805507717481931281825612430463521410519040,
  393570001784657641630902095731947820829088755370823127050, 3448164658739854662753715032651121740790120462320013312, 393661360275089854303510906577253036127776881046645506085, 3256601254607680160311924660637153776033213234936877058,
  102774549030752269796244063346005489304799525778038784036, 3065036388863756674911202447262313000955020387404943374, 2975233050622476113332859040881114888450906979049799713, 395006725213749347173245947461291298375362270845380657184,
  392803787719438573120920298886635683025552432901220012059, 3448164658739854662753715032651046163324477092557819927, 393661360275089854303510906577253036127776881046645506085, 2496297502522900065600549462354282217080004234300166146,
  394910985164714077413054604719303402975929991960406786079, 3160818821779622307883271846162057883296116124254736409, 102683209472293770848884341989682601514329479640718245922, 3735513418747962489247069822264582024498880698022495281,
  3256601254607680160306730699989623834475222042354847752, 3448164750018187689042846783078569831279445457206837284, 394910974933979612387995102064735635640476494626405351461, 2298771171532012558901228167386352225789841211815825432,
  3927078284404075429324747538668223777602414632341471257, 395198274003088151416204719385719434063378730231400235051, 325791179064607324217300846579748
]

private theorem localCoverage190 :
    indexedCliqueCoverage localPlan190 localIndex190 4433623665175 35183560256023 localTags190 = true := by decide +kernel

theorem localCovered190 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623665175 x) (upper : packedSubset x 35183560256023)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan190 localIndex190 localIndexSound190
    localCoverage190 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows190 kept (equal rfl ▸ correct) noClique absent

private def localKeys191 : List Nat := [4433623665207, 4433640442423, 4433690774071, 4433707551287]

private def localRows191 : List SemanticReceipt := [(ofCompact SevenBitmap.row66 SevenBitmap.bank66 SevenBitmap.checked66), (ofCompact SevenBitmap.row285 SevenBitmap.bank285 SevenBitmap.checked285), (ofCompact SevenBitmap.row362 SevenBitmap.bank362 SevenBitmap.checked362), (ofCompact SevenBitmap.row402 SevenBitmap.bank402 SevenBitmap.checked402)]

private theorem alignedRows191 :
    localRows191.map SemanticReceipt.core = localKeys191.map (fun c => c % 2^36) := by rfl

private def localPlan191 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[62]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide),
  batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch3[58]'(by decide), batch4[12]'(by decide), batch4[22]'(by decide),
  batch6[26]'(by decide), batch11[3]'(by decide), batch11[34]'(by decide), batch13[16]'(by decide), batch14[51]'(by decide), batch16[47]'(by decide),
  batch16[54]'(by decide), batch23[8]'(by decide), batch24[42]'(by decide), batch25[31]'(by decide), batch26[25]'(by decide), batch26[48]'(by decide),
  batch41[25]'(by decide), batch47[14]'(by decide), batch53[1]'(by decide), batch53[51]'(by decide), batch55[41]'(by decide)
]
  ears := group57_sharedEarTable
  accepted := localKeys191.contains
  exactCore := true

private def localIndex191 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615809047, 2, [3, 4, 5, 6, 7], 29⟩,
  ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩,
  ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4433623673399, 3, [0, 4, 8, 9], 24⟩, ⟨4433632062007, 3, [1, 4, 6, 8], 35⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433648831031, 3, [4, 5, 8, 9], 27⟩, ⟨4433665608247, 3, [3, 4, 6, 8], 33⟩,
  ⟨4450803534391, 3, [3, 7, 8], 23⟩, ⟨4433715939895, 3, [3, 4, 6, 8], 33⟩, ⟨4450803796519, 3, [3, 6, 7, 8], 35⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound191 : checkSeedIndex localPlan191 localIndex191 = true :=
  index_of_summary_map localPlan191 (by decide +kernel)

private def localTags191 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516416969422816943734909955845997294907668042667720742, 3448164658739854662754038605406500729268686052137504769, 392990893475961025546002561306305531616321430658312699941,
  3160818821779622329094128323725233481727771364596715547, 2969248110029151221483183227381116505651181070747697186, 4501769958324537076477600872235381652551101162167795744, 393665800384858327268027399084712374173393520064891719688,
  4214425582865943753947872057650424778259874019039772703, 393761582817396472349097034340344034721991340587580129327, 3448164658739854662753715032651046163324477049608278030, 3256601254607680139049467123444209444067091810999078921,
  1819864853375972661966665051273709793398840583694909476, 393857365250113031197105995163558550515319464712186953752, 393761582817686382036745108410673220751148964716703715343, 3256601254607680139049144342970379948131922409982070797,
  6002478837380257637026279314774611774764699372552228
]

private theorem localCoverage191 :
    indexedCliqueCoverage localPlan191 localIndex191 4433623665207 35183560256055 localTags191 = true := by decide +kernel

theorem localCovered191 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623665207 x) (upper : packedSubset x 35183560256055)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan191 localIndex191 localIndexSound191
    localCoverage191 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows191 kept (equal rfl ▸ correct) noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end
