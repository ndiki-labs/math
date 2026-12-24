module
import all RamseyC11.SevenEdgeEars.Part07
import all RamseyC11.SevenEdgeEars.Part01
import all RamseyC11.SevenEdgeEars.Part02
import all RamseyC11.SevenEdgeEars.Part03

import all RamseyC11.SevenEdgeEars.Part08Segment001
import all RamseyC11.SevenEdgeEars.Part08Segment002
import all RamseyC11.SevenEdgeEars.Part08Segment003
import all RamseyC11.SevenEdgeEars.Part08Segment004


section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def group11_sharedEarTable : Array Nat := #[
  15446009154, 15443060034, 15476483394, 15441831234, 15439587234, 15443056194, 15446009153, 15443060033, 15476483393,
  15441831233, 15443056193, 15693355074, 15693355073, 9757566817, 9757555297, 15389468513, 15389456993, 15695701314,
  15439587233, 15194350914, 15194350913, 10899383617, 14049323154, 14049507474, 14049376914, 14049388434, 14051604114,
  14051419794, 15693334674, 14103831954, 14100882834, 11151041857, 11148092737, 11181516097, 11146863937, 11144619937,
  11148088897, 14300981394, 14301165714, 14623982994, 14671168914, 14584096914, 14052534114, 14052522594, 15389468514,
  15389456994, 14052534113, 14052522593, 11094501217, 11094489697, 14938359954, 14049323393, 9754356097
]

private def localKeys768 : List Nat := [4434154242639, 4434154766927, 4434221351503]

private def localRows768 : List SemanticReceipt := [(ofCompact SevenBitmap.row553 SevenBitmap.bank553 SevenBitmap.checked553), (ofCompact SevenBitmap.row581 SevenBitmap.bank581 SevenBitmap.checked581), (ofCompact SevenBitmap.row750 SevenBitmap.bank750 SevenBitmap.checked750)]

private theorem alignedRows768 :
    localRows768.map SemanticReceipt.core = localKeys768.map (fun c => c % 2^36) := by rfl

private def localPlan768 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[55]'(by decide),
  batch3[56]'(by decide), batch5[60]'(by decide), batch8[48]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[31]'(by decide),
  batch9[63]'(by decide), batch10[0]'(by decide), batch10[30]'(by decide), batch10[36]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide),
  batch13[9]'(by decide), batch13[60]'(by decide), batch13[61]'(by decide), batch14[41]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide),
  batch15[60]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide), batch17[1]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide),
  batch17[56]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch18[1]'(by decide), batch18[3]'(by decide), batch18[14]'(by decide),
  batch18[33]'(by decide), batch18[37]'(by decide), batch18[53]'(by decide), batch22[57]'(by decide), batch29[58]'(by decide), batch30[18]'(by decide),
  batch30[19]'(by decide), batch31[62]'(by decide), batch33[0]'(by decide), batch33[56]'(by decide), batch33[57]'(by decide), batch34[9]'(by decide),
  batch35[0]'(by decide), batch35[10]'(by decide), batch35[29]'(by decide), batch36[27]'(by decide), batch36[39]'(by decide), batch36[56]'(by decide),
  batch36[58]'(by decide), batch36[63]'(by decide), batch39[18]'(by decide), batch39[28]'(by decide), batch40[21]'(by decide), batch42[28]'(by decide),
  batch42[51]'(by decide), batch43[23]'(by decide), batch43[25]'(by decide), batch43[54]'(by decide), batch49[52]'(by decide), batch51[23]'(by decide),
  batch51[31]'(by decide), batch52[30]'(by decide), batch53[14]'(by decide), batch53[52]'(by decide), batch55[44]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys768.contains
  exactCore := true

private def localIndex768 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩,
  ⟨4433632051791, 2, [3, 4, 5, 8, 9], 21⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433650926095, 3, [1, 3, 8, 9], 19⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩,
  ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4438449209871, 3, [3, 7, 8, 9], 21⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩,
  ⟨4502871622223, 3, [3, 4, 7, 9], 21⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4519514620431, 2, [1, 3, 7, 8, 9], 20⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩,
  ⟨5533126902351, 3, [5, 8, 9], 19⟩, ⟨5533128999439, 3, [1, 3, 8, 9], 31⟩, ⟨22025801318991, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4434154250831, 3, [2, 3, 4, 8], 33⟩, ⟨4433081025071, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433081025127, 3, [5, 6, 7, 8], 25⟩, ⟨4433632576079, 3, [3, 4, 5, 8], 31⟩, ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4433685004815, 3, [3, 5, 6, 8], 25⟩, ⟨4433148133927, 3, [5, 6, 7, 8], 29⟩, ⟨4433699160655, 2, [3, 4, 5, 6, 8], 27⟩,
  ⟨4435764855375, 3, [1, 3, 7], 26⟩, ⟨4435779535431, 3, [1, 5, 8], 33⟩, ⟨4435829867087, 2, [2, 3, 4, 5, 6], 26⟩, ⟨4437910766159, 3, [3, 5, 7, 9], 27⟩, ⟨4437927019087, 3, [3, 4, 5, 8], 43⟩, ⟨4437944320527, 3, [3, 5, 6, 7], 27⟩,
  ⟨4437945893391, 3, [1, 3, 5, 8], 39⟩, ⟨4437977874959, 3, [5, 6, 7, 8], 27⟩, ⟨4442744177231, 3, [3, 4, 7, 9], 23⟩, ⟨4442221986383, 3, [3, 4, 7, 8], 43⟩, ⟨4446502273551, 3, [3, 4, 7], 30⟩, ⟨4450797240911, 2, [1, 3, 7, 8, 9], 22⟩,
  ⟨4450862252623, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4455090635279, 3, [1, 3, 5, 7], 35⟩, ⟨4455092208143, 3, [2, 3, 7, 8], 29⟩, ⟨4459387175439, 3, [1, 3, 7, 8], 28⟩, ⟨4433651450447, 3, [3, 5, 8, 9], 25⟩, ⟨4436300153359, 3, [2, 3, 4, 5], 30⟩,
  ⟨4435798409799, 3, [1, 3, 5], 30⟩, ⟨4442274415183, 3, [3, 4, 6, 7], 27⟩, ⟨4450797765199, 3, [2, 3, 7, 8], 25⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound768 : checkSeedIndex localPlan768 localIndex768 = true :=
  index_of_summary_map localPlan768 (by decide +kernel)

private def localTags768 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 393570061797079395489140716935515008813982272048163061793, 393282673577263015549138514203772454779504230624447234072, 3160818821779622307883271846162057882137266164351701000,
  396539230985459820854285763743054563219509644109921124386, 1724076483106915375807132268642716213591570535035703303, 3735513418747962489246745536482261419576510792636825619, 392516411190921664584541404556513122420941584760220221480,
  395485698670304479837214594673368509063991729901874839589, 2975266665851469394974325341137437072376966438245699647, 4501769958324537076477600872235381652551101162167795744, 3256601346733462240236629529899916451086392685184880678,
  2969248201930533414184836507745384335308018896857268260, 395102495954608925201845734782011211357600843019529027616, 3256601254607680160524810970995052111251475930990907418, 394815192501218478570652073203947434380994951144242741284,
  106035539083187679133775041754928185693049016756058067011, 3160818821779622307883271846382158475289504952339730457, 105652453197259089122720758039537478032100238776397463586, 397203740612994748975704291087598528447366264885073937488,
  2496364732267237601437720466365309775517985136506114076, 27591001136426126130104035332032171969879096968217624607, 3160818821779622307883271846162057882137283735331606571, 396539232446961458185193874402055464773109997774550859810,
  92075606687103539071022207491971048868705834897421
]

private theorem localCoverage768 :
    indexedCliqueCoverage localPlan768 localIndex768 4434154242631 35184090833535 localTags768 = true := by decide +kernel

theorem localCovered768 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154242631 x) (upper : packedSubset x 35184090833535)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan768 localIndex768 localIndexSound768
    localCoverage768 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows768 kept (equal rfl ▸ correct) noClique absent

private def localKeys769 : List Nat := []

private def localRows769 : List SemanticReceipt := []

private theorem alignedRows769 :
    localRows769.map SemanticReceipt.core = localKeys769.map (fun c => c % 2^36) := by rfl

private def localPlan769 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[36]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[29]'(by decide),
  batch5[60]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[21]'(by decide),
  batch9[31]'(by decide), batch9[32]'(by decide), batch10[0]'(by decide), batch10[1]'(by decide), batch10[36]'(by decide), batch10[37]'(by decide),
  batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide), batch14[41]'(by decide),
  batch14[49]'(by decide), batch15[21]'(by decide), batch15[22]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide), batch17[1]'(by decide),
  batch17[2]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch17[57]'(by decide), batch22[57]'(by decide), batch22[59]'(by decide),
  batch27[13]'(by decide), batch30[19]'(by decide), batch33[0]'(by decide), batch33[1]'(by decide), batch33[37]'(by decide), batch33[57]'(by decide),
  batch36[6]'(by decide), batch36[47]'(by decide), batch36[58]'(by decide), batch40[12]'(by decide), batch48[6]'(by decide), batch50[22]'(by decide),
  batch50[53]'(by decide), batch56[53]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys769.contains
  exactCore := true

private def localIndex769 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669967, 3, [3, 4, 5, 9], 25⟩,
  ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩,
  ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4433617896215, 3, [5, 6, 7, 8], 25⟩,
  ⟨4433682907735, 3, [3, 5, 6, 8], 33⟩, ⟨4433081025127, 3, [5, 6, 7, 8], 25⟩, ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4434219254359, 3, [3, 4, 5, 6], 27⟩, ⟨4433148133927, 3, [5, 6, 7, 8], 29⟩,
  ⟨4437977350743, 3, [3, 6, 7, 8], 31⟩, ⟨4437943796495, 3, [1, 3, 5, 8], 27⟩, ⟨4437945893391, 3, [1, 3, 5, 8], 39⟩, ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩, ⟨4433617895967, 3, [5, 6, 7, 8], 29⟩, ⟨4433146037007, 3, [3, 5, 6, 8], 33⟩,
  ⟨4434252808975, 3, [3, 5, 6, 8], 31⟩, ⟨4442205733391, 3, [1, 5, 7], 30⟩
]

private theorem localIndexSound769 : checkSeedIndex localPlan769 localIndex769 = true :=
  index_of_summary_map localPlan769 (by decide +kernel)

private def localTags769 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 394144706611871218816313563623336230144394977352333000737, 394144715472091096767593069355969784892486570151871647782, 2490341791983227017628437837893593273111743484723073065,
  2975222819977208964785241535928098252970065472218202143, 392420676896971415234087550357998534443236493308925710376, 2394559359065967566777465155295634536938783398815731733, 394048933039263037256117179146188207473192008907025743898,
  395773009430957802182441210328593224782618898491731083295, 2490341791983227017628437837893517659905814981482254374, 395485635825734074608363150356322535566746244460348178463, 394240489044676974541265668581820207645588804638666199070,
  393564063703439655032323401360323353901869016019854360602, 3160818821779622307883271851109058448421286286169215008, 395198319309637526766209185342461669126470707442104926242, 395006757367029290658914391959126925113182065049589780525,
  1819864762097626364945929482049119296546512783524237361, 394623627635562344171361213820843543782714526787849224216, 2490341791984616411909587115918761172130368447333928981, 6105523976165759690013594095662
]

private theorem localCoverage769 :
    indexedCliqueCoverage localPlan769 localIndex769 4434154242887 35184090833791 localTags769 = true := by decide +kernel

theorem localCovered769 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154242887 x) (upper : packedSubset x 35184090833791)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan769 localIndex769 localIndexSound769
    localCoverage769 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows769 kept (equal rfl ▸ correct) noClique absent

private def localKeys770 : List Nat := []

private def localRows770 : List SemanticReceipt := []

private theorem alignedRows770 :
    localRows770.map SemanticReceipt.core = localKeys770.map (fun c => c % 2^36) := by rfl

private def localPlan770 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group11_sharedEarTable
  accepted := localKeys770.contains
  exactCore := true

private def localIndex770 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound770 : checkSeedIndex localPlan770 localIndex770 = true :=
  index_of_summary_map localPlan770 (by decide +kernel)

private def localTags770 : Array Nat :=
  #[
  304945627144
]

private theorem localCoverage770 :
    indexedCliqueCoverage localPlan770 localIndex770 4434154242759 35184090833919 localTags770 = true := by decide +kernel

theorem localCovered770 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154242759 x) (upper : packedSubset x 35184090833919)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan770 localIndex770 localIndexSound770
    localCoverage770 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows770 kept (equal rfl ▸ correct) noClique absent

private def localKeys771 : List Nat := []

private def localRows771 : List SemanticReceipt := []

private theorem alignedRows771 :
    localRows771.map SemanticReceipt.core = localKeys771.map (fun c => c % 2^36) := by rfl

private def localPlan771 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide),
  batch2[6]'(by decide), batch2[8]'(by decide), batch4[35]'(by decide), batch5[31]'(by decide), batch5[32]'(by decide), batch8[7]'(by decide),
  batch9[15]'(by decide), batch9[25]'(by decide), batch9[26]'(by decide), batch9[35]'(by decide), batch9[36]'(by decide), batch9[38]'(by decide),
  batch10[10]'(by decide), batch10[11]'(by decide), batch10[20]'(by decide), batch10[46]'(by decide), batch11[31]'(by decide), batch12[23]'(by decide),
  batch13[9]'(by decide), batch13[40]'(by decide), batch13[60]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide),
  batch16[42]'(by decide), batch16[52]'(by decide), batch17[9]'(by decide), batch17[51]'(by decide), batch18[35]'(by decide), batch29[51]'(by decide),
  batch29[60]'(by decide), batch30[14]'(by decide), batch30[22]'(by decide), batch31[45]'(by decide), batch31[61]'(by decide), batch32[5]'(by decide),
  batch32[6]'(by decide), batch32[7]'(by decide), batch33[53]'(by decide), batch34[46]'(by decide), batch36[34]'(by decide), batch36[50]'(by decide),
  batch39[16]'(by decide), batch39[19]'(by decide), batch39[40]'(by decide), batch40[15]'(by decide), batch42[30]'(by decide), batch49[28]'(by decide),
  batch50[25]'(by decide), batch50[57]'(by decide), batch53[53]'(by decide), batch55[44]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys771.contains
  exactCore := true

private def localIndex771 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433615540751, 3, [4, 7, 8, 9], 24⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434154246671, 3, [3, 4, 8, 9], 17⟩, ⟨4434154246695, 3, [0, 3, 8, 9], 25⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩,
  ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4433111962127, 3, [4, 5, 8, 9], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩,
  ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437944058391, 3, [2, 5, 7, 8], 43⟩, ⟨4438449209871, 3, [3, 7, 8, 9], 21⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨5533126906383, 2, [3, 5, 7, 8, 9], 17⟩, ⟨4434152935975, 3, [3, 4, 5, 7], 43⟩,
  ⟨4434154254863, 3, [2, 3, 4, 8], 29⟩, ⟨4433617641999, 3, [1, 4, 5, 8], 41⟩, ⟨4433081029159, 3, [3, 5, 7, 8], 41⟩, ⟨4433095193103, 3, [2, 4, 6, 8], 35⟩, ⟨4433095447047, 3, [4, 6, 7, 8], 33⟩, ⟨4433097282063, 3, [3, 4, 6, 8], 29⟩,
  ⟨4434171023895, 3, [3, 4, 6, 8], 35⟩, ⟨4433097282087, 3, [3, 4, 6, 8], 29⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4435225891343, 3, [2, 4, 7, 8], 32⟩, ⟨4437912601103, 2, [2, 3, 5, 7, 8], 25⟩, ⟨4437943800335, 3, [3, 6, 7, 8], 27⟩,
  ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4442744181263, 3, [3, 4, 8, 9], 23⟩, ⟨4441701896719, 3, [4, 6, 7, 8], 33⟩, ⟨4446500180495, 3, [3, 4, 6, 7], 31⟩, ⟨4450260374031, 3, [3, 4, 7, 8], 33⟩, ⟨4434171023911, 3, [3, 4, 6, 8], 35⟩,
  ⟨4433147613743, 3, [3, 4, 6, 8], 33⟩, ⟨4433179070991, 3, [3, 4, 6, 8], 33⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound771 : checkSeedIndex localPlan771 localIndex771 = true :=
  index_of_summary_map localPlan771 (by decide +kernel)

private def localTags771 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3160818821781015104889436693230759587731515524667015201, 3160818821779622329140859946205713395467130107882373154, 3256601254607680160301540066921293470872006479298428962,
  2394559359067368190423130160917004585550831986077073444, 394527846664904956937196929593625598266429097298974670874, 394910973473191596521343655469240063095244838245871783957, 2490341791983227017628437837893593457586221117710077975,
  396539239754671744322290546704465107530670009729001979935, 394432061309073616277432837220985952727103118113131921434, 3448164658739854662753715032651046163324477066789392428, 3256601254607680139049467044225718502383745631139139585,
  1251153644200081108715922456660039392692946080765116452, 392324857926691629493134991153390821908975642347058692114, 393180939818221790701302770019264347289300571636469862430, 2490341791983227038875643404187387810262701285541351424,
  392516438959898786069099885758185874517113902499872374815, 394432062770575253608335754790845485329271437020712861722, 2490341791983227017628437837893517659907785323501326338, 392995361354236927866977368153806170615918920203635785759,
  3448164658741255286254320482457079659378599907880669190, 3448164658739854662754041061523060665054598052099784741, 395485624224397207221172828367165598114471269135093727269, 394809219253461975531567427532377800483733923756014440500,
  3448164658739854662753715037627060893946316914801578041, 2394559359067359683353575079061309799186911510082424852, 396635055802550384369165099176412402862124738578044878874, 396730839696478657950768979330632642269246309590638399499,
  1251193104855792428981213879054708072927094003154489389, 392707992042419563024045005335972228218861464719132393490, 393851406617350617076834546843642607741601492227382382624, 2490341791983227038870451978850729916185619112879132676,
  393378469163204388458717717865648844663705187716075356191, 394527874433436065884070008225786306355374512955748974618, 2969248110027757063383897408405693855173196392931266571, 2496355962521490045227856682588253660983152947476103200,
  396539239754671744322150354689284667184699686328113037343, 392414692047788846272123596505689116787986962592257871914, 3448164658739854662753715037575076548739428401891119104, 92166171408172360093471632637114937092912604778497
]

private theorem localCoverage771 :
    indexedCliqueCoverage localPlan771 localIndex771 4434154246663 35184090837567 localTags771 = true := by decide +kernel

theorem localCovered771 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154246663 x) (upper : packedSubset x 35184090837567)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan771 localIndex771 localIndexSound771
    localCoverage771 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows771 kept (equal rfl ▸ correct) noClique absent

private def localKeys772 : List Nat := []

private def localRows772 : List SemanticReceipt := []

private theorem alignedRows772 :
    localRows772.map SemanticReceipt.core = localKeys772.map (fun c => c % 2^36) := by rfl

private def localPlan772 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch8[46]'(by decide), batch8[49]'(by decide),
  batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[25]'(by decide), batch9[26]'(by decide), batch9[36]'(by decide),
  batch9[38]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch11[31]'(by decide), batch12[5]'(by decide), batch12[23]'(by decide),
  batch13[9]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch17[2]'(by decide),
  batch17[9]'(by decide), batch17[51]'(by decide), batch30[22]'(by decide), batch31[40]'(by decide), batch32[36]'(by decide), batch32[37]'(by decide),
  batch33[53]'(by decide), batch38[60]'(by decide), batch49[51]'(by decide), batch50[10]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys772.contains
  exactCore := true

private def localIndex772 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434154246695, 3, [0, 3, 8, 9], 25⟩,
  ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩,
  ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433081029159, 3, [3, 5, 7, 8], 41⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩, ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩,
  ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4441668342543, 3, [3, 4, 7, 8], 33⟩, ⟨4433114059559, 3, [3, 5, 6, 8], 31⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound772 : checkSeedIndex localPlan772 localIndex772 = true :=
  index_of_summary_map localPlan772 (by decide +kernel)

private def localTags772 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3160818821781013063153696158896728610442369585662525473, 393091130633796947311253499907483421200309640872442724386, 3256601254607680139049144342970379946981235082668609548,
  392995326278176721254798912637918524539010541010777407524, 3448164658739854662753715032651046163324459491512881155, 392612198008366128962465753854993630342530730856309329922, 3256601254607680139049144342970379946981235082668605444,
  395294088589242139512962216488082478219424917269520842788, 2394559359065967566777465313754377472439601681628467216, 393857368173584622890296682024876664697721445296082190362, 2394559359065967566777140795199510064551845710972850209,
  393761585740756566420260277132600078619657792968321859610, 4996329701002953296164658352158
]

private theorem localCoverage772 :
    indexedCliqueCoverage localPlan772 localIndex772 4434154246919 35184090837823 localTags772 = true := by decide +kernel

theorem localCovered772 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154246919 x) (upper : packedSubset x 35184090837823)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan772 localIndex772 localIndexSound772
    localCoverage772 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows772 kept (equal rfl ▸ correct) noClique absent

private def localKeys773 : List Nat := []

private def localRows773 : List SemanticReceipt := []

private theorem alignedRows773 :
    localRows773.map SemanticReceipt.core = localKeys773.map (fun c => c % 2^36) := by rfl

private def localPlan773 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch3[55]'(by decide), batch3[61]'(by decide), batch4[15]'(by decide),
  batch5[29]'(by decide), batch5[31]'(by decide), batch5[32]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide),
  batch7[2]'(by decide), batch9[13]'(by decide), batch9[26]'(by decide), batch9[36]'(by decide), batch9[38]'(by decide), batch10[52]'(by decide),
  batch10[55]'(by decide), batch11[31]'(by decide), batch12[23]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide), batch14[24]'(by decide),
  batch14[49]'(by decide), batch15[22]'(by decide), batch15[59]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide), batch29[5]'(by decide),
  batch30[22]'(by decide), batch31[36]'(by decide), batch32[37]'(by decide), batch33[53]'(by decide), batch46[21]'(by decide), batch49[50]'(by decide),
  batch50[8]'(by decide), batch51[63]'(by decide), batch56[43]'(by decide), batch56[45]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys773.contains
  exactCore := true

private def localIndex773 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434154246695, 3, [0, 3, 8, 9], 25⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩,
  ⟨4433081029159, 3, [3, 5, 7, 8], 41⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4433650930327, 3, [3, 5, 6, 8], 35⟩, ⟨4434187797159, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434219258511, 3, [3, 4, 6, 8], 31⟩, ⟨4438514221735, 3, [3, 6, 7, 8], 31⟩, ⟨4437912338967, 3, [3, 6, 7, 8], 35⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound773 : checkSeedIndex localPlan773 localIndex773 = true :=
  index_of_summary_map localPlan773 (by decide +kernel)

private def localTags773 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 3065036480207610028960505260609911292362224845648363552, 395773013907142471844455050860077890441923666618785857569, 3160818821779622307883271846162057882137265992822558755,
  394240489136221540046495001900796326456183090611199672354, 3256601254607680139049144342970379946981235082937634826, 393186902835823635159474186112188268244804672436082376740, 3160818821779622307883271846162057882137265992552943630,
  392899540922076390085016321681892116089712717965016956962, 2298771080231360433215644886963956902786809216595464221, 395006754443915896220598472266694396719828016892219097113, 2298771080231360411963573765743073627513500877372133381,
  394910973472611775784974507130928258152229593674705141785, 4405931987586821124263501360915976039918609395647713285, 394330311473871207345071530289627003267510386494719262733, 393091123235144221893149183111184044655198757245721645064,
  1724076483108315297537339542382035270700664733564866594, 395485616917021424414359441714023118246561942365925802003, 478910704267996299181986932080513164935076924817608734, 392414692047788846272123596505689116787986962591989760013,
  1251141952075468867321667281084438470817586790229479431, 392995313033807357221443422348290420446544683465553674258, 1245160025851570014256338577201342356768962140232814598, 392324846234678530845911645523912160178711485099598348306,
  114088517560472753210486634504378398939261110652934
]

private theorem localCoverage773 :
    indexedCliqueCoverage localPlan773 localIndex773 4434154246791 35184090837951 localTags773 = true := by decide +kernel

theorem localCovered773 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154246791 x) (upper : packedSubset x 35184090837951)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan773 localIndex773 localIndexSound773
    localCoverage773 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows773 kept (equal rfl ▸ correct) noClique absent

private def localKeys774 : List Nat := []

private def localRows774 : List SemanticReceipt := []

private theorem alignedRows774 :
    localRows774.map SemanticReceipt.core = localKeys774.map (fun c => c % 2^36) := by rfl

private def localPlan774 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[51]'(by decide), batch2[55]'(by decide),
  batch3[56]'(by decide), batch4[15]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch7[2]'(by decide), batch8[44]'(by decide),
  batch8[46]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[25]'(by decide),
  batch9[26]'(by decide), batch9[31]'(by decide), batch10[0]'(by decide), batch10[1]'(by decide), batch10[36]'(by decide), batch10[52]'(by decide),
  batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide), batch14[24]'(by decide),
  batch14[49]'(by decide), batch15[22]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[51]'(by decide),
  batch17[57]'(by decide), batch17[62]'(by decide), batch25[26]'(by decide), batch28[2]'(by decide), batch30[22]'(by decide), batch31[39]'(by decide),
  batch32[34]'(by decide), batch33[0]'(by decide), batch33[53]'(by decide), batch34[46]'(by decide), batch38[58]'(by decide), batch41[54]'(by decide),
  batch50[7]'(by decide), batch50[8]'(by decide), batch50[10]'(by decide), batch51[63]'(by decide), batch53[52]'(by decide), batch55[44]'(by decide),
  batch55[45]'(by decide), batch56[43]'(by decide), batch56[45]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys774.contains
  exactCore := true

private def localIndex774 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4434152149583, 3, [3, 4, 8, 9], 21⟩,
  ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩,
  ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4434152157775, 3, [2, 3, 4, 8], 33⟩, ⟨4433081029159, 3, [3, 5, 7, 8], 41⟩, ⟨4433632055887, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩, ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4435225891343, 3, [2, 4, 7, 8], 32⟩, ⟨4441668342351, 3, [3, 4, 6, 7], 33⟩, ⟨4450258276943, 3, [3, 4, 7, 8], 33⟩,
  ⟨4434219258479, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258511, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4438514221735, 3, [3, 6, 7, 8], 31⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩,
  ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4437912338967, 3, [3, 6, 7, 8], 35⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound774 : checkSeedIndex localPlan774 localIndex774 = true :=
  index_of_summary_map localPlan774 (by decide +kernel)

private def localTags774 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 2975241819788408377837154453022809488113005599702122527, 2298771080231360411963575112644806606222153084403912732, 395485669531661569269579025304159409543449280472206147609,
  2394559359065967566777465789130606389645039142257692702, 395198322233199714556209361864931271244016449175095803930, 2298771080231360411963249405655411654324683502196101170, 397401296264605401149956943773992589031358736947387957273,
  397305532832034552212626003875563484015194733720560013364, 396251877842018627177226524518881111348199594592412045363, 393186959835346415260462402401768499381446703129174478901, 1819864762099033793792394980483084937040156028455686187,
  395868797800713939606847972628522717603474323723225989144, 1819864762097626385912425226795791110378116917242040354, 395773015367729773156473908936431752866414834503585955864, 478910702594063286558452821545394787427599389351088161,
  3448164658739854662753715032651046163324459491512877102, 397018157765554498864940372261695897985878053773826854937, 2969248110027757063383897408405693855173759381539786778, 396539280676851395760206431542992534466791910245186732064,
  3065036388862362857052744223633632371289048617588363279, 393761623740468162102267737297241911409122078141936959521, 2969248110027757063383897408405693854016615705035411480, 394042968559958853205501159328342761342894852998015549472,
  479017483937932948805740906960552399460198454292647978, 393276720789525908754950166708461165703772503348218036237, 7381137269254471069113615207770333020379307050875097088, 2969248110027757063383897408405694610333386579583893512,
  3065036480319115796678514079240392274852958484320813088, 1819864762097626385912425306051758918493872357998399516, 395773015367729773156473908936431752866414834503585955864, 2298771080231360433262376271759949218399115399286100001,
  398167536728176874771706132601672450614782073936027451417, 1819864762097626364566892049064191365927051311881261085, 395677187628529362667781541802864790478919105963236065304, 393570003337036215928874578904759387914379052736969834529,
  3256601254607680139049144342970379946981235082936848387, 392612206777242149157386618620946466918559592166212042788, 304947597314
]

private theorem localCoverage774 :
    indexedCliqueCoverage localPlan774 localIndex774 4434154246727 35184090838015 localTags774 = true := by decide +kernel

theorem localCovered774 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154246727 x) (upper : packedSubset x 35184090838015)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan774 localIndex774 localIndexSound774
    localCoverage774 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows774 kept (equal rfl ▸ correct) noClique absent

private def localKeys775 : List Nat := []

private def localRows775 : List SemanticReceipt := []

private theorem alignedRows775 :
    localRows775.map SemanticReceipt.core = localKeys775.map (fun c => c % 2^36) := by rfl

private def localPlan775 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group11_sharedEarTable
  accepted := localKeys775.contains
  exactCore := true

private def localIndex775 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound775 : checkSeedIndex localPlan775 localIndex775 = true :=
  index_of_summary_map localPlan775 (by decide +kernel)

private def localTags775 : Array Nat :=
  #[
  45
]

private theorem localCoverage775 :
    indexedCliqueCoverage localPlan775 localIndex775 4434154244615 35184090835967 localTags775 = true := by decide +kernel

theorem localCovered775 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154244615 x) (upper : packedSubset x 35184090835967)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan775 localIndex775 localIndexSound775
    localCoverage775 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows775 kept (equal rfl ▸ correct) noClique absent

private def localKeys776 : List Nat := []

private def localRows776 : List SemanticReceipt := []

private theorem alignedRows776 :
    localRows776.map SemanticReceipt.core = localKeys776.map (fun c => c % 2^36) := by rfl

private def localPlan776 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[23]'(by decide), batch0[24]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch0[62]'(by decide),
  batch1[48]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[14]'(by decide), batch3[58]'(by decide),
  batch4[35]'(by decide), batch5[29]'(by decide), batch5[31]'(by decide), batch5[32]'(by decide), batch6[5]'(by decide), batch6[26]'(by decide),
  batch8[7]'(by decide), batch8[46]'(by decide), batch8[49]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide),
  batch9[26]'(by decide), batch9[35]'(by decide), batch9[36]'(by decide), batch9[38]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide),
  batch10[46]'(by decide), batch11[31]'(by decide), batch12[5]'(by decide), batch12[23]'(by decide), batch13[9]'(by decide), batch13[34]'(by decide),
  batch13[35]'(by decide), batch13[60]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide), batch15[2]'(by decide), batch15[22]'(by decide),
  batch16[2]'(by decide), batch16[42]'(by decide), batch16[52]'(by decide), batch16[57]'(by decide), batch17[9]'(by decide), batch17[51]'(by decide),
  batch17[55]'(by decide), batch17[57]'(by decide), batch17[62]'(by decide), batch25[32]'(by decide), batch29[27]'(by decide), batch29[60]'(by decide),
  batch30[14]'(by decide), batch31[40]'(by decide), batch32[6]'(by decide), batch32[36]'(by decide), batch32[37]'(by decide), batch33[53]'(by decide),
  batch34[27]'(by decide), batch36[34]'(by decide), batch36[51]'(by decide), batch37[56]'(by decide), batch38[60]'(by decide), batch40[15]'(by decide),
  batch42[30]'(by decide), batch47[13]'(by decide), batch49[28]'(by decide), batch49[29]'(by decide), batch49[51]'(by decide), batch50[10]'(by decide),
  batch50[25]'(by decide), batch50[26]'(by decide), batch53[53]'(by decide), batch55[44]'(by decide), batch55[45]'(by decide), batch56[43]'(by decide),
  batch56[45]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys776.contains
  exactCore := true

private def localIndex776 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩,
  ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632061967, 3, [1, 4, 6, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434154246671, 3, [3, 4, 8, 9], 17⟩, ⟨4434154246695, 3, [0, 3, 8, 9], 25⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩,
  ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩,
  ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4438449209871, 3, [3, 7, 8, 9], 21⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4433648839183, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434154254863, 3, [2, 3, 4, 8], 29⟩,
  ⟨4433617641999, 3, [1, 4, 5, 8], 41⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4434171023895, 3, [3, 4, 6, 8], 35⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩, ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩,
  ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4437912601103, 2, [2, 3, 5, 7, 8], 25⟩, ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩, ⟨4442205473295, 3, [4, 7, 8], 30⟩, ⟨4441668342543, 3, [3, 4, 7, 8], 33⟩, ⟨4446500180495, 3, [3, 4, 6, 7], 31⟩,
  ⟨4450260374031, 3, [3, 4, 7, 8], 33⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩, ⟨4434171023911, 3, [3, 4, 6, 8], 35⟩, ⟨4434171023887, 3, [3, 4, 6, 8], 35⟩, ⟨4433114059559, 3, [3, 5, 6, 8], 31⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433147613743, 3, [3, 4, 6, 8], 33⟩, ⟨4434221353511, 3, [3, 4, 6, 8], 31⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4437912338967, 3, [3, 6, 7, 8], 35⟩,
  ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound776 : checkSeedIndex localPlan776 localIndex776 = true :=
  index_of_summary_map localPlan776 (by decide +kernel)

private def localTags776 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 399316903999321393374530426932243974465619464069333385247, 395485672454731761819954078779821848117349277272851283994, 3448164658739854662753715032651046163324477229999853641,
  3256601254607680139049469262627567344059035446642413579, 484930720276196267272651825964655175547167393249427492, 3448164658739854662753715032651046163324459491512877101, 3256601254607680139049471560241862332298057143390572558,
  2298771171710425666600909917199007530041269541843894308, 399700036653659179348724348980716657917584869862904823833, 396060311513589734089652184169861642770785148826493980703, 2298771080231360411963249405660247357601171651107426340,
  3927078284404075429324747538668223777602414632341471257, 3448164658739960171737165033458447669729173694640558105, 3160818821781027695534322980038378171354742149270077477, 393278281697115465850869133236345261269183949364940505122,
  3735513418747962489246745536857104240934038781614035018, 3160818821779622329332977940661020704923940573881700389, 1825829242873682759315304290800244444480068034865922082, 398359142516034937832024966247129223258139013243249164312,
  396539277753200006690637042217504033290885654583015379005, 397209751769028381188800423940327767254154188268064935976, 3160818821779622307883271846162057882137283795460755472, 3065036388863772668213602304841616362752335375400960034,
  392612287161237155089256135870134660535718104894357504033, 396730779774241112230912189244819680571234173517661995027, 392995313033807357221443422348290420447695652276435488809, 287434989519041264579914254746196805994314596077801516,
  3160818821779622307883271846162057882137266168646664196, 397305535755684570263120520947665782046852781065736814626, 3160818821779622307883271846162057882137265992822886423, 394623630559859080451171651072878035626349348937858809890,
  3256601254607680139049144342970379946981235082937700374, 394432061309095935738467895758417510841876822451299352612, 3160818821779622307883271846162057882137265992552943631, 396347717272494821327818718264333241833429934797240926242,
  2298771080231360433309107656514838093034353218591658048, 399795820547944273701043888947306018269161702468374626329, 2298771080231360411963575191871759401457443863578218528, 399700036653636878603582933623019005303226056961020264473,
  149074170544008617910598770765585141516043898523679
]

private theorem localCoverage776 :
    indexedCliqueCoverage localPlan776 localIndex776 4434154248711 35184090839999 localTags776 = true := by decide +kernel

theorem localCovered776 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154248711 x) (upper : packedSubset x 35184090839999)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan776 localIndex776 localIndexSound776
    localCoverage776 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows776 kept (equal rfl ▸ correct) noClique absent

private def localKeys777 : List Nat := []

private def localRows777 : List SemanticReceipt := []

private theorem alignedRows777 :
    localRows777.map SemanticReceipt.core = localKeys777.map (fun c => c % 2^36) := by rfl

private def localPlan777 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[14]'(by decide), batch2[42]'(by decide),
  batch2[43]'(by decide), batch2[44]'(by decide), batch2[47]'(by decide), batch2[51]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide),
  batch3[59]'(by decide), batch5[29]'(by decide), batch5[60]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch8[44]'(by decide),
  batch8[48]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch9[26]'(by decide), batch9[31]'(by decide), batch10[0]'(by decide),
  batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide),
  batch15[60]'(by decide), batch16[1]'(by decide), batch17[1]'(by decide), batch17[51]'(by decide), batch17[57]'(by decide), batch17[62]'(by decide),
  batch18[0]'(by decide), batch25[21]'(by decide), batch25[26]'(by decide), batch29[27]'(by decide), batch33[0]'(by decide), batch33[53]'(by decide),
  batch34[26]'(by decide), batch34[27]'(by decide), batch37[17]'(by decide), batch50[7]'(by decide), batch50[10]'(by decide), batch50[12]'(by decide),
  batch53[52]'(by decide), batch54[57]'(by decide), batch55[44]'(by decide), batch55[45]'(by decide), batch56[43]'(by decide), batch56[45]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys777.contains
  exactCore := true

private def localIndex777 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨4433615276639, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615276655, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276663, 3, [3, 4, 8, 9], 24⟩, ⟨4433615276879, 3, [3, 4, 8, 9], 27⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4434152149583, 3, [3, 4, 8, 9], 21⟩,
  ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450795145807, 3, [3, 4, 7, 8], 33⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩,
  ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩,
  ⟨4435762760263, 3, [3, 6, 7], 28⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205211215, 3, [3, 4, 6, 7], 33⟩, ⟨4434219258479, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4434219256423, 3, [3, 4, 6, 8], 31⟩,
  ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4434152157775, 3, [3, 4, 5, 6], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4437912338967, 3, [3, 6, 7, 8], 35⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound777 : checkSeedIndex localPlan777 localIndex777 = true :=
  index_of_summary_map localPlan777 (by decide +kernel)

private def localTags777 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 396826587053155913051829834925662469989080861157512708127, 2394559359065967566777143959374250699345601774247940136, 394623664173727706837633247009437245913565736340169883674,
  2298771080231360411963249405654202710057480370086285353, 392612262314592891087559333511889872490036276186475790361, 397209744552685646010213179279313880567397182562195410977, 3639730985919905678927973802494241228518890395018727427,
  3543948553069548485023318384675607412175639040249364519, 396443490936559755146733445251169435679378640347108671526, 2969248110027757063383897408405770224692254124050157584, 393857406172716406683183071897512456874775101663936053280,
  1245219856140357006088097010527708242384045506121764879, 392516438868821150902167721179687435868607240264454701074, 1245160026208385000119516653312744424394942729080868896, 392324857926691629493134991153390821908975642347058692114,
  1724076574563667613615771766195621076971599172707553310, 395198274003131370998615782269573970992906077142022357011, 1245159934552324956272206438581917572906589688777936924, 395581409489530005986243560382400396207882443325766303762,
  393857407634240341696753603267301389887465097686783103007, 2490341791983227017628437837893519006522635996266303503, 396251899764387085688713050492202254399663231060926267423, 34709035079928275803837673500284591935504
]

private theorem localCoverage777 :
    indexedCliqueCoverage localPlan777 localIndex777 4434154248775 35184090840063 localTags777 = true := by decide +kernel

theorem localCovered777 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154248775 x) (upper : packedSubset x 35184090840063)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan777 localIndex777 localIndexSound777
    localCoverage777 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows777 kept (equal rfl ▸ correct) noClique absent

private def localKeys778 : List Nat := [4434154243599, 4442744178191]

private def localRows778 : List SemanticReceipt := [(ofCompact SevenBitmap.row554 SevenBitmap.bank554 SevenBitmap.checked554), (ofCompact SevenBitmap.row1097 SevenBitmap.bank1097 SevenBitmap.checked1097)]

private theorem alignedRows778 :
    localRows778.map SemanticReceipt.core = localKeys778.map (fun c => c % 2^36) := by rfl

private def localPlan778 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide),
  batch2[8]'(by decide), batch3[60]'(by decide), batch4[14]'(by decide), batch5[32]'(by decide), batch7[27]'(by decide), batch8[7]'(by decide),
  batch9[14]'(by decide), batch9[24]'(by decide), batch9[28]'(by decide), batch9[34]'(by decide), batch9[38]'(by decide), batch10[10]'(by decide),
  batch10[11]'(by decide), batch10[46]'(by decide), batch11[31]'(by decide), batch12[23]'(by decide), batch13[9]'(by decide), batch13[40]'(by decide),
  batch13[60]'(by decide), batch13[61]'(by decide), batch14[41]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide),
  batch16[52]'(by decide), batch17[9]'(by decide), batch17[55]'(by decide), batch17[58]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide),
  batch18[1]'(by decide), batch18[3]'(by decide), batch18[14]'(by decide), batch18[34]'(by decide), batch18[55]'(by decide), batch29[50]'(by decide),
  batch29[59]'(by decide), batch30[13]'(by decide), batch30[14]'(by decide), batch30[21]'(by decide), batch31[43]'(by decide), batch32[0]'(by decide),
  batch32[3]'(by decide), batch32[4]'(by decide), batch32[30]'(by decide), batch32[57]'(by decide), batch33[47]'(by decide), batch33[51]'(by decide),
  batch33[52]'(by decide), batch34[60]'(by decide), batch35[1]'(by decide), batch35[12]'(by decide), batch35[20]'(by decide), batch35[31]'(by decide),
  batch36[28]'(by decide), batch36[34]'(by decide), batch36[43]'(by decide), batch36[48]'(by decide), batch37[3]'(by decide), batch39[16]'(by decide),
  batch40[13]'(by decide), batch42[29]'(by decide), batch42[33]'(by decide), batch43[0]'(by decide), batch43[4]'(by decide), batch43[25]'(by decide),
  batch43[54]'(by decide), batch49[27]'(by decide), batch51[23]'(by decide), batch52[32]'(by decide), batch53[15]'(by decide), batch53[44]'(by decide),
  batch53[53]'(by decide), batch55[44]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys778.contains
  exactCore := true

private def localIndex778 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩,
  ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4433615537687, 3, [4, 7, 8, 9], 29⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433648829975, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433615537703, 3, [4, 7, 8, 9], 24⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4434152677903, 3, [2, 3, 4, 5], 35⟩, ⟨4433080501799, 3, [3, 4, 8, 9], 29⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩,
  ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437944058391, 3, [2, 5, 7, 8], 43⟩,
  ⟨4438449209871, 3, [3, 7, 8, 9], 21⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502871623183, 3, [3, 4, 7, 9], 21⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩,
  ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4519514620431, 2, [1, 3, 7, 8, 9], 20⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨5533126903311, 2, [3, 5, 7, 8, 9], 17⟩, ⟨22025801319951, 3, [3, 4, 7, 9], 19⟩, ⟨4434152932879, 3, [3, 4, 5, 7], 43⟩,
  ⟨4434154251791, 3, [2, 3, 4, 8], 29⟩, ⟨4434154505743, 3, [2, 5, 8, 9], 17⟩, ⟨4433617641999, 3, [1, 4, 5, 8], 41⟩, ⟨4434154767887, 3, [3, 5, 6, 7], 23⟩, ⟨4434168931855, 3, [2, 4, 6, 8], 31⟩, ⟨4433632577031, 3, [3, 4, 6, 8], 31⟩,
  ⟨4434171020815, 3, [3, 4, 6, 8], 27⟩, ⟨4433097279015, 3, [3, 4, 6, 8], 29⟩, ⟨4434185700879, 3, [2, 3, 8, 9], 27⟩, ⟨4433649354255, 3, [3, 5, 7, 8], 33⟩, ⟨4433682908687, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4434221352463, 3, [2, 3, 8, 9], 17⟩,
  ⟨4433147610663, 3, [3, 4, 6, 8], 29⟩, ⟨4436299892231, 3, [2, 4, 7], 28⟩, ⟨4436301727239, 3, [2, 3, 4], 23⟩, ⟨4435779536399, 2, [1, 4, 6, 7, 8], 26⟩, ⟨4436333184527, 3, [2, 4, 7], 28⟩, ⟨4435829868047, 3, [1, 4, 6, 7], 30⟩,
  ⟨4437910767119, 3, [3, 5, 6, 7], 35⟩, ⟨4437912601103, 2, [2, 3, 5, 7, 8], 25⟩, ⟨4437929116175, 3, [3, 6, 7, 8], 31⟩, ⟨4437943797263, 3, [2, 3, 5, 8], 39⟩, ⟨4440057726479, 3, [1, 6, 7], 26⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩,
  ⟨4446500177423, 3, [2, 3, 6, 7], 26⟩, ⟨4450797241871, 2, [1, 3, 7, 8, 9], 22⟩, ⟨4450797502991, 3, [2, 5, 7, 8], 25⟩, ⟨4450864349711, 2, [2, 3, 6, 7, 8], 23⟩, ⟨4452942628367, 3, [1, 3, 6, 7], 37⟩, ⟨4455092208143, 3, [2, 3, 7, 8], 29⟩,
  ⟨4459387175439, 3, [1, 3, 7, 8], 28⟩, ⟨4434171020839, 3, [3, 4, 6, 8], 35⟩, ⟨4436300153359, 3, [2, 3, 4, 5], 30⟩, ⟨4442842744335, 3, [2, 3, 6, 8], 27⟩, ⟨4450797766159, 3, [2, 3, 7, 8], 25⟩, ⟨4502871885319, 3, [3, 7, 8, 9], 25⟩,
  ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound778 : checkSeedIndex localPlan778 localIndex778 = true :=
  index_of_summary_map localPlan778 (by decide +kernel)

private def localTags778 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 2969248202019723804349652297890230166582402614332358689, 397018191379177825922967837898473018429168107267530227744, 392612205225108895646785935832036003029753214900265750541,
  393468282732134144862244960086855029800060201908458754079, 1245218394640117576468381881401534535411307156611207171, 392324866695701453478552500375499818206673760282653949970, 393276720789525908754950166708461241797743620610158432285,
  2490341791983227038844492079121306007988078897507995648, 392420655065546791522962032197546498587940945116809658399, 394240497904941441753754227936371007152691825086564335642, 2490341791983227017628437837893517659907503848526778369,
  4214425582865943753947872057650424778259874019039772703, 3454156906796765420439395909957127934451193132754665519, 4118641688536249953008549040915959536618501866176974915, 3166863684008365313054014490606653170884189933355860012,
  397682642546489763496888194178460352756747394667323326498, 3448164658739854662754042566881117731508241569555812422, 395581403734177394684956809974520933517421144201977266213, 105743804448578113673702943892701021079484765537401180229,
  394617657310853739424272634154004563593149125538610024487, 3448164658739854662753715037643986132126867907789721679, 3065036480921245785191134978721115242301731084288659506, 396916383083866717102798301584951648180214352863572394017,
  397784450842224597683880275166974699692294847812535844895, 399412724430902122330051575194884041608666407676593897496, 3448164658739854662753715032651046163324477208523903028, 3549888186422201106162161091620376224756296216637472805,
  3256601254607680139049467757319076365350012200402948173, 1819864854067297464574490596632187574189831820821004324, 2969248110027757063383897408405770132459096898731114520, 2496370577515562949340875096465297971318954500389142560,
  397497048006233588273060126253582494870132050941620256799, 393468282732134144862244960086854954351724845738759098441, 3448164658739854662753715037585956862669497465730699267, 4310151107895561566898053524698019454342300838628888588,
  63
]

private theorem localCoverage778 :
    indexedCliqueCoverage localPlan778 localIndex778 4434154243591 35184090834495 localTags778 = true := by decide +kernel

theorem localCovered778 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154243591 x) (upper : packedSubset x 35184090834495)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan778 localIndex778 localIndexSound778
    localCoverage778 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows778 kept (equal rfl ▸ correct) noClique absent

private def localKeys779 : List Nat := []

private def localRows779 : List SemanticReceipt := []

private theorem alignedRows779 :
    localRows779.map SemanticReceipt.core = localKeys779.map (fun c => c % 2^36) := by rfl

private def localPlan779 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch4[14]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch8[49]'(by decide),
  batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch9[32]'(by decide), batch9[34]'(by decide),
  batch9[38]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch10[37]'(by decide), batch11[31]'(by decide), batch12[5]'(by decide),
  batch12[23]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide),
  batch16[52]'(by decide), batch17[2]'(by decide), batch17[9]'(by decide), batch17[55]'(by decide), batch17[57]'(by decide), batch31[38]'(by decide),
  batch32[32]'(by decide), batch32[33]'(by decide), batch32[57]'(by decide), batch33[39]'(by decide), batch33[52]'(by decide), batch36[47]'(by decide),
  batch40[12]'(by decide), batch48[8]'(by decide), batch50[53]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys779.contains
  exactCore := true

private def localIndex779 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080501799, 3, [3, 4, 8, 9], 29⟩,
  ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩,
  ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩,
  ⟨4434185701143, 3, [3, 5, 6, 8], 39⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433649354255, 3, [3, 5, 7, 8], 33⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4433147610663, 3, [3, 4, 6, 8], 29⟩, ⟨4437943796495, 3, [1, 3, 5, 8], 27⟩,
  ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩, ⟨4434154768143, 3, [3, 5, 6, 7], 29⟩, ⟨4434252808975, 3, [3, 5, 6, 8], 31⟩
]

private theorem localIndexSound779 : checkSeedIndex localPlan779 localIndex779 = true :=
  index_of_summary_map localPlan779 (by decide +kernel)

private def localTags779 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395102538338847713544815575996160763356392729720886788129, 3065036388862362857052744223633632370134438263120203785, 393665822307762003983433250613413728997644571061944188961,
  3160818821779622307883271846162057882137283580712652802, 392516427268019493594406867821588598433173374267344289826, 3065036388862362857052744223633632370134420636574158855, 3166794993253006819615800723364257923852368492949012513,
  2969248201194594169073322693111440187579444555206098978, 394623627635783968375514925574904467730748743519557451808, 1251146336647283776336133415842146543469335446778089507, 392420640359497384877685306046272548949234833198127710226,
  1245160025918473270688647328793448762917122051233157145, 392324849157681805507717481931281825611277524411463434258, 92166037603020406869481801631639703034540579950615
]

private theorem localCoverage779 :
    indexedCliqueCoverage localPlan779 localIndex779 4434154243847 35184090834751 localTags779 = true := by decide +kernel

theorem localCovered779 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154243847 x) (upper : packedSubset x 35184090834751)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan779 localIndex779 localIndexSound779
    localCoverage779 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows779 kept (equal rfl ▸ correct) noClique absent

private def localKeys780 : List Nat := []

private def localRows780 : List SemanticReceipt := []

private theorem alignedRows780 :
    localRows780.map SemanticReceipt.core = localKeys780.map (fun c => c % 2^36) := by rfl

private def localPlan780 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch8[10]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide),
  batch9[32]'(by decide), batch9[34]'(by decide), batch9[38]'(by decide), batch10[37]'(by decide), batch12[23]'(by decide), batch13[31]'(by decide),
  batch13[45]'(by decide), batch13[61]'(by decide), batch15[22]'(by decide), batch17[9]'(by decide), batch31[36]'(by decide), batch32[33]'(by decide),
  batch32[57]'(by decide), batch33[52]'(by decide), batch48[8]'(by decide), batch50[4]'(by decide), batch50[53]'(by decide), batch56[45]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys780.contains
  exactCore := true

private def localIndex780 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080501799, 3, [3, 4, 8, 9], 29⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437943796367, 3, [1, 3, 5, 8], 39⟩,
  ⟨4437977350799, 3, [3, 6, 7, 8], 31⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433649354255, 3, [3, 5, 7, 8], 33⟩, ⟨4433147610663, 3, [3, 4, 6, 8], 29⟩, ⟨4434154768143, 3, [3, 5, 6, 7], 29⟩, ⟨4434219255599, 3, [3, 4, 6, 8], 31⟩, ⟨4434252808975, 3, [3, 5, 6, 8], 31⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound780 : checkSeedIndex localPlan780 localIndex780 = true :=
  index_of_summary_map localPlan780 (by decide +kernel)

private def localTags780 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224977727496, 394719392530772170869274181866503055147800922622225547295, 1724076483106915354918200573147605731404548983544483863, 392899540922321698282200158531500800513186457688768774163,
  392707995056298373689288334910027765364651664360742322210, 392606253990398467009507553993963218634509302225918951450, 394623601329111304939568163479146721008582090978396344327, 3160818821779622307883271846162057882137283563532390402,
  393378438471580800848252196922499121917095212491974377506, 1438858704145040281601
]

private theorem localCoverage780 :
    indexedCliqueCoverage localPlan780 localIndex780 4434154243719 35184090834879 localTags780 = true := by decide +kernel

theorem localCovered780 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154243719 x) (upper : packedSubset x 35184090834879)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan780 localIndex780 localIndexSound780
    localCoverage780 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows780 kept (equal rfl ▸ correct) noClique absent

private def localKeys781 : List Nat := [4434154243663]

private def localRows781 : List SemanticReceipt := [(ofCompact SevenBitmap.row555 SevenBitmap.bank555 SevenBitmap.checked555)]

private theorem alignedRows781 :
    localRows781.map SemanticReceipt.core = localKeys781.map (fun c => c % 2^36) := by rfl

private def localPlan781 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[55]'(by decide), batch3[10]'(by decide),
  batch3[56]'(by decide), batch4[14]'(by decide), batch5[60]'(by decide), batch8[41]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide),
  batch9[9]'(by decide), batch9[10]'(by decide), batch9[23]'(by decide), batch9[24]'(by decide), batch9[32]'(by decide), batch10[0]'(by decide),
  batch10[1]'(by decide), batch10[37]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide), batch13[9]'(by decide),
  batch13[60]'(by decide), batch13[61]'(by decide), batch14[41]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch15[60]'(by decide),
  batch16[52]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch17[56]'(by decide),
  batch17[57]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch18[1]'(by decide), batch18[3]'(by decide), batch18[14]'(by decide),
  batch18[33]'(by decide), batch18[53]'(by decide), batch26[6]'(by decide), batch29[58]'(by decide), batch31[37]'(by decide), batch32[30]'(by decide),
  batch32[31]'(by decide), batch32[57]'(by decide), batch33[39]'(by decide), batch33[47]'(by decide), batch33[52]'(by decide), batch35[20]'(by decide),
  batch35[29]'(by decide), batch36[28]'(by decide), batch36[48]'(by decide), batch39[18]'(by decide), batch40[12]'(by decide), batch40[13]'(by decide),
  batch40[21]'(by decide), batch42[28]'(by decide), batch42[51]'(by decide), batch43[25]'(by decide), batch43[54]'(by decide), batch48[8]'(by decide),
  batch50[24]'(by decide), batch50[53]'(by decide), batch50[56]'(by decide), batch51[23]'(by decide), batch51[25]'(by decide), batch52[30]'(by decide),
  batch53[14]'(by decide), batch53[52]'(by decide), batch55[44]'(by decide), batch55[45]'(by decide), batch56[43]'(by decide), batch56[47]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys781.contains
  exactCore := true

private def localIndex781 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615275607, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433078404711, 3, [3, 4, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152670735, 3, [3, 5, 7, 9], 23⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩,
  ⟨4438449209871, 3, [3, 7, 8, 9], 21⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502871622223, 3, [3, 4, 7, 9], 21⟩,
  ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4519514620431, 2, [1, 3, 7, 8, 9], 20⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩,
  ⟨5533126902351, 3, [5, 8, 9], 19⟩, ⟨22025801318991, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4433648830039, 3, [3, 5, 6, 8], 35⟩, ⟨4434154250831, 3, [2, 3, 4, 8], 33⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4434185700879, 3, [2, 3, 8, 9], 27⟩,
  ⟨4433111959143, 3, [3, 5, 6, 8], 35⟩, ⟨4433649354255, 3, [3, 5, 7, 8], 33⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4433682908687, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433147610663, 3, [3, 4, 6, 8], 29⟩, ⟨4436333184527, 3, [2, 4, 7], 28⟩,
  ⟨4435829867087, 2, [2, 3, 4, 5, 6], 26⟩, ⟨4437910767119, 3, [3, 5, 6, 7], 35⟩, ⟨4437943797263, 3, [2, 3, 5, 8], 39⟩, ⟨4442744177231, 3, [3, 4, 7, 9], 23⟩, ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩, ⟨4446500177423, 3, [2, 3, 6, 7], 26⟩,
  ⟨4446502273551, 3, [3, 4, 7], 30⟩, ⟨4450797240911, 2, [1, 3, 7, 8, 9], 22⟩, ⟨4450862252623, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4455092208143, 3, [2, 3, 7, 8], 29⟩, ⟨4459387175439, 3, [1, 3, 7, 8], 28⟩, ⟨4434154768143, 3, [3, 5, 6, 7], 29⟩,
  ⟨4434221352527, 3, [2, 3, 8, 9], 21⟩, ⟨4434252808975, 3, [3, 5, 6, 8], 31⟩, ⟨4434252809807, 3, [3, 5, 6, 8], 31⟩, ⟨4436300153359, 3, [2, 3, 4, 5], 30⟩, ⟨4435764856391, 3, [3, 4, 7], 30⟩, ⟨4442274415183, 3, [3, 4, 6, 7], 27⟩,
  ⟨4450797765199, 3, [2, 3, 7, 8], 25⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4437912338967, 3, [3, 6, 7, 8], 35⟩, ⟨4437440480015, 3, [3, 6, 7, 8], 31⟩
]

private theorem localIndexSound781 : checkSeedIndex localPlan781 localIndex781 = true :=
  index_of_summary_map localPlan781 (by decide +kernel)

private def localTags781 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 397305486063625352165770525013583662466361876085540388895, 2394559359065967566777143959374250551771930556468629552, 394240497904941450941378134643253195635277550557218144282,
  2298771080231360411963249405646949062902131551046996020, 3927078284404075429324747538668223777602414632341471257, 3639731076506915944656563737298759529345971276464521259, 396060385959630825490033047268754891812382473441057116195,
  397976014246112847279692687428271380061696252138691301440, 395868743726625221498130448809407450517759261799570411590, 392516514959076662408428926426355009875570777047175729214, 395581466488093861891457370326108872144081311933143060517,
  2394559451013350852487822584741013041623463904231428126, 398933812266873344046108548418413169578122584034033729562, 2969248110027757063383897408405770150905278022487707699, 396922407484870433207514604801904040710306203059921944608,
  1245219856140357006088097010527708242381793706308997137, 392420638897995747546782387842587716232951813542195167250, 1245160026029979378689022989154782691707117177415667743, 392324852080685080169523318338651491043843563723328520210,
  1724076574429861440940060791272880499014477748931072029, 395102493031648846983380140595244790922748719054838038547, 1245159934552319511728373110072299395281545987755872283, 395772983124151340740761699390272846586098942963499597842,
  395389888559865453254011222854998180390254146414937509920, 3256601254607680139049468628855459614363768545489588282, 398742202095380084083119154788565367236585832073038659620, 479017483737223179451703268971087882632583379169054738,
  392797815933005318486713183262476694083891647372535660557, 7381127038609199837047787230102130304905628256615337984, 304945627144
]

private theorem localCoverage781 :
    indexedCliqueCoverage localPlan781 localIndex781 4434154243655 35184090834943 localTags781 = true := by decide +kernel

theorem localCovered781 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154243655 x) (upper : packedSubset x 35184090834943)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan781 localIndex781 localIndexSound781
    localCoverage781 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows781 kept (equal rfl ▸ correct) noClique absent

private def localKeys782 : List Nat := []

private def localRows782 : List SemanticReceipt := []

private theorem alignedRows782 :
    localRows782.map SemanticReceipt.core = localKeys782.map (fun c => c % 2^36) := by rfl

private def localPlan782 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide),
  batch2[6]'(by decide), batch3[60]'(by decide), batch4[14]'(by decide), batch5[31]'(by decide), batch5[32]'(by decide), batch8[7]'(by decide),
  batch9[14]'(by decide), batch9[15]'(by decide), batch9[24]'(by decide), batch9[25]'(by decide), batch9[34]'(by decide), batch9[35]'(by decide),
  batch9[38]'(by decide), batch10[20]'(by decide), batch10[46]'(by decide), batch11[31]'(by decide), batch12[23]'(by decide), batch13[9]'(by decide),
  batch13[40]'(by decide), batch13[60]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide),
  batch16[52]'(by decide), batch17[9]'(by decide), batch17[51]'(by decide), batch17[55]'(by decide), batch17[62]'(by decide), batch18[34]'(by decide),
  batch29[59]'(by decide), batch30[14]'(by decide), batch31[43]'(by decide), batch31[61]'(by decide), batch32[6]'(by decide), batch32[40]'(by decide),
  batch33[52]'(by decide), batch33[53]'(by decide), batch34[46]'(by decide), batch36[34]'(by decide), batch36[48]'(by decide), batch36[49]'(by decide),
  batch39[16]'(by decide), batch39[19]'(by decide), batch39[40]'(by decide), batch40[13]'(by decide), batch40[15]'(by decide), batch42[30]'(by decide),
  batch49[27]'(by decide), batch49[29]'(by decide), batch50[25]'(by decide), batch50[57]'(by decide), batch53[53]'(by decide), batch55[44]'(by decide),
  batch55[45]'(by decide), batch56[43]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys782.contains
  exactCore := true

private def localIndex782 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4433615537687, 3, [4, 7, 8, 9], 29⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433615537703, 3, [4, 7, 8, 9], 24⟩, ⟨4433615540751, 3, [4, 7, 8, 9], 24⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4433080501799, 3, [3, 4, 8, 9], 29⟩, ⟨4434154246671, 3, [3, 4, 8, 9], 17⟩,
  ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433111962127, 3, [4, 5, 8, 9], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩,
  ⟨4437944058391, 3, [2, 5, 7, 8], 43⟩, ⟨4438449209871, 3, [3, 7, 8, 9], 21⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨5533126903311, 2, [3, 5, 7, 8, 9], 17⟩,
  ⟨4434154251791, 3, [2, 3, 4, 8], 29⟩, ⟨4433617641999, 3, [1, 4, 5, 8], 41⟩, ⟨4434168931855, 3, [2, 4, 6, 8], 31⟩, ⟨4433095447047, 3, [4, 6, 7, 8], 33⟩, ⟨4434171023895, 3, [3, 4, 6, 8], 35⟩, ⟨4434185708047, 3, [4, 5, 6, 8], 31⟩,
  ⟨4433147610663, 3, [3, 4, 6, 8], 29⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4435225891343, 3, [2, 4, 7, 8], 32⟩, ⟨4437912601103, 2, [2, 3, 5, 7, 8], 25⟩, ⟨4437943797263, 3, [2, 3, 5, 8], 39⟩, ⟨4437943797287, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4442744181263, 3, [3, 4, 8, 9], 23⟩, ⟨4441701896719, 3, [4, 6, 7, 8], 33⟩, ⟨4446500177423, 3, [2, 3, 6, 7], 26⟩, ⟨4446500180495, 3, [3, 4, 6, 7], 31⟩, ⟨4450260374031, 3, [3, 4, 7, 8], 33⟩,
  ⟨4434171020839, 3, [3, 4, 6, 8], 35⟩, ⟨4434171023887, 3, [3, 4, 6, 8], 35⟩, ⟨4433147613743, 3, [3, 4, 6, 8], 33⟩, ⟨4433179070991, 3, [3, 4, 6, 8], 33⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩,
  ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4437912338967, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound782 : checkSeedIndex localPlan782 localIndex782 = true :=
  index_of_summary_map localPlan782 (by decide +kernel)

private def localTags782 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 2969248201752115202254844037988799856760785753044287521, 397497078697701069305850700444320705579566341868180537376, 392707986196413013700433332521232897353729386095402225678,
  393468282732134144862244960086855029818507227461439983647, 1724076483108313936381910611999442732436920119112699908, 395102493031738049964174263087810933795839312500861960211, 392324857926691629493134991153390821910133647980816175131,
  2969248110027757063384221139662204552368846358967947267, 2496294579430421061819202207658582905982250925485522976, 392516437498397148397774408618382137991485952011282677791, 3160818821779622307883271846162057882137283606482522151,
  3065036388863762459680285925945931540935458103885037602, 393091151095176678124120578138572136459011536949199634465, 395102493031559644002586018102678648049658125608814116883, 392324855003688354831329154746021156477556068194908442651,
  1724076483106915375833093911430400231722266280138051587, 3735513418747962489246745536482261419576510792636825619, 3448164750531115717613639200377295615768439842904014888, 395389843254297318838245747492018974992551500710754127921,
  3831295851576018959288342646390428755272139775010869301, 3262616886692171439314592183956841179142437966933852201, 3735513418747962489246745541459484633280925465716260900, 3160818821779622329249900160968021888839231276936990745,
  1825846780581116894464148923437421765101885314593718306, 396922408946617374630986522965411508873222753547707809816, 395198322232685402918412082991173450630245743320122527789, 396251917210459366026976847585731175353242916943997767728,
  3160818821779622307883271846162057882137283722447097894, 3065036388863762459685478460490162874071230087411531810, 393665857384314219106503885929521856989304224139027021857, 395294060820419737630676321150368660463741678599383023635,
  392707992042419563024045005335972228220010463157931544604, 1819864762097626385907232375359461219304577839207813150, 394910973472477974355238707979557746040707509412196581400, 392612187777830980569341949168691681372458879097077305367,
  3065036388862362857052744228573379326169246567829999643, 2969248200860085054129905752470488947727558019909812257, 396060305668051503839254562978703598327251986183144669216, 270852034568
]

private theorem localCoverage782 :
    indexedCliqueCoverage localPlan782 localIndex782 4434154247687 35184090838591 localTags782 = true := by decide +kernel

theorem localCovered782 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154247687 x) (upper : packedSubset x 35184090838591)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan782 localIndex782 localIndexSound782
    localCoverage782 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows782 kept (equal rfl ▸ correct) noClique absent

private def localKeys783 : List Nat := []

private def localRows783 : List SemanticReceipt := []

private theorem alignedRows783 :
    localRows783.map SemanticReceipt.core = localKeys783.map (fun c => c % 2^36) := by rfl

private def localPlan783 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch4[14]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch8[46]'(by decide),
  batch8[49]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch9[25]'(by decide),
  batch9[34]'(by decide), batch9[38]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch11[31]'(by decide), batch12[5]'(by decide),
  batch12[23]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide),
  batch17[2]'(by decide), batch17[9]'(by decide), batch17[51]'(by decide), batch17[57]'(by decide), batch31[38]'(by decide), batch32[32]'(by decide),
  batch32[33]'(by decide), batch32[36]'(by decide), batch33[39]'(by decide), batch33[52]'(by decide), batch38[60]'(by decide), batch50[4]'(by decide),
  batch50[10]'(by decide), batch56[43]'(by decide), batch56[45]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys783.contains
  exactCore := true

private def localIndex783 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433080501799, 3, [3, 4, 8, 9], 29⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩,
  ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4434185701143, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4433147610663, 3, [3, 4, 6, 8], 29⟩, ⟨4441668342543, 3, [3, 4, 7, 8], 33⟩, ⟨4434219255599, 3, [3, 4, 6, 8], 31⟩,
  ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4437912338967, 3, [3, 6, 7, 8], 35⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound783 : checkSeedIndex localPlan783 localIndex783 = true :=
  index_of_summary_map localPlan783 (by decide +kernel)

private def localTags783 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395006755906019657415066730480136291672041557354113794081, 3065036388862362857052744223633632370134438267415236618, 393761601817542183960979198475784254887065074239642140705,
  3160818821779622307883271846162057882137283580712718338, 392516428729498829839828889907300357224567214813793746978, 3065036388862362857052744223633632370134420636574158856, 394910938305896267618003353628920994481870881001432023073,
  1819864762099020522707391957085677241812833827555512344, 394432061308471496816556196454536792704185773791284625432, 1819864762097626385844924258424846894485508460374986790, 394336278875643440006242617096636603018904719715173203992,
  21459077858217221041322212444775056936997
]

private theorem localCoverage783 :
    indexedCliqueCoverage localPlan783 localIndex783 4434154247943 35184090838847 localTags783 = true := by decide +kernel

theorem localCovered783 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154247943 x) (upper : packedSubset x 35184090838847)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan783 localIndex783 localIndexSound783
    localCoverage783 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows783 kept (equal rfl ▸ correct) noClique absent

private def localKeys784 : List Nat := []

private def localRows784 : List SemanticReceipt := []

private theorem alignedRows784 :
    localRows784.map SemanticReceipt.core = localKeys784.map (fun c => c % 2^36) := by rfl

private def localPlan784 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch3[61]'(by decide), batch4[14]'(by decide), batch4[15]'(by decide),
  batch5[29]'(by decide), batch5[31]'(by decide), batch5[32]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide),
  batch7[2]'(by decide), batch8[46]'(by decide), batch8[50]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch9[34]'(by decide),
  batch9[38]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[31]'(by decide), batch12[23]'(by decide), batch13[9]'(by decide),
  batch13[61]'(by decide), batch14[24]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide),
  batch20[43]'(by decide), batch25[24]'(by decide), batch28[0]'(by decide), batch31[36]'(by decide), batch32[33]'(by decide), batch33[39]'(by decide),
  batch33[52]'(by decide), batch33[53]'(by decide), batch49[43]'(by decide), batch50[4]'(by decide), batch50[5]'(by decide), batch50[8]'(by decide),
  batch56[43]'(by decide), batch56[45]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys784.contains
  exactCore := true

private def localIndex784 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433080501799, 3, [3, 4, 8, 9], 29⟩,
  ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩,
  ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433147610663, 3, [3, 4, 6, 8], 29⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4434185701031, 3, [3, 5, 6, 8], 39⟩, ⟨4434219255599, 3, [3, 4, 6, 8], 31⟩, ⟨4434219255463, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258511, 3, [3, 4, 6, 8], 31⟩,
  ⟨4437912338967, 3, [3, 6, 7, 8], 35⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound784 : checkSeedIndex localPlan784 localIndex784 = true :=
  index_of_summary_map localPlan784 (by decide +kernel)

private def localTags784 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 396539268984793694601723346776164990530544619701412102176, 2969248110027757063383897408405693855175166816551309351, 395868803647144204471608398235295194864429959337748791328,
  3065036388862362857052744223633632371289893029632675857, 393761613509800593868078260728686576530853503942801883169, 2969248110027757063383897408405693854016615717920116746, 392414692047788846293386374684167697178651777432285151264,
  1724076574385258929716667652664475799147695671792242695, 392899540922076390085016321676943907612187325712202989587, 1724076483108308491806922393132250928226821196576002079, 392899530691564928768695894251150078598206188120675188755,
  383128271127725653228962770508312375278650854212636703, 3256601254607680139049144342970379946981235082671292421, 394336277415011544349849864219494675591722326730015703076, 3256601254607680139049144342970379946981235082668609560,
  393186888220829561574806818767093031087279334026289872932, 3065036388862362857052744223633632370134420636310573070, 392707995057013382146124045866157806769517540765090316321, 3160818821779622307883271846162057882137283572122456075,
  393378441394472577909153178672488534395971987086332133410, 3160818821779622307883271846162057882137265992823607299, 393282660423168458494376314220309623704231078215677116450, 335277199363
]

private theorem localCoverage784 :
    indexedCliqueCoverage localPlan784 localIndex784 4434154247815 35184090838975 localTags784 = true := by decide +kernel

theorem localCovered784 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154247815 x) (upper : packedSubset x 35184090838975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan784 localIndex784 localIndexSound784
    localCoverage784 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows784 kept (equal rfl ▸ correct) noClique absent

private def localKeys785 : List Nat := []

private def localRows785 : List SemanticReceipt := []

private theorem alignedRows785 :
    localRows785.map SemanticReceipt.core = localKeys785.map (fun c => c % 2^36) := by rfl

private def localPlan785 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[21]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[51]'(by decide),
  batch2[55]'(by decide), batch3[10]'(by decide), batch3[56]'(by decide), batch4[14]'(by decide), batch4[15]'(by decide), batch5[59]'(by decide),
  batch5[60]'(by decide), batch7[2]'(by decide), batch8[41]'(by decide), batch8[44]'(by decide), batch8[48]'(by decide), batch9[9]'(by decide),
  batch9[10]'(by decide), batch9[24]'(by decide), batch9[25]'(by decide), batch10[0]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide),
  batch12[4]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide), batch14[24]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide),
  batch15[60]'(by decide), batch17[1]'(by decide), batch17[51]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch18[34]'(by decide),
  batch25[24]'(by decide), batch25[26]'(by decide), batch28[0]'(by decide), batch31[37]'(by decide), batch32[31]'(by decide), batch32[34]'(by decide),
  batch33[52]'(by decide), batch33[53]'(by decide), batch34[46]'(by decide), batch38[58]'(by decide), batch41[54]'(by decide), batch50[3]'(by decide),
  batch50[8]'(by decide), batch53[52]'(by decide), batch54[57]'(by decide), batch55[44]'(by decide), batch55[45]'(by decide), batch56[43]'(by decide),
  batch56[45]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys785.contains
  exactCore := true

private def localIndex785 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4437910241935, 3, [3, 7, 8, 9], 27⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩,
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615275607, 3, [3, 4, 8, 9], 27⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4433078404711, 3, [3, 4, 8, 9], 27⟩, ⟨4434152149583, 3, [3, 4, 8, 9], 21⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨5533126903311, 2, [3, 5, 7, 8, 9], 17⟩,
  ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433111959143, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433147610663, 3, [3, 4, 6, 8], 29⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4435225891343, 3, [2, 4, 7, 8], 32⟩, ⟨4441668342351, 3, [3, 4, 6, 7], 33⟩, ⟨4450258276943, 3, [3, 4, 7, 8], 33⟩, ⟨4434219255399, 3, [3, 4, 6, 8], 31⟩,
  ⟨4434219258511, 3, [3, 4, 6, 8], 31⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4434152157775, 3, [3, 4, 5, 6], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4437912338967, 3, [3, 6, 7, 8], 35⟩,
  ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound785 : checkSeedIndex localPlan785 localIndex785 = true :=
  index_of_summary_map localPlan785 (by decide +kernel)

private def localTags785 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 396922375332079723527704639313509381152436803408555409439, 2490341791983227017628437837893593549816845287284215854, 397018154841859903164963027245018565790098598653688021023,
  2969248110027757063383897408405769542163286406879907883, 396443498244023348477788741219195927090660872152548442144, 2490341791983227017628437837893517659908348299222913042, 397305510908818685821560938196641782860897799125958918175,
  396156098332193858661192837450311430462753752725869105203, 394330315858465323679724644502128587606122102372189802548, 3735513418747962489246745541457067113692659516112965687, 396635057264096622850281367489834797230787153917063266344,
  3160818821779622307883271846162057882137283804052000794, 394719408607892312858931452114444909847527913174161686562, 3160818821779622307883271846162057882137265992822558743, 393761585741269492747600969460046104866740889401610731554,
  1819864762097640316148803026286215821679205651816648718, 395677232935124727881534038861208481924355553223752876056, 1819864762097626385928002355058301006142131564672061500, 395581450502118262727655646071606762249271060233216131096,
  2298771080231360433267568727063928797519458687011065915, 397975971862520762512224018460201529580603986999865114649, 1819864762097626364566894663595972022269568910135201820, 395485627147445064636588197251297370265522431590401638424,
  393857346251015471985129993762381098493489994865808900129, 3256601254607680139049144342970379946981235082936848387, 392612211161747062170937281697955402741371507006489493540, 433796616236
]

private theorem localCoverage785 :
    indexedCliqueCoverage localPlan785 localIndex785 4434154247751 35184090839039 localTags785 = true := by decide +kernel

theorem localCovered785 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154247751 x) (upper : packedSubset x 35184090839039)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan785 localIndex785 localIndexSound785
    localCoverage785 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows785 kept (equal rfl ▸ correct) noClique absent

private def localKeys786 : List Nat := []

private def localRows786 : List SemanticReceipt := []

private theorem alignedRows786 :
    localRows786.map SemanticReceipt.core = localKeys786.map (fun c => c % 2^36) := by rfl

private def localPlan786 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group11_sharedEarTable
  accepted := localKeys786.contains
  exactCore := true

private def localIndex786 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound786 : checkSeedIndex localPlan786 localIndex786 = true :=
  index_of_summary_map localPlan786 (by decide +kernel)

private def localTags786 : Array Nat :=
  #[
  373665103884
]

private theorem localCoverage786 :
    indexedCliqueCoverage localPlan786 localIndex786 4434154245639 35184090841087 localTags786 = true := by decide +kernel

theorem localCovered786 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154245639 x) (upper : packedSubset x 35184090841087)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan786 localIndex786 localIndexSound786
    localCoverage786 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows786 kept (equal rfl ▸ correct) noClique absent

private def localKeys787 : List Nat := [4434154373647, 4434154373655, 4434154373663, 4434154373671, 4434154373679, 4434154373687]

private def localRows787 : List SemanticReceipt := [(ofCompact SevenBitmap.row562 SevenBitmap.bank562 SevenBitmap.checked562), (ofCompact SevenBitmap.row563 SevenBitmap.bank563 SevenBitmap.checked563), (ofCompact SevenBitmap.row564 SevenBitmap.bank564 SevenBitmap.checked564), (ofCompact SevenBitmap.row565 SevenBitmap.bank565 SevenBitmap.checked565), (ofCompact SevenBitmap.row566 SevenBitmap.bank566 SevenBitmap.checked566), (ofCompact SevenBitmap.row567 SevenBitmap.bank567 SevenBitmap.checked567)]

private theorem alignedRows787 :
    localRows787.map SemanticReceipt.core = localKeys787.map (fun c => c % 2^36) := by rfl

private def localPlan787 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch1[47]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide),
  batch1[55]'(by decide), batch2[1]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[9]'(by decide), batch2[10]'(by decide),
  batch2[18]'(by decide), batch2[22]'(by decide), batch2[27]'(by decide), batch5[32]'(by decide), batch7[44]'(by decide), batch8[7]'(by decide),
  batch9[17]'(by decide), batch9[38]'(by decide), batch10[7]'(by decide), batch10[8]'(by decide), batch10[10]'(by decide), batch10[43]'(by decide),
  batch10[44]'(by decide), batch11[31]'(by decide), batch12[16]'(by decide), batch12[23]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide),
  batch14[41]'(by decide), batch14[49]'(by decide), batch15[17]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch16[51]'(by decide),
  batch16[52]'(by decide), batch17[9]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch17[59]'(by decide), batch18[1]'(by decide),
  batch18[12]'(by decide), batch18[14]'(by decide), batch18[22]'(by decide), batch18[36]'(by decide), batch18[52]'(by decide), batch19[0]'(by decide),
  batch19[1]'(by decide), batch19[2]'(by decide), batch29[22]'(by decide), batch29[54]'(by decide), batch30[11]'(by decide), batch30[16]'(by decide),
  batch30[17]'(by decide), batch30[24]'(by decide), batch30[25]'(by decide), batch30[26]'(by decide), batch32[9]'(by decide), batch32[10]'(by decide),
  batch32[11]'(by decide), batch32[43]'(by decide), batch32[53]'(by decide), batch32[61]'(by decide), batch33[4]'(by decide), batch33[5]'(by decide),
  batch33[31]'(by decide), batch33[55]'(by decide), batch36[26]'(by decide), batch36[33]'(by decide), batch39[16]'(by decide), batch39[35]'(by decide),
  batch42[22]'(by decide), batch42[32]'(by decide), batch48[13]'(by decide), batch48[14]'(by decide), batch48[15]'(by decide), batch49[32]'(by decide),
  batch50[45]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys787.contains
  exactCore := true

private def localIndex787 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩,
  ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433078796815, 3, [5, 7, 8, 9], 23⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4434169053711, 3, [4, 5, 8, 9], 23⟩, ⟨4434169053719, 3, [4, 5, 8, 9], 23⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434219385367, 3, [3, 6, 7, 8], 27⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩,
  ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441668469263, 3, [3, 4, 7, 9], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501798011407, 3, [5, 7, 8, 9], 15⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩,
  ⟨4571056325143, 2, [3, 4, 7, 8, 9], 20⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨4707958407719, 2, [3, 4, 7, 8, 9], 19⟩, ⟨5533127033359, 3, [5, 8, 9], 23⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨22025264579087, 3, [7, 8, 9], 23⟩,
  ⟨22026338320919, 3, [0, 7, 8, 9], 19⟩, ⟨22026338320935, 3, [3, 4, 7, 9], 19⟩, ⟨4433078805007, 3, [4, 5, 7, 8], 45⟩, ⟨4434153062927, 3, [3, 4, 5, 7], 33⟩, ⟨4434154381839, 3, [3, 4, 7, 8], 31⟩, ⟨4434154635799, 3, [5, 6, 7, 8], 37⟩,
  ⟨4433080893991, 3, [5, 6, 7, 8], 33⟩, ⟨4434154897935, 3, [3, 5, 7, 8], 21⟩, ⟨4434154897943, 3, [3, 5, 7, 8], 29⟩, ⟨4433081156135, 3, [3, 5, 7, 8], 29⟩, ⟨4433097409063, 3, [4, 5, 8, 9], 27⟩, ⟨4433634673167, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433097802279, 3, [5, 6, 7, 8], 39⟩, ⟨4433112089103, 3, [3, 7, 8, 9], 33⟩, ⟨4433112351247, 3, [3, 5, 7, 8], 51⟩, ⟨4433112613391, 3, [3, 5, 7, 8], 35⟩, ⟨4434187928087, 3, [3, 6, 7, 8], 35⟩, ⟨4433114186279, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433665737231, 3, [1, 3, 6, 8], 31⟩, ⟨4433147740711, 3, [3, 6, 7, 8], 31⟩, ⟨4437910635023, 3, [2, 5, 7, 8], 43⟩, ⟨4437912470031, 3, [3, 5, 7, 8], 39⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4442224083471, 2, [1, 3, 4, 6, 8], 24⟩,
  ⟨4450258665999, 3, [2, 5, 7, 8], 35⟩, ⟨4450260501007, 3, [2, 3, 7, 8], 27⟩, ⟨4434154897951, 3, [3, 5, 7, 8], 33⟩, ⟨4433081156143, 3, [3, 5, 7, 8], 33⟩, ⟨4433081156151, 3, [3, 5, 7, 8], 33⟩, ⟨4433097933319, 3, [0, 3, 5, 8], 35⟩,
  ⟨4434221482519, 3, [3, 6, 7, 8], 39⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound787 : checkSeedIndex localPlan787 localIndex787 = true :=
  index_of_summary_map localPlan787 (by decide +kernel)

private def localTags787 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 397012194747127534341986444653269188386931089300607074337, 398742209402286151638136095689737888177175021168827499590, 395485670992405000978976535362768626293275051433142063169,
  1724076483108314276871971071115366834864407098116739101, 3735513418747962489246745536482261419576510792636825619, 396347647120038502411296604709537507049403753674043883560, 3160818821779622307883599538800097353825242899474944000,
  397682628022439539302016322885036133957805639736553111586, 3160818821779622307883271846162057882137283627960307789, 102683208010792133517981423785997768798046459984785702946, 398454924948350086031073525267967256947046497847886939185,
  395006757366852266264935994295240907306524469023773163545, 2298771080231360411963249405660248113934285744071970841, 3927078284404075429324747538668223777602414632341471257, 3639731076573819881331683450153942575605140435292127275,
  393091209555285747564078253879320131201714874296379637799, 2969248201328402404835502212249875566558588005360668715, 395773016829943649384486378949351436237648672117328248864, 106035550775200777780998387384406847423313173887552458821,
  3160818821779622307883271851170713204054719492872671267, 398359079670996240114468112791342003214643444218436255778, 3549908556791185716478093536360255336243938191499006011, 397299495368993750128337365255789314090075423442228416530,
  3448164658739854662753715032651046163324459491512881202, 393565624611027827157761798068765930639639248776917811237, 2490341884242805082963513720743861478885190911731961936, 394527845203403319946737338567688275879754535997980803103,
  2969248110027757063383897408405693855173759518980640833, 4501769958324537076477600872235381652551101162167795744, 394719410069059432546335666209829815169106368861534359599, 392612187778076288766525786023248574273457993404150452247,
  21459134977127247442778189862105773772831
]

private theorem localCoverage787 :
    indexedCliqueCoverage localPlan787 localIndex787 4434154373639 35184090964543 localTags787 = true := by decide +kernel

theorem localCovered787 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154373639 x) (upper : packedSubset x 35184090964543)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan787 localIndex787 localIndexSound787
    localCoverage787 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows787 kept (equal rfl ▸ correct) noClique absent

private def localKeys788 : List Nat := []

private def localRows788 : List SemanticReceipt := []

private theorem alignedRows788 :
    localRows788.map SemanticReceipt.core = localKeys788.map (fun c => c % 2^36) := by rfl

private def localPlan788 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch8[49]'(by decide), batch9[11]'(by decide),
  batch9[12]'(by decide), batch9[13]'(by decide), batch9[32]'(by decide), batch9[38]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide),
  batch10[43]'(by decide), batch11[31]'(by decide), batch12[5]'(by decide), batch12[23]'(by decide), batch12[50]'(by decide), batch13[61]'(by decide),
  batch14[49]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch16[52]'(by decide), batch17[2]'(by decide), batch17[9]'(by decide),
  batch17[55]'(by decide), batch17[57]'(by decide), batch29[42]'(by decide), batch29[43]'(by decide), batch30[3]'(by decide), batch32[2]'(by decide),
  batch33[1]'(by decide), batch33[5]'(by decide), batch33[55]'(by decide), batch36[19]'(by decide), batch48[14]'(by decide), batch48[20]'(by decide),
  batch50[15]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys788.contains
  exactCore := true

private def localIndex788 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩,
  ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩,
  ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4433079059215, 3, [3, 5, 7, 8], 31⟩, ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩, ⟨4433080632103, 3, [3, 7, 8, 9], 25⟩, ⟨4433097278247, 3, [3, 5, 6, 8], 31⟩,
  ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4433114186279, 3, [3, 6, 7, 8], 35⟩, ⟨4433147740711, 3, [3, 6, 7, 8], 31⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4433081156143, 3, [3, 5, 7, 8], 33⟩, ⟨4433081156391, 3, [3, 5, 7, 8], 37⟩,
  ⟨4434219385623, 2, [3, 4, 5, 6, 8], 28⟩
]

private theorem localIndexSound788 : checkSeedIndex localPlan788 localIndex788 = true :=
  index_of_summary_map localPlan788 (by decide +kernel)

private def localTags788 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395102538338803111033555836858798582726590947620030644257, 3065036388862362857052744223633632370134438250235236387, 393378479393916551037223974524168543987272450633627729953,
  3160818821779622307883271846162057882137283576417619995, 394910947166117532602585086391254276061876307363623075874, 3065036388862362857052744223633632370134420636574093318, 395485649070348739650483559351483749867033725797492981793,
  3262570118461371888292668258436587347048288496332312590, 1251144875123350123791222054562511765359887780552376356, 392420637436494110215879469638902883516668793886262624274, 1245160025896172185337556968492332323360901826132250646,
  392324847696180168176814563727596992894994504755530891282, 92166015301935055779121500515218593558389188595732
]

private theorem localCoverage788 :
    indexedCliqueCoverage localPlan788 localIndex788 4434154373895 35184090964799 localTags788 = true := by decide +kernel

theorem localCovered788 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154373895 x) (upper : packedSubset x 35184090964799)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan788 localIndex788 localIndexSound788
    localCoverage788 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows788 kept (equal rfl ▸ correct) noClique absent

private def localKeys789 : List Nat := []

private def localRows789 : List SemanticReceipt := []

private theorem alignedRows789 :
    localRows789.map SemanticReceipt.core = localKeys789.map (fun c => c % 2^36) := by rfl

private def localPlan789 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide),
  batch1[31]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch3[55]'(by decide), batch5[29]'(by decide),
  batch5[32]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[32]'(by decide),
  batch9[38]'(by decide), batch10[43]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide), batch12[23]'(by decide),
  batch12[49]'(by decide), batch12[50]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide),
  batch15[59]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide), batch20[15]'(by decide), batch20[16]'(by decide), batch22[53]'(by decide),
  batch25[9]'(by decide), batch28[28]'(by decide), batch29[14]'(by decide), batch29[15]'(by decide), batch29[40]'(by decide), batch29[43]'(by decide),
  batch29[57]'(by decide), batch31[36]'(by decide), batch33[1]'(by decide), batch33[4]'(by decide), batch33[5]'(by decide), batch33[43]'(by decide),
  batch46[38]'(by decide), batch47[55]'(by decide), batch48[18]'(by decide), batch48[19]'(by decide), batch50[17]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys789.contains
  exactCore := true

private def localIndex789 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩,
  ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩,
  ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩,
  ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4433615405727, 3, [3, 5, 8, 9], 27⟩, ⟨4433615405743, 3, [3, 5, 8, 9], 27⟩, ⟨4433617502871, 3, [0, 3, 8, 9], 25⟩,
  ⟨4433634149015, 3, [3, 5, 6, 8], 31⟩, ⟨4434152276623, 3, [3, 7, 8, 9], 25⟩, ⟨4434152407703, 3, [3, 4, 5, 7], 39⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433080500903, 3, [0, 3, 8, 9], 29⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4434187928087, 3, [3, 6, 7, 8], 35⟩, ⟨4433114186279, 3, [3, 6, 7, 8], 35⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682514839, 3, [3, 4, 5, 6, 8], 41⟩, ⟨4434152800951, 3, [3, 5, 7, 8], 41⟩, ⟨4434154898071, 3, [3, 5, 7, 8], 41⟩, ⟨4433081156263, 3, [3, 5, 7, 8], 37⟩, ⟨4434219385495, 2, [3, 4, 5, 6, 8], 28⟩
]

private theorem localIndexSound789 : checkSeedIndex localPlan789 localIndex789 = true :=
  index_of_summary_map localPlan789 (by decide +kernel)

private def localTags789 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 396730838234798612616672207869342456201425613532220686368, 2969248110027757063383897408405693855173477979577847851, 396635064570980380132053312278392148473820676555060346912,
  3065036388862362857052744223633632371289330204235927588, 393570063259294657687274870019840023201225587726542307361, 2969248110027757063383897408405693854016615709330247729, 392995323354993649195559612149077567905681539239086456864,
  392995323354949047705162228439250241807264479214473383960, 392420628758918724813454327072820120560787283554683060258, 395575464100824742042487687249186629479200612031493439501, 484892720118596230224495569400566161305866446500728840,
  395479683129520623988840290559989735155224440836356964365, 6040189055757443341773503463592274437659458166577369088, 3065036388862362857052744223633632370145961114645823491, 396443493859919837648451982038336191386472329868319260705,
  3065036388862362857052744223633632370134438288890531891, 393665842769119439495495053752574758088750323792424861729, 2490341791983227017628437837893517658774004134489034793, 393091101312619661950738380892160820264574644252936503327,
  393091098389616387267799573648541812920521163794084794375, 392516465266459939313512162530114300405159070559637737479, 3448164658739854662753715032651046163324459491512881153, 392420628758918724813594520197171866829486215551592697873,
  3448164658739854662753715032651046163324459491512877061, 392420628758918724813584135603454797174228873083957022731, 78
]

private theorem localCoverage789 :
    indexedCliqueCoverage localPlan789 localIndex789 4434154373767 35184090964927 localTags789 = true := by decide +kernel

theorem localCovered789 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154373767 x) (upper : packedSubset x 35184090964927)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan789 localIndex789 localIndexSound789
    localCoverage789 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows789 kept (equal rfl ▸ correct) noClique absent

private def localKeys790 : List Nat := []

private def localRows790 : List SemanticReceipt := []

private theorem alignedRows790 :
    localRows790.map SemanticReceipt.core = localKeys790.map (fun c => c % 2^36) := by rfl

private def localPlan790 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide),
  batch1[31]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[55]'(by decide),
  batch3[56]'(by decide), batch5[29]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide),
  batch8[62]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[31]'(by decide), batch9[32]'(by decide), batch10[0]'(by decide),
  batch10[1]'(by decide), batch10[43]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide),
  batch12[16]'(by decide), batch12[49]'(by decide), batch12[50]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide),
  batch15[17]'(by decide), batch15[22]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide),
  batch17[55]'(by decide), batch17[57]'(by decide), batch18[1]'(by decide), batch22[53]'(by decide), batch28[26]'(by decide), batch28[28]'(by decide),
  batch28[52]'(by decide), batch29[39]'(by decide), batch29[40]'(by decide), batch30[2]'(by decide), batch31[53]'(by decide), batch32[43]'(by decide),
  batch33[0]'(by decide), batch33[1]'(by decide), batch33[4]'(by decide), batch33[43]'(by decide), batch33[55]'(by decide), batch35[55]'(by decide),
  batch36[19]'(by decide), batch36[33]'(by decide), batch42[32]'(by decide), batch43[60]'(by decide), batch46[37]'(by decide), batch47[54]'(by decide),
  batch48[16]'(by decide), batch48[17]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys790.contains
  exactCore := true

private def localIndex790 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩,
  ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4441668469263, 3, [3, 4, 7, 9], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4433617502871, 3, [0, 3, 8, 9], 25⟩, ⟨4434152276567, 3, [3, 7, 8, 9], 25⟩, ⟨4434152276623, 3, [3, 7, 8, 9], 25⟩,
  ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4434152800855, 3, [3, 5, 7, 8], 35⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4434154373711, 3, [3, 7, 8, 9], 21⟩, ⟨4433095311951, 3, [3, 4, 5, 8], 39⟩, ⟨4433112089103, 3, [3, 7, 8, 9], 33⟩,
  ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4434187928087, 3, [3, 6, 7, 8], 35⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4433147740711, 3, [3, 6, 7, 8], 31⟩, ⟨4437910373047, 3, [3, 5, 7, 8], 39⟩,
  ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4437912470031, 3, [3, 5, 7, 8], 39⟩, ⟨4450260501007, 3, [2, 3, 7, 8], 27⟩, ⟨4502334882383, 3, [1, 3, 5, 8], 24⟩, ⟨4433682514519, 3, [3, 5, 6, 8], 39⟩, ⟨4433079059055, 3, [3, 5, 7, 8], 37⟩,
  ⟨4434154897999, 3, [3, 5, 7, 8], 33⟩, ⟨4433081156199, 3, [3, 5, 7, 8], 37⟩
]

private theorem localIndexSound790 : checkSeedIndex localPlan790 localIndex790 = true :=
  index_of_summary_map localPlan790 (by decide +kernel)

private def localTags790 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 397880182122162231573350141776841843954173349865241706527, 2490341791983227017628437837893593439135255125508427830, 398454866488463001138557953936583232176038604437423390751,
  2969248110027757063383897408405769523715979529245626424, 397497102081838772708302959898156997601945256452841078816, 2490341791983227017628437837893517659908066815658496015, 3448164750731832973179754402326248585801343770969505823,
  3448164658739854662753715037602881990174932182753873956, 397305491909743416444734500958255548917214939677029175349, 3160818821779622307883271846162057882137283769692000322, 398550641614228882114887231412789783593984484204515426338,
  3160818821779622307883271846162057882137265992822165523, 397018134381394496099697407626354768886218765907710443554, 2394559359065967566777144038602337396336324153029890060, 395006761752115417205627482460792891520140464881112383514,
  2394559359065967566777140795212808506838349255428935738, 394910977857763422319165723208198707380325280352879706138, 2490341791983227017628437842852607077415650256303362112, 397880180660615992071475043178220435961861646142333255711,
  2394559359065967566777140790246541073825274930297507894, 394426092445176721938877857513792773573817327190586359834, 394426092445175325398718926978823973150504630252219207723, 398646424046387917249975779813940800009181306764906663978,
  3065036388862362857052744223633632370134420950107623443, 393761639816428653091238894508295615425804385462079586337, 1819864762097640316148803026286215821672467621223338033, 395868799262237875300972853008779841794407739718287032344,
  1819864762097626385896848257045216793952688160013815842, 395677234396425667012709354480081079760549923420336881688, 2298771080231360433262376271790172363892858888503627809, 397975973324067001333565536285037712354460547349443379225,
  1819864762097626364566892049064191827095653197570183194, 3262549657081650603487633353184432898333329367873683480, 3256601254607680139049468866452904720651359033647038500, 394719376454521764747986178950470741148822809694913691684,
  3065036388862362857052744223633632371286233824873287683, 392612266699277591630349951635162168275634243541441576993, 1309739957453381046322
]

private theorem localCoverage790 :
    indexedCliqueCoverage localPlan790 localIndex790 4434154373703 35184090964991 localTags790 = true := by decide +kernel

theorem localCovered790 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154373703 x) (upper : packedSubset x 35184090964991)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan790 localIndex790 localIndexSound790
    localCoverage790 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows790 kept (equal rfl ▸ correct) noClique absent

private def localKeys791 : List Nat := []

private def localRows791 : List SemanticReceipt := []

private theorem alignedRows791 :
    localRows791.map SemanticReceipt.core = localKeys791.map (fun c => c % 2^36) := by rfl

private def localPlan791 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch9[9]'(by decide), batch9[13]'(by decide), batch9[25]'(by decide), batch9[38]'(by decide), batch10[43]'(by decide), batch12[16]'(by decide),
  batch17[51]'(by decide), batch20[24]'(by decide), batch28[41]'(by decide), batch28[42]'(by decide), batch28[43]'(by decide), batch28[45]'(by decide),
  batch28[52]'(by decide), batch28[59]'(by decide), batch29[20]'(by decide), batch30[8]'(by decide), batch30[9]'(by decide), batch30[10]'(by decide),
  batch30[17]'(by decide), batch30[22]'(by decide), batch31[39]'(by decide), batch31[40]'(by decide), batch32[34]'(by decide), batch32[49]'(by decide),
  batch33[5]'(by decide), batch36[23]'(by decide), batch39[10]'(by decide), batch42[14]'(by decide), batch47[39]'(by decide), batch48[2]'(by decide),
  batch48[3]'(by decide), batch48[4]'(by decide), batch49[28]'(by decide), batch49[29]'(by decide), batch56[29]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys791.contains
  exactCore := true

private def localIndex791 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩,
  ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433615409823, 3, [3, 4, 5, 8], 35⟩, ⟨4433078538831, 3, [3, 4, 5, 8], 27⟩, ⟨4434152280663, 3, [3, 4, 5, 8], 35⟩, ⟨4434152280719, 3, [3, 4, 5, 8], 35⟩, ⟨4433078539023, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4434152288783, 3, [3, 4, 6, 7], 43⟩, ⟨4433078800911, 3, [4, 5, 7, 8], 41⟩, ⟨4433080635919, 3, [3, 7, 8, 9], 27⟩, ⟨4434154377751, 3, [3, 6, 7, 8], 39⟩, ⟨4434154377767, 3, [3, 6, 7, 8], 29⟩,
  ⟨4433080893991, 3, [5, 6, 7, 8], 33⟩, ⟨4433081029159, 3, [3, 5, 7, 8], 41⟩, ⟨4433632055887, 3, [3, 5, 6, 8], 35⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩, ⟨4433112093199, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433114186279, 3, [3, 6, 7, 8], 35⟩, ⟨4437910376975, 3, [3, 5, 6, 7], 27⟩, ⟨4441668473359, 3, [3, 4, 6, 7], 33⟩, ⟨4450258407951, 3, [4, 5, 7, 8], 31⟩, ⟨4433078538863, 3, [3, 4, 5, 8], 39⟩, ⟨4433080635951, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433080636007, 3, [3, 6, 7, 8], 35⟩, ⟨4434154377895, 3, [3, 6, 7, 8], 35⟩, ⟨4434171023911, 3, [3, 4, 6, 8], 35⟩, ⟨4434171023887, 3, [3, 4, 6, 8], 35⟩, ⟨4433078539055, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound791 : checkSeedIndex localPlan791 localIndex791 = true :=
  index_of_summary_map localPlan791 (by decide +kernel)

private def localTags791 : Array Nat :=
  #[
  393947170050300570877334809475506333810924169634448343046, 2394559359065967566777140790246541166056461890911146016, 392803786258360653372740910821083817671593717630408523802, 383128271127730395924837830151184580919732218422038532,
  392420653604022852425950852502821517529793520188479373317, 4405931987586821123977605348070411201761921497037803523, 395288135801282029711478076371456778056346238062179651615, 383128269899792551268479740719701459845579871342563344,
  2490341791983227017628437837893517659907503942745849861, 393180894602882467977049573837121225262983372414430740511, 484932180862105143669854267840532579445676300973572159, 393276675482307517174035718735216381251412629444329541648,
  304947597340
]

private theorem localCoverage791 :
    indexedCliqueCoverage localPlan791 localIndex791 4434154377735 35184090969087 localTags791 = true := by decide +kernel

theorem localCovered791 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154377735 x) (upper : packedSubset x 35184090969087)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan791 localIndex791 localIndexSound791
    localCoverage791 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows791 kept (equal rfl ▸ correct) noClique absent

private def localKeys792 : List Nat := []

private def localRows792 : List SemanticReceipt := []

private theorem alignedRows792 :
    localRows792.map SemanticReceipt.core = localKeys792.map (fun c => c % 2^36) := by rfl

private def localPlan792 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[20]'(by decide), batch0[27]'(by decide), batch3[52]'(by decide), batch5[32]'(by decide), batch5[63]'(by decide), batch6[20]'(by decide),
  batch6[21]'(by decide), batch8[3]'(by decide), batch12[16]'(by decide), batch12[51]'(by decide), batch16[22]'(by decide), batch17[51]'(by decide),
  batch20[17]'(by decide), batch20[20]'(by decide), batch22[60]'(by decide), batch28[0]'(by decide), batch28[34]'(by decide), batch28[35]'(by decide),
  batch28[37]'(by decide), batch28[52]'(by decide), batch29[14]'(by decide), batch29[18]'(by decide), batch30[6]'(by decide), batch30[7]'(by decide),
  batch30[9]'(by decide), batch30[16]'(by decide), batch32[47]'(by decide), batch33[4]'(by decide), batch39[7]'(by decide), batch43[59]'(by decide),
  batch47[39]'(by decide), batch47[63]'(by decide), batch48[0]'(by decide), batch48[1]'(by decide), batch56[25]'(by decide), batch56[29]'(by decide),
  batch56[32]'(by decide), batch56[41]'(by decide), batch57[2]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys792.contains
  exactCore := true

private def localIndex792 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4450795276815, 3, [4, 5, 7, 8], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩,
  ⟨4433615407711, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407775, 3, [3, 4, 5, 8], 35⟩, ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152278607, 3, [3, 4, 5, 8], 35⟩, ⟨4434152278671, 3, [3, 4, 5, 8], 35⟩,
  ⟨4434152278799, 3, [3, 4, 5, 8], 35⟩, ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4434152407703, 3, [3, 4, 5, 7], 39⟩, ⟨4433078798863, 3, [4, 5, 7, 8], 41⟩, ⟨4434154375703, 3, [3, 6, 7, 8], 29⟩, ⟨4434154375719, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434154377751, 3, [3, 6, 7, 8], 39⟩, ⟨4434154635799, 3, [5, 6, 7, 8], 37⟩, ⟨4433112091151, 3, [3, 6, 7, 8], 39⟩, ⟨4434187928087, 3, [3, 6, 7, 8], 35⟩, ⟨4441668471311, 3, [3, 4, 7, 8], 41⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩,
  ⟨4433078538863, 3, [3, 4, 5, 8], 39⟩, ⟨4434154375711, 3, [3, 6, 7, 8], 39⟩, ⟨4434154375767, 3, [3, 6, 7, 8], 35⟩, ⟨4434154375959, 3, [3, 6, 7, 8], 35⟩, ⟨4434152278647, 3, [3, 4, 5, 8], 39⟩, ⟨4433078539055, 3, [3, 4, 5, 8], 39⟩,
  ⟨4434154375727, 3, [3, 6, 7, 8], 39⟩, ⟨4434154375735, 3, [3, 6, 7, 8], 39⟩, ⟨4434154251015, 3, [0, 3, 4, 8], 39⟩
]

private theorem localIndexSound792 : checkSeedIndex localPlan792 localIndex792 = true :=
  index_of_summary_map localPlan792 (by decide +kernel)

private def localTags792 : Array Nat :=
  #[
  1724076483108315616691923566323857775476623666942705676, 1724076483106915375900593374433615679453576707257663507, 393282696960306582834271578291656268948045794561758855187, 395288075971461558028585016829143522217778226706623565852,
  6040213810008320362062743560849231120848203983637119039, 2394559359065967566777140795221195908156881034551689224, 6040206502500133367265784829180875496426682123000942614, 395772984584961644783327902366159425783877220386625290243,
  389157055832159307598408452140924112715137367691689989, 395581444564879368880295517707039945470133960967922716688, 4405931987586821123977606457288864917861994908021489668, 670475569722028812677375765597263436076661660304347159,
  1819864762097626364566893079043527082188372112507600904, 395006726675496288256373193364853540485933972235266621464, 6040222579018146070149349775727657310125707062218854409, 394617609172600346018602429254337693424849840453225545731,
  395772984584961644783260401714766337950750206596362010687, 394623621699236382996959453163361831898018119570328911877, 1245219856140357006088097015454080957317037109681651716, 7381156177275801203277740516570372981448700941482463255,
  1245159934552326317422443463273191289480579326421434376, 1881589023862932312080
]

private theorem localCoverage792 :
    indexedCliqueCoverage localPlan792 localIndex792 4434154375687 35184090971135 localTags792 = true := by decide +kernel

theorem localCovered792 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154375687 x) (upper : packedSubset x 35184090971135)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan792 localIndex792 localIndexSound792
    localCoverage792 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows792 kept (equal rfl ▸ correct) noClique absent

private def localKeys793 : List Nat := []

private def localRows793 : List SemanticReceipt := []

private theorem alignedRows793 :
    localRows793.map SemanticReceipt.core = localKeys793.map (fun c => c % 2^36) := by rfl

private def localPlan793 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[54]'(by decide), batch8[7]'(by decide), batch8[49]'(by decide), batch9[2]'(by decide),
  batch9[9]'(by decide), batch9[11]'(by decide), batch9[17]'(by decide), batch9[32]'(by decide), batch10[1]'(by decide), batch10[43]'(by decide),
  batch12[5]'(by decide), batch12[16]'(by decide), batch12[49]'(by decide), batch15[17]'(by decide), batch16[52]'(by decide), batch17[2]'(by decide),
  batch17[55]'(by decide), batch17[57]'(by decide), batch18[1]'(by decide), batch18[14]'(by decide), batch28[28]'(by decide), batch28[31]'(by decide),
  batch28[52]'(by decide), batch28[55]'(by decide), batch29[40]'(by decide), batch29[45]'(by decide), batch30[4]'(by decide), batch30[5]'(by decide),
  batch31[37]'(by decide), batch31[56]'(by decide), batch32[30]'(by decide), batch32[53]'(by decide), batch36[19]'(by decide), batch36[21]'(by decide),
  batch39[16]'(by decide), batch42[11]'(by decide), batch43[60]'(by decide), batch47[32]'(by decide), batch47[35]'(by decide), batch53[43]'(by decide),
  batch55[45]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys793.contains
  exactCore := true

private def localIndex793 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152277519, 3, [3, 7, 8, 9], 21⟩,
  ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4433078796815, 3, [5, 7, 8, 9], 23⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4441668469263, 3, [3, 4, 7, 9], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨4434152276623, 3, [3, 7, 8, 9], 25⟩, ⟨4434152277591, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4433078543887, 3, [3, 4, 7, 8], 39⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4433079059983, 3, [3, 5, 7, 8], 33⟩, ⟨4434154374679, 3, [3, 6, 7, 8], 39⟩, ⟨4434154374695, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095312903, 3, [3, 4, 6, 8], 39⟩, ⟨4434185700879, 3, [2, 3, 8, 9], 27⟩, ⟨4433112351247, 3, [3, 5, 7, 8], 51⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4437910373903, 3, [3, 5, 7, 8], 43⟩,
  ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4450258404879, 3, [2, 3, 7, 8], 31⟩, ⟨4502334882383, 3, [1, 3, 5, 8], 24⟩, ⟨4433078535791, 3, [3, 4, 5, 8], 39⟩, ⟨4433078535983, 3, [3, 4, 5, 8], 39⟩, ⟨4501798012431, 3, [3, 7, 8, 9], 23⟩,
  ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound793 : checkSeedIndex localPlan793 localIndex793 = true :=
  index_of_summary_map localPlan793 (by decide +kernel)

private def localTags793 : Array Nat :=
  #[
  1245159934552329720349635913512929695829514004206125062, 393372503222376265970185102144657169633389565159975092242, 394144743241023615746421370999378740075697550955131506696, 3448164749839789894371278165123996983393087242611855377,
  2490341791983227038974296648326095911418050588066713621, 396251926071215850597813037292479636056302893708800426015, 383128271127736521007442882434263022499743927093497875, 2490341791983227017628437837893517659914540838638452741,
  394719390978304404840953466538284420351627729246814732319, 394623610007000286766090020916225281983252556237408571415, 393570045720583685594396764071279033535556548741352787990, 395581448950297211504268438499548768767327516477702213642,
  3256601254607680139049144342970379946981235082668605444, 393953127222341874450432691240085025162992206687499976740, 392606253990398467009507553993963218634509302225918951450, 395575418885641520451240997051454421328372776315545587719,
  1819864762097626364566893871339659334667123598043578431, 3262548195557701638350443056327233635790223533852393496, 3256601254607680139049468232626395477802577366043918372, 393953127222341874450432691081628700134463531500410437668,
  383128269899792551268481166826626937961788265157627906, 2490341791983227017628437837893517659913133463754899461, 396443490936046842430879223791725675896233700301339623455, 3160818821779622329109705531243711628336999213419462690,
  394144743240555299416687494071529562677840250488484003874, 478910702594063286651589091862733044691531395919777809, 2969248110027757063383897408405693854016615803821162542, 394527843741588079386054345514815006291899928336740188192,
  394432061308782324001503706890717873028434493604417900584, 393282672115516059812580751358918157755363205495405150242, 389159979103042911786612337209018164572677668935634989, 3448164658739854662753715032651046163324459491512877061,
  2496316501575867336031813929666739072323978176311529500, 392995315956810631904377037215805805488381941191683342367, 103768290215514546381338746499847528558834148970502
]

private theorem localCoverage793 :
    indexedCliqueCoverage localPlan793 localIndex793 4434154374663 35184090966015 localTags793 = true := by decide +kernel

theorem localCovered793 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154374663 x) (upper : packedSubset x 35184090966015)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan793 localIndex793 localIndexSound793
    localCoverage793 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows793 kept (equal rfl ▸ correct) noClique absent

private def localKeys794 : List Nat := []

private def localRows794 : List SemanticReceipt := []

private theorem alignedRows794 :
    localRows794.map SemanticReceipt.core = localKeys794.map (fun c => c % 2^36) := by rfl

private def localPlan794 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch9[9]'(by decide), batch9[25]'(by decide), batch10[43]'(by decide), batch12[16]'(by decide), batch17[51]'(by decide), batch28[0]'(by decide),
  batch28[41]'(by decide), batch28[43]'(by decide), batch28[45]'(by decide), batch28[47]'(by decide), batch28[52]'(by decide), batch28[55]'(by decide),
  batch29[20]'(by decide), batch30[4]'(by decide), batch30[5]'(by decide), batch31[37]'(by decide), batch31[56]'(by decide), batch32[34]'(by decide),
  batch32[49]'(by decide), batch36[21]'(by decide), batch39[10]'(by decide), batch42[11]'(by decide), batch47[32]'(by decide), batch47[35]'(by decide),
  batch56[33]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys794.contains
  exactCore := true

private def localIndex794 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩,
  ⟨4433078538831, 3, [3, 4, 5, 8], 27⟩, ⟨4434152280719, 3, [3, 4, 5, 8], 35⟩, ⟨4433078539023, 3, [3, 4, 5, 8], 35⟩, ⟨4433078539791, 3, [3, 7, 8, 9], 27⟩, ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4433078543887, 3, [3, 4, 7, 8], 39⟩,
  ⟨4433078800911, 3, [4, 5, 7, 8], 41⟩, ⟨4434154374679, 3, [3, 6, 7, 8], 39⟩, ⟨4434154374695, 3, [3, 6, 7, 8], 35⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095312903, 3, [3, 4, 6, 8], 39⟩, ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433112093199, 3, [3, 6, 7, 8], 39⟩, ⟨4437910373903, 3, [3, 5, 7, 8], 43⟩, ⟨4441668473359, 3, [3, 4, 6, 7], 33⟩, ⟨4450258404879, 3, [2, 3, 7, 8], 31⟩, ⟨4433078535791, 3, [3, 4, 5, 8], 39⟩, ⟨4433078535983, 3, [3, 4, 5, 8], 39⟩,
  ⟨4434154377775, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound794 : checkSeedIndex localPlan794 localIndex794 = true :=
  index_of_summary_map localPlan794 (by decide +kernel)

private def localTags794 : Array Nat :=
  #[
  1245159934552322574310892339775965584763617514160062470, 392707981811908101707724577910178399204880327127604592658, 484911719840578710832547068737081898597002470927634453, 394527818804493374107660864943545871560219930354681581581,
  478910794162300173377877858017153737816630202192429061, 392803770090207493359563377806344322338225531786448343047, 766258002685262091256955510614345058420092421825368077, 2298771080231360411963249405657829541710654217438625795,
  392324846325555455562805614289481027304051693285063393305, 1245219856140357006088092653046470873653628373009043466, 147613339327615191411706686339788880234718251257870
]

private theorem localCoverage794 :
    indexedCliqueCoverage localPlan794 localIndex794 4434154378759 35184090970111 localTags794 = true := by decide +kernel

theorem localCovered794 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154378759 x) (upper : packedSubset x 35184090970111)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan794 localIndex794 localIndexSound794
    localCoverage794 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows794 kept (equal rfl ▸ correct) noClique absent

private def localKeys795 : List Nat := []

private def localRows795 : List SemanticReceipt := []

private theorem alignedRows795 :
    localRows795.map SemanticReceipt.core = localKeys795.map (fun c => c % 2^36) := by rfl

private def localPlan795 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[20]'(by decide), batch0[27]'(by decide), batch3[52]'(by decide), batch6[20]'(by decide), batch8[3]'(by decide), batch12[16]'(by decide),
  batch12[51]'(by decide), batch16[22]'(by decide), batch28[0]'(by decide), batch28[34]'(by decide), batch28[35]'(by decide), batch28[37]'(by decide),
  batch28[52]'(by decide), batch28[55]'(by decide), batch29[18]'(by decide), batch30[4]'(by decide), batch30[5]'(by decide), batch32[47]'(by decide),
  batch39[7]'(by decide), batch43[59]'(by decide), batch47[32]'(by decide), batch47[35]'(by decide), batch56[32]'(by decide), batch57[2]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys795.contains
  exactCore := true

private def localIndex795 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩,
  ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4450795276815, 3, [4, 5, 7, 8], 27⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152278607, 3, [3, 4, 5, 8], 35⟩, ⟨4434152278671, 3, [3, 4, 5, 8], 35⟩, ⟨4434152278799, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4433078543887, 3, [3, 4, 7, 8], 39⟩, ⟨4433078798863, 3, [4, 5, 7, 8], 41⟩, ⟨4434154374679, 3, [3, 6, 7, 8], 39⟩, ⟨4434154374695, 3, [3, 6, 7, 8], 35⟩, ⟨4433112091151, 3, [3, 6, 7, 8], 39⟩,
  ⟨4441668471311, 3, [3, 4, 7, 8], 41⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4433078535791, 3, [3, 4, 5, 8], 39⟩, ⟨4433078535983, 3, [3, 4, 5, 8], 39⟩, ⟨4434154375727, 3, [3, 6, 7, 8], 39⟩, ⟨4434154251015, 3, [0, 3, 4, 8], 39⟩
]

private theorem localIndexSound795 : checkSeedIndex localPlan795 localIndex795 = true :=
  index_of_summary_map localPlan795 (by decide +kernel)

private def localTags795 : Array Nat :=
  #[
  478910794206902344339672946177152101111141547953750028, 392318911076484728218476199816492222464010791396853284877, 393857343327900675562355671568193894194420998779827589139, 393372456453611634887328056347455324525214766495576293381,
  389132210148219465859084627508017908011044606325362709, 393851373003080557880398135319930110873619240202174857221, 670580887934903419907634771412373387609155840011866120, 484920488804405006049447312833711936897279928511430664,
  478910794206904747428121053425080517769269048965533711, 29605079965616179676984997389957211947021
]

private theorem localCoverage795 :
    indexedCliqueCoverage localPlan795 localIndex795 4434154376711 35184090972159 localTags795 = true := by decide +kernel

theorem localCovered795 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154376711 x) (upper : packedSubset x 35184090972159)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan795 localIndex795 localIndexSound795
    localCoverage795 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows795 kept (equal rfl ▸ correct) noClique absent

private def localKeys796 : List Nat := []

private def localRows796 : List SemanticReceipt := []

private theorem alignedRows796 :
    localRows796.map SemanticReceipt.core = localKeys796.map (fun c => c % 2^36) := by rfl

private def localPlan796 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group11_sharedEarTable
  accepted := localKeys796.contains
  exactCore := true

private def localIndex796 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound796 : checkSeedIndex localPlan796 localIndex796 = true :=
  index_of_summary_map localPlan796 (by decide +kernel)

private def localTags796 : Array Nat :=
  #[
  45
]

private theorem localCoverage796 :
    indexedCliqueCoverage localPlan796 localIndex796 4434154308103 35184090906623 localTags796 = true := by decide +kernel

theorem localCovered796 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154308103 x) (upper : packedSubset x 35184090906623)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan796 localIndex796 localIndexSound796
    localCoverage796 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows796 kept (equal rfl ▸ correct) noClique absent

private def localKeys797 : List Nat := [4434154439183, 4434154439207, 4434154439215, 4434154439223, 4502873915919]

private def localRows797 : List SemanticReceipt := [(ofCompact SevenBitmap.row574 SevenBitmap.bank574 SevenBitmap.checked574), (ofCompact SevenBitmap.row575 SevenBitmap.bank575 SevenBitmap.checked575), (ofCompact SevenBitmap.row576 SevenBitmap.bank576 SevenBitmap.checked576), (ofCompact SevenBitmap.row577 SevenBitmap.bank577 SevenBitmap.checked577), (ofCompact SevenBitmap.row574 SevenBitmap.bank574 SevenBitmap.checked574)]

private theorem alignedRows797 :
    localRows797.map SemanticReceipt.core = localKeys797.map (fun c => c % 2^36) := by rfl

private def localPlan797 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[25]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[33]'(by decide),
  batch1[47]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch2[6]'(by decide), batch2[10]'(by decide),
  batch2[17]'(by decide), batch2[22]'(by decide), batch2[27]'(by decide), batch2[33]'(by decide), batch4[8]'(by decide), batch4[30]'(by decide),
  batch5[29]'(by decide), batch5[32]'(by decide), batch7[15]'(by decide), batch7[21]'(by decide), batch7[42]'(by decide), batch7[43]'(by decide),
  batch7[56]'(by decide), batch7[59]'(by decide), batch8[49]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide),
  batch9[32]'(by decide), batch9[38]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch10[7]'(by decide), batch11[4]'(by decide),
  batch11[6]'(by decide), batch12[23]'(by decide), batch12[41]'(by decide), batch12[50]'(by decide), batch12[56]'(by decide), batch13[9]'(by decide),
  batch13[61]'(by decide), batch14[41]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch16[27]'(by decide), batch16[42]'(by decide),
  batch16[51]'(by decide), batch16[52]'(by decide), batch17[2]'(by decide), batch17[9]'(by decide), batch17[41]'(by decide), batch17[53]'(by decide),
  batch17[55]'(by decide), batch17[57]'(by decide), batch18[1]'(by decide), batch18[14]'(by decide), batch18[22]'(by decide), batch19[2]'(by decide),
  batch22[55]'(by decide), batch24[56]'(by decide), batch25[11]'(by decide), batch26[22]'(by decide), batch29[43]'(by decide), batch29[54]'(by decide),
  batch30[3]'(by decide), batch30[11]'(by decide), batch30[17]'(by decide), batch30[24]'(by decide), batch30[26]'(by decide), batch31[60]'(by decide),
  batch32[2]'(by decide), batch32[9]'(by decide), batch32[10]'(by decide), batch32[11]'(by decide), batch33[5]'(by decide), batch33[55]'(by decide),
  batch36[33]'(by decide), batch37[62]'(by decide), batch39[35]'(by decide), batch42[32]'(by decide), batch45[22]'(by decide), batch48[14]'(by decide),
  batch48[20]'(by decide), batch49[6]'(by decide), batch53[49]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide), batch53[55]'(by decide),
  batch55[38]'(by decide), batch55[45]'(by decide), batch56[43]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys797.contains
  exactCore := true

private def localIndex797 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615602191, 3, [5, 7, 8, 9], 23⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩,
  ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433615610383, 3, [4, 5, 7, 8], 45⟩, ⟨4433615872527, 3, [4, 5, 7, 8], 49⟩,
  ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433649156623, 3, [3, 5, 7, 8], 51⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433665671695, 3, [3, 6, 7, 8], 43⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4434169053711, 3, [4, 5, 8, 9], 23⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910569487, 3, [3, 5, 7], 31⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩,
  ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450795471375, 3, [1, 5, 7, 8], 35⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4459385143823, 3, [3, 4, 7], 30⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨4707958407719, 2, [3, 4, 7, 8, 9], 19⟩, ⟨22026338320935, 3, [3, 4, 7, 9], 19⟩,
  ⟨4433617699351, 3, [5, 6, 7, 8], 33⟩, ⟨4433632379407, 3, [4, 5, 8], 33⟩, ⟨4433634214423, 3, [4, 5, 8, 9], 27⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩, ⟨4434153062927, 3, [3, 4, 5, 7], 33⟩,
  ⟨4433080632103, 3, [3, 7, 8, 9], 25⟩, ⟨4434154381839, 3, [3, 4, 7, 8], 31⟩, ⟨4433080893991, 3, [5, 6, 7, 8], 33⟩, ⟨4434154897935, 3, [3, 5, 7, 8], 21⟩, ⟨4433081156135, 3, [3, 5, 7, 8], 29⟩, ⟨4434168988199, 3, [4, 5, 8, 9], 23⟩,
  ⟨4433097278247, 3, [3, 5, 6, 8], 31⟩, ⟨4433097409063, 3, [4, 5, 8, 9], 27⟩, ⟨4433634673167, 3, [3, 4, 5, 8], 31⟩, ⟨4433097802279, 3, [5, 6, 7, 8], 39⟩, ⟨4433114186279, 3, [3, 6, 7, 8], 35⟩, ⟨4433147740711, 3, [3, 6, 7, 8], 31⟩,
  ⟨4437912470031, 3, [3, 5, 7, 8], 39⟩, ⟨4442205536783, 3, [5, 7, 8], 32⟩, ⟨4442224083471, 2, [1, 3, 4, 6, 8], 24⟩, ⟨4450260501007, 3, [2, 3, 7, 8], 27⟩, ⟨4433617961527, 3, [3, 5, 7, 8], 33⟩, ⟨4433081156143, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433081156391, 3, [3, 5, 7, 8], 37⟩, ⟨4434152735503, 3, [3, 5, 7, 8], 35⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708493705743, 3, [5, 7, 8, 9], 25⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4437912338967, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound797 : checkSeedIndex localPlan797 localIndex797 = true :=
  index_of_summary_map localPlan797 (by decide +kernel)

private def localTags797 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 4501769958324537076477600872235381652551101162167795744, 395868802186043988040361300207275400422964916375110684731, 397209684632322754663046316310711652470200414799034847309,
  395294154357930881185294670431230601703959017801520910381, 3256601254607680139049144342970379946981235082671226885, 102774549030729969051045532722863953586526877416532803620, 2400602759793086512306504208421397787568486733013520395,
  395677313318495302420271026963286778784534768790548709402, 2394559359065967566777140790246541221412738460590477336, 4118641688536249953008549040915959535464155373025296410, 3735513418749346779058741603135646676529860784849616940,
  397784493226665497084504790627945661192597477747837173800, 3065036388863749188579711320329926327733163090432364625, 399795832240224979568058388410340874367345602457310986273, 396917963058679829544615554947125329938257022664000606212,
  3256601254607680139049144342970455561333910151881429072, 392612193625377677511715723583662089186290772105817817124, 392414692047788846272123596505689116787986962592261869589, 1730138884492657266493382583813387533878436964522328101,
  3065036388862362857052744223633632371290456013949566995, 393755641722787520517974957220574781371741268665966919713, 392612193624574851364977582442192209179918756908679300175, 396635058724639335602508491557166077165539378551078850636,
  383128271126346467538570531943096257829757465445797966, 3256601254607680139049144342970379946981235082671292421, 395102615799281940136887647994644402003053792236006408228, 3256601254607680139049144342970379946981235082668609567,
  395006805597075341978498423441155334970059407916627263524, 3448164658739854662753715032651046163324459491512881171, 394144724241970648476047545924844549116498120430135021586, 3256601254607680139049144342970379946981235082668605444,
  392612193624485650085616063578378211670898056389434671140, 392510473019094363588245972778243227619917846330744963098, 1819864762099027328458582175931429265671796463974289462, 396635061647642595632172550364181813672997298296910839832,
  1819864762097626385948771780247045649229079225852760102, 396539276291677456286038281650678109611768240422216335384, 21459155744254737267754794224451131281446
]

private theorem localCoverage797 :
    indexedCliqueCoverage localPlan797 localIndex797 4434154439175 35184091030335 localTags797 = true := by decide +kernel

theorem localCovered797 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154439175 x) (upper : packedSubset x 35184091030335)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan797 localIndex797 localIndexSound797
    localCoverage797 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows797 kept (equal rfl ▸ correct) noClique absent

private def localKeys798 : List Nat := []

private def localRows798 : List SemanticReceipt := []

private theorem alignedRows798 :
    localRows798.map SemanticReceipt.core = localKeys798.map (fun c => c % 2^36) := by rfl

private def localPlan798 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide),
  batch1[31]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch9[13]'(by decide), batch9[32]'(by decide),
  batch9[38]'(by decide), batch12[23]'(by decide), batch12[39]'(by decide), batch15[22]'(by decide), batch17[9]'(by decide), batch28[0]'(by decide),
  batch29[40]'(by decide), batch29[57]'(by decide), batch31[36]'(by decide), batch33[5]'(by decide), batch33[43]'(by decide), batch48[19]'(by decide),
  batch56[45]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys798.contains
  exactCore := true

private def localIndex798 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩,
  ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4433080500903, 3, [0, 3, 8, 9], 29⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433114186279, 3, [3, 6, 7, 8], 35⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4433081156263, 3, [3, 5, 7, 8], 37⟩,
  ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound798 : checkSeedIndex localPlan798 localIndex798 = true :=
  index_of_summary_map localPlan798 (by decide +kernel)

private def localTags798 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224977727496, 394432045232466406740178094293815977232552927604653424671, 1724076483106915354918200573147605694511060887664857109, 392995323355105152921551942801240991835173000178331811859,
  3160818821779622329042204562855842008247928196258070562, 392803770181418922108655857497690480440429664925993140258, 2969248110027757063383897408405769320798698360551903236, 394336251107223838209344792555499863407997373627236417568,
  6179851077867892435153799221250
]

private theorem localCoverage798 :
    indexedCliqueCoverage localPlan798 localIndex798 4434154439303 35184091030463 localTags798 = true := by decide +kernel

theorem localCovered798 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154439303 x) (upper : packedSubset x 35184091030463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan798 localIndex798 localIndexSound798
    localCoverage798 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows798 kept (equal rfl ▸ correct) noClique absent

private def localKeys799 : List Nat := []

private def localRows799 : List SemanticReceipt := []

private theorem alignedRows799 :
    localRows799.map SemanticReceipt.core = localKeys799.map (fun c => c % 2^36) := by rfl

private def localPlan799 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[33]'(by decide), batch1[53]'(by decide),
  batch1[54]'(by decide), batch2[55]'(by decide), batch3[2]'(by decide), batch3[4]'(by decide), batch3[30]'(by decide), batch3[56]'(by decide),
  batch4[2]'(by decide), batch5[29]'(by decide), batch5[60]'(by decide), batch6[8]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide),
  batch8[48]'(by decide), batch8[50]'(by decide), batch8[62]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[31]'(by decide),
  batch9[32]'(by decide), batch10[0]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[41]'(by decide), batch12[50]'(by decide),
  batch13[61]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide), batch17[1]'(by decide),
  batch17[2]'(by decide), batch17[41]'(by decide), batch17[48]'(by decide), batch20[62]'(by decide), batch21[0]'(by decide), batch26[22]'(by decide),
  batch29[39]'(by decide), batch30[2]'(by decide), batch33[0]'(by decide), batch33[55]'(by decide), batch35[56]'(by decide), batch36[33]'(by decide),
  batch42[32]'(by decide), batch47[54]'(by decide), batch47[56]'(by decide), batch48[16]'(by decide), batch51[55]'(by decide), batch55[45]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys799.contains
  exactCore := true

private def localIndex799 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340127, 3, [3, 7, 8, 9], 27⟩, ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩,
  ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩,
  ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩,
  ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4459385143823, 3, [3, 4, 7], 30⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434152800855, 3, [3, 5, 7, 8], 35⟩, ⟨4434154373711, 3, [3, 7, 8, 9], 21⟩, ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4433147740711, 3, [3, 6, 7, 8], 31⟩, ⟨4437910372951, 3, [3, 5, 7, 8], 41⟩, ⟨4437912470031, 3, [3, 5, 7, 8], 39⟩,
  ⟨4450260501007, 3, [2, 3, 7, 8], 27⟩, ⟨4433079059055, 3, [3, 5, 7, 8], 37⟩, ⟨4434152735335, 3, [3, 5, 7, 8], 35⟩, ⟨4434154897999, 3, [3, 5, 7, 8], 33⟩, ⟨4437373436519, 3, [3, 5, 7, 8], 41⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound799 : checkSeedIndex localPlan799 localIndex799 = true :=
  index_of_summary_map localPlan799 (by decide +kernel)

private def localTags799 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 396635028033617854862799147715136018492675700470197518367, 2394559359065967566777143959374250699348416571259818028, 394815217347393022215953223956418360837290403361758052378,
  2298771080231360411963249405650575932603984507119931408, 392899608152088339285469156188530149569619686482905792537, 2969248200860078929057686561587721809905499244847960102, 395581453425142452845134217891427672545808276625601658912,
  2394559359065967566777465709902444373442791358479929391, 392612256468922245738755245367080036084986727545855475738, 478910702594063265467017909010413008786458476777574402, 3448164658739854662753715032651046163324459491512877102,
  394048934501344493281845623945519030639866282991908360215, 3448164658739854662753715032651046163324459491512877061, 392995327740302774347082299899399285121331261072371355661, 393180939818221790701302770019264271379796332153081561101,
  389138056044656839673517024103926337394220847457177600, 3448164658739854662753715032651046163324459491512877061, 2496294579029009349704216980588294162033660219378503704, 395964523144235016905785884941649459363231298967780196383,
  1724076483106940216445880169918853093142697908857737250, 395485616916932221433565319221456975373471348919901880339, 4310155402416965662366722809991432219684458337538936863, 71
]

private theorem localCoverage799 :
    indexedCliqueCoverage localPlan799 localIndex799 4434154439239 35184091030527 localTags799 = true := by decide +kernel

theorem localCovered799 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154439239 x) (upper : packedSubset x 35184091030527)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan799 localIndex799 localIndexSound799
    localCoverage799 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows799 kept (equal rfl ▸ correct) noClique absent

private def localKeys800 : List Nat := []

private def localRows800 : List SemanticReceipt := []

private theorem alignedRows800 :
    localRows800.map SemanticReceipt.core = localKeys800.map (fun c => c % 2^36) := by rfl

private def localPlan800 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[60]'(by decide), batch1[10]'(by decide), batch3[30]'(by decide), batch4[6]'(by decide), batch7[9]'(by decide), batch9[13]'(by decide),
  batch9[25]'(by decide), batch9[38]'(by decide), batch12[46]'(by decide), batch14[34]'(by decide), batch16[18]'(by decide), batch17[51]'(by decide),
  batch28[0]'(by decide), batch28[43]'(by decide), batch28[45]'(by decide), batch28[59]'(by decide), batch29[1]'(by decide), batch30[9]'(by decide),
  batch30[10]'(by decide), batch30[17]'(by decide), batch30[22]'(by decide), batch31[40]'(by decide), batch33[5]'(by decide), batch33[55]'(by decide),
  batch47[39]'(by decide), batch47[45]'(by decide), batch47[46]'(by decide), batch48[2]'(by decide), batch48[3]'(by decide), batch48[4]'(by decide),
  batch49[26]'(by decide), batch56[29]'(by decide), batch56[33]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys800.contains
  exactCore := true

private def localIndex800 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4436836569615, 3, [3, 5, 8], 27⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩, ⟨4450795213327, 3, [4, 5, 7, 8], 39⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩,
  ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152280719, 3, [3, 4, 5, 8], 35⟩, ⟨4433078539023, 3, [3, 4, 5, 8], 35⟩, ⟨4434152288783, 3, [3, 4, 6, 7], 43⟩, ⟨4433078473231, 3, [3, 4, 8, 9], 27⟩, ⟨4434154377751, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434154377767, 3, [3, 6, 7, 8], 29⟩, ⟨4433080893991, 3, [5, 6, 7, 8], 33⟩, ⟨4433081029159, 3, [3, 5, 7, 8], 41⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433114186279, 3, [3, 6, 7, 8], 35⟩, ⟨4433147740711, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433078538863, 3, [3, 4, 5, 8], 39⟩, ⟨4434152215119, 3, [3, 4, 5, 8], 35⟩, ⟨4434152219431, 3, [3, 4, 7, 8], 43⟩, ⟨4433080635951, 3, [3, 6, 7, 8], 35⟩, ⟨4433080636007, 3, [3, 6, 7, 8], 35⟩, ⟨4434154377895, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434168992263, 3, [3, 4, 6, 8], 43⟩, ⟨4433078539055, 3, [3, 4, 5, 8], 39⟩, ⟨4434154377775, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound800 : checkSeedIndex localPlan800 localIndex800 = true :=
  index_of_summary_map localPlan800 (by decide +kernel)

private def localTags800 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 1819864762097626364566892524427121730182972148452560914, 393186888220718050681590527005127963744380438435964977176, 6040212348506686115025888466747754742316301475312111624,
  394527833419978070190578038616512715044326890809992675331, 393947142373382315301147062253630973655683810018039500822, 395389854853738623245022796540598661081899755279045099583, 389135133063679158687010752757529570475974633330900997,
  383128269899792551268479819947863918771110245187780613, 287435080238472732186914041991126486958141545475080197, 392516427176295125247039277236917514014540174450625937412, 393474257350359242367736009482310239618315191818792538136,
  24160437800076004830547263608707975745553
]

private theorem localCoverage800 :
    indexedCliqueCoverage localPlan800 localIndex800 4434154443271 35184091034623 localTags800 = true := by decide +kernel

theorem localCovered800 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154443271 x) (upper : packedSubset x 35184091034623)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan800 localIndex800 localIndexSound800
    localCoverage800 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows800 kept (equal rfl ▸ correct) noClique absent

private def localKeys801 : List Nat := []

private def localRows801 : List SemanticReceipt := []

private theorem alignedRows801 :
    localRows801.map SemanticReceipt.core = localKeys801.map (fun c => c % 2^36) := by rfl

private def localPlan801 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group11_sharedEarTable
  accepted := localKeys801.contains
  exactCore := true

private def localIndex801 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound801 : checkSeedIndex localPlan801 localIndex801 = true :=
  index_of_summary_map localPlan801 (by decide +kernel)

private def localTags801 : Array Nat :=
  #[
  644248043532
]

private theorem localCoverage801 :
    indexedCliqueCoverage localPlan801 localIndex801 4434154441223 35184091036671 localTags801 = true := by decide +kernel

theorem localCovered801 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154441223 x) (upper : packedSubset x 35184091036671)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan801 localIndex801 localIndexSound801
    localCoverage801 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows801 kept (equal rfl ▸ correct) noClique absent

private def localKeys802 : List Nat := []

private def localRows802 : List SemanticReceipt := []

private theorem alignedRows802 :
    localRows802.map SemanticReceipt.core = localKeys802.map (fun c => c % 2^36) := by rfl

private def localPlan802 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide),
  batch1[10]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[54]'(by decide),
  batch3[9]'(by decide), batch3[27]'(by decide), batch3[30]'(by decide), batch3[33]'(by decide), batch4[6]'(by decide), batch4[28]'(by decide),
  batch6[8]'(by decide), batch6[12]'(by decide), batch7[9]'(by decide), batch7[15]'(by decide), batch9[2]'(by decide), batch9[9]'(by decide),
  batch9[11]'(by decide), batch9[32]'(by decide), batch12[39]'(by decide), batch12[41]'(by decide), batch12[43]'(by decide), batch14[34]'(by decide),
  batch16[15]'(by decide), batch17[48]'(by decide), batch17[50]'(by decide), batch17[55]'(by decide), batch17[57]'(by decide), batch18[1]'(by decide),
  batch18[14]'(by decide), batch19[29]'(by decide), batch19[30]'(by decide), batch19[32]'(by decide), batch19[33]'(by decide), batch19[50]'(by decide),
  batch19[51]'(by decide), batch28[45]'(by decide), batch29[40]'(by decide), batch30[4]'(by decide), batch30[5]'(by decide), batch37[62]'(by decide),
  batch47[35]'(by decide), batch49[6]'(by decide), batch49[18]'(by decide), batch53[44]'(by decide), batch53[52]'(by decide), batch54[59]'(by decide),
  batch55[45]'(by decide), batch56[55]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys802.contains
  exactCore := true

private def localIndex802 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4433615341135, 3, [3, 7, 8, 9], 21⟩, ⟨4433615345167, 3, [3, 7, 8, 9], 32⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4433649156623, 3, [3, 5, 7, 8], 51⟩, ⟨4434152277519, 3, [3, 7, 8, 9], 21⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910308367, 3, [3, 5, 7, 8], 43⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩,
  ⟨4450795210255, 3, [1, 3, 7, 8], 31⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4502334817807, 3, [3, 7, 8, 9], 23⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩,
  ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩, ⟨4433615345231, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615345295, 3, [3, 4, 5, 8], 35⟩, ⟨4433078539023, 3, [3, 4, 5, 8], 35⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4434154374679, 3, [3, 6, 7, 8], 39⟩, ⟨4434154374695, 3, [3, 6, 7, 8], 35⟩, ⟨4442205536783, 3, [5, 7, 8], 32⟩,
  ⟨4433078535983, 3, [3, 4, 5, 8], 39⟩, ⟨4434152735503, 3, [3, 5, 7, 8], 35⟩, ⟨4434154309159, 3, [3, 6, 7, 8], 39⟩, ⟨4502871885319, 3, [3, 7, 8, 9], 25⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4434152539655, 3, [3, 7, 8, 9], 27⟩,
  ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4501797884431, 3, [3, 4, 7, 8], 36⟩
]

private theorem localIndexSound802 : checkSeedIndex localPlan802 localIndex802 = true :=
  index_of_summary_map localPlan802 (by decide +kernel)

private def localTags802 : Array Nat :=
  #[
  389176055866361748902549432299070944665304899944972299, 3448164658739854662753715032651046163324459491512877061, 393085158846919065444671922448986320350840988046893383717, 392606253990397082379418389884082980607569277934821576739,
  393953149144509622490909014544774447016235550113777192993, 397203742166263953798207348911634185134534823269935611923, 484958487982177982025348423487703590571907448349528100, 1724076483106915376014827307205921560680225555905183789,
  395198323694454649191697368672556711965800525781800583187, 3160818821779622329042204642099720982449688022377300002, 392899570152757251110666568190507108605003340326832963618, 287408681664461472452171930007037356719931352306356228,
  2394559359065967566777140790246541701025251880197226500, 392989377875614940244959820147161366117238827848724054042, 392510473019092964325770993194886086283592825256117080074, 396539209062691337642843444308288853640017180142097469450,
  4405931987586821123977600906422549012446845654405156864, 3065036388862362857052744223633632370134420636576845870, 395198319309638926709228130209142391185087126829529169953, 3160818821779622329042204642100929908268458226621874210,
  392899571614258887761004752552315014394536582169275662370, 478910702594063265467017909044262802601141236896239620, 2969248110027757063383897408405693854016615851066785838, 395198319309570624530613917753915904168758197774700314656,
  395198319309459120804620940352388428014953220363130376219, 393665812077607355270776161358465774531070680247736467490, 383128269899792550894314205948754722574637009209724966, 2490341791983227017628437837893517659917637110626910213,
  392707977518570028203024481648690391435377074468030513183, 478910702594063286734665841617423897342203500350869524, 6040253270552538526237306673813930403091643886547894318, 393761620725294505209737146118069945675402569505180942344,
  478910794875936269896066952330981404042743926596374568, 287354606081584588050017803442762714259811894111109133, 484946795946786735081150768524748238125072234448224260, 478910794875936269896066952330981404027245476983017509,
  219226249137253284439575177557641082272711296811021
]

private theorem localCoverage802 :
    indexedCliqueCoverage localPlan802 localIndex802 4434154440199 35184091037695 localTags802 = true := by decide +kernel

theorem localCovered802 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154440199 x) (upper : packedSubset x 35184091037695)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan802 localIndex802 localIndexSound802
    localCoverage802 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows802 kept (equal rfl ▸ correct) noClique absent

private def localKeys803 : List Nat := [4434154275343, 4434154275367, 4434154275375, 4434154275383, 4434154537487, 4434154799631, 4434171052559, 4451334144527, 4502873752079]

private def localRows803 : List SemanticReceipt := [(ofOriginal (liftPart31_2[1]'(by decide))), (ofCompact SevenBitmap.row556 SevenBitmap.bank556 SevenBitmap.checked556), (ofCompact SevenBitmap.row557 SevenBitmap.bank557 SevenBitmap.checked557), (ofCompact SevenBitmap.row558 SevenBitmap.bank558 SevenBitmap.checked558), (ofCompact SevenBitmap.row579 SevenBitmap.bank579 SevenBitmap.checked579), (ofCompact SevenBitmap.row582 SevenBitmap.bank582 SevenBitmap.checked582), (ofCompact SevenBitmap.row702 SevenBitmap.bank702 SevenBitmap.checked702), (ofCompact SevenBitmap.row1220 SevenBitmap.bank1220 SevenBitmap.checked1220), (ofOriginal (liftPart31_2[1]'(by decide)))]

private theorem alignedRows803 :
    localRows803.map SemanticReceipt.core = localKeys803.map (fun c => c % 2^36) := by rfl

private def localPlan803 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch1[47]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide),
  batch2[1]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[9]'(by decide), batch2[10]'(by decide), batch2[22]'(by decide),
  batch2[27]'(by decide), batch5[32]'(by decide), batch7[61]'(by decide), batch8[7]'(by decide), batch9[28]'(by decide), batch9[37]'(by decide),
  batch9[38]'(by decide), batch10[6]'(by decide), batch10[10]'(by decide), batch10[24]'(by decide), batch10[41]'(by decide), batch10[42]'(by decide),
  batch11[10]'(by decide), batch12[15]'(by decide), batch13[9]'(by decide), batch13[60]'(by decide), batch13[61]'(by decide), batch14[41]'(by decide),
  batch14[49]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide), batch17[9]'(by decide),
  batch17[52]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch18[1]'(by decide),
  batch18[3]'(by decide), batch18[14]'(by decide), batch18[22]'(by decide), batch18[37]'(by decide), batch18[52]'(by decide), batch18[62]'(by decide),
  batch18[63]'(by decide), batch26[53]'(by decide), batch29[52]'(by decide), batch30[14]'(by decide), batch30[15]'(by decide), batch30[23]'(by decide),
  batch32[8]'(by decide), batch32[10]'(by decide), batch32[11]'(by decide), batch32[40]'(by decide), batch32[51]'(by decide), batch32[59]'(by decide),
  batch33[3]'(by decide), batch33[29]'(by decide), batch33[42]'(by decide), batch33[49]'(by decide), batch34[23]'(by decide), batch34[55]'(by decide),
  batch34[62]'(by decide), batch35[3]'(by decide), batch35[22]'(by decide), batch35[34]'(by decide), batch36[30]'(by decide), batch36[34]'(by decide),
  batch36[43]'(by decide), batch36[58]'(by decide), batch39[16]'(by decide), batch39[20]'(by decide), batch39[21]'(by decide), batch39[35]'(by decide),
  batch39[49]'(by decide), batch40[21]'(by decide), batch42[5]'(by decide), batch42[33]'(by decide), batch42[34]'(by decide), batch42[60]'(by decide),
  batch43[23]'(by decide), batch43[25]'(by decide), batch43[54]'(by decide), batch48[9]'(by decide), batch48[10]'(by decide), batch50[47]'(by decide),
  batch51[23]'(by decide), batch51[30]'(by decide), batch51[46]'(by decide), batch53[45]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide),
  batch55[38]'(by decide), batch55[44]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys803.contains
  exactCore := true

private def localIndex803 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩,
  ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4434152677903, 3, [2, 3, 4, 5], 35⟩, ⟨4434154250767, 3, [2, 3, 4, 8], 21⟩,
  ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4434168955431, 3, [4, 5, 8, 9], 23⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4434185732623, 3, [3, 4, 5, 9], 27⟩, ⟨4434219287055, 3, [3, 7, 8, 9], 21⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4438449209871, 3, [3, 7, 8, 9], 21⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩,
  ⟨4502334759439, 3, [3, 4, 7, 8], 23⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩,
  ⟨4519514620431, 2, [1, 3, 7, 8, 9], 20⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨4707958407719, 2, [3, 4, 7, 8, 9], 19⟩, ⟨5533128999439, 3, [1, 3, 8, 9], 31⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨22026338222607, 3, [3, 4, 7, 9], 19⟩,
  ⟨22025264480807, 3, [7, 8, 9], 23⟩, ⟨4433665638935, 3, [3, 6, 7, 8], 43⟩, ⟨4434152964623, 3, [3, 4, 5, 7], 31⟩, ⟨4433617641999, 3, [1, 4, 5, 8], 41⟩, ⟨4433080795687, 3, [5, 6, 7, 8], 35⟩, ⟨4433081057831, 3, [3, 5, 7, 8], 29⟩,
  ⟨4434171027983, 3, [2, 3, 4, 8], 31⟩, ⟨4433634673167, 3, [3, 4, 5, 8], 31⟩, ⟨4433097802279, 3, [5, 6, 7, 8], 39⟩, ⟨4434185708047, 3, [4, 5, 6, 8], 31⟩, ⟨4433649123855, 3, [3, 5, 6, 7], 31⟩, ⟨4434186256911, 3, [3, 5, 6, 7], 29⟩,
  ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩, ⟨4433665638927, 3, [3, 6, 7, 8], 31⟩, ⟨4433682424335, 2, [3, 4, 6, 7, 8], 27⟩, ⟨4433682940431, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433715970575, 3, [3, 6, 7, 8], 31⟩, ⟨4435762799119, 3, [1, 4, 7], 32⟩,
  ⟨4435763053071, 3, [4, 5, 7], 30⟩, ⟨4435764888079, 3, [1, 3, 7], 26⟩, ⟨4435796345359, 2, [2, 3, 5, 7], 26⟩, ⟨4435829899783, 3, [3, 4, 7], 33⟩, ⟨4437910798863, 3, [3, 5, 7, 9], 35⟩, ⟨4437912601103, 2, [2, 3, 5, 7, 8], 25⟩,
  ⟨4437929116175, 3, [3, 6, 7, 8], 31⟩, ⟨4437945893391, 3, [1, 3, 5, 8], 39⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4442744185359, 3, [2, 3, 4, 8], 29⟩, ⟨4442207339023, 3, [3, 4, 7, 9], 23⟩, ⟨4442224083471, 2, [1, 3, 4, 6, 8], 24⟩,
  ⟨4442272350735, 3, [3, 4, 6, 7], 29⟩, ⟨4446502273551, 3, [3, 4, 7], 30⟩, ⟨4451332055567, 3, [2, 3, 4, 7], 27⟩, ⟨4450797502991, 3, [2, 5, 7, 8], 25⟩, ⟨4450797765135, 3, [1, 3, 7, 8], 19⟩, ⟨4450862285327, 2, [2, 3, 6, 7, 8], 23⟩,
  ⟨4455090635279, 3, [1, 3, 5, 7], 35⟩, ⟨4455092208143, 3, [2, 3, 7, 8], 29⟩, ⟨4459387175439, 3, [1, 3, 7, 8], 28⟩, ⟨4433081057839, 3, [3, 5, 7, 8], 33⟩, ⟨4433617928759, 3, [3, 5, 7, 8], 33⟩, ⟨4434236064271, 3, [3, 6, 7, 8], 31⟩,
  ⟨4436300153359, 3, [2, 3, 4, 5], 30⟩, ⟨4435779568135, 3, [1, 4, 5], 35⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4502871884303, 3, [5, 7, 8, 9], 25⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708493705743, 3, [5, 7, 8, 9], 25⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound803 : checkSeedIndex localPlan803 localIndex803 = true :=
  index_of_summary_map localPlan803 (by decide +kernel)

private def localTags803 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 396916413775823416288339047964072294062954918105470599201, 394527843741879381190071155819739968749294291346971362374, 395294106126771176193665065037263561422874331530537799740,
  1245218394640118257235618311472523257071295233112215580, 3639730985919905678927973802494165374348972149657763858, 392420763216399307190324421566939846125547948220338405415, 3065036388862362878507638970471475497518110495874224133,
  400753641952374137804019251802852078620646501753452363809, 3065036388862362857052744223633632370134420636574748724, 396820632804519298234691651274875399738978746910334124065, 4118641688536249953008549045829109127325546541476742223,
  3639730985921302559177161984020032805022820008337539116, 392995450506506189473974630240452429945579779244857753639, 3448164658741266855896336308393503920278078347918249988, 3448164658739854662754042804576486510563759479915741221,
  394426095368245503316977840775621656181473625724736110629, 3448164658739854662753715037656075611687883755200188513, 2400604222275969562638366272585187870860573314239565845, 4118641688536249953008549040915959535464155373025296410,
  399700027817033497282517748759498216675102365549421592620, 3448164658739854662753715032651046164489220842543845448, 396630615692759605214760859044005012470251334453053227045, 401424102907011477156181928794148924130356425209240031327,
  400945174666510683881051731713334437840376125085809119328, 3448164658739854662753715032651046163324477242884165695, 396630615692759605214760859044005012470251334453053227045, 397880163123354581687742204179024104303177203934751559775,
  3448164658739854662753715032651046163324459491783741460, 393857419326944769570390545479564685592214052447938740261, 3448164658739854662753715032651046163324459491512881203, 393374062668419591050467004690372141991686906386644860965,
  2490341884131301356965668228947067657096082129288630367, 394527843741879381190060771226038539423108639901628760095, 4991428640153927652944664531004
]

private theorem localCoverage803 :
    indexedCliqueCoverage localPlan803 localIndex803 4434154275335 35184090866239 localTags803 = true := by decide +kernel

theorem localCovered803 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154275335 x) (upper : packedSubset x 35184090866239)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan803 localIndex803 localIndexSound803
    localCoverage803 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows803 kept (equal rfl ▸ correct) noClique absent

private def localKeys804 : List Nat := []

private def localRows804 : List SemanticReceipt := []

private theorem alignedRows804 :
    localRows804.map SemanticReceipt.core = localKeys804.map (fun c => c % 2^36) := by rfl

private def localPlan804 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch7[61]'(by decide), batch8[49]'(by decide),
  batch8[55]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[21]'(by decide), batch9[32]'(by decide),
  batch9[38]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch10[42]'(by decide), batch11[10]'(by decide), batch12[5]'(by decide),
  batch12[15]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide), batch14[41]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide),
  batch16[42]'(by decide), batch16[52]'(by decide), batch17[2]'(by decide), batch17[9]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide),
  batch17[57]'(by decide), batch29[32]'(by decide), batch29[61]'(by decide), batch31[49]'(by decide), batch33[1]'(by decide), batch33[3]'(by decide),
  batch33[49]'(by decide), batch34[23]'(by decide), batch36[47]'(by decide), batch40[12]'(by decide), batch47[52]'(by decide), batch48[12]'(by decide),
  batch50[14]'(by decide), batch55[20]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys804.contains
  exactCore := true

private def localIndex804 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152669967, 3, [3, 4, 5, 9], 25⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩,
  ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩,
  ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩,
  ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4433080533799, 3, [3, 7, 8, 9], 25⟩, ⟨4433095213863, 3, [3, 4, 5, 8], 39⟩, ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433682940431, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433715970575, 3, [3, 6, 7, 8], 31⟩, ⟨4437943796495, 3, [1, 3, 5, 8], 27⟩, ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩, ⟨4433078960943, 3, [3, 5, 7, 8], 37⟩, ⟨4433081058087, 3, [3, 5, 7, 8], 37⟩,
  ⟨4433682416399, 3, [3, 6, 7, 8], 31⟩, ⟨4433112515343, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound804 : checkSeedIndex localPlan804 localIndex804 = true :=
  index_of_summary_map localPlan804 (by decide +kernel)

private def localTags804 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395485668069647020924244753807227864310339037453778812961, 3065036388862362857052744223633632370134438263120269353, 393665828153121831696287535436277895472953517949742874657,
  3160818821779622307883271846162057882137283576417751071, 395294075435928110262786853593650445207975675549637148706, 3065036388862362857052744223633632370134420636574093320, 3166796454799244279786312489579517185894232021507637281,
  3160818821779622329239512794248339125288833758632607778, 393953176913509055253639449587612852131786165869053476898, 395006720738702023002553343839849364831459376843350413349, 396443479244234447427979559666143839318575202199185723418,
  3160818821779622307883271846162057882137283585007620109, 396156102716185839903020264722290201527477779119512748066, 3160818821779622307883271846162057882137265992821444615, 395294073974426472931883935389965612491692655893704605730,
  270851575815
]

private theorem localCoverage804 :
    indexedCliqueCoverage localPlan804 localIndex804 4434154275591 35184090866495 localTags804 = true := by decide +kernel

theorem localCovered804 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154275591 x) (upper : packedSubset x 35184090866495)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan804 localIndex804 localIndexSound804
    localCoverage804 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows804 kept (equal rfl ▸ correct) noClique absent

private def localKeys805 : List Nat := []

private def localRows805 : List SemanticReceipt := []

private theorem alignedRows805 :
    localRows805.map SemanticReceipt.core = localKeys805.map (fun c => c % 2^36) := by rfl

private def localPlan805 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch8[10]'(by decide), batch8[55]'(by decide), batch9[13]'(by decide),
  batch9[21]'(by decide), batch9[32]'(by decide), batch9[38]'(by decide), batch10[42]'(by decide), batch12[15]'(by decide), batch13[31]'(by decide),
  batch13[61]'(by decide), batch15[22]'(by decide), batch17[9]'(by decide), batch28[6]'(by decide), batch31[36]'(by decide), batch33[3]'(by decide),
  batch34[23]'(by decide), batch47[52]'(by decide), batch47[53]'(by decide), batch50[14]'(by decide), batch51[53]'(by decide), batch55[20]'(by decide),
  batch56[53]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys805.contains
  exactCore := true

private def localIndex805 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4434152669967, 3, [3, 4, 5, 9], 25⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437943796367, 3, [1, 3, 5, 8], 39⟩,
  ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4434152178343, 3, [3, 7, 8, 9], 23⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433715970575, 3, [3, 6, 7, 8], 31⟩, ⟨4433078960943, 3, [3, 5, 7, 8], 37⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩, ⟨4433682416399, 3, [3, 6, 7, 8], 31⟩, ⟨4437373403815, 3, [3, 5, 7, 8], 41⟩, ⟨4433112515343, 3, [3, 5, 7, 8], 33⟩,
  ⟨4442205733391, 3, [1, 5, 7], 30⟩
]

private theorem localIndexSound805 : checkSeedIndex localPlan805 localIndex805 = true :=
  index_of_summary_map localPlan805 (by decide +kernel)

private def localTags805 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224977727496, 393761582817708689247314125133605249305320341414655033375, 1724076483106915354918200573147605731404830522945703959, 392899540922277096791803097285217729076641160965756813331,
  3160818821779622329161627306799405209571009668216782882, 392707993594597414962236317875468085065208271356693839906, 392995329110325367861375522588823580325657899681078972440, 1819864762099018480982035937268358348871794268789673990,
  394144692087663477892811597826976042855795656022271000600, 113998131247067041305068800910315218294280055689244
]

private theorem localCoverage805 :
    indexedCliqueCoverage localPlan805 localIndex805 4434154275463 35184090866623 localTags805 = true := by decide +kernel

theorem localCovered805 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154275463 x) (upper : packedSubset x 35184090866623)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan805 localIndex805 localIndexSound805
    localCoverage805 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows805 kept (equal rfl ▸ correct) noClique absent

private def localKeys806 : List Nat := [4434154275407]

private def localRows806 : List SemanticReceipt := [(ofCompact SevenBitmap.row559 SevenBitmap.bank559 SevenBitmap.checked559)]

private theorem alignedRows806 :
    localRows806.map SemanticReceipt.core = localKeys806.map (fun c => c % 2^36) := by rfl

private def localPlan806 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide),
  batch5[29]'(by decide), batch5[60]'(by decide), batch7[61]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide), batch8[55]'(by decide),
  batch9[9]'(by decide), batch9[10]'(by decide), batch9[21]'(by decide), batch9[31]'(by decide), batch9[32]'(by decide), batch10[0]'(by decide),
  batch10[1]'(by decide), batch10[24]'(by decide), batch10[41]'(by decide), batch10[42]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide),
  batch12[5]'(by decide), batch13[9]'(by decide), batch13[60]'(by decide), batch13[61]'(by decide), batch14[41]'(by decide), batch14[49]'(by decide),
  batch15[22]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[53]'(by decide),
  batch17[55]'(by decide), batch17[56]'(by decide), batch17[57]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch18[1]'(by decide),
  batch18[3]'(by decide), batch18[14]'(by decide), batch18[33]'(by decide), batch18[53]'(by decide), batch29[31]'(by decide), batch29[32]'(by decide),
  batch29[58]'(by decide), batch31[62]'(by decide), batch33[0]'(by decide), batch33[1]'(by decide), batch33[49]'(by decide), batch34[23]'(by decide),
  batch35[22]'(by decide), batch35[29]'(by decide), batch35[52]'(by decide), batch36[27]'(by decide), batch36[58]'(by decide), batch39[18]'(by decide),
  batch39[49]'(by decide), batch40[12]'(by decide), batch40[21]'(by decide), batch42[28]'(by decide), batch42[51]'(by decide), batch43[23]'(by decide),
  batch43[25]'(by decide), batch43[54]'(by decide), batch48[9]'(by decide), batch48[10]'(by decide), batch48[11]'(by decide), batch48[12]'(by decide),
  batch49[30]'(by decide), batch50[14]'(by decide), batch51[23]'(by decide), batch51[26]'(by decide), batch53[14]'(by decide), batch53[52]'(by decide),
  batch55[20]'(by decide), batch55[44]'(by decide), batch55[45]'(by decide), batch56[53]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys806.contains
  exactCore := true

private def localIndex806 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩,
  ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669967, 3, [3, 4, 5, 9], 25⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434185732623, 3, [3, 4, 5, 9], 27⟩, ⟨4434219287055, 3, [3, 7, 8, 9], 21⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4438449209871, 3, [3, 7, 8, 9], 21⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502871622223, 3, [3, 4, 7, 9], 21⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩,
  ⟨4519514620431, 2, [1, 3, 7, 8, 9], 20⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨5533126902351, 3, [5, 8, 9], 19⟩, ⟨22025801318991, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4433078960743, 3, [3, 5, 7, 8], 31⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434154250831, 3, [2, 3, 4, 8], 33⟩, ⟨4433632576079, 3, [3, 4, 5, 8], 31⟩, ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4433682940431, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433715970575, 3, [3, 6, 7, 8], 31⟩,
  ⟨4435796345359, 2, [2, 3, 5, 7], 26⟩, ⟨4435829867087, 2, [2, 3, 4, 5, 6], 26⟩, ⟨4437910274839, 3, [3, 5, 7, 8], 41⟩, ⟨4437910766159, 3, [3, 5, 7, 9], 27⟩, ⟨4437945893391, 3, [1, 3, 5, 8], 39⟩, ⟨4442744177231, 3, [3, 4, 7, 9], 23⟩,
  ⟨4442272350735, 3, [3, 4, 6, 7], 29⟩, ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩, ⟨4446502273551, 3, [3, 4, 7], 30⟩, ⟨4450797240911, 2, [1, 3, 7, 8, 9], 22⟩, ⟨4450862252623, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4455090635279, 3, [1, 3, 5, 7], 35⟩,
  ⟨4455092208143, 3, [2, 3, 7, 8], 29⟩, ⟨4459387175439, 3, [1, 3, 7, 8], 28⟩, ⟨4433081057839, 3, [3, 5, 7, 8], 33⟩, ⟨4433617928759, 3, [3, 5, 7, 8], 33⟩, ⟨4434154799695, 3, [3, 5, 7, 9], 23⟩, ⟨4433081058087, 3, [3, 5, 7, 8], 37⟩,
  ⟨4433634181703, 3, [3, 5, 6, 8], 31⟩, ⟨4433682416399, 3, [3, 6, 7, 8], 31⟩, ⟨4436300153359, 3, [2, 3, 4, 5], 30⟩, ⟨4435764888135, 3, [1, 3, 7], 30⟩, ⟨4450797765199, 3, [2, 3, 7, 8], 25⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩,
  ⟨4433112515343, 3, [3, 5, 7, 8], 33⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4442205733391, 3, [1, 5, 7], 30⟩
]

private theorem localIndexSound806 : checkSeedIndex localPlan806 localIndex806 = true :=
  index_of_summary_map localPlan806 (by decide +kernel)

private def localTags806 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 394336278876245569335479243737733925429135868702429806623, 2394559359065967566777143959374250533325186615903064114, 394432062770597563881440560309458273221733819781344067610,
  2298771080231360411963249405646949044472838921598930952, 3927078284404075429324747538668223777602414632341471257, 3639731076506915944677333083189223868389331398822723627, 396251950825242336259144061806691740613580079478950858789,
  398263361544574714923766654995948631785690449083644317763, 396060305669344945678429016940339598441842904136035536971, 392516522266674050682608172253591462476578039045788799040, 395772987508656252733470454001327344736109385432281649191,
  2394559451593165123419307427661267510775251616701485088, 3256601345863738622032580532432687323188126476247433242, 1251209181351505706418629120969046079841726307667345444, 392420647667005571532199897064696712530649931477790425106,
  4310151107739456010200011232880165021400181865854144545, 2969248110027757063383897408405694610333386579583893567, 397113924120972514227791113706401408311245648324838096928, 2969248110027757063383897408405693855170944593119612945,
  397209686092733045553932116827360945730523183791831318560, 3065036388862362857052744223633632371287078262688124935, 392995384738108407637882889427425271021831291938460008481, 2969248110027757063383897408405693854016615674970181679,
  395581453425476964023112177238550708504365442785286881312, 3065036388863773008449240376292541577241193723371585569, 397880187968213375220140430840331125198376776568307580961, 393659844674742380969539753465248742999677205716925747224,
  397305490448933093027341353795845360052318753423888617507, 2490341791983227017628437837893519006520102721477021774, 393091124788437118577624805051699426365796888312853561375, 24160281705379183436177911076068132327475
]

private theorem localCoverage806 :
    indexedCliqueCoverage localPlan806 localIndex806 4434154275399 35184090866687 localTags806 = true := by decide +kernel

theorem localCovered806 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154275399 x) (upper : packedSubset x 35184090866687)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan806 localIndex806 localIndexSound806
    localCoverage806 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows806 kept (equal rfl ▸ correct) noClique absent

private def localKeys807 : List Nat := []

private def localRows807 : List SemanticReceipt := []

private theorem alignedRows807 :
    localRows807.map SemanticReceipt.core = localKeys807.map (fun c => c % 2^36) := by rfl

private def localPlan807 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[21]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[54]'(by decide), batch4[15]'(by decide), batch7[2]'(by decide), batch8[44]'(by decide),
  batch8[46]'(by decide), batch8[49]'(by decide), batch8[58]'(by decide), batch9[9]'(by decide), batch9[11]'(by decide), batch9[13]'(by decide),
  batch9[25]'(by decide), batch9[38]'(by decide), batch10[1]'(by decide), batch12[5]'(by decide), batch14[24]'(by decide), batch17[2]'(by decide),
  batch17[51]'(by decide), batch17[57]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch18[35]'(by decide), batch28[13]'(by decide),
  batch28[14]'(by decide), batch28[15]'(by decide), batch28[23]'(by decide), batch29[11]'(by decide), batch29[34]'(by decide), batch30[0]'(by decide),
  batch30[1]'(by decide), batch30[15]'(by decide), batch31[39]'(by decide), batch31[40]'(by decide), batch31[52]'(by decide), batch32[34]'(by decide),
  batch32[36]'(by decide), batch32[42]'(by decide), batch33[3]'(by decide), batch34[46]'(by decide), batch38[58]'(by decide), batch38[60]'(by decide),
  batch39[2]'(by decide), batch41[54]'(by decide), batch42[3]'(by decide), batch44[42]'(by decide), batch47[28]'(by decide), batch47[29]'(by decide),
  batch47[58]'(by decide), batch47[59]'(by decide), batch47[60]'(by decide), batch50[8]'(by decide), batch50[10]'(by decide), batch53[52]'(by decide),
  batch53[53]'(by decide), batch55[44]'(by decide), batch55[45]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys807.contains
  exactCore := true

private def localIndex807 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437910241935, 3, [3, 7, 8, 9], 27⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4434152149583, 3, [3, 4, 8, 9], 21⟩,
  ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152182287, 3, [3, 7, 8, 9], 21⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨5533126906383, 2, [3, 5, 7, 8, 9], 17⟩, ⟨4434152182359, 3, [3, 4, 5, 8], 35⟩,
  ⟨4434152182423, 3, [3, 4, 5, 8], 35⟩, ⟨4434152182551, 3, [3, 4, 5, 8], 35⟩, ⟨4433078448655, 3, [3, 4, 6, 7], 35⟩, ⟨4433078702607, 3, [3, 4, 7, 8], 41⟩, ⟨4433078964775, 3, [3, 5, 7, 8], 33⟩, ⟨4434154279447, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434154279463, 3, [3, 6, 7, 8], 29⟩, ⟨4433080795687, 3, [5, 6, 7, 8], 35⟩, ⟨4433632055887, 3, [3, 5, 6, 8], 35⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095217671, 3, [3, 4, 6, 8], 39⟩, ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩, ⟨4433111994895, 3, [3, 6, 7, 8], 39⟩, ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩, ⟨4435225891343, 3, [2, 4, 7, 8], 32⟩, ⟨4441668342351, 3, [3, 4, 6, 7], 33⟩, ⟨4441668342543, 3, [3, 4, 7, 8], 33⟩,
  ⟨4441668375055, 3, [3, 4, 6, 7], 33⟩, ⟨4450258276943, 3, [3, 4, 7, 8], 33⟩, ⟨4450258309647, 3, [3, 4, 7, 8], 29⟩, ⟨4433615311535, 3, [3, 4, 5, 8], 35⟩, ⟨4433078440559, 3, [3, 4, 5, 8], 39⟩, ⟨4433078440751, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433080537647, 3, [3, 6, 7, 8], 35⟩, ⟨4433080537703, 3, [3, 6, 7, 8], 35⟩, ⟨4434154279591, 3, [3, 6, 7, 8], 35⟩, ⟨4434219258511, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩,
  ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound807 : checkSeedIndex localPlan807 localIndex807 = true :=
  index_of_summary_map localPlan807 (by decide +kernel)

private def localTags807 : Array Nat :=
  #[
  395767008505078813896635346570247325966471422342041370630, 2394559359065967566777140790246541516549102972625358888, 396922404561934054996431106403891409777098620365562642458, 396635058725598250993331919588658081642148785262057095201,
  397113928505142926612038983405182911345161993650618499103, 394815161810999835185294527790292425172812585451147825200, 6040238655536167258990594421867731938453996188315160626, 396060367051453389437578997558614334078798313329977982979,
  2490341791983227017628437837893517659913696345255383074, 3448164658741253584790560933398097182818070447330951199, 397401255342715661462527019238613531590278266204710309900, 478910794541427133612309130838726410185164482060156933,
  392318911076484728218476199816492222464010791396853284877, 397784366074551198086725619658103056986117341632438603783, 478910702594063286656781388740610150475502968618815498, 2969248110027757063383897408405693854016615808117506094,
  393282737882441729783439480314123250829873938513522655264, 383128269899792551268481246054789581353615853938610179, 2490341791983227017628437837893517659913133549654245381, 397018147533838808898658376746348876001674838398262575135,
  394910942782326253643842511291116787268801206087034409006, 393372506145424143143250677610159644366360390399349887025, 3735513418747962489246745541451022429250694965823868987, 395964581695846467061912015802403409810846451324643115048,
  397586879112580862999015596912208838199817708248765501458, 3160818821779622307883271846162057882137265992552943651, 394527843741521177150458429919143753443934278611546406946, 7381172253793819329390759162328238196735577574331453486,
  1819864762097626364566893950592000365323753775081652232, 394432035001575827630083017922366700803854272994693677080, 393186877990184302592750430720490043006240879682498199585, 1309739957672424312834
]

private theorem localCoverage807 :
    indexedCliqueCoverage localPlan807 localIndex807 4434154279431 35184090870783 localTags807 = true := by decide +kernel

theorem localCovered807 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154279431 x) (upper : packedSubset x 35184090870783)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan807 localIndex807 localIndexSound807
    localCoverage807 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows807 kept (equal rfl ▸ correct) noClique absent

private def localKeys808 : List Nat := []

private def localRows808 : List SemanticReceipt := []

private theorem alignedRows808 :
    localRows808.map SemanticReceipt.core = localKeys808.map (fun c => c % 2^36) := by rfl

private def localPlan808 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[27]'(by decide), batch1[54]'(by decide), batch2[14]'(by decide), batch2[47]'(by decide), batch3[59]'(by decide), batch5[62]'(by decide),
  batch6[62]'(by decide), batch8[44]'(by decide), batch8[46]'(by decide), batch8[49]'(by decide), batch8[58]'(by decide), batch9[11]'(by decide),
  batch10[1]'(by decide), batch12[5]'(by decide), batch16[1]'(by decide), batch16[2]'(by decide), batch16[57]'(by decide), batch17[51]'(by decide),
  batch17[57]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch20[11]'(by decide), batch24[51]'(by decide), batch29[11]'(by decide),
  batch30[0]'(by decide), batch32[36]'(by decide), batch32[42]'(by decide), batch34[27]'(by decide), batch37[17]'(by decide), batch38[60]'(by decide),
  batch39[2]'(by decide), batch42[3]'(by decide), batch43[59]'(by decide), batch47[28]'(by decide), batch47[29]'(by decide), batch47[30]'(by decide),
  batch47[31]'(by decide), batch47[58]'(by decide), batch47[61]'(by decide), batch50[10]'(by decide), batch53[52]'(by decide), batch53[53]'(by decide),
  batch55[44]'(by decide), batch55[45]'(by decide), batch57[2]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys808.contains
  exactCore := true

private def localIndex808 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨4433615276879, 3, [3, 4, 8, 9], 27⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4434152149583, 3, [3, 4, 8, 9], 21⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152182287, 3, [3, 7, 8, 9], 21⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4450795145807, 3, [3, 4, 7, 8], 33⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩,
  ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4433615317519, 3, [3, 4, 6, 7], 35⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩, ⟨4433078702607, 3, [3, 4, 7, 8], 41⟩,
  ⟨4434154279447, 3, [3, 6, 7, 8], 39⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩, ⟨4433111994895, 3, [3, 6, 7, 8], 39⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205211215, 3, [3, 4, 6, 7], 33⟩, ⟨4441668342543, 3, [3, 4, 7, 8], 33⟩,
  ⟨4441668375055, 3, [3, 4, 6, 7], 33⟩, ⟨4450258309647, 3, [3, 4, 7, 8], 29⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4433078440559, 3, [3, 4, 5, 8], 39⟩, ⟨4433078440751, 3, [3, 4, 5, 8], 39⟩, ⟨4434152180327, 3, [3, 4, 5, 8], 35⟩,
  ⟨4434152180519, 3, [3, 4, 5, 8], 35⟩, ⟨4433080537647, 3, [3, 6, 7, 8], 35⟩, ⟨4434154277415, 3, [3, 6, 7, 8], 39⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4434154251015, 3, [0, 3, 4, 8], 39⟩
]

private theorem localIndexSound808 : checkSeedIndex localPlan808 localIndex808 = true :=
  index_of_summary_map localPlan808 (by decide +kernel)

private def localTags808 : Array Nat :=
  #[
  389145364153571838353022169785298156540705233315889164, 3448164658739854662753715032651046163324459491512877061, 3543948553069548484950626228634359123727690130763677733, 3065036480229911454723768616425636663928775347060277286,
  393857368173138614451898733409590751178360210783440338977, 396347705580103994961484874512531684998835228241916137502, 484945334601248516685816293746801778644233674443395073, 1724076483106915375905788280895065037837709197552058413,
  393761585740487568424164706482239866434994621214231101459, 393474253057779384672019871685839929395820724272605761565, 766258003219097068497779313259774211347988672963874816, 2298771080231360411963249405671128113108040686260977667,
  396156093855919980573970851371425806717932320770129264665, 3831295851576018959288342646390504240497025772955963435, 3160818821781016466024095485406203389725421507688140807, 394144684780935826528960917702614345903584676564957397026,
  105748188861878644086036269566779236302061143950096076814, 392707968749047279251530749883006705763001708524375379970, 389145364153571838353022169785299171122325332428918805, 3448164658739854662753715032651046163324459491512877061,
  393570038413030897789689269434228602643613172067535556611, 4310155402416970405021057514087349781169186085192208423, 102
]

private theorem localCoverage808 :
    indexedCliqueCoverage localPlan808 localIndex808 4434154277383 35184090872831 localTags808 = true := by decide +kernel

theorem localCovered808 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154277383 x) (upper : packedSubset x 35184090872831)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan808 localIndex808 localIndexSound808
    localCoverage808 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows808 kept (equal rfl ▸ correct) noClique absent

private def localKeys809 : List Nat := [4434154276367, 4434154276431]

private def localRows809 : List SemanticReceipt := [(ofCompact SevenBitmap.row560 SevenBitmap.bank560 SevenBitmap.checked560), (ofCompact SevenBitmap.row561 SevenBitmap.bank561 SevenBitmap.checked561)]

private theorem alignedRows809 :
    localRows809.map SemanticReceipt.core = localKeys809.map (fun c => c % 2^36) := by rfl

private def localPlan809 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch8[7]'(by decide), batch8[10]'(by decide),
  batch8[49]'(by decide), batch8[55]'(by decide), batch9[9]'(by decide), batch9[11]'(by decide), batch9[23]'(by decide), batch9[32]'(by decide),
  batch10[1]'(by decide), batch10[24]'(by decide), batch12[5]'(by decide), batch13[31]'(by decide), batch13[60]'(by decide), batch14[41]'(by decide),
  batch16[52]'(by decide), batch17[2]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch17[56]'(by decide), batch17[57]'(by decide),
  batch17[58]'(by decide), batch18[0]'(by decide), batch18[1]'(by decide), batch18[3]'(by decide), batch18[14]'(by decide), batch18[34]'(by decide),
  batch18[53]'(by decide), batch18[55]'(by decide), batch21[32]'(by decide), batch28[9]'(by decide), batch28[10]'(by decide), batch29[50]'(by decide),
  batch29[62]'(by decide), batch29[63]'(by decide), batch31[37]'(by decide), batch32[0]'(by decide), batch32[51]'(by decide), batch32[57]'(by decide),
  batch33[47]'(by decide), batch34[23]'(by decide), batch34[60]'(by decide), batch35[20]'(by decide), batch35[22]'(by decide), batch36[28]'(by decide),
  batch36[34]'(by decide), batch36[48]'(by decide), batch39[16]'(by decide), batch39[18]'(by decide), batch39[21]'(by decide), batch40[12]'(by decide),
  batch40[13]'(by decide), batch40[21]'(by decide), batch42[28]'(by decide), batch42[29]'(by decide), batch42[33]'(by decide), batch43[25]'(by decide),
  batch43[54]'(by decide), batch47[26]'(by decide), batch47[62]'(by decide), batch48[5]'(by decide), batch48[8]'(by decide), batch49[31]'(by decide),
  batch50[14]'(by decide), batch51[21]'(by decide), batch53[15]'(by decide), batch53[52]'(by decide), batch53[53]'(by decide), batch54[58]'(by decide),
  batch55[45]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys809.contains
  exactCore := true

private def localIndex809 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152670735, 3, [3, 5, 7, 9], 23⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434185732623, 3, [3, 4, 5, 9], 27⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437943796367, 3, [1, 3, 5, 8], 39⟩, ⟨4438449209871, 3, [3, 7, 8, 9], 21⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502871622223, 3, [3, 4, 7, 9], 21⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩,
  ⟨4502871623183, 3, [3, 4, 7, 9], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4519514620431, 2, [1, 3, 7, 8, 9], 20⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨5533126903311, 2, [3, 5, 7, 8, 9], 17⟩,
  ⟨22025801318991, 2, [3, 4, 5, 7, 9], 14⟩, ⟨22025801319951, 3, [3, 4, 7, 9], 19⟩, ⟨4433615308375, 3, [3, 4, 5, 8], 35⟩, ⟨4433078437479, 3, [3, 4, 5, 8], 35⟩, ⟨4434152179479, 3, [3, 4, 5, 8], 35⟩, ⟨4434152932879, 3, [3, 4, 5, 7], 43⟩,
  ⟨4433617405463, 3, [3, 6, 7, 8], 35⟩, ⟨4433080534567, 3, [3, 6, 7, 8], 35⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433632577031, 3, [3, 4, 6, 8], 31⟩, ⟨4433649123855, 3, [3, 5, 6, 7], 31⟩, ⟨4433649354255, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433682908687, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433715970575, 3, [3, 6, 7, 8], 31⟩, ⟨4436299892231, 3, [2, 4, 7], 28⟩, ⟨4436333184527, 3, [2, 4, 7], 28⟩, ⟨4435796345359, 2, [2, 3, 5, 7], 26⟩, ⟨4437910767119, 3, [3, 5, 6, 7], 35⟩,
  ⟨4437912601103, 2, [2, 3, 5, 7, 8], 25⟩, ⟨4437943797263, 3, [2, 3, 5, 8], 39⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4442744177231, 3, [3, 4, 7, 9], 23⟩, ⟨4442207339023, 3, [3, 4, 7, 9], 23⟩, ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩,
  ⟨4446500177423, 3, [2, 3, 6, 7], 26⟩, ⟨4446502273551, 3, [3, 4, 7], 30⟩, ⟨4450797240911, 2, [1, 3, 7, 8, 9], 22⟩, ⟨4450797241871, 2, [1, 3, 7, 8, 9], 22⟩, ⟨4450797502991, 3, [2, 5, 7, 8], 25⟩, ⟨4455092208143, 3, [2, 3, 7, 8], 29⟩,
  ⟨4459387175439, 3, [1, 3, 7, 8], 28⟩, ⟨4433078437679, 3, [3, 4, 5, 8], 39⟩, ⟨4434154284559, 3, [3, 4, 7, 8], 33⟩, ⟨4434154538511, 3, [5, 7, 8, 9], 25⟩, ⟨4434154768143, 3, [3, 5, 6, 7], 29⟩, ⟨4434171053583, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682416399, 3, [3, 6, 7, 8], 31⟩, ⟨4435762791951, 3, [1, 3, 7], 35⟩, ⟨4450797766159, 3, [2, 3, 7, 8], 25⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4434154276375, 3, [3, 6, 7, 8], 39⟩,
  ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound809 : checkSeedIndex localPlan809 localIndex809 = true :=
  index_of_summary_map localPlan809 (by decide +kernel)

private def localTags809 : Array Nat :=
  #[
  1245159934552332442650109655888916023854617428985577478, 3639730985919905678927973802494165374348972149657763858, 393186984680360308842128670725137414658784888621913079847, 3262589118181979989838953169030793410140594942792503304,
  393091206631769193016167761573072506042084413930433282084, 394138749531262971237776736911233219195517305931432005663, 2304833481059591180436280033689032699129581250490667035, 397401269959025480715308818598841015582619766065976705049,
  3256601254607680139049144342970379948141774150132830281, 399125361055610024765997557299330438711342842846002872356, 396156146470135018473376164264275287028325045650283827241, 3256601254607680139049144342970379946981235082668605444,
  3448164658741246098609641894383226381283674429865132068, 3448164658739854662753715037659701319228815908001353745, 394048973961219689068635657015627559410877763212258512913, 396150104713644638818174716269909249199755264578261942296,
  1245159934552344352532951888735137241965877699786833983, 392995336417833554515890113607247743907072997960474361874, 3065036388863772668062723995058938919817283371513548806, 394336254030271710597282722000904391127854014526535106593,
  392516475497149801487522506453882840371695151461692411908, 4405931987586821123977600906422549012446845770368290817, 3065036388862362857052744223633632370134420636576387111, 395767042120173999644570287693709562175240863763832897569,
  399795870238686349590255518246595390160271987572648969295, 395389847638733938882162020294511942211556189099522265122, 395294066667899543226183574018628234574975819019588800578, 394910958766919190250643883798555295819232284772203827265,
  393660027454015306380035866738668580348448005292646600728, 389222823762651121406217588222968852395015458360066153, 3448164658739854662753715032651046163324459491512877061, 393947187588654735151713569752426549570547015789108334609,
  393947187588654735130481943532839502397618212461799346205, 15426749090136975443521587109275053719358674687529324571, 24160281705379183437523370472030222422030
]

private theorem localCoverage809 :
    indexedCliqueCoverage localPlan809 localIndex809 4434154276359 35184090867711 localTags809 = true := by decide +kernel

theorem localCovered809 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154276359 x) (upper : packedSubset x 35184090867711)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan809 localIndex809 localIndexSound809
    localCoverage809 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows809 kept (equal rfl ▸ correct) noClique absent

private def localKeys810 : List Nat := []

private def localRows810 : List SemanticReceipt := []

private theorem alignedRows810 :
    localRows810.map SemanticReceipt.core = localKeys810.map (fun c => c % 2^36) := by rfl

private def localPlan810 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[21]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[54]'(by decide), batch4[15]'(by decide), batch7[2]'(by decide), batch8[44]'(by decide),
  batch8[46]'(by decide), batch8[49]'(by decide), batch8[58]'(by decide), batch9[9]'(by decide), batch9[11]'(by decide), batch9[25]'(by decide),
  batch10[1]'(by decide), batch12[5]'(by decide), batch14[24]'(by decide), batch17[2]'(by decide), batch17[51]'(by decide), batch17[57]'(by decide),
  batch18[0]'(by decide), batch18[34]'(by decide), batch28[9]'(by decide), batch28[23]'(by decide), batch29[11]'(by decide), batch29[62]'(by decide),
  batch29[63]'(by decide), batch30[0]'(by decide), batch31[37]'(by decide), batch31[52]'(by decide), batch32[34]'(by decide), batch32[36]'(by decide),
  batch32[42]'(by decide), batch34[46]'(by decide), batch38[58]'(by decide), batch38[60]'(by decide), batch39[2]'(by decide), batch41[54]'(by decide),
  batch42[3]'(by decide), batch47[26]'(by decide), batch47[28]'(by decide), batch50[8]'(by decide), batch50[10]'(by decide), batch53[52]'(by decide),
  batch53[53]'(by decide), batch55[45]'(by decide), batch55[56]'(by decide), batch56[30]'(by decide), batch56[31]'(by decide), batch56[55]'(by decide),
  batch57[2]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys810.contains
  exactCore := true

private def localIndex810 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437910241935, 3, [3, 7, 8, 9], 27⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4434152149583, 3, [3, 4, 8, 9], 21⟩,
  ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152182287, 3, [3, 7, 8, 9], 21⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩,
  ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨5533126903311, 2, [3, 5, 7, 8, 9], 17⟩, ⟨4433078437479, 3, [3, 4, 5, 8], 35⟩, ⟨4433078448655, 3, [3, 4, 6, 7], 35⟩, ⟨4433078702607, 3, [3, 4, 7, 8], 41⟩, ⟨4433617405463, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433080534567, 3, [3, 6, 7, 8], 35⟩, ⟨4434154279447, 3, [3, 6, 7, 8], 39⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095217671, 3, [3, 4, 6, 8], 39⟩, ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433111994895, 3, [3, 6, 7, 8], 39⟩, ⟨4435225891343, 3, [2, 4, 7, 8], 32⟩, ⟨4441668342351, 3, [3, 4, 6, 7], 33⟩, ⟨4441668342543, 3, [3, 4, 7, 8], 33⟩, ⟨4441668375055, 3, [3, 4, 6, 7], 33⟩, ⟨4450258276943, 3, [3, 4, 7, 8], 33⟩,
  ⟨4450258309647, 3, [3, 4, 7, 8], 29⟩, ⟨4433078437679, 3, [3, 4, 5, 8], 39⟩, ⟨4433078440559, 3, [3, 4, 5, 8], 39⟩, ⟨4434219258511, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩,
  ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4433615308463, 3, [3, 4, 5, 8], 39⟩, ⟨4433617371791, 3, [1, 3, 8, 9], 26⟩, ⟨4434154276391, 3, [3, 6, 7, 8], 39⟩, ⟨4501797884431, 3, [3, 4, 7, 8], 36⟩,
  ⟨4434154251015, 3, [0, 3, 4, 8], 39⟩
]

private theorem localIndexSound810 : checkSeedIndex localPlan810 localIndex810 = true :=
  index_of_summary_map localPlan810 (by decide +kernel)

private def localTags810 : Array Nat :=
  #[
  1245159934552328018911839824527938240813824363718967302, 3639730985919905678927973802494165374348972149657763858, 3735513418747962489246745541443768745204672774901141518, 393953169606244866028766640527533966079754082099288608782,
  395294098728876670688811657413600488063576070046065823772, 3256601254607680139049144342970379946981235082668605444, 396060333436627210512197427715512603796693199881014870052, 766339937071273433301978906496443855255065288344735763,
  2298771080231360411963249405679590501611622721936162819, 3166787685254202770967160632177688059135950189177208857, 392516419959909178993188086217232173848630826237929193506, 389155594977243587452878319560628242069520839974457345,
  3448164658739854662753715032651046163324459491512877061, 397497020237345658555565174780243351397247705689132306444, 395294092882870121365199984598794590314693638959118225451, 3256601254607680139049144342970379946981235082668605444,
  3166813993064216462199002399983347485030192279219142692, 394623599868123985712004034527611591901491012474834780194, 395288075971929882184782180425109391291952745152329945129, 1245159934552328699590804197292631375390710146504392767,
  392995386108889223766589332532532056260695666262180823058, 393282720344423371482692015556170896951026987223020212230, 8002135159746719231767185264643
]

private theorem localCoverage810 :
    indexedCliqueCoverage localPlan810 localIndex810 4434154280455 35184090871807 localTags810 = true := by decide +kernel

theorem localCovered810 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154280455 x) (upper : packedSubset x 35184090871807)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan810 localIndex810 localIndexSound810
    localCoverage810 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows810 kept (equal rfl ▸ correct) noClique absent

private def localKeys811 : List Nat := []

private def localRows811 : List SemanticReceipt := []

private theorem alignedRows811 :
    localRows811.map SemanticReceipt.core = localKeys811.map (fun c => c % 2^36) := by rfl

private def localPlan811 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group11_sharedEarTable
  accepted := localKeys811.contains
  exactCore := true

private def localIndex811 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound811 : checkSeedIndex localPlan811 localIndex811 = true :=
  index_of_summary_map localPlan811 (by decide +kernel)

private def localTags811 : Array Nat :=
  #[
  373665103884
]

private theorem localCoverage811 :
    indexedCliqueCoverage localPlan811 localIndex811 4434154278407 35184090873855 localTags811 = true := by decide +kernel

theorem localCovered811 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154278407 x) (upper : packedSubset x 35184090873855)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan811 localIndex811 localIndexSound811
    localCoverage811 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows811 kept (equal rfl ▸ correct) noClique absent

private def localKeys812 : List Nat := [4434154406415, 4434154406423, 4434154406431, 4434154406439, 4434154406447, 4434154406455, 4502873883151]

private def localRows812 : List SemanticReceipt := [(ofCompact SevenBitmap.row568 SevenBitmap.bank568 SevenBitmap.checked568), (ofCompact SevenBitmap.row569 SevenBitmap.bank569 SevenBitmap.checked569), (ofCompact SevenBitmap.row570 SevenBitmap.bank570 SevenBitmap.checked570), (ofCompact SevenBitmap.row571 SevenBitmap.bank571 SevenBitmap.checked571), (ofCompact SevenBitmap.row572 SevenBitmap.bank572 SevenBitmap.checked572), (ofCompact SevenBitmap.row573 SevenBitmap.bank573 SevenBitmap.checked573), (ofCompact SevenBitmap.row568 SevenBitmap.bank568 SevenBitmap.checked568)]

private theorem alignedRows812 :
    localRows812.map SemanticReceipt.core = localKeys812.map (fun c => c % 2^36) := by rfl

private def localPlan812 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch1[47]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide),
  batch2[6]'(by decide), batch2[10]'(by decide), batch2[18]'(by decide), batch2[22]'(by decide), batch2[27]'(by decide), batch5[32]'(by decide),
  batch7[44]'(by decide), batch7[61]'(by decide), batch8[7]'(by decide), batch9[17]'(by decide), batch9[28]'(by decide), batch9[38]'(by decide),
  batch10[6]'(by decide), batch10[7]'(by decide), batch10[8]'(by decide), batch10[24]'(by decide), batch10[42]'(by decide), batch10[43]'(by decide),
  batch11[10]'(by decide), batch12[15]'(by decide), batch12[16]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide), batch14[41]'(by decide),
  batch14[49]'(by decide), batch15[17]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide),
  batch17[9]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch18[1]'(by decide), batch18[12]'(by decide), batch18[14]'(by decide),
  batch18[22]'(by decide), batch18[36]'(by decide), batch18[49]'(by decide), batch18[52]'(by decide), batch18[62]'(by decide), batch18[63]'(by decide),
  batch25[58]'(by decide), batch29[22]'(by decide), batch29[54]'(by decide), batch30[11]'(by decide), batch30[15]'(by decide), batch30[16]'(by decide),
  batch30[23]'(by decide), batch30[24]'(by decide), batch30[25]'(by decide), batch32[9]'(by decide), batch32[10]'(by decide), batch32[11]'(by decide),
  batch32[51]'(by decide), batch32[60]'(by decide), batch32[61]'(by decide), batch33[3]'(by decide), batch33[4]'(by decide), batch33[29]'(by decide),
  batch36[26]'(by decide), batch36[33]'(by decide), batch39[16]'(by decide), batch39[35]'(by decide), batch42[22]'(by decide), batch42[32]'(by decide),
  batch48[9]'(by decide), batch48[10]'(by decide), batch48[13]'(by decide), batch49[32]'(by decide), batch53[49]'(by decide), batch53[51]'(by decide),
  batch53[53]'(by decide), batch53[55]'(by decide), batch55[16]'(by decide), batch55[38]'(by decide), batch55[45]'(by decide), batch56[43]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys812.contains
  exactCore := true

private def localIndex812 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433078796815, 3, [5, 7, 8, 9], 23⟩, ⟨4434152677903, 3, [2, 3, 4, 5], 35⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩,
  ⟨4434168955431, 3, [4, 5, 8, 9], 23⟩, ⟨4434169053711, 3, [4, 5, 8, 9], 23⟩, ⟨4434169053719, 3, [4, 5, 8, 9], 23⟩, ⟨4434185732623, 3, [3, 4, 5, 9], 27⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441668469263, 3, [3, 4, 7, 9], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4571056325143, 2, [3, 4, 7, 8, 9], 20⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩,
  ⟨4707958407719, 2, [3, 4, 7, 8, 9], 19⟩, ⟨5533127033359, 3, [5, 8, 9], 23⟩, ⟨22025801351703, 3, [7, 8, 9], 23⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨22026338222607, 3, [3, 4, 7, 9], 19⟩, ⟨22025264480807, 3, [7, 8, 9], 23⟩,
  ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩, ⟨4433078805007, 3, [4, 5, 7, 8], 45⟩, ⟨4434153062927, 3, [3, 4, 5, 7], 33⟩, ⟨4434154381839, 3, [3, 4, 7, 8], 31⟩, ⟨4433080795687, 3, [5, 6, 7, 8], 35⟩, ⟨4434154635799, 3, [5, 6, 7, 8], 37⟩,
  ⟨4433081057831, 3, [3, 5, 7, 8], 29⟩, ⟨4434154897935, 3, [3, 5, 7, 8], 21⟩, ⟨4434154897943, 3, [3, 5, 7, 8], 29⟩, ⟨4433097409063, 3, [4, 5, 8, 9], 27⟩, ⟨4433634673167, 3, [3, 4, 5, 8], 31⟩, ⟨4433097802279, 3, [5, 6, 7, 8], 39⟩,
  ⟨4433649123855, 3, [3, 5, 6, 7], 31⟩, ⟨4433112515111, 3, [3, 5, 7, 8], 35⟩, ⟨4433112613391, 3, [3, 5, 7, 8], 35⟩, ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩, ⟨4434187928087, 3, [3, 6, 7, 8], 35⟩, ⟨4433665638927, 3, [3, 6, 7, 8], 31⟩,
  ⟨4437910635023, 3, [2, 5, 7, 8], 43⟩, ⟨4437912470031, 3, [3, 5, 7, 8], 39⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4442224083471, 2, [1, 3, 4, 6, 8], 24⟩, ⟨4450258665999, 3, [2, 5, 7, 8], 35⟩, ⟨4450260501007, 3, [2, 3, 7, 8], 27⟩,
  ⟨4433081057839, 3, [3, 5, 7, 8], 33⟩, ⟨4433617928759, 3, [3, 5, 7, 8], 33⟩, ⟨4434154897951, 3, [3, 5, 7, 8], 33⟩, ⟨4433097933319, 3, [0, 3, 5, 8], 35⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨4433634279959, 3, [4, 5, 8, 9], 27⟩, ⟨4708493705743, 3, [5, 7, 8, 9], 25⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4437912338967, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound812 : checkSeedIndex localPlan812 localIndex812 = true :=
  index_of_summary_map localPlan812 (by decide +kernel)

private def localTags812 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 396820632804519298234691651274875399738978746910334124065, 394432062770575263476711318348424697486820497214522459206, 395389888559576931237933013009206824999758914949838606399,
  484916105259837250263843329941219646565165411400749084, 3543948553069548463693038366298161444731910337900707853, 399699991278733308298379502536205158104030625201687822374, 2969248110029164492490301560189418023205030098945708033,
  393474235519425230287165222054508051212379274363208269856, 2394559359065967566777465789180173289042475423108759576, 4118641688536249953008549040915959535464155373025296410, 395198322232396876499962232822128762785780221962055778348,
  397778426440819457276377811100715198931816466115016003611, 478910794117711635118924633248300684452252365279596544, 3543948553069548463693038366298161444731910337900707853, 399795823403286066583547244814568241784234474938621689894,
  72129124932830868993355262450103126370704477726357852166, 398742273708581200948011906670360357353854426494614045776, 3262590579796509377383721806205770454697537353459109914, 3160818821779622307883596290447852895391852273224450084,
  2394559451437049698413201838575831253994268499061768226, 395868746649784597633219963448444767881113157892527030298, 2969248110027757063384225101096926264683773967680213063, 394815246578250908997017681807645172035451084318852579360,
  1819864762099035154895903393347128860440308829961064462, 3831295851576018959288342646390428755272122105245270040, 392612193624574862594253914849405857945868460603103445033, 3256601254607680139049144347969363825446594341855301668,
  393953197375580124480269157956239855385349891550265016356, 3448164658739854662753715032651046163324459491512877061, 393086719754507236208960080780904532093009177937699012645, 2490341884220500934930929136040669591833785966238240845,
  393570032568206292044983252071740870292041621174115893279, 1163300912193145016332
]

private theorem localCoverage812 :
    indexedCliqueCoverage localPlan812 localIndex812 4434154406407 35184090997311 localTags812 = true := by decide +kernel

theorem localCovered812 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154406407 x) (upper : packedSubset x 35184090997311)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan812 localIndex812 localIndexSound812
    localCoverage812 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows812 kept (equal rfl ▸ correct) noClique absent

private def localKeys813 : List Nat := []

private def localRows813 : List SemanticReceipt := []

private theorem alignedRows813 :
    localRows813.map SemanticReceipt.core = localKeys813.map (fun c => c % 2^36) := by rfl

private def localPlan813 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch7[61]'(by decide), batch8[49]'(by decide),
  batch8[55]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[32]'(by decide), batch9[38]'(by decide),
  batch10[1]'(by decide), batch10[2]'(by decide), batch10[42]'(by decide), batch10[43]'(by decide), batch11[10]'(by decide), batch12[5]'(by decide),
  batch12[15]'(by decide), batch12[50]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide),
  batch16[52]'(by decide), batch17[2]'(by decide), batch17[9]'(by decide), batch17[55]'(by decide), batch17[57]'(by decide), batch29[32]'(by decide),
  batch29[61]'(by decide), batch31[49]'(by decide), batch33[1]'(by decide), batch33[3]'(by decide), batch36[19]'(by decide), batch47[52]'(by decide),
  batch48[12]'(by decide), batch54[60]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys813.contains
  exactCore := true

private def localIndex813 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩,
  ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433080533799, 3, [3, 7, 8, 9], 25⟩, ⟨4433095213863, 3, [3, 4, 5, 8], 39⟩, ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4433078960943, 3, [3, 5, 7, 8], 37⟩,
  ⟨4433081058087, 3, [3, 5, 7, 8], 37⟩, ⟨4434152801039, 3, [3, 5, 7, 8], 35⟩
]

private theorem localIndexSound813 : checkSeedIndex localPlan813 localIndex813 = true :=
  index_of_summary_map localPlan813 (by decide +kernel)

private def localTags813 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395294103204013209409945593319093503071463492217462718497, 3065036388862362857052744223633632370134438258825302052, 393570044258814438980834302260481964276327355220022657057,
  3160818821779622307883271846162057882137283576417751069, 395102512031773635334192080765287543462928658077535436834, 3065036388862362857052744223633632370134420636574093320, 395581434426224672613000036363040303254224629067180802081,
  3262574503033186797161748580792619577464507412184502289, 1251146336669592688207622466258698009265392081286332452, 392420640359497384877685306046272548949234833198127710226, 1245160025918473611106013888828072713073532638305062937,
  392324847696180168176814563727596992894994504755530891282, 92166015302615630897715553254533194630538959589399
]

private theorem localCoverage813 :
    indexedCliqueCoverage localPlan813 localIndex813 4434154406663 35184090997567 localTags813 = true := by decide +kernel

theorem localCovered813 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154406663 x) (upper : packedSubset x 35184090997567)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan813 localIndex813 localIndexSound813
    localCoverage813 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows813 kept (equal rfl ▸ correct) noClique absent

private def localKeys814 : List Nat := []

private def localRows814 : List SemanticReceipt := []

private theorem alignedRows814 :
    localRows814.map SemanticReceipt.core = localKeys814.map (fun c => c % 2^36) := by rfl

private def localPlan814 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide),
  batch1[31]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch7[61]'(by decide), batch8[50]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide),
  batch9[32]'(by decide), batch9[38]'(by decide), batch10[42]'(by decide), batch10[43]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide),
  batch11[10]'(by decide), batch12[15]'(by decide), batch12[49]'(by decide), batch12[50]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide),
  batch14[49]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide), batch20[15]'(by decide), batch20[16]'(by decide),
  batch20[53]'(by decide), batch22[53]'(by decide), batch24[50]'(by decide), batch28[0]'(by decide), batch28[6]'(by decide), batch28[28]'(by decide),
  batch29[14]'(by decide), batch29[15]'(by decide), batch29[32]'(by decide), batch29[40]'(by decide), batch29[57]'(by decide), batch31[36]'(by decide),
  batch33[1]'(by decide), batch33[3]'(by decide), batch33[4]'(by decide), batch35[55]'(by decide), batch47[53]'(by decide), batch48[18]'(by decide),
  batch51[53]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys814.contains
  exactCore := true

private def localIndex814 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4433615405727, 3, [3, 5, 8, 9], 27⟩, ⟨4433615405743, 3, [3, 5, 8, 9], 27⟩,
  ⟨4433615569559, 3, [3, 4, 5, 7], 33⟩, ⟨4433617502871, 3, [0, 3, 8, 9], 25⟩, ⟨4433632084631, 3, [3, 4, 5, 8], 39⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178343, 3, [3, 7, 8, 9], 23⟩, ⟨4434152276623, 3, [3, 7, 8, 9], 25⟩,
  ⟨4434152407703, 3, [3, 4, 5, 7], 39⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4433080500903, 3, [0, 3, 8, 9], 29⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩,
  ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩, ⟨4434187928087, 3, [3, 6, 7, 8], 35⟩, ⟨4437910373047, 3, [3, 5, 7, 8], 39⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩, ⟨4434154898071, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437373403815, 3, [3, 5, 7, 8], 41⟩
]

private theorem localIndexSound814 : checkSeedIndex localPlan814 localIndex814 = true :=
  index_of_summary_map localPlan814 (by decide +kernel)

private def localTags814 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 397018141688211361014207786198547886329635018432783122464, 2969248110027757063383897408405693855173759471734493231, 397113913890483353996951583745458207444656183925475967008,
  3065036388862362857052744223633632371289048720669478950, 393474288133261165046382177003510821537015043892596310049, 2969248110027757063383897408405693854016615705037377588, 392995323354993649195559612149077567979468515533924663328,
  392995323354949047705162228439250241807264479223063318554, 392420628759030228539457364782247286659046815613220814882, 395671245072128860096135083938383523803176783226629914637, 484892720118597931636330411778579946792093973691699208,
  395575464100824742042487687249186629479200612031493439501, 6040189055757445043185338464419359696756673105808003072, 3065036388862362857052744223633632370145961114645823491, 396826622129039102416094922596871703664933521836596133921,
  3065036388862362857052744223633632370134438293185564724, 393570067643063646109284407285356510744990471127295983649, 2490341791983227017628437837893517658774004130194133036, 393091101312619661950738380892162029190394258882111209503,
  393091098389616387267799573648541812920521726744038346759, 392516472573968126648591487548871715941852058889924775943, 3448164658739854662753715032651046163324459491512881153, 396060305668586714578203824472165296765987942954212790290,
  3448164658739854662753715032651046163324459491512877061, 393761562357265580545462580536070787359072348376861249546, 78
]

private theorem localCoverage814 :
    indexedCliqueCoverage localPlan814 localIndex814 4434154406535 35184090997695 localTags814 = true := by decide +kernel

theorem localCovered814 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154406535 x) (upper : packedSubset x 35184090997695)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan814 localIndex814 localIndexSound814
    localCoverage814 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows814 kept (equal rfl ▸ correct) noClique absent

private def localKeys815 : List Nat := []

private def localRows815 : List SemanticReceipt := []

private theorem alignedRows815 :
    localRows815.map SemanticReceipt.core = localKeys815.map (fun c => c % 2^36) := by rfl

private def localPlan815 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide),
  batch1[31]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[55]'(by decide),
  batch3[56]'(by decide), batch5[29]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch7[61]'(by decide), batch8[48]'(by decide),
  batch8[49]'(by decide), batch8[50]'(by decide), batch8[62]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[31]'(by decide),
  batch9[32]'(by decide), batch10[0]'(by decide), batch10[1]'(by decide), batch10[24]'(by decide), batch10[42]'(by decide), batch10[43]'(by decide),
  batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide), batch12[16]'(by decide), batch12[49]'(by decide),
  batch12[50]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide), batch15[17]'(by decide), batch15[22]'(by decide),
  batch15[60]'(by decide), batch16[52]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[55]'(by decide), batch17[57]'(by decide),
  batch18[1]'(by decide), batch20[9]'(by decide), batch22[53]'(by decide), batch28[0]'(by decide), batch28[26]'(by decide), batch28[28]'(by decide),
  batch28[52]'(by decide), batch29[32]'(by decide), batch29[39]'(by decide), batch29[40]'(by decide), batch30[2]'(by decide), batch31[53]'(by decide),
  batch33[0]'(by decide), batch33[1]'(by decide), batch33[3]'(by decide), batch33[4]'(by decide), batch35[55]'(by decide), batch35[56]'(by decide),
  batch36[16]'(by decide), batch36[19]'(by decide), batch36[33]'(by decide), batch42[32]'(by decide), batch43[60]'(by decide), batch47[53]'(by decide),
  batch47[54]'(by decide), batch48[12]'(by decide), batch48[16]'(by decide), batch48[17]'(by decide), batch55[45]'(by decide)
]
  ears := group11_sharedEarTable
  accepted := localKeys815.contains
  exactCore := true

private def localIndex815 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩,
  ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434185732623, 3, [3, 4, 5, 9], 27⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441668469263, 3, [3, 4, 7, 9], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩,
  ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433617502871, 3, [0, 3, 8, 9], 25⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276567, 3, [3, 7, 8, 9], 25⟩, ⟨4434152276623, 3, [3, 7, 8, 9], 25⟩,
  ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4434152800855, 3, [3, 5, 7, 8], 35⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4434154373711, 3, [3, 7, 8, 9], 21⟩, ⟨4433095311951, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩, ⟨4434187928087, 3, [3, 6, 7, 8], 35⟩, ⟨4437910373047, 3, [3, 5, 7, 8], 39⟩, ⟨4437910372951, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437373403751, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4437912470031, 3, [3, 5, 7, 8], 39⟩, ⟨4450260501007, 3, [2, 3, 7, 8], 27⟩, ⟨4502334882383, 3, [1, 3, 5, 8], 24⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433079059055, 3, [3, 5, 7, 8], 37⟩, ⟨4433081058087, 3, [3, 5, 7, 8], 37⟩, ⟨4434154897999, 3, [3, 5, 7, 8], 33⟩, ⟨4433081156199, 3, [3, 5, 7, 8], 37⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound815 : checkSeedIndex localPlan815 localIndex815 = true :=
  index_of_summary_map localPlan815 (by decide +kernel)

private def localTags815 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 395006758829134443629484273279430898988762667051640684575, 2490341791983227017628437837893593457582562183531270204, 393857385711961088229038945033633025082335298628064641055,
  2969248110027757063383897408405769523715979559310397503, 398071726526683927002115408945519152622798682065140252704, 2490341791983227017628437837893517659908066815658954767, 398933834189041093447734783991561764252547900569129320479,
  3160818821779622329172014282001208750595562507786780706, 395581497271129601291189605036743116508250329144354930722, 2969248110027757063383897408405770316928508080923807773, 398071744064725876058441709686001419416004441571923656736,
  2969248110027757063383897408405693855173196427293102105, 398359069440596281163057599013109836129682773788126674976, 1819864762097640316148803026286216837377735835690471439, 396251928993460898540585947184999067272317540281404162072,
  1819864762097626385902040712367330241922758491204751426, 396060364127648677661874872581577157093599249008030187544, 2298771080231360433262376271797425918811953832277250084, 395773016830168038404039669365946338020203037960424783897,
  1819864762097626364566892682889492051891099893217890335, 3262605195013590414046780214143309472105391461374689304, 3256601254607680139049469183399405364751401894878380068, 395102541262586921305367095862501178775134297393202724900,
  2490341791983227017628437837893519006522354559949082650, 393857385711938787483840414410444341257097679728745119775, 1245219856140357006088092653017531400189600275876483133, 393186907129451614608602416207750528852723458286342570002,
  1245160026186087657910808897509461018416145318564925484, 392324917848258760060154637504468963276579448240292954130, 1724076574585968699278399779582724424205494198349533226, 396347645659003795094369848771352060063346615098719862803,
  1245159934552334824466042215641581298812116474515165223, 393091170003196616482042565629098616017237876769182384146, 3065036388863758035926440154723120542408877914401673223, 395677189090053301764730091397426952505717326885513461793,
  2490341791983227017628437842840517634754314975733157893, 395006719368523333459317774847525484135242069186743107615, 5625290284449040242295062073406
]

private theorem localCoverage815 :
    indexedCliqueCoverage localPlan815 localIndex815 4434154406471 35184090997759 localTags815 = true := by decide +kernel

theorem localCovered815 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154406471 x) (upper : packedSubset x 35184090997759)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan815 localIndex815 localIndexSound815
    localCoverage815 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows815 kept (equal rfl ▸ correct) noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def group12_sharedEarTable : Array Nat := #[
  15446009154, 15443060034, 15476483394, 15441831234, 15439587234, 15443056194, 15446009153, 15443060033, 15476483393,
  15441831233, 15443056193, 15693355074, 15693355073, 9757566817, 9757555297, 15389468513, 15389456993, 15695701314,
  15439587233, 15194350914, 15194350913, 10899383617, 14049323154, 14049507474, 14049376914, 14049388434, 14051604114,
  14051419794, 15693334674, 14103831954, 14100882834, 11151041857, 11148092737, 11181516097, 11146863937, 11144619937,
  11148088897, 14300981394, 14301165714, 14623982994, 14671168914, 14584096914, 14052534114, 14052522594, 15389468514,
  15389456994, 14052534113, 14052522593, 11094501217, 11094489697, 14938359954, 14049323393, 9754356097
]

private def localKeys816 : List Nat := []

private def localRows816 : List SemanticReceipt := []

private theorem alignedRows816 :
    localRows816.map SemanticReceipt.core = localKeys816.map (fun c => c % 2^36) := by rfl

private def localPlan816 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch9[9]'(by decide), batch9[13]'(by decide), batch9[25]'(by decide), batch9[38]'(by decide), batch10[42]'(by decide), batch10[43]'(by decide),
  batch12[16]'(by decide), batch17[51]'(by decide), batch28[0]'(by decide), batch28[20]'(by decide), batch28[23]'(by decide), batch28[41]'(by decide),
  batch28[43]'(by decide), batch28[45]'(by decide), batch28[52]'(by decide), batch28[59]'(by decide), batch28[63]'(by decide), batch29[11]'(by decide),
  batch29[34]'(by decide), batch30[0]'(by decide), batch30[1]'(by decide), batch30[15]'(by decide), batch31[39]'(by decide), batch31[40]'(by decide),
  batch31[52]'(by decide), batch32[34]'(by decide), batch32[42]'(by decide), batch33[3]'(by decide), batch36[23]'(by decide), batch36[33]'(by decide),
  batch39[2]'(by decide), batch42[3]'(by decide), batch47[28]'(by decide), batch47[29]'(by decide), batch47[58]'(by decide), batch47[59]'(by decide),
  batch47[60]'(by decide), batch56[33]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys816.contains
  exactCore := true

private def localIndex816 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4433078448655, 3, [3, 4, 6, 7], 35⟩, ⟨4433078538831, 3, [3, 4, 5, 8], 27⟩,
  ⟨4434152280719, 3, [3, 4, 5, 8], 35⟩, ⟨4433078539023, 3, [3, 4, 5, 8], 35⟩, ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4434152288783, 3, [3, 4, 6, 7], 43⟩, ⟨4433078571535, 3, [3, 7, 8, 9], 27⟩, ⟨4433078702607, 3, [3, 4, 7, 8], 41⟩,
  ⟨4433078964775, 3, [3, 5, 7, 8], 33⟩, ⟨4434154279447, 3, [3, 6, 7, 8], 39⟩, ⟨4434154279463, 3, [3, 6, 7, 8], 29⟩, ⟨4433080795687, 3, [5, 6, 7, 8], 35⟩, ⟨4433632055887, 3, [3, 5, 6, 8], 35⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩,
  ⟨4433095217671, 3, [3, 4, 6, 8], 39⟩, ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩, ⟨4433111994895, 3, [3, 6, 7, 8], 39⟩, ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩, ⟨4437910376975, 3, [3, 5, 6, 7], 27⟩, ⟨4437912470031, 3, [3, 5, 7, 8], 39⟩,
  ⟨4441668375055, 3, [3, 4, 6, 7], 33⟩, ⟨4450258309647, 3, [3, 4, 7, 8], 29⟩, ⟨4433078440559, 3, [3, 4, 5, 8], 39⟩, ⟨4433078440751, 3, [3, 4, 5, 8], 39⟩, ⟨4433080537647, 3, [3, 6, 7, 8], 35⟩, ⟨4433080537703, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434154279591, 3, [3, 6, 7, 8], 35⟩, ⟨4434154377775, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound816 : checkSeedIndex localPlan816 localIndex816 = true :=
  index_of_summary_map localPlan816 (by decide +kernel)

private def localTags816 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 1819864762097626364566892682878611092326113990537842708, 395198319309549710776353017263078088716732852862390435864, 6040215271509963158782332945583429666109936149530546204,
  392707997888203101833083337929141388321345677414264733699, 394138704316035152558556549957371788054657968754570760219, 395868758248757576182367246931212507240605015746261024831, 389138055977753221675293114130296373573672521549676549,
  383128269899792551268479978404188984193273575399817221, 2490341791983227017628437837893517659910318713987792901, 395389850560467452975538956695918499299191038295779835935, 389138056000053626591456816333368628471713451287445509,
  478910702594044550103316379658166050388274009986629637, 7189606018225216636792769082982913701268172116599832622, 71
]

private theorem localCoverage816 :
    indexedCliqueCoverage localPlan816 localIndex816 4434154410503 35184091001855 localTags816 = true := by decide +kernel

theorem localCovered816 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154410503 x) (upper : packedSubset x 35184091001855)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan816 localIndex816 localIndexSound816
    localCoverage816 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows816 kept (equal rfl ▸ correct) noClique absent

private def localKeys817 : List Nat := []

private def localRows817 : List SemanticReceipt := []

private theorem alignedRows817 :
    localRows817.map SemanticReceipt.core = localKeys817.map (fun c => c % 2^36) := by rfl

private def localPlan817 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[20]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch3[52]'(by decide), batch3[59]'(by decide), batch5[32]'(by decide),
  batch5[63]'(by decide), batch6[20]'(by decide), batch6[21]'(by decide), batch7[61]'(by decide), batch8[3]'(by decide), batch8[50]'(by decide),
  batch12[16]'(by decide), batch12[51]'(by decide), batch16[22]'(by decide), batch20[9]'(by decide), batch21[8]'(by decide), batch24[51]'(by decide),
  batch28[34]'(by decide), batch28[35]'(by decide), batch28[37]'(by decide), batch28[52]'(by decide), batch28[59]'(by decide), batch29[11]'(by decide),
  batch29[14]'(by decide), batch29[18]'(by decide), batch30[0]'(by decide), batch30[6]'(by decide), batch30[7]'(by decide), batch30[16]'(by decide),
  batch32[42]'(by decide), batch32[47]'(by decide), batch33[4]'(by decide), batch36[33]'(by decide), batch39[2]'(by decide), batch39[7]'(by decide),
  batch43[59]'(by decide), batch44[18]'(by decide), batch44[37]'(by decide), batch47[28]'(by decide), batch47[29]'(by decide), batch47[61]'(by decide),
  batch47[63]'(by decide), batch48[0]'(by decide), batch48[1]'(by decide), batch56[60]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys817.contains
  exactCore := true

private def localIndex817 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩,
  ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4450795276815, 3, [4, 5, 7, 8], 27⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615833623, 3, [3, 5, 7, 8], 33⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩,
  ⟨4434152278607, 3, [3, 4, 5, 8], 35⟩, ⟨4434152278671, 3, [3, 4, 5, 8], 35⟩, ⟨4434152278799, 3, [3, 4, 5, 8], 35⟩, ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4434152288783, 3, [3, 4, 6, 7], 43⟩, ⟨4433078702607, 3, [3, 4, 7, 8], 41⟩,
  ⟨4434152407703, 3, [3, 4, 5, 7], 39⟩, ⟨4433078798863, 3, [4, 5, 7, 8], 41⟩, ⟨4434154279447, 3, [3, 6, 7, 8], 39⟩, ⟨4434154375703, 3, [3, 6, 7, 8], 29⟩, ⟨4434154375719, 3, [3, 6, 7, 8], 35⟩, ⟨4434154635799, 3, [5, 6, 7, 8], 37⟩,
  ⟨4433111994895, 3, [3, 6, 7, 8], 39⟩, ⟨4433112091151, 3, [3, 6, 7, 8], 39⟩, ⟨4434187928087, 3, [3, 6, 7, 8], 35⟩, ⟨4437912470031, 3, [3, 5, 7, 8], 39⟩, ⟨4441668375055, 3, [3, 4, 6, 7], 33⟩, ⟨4441668471311, 3, [3, 4, 7, 8], 41⟩,
  ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4433615309495, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309431, 3, [3, 4, 5, 8], 39⟩, ⟨4433078440559, 3, [3, 4, 5, 8], 39⟩, ⟨4433078440751, 3, [3, 4, 5, 8], 39⟩, ⟨4434154277415, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434154375711, 3, [3, 6, 7, 8], 39⟩, ⟨4434154375767, 3, [3, 6, 7, 8], 35⟩, ⟨4434154375959, 3, [3, 6, 7, 8], 35⟩, ⟨4433617382023, 3, [0, 3, 4, 8], 37⟩
]

private theorem localIndexSound817 : checkSeedIndex localPlan817 localIndex817 = true :=
  index_of_summary_map localPlan817 (by decide +kernel)

private def localTags817 : Array Nat :=
  #[
  1724076483108317318103758171016175092349660825783762956, 478910794496808309994239197677698276342832984644648979, 392318911076484728218476199816492222464010791396853284877, 395006716445297038074514324114372483357053527169530990628,
  389170209815197004703845700689865023499445468297560069, 395000792887369675550535881941433172727875000479226527749, 393857349174308641021924122281166767836740112139454054405, 383128271127739243266378725296362629712483226787057688,
  394138715916078581169357521803977342723850095946665689093, 395000792887369675550535881941365397989358960316605075501, 383128271127739243266378725295153703892868601909805061, 394042934944774463115715317411637774301682840618683727877,
  484951089820064194174604784468678921576123307085336597, 6800558667474765476870941955513734183998950980419518477, 1245159934552326998054354467995478195432941075755892742, 395772959740125143446315008131315523125570628468578910226,
  484951180206384426734322089519582188482757603075690510, 394234496887382699222947805599625886918766015827205361690, 394815209948874091060506774208082610473214013052392312854, 766258003219103214941488570951599198921388081084170244,
  396060333436514313329751269782280885314049756332973883395, 1245159934552326998121854327156430954603837764528635909, 478910702594044550103316934255303779367815967212175378, 7189616248892779447690485187272639951181461924839227438,
  102
]

private theorem localCoverage817 :
    indexedCliqueCoverage localPlan817 localIndex817 4434154408455 35184091003903 localTags817 = true := by decide +kernel

theorem localCovered817 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154408455 x) (upper : packedSubset x 35184091003903)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan817 localIndex817 localIndexSound817
    localCoverage817 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows817 kept (equal rfl ▸ correct) noClique absent

private def localKeys818 : List Nat := []

private def localRows818 : List SemanticReceipt := []

private theorem alignedRows818 :
    localRows818.map SemanticReceipt.core = localKeys818.map (fun c => c % 2^36) := by rfl

private def localPlan818 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[54]'(by decide), batch8[7]'(by decide), batch8[49]'(by decide), batch9[2]'(by decide),
  batch9[9]'(by decide), batch9[11]'(by decide), batch9[32]'(by decide), batch10[1]'(by decide), batch10[15]'(by decide), batch10[24]'(by decide),
  batch10[43]'(by decide), batch12[5]'(by decide), batch12[16]'(by decide), batch12[49]'(by decide), batch15[17]'(by decide), batch16[52]'(by decide),
  batch17[2]'(by decide), batch17[55]'(by decide), batch17[57]'(by decide), batch18[1]'(by decide), batch18[14]'(by decide), batch28[9]'(by decide),
  batch28[28]'(by decide), batch28[52]'(by decide), batch28[55]'(by decide), batch29[40]'(by decide), batch29[45]'(by decide), batch29[62]'(by decide),
  batch29[63]'(by decide), batch30[4]'(by decide), batch31[37]'(by decide), batch31[56]'(by decide), batch32[51]'(by decide), batch36[19]'(by decide),
  batch36[21]'(by decide), batch39[16]'(by decide), batch42[11]'(by decide), batch47[26]'(by decide), batch47[32]'(by decide), batch48[5]'(by decide),
  batch53[43]'(by decide), batch53[52]'(by decide), batch54[60]'(by decide), batch55[45]'(by decide), batch55[56]'(by decide), batch56[31]'(by decide),
  batch56[56]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys818.contains
  exactCore := true

private def localIndex818 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152277519, 3, [3, 7, 8, 9], 21⟩,
  ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩, ⟨4434185732623, 3, [3, 4, 5, 9], 27⟩,
  ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4441668469263, 3, [3, 4, 7, 9], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨4433078437479, 3, [3, 4, 5, 8], 35⟩,
  ⟨4434152276623, 3, [3, 7, 8, 9], 25⟩, ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4433078543887, 3, [3, 4, 7, 8], 39⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4433079059983, 3, [3, 5, 7, 8], 33⟩, ⟨4433617405463, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433080534567, 3, [3, 6, 7, 8], 35⟩, ⟨4434154374679, 3, [3, 6, 7, 8], 39⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095312903, 3, [3, 4, 6, 8], 39⟩, ⟨4433649123855, 3, [3, 5, 6, 7], 31⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩,
  ⟨4437910373903, 3, [3, 5, 7, 8], 43⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4450258404879, 3, [2, 3, 7, 8], 31⟩, ⟨4433078437679, 3, [3, 4, 5, 8], 39⟩, ⟨4433078535791, 3, [3, 4, 5, 8], 39⟩, ⟨4434154538511, 3, [5, 7, 8, 9], 25⟩,
  ⟨4501798012431, 3, [3, 7, 8, 9], 23⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4434152801039, 3, [3, 5, 7, 8], 35⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4433615308463, 3, [3, 4, 5, 8], 39⟩, ⟨4434154276391, 3, [3, 6, 7, 8], 39⟩,
  ⟨4501798011471, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound818 : checkSeedIndex localPlan818 localIndex818 = true :=
  index_of_summary_map localPlan818 (by decide +kernel)

private def localTags818 : Array Nat :=
  #[
  478910794652924053957623827777135734056257413437587468, 3543948553069548463693038366298161444731910337900707853, 394910963151424102264677725814225651508193010093610696742, 394719393901307679481543254012791841739795048227976908844,
  1825874548755400987306179465034469800997557868091805719, 395006780660292852535032775999249760397333417468536356888, 395671199856967950139294012184798408143776810235524223020, 1819864762097626364566894109025355803279751007850135615,
  3262574503010887413092685641404937712690288777483583512, 3256601254607680139049468311872692266747826576294805540, 394048930116638873901686703782987628718004987081043869732, 478910702594044550030625649745603960153470803755798543,
  2969248110027757063383897408405693854016615816706129966, 392899540922165593065810766553824933577938539287825940512, 392899540922120991575413382923226979048732639997603352597, 392324846325956863872226738520918855891446209210925449250,
  478910794697531329154922730014086047985379321263231028, 393659844674742380969539753465248742999677188128763936781, 2969248201216891192381541278358336623144912725580582919, 392899540922120991575413705307541861643331152574656086048,
  670580888425519814399925110455278419288736440313450517, 1819864762097626364566894109016893322542448603627192328, 393372506145424143143250677610159644366360372725289648152, 394240525673851681404081682598537514654801272484392013873,
  3448164749862090979743137475174764784841202612972425234, 484958488338988203867889588833668142715902995763630097, 1724076483106915375973289486934780539502344740079079461, 394623626174371534025405806053339791390680209386955603987,
  3160818821779622329114897828102246105477392279202431010, 394144743240577600502142430131316887739791879245719142434, 383128269899816392088602582707540980711220806239064082, 2490341791983227017628437837893517659915385340877996037,
  392995318879813906566182873623208111918077575491265495071, 392995315956810631883249258755660085880261691463743901702, 392420674064622058858058248336499346570866322524877230086, 2748584852028463648799
]

private theorem localCoverage818 :
    indexedCliqueCoverage localPlan818 localIndex818 4434154407431 35184091002879 localTags818 = true := by decide +kernel

theorem localCovered818 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154407431 x) (upper : packedSubset x 35184091002879)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan818 localIndex818 localIndexSound818
    localCoverage818 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows818 kept (equal rfl ▸ correct) noClique absent

private def localKeys819 : List Nat := []

private def localRows819 : List SemanticReceipt := []

private theorem alignedRows819 :
    localRows819.map SemanticReceipt.core = localKeys819.map (fun c => c % 2^36) := by rfl

private def localPlan819 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[20]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch3[52]'(by decide), batch3[59]'(by decide), batch8[3]'(by decide),
  batch12[16]'(by decide), batch16[22]'(by decide), batch24[51]'(by decide), batch28[34]'(by decide), batch28[35]'(by decide), batch28[37]'(by decide),
  batch28[52]'(by decide), batch28[55]'(by decide), batch29[18]'(by decide), batch29[63]'(by decide), batch30[4]'(by decide), batch32[47]'(by decide),
  batch36[21]'(by decide), batch39[7]'(by decide), batch43[59]'(by decide), batch47[26]'(by decide), batch47[32]'(by decide), batch47[61]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys819.contains
  exactCore := true

private def localIndex819 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩,
  ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4450795276815, 3, [4, 5, 7, 8], 27⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩, ⟨4434152278607, 3, [3, 4, 5, 8], 35⟩, ⟨4434152278671, 3, [3, 4, 5, 8], 35⟩, ⟨4434152278799, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4433078543887, 3, [3, 4, 7, 8], 39⟩, ⟨4433078798863, 3, [4, 5, 7, 8], 41⟩, ⟨4433080534567, 3, [3, 6, 7, 8], 35⟩, ⟨4434154374679, 3, [3, 6, 7, 8], 39⟩, ⟨4433112091151, 3, [3, 6, 7, 8], 39⟩,
  ⟨4437910373903, 3, [3, 5, 7, 8], 43⟩, ⟨4441668471311, 3, [3, 4, 7, 8], 41⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4433078437679, 3, [3, 4, 5, 8], 39⟩, ⟨4433078535791, 3, [3, 4, 5, 8], 39⟩, ⟨4434154277415, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound819 : checkSeedIndex localPlan819 localIndex819 = true :=
  index_of_summary_map localPlan819 (by decide +kernel)

private def localTags819 : Array Nat :=
  #[
  478910794229202749255836648380224356009182477691518988, 392318911076484728218476199816492222464010791396853284877, 394527811588531139609098695001489333724324213122029522964, 1245159934552323595204723774318169423544214512919904261,
  394521888030849085282298898495448700628378798501196009483, 383128271127730395924837354782209420396887369742290960, 394336264260649369824295071122220165682795458419881803781, 389133671805962013151717193183600652186822872770019333,
  4405931987586821124263502465160909137033480435709837317, 393851361401855189136212406036585758679454686828202823703, 639956615245
]

private theorem localCoverage819 :
    indexedCliqueCoverage localPlan819 localIndex819 4434154409479 35184091004927 localTags819 = true := by decide +kernel

theorem localCovered819 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154409479 x) (upper : packedSubset x 35184091004927)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan819 localIndex819 localIndexSound819
    localCoverage819 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows819 kept (equal rfl ▸ correct) noClique absent

private def localKeys820 : List Nat := []

private def localRows820 : List SemanticReceipt := []

private theorem alignedRows820 :
    localRows820.map SemanticReceipt.core = localKeys820.map (fun c => c % 2^36) := by rfl

private def localPlan820 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group12_sharedEarTable
  accepted := localKeys820.contains
  exactCore := true

private def localIndex820 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound820 : checkSeedIndex localPlan820 localIndex820 = true :=
  index_of_summary_map localPlan820 (by decide +kernel)

private def localTags820 : Array Nat :=
  #[
  511104057361
]

private theorem localCoverage820 :
    indexedCliqueCoverage localPlan820 localIndex820 4434154340871 35184091070463 localTags820 = true := by decide +kernel

theorem localCovered820 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154340871 x) (upper : packedSubset x 35184091070463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan820 localIndex820 localIndexSound820
    localCoverage820 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows820 kept (equal rfl ▸ correct) noClique absent

private def localKeys821 : List Nat := [4434162631191, 4434162631207, 4434162631223, 4434179408407, 4434179408423, 4434179408439]

private def localRows821 : List SemanticReceipt := [(ofCompact SevenBitmap.row637 SevenBitmap.bank637 SevenBitmap.checked637), (ofCompact SevenBitmap.row639 SevenBitmap.bank639 SevenBitmap.checked639), (ofCompact SevenBitmap.row641 SevenBitmap.bank641 SevenBitmap.checked641), (ofCompact SevenBitmap.row710 SevenBitmap.bank710 SevenBitmap.checked710), (ofCompact SevenBitmap.row712 SevenBitmap.bank712 SevenBitmap.checked712), (ofCompact SevenBitmap.row713 SevenBitmap.bank713 SevenBitmap.checked713)]

private theorem alignedRows821 :
    localRows821.map SemanticReceipt.core = localKeys821.map (fun c => c % 2^36) := by rfl

private def localPlan821 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[62]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[53]'(by decide), batch1[55]'(by decide), batch1[62]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide),
  batch2[10]'(by decide), batch2[21]'(by decide), batch2[22]'(by decide), batch2[27]'(by decide), batch2[37]'(by decide), batch5[32]'(by decide),
  batch5[34]'(by decide), batch7[32]'(by decide), batch8[25]'(by decide), batch9[38]'(by decide), batch9[40]'(by decide), batch10[11]'(by decide),
  batch10[28]'(by decide), batch10[31]'(by decide), batch10[46]'(by decide), batch10[49]'(by decide), batch11[31]'(by decide), batch12[23]'(by decide),
  batch13[9]'(by decide), batch13[21]'(by decide), batch13[29]'(by decide), batch13[61]'(by decide), batch13[63]'(by decide), batch14[49]'(by decide),
  batch15[21]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide), batch18[21]'(by decide), batch18[22]'(by decide),
  batch19[10]'(by decide), batch22[56]'(by decide), batch22[57]'(by decide), batch22[62]'(by decide), batch26[23]'(by decide), batch26[54]'(by decide),
  batch27[31]'(by decide), batch30[12]'(by decide), batch30[28]'(by decide), batch32[11]'(by decide), batch32[25]'(by decide), batch32[27]'(by decide),
  batch33[6]'(by decide), batch33[35]'(by decide), batch33[57]'(by decide), batch44[16]'(by decide), batch53[49]'(by decide), batch53[51]'(by decide),
  batch53[55]'(by decide), batch55[19]'(by decide), batch55[26]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys821.contains
  exactCore := true

private def localIndex821 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩,
  ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433617895959, 3, [5, 7, 8, 9], 19⟩, ⟨4433650926103, 3, [0, 3, 8, 9], 27⟩, ⟨4433684480535, 3, [0, 3, 8, 9], 27⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433081025063, 3, [5, 7, 8, 9], 19⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩,
  ⟨4434185962023, 3, [1, 5, 8, 9], 27⟩, ⟨4433114055207, 3, [0, 3, 8, 9], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4433147609639, 3, [0, 3, 8, 9], 27⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩,
  ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4707956834855, 3, [3, 5, 7, 9], 21⟩, ⟨4707958407719, 2, [3, 4, 7, 8, 9], 19⟩,
  ⟨22025281225255, 2, [1, 4, 7, 8, 9], 14⟩, ⟨4433617633815, 3, [4, 5, 8, 9], 23⟩, ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4433618158103, 3, [5, 6, 7, 8], 37⟩, ⟨4433651450391, 3, [3, 5, 6, 8], 29⟩, ⟨4433667703319, 3, [0, 3, 6, 8], 31⟩,
  ⟨4433685004823, 3, [5, 6, 7, 8], 29⟩, ⟨4433080762919, 3, [4, 5, 8, 9], 23⟩, ⟨4433081287207, 3, [5, 6, 7, 8], 37⟩, ⟨4433097802279, 3, [5, 6, 7, 8], 39⟩, ⟨4434169184791, 3, [0, 4, 5], 30⟩, ⟨4434177835543, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433114579495, 3, [3, 5, 6, 8], 29⟩, ⟨4433130832423, 3, [0, 3, 6, 8], 31⟩, ⟨4433148133927, 3, [5, 6, 7, 8], 29⟩, ⟨22025272836647, 3, [0, 3, 8, 9], 17⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨4434177573399, 3, [2, 4, 5, 8], 42⟩, ⟨4433120870967, 3, [3, 5, 6, 8], 33⟩
]

private theorem localIndexSound821 : checkSeedIndex localPlan821 localIndex821 = true :=
  index_of_summary_map localPlan821 (by decide +kernel)

private def localTags821 : Array Nat :=
  #[
  3160818821779622307883271846162057882137266168646664196, 104790452224053135927049633706777250725692071482887503906, 3065036480274513965999085912017648173566624967882048583, 3065036388863758036071824625257106352323242033099702305,
  3160818821781017146614792633846511983945111741745201185, 3065036388862362878346679273207699887512268569703612450, 396341727947998707966454667828890928119097890934651748385, 2975238896762832970832787343323416026314966743076242502,
  2304810096587372856842911579953284980238540728770297888, 398071735204526901610462558210636183941701039511846912025, 2298771172312545106380925851107988652449506358539718696, 395485670993185509727859542155037880499139889868861734937,
  395868797800691638521367075084442718421827067930220302365, 2394559359065967566777140795218853689326359726497009697, 4118641688536249953008549040915959535464155373025296410, 395677234396425654783630384856986388892897211046635175980,
  395198325156247577777785840001469242131523052194424950814, 395198325155533953931427667764081564319169774129635790876, 395006755906064254821971542495364080529333999980832034844, 3927078284404075429324747538668223777602414632341471257,
  392803749720440598584726586767456538565735707437993558059, 395677186166871626585853880735020013538845106581402423331, 3543948553069548463693038366298161444731928050614931486, 396922372409031836826753558694556125847334027463651426342,
  396437492842561804525314257451958678394986152787992449070, 3448164658739854662753715037576285585241196353248694272, 1724076574719784399766921771186831398086287165212332051, 3735513418747962489246745536482261419576510792636825619,
  393091094096969631063601362795870741423707606882479308840, 392324874003209640133067091393924057384000419143249956864, 392324872541708002802164173190239149072959622454146437158, 392899530691966342182269445467697721528267360696273145862,
  3639730985919905678927973802494165374348989759293100067, 396251950916051324245015213489814032994027417571802218535, 394234530502567089291424133605384362603568447202074300424, 1825899394796161578321520811434448309031700271034863616,
  395677234396425666332144620638204152833800708556800458776, 392899530691966342182269445467697721527113876125748301854, 325870438659672513599711584653347
]

private theorem localCoverage821 :
    indexedCliqueCoverage localPlan821 localIndex821 4434162631175 35184099222071 localTags821 = true := by decide +kernel

theorem localCovered821 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162631175 x) (upper : packedSubset x 35184099222071)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan821 localIndex821 localIndexSound821
    localCoverage821 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows821 kept (equal rfl ▸ correct) noClique absent

private def localKeys822 : List Nat := [4434162631183, 4434162631199, 4434162631215, 4434179408399, 4434179408415]

private def localRows822 : List SemanticReceipt := [(ofCompact SevenBitmap.row636 SevenBitmap.bank636 SevenBitmap.checked636), (ofCompact SevenBitmap.row638 SevenBitmap.bank638 SevenBitmap.checked638), (ofCompact SevenBitmap.row640 SevenBitmap.bank640 SevenBitmap.checked640), (ofCompact SevenBitmap.row709 SevenBitmap.bank709 SevenBitmap.checked709), (ofCompact SevenBitmap.row711 SevenBitmap.bank711 SevenBitmap.checked711)]

private theorem alignedRows822 :
    localRows822.map SemanticReceipt.core = localKeys822.map (fun c => c % 2^36) := by rfl

private def localPlan822 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[62]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide),
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[21]'(by decide), batch2[22]'(by decide), batch2[37]'(by decide),
  batch5[32]'(by decide), batch7[32]'(by decide), batch8[7]'(by decide), batch8[25]'(by decide), batch9[38]'(by decide), batch9[56]'(by decide),
  batch9[62]'(by decide), batch10[10]'(by decide), batch10[28]'(by decide), batch10[31]'(by decide), batch10[32]'(by decide), batch10[49]'(by decide),
  batch10[50]'(by decide), batch11[31]'(by decide), batch12[23]'(by decide), batch12[24]'(by decide), batch13[9]'(by decide), batch13[21]'(by decide),
  batch13[29]'(by decide), batch13[61]'(by decide), batch13[62]'(by decide), batch13[63]'(by decide), batch14[41]'(by decide), batch14[49]'(by decide),
  batch15[22]'(by decide), batch15[23]'(by decide), batch16[42]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide), batch17[9]'(by decide),
  batch17[10]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch17[61]'(by decide), batch18[37]'(by decide), batch18[52]'(by decide),
  batch19[9]'(by decide), batch22[56]'(by decide), batch22[62]'(by decide), batch26[54]'(by decide), batch30[12]'(by decide), batch30[18]'(by decide),
  batch30[27]'(by decide), batch30[28]'(by decide), batch31[6]'(by decide), batch31[14]'(by decide), batch32[10]'(by decide), batch33[21]'(by decide),
  batch33[36]'(by decide), batch34[6]'(by decide), batch36[34]'(by decide), batch36[58]'(by decide), batch44[17]'(by decide), batch53[51]'(by decide),
  batch53[53]'(by decide), batch55[19]'(by decide), batch55[24]'(by decide), batch55[25]'(by decide), batch55[41]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys822.contains
  exactCore := true

private def localIndex822 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩,
  ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433650926103, 3, [0, 3, 8, 9], 27⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433684480535, 3, [0, 3, 8, 9], 27⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433087316495, 3, [5, 7, 8, 9], 19⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4434185962023, 3, [1, 5, 8, 9], 27⟩, ⟨4433114055207, 3, [0, 3, 8, 9], 27⟩, ⟨4433120346639, 3, [2, 3, 8, 9], 27⟩, ⟨4433147609639, 3, [0, 3, 8, 9], 27⟩,
  ⟨4433153901071, 3, [2, 3, 8, 9], 27⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩,
  ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨5533128999439, 3, [1, 3, 8, 9], 31⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩,
  ⟨22025818096143, 2, [2, 4, 7, 8, 9], 14⟩, ⟨4433617633815, 3, [4, 5, 8, 9], 23⟩, ⟨4433618158103, 3, [5, 6, 7, 8], 37⟩, ⟨4433667703319, 3, [0, 3, 6, 8], 31⟩, ⟨4433080762919, 3, [4, 5, 8, 9], 23⟩, ⟨4433081025071, 3, [5, 6, 7, 8], 29⟩,
  ⟨4434155029007, 3, [2, 3, 5, 8], 31⟩, ⟨4433081287207, 3, [5, 6, 7, 8], 37⟩, ⟨4433087054351, 3, [4, 5, 8, 9], 23⟩, ⟨4433087316511, 3, [5, 6, 7, 8], 29⟩, ⟨4433634673167, 3, [3, 4, 5, 8], 31⟩, ⟨4433120870927, 3, [3, 5, 6, 8], 29⟩,
  ⟨4433137123855, 3, [2, 3, 6, 8], 31⟩, ⟨4433154425359, 3, [5, 6, 7, 8], 29⟩, ⟨4437912601103, 2, [2, 3, 5, 7, 8], 25⟩, ⟨4437945893391, 3, [1, 3, 5, 8], 39⟩, ⟨22025803416079, 3, [1, 3, 8, 9], 17⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4434177573399, 3, [2, 4, 5, 8], 42⟩, ⟨4433120870943, 3, [3, 5, 6, 8], 33⟩, ⟨4433120870959, 3, [3, 5, 6, 8], 33⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound822 : checkSeedIndex localPlan822 localIndex822 = true :=
  index_of_summary_map localPlan822 (by decide +kernel)

private def localTags822 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 105743804448823423232031825559274277748194211874971385892, 3160818821781016466044866495114677707997154513707864110, 3160818821779622329161629529790336868338838339817046050,
  3256601254607680160322309650505916906849945080247353378, 3160818821779622307883596607367755953965975611815362596, 105652467812275462431749940076385805194930435335722893346, 3065036480229912135319657744842052380995530513919640656,
  2394559451325547333581167810892072483144324111482880033, 392995408122356224351178783244119054923812634500488167450, 2394559359067374996153548340093006692485092451671543814, 394910977857808025170925908903680688027019395660169281562,
  395389890021903705009718060148525229692326518609766125582, 2969248110027757063383897408405769634408265791675699227, 4501769958324537076477600872235381652551101162167795744, 394815195424979968700687000635886220444433534796436541487,
  2496329655692728879218005554281267929449317781748056095, 2975234512213319147449796703404786870062414002751799327, 2299019627033375792351212121742569537651055189171437600, 3256601254607680139049144342970379948145433419319672857,
  3160818821779622329094129195253155357982638127726198820, 393857420700046236600561959390780802283451534064111321122, 3448164658739854662753715032651046163324459491512877061, 393182500725811361068254815888870695684477497768199716901,
  3256601254607680160311924739873779305990431340215996481, 3256601254607680139049468866480710088298197489422368804, 3448164658739854662754039476932004772313897661339861028, 3256601254607680139049144347923424847218237890707329037,
  105743804447641483736509702532772884679743848715154423844, 3160818821781015785459363307300137505136688893609971721, 397778410364079839127349543668442491920171061771449401378, 397012178670386512847198637587140044338843179958811627588,
  3448164658739854662753715037575076604080786552991911936, 92166216023954756757412515241210434015682264829965
]

private theorem localCoverage822 :
    indexedCliqueCoverage localPlan822 localIndex822 4434162631183 35184099222079 localTags822 = true := by decide +kernel

theorem localCovered822 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162631183 x) (upper : packedSubset x 35184099222079)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan822 localIndex822 localIndexSound822
    localCoverage822 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows822 kept (equal rfl ▸ correct) noClique absent

private def localKeys823 : List Nat := []

private def localRows823 : List SemanticReceipt := []

private theorem alignedRows823 :
    localRows823.map SemanticReceipt.core = localKeys823.map (fun c => c % 2^36) := by rfl

private def localPlan823 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[36]'(by decide), batch1[53]'(by decide), batch2[22]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide),
  batch6[34]'(by decide), batch8[49]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[32]'(by decide),
  batch9[33]'(by decide), batch9[38]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch10[31]'(by decide), batch10[37]'(by decide),
  batch10[49]'(by decide), batch11[31]'(by decide), batch12[5]'(by decide), batch12[23]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide),
  batch13[62]'(by decide), batch13[63]'(by decide), batch14[41]'(by decide), batch14[49]'(by decide), batch15[21]'(by decide), batch15[22]'(by decide),
  batch15[23]'(by decide), batch16[42]'(by decide), batch17[2]'(by decide), batch17[9]'(by decide), batch17[57]'(by decide), batch18[22]'(by decide),
  batch22[57]'(by decide), batch22[59]'(by decide), batch27[31]'(by decide), batch30[18]'(by decide), batch30[20]'(by decide), batch31[14]'(by decide),
  batch31[20]'(by decide), batch31[63]'(by decide), batch32[2]'(by decide), batch33[1]'(by decide), batch33[6]'(by decide), batch33[11]'(by decide),
  batch33[46]'(by decide), batch33[57]'(by decide), batch34[6]'(by decide), batch36[59]'(by decide), batch50[22]'(by decide), batch50[61]'(by decide),
  batch53[49]'(by decide), batch53[54]'(by decide), batch56[45]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys823.contains
  exactCore := true

private def localIndex823 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩,
  ⟨4433080501031, 3, [0, 3, 8, 9], 17⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4433114055207, 3, [0, 3, 8, 9], 27⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩,
  ⟨4433147609639, 3, [0, 3, 8, 9], 27⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩,
  ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩,
  ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4707958407719, 2, [3, 4, 7, 8, 9], 19⟩,
  ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4433617896215, 3, [5, 6, 7, 8], 25⟩, ⟨4433685004823, 3, [5, 6, 7, 8], 29⟩, ⟨4433081025071, 3, [5, 6, 7, 8], 29⟩, ⟨4433081025319, 3, [3, 5, 8, 9], 23⟩, ⟨4433087316511, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433087316751, 3, [5, 6, 7, 8], 25⟩, ⟨4433095705383, 3, [3, 4, 5, 8], 31⟩, ⟨4433097278247, 3, [3, 5, 6, 8], 31⟩, ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4433114579495, 3, [3, 5, 6, 8], 29⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩,
  ⟨4434219778839, 3, [3, 5, 6, 8], 37⟩, ⟨4433148133927, 3, [5, 6, 7, 8], 29⟩, ⟨4433154425359, 3, [5, 6, 7, 8], 29⟩, ⟨4437415313959, 3, [0, 3, 5, 8], 39⟩, ⟨4433146037007, 3, [3, 5, 6, 8], 33⟩, ⟨4433181164327, 3, [3, 5, 6, 8], 27⟩,
  ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound823 : checkSeedIndex localPlan823 localIndex823 = true :=
  index_of_summary_map localPlan823 (by decide +kernel)

private def localTags823 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 397592802603026173933972604656000739231916400390655049761, 3448164658739854662754039160013309975486172481950453795, 3448164658739854662753715037598046157760257826276642834,
  396539238293772235597549542947755703425420472128322539536, 395006760289833253771648213278869410030973886338889744408, 1724076483108312234949307132157868566185336248460447767, 395294054974234782345476403350497043852428413083605008403,
  394910976395481247315632709782235094156400529127610126363, 392420679819974689895893386765368199875805065921351061526, 2394559359065967566777465313758004194567220590227427350, 394144715472135696237392553513020233007503236976141598746,
  396635016341493250788150544781663066159225620236534284319, 478910793983892531484812690821813041855072143488323599, 393372501760830026808597563397658060027748674543354511373, 2394559450299719860033788413323598468398507881693974562,
  393091113096223320369487275789710947325312120125208330266, 3448164658739854662753715032651046163324459491512881159, 396826579746294443903416258773583338665123725688204038155, 1245160025963075441676406595029034282636986080342577166,
  392324850619183442838620400134966658327560544067395977234, 2304750175377049448984308995757620877815060542162407455, 21459083050593322246345795102762967105561
]

private theorem localCoverage823 :
    indexedCliqueCoverage localPlan823 localIndex823 4434162631431 35184099222335 localTags823 = true := by decide +kernel

theorem localCovered823 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162631431 x) (upper : packedSubset x 35184099222335)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan823 localIndex823 localIndexSound823
    localCoverage823 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows823 kept (equal rfl ▸ correct) noClique absent

private def localKeys824 : List Nat := []

private def localRows824 : List SemanticReceipt := []

private theorem alignedRows824 :
    localRows824.map SemanticReceipt.core = localKeys824.map (fun c => c % 2^36) := by rfl

private def localPlan824 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[36]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[62]'(by decide),
  batch2[12]'(by decide), batch3[55]'(by decide), batch5[28]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch5[47]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch6[33]'(by decide), batch7[32]'(by decide), batch8[10]'(by decide), batch8[25]'(by decide),
  batch9[13]'(by decide), batch9[32]'(by decide), batch9[38]'(by decide), batch9[44]'(by decide), batch10[37]'(by decide), batch10[49]'(by decide),
  batch10[52]'(by decide), batch10[55]'(by decide), batch11[31]'(by decide), batch12[23]'(by decide), batch13[9]'(by decide), batch13[12]'(by decide),
  batch13[22]'(by decide), batch13[45]'(by decide), batch13[61]'(by decide), batch13[63]'(by decide), batch14[41]'(by decide), batch14[49]'(by decide),
  batch14[52]'(by decide), batch15[21]'(by decide), batch15[22]'(by decide), batch15[59]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide),
  batch22[57]'(by decide), batch22[58]'(by decide), batch22[59]'(by decide), batch25[9]'(by decide), batch26[23]'(by decide), batch27[31]'(by decide),
  batch29[15]'(by decide), batch29[57]'(by decide), batch30[18]'(by decide), batch31[14]'(by decide), batch31[18]'(by decide), batch31[36]'(by decide),
  batch33[1]'(by decide), batch33[10]'(by decide), batch33[46]'(by decide), batch33[57]'(by decide), batch33[59]'(by decide), batch47[24]'(by decide),
  batch48[7]'(by decide), batch49[50]'(by decide), batch50[23]'(by decide), batch51[63]'(by decide), batch53[51]'(by decide), batch56[45]'(by decide),
  batch56[46]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys824.contains
  exactCore := true

private def localIndex824 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩,
  ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433617371799, 3, [0, 3, 8, 9], 17⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩, ⟨4433650926103, 3, [0, 3, 8, 9], 27⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4433684480535, 3, [0, 3, 8, 9], 27⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4433147609639, 3, [0, 3, 8, 9], 27⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩,
  ⟨4437919154711, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437977350799, 3, [3, 6, 7, 8], 31⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4433617896087, 3, [3, 5, 8, 9], 23⟩, ⟨4433617896215, 3, [5, 6, 7, 8], 25⟩, ⟨4433634149015, 3, [3, 5, 6, 8], 31⟩, ⟨4433651450391, 3, [3, 5, 6, 8], 29⟩, ⟨4433685004823, 3, [5, 6, 7, 8], 29⟩,
  ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4433080500903, 3, [0, 3, 8, 9], 29⟩, ⟨4433081025071, 3, [5, 6, 7, 8], 29⟩, ⟨4433087316511, 3, [5, 6, 7, 8], 29⟩, ⟨4433087316623, 3, [5, 6, 7, 8], 25⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩,
  ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4434194088591, 3, [3, 5, 6, 8], 35⟩, ⟨4434219778839, 3, [3, 5, 6, 8], 37⟩, ⟨4433148133927, 3, [5, 6, 7, 8], 29⟩, ⟨4434219254415, 3, [3, 4, 5, 6], 27⟩, ⟨4433718035095, 3, [3, 5, 6, 8], 27⟩,
  ⟨4433081025191, 3, [5, 6, 7, 8], 25⟩, ⟨4434187797159, 3, [3, 5, 6, 8], 35⟩, ⟨4434219778727, 3, [3, 5, 6, 8], 37⟩, ⟨4438514221735, 3, [3, 6, 7, 8], 31⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩,
  ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound824 : checkSeedIndex localPlan824 localIndex824 = true :=
  index_of_summary_map localPlan824 (by decide +kernel)

private def localTags824 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 3065036480363718648241389721114779877452650626697723936, 2304815943441350498003940767118677259022362656062439457, 397976020092676925781828886897196380403326784606897307673,
  3160818821779622307883271846162057882137265992822820918, 392420728140404612754825321560070330620742997941059584034, 394521873416479443452366323672979881352564084624974680075, 394330311473871207345071530289627078955657074866329096192,
  2304804250647727810666091394234775353109085912872521728, 395581406658094973357929620445426466402628738238253760537, 2298771080231360433288338152188529702684637644887232544, 395581457810629979194364380732405284720032960812362104857,
  395198331002321044989878460600221766525511057088438013982, 389133671584338851424945271387647247508203627407872067, 3448164658739854662753715032651046163324459491512877061, 2304735560717483299380656209078046562258468413691727899,
  392708057901026268764742953305908491431036138724523638809, 3256601254607680139049144342970379946981235082936848387, 392803803797226337544819178086999857415345767006682677284, 484894181642522056461886558806024658177316732073676861,
  394904997301695915666955910424808369211367413665538113549, 392708057900647166985553925634067440397011732737785532416, 383128271127725653228962295208246135201558598157664280, 3256601254607680139049144342970379946981235082671292421,
  3448164658739854662754040110769394310657544831775473700, 2969248110027757084859565621015377964451414735483179037, 394623674405108910147597662605308137135606401996270141472, 3256601254607680139049144342970379946981235082668609562,
  3448164658739854662754039952308233523509897388931088420, 2969248110027757084651873192074428854417435828645007375, 393953149145758483277854854379208652957877265944304222240, 3065036388862362857052744223633632370134420636310573072,
  395000772426927966451348227025637264886715461656834605089, 397874204489097999582733281145461872298346158220611227685, 1819864762099019161557154531357365825442384380129054727, 396347655889204436031390104179734078020571199070572970008,
  2304735560717483299240789583988781997860810363601489991, 1245160025851570014219997015201696897199756858606878745, 392324866695701453478552500375499818206673760282653949970, 398071710450299712666540245839347929833251707802549293063,
  392516411190921672766968030916714403074226890651765051396, 78
]

private theorem localCoverage824 :
    indexedCliqueCoverage localPlan824 localIndex824 4434162631303 35184099222463 localTags824 = true := by decide +kernel

theorem localCovered824 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162631303 x) (upper : packedSubset x 35184099222463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan824 localIndex824 localIndexSound824
    localCoverage824 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows824 kept (equal rfl ▸ correct) noClique absent

private def localKeys825 : List Nat := []

private def localRows825 : List SemanticReceipt := []

private theorem alignedRows825 :
    localRows825.map SemanticReceipt.core = localKeys825.map (fun c => c % 2^36) := by rfl

private def localPlan825 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[36]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[55]'(by decide),
  batch3[56]'(by decide), batch5[29]'(by decide), batch5[60]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide), batch9[9]'(by decide),
  batch9[10]'(by decide), batch9[31]'(by decide), batch9[32]'(by decide), batch9[41]'(by decide), batch9[42]'(by decide), batch9[56]'(by decide),
  batch10[0]'(by decide), batch10[1]'(by decide), batch10[32]'(by decide), batch10[36]'(by decide), batch10[37]'(by decide), batch10[50]'(by decide),
  batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide), batch12[24]'(by decide), batch13[9]'(by decide), batch13[22]'(by decide),
  batch13[61]'(by decide), batch13[62]'(by decide), batch13[63]'(by decide), batch14[41]'(by decide), batch14[49]'(by decide), batch15[21]'(by decide),
  batch15[22]'(by decide), batch15[23]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide),
  batch17[10]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch17[57]'(by decide), batch17[61]'(by decide), batch18[33]'(by decide),
  batch22[57]'(by decide), batch22[59]'(by decide), batch27[13]'(by decide), batch30[18]'(by decide), batch30[19]'(by decide), batch31[14]'(by decide),
  batch31[17]'(by decide), batch31[20]'(by decide), batch31[62]'(by decide), batch32[12]'(by decide), batch33[0]'(by decide), batch33[1]'(by decide),
  batch33[9]'(by decide), batch33[11]'(by decide), batch33[21]'(by decide), batch33[37]'(by decide), batch33[57]'(by decide), batch34[6]'(by decide),
  batch36[58]'(by decide), batch45[21]'(by decide), batch50[21]'(by decide), batch50[22]'(by decide), batch50[62]'(by decide), batch53[52]'(by decide),
  batch56[45]'(by decide), batch56[46]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys825.contains
  exactCore := true

private def localIndex825 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433086792271, 3, [2, 3, 8, 9], 17⟩, ⟨4434160534103, 3, [0, 3, 8, 9], 36⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433120346639, 3, [2, 3, 8, 9], 27⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4433153901071, 3, [2, 3, 8, 9], 27⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437919154711, 2, [3, 5, 6, 7, 8], 24⟩,
  ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩,
  ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨5533126902351, 3, [5, 8, 9], 19⟩,
  ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4433617896215, 3, [5, 6, 7, 8], 25⟩, ⟨4433682907735, 3, [3, 5, 6, 8], 33⟩, ⟨4433081025071, 3, [5, 6, 7, 8], 29⟩, ⟨4433081025127, 3, [5, 6, 7, 8], 25⟩, ⟨4433087316511, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433087316559, 3, [3, 5, 8, 9], 23⟩, ⟨4433087316751, 3, [5, 6, 7, 8], 25⟩, ⟨4433632576079, 3, [3, 4, 5, 8], 31⟩, ⟨4433103569487, 3, [3, 5, 6, 8], 31⟩, ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434194088535, 3, [3, 5, 6, 8], 35⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4433120870927, 3, [3, 5, 6, 8], 29⟩, ⟨4434219254359, 3, [3, 4, 5, 6], 27⟩, ⟨4433148133927, 3, [5, 6, 7, 8], 29⟩, ⟨4433154425359, 3, [5, 6, 7, 8], 29⟩,
  ⟨4437945893391, 3, [1, 3, 5, 8], 39⟩, ⟨4433617896023, 3, [5, 6, 7, 8], 25⟩, ⟨4433146036839, 3, [3, 5, 6, 8], 33⟩, ⟨4433146037007, 3, [3, 5, 6, 8], 33⟩, ⟨4433187455567, 3, [3, 5, 6, 8], 27⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩,
  ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩, ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound825 : checkSeedIndex localPlan825 localIndex825 = true :=
  index_of_summary_map localPlan825 (by decide +kernel)

private def localTags825 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 394330304257507559113968145808313011464735161158364889120, 395198325156558405622103128186066970335936795118476595225, 2394559359065967566777140795204345878513302137995268121,
  394623629097822218089413329940411645367785052562865979418, 398736231769311123649150074036947119000706401998024409119, 2298771080231360433231222015220423184033244848372584449, 395006761752137704339551782341380876973887976673646346265,
  396916383083865311736337340434992112626096892705951911960, 2394559359065967566777140790246540963143121462089093170, 393755632953688492190618280693882069470528577188206149658, 3065036480229911795037291061589285330892473867374101584,
  3065036388863757355496706189666737267197703039194628129, 399023573221700932190730190649016757077982508736971931681, 397491083526907103115435621033124515958724053689886773314, 393953137453654864757238038117118555051083323865901436971,
  393564063703438262915892356776051848675701016933627461645, 394048987114845934557538910602529401148300242054560616450, 1724076483108310873825029769232194309325463877928419352, 395964521773631217663390547652573732739533391787632099347,
  2394559450165919812534145027521356652827141211959332898, 4405931987586821124263501598604090304845996578810691610, 393564063703438262915892356776051848675701016933627461645, 394048987114845934557538910602529401148300242054560616450,
  394719474375242980874020599024094628623870584531805863960, 2490341791983227017628437837893593310005794599276777540, 2975231589143141569473249594858780167875860974008270879, 3160818821779622307883271851100596170599294545415831584,
  1251146336647282075064491861247009139428274132703313954, 392324855003688354831329154746021156476409603035193606162, 397880176276111079738395330690679296166296879565275009062, 392803758489428141561276116984350446216965185731208679432,
  3256601254607680139049144342970379946981235082668605444, 394815256807735129285581279384630692841631319417871532068, 395868800724763958558935565399010039509098613154327498813, 1819864762097626364945929640507862250505334383925923913,
  395581453425121536028332014795222573828338669818008371224, 2304741406679437597794410532150619423390092462871023648, 112627082826398277412382201688358250663319470473241
]

private theorem localCoverage825 :
    indexedCliqueCoverage localPlan825 localIndex825 4434162631239 35184099222399 localTags825 = true := by decide +kernel

theorem localCovered825 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162631239 x) (upper : packedSubset x 35184099222399)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan825 localIndex825 localIndexSound825
    localCoverage825 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows825 kept (equal rfl ▸ correct) noClique absent

private def localKeys826 : List Nat := []

private def localRows826 : List SemanticReceipt := []

private theorem alignedRows826 :
    localRows826.map SemanticReceipt.core = localKeys826.map (fun c => c % 2^36) := by rfl

private def localPlan826 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide),
  batch8[10]'(by decide), batch8[48]'(by decide), batch9[10]'(by decide), batch9[31]'(by decide), batch9[42]'(by decide), batch9[44]'(by decide),
  batch10[0]'(by decide), batch10[36]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch13[9]'(by decide),
  batch13[12]'(by decide), batch13[22]'(by decide), batch13[45]'(by decide), batch13[61]'(by decide), batch13[63]'(by decide), batch14[49]'(by decide),
  batch14[52]'(by decide), batch15[22]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide), batch22[57]'(by decide), batch27[13]'(by decide),
  batch30[18]'(by decide), batch30[19]'(by decide), batch31[18]'(by decide), batch33[0]'(by decide), batch33[9]'(by decide), batch33[10]'(by decide),
  batch33[37]'(by decide), batch33[59]'(by decide), batch45[21]'(by decide), batch50[21]'(by decide), batch51[63]'(by decide), batch56[45]'(by decide),
  batch56[46]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys826.contains
  exactCore := true

private def localIndex826 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩, ⟨4434160534103, 3, [0, 3, 8, 9], 36⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩,
  ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩,
  ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437919154711, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437977350799, 3, [3, 6, 7, 8], 31⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4433682907735, 3, [3, 5, 6, 8], 33⟩,
  ⟨4433081025071, 3, [5, 6, 7, 8], 29⟩, ⟨4433081025127, 3, [5, 6, 7, 8], 25⟩, ⟨4433087316623, 3, [5, 6, 7, 8], 25⟩, ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4434194088535, 3, [3, 5, 6, 8], 35⟩, ⟨4434194088591, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434219254359, 3, [3, 4, 5, 6], 27⟩, ⟨4434219254415, 3, [3, 4, 5, 6], 27⟩, ⟨4433617896023, 3, [5, 6, 7, 8], 25⟩, ⟨4433146036839, 3, [3, 5, 6, 8], 33⟩, ⟨4438514221735, 3, [3, 6, 7, 8], 31⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩,
  ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound826 : checkSeedIndex localPlan826 localIndex826 = true :=
  index_of_summary_map localPlan826 (by decide +kernel)

private def localTags826 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 3065036480118406707884015767875933405132607302880264224, 3256601254607680139049144342970455487557067033512120339, 1245160026096881954582560413109405775746840517010329637,
  392324868157203090809455418579184650922956779938586492946, 2304745790760634410863213982152038403846568912206237728, 395677209551455345594052343916922908296144669668806361113, 3065036388862362857052744223633632371288204179772477480,
  3160818821781014084047528227273903951448965955876683809, 394240513890203417390362752542467009775824056166274371603, 2394559359065967566777140790246541018484198116736634915, 392708003825644093482772646318578362338712431913550675994,
  3065036388862362857053067479516331412626339355984658463, 392420628758093610171802290855036018929215346034916589601, 393755625646046499023187150154445637323653359323900411917, 392708006748647372887403840371571112301790876749019811846,
  392516411191746784005666592875541197132529136462857441319, 304947597313
]

private theorem localCoverage826 :
    indexedCliqueCoverage localPlan826 localIndex826 4434162631367 35184099222527 localTags826 = true := by decide +kernel

theorem localCovered826 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162631367 x) (upper : packedSubset x 35184099222527)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan826 localIndex826 localIndexSound826
    localCoverage826 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows826 kept (equal rfl ▸ correct) noClique absent

private def localKeys827 : List Nat := []

private def localRows827 : List SemanticReceipt := []

private theorem alignedRows827 :
    localRows827.map SemanticReceipt.core = localKeys827.map (fun c => c % 2^36) := by rfl

private def localPlan827 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch4[35]'(by decide),
  batch5[31]'(by decide), batch5[32]'(by decide), batch8[7]'(by decide), batch9[15]'(by decide), batch9[25]'(by decide), batch9[26]'(by decide),
  batch9[36]'(by decide), batch9[38]'(by decide), batch9[54]'(by decide), batch9[56]'(by decide), batch10[46]'(by decide), batch11[31]'(by decide),
  batch12[23]'(by decide), batch12[24]'(by decide), batch13[9]'(by decide), batch13[21]'(by decide), batch13[61]'(by decide), batch13[62]'(by decide),
  batch13[63]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide), batch16[42]'(by decide), batch16[52]'(by decide),
  batch17[9]'(by decide), batch17[10]'(by decide), batch17[51]'(by decide), batch17[55]'(by decide), batch29[51]'(by decide), batch30[22]'(by decide),
  batch31[61]'(by decide), batch32[6]'(by decide), batch33[53]'(by decide), batch34[0]'(by decide), batch36[34]'(by decide), batch36[38]'(by decide),
  batch36[51]'(by decide), batch49[28]'(by decide), batch49[29]'(by decide), batch50[25]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys827.contains
  exactCore := true

private def localIndex827 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433615540751, 3, [4, 7, 8, 9], 24⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434154246695, 3, [0, 3, 8, 9], 25⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433086796303, 3, [3, 4, 8, 9], 29⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩,
  ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩,
  ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4434152935975, 3, [3, 4, 5, 7], 43⟩, ⟨4433081029159, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433095447047, 3, [4, 6, 7, 8], 33⟩, ⟨4434171023895, 3, [3, 4, 6, 8], 35⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4433153905167, 3, [3, 4, 6, 8], 29⟩, ⟨4437912601103, 2, [2, 3, 5, 7, 8], 25⟩, ⟨4437382021671, 2, [1, 3, 5, 7, 8], 25⟩,
  ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩, ⟨4434171023911, 3, [3, 4, 6, 8], 35⟩, ⟨4434171023887, 3, [3, 4, 6, 8], 35⟩, ⟨4433147613743, 3, [3, 4, 6, 8], 33⟩
]

private theorem localIndexSound827 : checkSeedIndex localPlan827 localIndex827 = true :=
  index_of_summary_map localPlan827 (by decide +kernel)

private def localTags827 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3160818821781013403451640366558862738282457945291751457, 3160818821779622329114898065768599871650457606393430050, 3256601254607680160275578186484179947055333977809485858,
  2394559359067367169576029001978935456058745989590941732, 394048934500809277098285029101002778926508632721399414810, 396251902686899735789280624073224874735002757301655965712, 2490341791983227017628437837893593383798963420909277202,
  395964546619249645344239967701757348309467563657009299487, 393953150606479574449988588853153055544479225648569581594, 3448164658739854662753715032651046163324477053904162854, 3256601254607680139049467044219673799497851756907335681,
  1251149259628265519282107896282640831406748225004175396, 392324853542186717500426236542336323760126583379261063186, 392893596904309436540360579951673664206690186216739508252, 2490341791983227038860066117463717108904013672353042432,
  392516431652323696158132217513804643735499975847728644127, 393953152067981211780891507056837888260762245304502124570, 2490341791983227017628437837893517659906940885686030338, 396060330513623940975869105935511918493478245627856945183,
  394144716933637332887896892166582878423793393586512265242, 3448164658739854662753715032651046163324477049609654311, 3256601254607680139049467519591066792063901760489525257, 1251160951752867892529260581099484774807490037925085220,
  392707986196413013700433332521232897353729386095402221586, 393468282732134144862244960086855030168994238944834621470, 2490341791983227038854874295982619866050621769097482244, 393091118942073756309984349523937875625066277375093768223,
  394048960807838748714255189846391304356228379096416976922, 2969248110027757063383897408405693855172070480139259912, 2496347193400160972672649611985795351668864580073881632, 395964546619338848324904282772860120491844894694802718751,
  392414692047788846272123596505689116787986962592257675301, 3448164658739854662753715037575076456504863595528196096, 92166104504915896631651952455556595309681823453190
]

private theorem localCoverage827 :
    indexedCliqueCoverage localPlan827 localIndex827 4434162635271 35184099226175 localTags827 = true := by decide +kernel

theorem localCovered827 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162635271 x) (upper : packedSubset x 35184099226175)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan827 localIndex827 localIndexSound827
    localCoverage827 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows827 kept (equal rfl ▸ correct) noClique absent

private def localKeys828 : List Nat := []

private def localRows828 : List SemanticReceipt := []

private theorem alignedRows828 :
    localRows828.map SemanticReceipt.core = localKeys828.map (fun c => c % 2^36) := by rfl

private def localPlan828 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch8[46]'(by decide), batch8[49]'(by decide),
  batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[25]'(by decide), batch9[26]'(by decide), batch9[36]'(by decide),
  batch9[38]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch11[31]'(by decide), batch12[5]'(by decide), batch12[23]'(by decide),
  batch13[9]'(by decide), batch13[61]'(by decide), batch13[62]'(by decide), batch13[63]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide),
  batch15[23]'(by decide), batch16[42]'(by decide), batch17[2]'(by decide), batch17[9]'(by decide), batch17[51]'(by decide), batch30[22]'(by decide),
  batch31[40]'(by decide), batch32[36]'(by decide), batch32[37]'(by decide), batch33[53]'(by decide), batch34[0]'(by decide), batch49[51]'(by decide),
  batch50[10]'(by decide), batch56[45]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys828.contains
  exactCore := true

private def localIndex828 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434154246695, 3, [0, 3, 8, 9], 25⟩,
  ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩,
  ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩,
  ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433081029159, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩, ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4433153905167, 3, [3, 4, 6, 8], 29⟩, ⟨4433114059559, 3, [3, 5, 6, 8], 31⟩,
  ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound828 : checkSeedIndex localPlan828 localIndex828 = true :=
  index_of_summary_map localPlan828 (by decide +kernel)

private def localTags828 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3160818821781013063153696317356680416429888660274544673, 393091135018368762560404948576887260057838005383332102178, 3256601254607680139049144342970379946981235082668609548,
  392995326278176722275661590291309519448914287367418937380, 3448164658739854662753715032651046163324459491512881155, 392612198008366128962481330983253722423550130309895819266, 3256601254607680139049144342970379946981235082668605444,
  392899543845348665805635570230436908457433707813953339428, 3448164658739854662753715032651046163324459491512881157, 392803758489450426653387116554709841109704480823063941124, 3448164658739854662753715032651046163324459491512877061,
  392612196546842190546092322938630355697991324364359864322, 63
]

private theorem localCoverage828 :
    indexedCliqueCoverage localPlan828 localIndex828 4434162635527 35184099226431 localTags828 = true := by decide +kernel

theorem localCovered828 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162635527 x) (upper : packedSubset x 35184099226431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan828 localIndex828 localIndexSound828
    localCoverage828 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows828 kept (equal rfl ▸ correct) noClique absent

private def localKeys829 : List Nat := []

private def localRows829 : List SemanticReceipt := []

private theorem alignedRows829 :
    localRows829.map SemanticReceipt.core = localKeys829.map (fun c => c % 2^36) := by rfl

private def localPlan829 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch3[61]'(by decide), batch4[15]'(by decide), batch5[29]'(by decide),
  batch5[31]'(by decide), batch5[32]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide), batch7[2]'(by decide),
  batch8[46]'(by decide), batch8[50]'(by decide), batch9[13]'(by decide), batch9[26]'(by decide), batch9[36]'(by decide), batch9[38]'(by decide),
  batch10[52]'(by decide), batch10[55]'(by decide), batch11[31]'(by decide), batch12[23]'(by decide), batch13[9]'(by decide), batch13[12]'(by decide),
  batch13[61]'(by decide), batch13[63]'(by decide), batch14[24]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide),
  batch17[9]'(by decide), batch28[0]'(by decide), batch29[5]'(by decide), batch30[22]'(by decide), batch31[36]'(by decide), batch32[37]'(by decide),
  batch33[53]'(by decide), batch34[0]'(by decide), batch46[21]'(by decide), batch47[1]'(by decide), batch49[50]'(by decide), batch51[63]'(by decide),
  batch56[45]'(by decide), batch56[46]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys829.contains
  exactCore := true

private def localIndex829 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩,
  ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434154246695, 3, [0, 3, 8, 9], 25⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩,
  ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4433081029159, 3, [3, 5, 7, 8], 41⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩,
  ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4433153905167, 3, [3, 4, 6, 8], 29⟩, ⟨4433650930327, 3, [3, 5, 6, 8], 35⟩, ⟨4433690776207, 3, [3, 4, 6, 8], 35⟩, ⟨4434187797159, 3, [3, 5, 6, 8], 35⟩, ⟨4438514221735, 3, [3, 6, 7, 8], 31⟩,
  ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩, ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound829 : checkSeedIndex localPlan829 localIndex829 = true :=
  index_of_summary_map localPlan829 (by decide +kernel)

private def localTags829 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 3065036480229911454739346774660303467245098820475879456, 396060361205671242064479669453368280736813691355504181281, 3160818821779622307883271846162057882137265992822624294,
  394336268646113224770885896017780245483335858012253585442, 3256601254607680139049144342970379946981235082937569289, 393186904297302973106323618346294021852082937702870941732, 3160818821779622307883271846162057882137265992552943629,
  393282660423146158429742515933711136067506815347139543074, 3256601254607680139049144342970379946981235082936848387, 392612202392737237504913500259086693767613529133645103140, 3256601254607680139049144342970379946981235082668609538,
  392612202392737237504897923368490537545794488918622666788, 2490341791983227017628437837943083635804101224978911234, 2975235974094068466142232708870357028329746365239263263, 396156150945561476750352332243015784582313815539313606688,
  3065036388862362857052744223633632370134438310365630503, 393761619355784842446403133952918651048111305040194568225, 2490341791983227017628437837893517658774004138783608853, 396634995881005547741556452623294722818358199747516301343,
  2969248110027757063383897408405769357692749423564820497, 393953187143574508131463596429063905993161422150888914976, 2969248110027757063383897408405693855178825849513840644, 393953182759069590353954604162047066357079525922841886752,
  1440004324883849416708
]

private theorem localCoverage829 :
    indexedCliqueCoverage localPlan829 localIndex829 4434162635399 35184099226559 localTags829 = true := by decide +kernel

theorem localCovered829 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162635399 x) (upper : packedSubset x 35184099226559)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan829 localIndex829 localIndexSound829
    localCoverage829 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows829 kept (equal rfl ▸ correct) noClique absent

private def localKeys830 : List Nat := []

private def localRows830 : List SemanticReceipt := []

private theorem alignedRows830 :
    localRows830.map SemanticReceipt.core = localKeys830.map (fun c => c % 2^36) := by rfl

private def localPlan830 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[51]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide),
  batch4[15]'(by decide), batch5[29]'(by decide), batch5[31]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch7[2]'(by decide),
  batch8[46]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide),
  batch9[25]'(by decide), batch9[26]'(by decide), batch9[31]'(by decide), batch9[54]'(by decide), batch9[56]'(by decide), batch10[0]'(by decide),
  batch10[1]'(by decide), batch10[36]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide),
  batch12[24]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide), batch13[62]'(by decide), batch13[63]'(by decide), batch14[24]'(by decide),
  batch14[49]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide),
  batch17[10]'(by decide), batch17[51]'(by decide), batch17[57]'(by decide), batch25[26]'(by decide), batch28[0]'(by decide), batch30[22]'(by decide),
  batch31[39]'(by decide), batch32[34]'(by decide), batch33[0]'(by decide), batch33[53]'(by decide), batch34[0]'(by decide), batch47[1]'(by decide),
  batch50[7]'(by decide), batch50[10]'(by decide), batch51[63]'(by decide), batch56[45]'(by decide), batch56[46]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys830.contains
  exactCore := true

private def localIndex830 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩, ⟨4433086796303, 3, [3, 4, 8, 9], 29⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩,
  ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433081029159, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433632055887, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩, ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4433153905167, 3, [3, 4, 6, 8], 29⟩, ⟨4433690776207, 3, [3, 4, 6, 8], 35⟩,
  ⟨4434219258479, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4438514221735, 3, [3, 6, 7, 8], 31⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩, ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound830 : checkSeedIndex localPlan830 localIndex830 = true :=
  index_of_summary_map localPlan830 (by decide +kernel)

private def localTags830 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 2975246204382525393070579160285184009519630707612188703, 1724076483108314276711009313869875803731199471782920224, 396634988572603938822532610114961242979458051623045562387,
  1819864762099021883857629937470363826106133625331585066, 396347711426065942454396349576468484360878391834164396056, 1724076483106915375833094149097963071303535675293372456, 396922403100497935611291343379656371978162198856257241107,
  1819864762099028008997349700624366011431178954575646764, 396443493859050109585335147110436376024687095917340852248, 1819864762097626385912425306025162605804271711696326719, 396347711426065942454396349576468484360878391834164396056,
  478910702594063286553260445459906389803060357264117800, 3448164658739854662753715032651046163324459491512877102, 398359108901139084390521421478032402497385694711515713562, 2394559359065967566777140795216435339633484740177694754,
  395485675377757336886639731464506079268919904949902442522, 2490341791983227017628437842851398133142536158272753721, 397784408458500106346846315220843811718786745271521902623, 2394559359065967566777140790246541258292434089337163827,
  395677272396449471106825972375476055480764793827461365786, 2298771080231360411963255189322155712465300294997577789, 396156145099956324846933602603213020619774726793286254617, 478910702594044550103316543073504643402768595476353057,
  3448164658739854662753715032651046163324459491512877102, 398263327929834966336874024788835508173409523516379238426, 2394559359065967566777140795216435339633484740177694754, 395485675377757336886639731464506079268919904949902442522,
  2490341791983227017628437842851398133142536158272753721, 397784406996998469015943397017160187928323340244764065823, 2394559359065967566777140790246541830141500374333198387, 392803843257259013310008165959871856277782257753948880922,
  2490341791983227017628437842841726579008007308959617083, 397975929479575413987940737284509137725703506155792236575, 5625290284467487267650474872849
]

private theorem localCoverage830 :
    indexedCliqueCoverage localPlan830 localIndex830 4434162635335 35184099226623 localTags830 = true := by decide +kernel

theorem localCovered830 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162635335 x) (upper : packedSubset x 35184099226623)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan830 localIndex830 localIndexSound830
    localCoverage830 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows830 kept (equal rfl ▸ correct) noClique absent

private def localKeys831 : List Nat := []

private def localRows831 : List SemanticReceipt := []

private theorem alignedRows831 :
    localRows831.map SemanticReceipt.core = localKeys831.map (fun c => c % 2^36) := by rfl

private def localPlan831 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide),
  batch1[53]'(by decide), batch3[58]'(by decide), batch5[32]'(by decide), batch6[26]'(by decide), batch7[32]'(by decide), batch8[7]'(by decide),
  batch8[25]'(by decide), batch9[38]'(by decide), batch9[51]'(by decide), batch9[56]'(by decide), batch10[31]'(by decide), batch10[46]'(by decide),
  batch11[31]'(by decide), batch12[23]'(by decide), batch12[24]'(by decide), batch13[9]'(by decide), batch13[15]'(by decide), batch13[21]'(by decide),
  batch13[35]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide), batch15[2]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide),
  batch16[42]'(by decide), batch16[52]'(by decide), batch17[9]'(by decide), batch17[10]'(by decide), batch17[55]'(by decide), batch17[61]'(by decide),
  batch22[54]'(by decide), batch22[60]'(by decide), batch29[27]'(by decide), batch30[30]'(by decide), batch31[34]'(by decide), batch31[35]'(by decide),
  batch32[16]'(by decide), batch32[18]'(by decide), batch33[61]'(by decide), batch36[38]'(by decide), batch47[14]'(by decide), batch49[41]'(by decide),
  batch50[26]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys831.contains
  exactCore := true

private def localIndex831 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433650926103, 3, [0, 3, 8, 9], 27⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433684480535, 3, [0, 3, 8, 9], 27⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433086794255, 3, [3, 4, 8, 9], 27⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433114055207, 3, [0, 3, 8, 9], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩,
  ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩,
  ⟨4433617635847, 3, [3, 4, 8, 9], 23⟩, ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4433086794295, 3, [3, 4, 8, 9], 28⟩, ⟨4434154244631, 3, [0, 3, 8, 9], 25⟩, ⟨4433080502823, 3, [3, 4, 8, 9], 27⟩,
  ⟨4434177313295, 3, [3, 4, 6, 8], 35⟩, ⟨4434177313319, 3, [3, 4, 6, 8], 35⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4437382021671, 2, [1, 3, 5, 7, 8], 25⟩, ⟨4433715939895, 3, [3, 4, 6, 8], 33⟩, ⟨4434171021847, 3, [3, 4, 6, 8], 35⟩,
  ⟨4434221353511, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound831 : checkSeedIndex localPlan831 localIndex831 = true :=
  index_of_summary_map localPlan831 (by decide +kernel)

private def localTags831 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 2969248201885918652593734717165297911364462781457891361, 396443496782298692125268887374131374061237590992881778720, 392899540831513063153213534881202522420266630206012461094,
  392989377875613554594007976640870558143285294835403853856, 1724076483108312235094688755063459017918848007248285702, 395198274003733491118976109094395435386267582902683828243, 394815193962675494653341330256861074823138197726391767066,
  394815157425134560700203641322863329989313473906715267093, 394623626174172208886171762500868354761836147227223003157, 3448164658739854662753715032651046163324477165573967890, 3256601254607680139049467202677207772293167130446139428,
  1251150721843517508924483848105753060908049659601748004, 392324901771740749420222537263935803397466232025034981394, 393276720789525908754950166708461241687062593213652668446, 2490341791983227038995066311164269137835493249578766336,
  392707995056478171427019741856829123209829990816420986911, 394048935962310905922108004935335560719383669410721890330, 2490341791983227017628437837893517659907222498099924996, 396539236831623868510385595635318171236168761534792597535,
  394240496443439814291216488216179148956585107452927606810, 3448164658739854662753715032651046163324477015249784876, 3256601254607680139049467757276763242230348055130083329, 1251160951574452743332685700410691849909331199770296356,
  392899551062024524469533962306996351434247767797540257810, 392606253990397082379418389884082981345442700032130945056, 2490341791983227038813335841884969823379540154215501830, 393378463317086335068831025172706398588348174119213203487,
  394144715472135696237423707056486954430481407173485068314, 2969248110027757063383897408405693855172070445777752075, 2496355962432286043576248833489650834745396582036865056, 396539233908620592827587271380095154056612469335444684831,
  392414692047788846272123596505689116787986962592257151018, 3448164658739854662753715037577494326591118406858969088, 92166126804640107869655555694511569127720674660353
]

private theorem localCoverage831 :
    indexedCliqueCoverage localPlan831 localIndex831 4434162633223 35184099224127 localTags831 = true := by decide +kernel

theorem localCovered831 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162633223 x) (upper : packedSubset x 35184099224127)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan831 localIndex831 localIndexSound831
    localCoverage831 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows831 kept (equal rfl ▸ correct) noClique absent

private def localKeys832 : List Nat := []

private def localRows832 : List SemanticReceipt := []

private theorem alignedRows832 :
    localRows832.map SemanticReceipt.core = localKeys832.map (fun c => c % 2^36) := by rfl

private def localPlan832 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch1[53]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch5[36]'(by decide),
  batch8[49]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[38]'(by decide), batch10[1]'(by decide),
  batch10[2]'(by decide), batch11[31]'(by decide), batch12[5]'(by decide), batch12[23]'(by decide), batch13[9]'(by decide), batch13[15]'(by decide),
  batch13[61]'(by decide), batch13[63]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide), batch16[2]'(by decide),
  batch16[42]'(by decide), batch17[9]'(by decide), batch17[57]'(by decide), batch22[60]'(by decide), batch29[27]'(by decide), batch31[35]'(by decide),
  batch32[2]'(by decide), batch33[1]'(by decide), batch33[11]'(by decide), batch33[61]'(by decide), batch46[61]'(by decide), batch50[26]'(by decide),
  batch55[23]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys832.contains
  exactCore := true

private def localIndex832 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623665423, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩,
  ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩,
  ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩,
  ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4433080502823, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433097278247, 3, [3, 5, 6, 8], 31⟩, ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4433690774327, 3, [3, 4, 6, 8], 31⟩, ⟨4434221353511, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433114057511, 3, [3, 5, 6, 8], 35⟩
]

private theorem localIndexSound832 : checkSeedIndex localPlan832 localIndex832 = true :=
  index_of_summary_map localPlan832 (by decide +kernel)

private def localTags832 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395198326617682317977318608891161525513043622669800570913, 3065036388862362857052744223633632370134438254530334748, 3160818821781011702008651505339107741345014902534832161,
  393091132094964073123875322655671406442794309550189314082, 3448164658739854662753715032651046163324459491512881156, 392707980441550996334836740410031839545797655180227907587, 3256601254607680139049144342970379946981235082668605444,
  392995313124595084061939734509492046407464650318505377828, 3448164658739854662753715032651046163324459491512881158, 392899540922077775395789644679753984541294113938867359749, 3448164658739854662753715032651046163324459491512877061,
  392707978979469539288489659004500452139893344948113641475, 63
]

private theorem localCoverage832 :
    indexedCliqueCoverage localPlan832 localIndex832 4434162633479 35184099224383 localTags832 = true := by decide +kernel

theorem localCovered832 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162633479 x) (upper : packedSubset x 35184099224383)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan832 localIndex832 localIndexSound832
    localCoverage832 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows832 kept (equal rfl ▸ correct) noClique absent

private def localKeys833 : List Nat := []

private def localRows833 : List SemanticReceipt := []

private theorem alignedRows833 :
    localRows833.map SemanticReceipt.core = localKeys833.map (fun c => c % 2^36) := by rfl

private def localPlan833 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide),
  batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide),
  batch5[47]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[63]'(by decide), batch8[25]'(by decide),
  batch8[50]'(by decide), batch9[13]'(by decide), batch9[38]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[31]'(by decide),
  batch12[23]'(by decide), batch13[9]'(by decide), batch13[12]'(by decide), batch13[15]'(by decide), batch13[61]'(by decide), batch13[63]'(by decide),
  batch14[21]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide), batch22[48]'(by decide),
  batch22[60]'(by decide), batch23[10]'(by decide), batch25[22]'(by decide), batch28[36]'(by decide), batch29[15]'(by decide), batch29[27]'(by decide),
  batch31[36]'(by decide), batch33[1]'(by decide), batch33[61]'(by decide), batch46[20]'(by decide), batch46[58]'(by decide), batch49[48]'(by decide),
  batch50[26]'(by decide), batch56[45]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys833.contains
  exactCore := true

private def localIndex833 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩, ⟨4433684480535, 3, [0, 3, 8, 9], 27⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩,
  ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4433617373847, 3, [0, 3, 8, 9], 25⟩,
  ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4434152147623, 3, [3, 4, 8, 9], 28⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4433650928279, 3, [3, 5, 6, 8], 31⟩, ⟨4433690774199, 3, [3, 4, 6, 8], 31⟩, ⟨4434185702055, 3, [3, 5, 6, 8], 39⟩,
  ⟨4434221353511, 3, [3, 4, 6, 8], 31⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound833 : checkSeedIndex localPlan833 localIndex833 = true :=
  index_of_summary_map localPlan833 (by decide +kernel)

private def localTags833 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 396826620667626669086718997355336111879406094631510802464, 2969248110027757063383897408405693855174040933825581098, 3065036480140706772517812549132080084853619870817910816,
  395772981754195652524543064405619648920897842716560457761, 3256601254607680139049144342970379946981235082937438220, 393474269133717584443937618270132112948924282024117862436, 3160818821779622307883271846162057882137265992552943627,
  392707976056800787033850082359183160036678080908549685282, 3256601254607680139049144342970379946981235082936848387, 392612193623749713924406962521525009932344145344186089508, 3256601254607680139049144342970379946981235082668609538,
  392612193623749713924406962521525009932344145309826351140, 2490341791983227017628437837943083635804101224978911234, 396922366563449011189799473031438466782936971788588941343, 2490341791983227017628437837893593512921949833702019119,
  2975228666162166631992881563526212702774839134222549023, 393665841307037985511720428891972249424381679731078135840, 2490341791983227017628437837893517658774004130193870884, 396539216370712449943884758962878645823810437481517547551,
  2969248110027757063383897408405769357692749397795082256, 393857404710791046346171722305128283411540365571191275552, 2969248110027757063383897408405693855178825849513447429, 393857404710791046346171722305118612004983448537793626144,
  1440004043408872312837
]

private theorem localCoverage833 :
    indexedCliqueCoverage localPlan833 localIndex833 4434162633351 35184099224511 localTags833 = true := by decide +kernel

theorem localCovered833 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162633351 x) (upper : packedSubset x 35184099224511)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan833 localIndex833 localIndexSound833
    localCoverage833 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows833 kept (equal rfl ▸ correct) noClique absent

private def localKeys834 : List Nat := []

private def localRows834 : List SemanticReceipt := []

private theorem alignedRows834 :
    localRows834.map SemanticReceipt.core = localKeys834.map (fun c => c % 2^36) := by rfl

private def localPlan834 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide),
  batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[42]'(by decide), batch2[43]'(by decide),
  batch2[44]'(by decide), batch2[47]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch5[29]'(by decide),
  batch5[35]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch8[48]'(by decide),
  batch8[49]'(by decide), batch8[50]'(by decide), batch9[31]'(by decide), batch9[42]'(by decide), batch9[56]'(by decide), batch10[0]'(by decide),
  batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide), batch12[24]'(by decide), batch13[9]'(by decide),
  batch13[15]'(by decide), batch13[61]'(by decide), batch13[63]'(by decide), batch14[21]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide),
  batch15[23]'(by decide), batch15[60]'(by decide), batch16[1]'(by decide), batch17[1]'(by decide), batch17[57]'(by decide), batch17[61]'(by decide),
  batch22[60]'(by decide), batch25[21]'(by decide), batch26[26]'(by decide), batch28[0]'(by decide), batch29[27]'(by decide), batch33[0]'(by decide),
  batch33[37]'(by decide), batch33[61]'(by decide), batch46[56]'(by decide), batch50[12]'(by decide), batch56[45]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys834.contains
  exactCore := true

private def localIndex834 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276639, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276655, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615276663, 3, [3, 4, 8, 9], 24⟩, ⟨4433615276879, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩,
  ⟨4433623665231, 3, [3, 4, 8, 9], 27⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩, ⟨4434160534103, 3, [0, 3, 8, 9], 36⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩,
  ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩,
  ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450795145807, 3, [3, 4, 7, 8], 33⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩,
  ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩, ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩,
  ⟨4434219254359, 3, [3, 4, 5, 6], 27⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4433690774135, 3, [3, 4, 6, 8], 39⟩, ⟨4434219256423, 3, [3, 4, 6, 8], 31⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound834 : checkSeedIndex localPlan834 localIndex834 = true :=
  index_of_summary_map localPlan834 (by decide +kernel)

private def localTags834 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 397784406996931566440065438939865087048345201620469940255, 2490341791983227017628437837893593568261337677144330293, 2975241819810710143903554392590992644548126751827427359,
  1819864762099023245007868630910930503022846104302911520, 396156146560454432706142820553520420670483832427330994200, 1724076483106915375853863653472557806512557846393983014, 396539276292077482028109144607225307785237639510292430867,
  1819864762099028008966194334870011599582562477020549162, 396251928993460894457197544133737505711822251100185624600, 1819864762097626385933194018066148166756834266872549412, 396156146560454432025578086711643493743734617563794571288,
  478910702594063286574029949782517314761053645186207780, 3448164658739854662753715032651046163324459491512877102, 394527830588899862416238358721902239611702643977441841178, 3448164658739854662753715032651046163324459491512877061,
  395964580234544138196193953969307240530774978011865288721, 2490341791983227017628437842856233910214444911453933599, 397688624564148111460420902442405019646971420702012342303, 2394559359065967566777140790246541332080536382866722865,
  395485669531750787222984537701233537068382972099723984922, 2298771080231360411963255189326991305057664831248011319, 395773018291691976480125541302197101971873114488875647001, 478910702594044550103316859990990034804821787512606751,
  3448164658739854662753715032651046163324459491512877102, 394527830588899862416238358721902239611702643977441841178, 3448164658739854662753715032651046163324459491512877061, 395964580234544138196193953969307240530774978011865288731,
  2490341791983227017628437842856233910214444911453933599, 397688623102646474129517984238731067263064932708652154911, 2394559359065967566777140790246541811695882299314999345, 392899583306472684948264350917407361400291719788059623450,
  2490341791983227017628437842841726579005755513441226807, 397592807055258458303334200440764476022373622767486500895, 5625290284449040523542405648406
]

private theorem localCoverage834 :
    indexedCliqueCoverage localPlan834 localIndex834 4434162633287 35184099224575 localTags834 = true := by decide +kernel

theorem localCovered834 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162633287 x) (upper : packedSubset x 35184099224575)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan834 localIndex834 localIndexSound834
    localCoverage834 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows834 kept (equal rfl ▸ correct) noClique absent

private def localKeys835 : List Nat := []

private def localRows835 : List SemanticReceipt := []

private theorem alignedRows835 :
    localRows835.map SemanticReceipt.core = localKeys835.map (fun c => c % 2^36) := by rfl

private def localPlan835 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[23]'(by decide), batch0[24]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch0[62]'(by decide),
  batch1[48]'(by decide), batch1[53]'(by decide), batch3[58]'(by decide), batch4[35]'(by decide), batch5[31]'(by decide), batch5[32]'(by decide),
  batch6[26]'(by decide), batch8[7]'(by decide), batch9[26]'(by decide), batch9[36]'(by decide), batch9[38]'(by decide), batch9[51]'(by decide),
  batch9[56]'(by decide), batch10[46]'(by decide), batch11[31]'(by decide), batch12[23]'(by decide), batch12[24]'(by decide), batch13[9]'(by decide),
  batch13[15]'(by decide), batch13[21]'(by decide), batch13[35]'(by decide), batch13[61]'(by decide), batch13[63]'(by decide), batch14[49]'(by decide),
  batch15[2]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide), batch16[42]'(by decide), batch16[52]'(by decide), batch17[9]'(by decide),
  batch17[10]'(by decide), batch17[51]'(by decide), batch17[55]'(by decide), batch17[61]'(by decide), batch29[27]'(by decide), batch32[6]'(by decide),
  batch32[16]'(by decide), batch32[18]'(by decide), batch33[53]'(by decide), batch33[61]'(by decide), batch36[38]'(by decide), batch36[51]'(by decide),
  batch50[26]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys835.contains
  exactCore := true

private def localIndex835 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434154246695, 3, [0, 3, 8, 9], 25⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433086794255, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩,
  ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434171023895, 3, [3, 4, 6, 8], 35⟩,
  ⟨4434177313295, 3, [3, 4, 6, 8], 35⟩, ⟨4434177313319, 3, [3, 4, 6, 8], 35⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4437382021671, 2, [1, 3, 5, 7, 8], 25⟩, ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩,
  ⟨4434221353511, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound835 : checkSeedIndex localPlan835 localIndex835 = true :=
  index_of_summary_map localPlan835 (by decide +kernel)

private def localTags835 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 2969248201885919333168853390447408832062021030123798561, 396443496782343301101893598009321942625075726039879057440, 392995323264318818537763849774084249460525821057081479208,
  393755625646046499023187150154445712771988715584062689315, 1724076483108313255952174349282824494625742969473536007, 395485616916976822923962380467740046810016645642913841171, 392324859388193266824037909357075654626416949107430461469,
  2969248110027757063384221615032388582220949161024229382, 2496298963913032989904544948078191994069031835857387552, 392803778950830166653592521837892935707415432317361979423, 3160818821779622307883271846162057882137283610777554956,
  3065036388863763140239827867107554136804035996294578210, 393665838384525324181715002104072127799838284832363905057, 395485616916976822923962380467740046810016645642913841171, 392324859388193266824037909357075654626405971583338876957,
  1724076483106915375838286683625269203147178100460949510, 395773013906605863544702258433660290312325425028369219603, 395964527528739928877221474324448642639813618070587969568, 2969248110027757063384220743523809869580157276288585762,
  2496310655970732787258162031208701811700709108284981280, 393570029644244085339806755379332953860159951049897017375, 3160818821779622307883271846162057882137283640841932812, 3065036388863763480527386767994320259284511302296535074,
  392612249161703964007967069756216065045112683018953293857, 395677189089895813640790825663653843007496290371160768531, 392995313033807357221443422348290420447694244850009903135, 1819864762097626385896846910099962946903414912097062946,
  395102541261092760126427541093629329017166537857967915032, 392899530691631831004291486120574685753024150879251730456, 3065036388862362857052744228567334715518198966346321949, 2969248200926986949334092625388561990778888953532645409,
  393474223827322927638295461189701971097841383851784470560, 270852100099
]

private theorem localCoverage835 :
    indexedCliqueCoverage localPlan835 localIndex835 4434162637319 35184099228223 localTags835 = true := by decide +kernel

theorem localCovered835 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162637319 x) (upper : packedSubset x 35184099228223)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan835 localIndex835 localIndexSound835
    localCoverage835 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows835 kept (equal rfl ▸ correct) noClique absent

private def localKeys836 : List Nat := []

private def localRows836 : List SemanticReceipt := []

private theorem alignedRows836 :
    localRows836.map SemanticReceipt.core = localKeys836.map (fun c => c % 2^36) := by rfl

private def localPlan836 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch1[53]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch5[36]'(by decide),
  batch8[49]'(by decide), batch8[50]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[26]'(by decide),
  batch9[36]'(by decide), batch9[38]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch11[31]'(by decide), batch12[5]'(by decide),
  batch12[23]'(by decide), batch13[15]'(by decide), batch13[63]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide),
  batch16[2]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide), batch17[57]'(by decide), batch23[10]'(by decide), batch29[27]'(by decide),
  batch31[40]'(by decide), batch32[36]'(by decide), batch32[37]'(by decide), batch33[53]'(by decide), batch33[61]'(by decide), batch49[51]'(by decide),
  batch50[26]'(by decide), batch56[45]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys836.contains
  exactCore := true

private def localIndex836 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623665423, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434154246695, 3, [0, 3, 8, 9], 25⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩,
  ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩, ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4433114059559, 3, [3, 5, 6, 8], 31⟩,
  ⟨4434221353511, 3, [3, 4, 6, 8], 31⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound836 : checkSeedIndex localPlan836 localIndex836 = true :=
  index_of_summary_map localPlan836 (by decide +kernel)

private def localTags836 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395198325156202982412559975792975152070178320249048399905, 3065036388862362857052744223633632370134438267415302173, 393761606202069396698891676006841241433454541323624382497,
  3160818821779622307883271846162057882137283580712783883, 393378457471302794898533417553556714052945057143480123426, 3065036388862362857052744223633632370134420636574355465, 393665823769285942399817066519636095347985789267524845601,
  3160818821779622307883271846162057882137283589302652929, 392420646296737676626245560973331447062739911023238840354, 3160818821779622307883271846162057882137265992822951944, 392420646296737676285958001755533239845916595507423346722,
  270851837960
]

private theorem localCoverage836 :
    indexedCliqueCoverage localPlan836 localIndex836 4434162637575 35184099228479 localTags836 = true := by decide +kernel

theorem localCovered836 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162637575 x) (upper : packedSubset x 35184099228479)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan836 localIndex836 localIndexSound836
    localCoverage836 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows836 kept (equal rfl ▸ correct) noClique absent

private def localKeys837 : List Nat := []

private def localRows837 : List SemanticReceipt := []

private theorem alignedRows837 :
    localRows837.map SemanticReceipt.core = localKeys837.map (fun c => c % 2^36) := by rfl

private def localPlan837 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide),
  batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch3[61]'(by decide), batch5[31]'(by decide),
  batch5[32]'(by decide), batch5[59]'(by decide), batch5[63]'(by decide), batch6[63]'(by decide), batch9[26]'(by decide), batch9[36]'(by decide),
  batch9[38]'(by decide), batch10[52]'(by decide), batch11[31]'(by decide), batch12[23]'(by decide), batch13[15]'(by decide), batch13[63]'(by decide),
  batch14[21]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide), batch25[22]'(by decide),
  batch28[0]'(by decide), batch29[5]'(by decide), batch29[27]'(by decide), batch31[36]'(by decide), batch33[53]'(by decide), batch33[61]'(by decide),
  batch46[20]'(by decide), batch49[48]'(by decide), batch50[26]'(by decide), batch55[8]'(by decide), batch56[45]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys837.contains
  exactCore := true

private def localIndex837 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434154246695, 3, [0, 3, 8, 9], 25⟩,
  ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩,
  ⟨4433650928279, 3, [3, 5, 6, 8], 31⟩, ⟨4434185702055, 3, [3, 5, 6, 8], 39⟩, ⟨4434221353511, 3, [3, 4, 6, 8], 31⟩, ⟨4434160546327, 3, [0, 3, 4, 8], 39⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound837 : checkSeedIndex localPlan837 localIndex837 = true :=
  index_of_summary_map localPlan837 (by decide +kernel)

private def localTags837 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 395868796339502217088977505351835611425305952056672059424, 2969248110027757063383897408405693855173477945216864289, 395773009522169243181714475192706393855606863341537001504,
  3065036388862362857052744223633632371289330083974615054, 393570039874978550364949336610840553136634033543690977313, 2969248110027757063383897408405693854016615786639659024, 393761610585972190612955073396924368358372797335845535776,
  3065036388862362857052744223633632371286515304141950981, 392803771643544979624651876520508375500551117714604818465, 3065036388862362857052744223633632370134438340429287428, 392803771643522678879453345897366839634704516763422425121,
  1881585646201865441284
]

private theorem localCoverage837 :
    indexedCliqueCoverage localPlan837 localIndex837 4434162637447 35184099228607 localTags837 = true := by decide +kernel

theorem localCovered837 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162637447 x) (upper : packedSubset x 35184099228607)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan837 localIndex837 localIndexSound837
    localCoverage837 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows837 kept (equal rfl ▸ correct) noClique absent

private def localKeys838 : List Nat := []

private def localRows838 : List SemanticReceipt := []

private theorem alignedRows838 :
    localRows838.map SemanticReceipt.core = localKeys838.map (fun c => c % 2^36) := by rfl

private def localPlan838 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[42]'(by decide), batch2[43]'(by decide), batch2[47]'(by decide),
  batch2[51]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch5[29]'(by decide), batch5[31]'(by decide),
  batch5[35]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch8[48]'(by decide),
  batch8[50]'(by decide), batch9[26]'(by decide), batch9[31]'(by decide), batch9[56]'(by decide), batch10[0]'(by decide), batch10[52]'(by decide),
  batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide), batch12[24]'(by decide), batch13[15]'(by decide), batch13[63]'(by decide),
  batch14[21]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide), batch15[60]'(by decide), batch16[1]'(by decide),
  batch17[1]'(by decide), batch17[57]'(by decide), batch17[61]'(by decide), batch23[10]'(by decide), batch25[21]'(by decide), batch25[26]'(by decide),
  batch28[0]'(by decide), batch29[27]'(by decide), batch30[32]'(by decide), batch33[0]'(by decide), batch33[53]'(by decide), batch33[61]'(by decide),
  batch46[56]'(by decide), batch49[44]'(by decide), batch50[12]'(by decide), batch55[8]'(by decide), batch56[45]'(by decide), batch56[60]'(by decide),
  batch57[2]'(by decide), batch57[5]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys838.contains
  exactCore := true

private def localIndex838 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276639, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276655, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276879, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433623665231, 3, [3, 4, 8, 9], 27⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450795145807, 3, [3, 4, 7, 8], 33⟩,
  ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩, ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩,
  ⟨4433690774135, 3, [3, 4, 6, 8], 39⟩, ⟨4433111960167, 3, [3, 5, 6, 8], 35⟩, ⟨4434219256423, 3, [3, 4, 6, 8], 31⟩, ⟨4434160546327, 3, [0, 3, 4, 8], 39⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩, ⟨4433617382023, 3, [0, 3, 4, 8], 37⟩,
  ⟨4434154251015, 3, [0, 3, 4, 8], 39⟩, ⟨4434160542279, 3, [2, 3, 4, 8], 39⟩
]

private theorem localIndexSound838 : checkSeedIndex localPlan838 localIndex838 = true :=
  index_of_summary_map localPlan838 (by decide +kernel)

private def localTags838 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 397688624564594125683821589400336452704537874983190265887, 2490341791983227017628437837893593568261056189282652211, 397305499217363098658470127959110962977858284250850131999,
  2969248110027757063383897408405769560610030523539263535, 396730845542462907209876987625947775459343921010245173280, 2490341791983227017628437837893517659919044348338573332, 397401284573149828640197678261002685669337153303125950495,
  2969248110027757063383897408405769818864728935960481814, 394432103692688011658163741367206585274419449519944040480, 2969248110027757063383897408405693855185581300494045205, 394432102231164073582057100164283848072967252305525145632,
  1819864762097640316148803026286216837390683693205622804, 395964583156522969993486490849712573539674161317928304664, 1819864762097626386125308922658176065767280544864735290, 395868799262037167913621343558629093403204689601196785688,
  2298771080231360433329876289378436024152866469896392739, 395677232935816044198204951913672311310001122219398922265, 1819864762097626364566893079032721921451102218462040094, 396060362667105971693944037331101433336290894033318379544,
  1724076483106940216627610084540568645899831675270991906, 396156083716083348554295626668976771359577195647363186707, 287354607644012173144772795229366273743116022310899749, 3160818821779622307883271846162057882137266168646664196,
  397018153380893491205010959368350254862608837178334380066, 3160818821779622307883271846162057882137265992824262671, 394719398377403151947527186410152508138813304865575665698, 3256601254607680139049144342970379946981235082940452878,
  393665814999941617104791969523050496135139225083441119268, 3160818821779622307883271846162057882137265992552943664, 392612193624128839183027061830570837299383079590814810146, 3256601254607680139049144342970379946981235082940583938,
  392516411190921659836399049123639641479869872962847965220, 438091583536
]

private theorem localCoverage838 :
    indexedCliqueCoverage localPlan838 localIndex838 4434162637383 35184099228671 localTags838 = true := by decide +kernel

theorem localCovered838 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162637383 x) (upper : packedSubset x 35184099228671)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan838 localIndex838 localIndexSound838
    localCoverage838 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows838 kept (equal rfl ▸ correct) noClique absent

private def localKeys839 : List Nat := []

private def localRows839 : List SemanticReceipt := []

private theorem alignedRows839 :
    localRows839.map SemanticReceipt.core = localKeys839.map (fun c => c % 2^36) := by rfl

private def localPlan839 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch3[60]'(by decide), batch4[14]'(by decide),
  batch5[32]'(by decide), batch7[27]'(by decide), batch8[7]'(by decide), batch9[14]'(by decide), batch9[24]'(by decide), batch9[34]'(by decide),
  batch9[38]'(by decide), batch9[48]'(by decide), batch9[49]'(by decide), batch9[56]'(by decide), batch10[46]'(by decide), batch11[31]'(by decide),
  batch12[23]'(by decide), batch12[24]'(by decide), batch13[9]'(by decide), batch13[21]'(by decide), batch13[61]'(by decide), batch13[62]'(by decide),
  batch13[63]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide), batch16[42]'(by decide), batch16[52]'(by decide),
  batch17[9]'(by decide), batch17[10]'(by decide), batch17[55]'(by decide), batch17[61]'(by decide), batch29[50]'(by decide), batch31[21]'(by decide),
  batch32[14]'(by decide), batch33[52]'(by decide), batch36[34]'(by decide), batch36[38]'(by decide), batch36[48]'(by decide), batch47[16]'(by decide),
  batch49[27]'(by decide), batch49[40]'(by decide), batch50[27]'(by decide), batch50[28]'(by decide), batch50[43]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys839.contains
  exactCore := true

private def localIndex839 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615537687, 3, [4, 7, 8, 9], 29⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433648829975, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433615537703, 3, [4, 7, 8, 9], 24⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433080501799, 3, [3, 4, 8, 9], 29⟩,
  ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4434160535055, 3, [2, 3, 8, 9], 25⟩, ⟨4434160535063, 3, [3, 4, 8, 9], 27⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩,
  ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩,
  ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4434152932879, 3, [3, 4, 5, 7], 43⟩, ⟨4433087317519, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434177312279, 3, [3, 4, 6, 8], 35⟩, ⟨4433147610663, 3, [3, 4, 6, 8], 29⟩, ⟨4437912601103, 2, [2, 3, 5, 7, 8], 25⟩, ⟨4437382021671, 2, [1, 3, 5, 7, 8], 25⟩, ⟨4437943797263, 3, [2, 3, 5, 8], 39⟩, ⟨4433715938839, 3, [3, 4, 6, 8], 33⟩,
  ⟨4434171020839, 3, [3, 4, 6, 8], 35⟩, ⟨4434177312271, 3, [3, 4, 6, 8], 35⟩, ⟨4433153902111, 3, [3, 4, 6, 8], 33⟩, ⟨4433153902127, 3, [3, 4, 6, 8], 33⟩, ⟨4433684481559, 3, [3, 4, 6, 8], 29⟩
]

private theorem localIndexSound839 : checkSeedIndex localPlan839 localIndex839 = true :=
  index_of_summary_map localPlan839 (by decide +kernel)

private def localTags839 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 2969248201640610115111953892635594128588550968268947489, 396347699734454261665633374306267372196273432489858498592, 392612200840603983654077181220981504880904155932468121610,
  393180939818221790701302770019264346772790611664105508894, 1724076483108311894666940136614174407400479703877685251, 395006712060545435636519519514321718063226383113255387155, 392324855003688354831329154746021156477568453076701155353,
  2969248110027757063384220901972881269402761001426292738, 2496293117839579729264676075646984812303649163150688288, 392420650681019578104349821106289470670640855635556565023, 3160818821779622307883271846162057882137283589302456356,
  3065036388863760758247681896132569500669312855626219554, 392803802335213171787920763340001362342102164108187140129, 395006712060322428184534213282906360880499899498195582995, 392324850619183442838620400134966658328706727734951612441,
  1724076483106915375812324486308146582508417640163774466, 395294103203989520972059479680370344954221896982932750355, 394910976396217174969725522634351944029769391943221448731, 394910973473191599562721155603840742878930686707728846871,
  396156123177074963849249081047706789211154495987053170711, 3448164658739854662753715032651046163324477156983771155, 3256601254607680139049467519591066792063901760489590797, 1251160952288088159270563983063168405334073473801977892,
  392612203763607258315883017628351170313470195244333203474, 393372501760830026808597563397658135808124579602279043102, 2490341791983227038854874216754457351785721225600110595, 393091118942029154819587288198426641674256643058537857055,
  394048957884835474052444161062934941581769471694678720538, 2969248110027757063383897408405693855171789005162942472, 2496355962409984958090158834094791778494191031636000800, 396251889533251202485841280543593477561964492413057630239,
  392702034961701200433065786573279799759915476177666773028, 3448164658739854662753715037573867530685248966353489920, 92166082204170698100949582757324058323722478555140
]

private theorem localCoverage839 :
    indexedCliqueCoverage localPlan839 localIndex839 4434162632199 35184099223103 localTags839 = true := by decide +kernel

theorem localCovered839 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162632199 x) (upper : packedSubset x 35184099223103)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan839 localIndex839 localIndexSound839
    localCoverage839 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows839 kept (equal rfl ▸ correct) noClique absent

private def localKeys840 : List Nat := []

private def localRows840 : List SemanticReceipt := []

private theorem alignedRows840 :
    localRows840.map SemanticReceipt.core = localKeys840.map (fun c => c % 2^36) := by rfl

private def localPlan840 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch4[14]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch8[49]'(by decide),
  batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch9[32]'(by decide), batch9[34]'(by decide),
  batch9[38]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch10[37]'(by decide), batch11[31]'(by decide), batch12[5]'(by decide),
  batch12[23]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide), batch13[62]'(by decide), batch13[63]'(by decide), batch14[49]'(by decide),
  batch15[22]'(by decide), batch15[23]'(by decide), batch16[42]'(by decide), batch17[2]'(by decide), batch17[9]'(by decide), batch17[57]'(by decide),
  batch31[21]'(by decide), batch31[38]'(by decide), batch32[32]'(by decide), batch32[33]'(by decide), batch33[11]'(by decide), batch33[39]'(by decide),
  batch33[52]'(by decide), batch50[4]'(by decide), batch56[45]'(by decide), batch56[46]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys840.contains
  exactCore := true

private def localIndex840 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080501799, 3, [3, 4, 8, 9], 29⟩,
  ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩,
  ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩,
  ⟨4433087317519, 3, [3, 5, 7, 8], 41⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4434185701143, 3, [3, 5, 6, 8], 39⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433147610663, 3, [3, 4, 6, 8], 29⟩, ⟨4434219255599, 3, [3, 4, 6, 8], 31⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩, ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound840 : checkSeedIndex localPlan840 localIndex840 = true :=
  index_of_summary_map localPlan840 (by decide +kernel)

private def localTags840 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395294103204503825804313267186666031753624312591474098209, 3065036388862362857052744223633632370134438263120203785, 393665825230809880135636148425526417672743426171433254945,
  3160818821779622307883271846162057882137283580712652802, 392516427268064095765368663147435502246240360114002591778, 3065036388862362857052744223633632370134420636574158855, 393755619799974435837247779614465128791550311195457224737,
  2394559359065967566777465313754377859821227255297806375, 393953176913486753827824584612632816724977390326791471130, 2394559359065967566777140795199510064551845710973177893, 393857372558134137394244406268942927331346755192323244058,
  4996330909928770940468996345891
]

private theorem localCoverage840 :
    indexedCliqueCoverage localPlan840 localIndex840 4434162632455 35184099223359 localTags840 = true := by decide +kernel

theorem localCovered840 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162632455 x) (upper : packedSubset x 35184099223359)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan840 localIndex840 localIndexSound840
    localCoverage840 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows840 kept (equal rfl ▸ correct) noClique absent

private def localKeys841 : List Nat := []

private def localRows841 : List SemanticReceipt := []

private theorem alignedRows841 :
    localRows841.map SemanticReceipt.core = localKeys841.map (fun c => c % 2^36) := by rfl

private def localPlan841 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch4[14]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch5[47]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch8[50]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch9[32]'(by decide),
  batch9[34]'(by decide), batch9[38]'(by decide), batch9[44]'(by decide), batch9[49]'(by decide), batch10[37]'(by decide), batch10[52]'(by decide),
  batch10[55]'(by decide), batch11[31]'(by decide), batch12[23]'(by decide), batch13[9]'(by decide), batch13[12]'(by decide), batch13[45]'(by decide),
  batch13[61]'(by decide), batch13[63]'(by decide), batch14[49]'(by decide), batch14[52]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide),
  batch17[9]'(by decide), batch20[43]'(by decide), batch25[9]'(by decide), batch25[24]'(by decide), batch28[0]'(by decide), batch31[21]'(by decide),
  batch31[36]'(by decide), batch32[33]'(by decide), batch33[10]'(by decide), batch33[39]'(by decide), batch33[52]'(by decide), batch33[59]'(by decide),
  batch49[43]'(by decide), batch50[4]'(by decide), batch50[5]'(by decide), batch50[27]'(by decide), batch50[31]'(by decide), batch56[45]'(by decide),
  batch56[46]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys841.contains
  exactCore := true

private def localIndex841 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩,
  ⟨4433080501799, 3, [3, 4, 8, 9], 29⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4434160535063, 3, [3, 4, 8, 9], 27⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437977350799, 3, [3, 6, 7, 8], 31⟩,
  ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩, ⟨4433634149015, 3, [3, 5, 6, 8], 31⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433087317519, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4434194088591, 3, [3, 5, 6, 8], 35⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4433147610663, 3, [3, 4, 6, 8], 29⟩, ⟨4434219254415, 3, [3, 4, 5, 6], 27⟩,
  ⟨4434185701031, 3, [3, 5, 6, 8], 39⟩, ⟨4434219255599, 3, [3, 4, 6, 8], 31⟩, ⟨4434219255463, 3, [3, 4, 6, 8], 31⟩, ⟨4433153902111, 3, [3, 4, 6, 8], 33⟩, ⟨4434227644055, 3, [3, 4, 6, 8], 31⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩,
  ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound841 : checkSeedIndex localPlan841 localIndex841 = true :=
  index_of_summary_map localPlan841 (by decide +kernel)

private def localTags841 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 396922398715972114649532737477494315578875619474826919968, 2969248110027757063383897408405693855173759445962330154, 396060378743222574386067660437920642257473257228086607904,
  3065036388862362857052744223633632371288767138315636774, 393474273519047618904678618541985498948786356902724501537, 2969248110027757063383897408405693854016615700740378632, 3065036479716993634603213847594064361869258340341710880,
  2298771080231360433210452510913527317042954114441220143, 397401284572503095800002433813871178572402138038683697177, 2298771080231360411963573686513702279662987659894198276, 395294101742310859247172971515940959603652768491797872665,
  4405931987586821124263501281686604544494143567018790916, 394042968559958853184129340222036320295581872909309837325, 484919027437969707483614573880244093471589014752727047, 393180939818221790701302770019264271379796332153081561101,
  7476916779034645942413674266199979992814967937059459072, 3256601254607680139049144342970379946981235082668605444, 395485648979181907649066630544917305341500558430885183524, 2394559359065967566777464996836892302396788468409962525,
  392708046209258478314552866094863118265737947020112363546, 2394559359065967566777140795241822394453351719137644593, 392708014056200156289458980575678753709352982501763514394, 6184765436827146863175975505965
]

private theorem localCoverage841 :
    indexedCliqueCoverage localPlan841 localIndex841 4434162632327 35184099223487 localTags841 = true := by decide +kernel

theorem localCovered841 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162632327 x) (upper : packedSubset x 35184099223487)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan841 localIndex841 localIndexSound841
    localCoverage841 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows841 kept (equal rfl ▸ correct) noClique absent

private def localKeys842 : List Nat := []

private def localRows842 : List SemanticReceipt := []

private theorem alignedRows842 :
    localRows842.map SemanticReceipt.core = localKeys842.map (fun c => c % 2^36) := by rfl

private def localPlan842 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[10]'(by decide), batch3[56]'(by decide), batch4[14]'(by decide),
  batch5[59]'(by decide), batch5[60]'(by decide), batch8[41]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide),
  batch9[9]'(by decide), batch9[10]'(by decide), batch9[24]'(by decide), batch9[32]'(by decide), batch9[44]'(by decide), batch9[48]'(by decide),
  batch9[56]'(by decide), batch10[0]'(by decide), batch10[1]'(by decide), batch10[37]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide),
  batch12[4]'(by decide), batch12[5]'(by decide), batch12[24]'(by decide), batch13[9]'(by decide), batch13[45]'(by decide), batch13[61]'(by decide),
  batch13[62]'(by decide), batch13[63]'(by decide), batch14[49]'(by decide), batch14[52]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide),
  batch15[60]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[10]'(by decide), batch17[57]'(by decide), batch17[61]'(by decide),
  batch25[24]'(by decide), batch26[6]'(by decide), batch28[0]'(by decide), batch31[21]'(by decide), batch31[37]'(by decide), batch32[31]'(by decide),
  batch33[10]'(by decide), batch33[11]'(by decide), batch33[39]'(by decide), batch33[52]'(by decide), batch33[59]'(by decide), batch49[55]'(by decide),
  batch50[3]'(by decide), batch50[27]'(by decide), batch50[30]'(by decide), batch56[45]'(by decide), batch56[46]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys842.contains
  exactCore := true

private def localIndex842 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615275607, 3, [3, 4, 8, 9], 27⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433078404711, 3, [3, 4, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4434160535055, 3, [2, 3, 8, 9], 25⟩,
  ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437977350799, 3, [3, 6, 7, 8], 31⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩,
  ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩,
  ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4433648830039, 3, [3, 5, 6, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433087317519, 3, [3, 5, 7, 8], 41⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433111959143, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434194088591, 3, [3, 5, 6, 8], 35⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4433147610663, 3, [3, 4, 6, 8], 29⟩, ⟨4434219254415, 3, [3, 4, 5, 6], 27⟩, ⟨4433120347727, 3, [3, 5, 6, 8], 31⟩,
  ⟨4434219255399, 3, [3, 4, 6, 8], 31⟩, ⟨4433153902111, 3, [3, 4, 6, 8], 33⟩, ⟨4434219255383, 3, [3, 4, 6, 8], 31⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩, ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound842 : checkSeedIndex localPlan842 localIndex842 = true :=
  index_of_summary_map localPlan842 (by decide +kernel)

private def localTags842 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 397784404073883689947569789613085984922238146423981867039, 2490341791983227017628437837893593420688229374958833717, 398263307468858040713936866915763908405964504360172912671,
  2969248110027757063383897408405769468375184194954661937, 397018200148366059953413918997067371078596411438886092832, 2490341791983227017628437837893517659907222382135939085, 2975243281334648560297758457791696664880871573559443487,
  397305541600843688206688266724053253797629159983387050016, 3160818821779622307883271846162057882137283666612719667, 394240500828524555527254915307341299349182795832573034530, 3160818821779622307883271846162057882137265992822099986,
  393378454548678642433076376731930400359695781584055828514, 2394559359065967566777144038602337396336324153029693450, 395198366078338039165539211467657106772927733306417414170, 2394559359065967566777140795211599562558761237229146172,
  395102547107946748677700166841282470560951745460230357018, 2490341791983227017628437842848980263052622163654807608, 397688621641122535372846609273148685335198070635377983519, 2394559359065967566777140790246541184505176259392507953,
  395294148511166095635772924036698828872197232462407860250, 393857366712752008936477169452760248265052358413918404639, 3256601254607680139049144342970379946981235082668605517, 393282670653568418807227829532360924417103794520778670116,
  2394559359065967566777144038602337396336323916542578705, 395198366078338039165539211467657106772927733306417414170, 2394559359065967566777140795211599562558761237229146172, 395102547107946748677700166841282470560951745460230357018,
  2490341791983227017628437842848980263052622163654742078, 398071744064837370256533277826251429914819735759991341087, 2394559359065967566777140790246541793247730691807645744, 392708062285910293425676150470386305025808741372125970458,
  392420628759164033010819894238209659763026658240883589151, 393659844674742380969539753465248742999677188128763936781, 7189632324987082394137917929617406210032461055686676486, 71
]

private theorem localCoverage842 :
    indexedCliqueCoverage localPlan842 localIndex842 4434162632263 35184099223551 localTags842 = true := by decide +kernel

theorem localCovered842 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162632263 x) (upper : packedSubset x 35184099223551)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan842 localIndex842 localIndexSound842
    localCoverage842 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows842 kept (equal rfl ▸ correct) noClique absent

private def localKeys843 : List Nat := []

private def localRows843 : List SemanticReceipt := []

private theorem alignedRows843 :
    localRows843.map SemanticReceipt.core = localKeys843.map (fun c => c % 2^36) := by rfl

private def localPlan843 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch3[60]'(by decide),
  batch4[14]'(by decide), batch5[31]'(by decide), batch5[32]'(by decide), batch8[7]'(by decide), batch9[14]'(by decide), batch9[15]'(by decide),
  batch9[24]'(by decide), batch9[25]'(by decide), batch9[34]'(by decide), batch9[38]'(by decide), batch9[48]'(by decide), batch9[56]'(by decide),
  batch10[46]'(by decide), batch11[31]'(by decide), batch12[23]'(by decide), batch12[24]'(by decide), batch13[9]'(by decide), batch13[21]'(by decide),
  batch13[61]'(by decide), batch13[62]'(by decide), batch13[63]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide),
  batch16[42]'(by decide), batch16[52]'(by decide), batch17[9]'(by decide), batch17[10]'(by decide), batch17[51]'(by decide), batch17[55]'(by decide),
  batch17[61]'(by decide), batch31[61]'(by decide), batch32[6]'(by decide), batch33[52]'(by decide), batch33[53]'(by decide), batch34[0]'(by decide),
  batch36[34]'(by decide), batch36[38]'(by decide), batch36[48]'(by decide), batch36[49]'(by decide), batch49[27]'(by decide), batch49[29]'(by decide),
  batch50[25]'(by decide), batch50[55]'(by decide), batch50[57]'(by decide), batch56[45]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys843.contains
  exactCore := true

private def localIndex843 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615537687, 3, [4, 7, 8, 9], 29⟩,
  ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433615537703, 3, [4, 7, 8, 9], 24⟩, ⟨4433615540751, 3, [4, 7, 8, 9], 24⟩,
  ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4433080501799, 3, [3, 4, 8, 9], 29⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4434160535055, 3, [2, 3, 8, 9], 25⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩,
  ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩,
  ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4433095447047, 3, [4, 6, 7, 8], 33⟩, ⟨4434171023895, 3, [3, 4, 6, 8], 35⟩, ⟨4433147610663, 3, [3, 4, 6, 8], 29⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4433153905167, 3, [3, 4, 6, 8], 29⟩,
  ⟨4437912601103, 2, [2, 3, 5, 7, 8], 25⟩, ⟨4437382021671, 2, [1, 3, 5, 7, 8], 25⟩, ⟨4437943797263, 3, [2, 3, 5, 8], 39⟩, ⟨4437943797287, 3, [3, 6, 7, 8], 35⟩, ⟨4434171020839, 3, [3, 4, 6, 8], 35⟩, ⟨4434171023887, 3, [3, 4, 6, 8], 35⟩,
  ⟨4433147613743, 3, [3, 4, 6, 8], 33⟩, ⟨4433179067943, 3, [3, 4, 6, 8], 33⟩, ⟨4433179070991, 3, [3, 4, 6, 8], 33⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound843 : checkSeedIndex localPlan843 localIndex843 = true :=
  index_of_summary_map localPlan843 (by decide +kernel)

private def localTags843 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 2969248201685212286084133732971405045755616491552768033, 396730841157734991167959864687315276846681203825325441056, 392707983273409739038627496113863231921163346783537139724,
  393659844674742380969539753465248818429565518827354853408, 1724076483108312915524425097008239769993518338386432004, 395198274002997566527424598530724756683270186972986474515, 392324855003688354831329154746021156477566764235430957083,
  2969248110027757063384220981203461616860146755333459971, 2496294579385819571422141040603673983701291796017512480, 392516434575371572990770041587875772543925722854610436127, 3160818821779622307883271846162057882137283597892456485,
  3065036388863761779105167728036422520168939093441642530, 392899586229498264438750584407477916916726291926140190753, 395198274002952965037027537284441685246724890249974513683, 392324852080685080169523318338651491044990028874450931739,
  1724076483106915375822709159254587696296737887793909763, 395485666608166296645852783131873573473275204113656184851, 395677202152847222687114302701075952263280214452167315485, 2969248110027757063384221535811479733555045337071947807,
  2496304809941888843514986041956458950368908474828521504, 393186904297927388867589857586227765175120924856759091231, 3160818821779622307883271846162057882137283636547620901, 3065036388863764501369297373107936874116997589080735778,
  393474283749514477709822383500924333208719313432272306209, 395389841791768457174720779085848626224263146517531459603, 392707989119416288362239168928602562787443860887522906140, 1819864762097626385891655326325113819357030794525413407,
  394910974933979611005576892341365651830241314204592701464, 392612187777786379078944887922408609935913582361180311578, 3065036388862362857052744228570961437635684728540106779, 2969248200860084373450941379707004738971412766212096033,
  395868743725398665901280341433088274742486251490672443424, 270851903494
]

private theorem localCoverage843 :
    indexedCliqueCoverage localPlan843 localIndex843 4434162636295 35184099227199 localTags843 = true := by decide +kernel

theorem localCovered843 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162636295 x) (upper : packedSubset x 35184099227199)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan843 localIndex843 localIndexSound843
    localCoverage843 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows843 kept (equal rfl ▸ correct) noClique absent

private def localKeys844 : List Nat := []

private def localRows844 : List SemanticReceipt := []

private theorem alignedRows844 :
    localRows844.map SemanticReceipt.core = localKeys844.map (fun c => c % 2^36) := by rfl

private def localPlan844 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch4[14]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch8[46]'(by decide),
  batch8[49]'(by decide), batch8[50]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide),
  batch9[25]'(by decide), batch9[34]'(by decide), batch9[38]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch11[31]'(by decide),
  batch12[5]'(by decide), batch12[23]'(by decide), batch13[63]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide),
  batch16[42]'(by decide), batch17[2]'(by decide), batch17[9]'(by decide), batch17[57]'(by decide), batch31[38]'(by decide), batch32[32]'(by decide),
  batch32[33]'(by decide), batch32[36]'(by decide), batch33[39]'(by decide), batch50[4]'(by decide), batch50[10]'(by decide), batch56[45]'(by decide),
  batch56[46]'(by decide), batch57[2]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys844.contains
  exactCore := true

private def localIndex844 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4433080501799, 3, [3, 4, 8, 9], 29⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩,
  ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4434185701143, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4434219255599, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩,
  ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩, ⟨4434154251015, 3, [0, 3, 4, 8], 39⟩
]

private theorem localIndexSound844 : checkSeedIndex localPlan844 localIndex844 = true :=
  index_of_summary_map localPlan844 (by decide +kernel)

private def localTags844 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395006755818689939557981061631700113719973034677552414753, 3065036388862362857052744223633632370134438271710269451, 393857382788846302354914154382779356427863997992050753569,
  3160818821779622307883271846162057882137283580712783874, 392516430191000467170736999060964962044431769949517905954, 3065036388862362857052744223633632370134420636574355465, 393761604740590060793835099176367754130841200961200980001,
  3160818821779622307883271846162057882137283589302652940, 393378457471258193408146742089414358911441781429027209250, 3160818821779622307883271846162057882137265992823541768, 392516428729498829839834080857280129328148750293585362978,
  270851837960
]

private theorem localCoverage844 :
    indexedCliqueCoverage localPlan844 localIndex844 4434162636551 35184099227455 localTags844 = true := by decide +kernel

theorem localCovered844 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162636551 x) (upper : packedSubset x 35184099227455)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan844 localIndex844 localIndexSound844
    localCoverage844 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows844 kept (equal rfl ▸ correct) noClique absent

private def localKeys845 : List Nat := []

private def localRows845 : List SemanticReceipt := []

private theorem alignedRows845 :
    localRows845.map SemanticReceipt.core = localKeys845.map (fun c => c % 2^36) := by rfl

private def localPlan845 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch3[61]'(by decide), batch4[14]'(by decide), batch4[15]'(by decide),
  batch5[29]'(by decide), batch5[31]'(by decide), batch5[32]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide),
  batch7[2]'(by decide), batch8[46]'(by decide), batch8[50]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch9[34]'(by decide),
  batch9[38]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[31]'(by decide), batch12[23]'(by decide), batch13[63]'(by decide),
  batch14[24]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide), batch20[43]'(by decide),
  batch25[24]'(by decide), batch28[0]'(by decide), batch30[35]'(by decide), batch31[36]'(by decide), batch32[33]'(by decide), batch33[39]'(by decide),
  batch33[53]'(by decide), batch47[1]'(by decide), batch49[43]'(by decide), batch50[5]'(by decide), batch56[45]'(by decide), batch56[46]'(by decide),
  batch57[2]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys845.contains
  exactCore := true

private def localIndex845 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433080501799, 3, [3, 4, 8, 9], 29⟩,
  ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434160543255, 3, [3, 4, 6, 8], 43⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩,
  ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩, ⟨4433690776207, 3, [3, 4, 6, 8], 35⟩, ⟨4434185701031, 3, [3, 5, 6, 8], 39⟩, ⟨4434219255463, 3, [3, 4, 6, 8], 31⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩, ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434154251015, 3, [0, 3, 4, 8], 39⟩
]

private theorem localIndexSound845 : checkSeedIndex localPlan845 localIndex845 = true :=
  index_of_summary_map localPlan845 (by decide +kernel)

private def localTags845 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 396539273369298612038944779746148206751494529487627943968, 2969248110027757063383897408405693855175166812256342055, 395773021214338449087052890966326770482277900396806602784,
  3065036388862362857052744223633632371289893029632675857, 393761612048276655791878158182318674931271804272389521441, 2969248110027757063383897408405693854016615816704364554, 394048965191875351183012405196235601452345236356671275040,
  3065036388862362857052744223633632371286515304142409732, 392707995056924179185143728106532403612641176167313965089, 3065036388862362857052744223633632370134438370494058507, 392707995056901878439856928436795775695553486102477275169,
  2298771080231360412176133651123203738453581481975681034, 396730816312519354384915822183082222483084589845651783705, 2298771080231360411963576538750522494442416506034524188, 395102538338825406674492579006957059730023316597126070297,
  1724076483106915354918523115953797088157584579659108378, 392899540922477803498589872893491550541094996219310637075, 1819864762099034814546033449054913895030374999830499358, 395198282772008778524627162933772661199781183759381495832,
  1819864762097626386005885144127985235261399699122622510, 395198282771852670926260880125212666928250393206462152728, 26563396438464131571679917073937474064413
]

private theorem localCoverage845 :
    indexedCliqueCoverage localPlan845 localIndex845 4434162636423 35184099227583 localTags845 = true := by decide +kernel

theorem localCovered845 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162636423 x) (upper : packedSubset x 35184099227583)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan845 localIndex845 localIndexSound845
    localCoverage845 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows845 kept (equal rfl ▸ correct) noClique absent

private def localKeys846 : List Nat := []

private def localRows846 : List SemanticReceipt := []

private theorem alignedRows846 :
    localRows846.map SemanticReceipt.core = localKeys846.map (fun c => c % 2^36) := by rfl

private def localPlan846 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide),
  batch1[53]'(by decide), batch2[51]'(by decide), batch2[55]'(by decide), batch3[10]'(by decide), batch3[56]'(by decide), batch4[14]'(by decide),
  batch4[15]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch7[2]'(by decide), batch8[41]'(by decide), batch8[48]'(by decide),
  batch9[9]'(by decide), batch9[10]'(by decide), batch9[24]'(by decide), batch9[25]'(by decide), batch9[44]'(by decide), batch9[48]'(by decide),
  batch9[56]'(by decide), batch10[0]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[24]'(by decide),
  batch13[63]'(by decide), batch14[24]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide), batch15[60]'(by decide),
  batch17[1]'(by decide), batch17[10]'(by decide), batch17[61]'(by decide), batch25[24]'(by decide), batch25[26]'(by decide), batch28[0]'(by decide),
  batch30[32]'(by decide), batch30[35]'(by decide), batch31[37]'(by decide), batch32[31]'(by decide), batch32[34]'(by decide), batch33[53]'(by decide),
  batch47[1]'(by decide), batch47[3]'(by decide), batch50[3]'(by decide), batch56[45]'(by decide), batch56[46]'(by decide), batch57[5]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys846.contains
  exactCore := true

private def localIndex846 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩,
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615275607, 3, [3, 4, 8, 9], 27⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4433078404711, 3, [3, 4, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4434160535055, 3, [2, 3, 8, 9], 25⟩,
  ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩,
  ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩,
  ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩, ⟨4434160543255, 3, [3, 4, 6, 8], 43⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433111959143, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩, ⟨4434221355543, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433690776207, 3, [3, 4, 6, 8], 35⟩, ⟨4433690776151, 3, [3, 4, 6, 8], 35⟩, ⟨4434219255399, 3, [3, 4, 6, 8], 31⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩, ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩, ⟨4434160542279, 3, [2, 3, 4, 8], 39⟩
]

private theorem localIndexSound846 : checkSeedIndex localPlan846 localIndex846 = true :=
  index_of_summary_map localPlan846 (by decide +kernel)

private def localTags846 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 397113934352108398451395751747797898014554208698380582943, 2490341791983227017628437837893593457581717522377936941, 396826589976226090970093940697373278533651364713479536671,
  2969248110027757063383897408405769468375184194954727464, 396156152407063108296444628117791834605342520277362343968, 2490341791983227017628437837893517659916792531344101390, 20407375674536031872573583716345551479027809569789181983,
  2969248110027757063383897408405769763525341217072877614, 396635061648110918448523794513774023849149604030369038368, 2969248110027757063383897408405693855183329513566375961, 396156152407063108296444628117791834605342520277362343968,
  1245219856140357006088092653046470873662090235970523150, 392899553985027799131339798714366016866813807109405343762, 1245160026721304521563635950287518176313852606271262756, 392324857926691629493134991153390821908975642347058692114,
  1724076575299591864832992440343697076810006109217624099, 395677178859562758286058643222992299739696339671680811027, 1245159934552332102196718689148281444577564650788229152, 392803781782733505063109911247278118840535753849864126482,
  1724076575522596254282187729404453544390739880730103812, 392707976056799390493893651238303489305758669432654659603, 147613339334080509652933869682432284922613333168159
]

private theorem localCoverage846 :
    indexedCliqueCoverage localPlan846 localIndex846 4434162636359 35184099227647 localTags846 = true := by decide +kernel

theorem localCovered846 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162636359 x) (upper : packedSubset x 35184099227647)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan846 localIndex846 localIndexSound846
    localCoverage846 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows846 kept (equal rfl ▸ correct) noClique absent

private def localKeys847 : List Nat := []

private def localRows847 : List SemanticReceipt := []

private theorem alignedRows847 :
    localRows847.map SemanticReceipt.core = localKeys847.map (fun c => c % 2^36) := by rfl

private def localPlan847 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide),
  batch1[53]'(by decide), batch3[58]'(by decide), batch3[60]'(by decide), batch4[14]'(by decide), batch5[32]'(by decide), batch6[26]'(by decide),
  batch7[27]'(by decide), batch8[7]'(by decide), batch9[24]'(by decide), batch9[34]'(by decide), batch9[38]'(by decide), batch9[48]'(by decide),
  batch9[49]'(by decide), batch9[56]'(by decide), batch10[46]'(by decide), batch11[31]'(by decide), batch12[23]'(by decide), batch12[24]'(by decide),
  batch13[9]'(by decide), batch13[15]'(by decide), batch13[21]'(by decide), batch13[35]'(by decide), batch13[61]'(by decide), batch13[63]'(by decide),
  batch14[49]'(by decide), batch15[2]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide), batch16[42]'(by decide), batch16[52]'(by decide),
  batch17[9]'(by decide), batch17[10]'(by decide), batch17[55]'(by decide), batch17[61]'(by decide), batch32[14]'(by decide), batch32[16]'(by decide),
  batch32[18]'(by decide), batch33[52]'(by decide), batch33[61]'(by decide), batch36[38]'(by decide), batch36[49]'(by decide), batch47[14]'(by decide),
  batch47[16]'(by decide), batch50[26]'(by decide), batch50[43]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys847.contains
  exactCore := true

private def localIndex847 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩, ⟨4433615537687, 3, [4, 7, 8, 9], 29⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433648829975, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433080501799, 3, [3, 4, 8, 9], 29⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4434160535055, 3, [2, 3, 8, 9], 25⟩,
  ⟨4434160535063, 3, [3, 4, 8, 9], 27⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4434177312279, 3, [3, 4, 6, 8], 35⟩, ⟨4434177313295, 3, [3, 4, 6, 8], 35⟩,
  ⟨4434177313319, 3, [3, 4, 6, 8], 35⟩, ⟨4433147610663, 3, [3, 4, 6, 8], 29⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4437382021671, 2, [1, 3, 5, 7, 8], 25⟩, ⟨4437943797287, 3, [3, 6, 7, 8], 35⟩, ⟨4433715939895, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433715938839, 3, [3, 4, 6, 8], 33⟩, ⟨4434221353511, 3, [3, 4, 6, 8], 31⟩, ⟨4433684481559, 3, [3, 4, 6, 8], 29⟩
]

private theorem localIndexSound847 : checkSeedIndex localPlan847 localIndex847 = true :=
  index_of_summary_map localPlan847 (by decide +kernel)

private def localTags847 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 2969248201774415947463759571766099953339125299700432929, 396347717272563120784070475602098441688353868891111358496, 392899540831513063153213534881202522420266630206012461070,
  393755625646046499023187150154445712790435741128454049828, 1724076483108313255817174551733965406285689703572443142, 395581397888459346939198022142069226880174003730098159635, 392324862311196541485843745764445320058984677273450844190,
  2969248110027757063384221218890367158866904338239721477, 2496297502433696744487716664560055912006600505329516576, 392707999441049987016323748599599920602101776816753606687, 3160818821779622307883271846162057882137283606482587659,
  3065036388863764841656854847887777739836299969367900194, 393186932066569999158458251620851382497940778127687024673, 395581397888236339487212715910653869697447520115038355475, 392324856465189992162232072949705989193839650800792113182,
  1724076483106915375833093990624712859930882412799463429, 395868797800913256260155491530226850068867635535370780691, 395964526067238291546318556120763809923530316943973748769, 2969248110027757063384220664294438411049742459132121123,
  2496310655993033872744251951375398335240832991432343584, 393570031105768023756195763423956320585718756995432972319, 3160818821779622307883271846162057882137283645136834571, 3065036388863763140250212223143763082068849188309041186,
  392516466728875908218505783537219171999220908408508121121, 395772968599698294363535304149165904615189441910364700691, 392899532062503239167796025659093526123718073659168460832, 1819864762097626385896846830870591506819744168650149923,
  395198323693898517892954424433080300301047980731414413336, 392803749720305412205445558808236255710775331322609340441, 3065036388862362857052744228566125771251840267757096990, 2969248200904686544423121299273396003593330742842753057,
  393378441394539473339231236058530615552593641696774914080, 270852034562
]

private theorem localCoverage847 :
    indexedCliqueCoverage localPlan847 localIndex847 4434162634247 35184099225151 localTags847 = true := by decide +kernel

theorem localCovered847 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162634247 x) (upper : packedSubset x 35184099225151)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan847 localIndex847 localIndexSound847
    localCoverage847 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows847 kept (equal rfl ▸ correct) noClique absent

private def localKeys848 : List Nat := []

private def localRows848 : List SemanticReceipt := []

private theorem alignedRows848 :
    localRows848.map SemanticReceipt.core = localKeys848.map (fun c => c % 2^36) := by rfl

private def localPlan848 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch1[53]'(by decide), batch4[14]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide),
  batch5[36]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide),
  batch9[24]'(by decide), batch9[34]'(by decide), batch9[38]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch11[31]'(by decide),
  batch12[5]'(by decide), batch12[23]'(by decide), batch13[15]'(by decide), batch13[63]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide),
  batch15[23]'(by decide), batch16[2]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide), batch17[57]'(by decide), batch23[10]'(by decide),
  batch31[38]'(by decide), batch32[32]'(by decide), batch32[33]'(by decide), batch33[11]'(by decide), batch33[39]'(by decide), batch33[61]'(by decide),
  batch50[26]'(by decide), batch56[45]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys848.contains
  exactCore := true

private def localIndex848 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433623665423, 3, [3, 4, 8, 9], 27⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433080501799, 3, [3, 4, 8, 9], 29⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩,
  ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩,
  ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩,
  ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4434185701143, 3, [3, 5, 6, 8], 39⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩,
  ⟨4434221353511, 3, [3, 4, 6, 8], 31⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound848 : checkSeedIndex localPlan848 localIndex848 = true :=
  index_of_summary_map localPlan848 (by decide +kernel)

private def localTags848 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395198320771698070760133588182088488824788102410714349601, 3065036388862362857052744223633632370134438271710334988, 393857385711894178507122244412521208490507712850127093793,
  3160818821779622307883271846162057882137283585007816707, 392612211162349187395346190917551226208679893105635491874, 3065036388862362857052744223633632370134420636574421002, 393761607663615636200756389536370560572334763835534737441,
  3160818821779622307883271846162057882137283593597685761, 392420647758261615042634569097184185246829413269497970722, 3160818821779622307883271846162057882137265992823017481, 392420647758239313957148479256244442311733449392176496674,
  270851903497
]

private theorem localCoverage848 :
    indexedCliqueCoverage localPlan848 localIndex848 4434162634503 35184099225407 localTags848 = true := by decide +kernel

theorem localCovered848 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162634503 x) (upper : packedSubset x 35184099225407)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan848 localIndex848 localIndexSound848
    localCoverage848 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows848 kept (equal rfl ▸ correct) noClique absent

private def localKeys849 : List Nat := []

private def localRows849 : List SemanticReceipt := []

private theorem alignedRows849 :
    localRows849.map SemanticReceipt.core = localKeys849.map (fun c => c % 2^36) := by rfl

private def localPlan849 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide),
  batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch4[14]'(by decide), batch5[29]'(by decide),
  batch5[32]'(by decide), batch5[47]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[63]'(by decide),
  batch8[50]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch9[34]'(by decide), batch9[38]'(by decide), batch9[49]'(by decide),
  batch10[52]'(by decide), batch10[55]'(by decide), batch11[31]'(by decide), batch12[23]'(by decide), batch13[15]'(by decide), batch13[63]'(by decide),
  batch14[21]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide), batch20[43]'(by decide),
  batch23[10]'(by decide), batch25[22]'(by decide), batch25[24]'(by decide), batch28[0]'(by decide), batch30[35]'(by decide), batch31[36]'(by decide),
  batch32[33]'(by decide), batch33[39]'(by decide), batch33[61]'(by decide), batch46[58]'(by decide), batch49[43]'(by decide), batch50[5]'(by decide),
  batch50[31]'(by decide), batch56[45]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys849.contains
  exactCore := true

private def localIndex849 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩,
  ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433080501799, 3, [3, 4, 8, 9], 29⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4434160535063, 3, [3, 4, 8, 9], 27⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434160543255, 3, [3, 4, 6, 8], 43⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩,
  ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4433690774199, 3, [3, 4, 6, 8], 31⟩, ⟨4434185701031, 3, [3, 5, 6, 8], 39⟩, ⟨4434219255463, 3, [3, 4, 6, 8], 31⟩,
  ⟨4434227644055, 3, [3, 4, 6, 8], 31⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound849 : checkSeedIndex localPlan849 localIndex849 = true :=
  index_of_summary_map localPlan849 (by decide +kernel)

private def localTags849 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 396730838234887823083693979671586724392790211605320237088, 2969248110027757063383897408405693855174603862302789673, 395964591925934208434566662943688019894123153098264346656,
  3065036388862362857052744223633632371289330096859123728, 393665832538541076964446904645292757015024242185749004321, 2969248110027757063383897408405693854016615825294561290, 393953185682095164740101485915263641198891144198095962144,
  3065036388862362857052744223633632371286515304141950981, 392803774566748960993275642792672046448928200819262750753, 3065036388862362857052744223633632370134438379083993092, 392803774566748960993275642792672046301354248229586337825,
  2298771080231360412176133651123203738453581490565615620, 397018159226431708886129994577894299263130649870170980377, 2298771080231360411963576697204429634438937245897396251, 395102538338825406674487386710098524902394786100796850201,
  1724076483106915354918522957502307762907086442883387417, 392995323354882145469566636569825634652446516563272007699, 1819864762099030731157629843197423642057874698539896862, 395198284233532710475646007183706687293593918004992213016,
  1819864762097626386000692847260987945342029401598332956, 395198284233354304514057762198574401547412731112944369688, 26563386053870407248488188787772795260956
]

private theorem localCoverage849 :
    indexedCliqueCoverage localPlan849 localIndex849 4434162634375 35184099225535 localTags849 = true := by decide +kernel

theorem localCovered849 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162634375 x) (upper : packedSubset x 35184099225535)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan849 localIndex849 localIndexSound849
    localCoverage849 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows849 kept (equal rfl ▸ correct) noClique absent

private def localKeys850 : List Nat := []

private def localRows850 : List SemanticReceipt := []

private theorem alignedRows850 :
    localRows850.map SemanticReceipt.core = localKeys850.map (fun c => c % 2^36) := by rfl

private def localPlan850 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch1[53]'(by decide), batch2[42]'(by decide), batch2[43]'(by decide), batch2[47]'(by decide),
  batch2[55]'(by decide), batch3[10]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch4[14]'(by decide), batch5[35]'(by decide),
  batch5[60]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch8[41]'(by decide), batch8[48]'(by decide), batch8[50]'(by decide),
  batch9[24]'(by decide), batch9[56]'(by decide), batch10[0]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide),
  batch12[24]'(by decide), batch13[15]'(by decide), batch13[63]'(by decide), batch14[49]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide),
  batch15[60]'(by decide), batch16[1]'(by decide), batch17[1]'(by decide), batch17[57]'(by decide), batch17[61]'(by decide), batch23[10]'(by decide),
  batch25[21]'(by decide), batch26[6]'(by decide), batch30[32]'(by decide), batch30[35]'(by decide), batch32[31]'(by decide), batch33[39]'(by decide),
  batch33[61]'(by decide), batch46[56]'(by decide), batch50[3]'(by decide), batch50[30]'(by decide), batch56[45]'(by decide), batch57[2]'(by decide),
  batch57[5]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys850.contains
  exactCore := true

private def localIndex850 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276639, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276655, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276879, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615275607, 3, [3, 4, 8, 9], 27⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433623665231, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433078404711, 3, [3, 4, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩,
  ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩,
  ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450795145807, 3, [3, 4, 7, 8], 33⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩,
  ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩, ⟨4433648830039, 3, [3, 5, 6, 8], 35⟩, ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩, ⟨4434160543255, 3, [3, 4, 6, 8], 43⟩, ⟨4433111959143, 3, [3, 5, 6, 8], 35⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩,
  ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4433690774135, 3, [3, 4, 6, 8], 39⟩, ⟨4434219255399, 3, [3, 4, 6, 8], 31⟩, ⟨4434219255383, 3, [3, 4, 6, 8], 31⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩, ⟨4434154251015, 3, [0, 3, 4, 8], 39⟩,
  ⟨4434160542279, 3, [2, 3, 4, 8], 39⟩
]

private theorem localIndexSound850 : checkSeedIndex localPlan850 localIndex850 = true :=
  index_of_summary_map localPlan850 (by decide +kernel)

private def localTags850 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 396539239755162360716668605165759541571371697636928127007, 2490341791983227017628437837893593439132158690311016488, 396635019264518826195149719515319359259894621301100249119,
  2969248110027757063383897408405769431481133093287104549, 395773022675706280925896755243228371534813608380192587808, 2490341791983227017628437837893517659915666622847258636, 396347680735089083962287682268139461661186200379041251359,
  2969248110027757063383897408405769671289087487833346062, 393665839845536346819672465955504051084144728488089288736, 2969248110027757063383897408405693855181922100026871821, 393665839845514046074468742956273400153893238704651173920,
  1819864762097640316148803026286216837385617117854896140, 395006758828331607933686122051722990730325680888751915032, 1819864762097626386057808588090771373024130261038010414, 394910974933979611005576892341365651830241314204592701464,
  2298771080231360433293529735981583110296140610018807834, 394815189578839600954317162770909764600002126821822431257, 1819864762097626364566892524428330489979638340198797333, 395102538338825408354761380645238024970724857316959125528,
  1724076483106940216575686640583827284813067455630348313, 395198274002908363546630476038158613810179593526962552851, 144690380652742360416876772010691513315052849008667
]

private theorem localCoverage850 :
    indexedCliqueCoverage localPlan850 localIndex850 4434162634311 35184099225599 localTags850 = true := by decide +kernel

theorem localCovered850 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162634311 x) (upper : packedSubset x 35184099225599)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan850 localIndex850 localIndexSound850
    localCoverage850 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows850 kept (equal rfl ▸ correct) noClique absent

private def localKeys851 : List Nat := []

private def localRows851 : List SemanticReceipt := []

private theorem alignedRows851 :
    localRows851.map SemanticReceipt.core = localKeys851.map (fun c => c % 2^36) := by rfl

private def localPlan851 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group12_sharedEarTable
  accepted := localKeys851.contains
  exactCore := true

private def localIndex851 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound851 : checkSeedIndex localPlan851 localIndex851 = true :=
  index_of_summary_map localPlan851 (by decide +kernel)

private def localTags851 : Array Nat :=
  #[
  87
]

private theorem localCoverage851 :
    indexedCliqueCoverage localPlan851 localIndex851 4434162638343 35184099229695 localTags851 = true := by decide +kernel

theorem localCovered851 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162638343 x) (upper : packedSubset x 35184099229695)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan851 localIndex851 localIndexSound851
    localCoverage851 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows851 kept (equal rfl ▸ correct) noClique absent

private def localKeys852 : List Nat := [4434162762255, 4434162762263, 4434162762271, 4434162762279, 4434162762287, 4434162762295]

private def localRows852 : List SemanticReceipt := [(ofCompact SevenBitmap.row660 SevenBitmap.bank660 SevenBitmap.checked660), (ofCompact SevenBitmap.row661 SevenBitmap.bank661 SevenBitmap.checked661), (ofCompact SevenBitmap.row662 SevenBitmap.bank662 SevenBitmap.checked662), (ofCompact SevenBitmap.row663 SevenBitmap.bank663 SevenBitmap.checked663), (ofCompact SevenBitmap.row664 SevenBitmap.bank664 SevenBitmap.checked664), (ofCompact SevenBitmap.row665 SevenBitmap.bank665 SevenBitmap.checked665)]

private theorem alignedRows852 :
    localRows852.map SemanticReceipt.core = localKeys852.map (fun c => c % 2^36) := by rfl

private def localPlan852 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch1[47]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide),
  batch1[62]'(by decide), batch2[6]'(by decide), batch2[10]'(by decide), batch2[18]'(by decide), batch2[22]'(by decide), batch2[27]'(by decide),
  batch5[29]'(by decide), batch5[32]'(by decide), batch7[44]'(by decide), batch8[49]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide),
  batch9[13]'(by decide), batch9[32]'(by decide), batch9[38]'(by decide), batch9[56]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide),
  batch10[7]'(by decide), batch10[8]'(by decide), batch10[43]'(by decide), batch11[31]'(by decide), batch12[5]'(by decide), batch12[16]'(by decide),
  batch12[23]'(by decide), batch12[50]'(by decide), batch13[9]'(by decide), batch13[20]'(by decide), batch13[61]'(by decide), batch13[62]'(by decide),
  batch14[49]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide), batch16[42]'(by decide), batch16[51]'(by decide), batch17[2]'(by decide),
  batch17[9]'(by decide), batch17[10]'(by decide), batch17[57]'(by decide), batch17[61]'(by decide), batch18[22]'(by decide), batch18[36]'(by decide),
  batch18[52]'(by decide), batch19[0]'(by decide), batch19[1]'(by decide), batch19[2]'(by decide), batch29[43]'(by decide), batch30[3]'(by decide),
  batch30[16]'(by decide), batch30[17]'(by decide), batch30[25]'(by decide), batch30[26]'(by decide), batch31[11]'(by decide), batch31[29]'(by decide),
  batch32[2]'(by decide), batch32[9]'(by decide), batch32[10]'(by decide), batch32[11]'(by decide), batch32[27]'(by decide), batch32[61]'(by decide),
  batch32[62]'(by decide), batch33[1]'(by decide), batch33[4]'(by decide), batch33[5]'(by decide), batch33[11]'(by decide), batch33[18]'(by decide),
  batch33[55]'(by decide), batch36[19]'(by decide), batch48[13]'(by decide), batch48[14]'(by decide), batch48[15]'(by decide), batch48[20]'(by decide),
  batch50[15]'(by decide), batch50[45]'(by decide), batch53[49]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide), batch53[55]'(by decide),
  batch54[60]'(by decide), batch55[16]'(by decide), batch55[41]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys852.contains
  exactCore := true

private def localIndex852 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩,
  ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩,
  ⟨4434169053711, 3, [4, 5, 8, 9], 23⟩, ⟨4434169053719, 3, [4, 5, 8, 9], 23⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩,
  ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4707958407719, 2, [3, 4, 7, 8, 9], 19⟩, ⟨5533127033359, 3, [5, 8, 9], 23⟩,
  ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨22025264579087, 3, [7, 8, 9], 23⟩, ⟨22026338320919, 3, [0, 7, 8, 9], 19⟩, ⟨22026338320935, 3, [3, 4, 7, 9], 19⟩, ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩, ⟨4433080632103, 3, [3, 7, 8, 9], 25⟩,
  ⟨4434154635799, 3, [5, 6, 7, 8], 37⟩, ⟨4433080893991, 3, [5, 6, 7, 8], 33⟩, ⟨4434154897943, 3, [3, 5, 7, 8], 29⟩, ⟨4433081156135, 3, [3, 5, 7, 8], 29⟩, ⟨4433087185423, 3, [5, 6, 7, 8], 35⟩, ⟨4433087447567, 3, [3, 5, 7, 8], 29⟩,
  ⟨4433097278247, 3, [3, 5, 6, 8], 31⟩, ⟨4433097409063, 3, [4, 5, 8, 9], 27⟩, ⟨4433634673167, 3, [3, 4, 5, 8], 31⟩, ⟨4433097802279, 3, [5, 6, 7, 8], 39⟩, ⟨4434177835543, 3, [3, 4, 5, 8], 31⟩, ⟨4433112613391, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434186355223, 3, [3, 5, 7, 8], 35⟩, ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4434187928087, 3, [3, 6, 7, 8], 35⟩, ⟨4433114186279, 3, [3, 6, 7, 8], 35⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4433120477711, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433147740711, 3, [3, 6, 7, 8], 31⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4434154897951, 3, [3, 5, 7, 8], 33⟩, ⟨4433081156143, 3, [3, 5, 7, 8], 33⟩, ⟨4433081156151, 3, [3, 5, 7, 8], 33⟩, ⟨4433081156391, 3, [3, 5, 7, 8], 37⟩,
  ⟨4434219385623, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4434221482519, 3, [3, 6, 7, 8], 39⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩,
  ⟨4434152801039, 3, [3, 5, 7, 8], 35⟩, ⟨4433634279959, 3, [4, 5, 8, 9], 27⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound852 : checkSeedIndex localPlan852 localIndex852 = true :=
  index_of_summary_map localPlan852 (by decide +kernel)

private def localTags852 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 4501769958324537076477600872235381652551101162167795744, 395198323694723653993455860817022399891698075019868770355, 396347650044356135404622767061784915506556311804016136264,
  394240544673796685969008934418733313077348334394251808805, 3448164658739854662753715032651046163324459491512877061, 393182455418569275945156765364114785726007285182850531365, 2490341884309726374376845697269071767453901591561703505,
  399891581058002471538165817885400933543944126354211995679, 2298771080231360433272764193108202446330248246857306126, 3927078284404075429324747538668223777602414632341471257, 396060302744691424740764693284562612196196844632818843691,
  3448164658739854662753715032651122534012781958539513892, 389129287993777147958036206951986862245255037306540093, 3448164658739854662753715032651046163324459491512877061, 396822177635367842002620386264275728044952891706862600229,
  2490341884376610575017375588359090486906598484204785746, 394815192501954392273017266322527161553299988212711686175, 2298771080231360433314302884886713254330713684538036295, 3927078284404075429324747538668223777602414632341471257,
  396347650043086390149222302726860607754906999832613486635, 1724076483108314617159531472542697278836450424791371813, 3735513418747962489246745536482261419576510792636825619, 392708094439882947349441359957321061500279842692034789416,
  3160818821779622307883599855715165299416436600801267712, 397497125465575057933150645838739542324457985975064461346, 2490341791983227017628437837943083635804101224978911245, 399221118643423158986229915951358436895763333361526898719,
  2490341791983227017628437837893593512921668513345310789, 399795800086676052739512005556812576088295944982479503391, 2969248110027757063383897408405769560610875064433709123, 398742275169815229357800430243514052146060945956750295072,
  2490341791983227017628437837893517659908629787086950423, 394815191040452754942119540336466656521283088313690882079, 2969248110027757063383897408405769597504081874314989638, 398933769883370463280624120010281023787743802756805230624,
  2969248110027757063383897408405693855172633455865040918, 398742207940739912136266192874011747197042041783853318176, 1163301474984183205910
]

private theorem localCoverage852 :
    indexedCliqueCoverage localPlan852 localIndex852 4434162762247 35184099353407 localTags852 = true := by decide +kernel

theorem localCovered852 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162762247 x) (upper : packedSubset x 35184099353407)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan852 localIndex852 localIndexSound852
    localCoverage852 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows852 kept (equal rfl ▸ correct) noClique absent

private def localKeys853 : List Nat := []

private def localRows853 : List SemanticReceipt := []

private theorem alignedRows853 :
    localRows853.map SemanticReceipt.core = localKeys853.map (fun c => c % 2^36) := by rfl

private def localPlan853 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch5[47]'(by decide), batch5[59]'(by decide),
  batch5[61]'(by decide), batch8[50]'(by decide), batch9[13]'(by decide), batch9[32]'(by decide), batch9[38]'(by decide), batch9[44]'(by decide),
  batch10[43]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide), batch12[23]'(by decide), batch12[49]'(by decide),
  batch12[50]'(by decide), batch13[9]'(by decide), batch13[20]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide), batch14[52]'(by decide),
  batch15[22]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide), batch22[53]'(by decide), batch25[9]'(by decide), batch26[34]'(by decide),
  batch28[0]'(by decide), batch29[15]'(by decide), batch29[40]'(by decide), batch29[43]'(by decide), batch29[57]'(by decide), batch31[36]'(by decide),
  batch33[1]'(by decide), batch33[4]'(by decide), batch33[5]'(by decide), batch33[43]'(by decide), batch46[38]'(by decide), batch47[55]'(by decide),
  batch48[18]'(by decide), batch48[19]'(by decide), batch50[17]'(by decide), batch56[45]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys853.contains
  exactCore := true

private def localIndex853 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩,
  ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4433617502871, 3, [0, 3, 8, 9], 25⟩, ⟨4433634149015, 3, [3, 5, 6, 8], 31⟩, ⟨4433657348751, 3, [3, 5, 6, 8], 31⟩,
  ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩, ⟨4433080500903, 3, [0, 3, 8, 9], 29⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩,
  ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4434187928087, 3, [3, 6, 7, 8], 35⟩, ⟨4433114186279, 3, [3, 6, 7, 8], 35⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4433682514839, 3, [3, 4, 5, 6, 8], 41⟩, ⟨4434152800951, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434154898071, 3, [3, 5, 7, 8], 41⟩, ⟨4433081156263, 3, [3, 5, 7, 8], 37⟩, ⟨4434219385495, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound853 : checkSeedIndex localPlan853 localIndex853 = true :=
  index_of_summary_map localPlan853 (by decide +kernel)

private def localTags853 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 396539273369164801102378239757293583341730396559137374240, 2969248110027757063383897408405693855172915021034360873, 396443499705346568277471784948548695174761550912229015584,
  3065036388862362857052744223633632371288485659046580258, 393378498393638545087494812066856243146606353548845383713, 2969248110027757063383897408405693854016615696445345839, 395677205166482115910464664718709422241036851012039671840,
  3065036388862362857052744223633632371286233824872501251, 392612238930590376786480885473525136551296936091752464417, 3065036388862362857052744223633632370134438215875170342, 392612238930590376786480885394296973926352134055951204385,
  2298771080231360412176133651123203738453581323061825574, 397209718245992068160755810101070585840164520792285642777, 2298771080231360411963574874950647712216677594679808022, 394623629097755302923129010516200879214233982945317224473,
  1724076483106915354918522244445218892023937943290646548, 392803758489582845133245435508043680627745211922217697299, 1819864762099018821269598007247775561700407981255364637, 395102500339180721033748849733995544587750914819733651480,
  1819864762097626386000692768073928872058700765277196311, 395006719367742796126933700859380191710516601433183813656, 26563360092306927515276762243704874602519
]

private theorem localCoverage853 :
    indexedCliqueCoverage localPlan853 localIndex853 4434162762375 35184099353535 localTags853 = true := by decide +kernel

theorem localCovered853 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162762375 x) (upper : packedSubset x 35184099353535)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan853 localIndex853 localIndexSound853
    localCoverage853 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows853 kept (equal rfl ▸ correct) noClique absent

private def localKeys854 : List Nat := []

private def localRows854 : List SemanticReceipt := []

private theorem alignedRows854 :
    localRows854.map SemanticReceipt.core = localKeys854.map (fun c => c % 2^36) := by rfl

private def localPlan854 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[29]'(by decide), batch5[59]'(by decide),
  batch5[60]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch8[62]'(by decide), batch9[9]'(by decide),
  batch9[10]'(by decide), batch9[31]'(by decide), batch9[32]'(by decide), batch9[42]'(by decide), batch9[44]'(by decide), batch9[56]'(by decide),
  batch10[0]'(by decide), batch10[1]'(by decide), batch10[43]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide),
  batch12[5]'(by decide), batch12[16]'(by decide), batch12[49]'(by decide), batch12[50]'(by decide), batch13[9]'(by decide), batch13[20]'(by decide),
  batch13[61]'(by decide), batch13[62]'(by decide), batch14[49]'(by decide), batch14[52]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide),
  batch15[60]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[10]'(by decide), batch17[57]'(by decide), batch17[61]'(by decide),
  batch23[49]'(by decide), batch26[34]'(by decide), batch28[0]'(by decide), batch29[39]'(by decide), batch29[40]'(by decide), batch30[63]'(by decide),
  batch31[53]'(by decide), batch33[0]'(by decide), batch33[1]'(by decide), batch33[4]'(by decide), batch33[5]'(by decide), batch33[11]'(by decide),
  batch33[18]'(by decide), batch33[43]'(by decide), batch33[55]'(by decide), batch36[19]'(by decide), batch36[33]'(by decide), batch46[37]'(by decide),
  batch47[54]'(by decide), batch48[16]'(by decide), batch48[17]'(by decide), batch56[45]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys854.contains
  exactCore := true

private def localIndex854 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4434160534103, 3, [0, 3, 8, 9], 36⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩,
  ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩,
  ⟨4433623802519, 2, [3, 4, 5, 6, 8], 32⟩, ⟨4433657348751, 3, [3, 5, 6, 8], 31⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152800855, 3, [3, 5, 7, 8], 35⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4433086923343, 3, [3, 7, 8, 9], 25⟩,
  ⟨4433095311951, 3, [3, 4, 5, 8], 39⟩, ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4434187928087, 3, [3, 6, 7, 8], 35⟩, ⟨4433114186279, 3, [3, 6, 7, 8], 35⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩,
  ⟨4433120477711, 3, [3, 6, 7, 8], 35⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4433147740711, 3, [3, 6, 7, 8], 31⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4437912470031, 3, [3, 5, 7, 8], 39⟩, ⟨4433682514519, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433079059055, 3, [3, 5, 7, 8], 37⟩, ⟨4434154897999, 3, [3, 5, 7, 8], 33⟩, ⟨4433081156199, 3, [3, 5, 7, 8], 37⟩, ⟨4437375468071, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound854 : checkSeedIndex localPlan854 localIndex854 = true :=
  index_of_summary_map localPlan854 (by decide +kernel)

private def localTags854 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 398263307468924943630102385478529577395747860363587092511, 2490341791983227017628437837893593383794459958721384503, 398550648921291058289174669402825801489718022201252249631,
  2969248110027757063383897408405769468374902891776577593, 397592888899171741511340871074599939994465055433623142432, 2490341791983227017628437837893517659907222377843593228, 394815195425002269446093226381779346827975298457693847583,
  2969248110027757063383897408405769745078315865955766332, 397592836285135108212233371745256633014671312693261041696, 2969248110027757063383897408405693855172070510205997080, 397784398227721033706130609120339750893122178357743648800,
  1819864762097640316148803026286216837376891397875109900, 396156146560610540304509103362080414942014622980250337304, 1819864762097626385881271208014496226805061683274125381, 395964583156344558587380375129564872379499255517589078040,
  2298771080231360433246799143532498134513251660399906849, 395485672454754046912178984204095217849105913230095155225, 1819864762097626364566892365973215143587084890277810204, 396251928994286025092084479478420498458281707361820803096,
  1724076483106940216466649040459685344196788496346517567, 396347645658713885406788950670512095725802186399142117395, 287354607644009110577512825432650870541982784626429990, 3160818821779622307883271846162057882137266168646664196,
  398837985989665186602101274530839369341633392784380788770, 3160818821779622307883271846162057882137265992821968914, 397209691939520134570781846309692620345982020720825466914, 3256601254607680139049144342970379946981235082937241609,
  393186948142285195221584996437615906272874720330287087652, 3160818821779622307883271846162057882137265992552943664, 397305459757131097413577808901705544243034166345104359458, 3256601254607680139049144342970379946981235082936782850,
  392516482804479600555468527540428572884417115774768054308, 304947597362
]

private theorem localCoverage854 :
    indexedCliqueCoverage localPlan854 localIndex854 4434162762311 35184099353599 localTags854 = true := by decide +kernel

theorem localCovered854 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162762311 x) (upper : packedSubset x 35184099353599)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan854 localIndex854 localIndexSound854
    localCoverage854 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows854 kept (equal rfl ▸ correct) noClique absent

private def localKeys855 : List Nat := []

private def localRows855 : List SemanticReceipt := []

private theorem alignedRows855 :
    localRows855.map SemanticReceipt.core = localKeys855.map (fun c => c % 2^36) := by rfl

private def localPlan855 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch9[13]'(by decide), batch9[38]'(by decide), batch28[0]'(by decide), batch30[9]'(by decide), batch30[10]'(by decide), batch30[17]'(by decide),
  batch30[22]'(by decide), batch31[5]'(by decide), batch31[40]'(by decide), batch33[5]'(by decide), batch33[55]'(by decide), batch48[3]'(by decide),
  batch48[4]'(by decide), batch49[28]'(by decide), batch55[6]'(by decide), batch57[2]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys855.contains
  exactCore := true

private def localIndex855 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434154377751, 3, [3, 6, 7, 8], 39⟩, ⟨4434154377767, 3, [3, 6, 7, 8], 29⟩, ⟨4433080893991, 3, [5, 6, 7, 8], 33⟩,
  ⟨4433081029159, 3, [3, 5, 7, 8], 41⟩, ⟨4433086927375, 3, [3, 6, 7, 8], 35⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433114186279, 3, [3, 6, 7, 8], 35⟩, ⟨4433147740711, 3, [3, 6, 7, 8], 31⟩, ⟨4433080636007, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434154377895, 3, [3, 6, 7, 8], 35⟩, ⟨4434171023911, 3, [3, 4, 6, 8], 35⟩, ⟨4434160669199, 3, [3, 6, 7, 8], 39⟩, ⟨4434154251015, 3, [0, 3, 4, 8], 39⟩
]

private theorem localIndexSound855 : checkSeedIndex localPlan855 localIndex855 = true :=
  index_of_summary_map localPlan855 (by decide +kernel)

private def localTags855 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 6040191887483756655412931998382245286221017249961545732, 393282660332001612860521026805365430804674390090162896899, 766339936446852567592219618013096356479743241952432137,
  287435079926262299355236172028624938373080824647254019, 7476906457045529842100450782921829478936681893308203012, 392606208774744152703567499045212968726742143022580367367, 484911628340618098792789785490654137428090178758705215,
  389114671817742948978245092862172019044281826899988483, 304947597326
]

private theorem localCoverage855 :
    indexedCliqueCoverage localPlan855 localIndex855 4434162766343 35184099357695 localTags855 = true := by decide +kernel

theorem localCovered855 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162766343 x) (upper : packedSubset x 35184099357695)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan855 localIndex855 localIndexSound855
    localCoverage855 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows855 kept (equal rfl ▸ correct) noClique absent

private def localKeys856 : List Nat := []

private def localRows856 : List SemanticReceipt := []

private theorem alignedRows856 :
    localRows856.map SemanticReceipt.core = localKeys856.map (fun c => c % 2^36) := by rfl

private def localPlan856 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch3[59]'(by decide), batch5[32]'(by decide), batch5[47]'(by decide), batch5[63]'(by decide), batch6[21]'(by decide), batch8[50]'(by decide),
  batch22[60]'(by decide), batch23[49]'(by decide), batch28[0]'(by decide), batch30[6]'(by decide), batch30[7]'(by decide), batch30[9]'(by decide),
  batch30[16]'(by decide), batch31[4]'(by decide), batch33[4]'(by decide), batch48[0]'(by decide), batch48[1]'(by decide), batch50[17]'(by decide),
  batch56[25]'(by decide), batch56[41]'(by decide), batch56[63]'(by decide), batch57[2]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys856.contains
  exactCore := true

private def localIndex856 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩,
  ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4433623802519, 2, [3, 4, 5, 6, 8], 32⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434154375703, 3, [3, 6, 7, 8], 29⟩, ⟨4434154375719, 3, [3, 6, 7, 8], 35⟩, ⟨4434154377751, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434154635799, 3, [5, 6, 7, 8], 37⟩, ⟨4434160667151, 3, [3, 6, 7, 8], 39⟩, ⟨4434187928087, 3, [3, 6, 7, 8], 35⟩, ⟨4434154375767, 3, [3, 6, 7, 8], 35⟩, ⟨4434154375959, 3, [3, 6, 7, 8], 35⟩, ⟨4434219385495, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4434152278647, 3, [3, 4, 5, 8], 39⟩, ⟨4434154375735, 3, [3, 6, 7, 8], 39⟩, ⟨4433623804487, 3, [3, 4, 6, 8], 39⟩, ⟨4434154251015, 3, [0, 3, 4, 8], 39⟩
]

private theorem localIndexSound856 : checkSeedIndex localPlan856 localIndex856 = true :=
  index_of_summary_map localPlan856 (by decide +kernel)

private def localTags856 : Array Nat :=
  #[
  1724076483108311193021153594123832751606727053955956748, 393564017026195885704118962922548953844490004824470323219, 389138056154754859187326428206918256325309981686300677, 1245160026028596790112326761507719456081987925906362381,
  392420628758160499476678325352434973076728676016607920146, 393276687175255849558513755184748744892868724845013372947, 670580887890301929468709918664858018752116403405656072, 484910166838985872125050406908273239134050494137434120,
  393755592030863508195720197565924410627086195565889785869, 4405931987586821123977606457267104253102440014956072965, 6800558666848945029937262735799042133941622911156224013, 484910166838983490122523719443212381203579051371331590,
  393564017026218193254954123401885107350364862601523826699, 393378447240299316564510865097182390847866868936559230981, 4405931987586821123977600906451563565313582693327110148, 478910702594063286558127748382433741867107258565525517,
  7381137177754510095394033436096477944853982482992529454, 389126363964642345538807154471121227318247412180647944, 438091583501
]

private theorem localCoverage856 :
    indexedCliqueCoverage localPlan856 localIndex856 4434162764295 35184099359743 localTags856 = true := by decide +kernel

theorem localCovered856 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162764295 x) (upper : packedSubset x 35184099359743)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan856 localIndex856 localIndexSound856
    localCoverage856 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows856 kept (equal rfl ▸ correct) noClique absent

private def localKeys857 : List Nat := []

private def localRows857 : List SemanticReceipt := []

private theorem alignedRows857 :
    localRows857.map SemanticReceipt.core = localKeys857.map (fun c => c % 2^36) := by rfl

private def localPlan857 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch3[59]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[13]'(by decide), batch9[56]'(by decide), batch10[43]'(by decide),
  batch28[0]'(by decide), batch28[52]'(by decide), batch28[55]'(by decide), batch29[45]'(by decide), batch30[4]'(by decide), batch30[5]'(by decide),
  batch31[2]'(by decide), batch31[4]'(by decide), batch31[11]'(by decide), batch31[37]'(by decide), batch31[56]'(by decide), batch33[18]'(by decide),
  batch47[32]'(by decide), batch47[35]'(by decide), batch48[43]'(by decide), batch48[44]'(by decide), batch55[6]'(by decide), batch56[40]'(by decide),
  batch56[63]'(by decide), batch57[2]'(by decide), batch57[5]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys857.contains
  exactCore := true

private def localIndex857 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4433078543887, 3, [3, 4, 7, 8], 39⟩, ⟨4433079059983, 3, [3, 5, 7, 8], 33⟩, ⟨4434154374679, 3, [3, 6, 7, 8], 39⟩, ⟨4434154374695, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434160666127, 3, [3, 6, 7, 8], 29⟩, ⟨4434160667151, 3, [3, 6, 7, 8], 39⟩, ⟨4433087185423, 3, [5, 6, 7, 8], 35⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095312903, 3, [3, 4, 6, 8], 39⟩, ⟨4433120477711, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433078535791, 3, [3, 4, 5, 8], 39⟩, ⟨4433078535983, 3, [3, 4, 5, 8], 39⟩, ⟨4434160666255, 3, [3, 6, 7, 8], 35⟩, ⟨4433086924559, 3, [3, 6, 7, 8], 35⟩, ⟨4434160669199, 3, [3, 6, 7, 8], 39⟩, ⟨4434160666159, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433623804487, 3, [3, 4, 6, 8], 39⟩, ⟨4434154251015, 3, [0, 3, 4, 8], 39⟩, ⟨4434160542279, 3, [2, 3, 4, 8], 39⟩
]

private theorem localIndexSound857 : checkSeedIndex localPlan857 localIndex857 = true :=
  index_of_summary_map localPlan857 (by decide +kernel)

private def localTags857 : Array Nat :=
  #[
  389124902528529085351840493376175735216924289596653579, 392707989210159408267737472195370655353382306636129697797, 478910794095396916935185225777156192890361310372761611, 393282670562959082275060881070387319801100180652603674645,
  1245219856140357006088097015437155995840461993578659844, 7476916687556992881121131275325278133485430058535751691, 1724076483106915375833094144171514594429842410340614151, 394048908193222279366196646182928718629733690770164547603,
  389124902842121404864876850911322553296331969552580613, 478910702594044550103315666604703163752848345680117765, 7189585557046191510021135236912213186372958140729458734, 394426045767932951568677767892603510706866988177905025095,
  389124902842121404864876850911322553296331969552580613, 392899546677006699420502019884486717497642889817381736470, 1724076484021246247956089747844748422940646944629067786, 287354606081584587899441194523416287504268127310647307,
  6040202117995223075968863792880387105691491013954437124, 393282663345814911003334177659390064262618320462584217701, 4405931987586821123977600906335505744719042077313597444, 1245219856140357006088097015437155995837629583174799371,
  478910702594044550030623510585215483565935052010885131, 383128271127728354230635031907163009138782879250972718, 393276675573850678333937090933218476513826941627905474565, 389124902819820659666346227769786835023683371554766926,
  392324860849293483595505068724473035134407041409410732045, 29605079965616173632355897328859955728408
]

private theorem localCoverage857 :
    indexedCliqueCoverage localPlan857 localIndex857 4434162763271 35184099360767 localTags857 = true := by decide +kernel

theorem localCovered857 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162763271 x) (upper : packedSubset x 35184099360767)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan857 localIndex857 localIndexSound857
    localCoverage857 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows857 kept (equal rfl ▸ correct) noClique absent

private def localKeys858 : List Nat := [4434162696719, 4434162696727, 4434162696735, 4434162696743, 4434162696751, 4434162696759]

private def localRows858 : List SemanticReceipt := [(ofCompact SevenBitmap.row648 SevenBitmap.bank648 SevenBitmap.checked648), (ofCompact SevenBitmap.row649 SevenBitmap.bank649 SevenBitmap.checked649), (ofCompact SevenBitmap.row650 SevenBitmap.bank650 SevenBitmap.checked650), (ofCompact SevenBitmap.row651 SevenBitmap.bank651 SevenBitmap.checked651), (ofCompact SevenBitmap.row652 SevenBitmap.bank652 SevenBitmap.checked652), (ofCompact SevenBitmap.row653 SevenBitmap.bank653 SevenBitmap.checked653)]

private theorem alignedRows858 :
    localRows858.map SemanticReceipt.core = localKeys858.map (fun c => c % 2^36) := by rfl

private def localPlan858 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[47]'(by decide), batch1[53]'(by decide),
  batch1[54]'(by decide), batch1[55]'(by decide), batch1[62]'(by decide), batch2[6]'(by decide), batch2[10]'(by decide), batch2[17]'(by decide),
  batch2[21]'(by decide), batch2[22]'(by decide), batch2[27]'(by decide), batch2[33]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide),
  batch5[46]'(by decide), batch5[49]'(by decide), batch6[58]'(by decide), batch7[21]'(by decide), batch7[34]'(by decide), batch7[43]'(by decide),
  batch7[56]'(by decide), batch7[59]'(by decide), batch8[49]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[32]'(by decide),
  batch9[38]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch11[31]'(by decide),
  batch12[23]'(by decide), batch12[41]'(by decide), batch13[9]'(by decide), batch13[18]'(by decide), batch13[19]'(by decide), batch13[61]'(by decide),
  batch14[49]'(by decide), batch14[56]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch16[51]'(by decide), batch17[2]'(by decide),
  batch17[9]'(by decide), batch17[10]'(by decide), batch17[54]'(by decide), batch17[57]'(by decide), batch17[61]'(by decide), batch18[22]'(by decide),
  batch22[55]'(by decide), batch22[61]'(by decide), batch25[11]'(by decide), batch25[19]'(by decide), batch26[22]'(by decide), batch27[30]'(by decide),
  batch31[26]'(by decide), batch31[60]'(by decide), batch32[2]'(by decide), batch32[11]'(by decide), batch32[27]'(by decide), batch33[35]'(by decide),
  batch44[16]'(by decide), batch45[22]'(by decide), batch45[25]'(by decide), batch49[0]'(by decide), batch49[1]'(by decide), batch49[6]'(by decide),
  batch49[8]'(by decide), batch49[16]'(by decide), batch49[23]'(by decide), batch49[24]'(by decide), batch49[62]'(by decide), batch49[63]'(by decide),
  batch50[19]'(by decide), batch50[44]'(by decide), batch53[49]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide), batch53[55]'(by decide),
  batch55[37]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys858.contains
  exactCore := true

private def localIndex858 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩,
  ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433623736847, 3, [3, 4, 7, 8], 33⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433640505871, 3, [4, 5, 8, 9], 24⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩,
  ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩,
  ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502343205391, 3, [5, 6, 7, 8], 23⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4707958407719, 2, [3, 4, 7, 8, 9], 19⟩,
  ⟨4433617699351, 3, [5, 6, 7, 8], 33⟩, ⟨4433617961495, 3, [3, 5, 7, 8], 29⟩, ⟨4433634214423, 3, [4, 5, 8, 9], 27⟩, ⟨4433641030159, 3, [5, 6, 7, 8], 31⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4433684546071, 3, [3, 6, 7, 8], 31⟩,
  ⟨4434161123855, 3, [3, 5, 7, 8], 29⟩, ⟨4434168988199, 3, [4, 5, 8, 9], 23⟩, ⟨4433097278247, 3, [3, 5, 6, 8], 31⟩, ⟨4433097802279, 3, [5, 6, 7, 8], 39⟩, ⟨4434177835543, 3, [3, 4, 5, 8], 31⟩, ⟨4433130832423, 3, [0, 3, 6, 8], 31⟩,
  ⟨22025272836647, 3, [0, 3, 8, 9], 17⟩, ⟨4433617961527, 3, [3, 5, 7, 8], 33⟩, ⟨4433617961751, 3, [3, 5, 7, 8], 37⟩, ⟨4434161123871, 3, [3, 5, 7, 8], 33⟩, ⟨4434161123887, 3, [3, 5, 7, 8], 33⟩, ⟨4434152735503, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434161124135, 3, [3, 5, 7, 8], 33⟩, ⟨4433080566567, 3, [0, 3, 8, 9], 25⟩, ⟨4434154570279, 3, [5, 6, 7, 8], 37⟩, ⟨4434154832423, 3, [3, 5, 7, 8], 29⟩, ⟨4434186289703, 3, [3, 5, 7, 8], 35⟩, ⟨4434187862567, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4434221416999, 3, [3, 6, 7, 8], 39⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound858 : checkSeedIndex localPlan858 localIndex858 = true :=
  index_of_summary_map localPlan858 (by decide +kernel)

private def localTags858 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 4501769958324537076477600872235381652551101162167795744, 395773019753215930889754968859344657793687630725178069058, 396922338795184118388312983604335946882979378286700597327,
  395198382155368978174708376970736948993638214820407349292, 3448164658739854662753715032651046163324459491512877061, 393469798332480601772786120355668882379872139964724936741, 2490341884086712116785739897328952689447691098930614353,
  397975973324067015625336999589176250240233508955662319647, 2298771080231360433293533380542341609270136167521062935, 3927078284404075429324747538668223777602414632341471257, 396634988572560736935022703271052618848750940161045168171,
  3448164658739854662753715032651122349531830448332083242, 389135134000323409075133602027413005021021901441470520, 3448164658739854662753715032651046163324459491512877061, 393374062668419580501713630141279774627074076001830305829,
  2490341883283865893377569550497506449051752849195208786, 392516411191702193064240983918998018206820086696139292703, 2298771080231360433298722904406725274381425133219221526, 3927078284404075429324747538668223777602414632341471257,
  396922338793958977005286146110050104297972173018873200683, 1724076483108318019796277598879264679630011931443007531, 3735513418747962489246745536482261419576510792636825619, 392899653459487909475495050770181008164548463242039066664,
  3160818821779622307883596211190674980865987304187826176, 394144784162601137195663994931804632843379973687892770850, 2490341791983227017628437837943083635804101224978911249, 399795813240413798891929242056840505919541419769417695263,
  2490341791983227017628437837893593697391923978733228109, 394719418838225364470635478123948581408745833847599398943, 2969248110027757063383897408405769634400666177759088698, 397880176276133382525397426547685602453842003604786970656,
  2490341791983227017628437837893517659909755729944449056, 392516411191657591573849114890356199416015514538484957215, 2969248110027757063383897408405769800419111054216204310, 394432029155480087937429118253790529819233086796388696096,
  2969248110027757063383897408405693855175729693493432351, 394432029155480087937423925798469625094170135008873873440, 1163302600896975999007
]

private theorem localCoverage858 :
    indexedCliqueCoverage localPlan858 localIndex858 4434162696711 35184099287871 localTags858 = true := by decide +kernel

theorem localCovered858 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162696711 x) (upper : packedSubset x 35184099287871)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan858 localIndex858 localIndexSound858
    localCoverage858 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows858 kept (equal rfl ▸ correct) noClique absent

private def localKeys859 : List Nat := []

private def localRows859 : List SemanticReceipt := []

private theorem alignedRows859 :
    localRows859.map SemanticReceipt.core = localKeys859.map (fun c => c % 2^36) := by rfl

private def localPlan859 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch5[47]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch7[34]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch8[50]'(by decide),
  batch9[13]'(by decide), batch9[32]'(by decide), batch9[38]'(by decide), batch9[44]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide),
  batch11[31]'(by decide), batch12[23]'(by decide), batch12[39]'(by decide), batch13[9]'(by decide), batch13[19]'(by decide), batch13[61]'(by decide),
  batch14[49]'(by decide), batch14[52]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide), batch22[50]'(by decide),
  batch25[9]'(by decide), batch26[22]'(by decide), batch27[30]'(by decide), batch28[0]'(by decide), batch29[15]'(by decide), batch29[57]'(by decide),
  batch31[36]'(by decide), batch36[37]'(by decide), batch45[22]'(by decide), batch45[24]'(by decide), batch49[1]'(by decide), batch49[5]'(by decide),
  batch49[6]'(by decide), batch49[50]'(by decide), batch50[19]'(by decide), batch50[39]'(by decide), batch54[33]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys859.contains
  exactCore := true

private def localIndex859 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4433617437335, 3, [3, 7, 8, 9], 25⟩,
  ⟨4433634149015, 3, [3, 5, 6, 8], 31⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4433684546071, 3, [3, 6, 7, 8], 31⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4433080500903, 3, [0, 3, 8, 9], 29⟩,
  ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩, ⟨4433617961527, 3, [3, 5, 7, 8], 33⟩, ⟨4433617961623, 3, [3, 5, 7, 8], 37⟩, ⟨4434161123887, 3, [3, 5, 7, 8], 33⟩, ⟨4434152735399, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434152735503, 3, [3, 5, 7, 8], 35⟩, ⟨4434187797159, 3, [3, 5, 6, 8], 35⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4434219319975, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433624253071, 3, [3, 5, 7, 8], 37⟩
]

private theorem localIndexSound859 : checkSeedIndex localPlan859 localIndex859 = true :=
  index_of_summary_map localPlan859 (by decide +kernel)

private def localTags859 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 397018186994762118272203442888863188968928625301099970592, 2969248110027757063383897408405693855174040933825974314, 395868796339569114900923096832624265437754672145439457312,
  3065036388862362857052744223633632371288767138318061604, 393474270595263817820626266354689272550254306646560997409, 2969248110027757063383897408405693854016615700740378668, 393665784308095015917284495452890350687099440898144010272,
  3065036388862362857052744223633632371286233824873418755, 392612208238743782745038118442133751372592804966720208929, 3065036388862362857052744223633632370134438215875170350, 392612208238743782745038118362905588729201258857209397281,
  2298771080231360412176133651123203738453581323061825581, 396443473398607000224067093458945166408469625194168320025, 2298771080231360411963575191868133435659279834587205657, 395006755906019651289926687223499728206878534257069391897,
  1724076483106915354918522323674590442788636061766520855, 392899540922477803498589872893491550541094996219310637075, 1819864762099018821269598799529400316958217723415498783, 395294063743312896578274559622969555523757354954517970968,
  1819864762097626386016269658660413687312379607406415898, 395198282771852669905413779362397276538126570911157518360, 26563380861494370117068005786734937051162
]

private theorem localCoverage859 :
    indexedCliqueCoverage localPlan859 localIndex859 4434162696839 35184099287999 localTags859 = true := by decide +kernel

theorem localCovered859 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162696839 x) (upper : packedSubset x 35184099287999)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan859 localIndex859 localIndexSound859
    localCoverage859 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows859 kept (equal rfl ▸ correct) noClique absent

private def localKeys860 : List Nat := []

private def localRows860 : List SemanticReceipt := []

private theorem alignedRows860 :
    localRows860.map SemanticReceipt.core = localKeys860.map (fun c => c % 2^36) := by rfl

private def localPlan860 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide),
  batch1[10]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[2]'(by decide),
  batch3[4]'(by decide), batch3[30]'(by decide), batch3[56]'(by decide), batch4[2]'(by decide), batch5[29]'(by decide), batch5[41]'(by decide),
  batch5[49]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch6[8]'(by decide), batch7[34]'(by decide), batch7[56]'(by decide),
  batch7[57]'(by decide), batch8[48]'(by decide), batch8[50]'(by decide), batch9[10]'(by decide), batch9[31]'(by decide), batch9[32]'(by decide),
  batch9[44]'(by decide), batch10[0]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[39]'(by decide),
  batch12[41]'(by decide), batch13[9]'(by decide), batch13[18]'(by decide), batch13[19]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide),
  batch14[52]'(by decide), batch14[56]'(by decide), batch15[22]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide),
  batch17[10]'(by decide), batch17[48]'(by decide), batch20[62]'(by decide), batch21[0]'(by decide), batch23[33]'(by decide), batch24[7]'(by decide),
  batch26[22]'(by decide), batch30[52]'(by decide), batch33[0]'(by decide), batch36[37]'(by decide), batch45[36]'(by decide), batch47[56]'(by decide),
  batch49[3]'(by decide), batch50[19]'(by decide), batch50[38]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys860.contains
  exactCore := true

private def localIndex860 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340127, 3, [3, 7, 8, 9], 27⟩,
  ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433623728727, 3, [3, 7, 8, 9], 27⟩,
  ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩,
  ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433624253015, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4433086857807, 3, [2, 3, 8, 9], 25⟩, ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩, ⟨4433624253039, 3, [3, 5, 7, 8], 33⟩, ⟨4434152735335, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434161123919, 3, [3, 5, 7, 8], 41⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433145578087, 3, [3, 5, 6, 8], 39⟩
]

private theorem localIndexSound860 : checkSeedIndex localPlan860 localIndex860 = true :=
  index_of_summary_map localPlan860 (by decide +kernel)

private def localTags860 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 398263314776522334626556143722320174325001624042518609951, 2490341791983227017628437837893593605157922079372152888, 394623636405397308000604265686988064112659001832430895135,
  2969248110027757063383897408405769505269798422669692982, 397497050929415272639617362369416194076864184945372889120, 2490341791983227017628437837893517659907785349271851028, 392707977518793040419056385641379663801499399925845196831,
  2969248110027757063383897408405769560610312148839895062, 394432032078550265175112913372299939040559055473985257504, 2969248110027757063383897408405693855172070514500440085, 394432032078550265175102528699343826225066475972148133920,
  1819864762097640316148803026286216837377454369303302164, 396539274830376529064745808264651732993685130337519730712, 1819864762097626385943579483359496583477424305196896313, 396251930454761826782725521333840834280524472661405401112,
  2298771080231360433257184133392798360304619342757171239, 396060362667150569462378095413472758751887005445888016409, 1819864762097626364566893237489047429595123356355989537, 396443495321466078490224921625739563580272520690323226648,
  1724076483106940216461456822820850476297902225870950436, 396634988572648540312929671361244314416003348346057523219, 287354607644008430038740388629906347032508792488333353, 3160818821779622307883271846162057882137266168646664196,
  397975967478461886521101989831500708347066100498508808226, 3160818821779622307883271846162057882137265992822755355, 397401265574074553138153311490872412599020749518838956066, 3256601254607680139049144342970379946981235082937372686,
  393665852998984190430365817221438598128870005172679213092, 3160818821779622307883271846162057882137265992552943668, 398071707526961914236189775864359687432015104942851489826, 3256601254607680139049144342970379946981235082936782850,
  392516493034991049621509515360781740356148691564138070052, 304947597325
]

private theorem localCoverage860 :
    indexedCliqueCoverage localPlan860 localIndex860 4434162696775 35184099288063 localTags860 = true := by decide +kernel

theorem localCovered860 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162696775 x) (upper : packedSubset x 35184099288063)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan860 localIndex860 localIndexSound860
    localCoverage860 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows860 kept (equal rfl ▸ correct) noClique absent

private def localKeys861 : List Nat := []

private def localRows861 : List SemanticReceipt := []

private theorem alignedRows861 :
    localRows861.map SemanticReceipt.core = localKeys861.map (fun c => c % 2^36) := by rfl

private def localPlan861 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch8[50]'(by decide), batch9[13]'(by decide), batch9[38]'(by decide), batch23[33]'(by decide), batch28[0]'(by decide), batch30[22]'(by decide),
  batch30[61]'(by decide), batch31[40]'(by decide), batch47[46]'(by decide), batch49[21]'(by decide), batch49[22]'(by decide), batch49[23]'(by decide),
  batch49[26]'(by decide), batch49[51]'(by decide), batch49[63]'(by decide), batch50[19]'(by decide), batch55[14]'(by decide), batch55[15]'(by decide),
  batch56[35]'(by decide), batch56[39]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys861.contains
  exactCore := true

private def localIndex861 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433081029159, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434160603663, 3, [3, 6, 7, 8], 39⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4434152219431, 3, [3, 4, 7, 8], 43⟩, ⟨4434154312215, 3, [3, 6, 7, 8], 35⟩, ⟨4434154312231, 3, [3, 6, 7, 8], 29⟩, ⟨4434154570279, 3, [5, 6, 7, 8], 37⟩,
  ⟨4434168992263, 3, [3, 4, 6, 8], 43⟩, ⟨4433114059559, 3, [3, 5, 6, 8], 31⟩, ⟨4434187862567, 3, [3, 6, 7, 8], 35⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4434154312295, 3, [3, 6, 7, 8], 35⟩, ⟨4434154312359, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434152215159, 3, [3, 4, 5, 8], 39⟩, ⟨4434154312247, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound861 : checkSeedIndex localPlan861 localIndex861 = true :=
  index_of_summary_map localPlan861 (by decide +kernel)

private def localTags861 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 6040196271988668307839320163868464093781291939415330826, 393761573957532027114175519473458898722253364001440530435, 392893551688478100903004520718902107711088671047874449421,
  392893550227267768736328903929992551647398130030458961983, 1245160025896176247348952181842932688940292745405530117, 383128269899792551268478948438075799538777170152263689, 287435079993164534909289666603087304105246320411672581,
  389136594297700741560219816575464028985058442967580676, 392707992041906649967721817524517092431109586339265581062, 24160437798644948563078387084915691552773
]

private theorem localCoverage861 :
    indexedCliqueCoverage localPlan861 localIndex861 4434162700807 35184099292159 localTags861 = true := by decide +kernel

theorem localCovered861 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162700807 x) (upper : packedSubset x 35184099292159)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan861 localIndex861 localIndexSound861
    localCoverage861 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows861 kept (equal rfl ▸ correct) noClique absent

private def localKeys862 : List Nat := []

private def localRows862 : List SemanticReceipt := []

private theorem alignedRows862 :
    localRows862.map SemanticReceipt.core = localKeys862.map (fun c => c % 2^36) := by rfl

private def localPlan862 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch3[56]'(by decide), batch5[32]'(by decide), batch5[47]'(by decide), batch5[63]'(by decide), batch8[50]'(by decide), batch19[37]'(by decide),
  batch19[39]'(by decide), batch22[55]'(by decide), batch22[60]'(by decide), batch23[25]'(by decide), batch23[33]'(by decide), batch23[34]'(by decide),
  batch26[22]'(by decide), batch27[30]'(by decide), batch30[58]'(by decide), batch45[13]'(by decide), batch45[14]'(by decide), batch45[15]'(by decide),
  batch46[3]'(by decide), batch48[34]'(by decide), batch49[19]'(by decide), batch49[20]'(by decide), batch49[21]'(by decide), batch54[9]'(by decide),
  batch55[13]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys862.contains
  exactCore := true

private def localIndex862 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩, ⟨4433617699351, 3, [5, 6, 7, 8], 33⟩, ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433623738903, 2, [3, 4, 6, 7, 8], 32⟩,
  ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4433684546071, 3, [3, 6, 7, 8], 31⟩, ⟨4434160601615, 3, [3, 6, 7, 8], 39⟩, ⟨4433617439287, 3, [3, 6, 7, 8], 35⟩, ⟨4433617439319, 3, [3, 6, 7, 8], 35⟩, ⟨4433617439383, 3, [3, 6, 7, 8], 29⟩,
  ⟨4433634216455, 3, [3, 4, 6, 8], 35⟩, ⟨4434152213095, 3, [3, 4, 5, 8], 35⟩, ⟨4434154310167, 3, [3, 6, 7, 8], 29⟩, ⟨4434154310183, 3, [3, 6, 7, 8], 39⟩, ⟨4434154312215, 3, [3, 6, 7, 8], 35⟩, ⟨4433617439639, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434154310423, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound862 : checkSeedIndex localPlan862 localIndex862 = true :=
  index_of_summary_map localPlan862 (by decide +kernel)

private def localTags862 : Array Nat :=
  #[
  1724076483108314936127189724446930848727408803406282764, 393659797997611507483733051401634102574799653418349101075, 389140979336435482638523086152752538986371645220716549, 1245160026273904987296163616064612357081119906767114254,
  392420628758205100967065001688097996207516478406183288850, 484921859787317576116240710838589910550065615489732629, 287354606081584587920210381947884191464569213780688909, 6040194810487031997783502485331383517763419453268492292,
  393180893140890211529602799654537691445919045906484953091, 393851373002167626568569235296532293207172281993051570181, 478910702594044549739530051120671343667377170110877706, 383128271127729715360102794889179579820220992613318702,
  393659799459089451293782323420158041672988233681754521605, 394336259876611380704960477489274533782969011255969841215, 4405931987586821123977600906451563565314427118257307652, 287435079970863789726335934022648996932302169493016597,
  389119056367252710261247424632022983424656927000690692, 1245160026273904987296163616064612357085060517786357769, 34709191173431725417764433969483074240530
]

private theorem localCoverage862 :
    indexedCliqueCoverage localPlan862 localIndex862 4434162698759 35184099294207 localTags862 = true := by decide +kernel

theorem localCovered862 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162698759 x) (upper : packedSubset x 35184099294207)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan862 localIndex862 localIndexSound862
    localCoverage862 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows862 kept (equal rfl ▸ correct) noClique absent

private def localKeys863 : List Nat := []

private def localRows863 : List SemanticReceipt := []

private theorem alignedRows863 :
    localRows863.map SemanticReceipt.core = localKeys863.map (fun c => c % 2^36) := by rfl

private def localPlan863 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[60]'(by decide), batch3[30]'(by decide), batch3[33]'(by decide), batch3[56]'(by decide), batch3[61]'(by decide), batch4[4]'(by decide),
  batch4[28]'(by decide), batch5[49]'(by decide), batch6[8]'(by decide), batch6[12]'(by decide), batch7[34]'(by decide), batch8[50]'(by decide),
  batch19[29]'(by decide), batch19[30]'(by decide), batch19[31]'(by decide), batch19[32]'(by decide), batch19[33]'(by decide), batch23[18]'(by decide),
  batch23[21]'(by decide), batch23[25]'(by decide), batch23[33]'(by decide), batch23[34]'(by decide), batch30[35]'(by decide), batch30[56]'(by decide),
  batch30[58]'(by decide), batch30[61]'(by decide), batch45[12]'(by decide), batch47[43]'(by decide), batch48[27]'(by decide), batch48[28]'(by decide),
  batch48[30]'(by decide), batch48[31]'(by decide), batch49[17]'(by decide), batch49[18]'(by decide), batch56[38]'(by decide)
]
  ears := group12_sharedEarTable
  accepted := localKeys863.contains
  exactCore := true

private def localIndex863 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩,
  ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩,
  ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩, ⟨4433623729695, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433623729751, 3, [3, 6, 7, 8], 35⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433623738903, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4434160543255, 3, [3, 4, 6, 8], 43⟩, ⟨4434160600591, 3, [3, 6, 7, 8], 29⟩,
  ⟨4434160601615, 3, [3, 6, 7, 8], 39⟩, ⟨4434160603663, 3, [3, 6, 7, 8], 39⟩, ⟨4433617438359, 3, [3, 6, 7, 8], 35⟩, ⟨4434152212071, 3, [3, 4, 5, 8], 35⟩, ⟨4434160600623, 3, [3, 6, 7, 8], 39⟩, ⟨4434160600719, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434160600847, 3, [3, 6, 7, 8], 35⟩, ⟨4434160600855, 3, [3, 6, 7, 8], 35⟩, ⟨4434154309143, 3, [3, 6, 7, 8], 35⟩, ⟨4434154309159, 3, [3, 6, 7, 8], 39⟩, ⟨4434160600607, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound863 : checkSeedIndex localPlan863 localIndex863 = true :=
  index_of_summary_map localPlan863 (by decide +kernel)

private def localTags863 : Array Nat :=
  #[
  389157056055166759583714683556281295441620673244168203, 392516417036972806226513745868689230156516629602112438277, 395485662132073616898568872023542853063620844456010649628, 4405931987586821123977605348098216495617860746246160388,
  287435080193871241748314737752426486446454817039912993, 1245159934552329379942976801969709936975232969902194692, 4405931987586821123977600906422624016908249254361960477, 2490341791983227017628437837893517659908911266087112731,
  287435080126969006137143764317918052872393101122998295, 1245159934552322914578004670313604018742991017954574340, 395479697743890265818772865387434568755828138931807916062, 7189578249404203446856662768085006539484353552521691141,
  395485663593575254229471790227227685779888365353088450631, 1245160026541513929678531093763041992066032123785052164, 478910702594044550030624699007653418891927938468089887, 6040209425503410751330557396360425627093649395204292654,
  395485632993362419486371457589653330798429946569560424451, 395479697743890265818772865387349869609232216467915210756, 766395383504659677870940542423223672492139851780259845, 393665807692076608977739718337426589664160362949708611587,
  4405931987586821123977600906335505744719042077313794052, 478910702594063286625627607556684685059957132525637665, 6040222579018146389174454308574576370123407572804370478, 389158517268281393874842990662696157078356898263269384,
  1724076483108319019515592775708492409238196734889627672, 287354606081584587925402678818508277292623731641094170, 484918935848808496444571269986261626429712302906605572, 392612213993717299072555128783650602934975855938984939532,
  29605079965616176050207538246968165666827
]

private theorem localCoverage863 :
    indexedCliqueCoverage localPlan863 localIndex863 4434162697735 35184099295231 localTags863 = true := by decide +kernel

theorem localCovered863 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162697735 x) (upper : packedSubset x 35184099295231)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan863 localIndex863 localIndexSound863
    localCoverage863 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows863 kept (equal rfl ▸ correct) noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def group13_sharedEarTable : Array Nat := #[
  15446009154, 15443060034, 15476483394, 15441831234, 15439587234, 15443056194, 15446009153, 15443060033, 15476483393,
  15441831233, 15443056193, 15693355074, 15693355073, 9757566817, 9757555297, 15389468513, 15389456993, 15695701314,
  15439587233, 15194350914, 15194350913, 10899383617, 14049323154, 14049507474, 14049376914, 14049388434, 14051604114,
  14051419794, 15693334674, 14103831954, 14100882834, 11151041857, 11148092737, 11181516097, 11146863937, 11144619937,
  11148088897, 14300981394, 14301165714, 14623982994, 14671168914, 14584096914, 14052534114, 14052522594, 15389468514,
  15389456994, 14052534113, 14052522593, 11094501217, 11094489697, 14938359954, 14049323393, 9754356097
]

private def localKeys864 : List Nat := [4434162827791, 4434162827799, 4434162827807, 4434162827815, 4434162827823, 4434162827831]

private def localRows864 : List SemanticReceipt := [(ofCompact SevenBitmap.row666 SevenBitmap.bank666 SevenBitmap.checked666), (ofCompact SevenBitmap.row667 SevenBitmap.bank667 SevenBitmap.checked667), (ofCompact SevenBitmap.row668 SevenBitmap.bank668 SevenBitmap.checked668), (ofCompact SevenBitmap.row669 SevenBitmap.bank669 SevenBitmap.checked669), (ofCompact SevenBitmap.row670 SevenBitmap.bank670 SevenBitmap.checked670), (ofCompact SevenBitmap.row671 SevenBitmap.bank671 SevenBitmap.checked671)]

private theorem alignedRows864 :
    localRows864.map SemanticReceipt.core = localKeys864.map (fun c => c % 2^36) := by rfl

private def localPlan864 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[47]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide),
  batch1[55]'(by decide), batch1[62]'(by decide), batch2[10]'(by decide), batch2[17]'(by decide), batch2[18]'(by decide), batch2[27]'(by decide),
  batch2[33]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch5[49]'(by decide), batch6[58]'(by decide), batch7[21]'(by decide),
  batch7[34]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch8[15]'(by decide), batch8[49]'(by decide),
  batch8[50]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[32]'(by decide), batch9[38]'(by decide), batch9[56]'(by decide),
  batch10[1]'(by decide), batch10[2]'(by decide), batch11[4]'(by decide), batch11[17]'(by decide), batch12[23]'(by decide), batch12[41]'(by decide),
  batch12[50]'(by decide), batch13[9]'(by decide), batch13[18]'(by decide), batch13[19]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide),
  batch14[56]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch16[51]'(by decide), batch17[2]'(by decide), batch17[9]'(by decide),
  batch17[10]'(by decide), batch17[57]'(by decide), batch17[61]'(by decide), batch18[22]'(by decide), batch18[51]'(by decide), batch19[2]'(by decide),
  batch22[55]'(by decide), batch22[61]'(by decide), batch25[11]'(by decide), batch26[22]'(by decide), batch27[30]'(by decide), batch29[43]'(by decide),
  batch30[3]'(by decide), batch30[16]'(by decide), batch30[17]'(by decide), batch30[26]'(by decide), batch31[26]'(by decide), batch32[9]'(by decide),
  batch32[11]'(by decide), batch32[26]'(by decide), batch33[5]'(by decide), batch33[50]'(by decide), batch33[55]'(by decide), batch36[37]'(by decide),
  batch45[22]'(by decide), batch47[46]'(by decide), batch48[13]'(by decide), batch48[14]'(by decide), batch48[20]'(by decide), batch49[6]'(by decide),
  batch49[25]'(by decide), batch49[32]'(by decide), batch53[49]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide), batch53[55]'(by decide),
  batch55[37]'(by decide), batch55[42]'(by decide), batch55[52]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys864.contains
  exactCore := true

private def localIndex864 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩,
  ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433640505871, 3, [4, 5, 8, 9], 24⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682973207, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4707958407719, 2, [3, 4, 7, 8, 9], 19⟩, ⟨22025801515543, 3, [0, 7, 8, 9], 19⟩, ⟨22026338320935, 3, [3, 4, 7, 9], 19⟩,
  ⟨4433617699351, 3, [5, 6, 7, 8], 33⟩, ⟨4433617961495, 3, [3, 5, 7, 8], 29⟩, ⟨4433634214423, 3, [4, 5, 8, 9], 27⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4433684546071, 3, [3, 6, 7, 8], 31⟩, ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433080632103, 3, [3, 7, 8, 9], 25⟩, ⟨4434154635799, 3, [5, 6, 7, 8], 37⟩, ⟨4433080893991, 3, [5, 6, 7, 8], 33⟩, ⟨4433081156135, 3, [3, 5, 7, 8], 29⟩, ⟨4434161123855, 3, [3, 5, 7, 8], 29⟩, ⟨4433097409063, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433097802279, 3, [5, 6, 7, 8], 39⟩, ⟨4433104093711, 3, [5, 6, 7, 8], 39⟩, ⟨4433114186279, 3, [3, 6, 7, 8], 35⟩, ⟨4433146167847, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433147740711, 3, [3, 6, 7, 8], 31⟩, ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩,
  ⟨4433617961527, 3, [3, 5, 7, 8], 33⟩, ⟨4434152219431, 3, [3, 4, 7, 8], 43⟩, ⟨4434154897951, 3, [3, 5, 7, 8], 33⟩, ⟨4433081156143, 3, [3, 5, 7, 8], 33⟩, ⟨4433081156391, 3, [3, 5, 7, 8], 37⟩, ⟨4434152735503, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434168988455, 3, [3, 4, 5, 8], 39⟩, ⟨4433097933319, 3, [0, 3, 5, 8], 35⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩, ⟨4708501570063, 3, [5, 7, 8, 9], 25⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound864 : checkSeedIndex localPlan864 localIndex864 = true :=
  index_of_summary_map localPlan864 (by decide +kernel)

private def localTags864 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 4501769958324537076477600872235381652551101162167795744, 395581456349083756366071167436325084568557800804319629365, 396826556362467565984556791204020362715810780881654911046,
  398646488353441204146595491847738477179927045118907322411, 3160818821779622307883271846162057882137265992822951998, 102683263547854352092292315526021412016801206910222336034, 397784444995884932701596955644870932586617563760598582321,
  396060362666213938164268270303303791000091116101122523161, 393665857384827148155828319504222280717686047511267643425, 3543948553069548463693038366298161444731910337900707853, 400083115163949780512797743496661086088193803603369459750,
  2969248110029162110550079825469724999849848884867502131, 397784389458800414062652267123582681479063392851155025952, 2969248110027757063383897408405693854016615717923524680, 4501769958324537076477600872235381652551101162167795744,
  392516462344326403582871312985873245474341805417376452620, 396635061647841910584068234661193628821517572950482620417, 398742194786645367990976344696322936671947107114533916714, 3256601254607680139049144342970379946981235082938617871,
  105743804447663784481708233155914420398016497076660404260, 18108616285581839050948352298638049437663304344233185289, 3065036388862362857052744223633632370134438331840139339, 393468298808875166357032767152984098399812755080557494305,
  392420628758874136253917015847498250681715807095534650447, 396251928993260203063117279967694540099225750276201320466, 4405931987586821124263502311668434483074853288630423590, 398065769354731811437320001168305881902581063105041793037,
  484932181198034299922655185543934558701193268661522436, 393564063703438262915892356776051848675701016933627461645, 1251159490585749566218166744515854587840953552630190080, 392324863772698178816746663968130152774107720970788864018,
  478910794407612135003225218118544357366979926650589228, 394904997301695915666955910424808369211367413665538113549, 1251172643877484217436533536375282220225243629075959857, 392708008118937573663977105576505388097974680934390366226,
  1245160027434927007077917227248928325032193191947407406, 392324863772698178816746663968130152774107720970788864018, 92166483620987214746500879257392712319547870875692
]

private theorem localCoverage864 :
    indexedCliqueCoverage localPlan864 localIndex864 4434162827783 35184099418943 localTags864 = true := by decide +kernel

theorem localCovered864 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162827783 x) (upper : packedSubset x 35184099418943)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan864 localIndex864 localIndexSound864
    localCoverage864 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows864 kept (equal rfl ▸ correct) noClique absent

private def localKeys865 : List Nat := []

private def localRows865 : List SemanticReceipt := []

private theorem alignedRows865 :
    localRows865.map SemanticReceipt.core = localKeys865.map (fun c => c % 2^36) := by rfl

private def localPlan865 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch5[47]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch7[34]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch8[50]'(by decide),
  batch9[13]'(by decide), batch9[32]'(by decide), batch9[38]'(by decide), batch9[44]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide),
  batch11[13]'(by decide), batch12[23]'(by decide), batch12[39]'(by decide), batch12[50]'(by decide), batch13[19]'(by decide), batch14[49]'(by decide),
  batch14[52]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide), batch22[50]'(by decide), batch23[33]'(by decide),
  batch24[52]'(by decide), batch26[22]'(by decide), batch27[30]'(by decide), batch28[0]'(by decide), batch29[15]'(by decide), batch29[40]'(by decide),
  batch29[43]'(by decide), batch29[57]'(by decide), batch31[36]'(by decide), batch33[5]'(by decide), batch33[43]'(by decide), batch36[37]'(by decide),
  batch45[24]'(by decide), batch48[19]'(by decide), batch56[62]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys865.contains
  exactCore := true

private def localIndex865 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4433617437335, 3, [3, 7, 8, 9], 25⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩,
  ⟨4433632248471, 3, [3, 4, 5, 8], 39⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4433684546071, 3, [3, 6, 7, 8], 31⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩, ⟨4433080500903, 3, [0, 3, 8, 9], 29⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433114186279, 3, [3, 6, 7, 8], 35⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩,
  ⟨4433617961623, 3, [3, 5, 7, 8], 37⟩, ⟨4433081156263, 3, [3, 5, 7, 8], 37⟩, ⟨4433617445511, 3, [3, 4, 7, 8], 39⟩
]

private theorem localIndexSound865 : checkSeedIndex localPlan865 localIndex865 = true :=
  index_of_summary_map localPlan865 (by decide +kernel)

private def localTags865 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 396635055802037465528176677314457093127352396070265094176, 2969248110027757063383897408405693855174040933826105388, 395868796339569115241200271377476031540789667413624946720,
  3065036388862362857052744223633632371288767138318258212, 393474270595263817820626266275459901110170072948865630241, 2969248110027757063383897408405693854016615808114561072, 393665784308095015917279303156031815859470910401814790176,
  3065036388862362857052744223633632371286233824872697859, 392612208238743782745038118362905588858328467373176258593, 3065036388862362857052744223633632370134438379083927593, 392612208238743782745038118283677426214936921263665446945,
  2298771080231360412176133651123203738453581469090713641, 396826595822299534362565615982623444925075702949934137369, 2298771080231360411963576697203221243575745192114655257, 394910973473191595160177841707476465448346695044494393369,
  1724076483106915354918522878271727987298766995445518359, 392899540922477803498589872893491550541094996219310637075, 1819864762099035495105577370916972422463618725250207774, 395198282772008778524627162933772661199781183759381495832,
  1819864762097626386016269658653160132394691832358178842, 395102501800548551851766382673200382214150399716021043224, 26563380861494365281364727328218238226458
]

private theorem localCoverage865 :
    indexedCliqueCoverage localPlan865 localIndex865 4434162827911 35184099419071 localTags865 = true := by decide +kernel

theorem localCovered865 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162827911 x) (upper : packedSubset x 35184099419071)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan865 localIndex865 localIndexSound865
    localCoverage865 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows865 kept (equal rfl ▸ correct) noClique absent

private def localKeys866 : List Nat := []

private def localRows866 : List SemanticReceipt := []

private theorem alignedRows866 :
    localRows866.map SemanticReceipt.core = localKeys866.map (fun c => c % 2^36) := by rfl

private def localPlan866 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide), batch1[10]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[2]'(by decide), batch3[4]'(by decide),
  batch3[30]'(by decide), batch3[56]'(by decide), batch5[29]'(by decide), batch5[41]'(by decide), batch5[49]'(by decide), batch5[59]'(by decide),
  batch5[60]'(by decide), batch6[8]'(by decide), batch7[34]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide), batch8[48]'(by decide),
  batch8[50]'(by decide), batch9[10]'(by decide), batch9[31]'(by decide), batch9[32]'(by decide), batch9[44]'(by decide), batch10[0]'(by decide),
  batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[39]'(by decide), batch12[41]'(by decide), batch12[50]'(by decide),
  batch13[18]'(by decide), batch13[19]'(by decide), batch14[49]'(by decide), batch14[52]'(by decide), batch14[56]'(by decide), batch15[22]'(by decide),
  batch15[60]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[10]'(by decide), batch17[48]'(by decide), batch20[62]'(by decide),
  batch21[0]'(by decide), batch23[33]'(by decide), batch24[7]'(by decide), batch26[22]'(by decide), batch28[0]'(by decide), batch29[40]'(by decide),
  batch30[32]'(by decide), batch30[52]'(by decide), batch33[0]'(by decide), batch33[5]'(by decide), batch33[43]'(by decide), batch33[55]'(by decide),
  batch36[37]'(by decide), batch47[46]'(by decide), batch47[54]'(by decide), batch47[56]'(by decide), batch48[16]'(by decide), batch49[3]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys866.contains
  exactCore := true

private def localIndex866 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340127, 3, [3, 7, 8, 9], 27⟩, ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩,
  ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433623728727, 3, [3, 7, 8, 9], 27⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩,
  ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩,
  ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433624253015, 3, [3, 5, 7, 8], 35⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩, ⟨4433086857807, 3, [2, 3, 8, 9], 25⟩, ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4433114186279, 3, [3, 6, 7, 8], 35⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4433147740711, 3, [3, 6, 7, 8], 31⟩,
  ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩, ⟨4434152219431, 3, [3, 4, 7, 8], 43⟩, ⟨4433079059055, 3, [3, 5, 7, 8], 37⟩, ⟨4434152735335, 3, [3, 5, 7, 8], 35⟩, ⟨4434154897999, 3, [3, 5, 7, 8], 33⟩, ⟨4434161123919, 3, [3, 5, 7, 8], 41⟩
]

private theorem localIndexSound866 : checkSeedIndex localPlan866 localIndex866 = true :=
  index_of_summary_map localPlan866 (by decide +kernel)

private def localTags866 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 397975968940052719686916051977568965047047057739178049567, 2490341791983227017628437837893593568263870999179366456, 394432071539785796210640958247831197307491977087651151903,
  2969248110027757063383897408405769486822772861098397747, 397209705092455041645891963678035755264949772118220931104, 2490341791983227017628437837893517659920170243951955986, 392612195085942682523246331611139382908892485786840072223,
  2969248110027757063383897408405769542163849567286792212, 394240468674418090311136360196941554042910123156524040224, 2969248110027757063383897408405693855171789030934056979, 394240468674418090311125975523986650171683902357571174432,
  1819864762097640316148803026286216837378017314961559570, 396251927531936961485331599120988089227885694559270273048, 1819864762097626386130502011815261015961098821627285564, 395964583156344559948509842813318726232997685244661923864,
  2298771080231360433329876210180496618486532229358882851, 395677234397362283019478969879347541324686786116697325593, 1819864762097626364566893079031513419906038356126273567, 396156148022981909420413651235792848377927788189061808152,
  1724076483106940216456264367512035212344718586659803170, 396347645658713885406788950670512095725802186399142117395, 287354607644008089751180933146002624703359198718726182, 3160818821779622307883271846162057882137266168646664196,
  398359088440697383457944418764270093129915558797376749602, 3160818821779622307883271846162057882137265992824524825, 397113919737092021399234574552433508596374224376521031714, 3256601254607680139049144342970379946981235082939928589,
  393570067643130557872755119159912931238609613907273908260, 3160818821779622307883271846162057882137265992552943665, 397401239266286848699070460213756572895915907637966012450, 3256601254607680139049144342970379946981235082937503745,
  392420703294654806156676152608368271840579928159740887076, 304947597324
]

private theorem localCoverage866 :
    indexedCliqueCoverage localPlan866 localIndex866 4434162827847 35184099419135 localTags866 = true := by decide +kernel

theorem localCovered866 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162827847 x) (upper : packedSubset x 35184099419135)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan866 localIndex866 localIndexSound866
    localCoverage866 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows866 kept (equal rfl ▸ correct) noClique absent

private def localKeys867 : List Nat := []

private def localRows867 : List SemanticReceipt := []

private theorem alignedRows867 :
    localRows867.map SemanticReceipt.core = localKeys867.map (fun c => c % 2^36) := by rfl

private def localPlan867 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch9[10]'(by decide), batch9[13]'(by decide), batch9[38]'(by decide), batch28[0]'(by decide), batch30[9]'(by decide), batch30[10]'(by decide),
  batch30[22]'(by decide), batch30[61]'(by decide), batch31[40]'(by decide), batch33[5]'(by decide), batch33[55]'(by decide), batch34[59]'(by decide),
  batch47[46]'(by decide), batch47[48]'(by decide), batch48[3]'(by decide), batch48[4]'(by decide), batch49[23]'(by decide), batch49[26]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys867.contains
  exactCore := true

private def localIndex867 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434154377751, 3, [3, 6, 7, 8], 39⟩, ⟨4434154377767, 3, [3, 6, 7, 8], 29⟩,
  ⟨4433081029159, 3, [3, 5, 7, 8], 41⟩, ⟨4434160603663, 3, [3, 6, 7, 8], 39⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433114186279, 3, [3, 6, 7, 8], 35⟩, ⟨4433147740711, 3, [3, 6, 7, 8], 31⟩, ⟨4436299694631, 3, [5, 7, 8], 32⟩,
  ⟨4434152219431, 3, [3, 4, 7, 8], 43⟩, ⟨4434152223271, 3, [3, 4, 7, 8], 43⟩, ⟨4433080636007, 3, [3, 6, 7, 8], 35⟩, ⟨4434154377895, 3, [3, 6, 7, 8], 35⟩, ⟨4434154570279, 3, [5, 6, 7, 8], 37⟩, ⟨4434168992263, 3, [3, 4, 6, 8], 43⟩
]

private theorem localIndexSound867 : checkSeedIndex localPlan867 localIndex867 = true :=
  index_of_summary_map localPlan867 (by decide +kernel)

private def localTags867 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 484901397829157122687229822558521099438783029297086490, 2490341791983227017628437837943083635804101224978911236, 392989331198237376654092319913402424195248970929895964703,
  392707973133773807260457150370087645589981814098470633477, 393755599338548715841296055219977790547868278387055722500, 383128269899792551268478789981750789456845992350191617, 287435079948563044517420717161625808656288754447548421,
  484901397829157122739151523502865013482808646134202372, 392612187777942478170142960503411257433118258780823162884, 1309739957478882545668
]

private theorem localCoverage867 :
    indexedCliqueCoverage localPlan867 localIndex867 4434162831879 35184099423231 localTags867 = true := by decide +kernel

theorem localCovered867 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162831879 x) (upper : packedSubset x 35184099423231)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan867 localIndex867 localIndexSound867
    localCoverage867 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows867 kept (equal rfl ▸ correct) noClique absent

private def localKeys868 : List Nat := []

private def localRows868 : List SemanticReceipt := []

private theorem alignedRows868 :
    localRows868.map SemanticReceipt.core = localKeys868.map (fun c => c % 2^36) := by rfl

private def localPlan868 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch3[56]'(by decide), batch5[32]'(by decide), batch5[47]'(by decide), batch5[63]'(by decide), batch8[50]'(by decide), batch11[13]'(by decide),
  batch19[37]'(by decide), batch19[39]'(by decide), batch22[60]'(by decide), batch23[25]'(by decide), batch23[33]'(by decide), batch23[34]'(by decide),
  batch26[22]'(by decide), batch27[30]'(by decide), batch30[6]'(by decide), batch30[7]'(by decide), batch30[16]'(by decide), batch30[58]'(by decide),
  batch31[57]'(by decide), batch45[14]'(by decide), batch48[1]'(by decide), batch49[20]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys868.contains
  exactCore := true

private def localIndex868 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩,
  ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩, ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433623738903, 2, [3, 4, 6, 7, 8], 32⟩,
  ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4433684546071, 3, [3, 6, 7, 8], 31⟩, ⟨4434154375703, 3, [3, 6, 7, 8], 29⟩, ⟨4434154375719, 3, [3, 6, 7, 8], 35⟩, ⟨4434154635799, 3, [5, 6, 7, 8], 37⟩, ⟨4434160601615, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434169055751, 3, [3, 4, 6, 8], 43⟩, ⟨4433617439319, 3, [3, 6, 7, 8], 35⟩, ⟨4434154375959, 3, [3, 6, 7, 8], 35⟩, ⟨4434154310183, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound868 : checkSeedIndex localPlan868 localIndex868 = true :=
  index_of_summary_map localPlan868 (by decide +kernel)

private def localTags868 : Array Nat :=
  #[
  1724076483108312894432988198816150068479764212797014028, 394336246722964232372141250560093939118542572080682500115, 1245160026273904987296163616064613372791999985899077636, 478910702594044550030624065182353157203274548900007956,
  392803770090608899967593438125875984819355844700913598510, 6040212348506682690877457485472343481724305782938013709, 394336251107156937994191007121582917458580884438259073027, 394330326088240849175004105116987137721518725076230406148,
  383128271127726993101167031240659043244177966116962309, 393180893140912512274718578521880943764653803906142175237, 1724076483108314936127189724446930848727409104322428933, 51042723697164800321402102038042257657875
]

private theorem localCoverage868 :
    indexedCliqueCoverage localPlan868 localIndex868 4434162829831 35184099425279 localTags868 = true := by decide +kernel

theorem localCovered868 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162829831 x) (upper : packedSubset x 35184099425279)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan868 localIndex868 localIndexSound868
    localCoverage868 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows868 kept (equal rfl ▸ correct) noClique absent

private def localKeys869 : List Nat := []

private def localRows869 : List SemanticReceipt := []

private theorem alignedRows869 :
    localRows869.map SemanticReceipt.core = localKeys869.map (fun c => c % 2^36) := by rfl

private def localPlan869 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[21]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch3[30]'(by decide), batch3[33]'(by decide), batch4[28]'(by decide),
  batch5[49]'(by decide), batch6[8]'(by decide), batch6[12]'(by decide), batch7[34]'(by decide), batch19[29]'(by decide), batch19[30]'(by decide),
  batch19[32]'(by decide), batch19[33]'(by decide), batch23[25]'(by decide), batch30[4]'(by decide), batch30[5]'(by decide), batch30[56]'(by decide),
  batch30[58]'(by decide), batch30[61]'(by decide), batch31[21]'(by decide), batch47[35]'(by decide), batch48[27]'(by decide), batch48[28]'(by decide),
  batch48[30]'(by decide), batch49[18]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys869.contains
  exactCore := true

private def localIndex869 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4434154374679, 3, [3, 6, 7, 8], 39⟩, ⟨4434154374695, 3, [3, 6, 7, 8], 35⟩, ⟨4434160600591, 3, [3, 6, 7, 8], 29⟩,
  ⟨4434160601615, 3, [3, 6, 7, 8], 39⟩, ⟨4434160603663, 3, [3, 6, 7, 8], 39⟩, ⟨4433087317519, 3, [3, 5, 7, 8], 41⟩, ⟨4433078535983, 3, [3, 4, 5, 8], 39⟩, ⟨4434160600623, 3, [3, 6, 7, 8], 39⟩, ⟨4434160600719, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434160600847, 3, [3, 6, 7, 8], 35⟩, ⟨4434154309159, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound869 : checkSeedIndex localPlan869 localIndex869 = true :=
  index_of_summary_map localPlan869 (by decide +kernel)

private def localTags869 : Array Nat :=
  #[
  389132210148219465859084627508017907995264376789270539, 392803761412453697231731532439022218202015191572742471685, 393761595880502595175938719368026015040287815577924538374, 383128269899811628021235158652271567909564700242018308,
  393468237516460308237873968365813625085124669443704487941, 394521847108981646318893318073259210607750463088509517887, 4405931987586821123977600906422623961568017020348534784, 393947180280968139792078632836159368516889067988529909785,
  287435080082367515729698082772893322033231496027901954, 392612196547175309607545772708579814664822429209428557828, 389132210348926172645860235781839372468820488078299147, 766258001078234377128583724258124464421295294719524869,
  287435080193871241763565134034235045430562152685764611, 287354607331798656509664441195724761275823635124518916, 383128271127729034795369349153065113713074255293644804, 287354606081584587909825788236859165303892607062900741,
  766395383504658997306206225177321678604470453692334084, 574703368096757100314812481832661649827663870328832003, 393755580430482772328192690479638536618789883075807936519, 6040209425503408369353987523690225566880297590397796415,
  6040205040998496376645232912635727418031238622600167432, 670580887868001184296140779811161103134066191372648451, 6040202117995220353709928821512208131966769583662235656, 9482428786300623298535887548523395445599377779666976771,
  150
]

private theorem localCoverage869 :
    indexedCliqueCoverage localPlan869 localIndex869 4434162828807 35184099426303 localTags869 = true := by decide +kernel

theorem localCovered869 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162828807 x) (upper : packedSubset x 35184099426303)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan869 localIndex869 localIndexSound869
    localCoverage869 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows869 kept (equal rfl ▸ correct) noClique absent

private def localKeys870 : List Nat := [4434162663951, 4434162663959, 4434162663967, 4434162663975, 4434162663983, 4434162663991]

private def localRows870 : List SemanticReceipt := [(ofCompact SevenBitmap.row642 SevenBitmap.bank642 SevenBitmap.checked642), (ofCompact SevenBitmap.row643 SevenBitmap.bank643 SevenBitmap.checked643), (ofCompact SevenBitmap.row644 SevenBitmap.bank644 SevenBitmap.checked644), (ofCompact SevenBitmap.row645 SevenBitmap.bank645 SevenBitmap.checked645), (ofCompact SevenBitmap.row646 SevenBitmap.bank646 SevenBitmap.checked646), (ofCompact SevenBitmap.row647 SevenBitmap.bank647 SevenBitmap.checked647)]

private theorem alignedRows870 :
    localRows870.map SemanticReceipt.core = localKeys870.map (fun c => c % 2^36) := by rfl

private def localPlan870 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch1[47]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide),
  batch1[62]'(by decide), batch2[6]'(by decide), batch2[10]'(by decide), batch2[21]'(by decide), batch2[22]'(by decide), batch2[27]'(by decide),
  batch5[29]'(by decide), batch5[32]'(by decide), batch7[61]'(by decide), batch8[49]'(by decide), batch8[55]'(by decide), batch9[11]'(by decide),
  batch9[12]'(by decide), batch9[13]'(by decide), batch9[32]'(by decide), batch9[38]'(by decide), batch9[56]'(by decide), batch10[1]'(by decide),
  batch10[2]'(by decide), batch10[6]'(by decide), batch10[42]'(by decide), batch11[10]'(by decide), batch12[5]'(by decide), batch12[15]'(by decide),
  batch12[24]'(by decide), batch13[9]'(by decide), batch13[29]'(by decide), batch13[61]'(by decide), batch13[62]'(by decide), batch13[63]'(by decide),
  batch14[49]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide), batch16[42]'(by decide), batch16[51]'(by decide), batch17[2]'(by decide),
  batch17[9]'(by decide), batch17[10]'(by decide), batch17[57]'(by decide), batch17[61]'(by decide), batch18[22]'(by decide), batch18[37]'(by decide),
  batch18[49]'(by decide), batch18[52]'(by decide), batch18[62]'(by decide), batch18[63]'(by decide), batch23[60]'(by decide), batch25[16]'(by decide),
  batch25[58]'(by decide), batch26[33]'(by decide), batch29[32]'(by decide), batch29[61]'(by decide), batch30[15]'(by decide), batch30[23]'(by decide),
  batch31[9]'(by decide), batch31[23]'(by decide), batch31[24]'(by decide), batch31[49]'(by decide), batch32[10]'(by decide), batch32[11]'(by decide),
  batch32[23]'(by decide), batch32[27]'(by decide), batch32[60]'(by decide), batch33[3]'(by decide), batch33[11]'(by decide), batch33[15]'(by decide),
  batch34[4]'(by decide), batch36[36]'(by decide), batch47[52]'(by decide), batch48[9]'(by decide), batch48[10]'(by decide), batch48[12]'(by decide),
  batch48[56]'(by decide), batch48[62]'(by decide), batch53[49]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide), batch53[55]'(by decide),
  batch55[41]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys870.contains
  exactCore := true

private def localIndex870 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩,
  ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩,
  ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩,
  ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4434168955431, 3, [4, 5, 8, 9], 23⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩,
  ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4707958407719, 2, [3, 4, 7, 8, 9], 19⟩, ⟨5533128999439, 3, [1, 3, 8, 9], 31⟩,
  ⟨22025801351703, 3, [7, 8, 9], 23⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨22026338222607, 3, [3, 4, 7, 9], 19⟩, ⟨22025264480807, 3, [7, 8, 9], 23⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433640473111, 3, [4, 5, 8, 9], 24⟩,
  ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4433080533799, 3, [3, 7, 8, 9], 25⟩, ⟨4433080795687, 3, [5, 6, 7, 8], 35⟩, ⟨4433081057831, 3, [3, 5, 7, 8], 29⟩,
  ⟨4433087087119, 3, [5, 6, 7, 8], 33⟩, ⟨4433087349263, 3, [3, 5, 7, 8], 29⟩, ⟨4434161091095, 3, [3, 5, 7, 8], 29⟩, ⟨4433095213863, 3, [3, 4, 5, 8], 39⟩, ⟨4433634673167, 3, [3, 4, 5, 8], 31⟩, ⟨4433097802279, 3, [5, 6, 7, 8], 39⟩,
  ⟨4433103602191, 3, [4, 5, 8, 9], 27⟩, ⟨4434177835543, 3, [3, 4, 5, 8], 31⟩, ⟨4433112515111, 3, [3, 5, 7, 8], 35⟩, ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4433120379407, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433153933839, 3, [3, 6, 7, 8], 31⟩, ⟨4437381792295, 3, [3, 5, 7, 8], 39⟩, ⟨4433078960943, 3, [3, 5, 7, 8], 37⟩, ⟨4433081057839, 3, [3, 5, 7, 8], 33⟩, ⟨4433617928759, 3, [3, 5, 7, 8], 33⟩, ⟨4433081058087, 3, [3, 5, 7, 8], 37⟩,
  ⟨4433087349279, 3, [3, 5, 7, 8], 33⟩, ⟨4433087349519, 3, [3, 5, 7, 8], 37⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound870 : checkSeedIndex localPlan870 localIndex870 = true :=
  index_of_summary_map localPlan870 (by decide +kernel)

private def localTags870 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 4501769958324537076477600872235381652551101162167795744, 395102541261917898608905545924140672851438884168799752243, 396347650043553308577475664628689629648740970789800841242,
  394336330029650317165490164638046383178588366987864379429, 3448164658739854662753715032651046163324459491512877061, 393182455418569275264592031522237858799258070319314108453, 2490341884019794568442097656200819796295652233506263121,
  393665817923212497305886502464495116690169559925726904351, 2298771080231360433272764034655503973901176912639168567, 3927078284404075429324747538668223777602414632341471257, 396060302744691424740764693284562612196196844632818843691,
  3448164658739854662753715032651122294188783451666059300, 389129287949175657773854536635417512691384164533932085, 3448164658739854662753715032651046163324459491512877061, 396822177635367842342902753185214191508327499138630811685,
  2490341884376626228011446169158782115502733248327782482, 399221118643423159326501901606178372338638048908753764383, 2298771080231360433319495340203991072808176018515300423, 3927078284404075429324747538668223777602414632341471257,
  396347650043086390149222302726860607754907281307590197291, 1724076483108314957457475284056765225096649345547178021, 3735513418747962489246745536482261419576510792636825619, 392708091516879672687635523549950187141894188750994997288,
  3160818821779622307883598825734545504144390859656728576, 397305569369887697619218877693398324916056678118065438754, 2490341791983227017628437837943083635804101224978911245, 394815192501909790442348219421479765261582248884509343775,
  2490341791983227017628437837893593531368694062031769669, 393665817923212497306078617448211339353820988493745094687, 2969248110027757063383897408405769560611156556590354487, 397592818747070848882791881843184876567430181298097946656,
  2490341791983227017628437837893517659908629791382179864, 399221115720419884664701257416378632928455471040938639391, 2969248110027757063383897408405769597504363327816929350, 398933769883370463280624120010281023806190546830514782240,
  2969248110027757063383897408405693855172633460159942679, 397592818747070848882791881843184876567430181298097946656, 1163301474988478435351
]

private theorem localCoverage870 :
    indexedCliqueCoverage localPlan870 localIndex870 4434162663943 35184099255103 localTags870 = true := by decide +kernel

theorem localCovered870 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162663943 x) (upper : packedSubset x 35184099255103)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan870 localIndex870 localIndexSound870
    localCoverage870 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows870 kept (equal rfl ▸ correct) noClique absent

private def localKeys871 : List Nat := []

private def localRows871 : List SemanticReceipt := []

private theorem alignedRows871 :
    localRows871.map SemanticReceipt.core = localKeys871.map (fun c => c % 2^36) := by rfl

private def localPlan871 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch5[47]'(by decide), batch5[59]'(by decide),
  batch5[61]'(by decide), batch7[61]'(by decide), batch8[50]'(by decide), batch9[13]'(by decide), batch9[32]'(by decide), batch9[38]'(by decide),
  batch9[44]'(by decide), batch10[42]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[10]'(by decide), batch12[15]'(by decide),
  batch13[9]'(by decide), batch13[12]'(by decide), batch13[61]'(by decide), batch13[63]'(by decide), batch14[49]'(by decide), batch14[52]'(by decide),
  batch15[22]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide), batch24[50]'(by decide), batch26[33]'(by decide), batch28[0]'(by decide),
  batch28[6]'(by decide), batch29[15]'(by decide), batch29[32]'(by decide), batch29[57]'(by decide), batch30[42]'(by decide), batch31[36]'(by decide),
  batch33[3]'(by decide), batch33[10]'(by decide), batch34[4]'(by decide), batch36[36]'(by decide), batch47[52]'(by decide), batch47[53]'(by decide),
  batch48[56]'(by decide), batch48[60]'(by decide), batch48[61]'(by decide), batch56[46]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys871.contains
  exactCore := true

private def localIndex871 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩,
  ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4433632084631, 3, [3, 4, 5, 8], 39⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152178343, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4433080500903, 3, [0, 3, 8, 9], 29⟩, ⟨4434160566935, 3, [3, 7, 8, 9], 29⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩,
  ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩, ⟨4434194088591, 3, [3, 5, 6, 8], 35⟩, ⟨4433153933839, 3, [3, 6, 7, 8], 31⟩, ⟨4437381792295, 3, [3, 5, 7, 8], 39⟩, ⟨4433078960943, 3, [3, 5, 7, 8], 37⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433087349279, 3, [3, 5, 7, 8], 33⟩, ⟨4433624220303, 3, [3, 5, 7, 8], 35⟩, ⟨4434161091223, 3, [3, 5, 7, 8], 41⟩, ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound871 : checkSeedIndex localPlan871 localIndex871 = true :=
  index_of_summary_map localPlan871 (by decide +kernel)

private def localTags871 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 396347673427536294796523736785297216251530607749517869088, 2969248110027757063383897408405693855173196496010940457, 395581416888071224956153404911640908140529532332201279520,
  3065036388862362857052744223633632371288485659046711329, 393378485239410185603303127510960604006339255855218819105, 2969248110027757063383897408405693854016615696445345839, 396443490935957631623684445369967154401400690564623564832,
  3065036388862362857052744223633632371286233824873222147, 392612249161124138848114074053348267491378674439005798433, 3065036388862362857052744223633632370134438215875170351, 392612237468977235729606083262338601929220276052782350369,
  2298771080231360412176133651123203738453581323061825584, 396635032418167359838866237669030685068678963125137571865, 2298771080231360411963574954180019115407141661387722775, 394910972011667657084071200583791562186162496530726649881,
  1724076483106915354918522244445218873577193835219193877, 392803758489605145878443966131185216346017860283723677715, 1819864762099018821269598878757563366189392449311543325, 395102500339180721374031216654934008051125522251501862936,
  1819864762097626385995500471225065450986524356687171629, 395006719367742796126933700859380191710516601433183813656, 26563365284603786050104388522379915300891
]

private theorem localCoverage871 :
    indexedCliqueCoverage localPlan871 localIndex871 4434162664071 35184099255231 localTags871 = true := by decide +kernel

theorem localCovered871 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162664071 x) (upper : packedSubset x 35184099255231)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan871 localIndex871 localIndexSound871
    localCoverage871 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows871 kept (equal rfl ▸ correct) noClique absent

private def localKeys872 : List Nat := []

private def localRows872 : List SemanticReceipt := []

private theorem alignedRows872 :
    localRows872.map SemanticReceipt.core = localKeys872.map (fun c => c % 2^36) := by rfl

private def localPlan872 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[29]'(by decide), batch5[59]'(by decide),
  batch5[60]'(by decide), batch7[61]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch9[9]'(by decide),
  batch9[10]'(by decide), batch9[31]'(by decide), batch9[32]'(by decide), batch9[42]'(by decide), batch9[44]'(by decide), batch9[56]'(by decide),
  batch10[0]'(by decide), batch10[1]'(by decide), batch10[42]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide),
  batch12[5]'(by decide), batch12[24]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide), batch13[62]'(by decide), batch13[63]'(by decide),
  batch14[49]'(by decide), batch14[52]'(by decide), batch15[22]'(by decide), batch15[23]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide),
  batch17[2]'(by decide), batch17[10]'(by decide), batch17[57]'(by decide), batch17[61]'(by decide), batch20[9]'(by decide), batch26[33]'(by decide),
  batch28[0]'(by decide), batch29[32]'(by decide), batch30[41]'(by decide), batch32[12]'(by decide), batch33[0]'(by decide), batch33[3]'(by decide),
  batch33[10]'(by decide), batch33[11]'(by decide), batch33[15]'(by decide), batch34[4]'(by decide), batch36[16]'(by decide), batch47[53]'(by decide),
  batch48[9]'(by decide), batch48[10]'(by decide), batch48[12]'(by decide), batch48[56]'(by decide), batch48[59]'(by decide), batch48[61]'(by decide),
  batch54[41]'(by decide), batch55[9]'(by decide), batch56[46]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys872.contains
  exactCore := true

private def localIndex872 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4434160534103, 3, [0, 3, 8, 9], 36⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩,
  ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4433086825039, 3, [3, 7, 8, 9], 25⟩, ⟨4433103569487, 3, [3, 5, 6, 8], 31⟩, ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434194088591, 3, [3, 5, 6, 8], 35⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4433120379407, 3, [3, 6, 7, 8], 35⟩, ⟨4433153933839, 3, [3, 6, 7, 8], 31⟩, ⟨4437373403751, 3, [3, 5, 7, 8], 41⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433081057839, 3, [3, 5, 7, 8], 33⟩, ⟨4433617928759, 3, [3, 5, 7, 8], 33⟩, ⟨4433081058087, 3, [3, 5, 7, 8], 37⟩, ⟨4433087349279, 3, [3, 5, 7, 8], 33⟩, ⟨4433087349327, 3, [3, 5, 7, 8], 37⟩, ⟨4434161091223, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433624220247, 3, [3, 5, 7, 8], 37⟩, ⟨4434152702567, 3, [3, 5, 7, 8], 35⟩, ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound872 : checkSeedIndex localPlan872 localIndex872 = true :=
  index_of_summary_map localPlan872 (by decide +kernel)

private def localTags872 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 394815192501909790782625394362426404773240320285485301791, 2490341791983227017628437837893593402241204028135968820, 393570038413432317328537861882710228624405547474948718623,
  2969248110027757063383897408405769468374902956201087023, 396826569515158567867908320828294587621001986552090394656, 2490341791983227017628437837893517659907222377844248588, 397784405535363026192991813283404515328424865491599753247,
  2969248110027757063383897408405769745078315853070667832, 397305493371222752009586595399861774578709418337496006688, 2969248110027757063383897408405693855172351985182314520, 396826569515158567867908320828294587657895474699509497888,
  1819864762097640316148803026286216837376891397875896332, 395964581694999029535408473576316960861496241278112301080, 1819864762097626385886463504865777499515059825006153786, 395773018290733047818279745343801418298980873815451041816,
  2298771080231360433246799143530080282871488903921799203, 395677231474314406867270879928836269627946919585491058713, 1819864762097626364566892445201377620957934297744740380, 396060364128629912832586788446373972941218028936670806040,
  1724076483106940216471841337314593394365349338388762692, 396156083716105649299494157292118307077849844008869167123, 287354607644009450859879587914789139363559191223668772, 3160818821779622307883271846162057882137266168646664196,
  397975957247861209973796269354284286507478215896995201058, 3160818821779622307883271846162057882137265992822034450, 398550625537554762175177013838231265714909629979960803362, 3256601254607680139049144342970379946981235082937241609,
  393186959834298290465735442608500261606329288338890227748, 3160818821779622307883271846162057882137265992552943662, 398454831412892028332092599689079754748601216988319318050, 3256601254607680139049144342970379946981235082936782850,
  392516493034991060170377120361561516615941708418578055204, 304947597360
]

private theorem localCoverage872 :
    indexedCliqueCoverage localPlan872 localIndex872 4434162664007 35184099255295 localTags872 = true := by decide +kernel

theorem localCovered872 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162664007 x) (upper : packedSubset x 35184099255295)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan872 localIndex872 localIndexSound872
    localCoverage872 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows872 kept (equal rfl ▸ correct) noClique absent

private def localKeys873 : List Nat := []

private def localRows873 : List SemanticReceipt := []

private theorem alignedRows873 :
    localRows873.map SemanticReceipt.core = localKeys873.map (fun c => c % 2^36) := by rfl

private def localPlan873 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch9[13]'(by decide), batch9[38]'(by decide), batch10[42]'(by decide), batch28[0]'(by decide), batch28[20]'(by decide), batch29[34]'(by decide),
  batch30[0]'(by decide), batch30[1]'(by decide), batch30[15]'(by decide), batch30[49]'(by decide), batch31[40]'(by decide), batch31[52]'(by decide),
  batch33[3]'(by decide), batch47[28]'(by decide), batch47[29]'(by decide), batch47[59]'(by decide), batch47[60]'(by decide), batch56[37]'(by decide),
  batch57[2]'(by decide), batch57[4]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys873.contains
  exactCore := true

private def localIndex873 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4433078964775, 3, [3, 5, 7, 8], 33⟩,
  ⟨4434154279447, 3, [3, 6, 7, 8], 39⟩, ⟨4434154279463, 3, [3, 6, 7, 8], 29⟩, ⟨4433080795687, 3, [5, 6, 7, 8], 35⟩, ⟨4434160570895, 3, [3, 6, 7, 8], 35⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095217671, 3, [3, 4, 6, 8], 39⟩,
  ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩, ⟨4433078440559, 3, [3, 4, 5, 8], 39⟩, ⟨4433078440751, 3, [3, 4, 5, 8], 39⟩, ⟨4433080537703, 3, [3, 6, 7, 8], 35⟩, ⟨4434154279591, 3, [3, 6, 7, 8], 35⟩, ⟨4434160570927, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434154251015, 3, [0, 3, 4, 8], 39⟩, ⟨4434160575111, 3, [3, 4, 7, 8], 43⟩
]

private theorem localIndexSound873 : checkSeedIndex localPlan873 localIndex873 = true :=
  index_of_summary_map localPlan873 (by decide +kernel)

private def localTags873 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 6040196271988669328686420688998157959952254599489654791, 392516416946073580424050607902844774361714079496868724739, 392893551688657902341238843474353413269740234764607688716,
  393953134438170303116643057092495919567774884552575025215, 389119056344957388297364931750523203039026551531634693, 383128269899792551268478948438075948269591870892212229, 287435079993164534945960654339750253812676332006277125,
  394048915409652827450883032374107275351996906964095664132, 392612209609100894583171502631635365390850395488196562957, 24160437799204515594555502367580124090374
]

private theorem localCoverage873 :
    indexedCliqueCoverage localPlan873 localIndex873 4434162668039 35184099259391 localTags873 = true := by decide +kernel

theorem localCovered873 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162668039 x) (upper : packedSubset x 35184099259391)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan873 localIndex873 localIndexSound873
    localCoverage873 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows873 kept (equal rfl ▸ correct) noClique absent

private def localKeys874 : List Nat := []

private def localRows874 : List SemanticReceipt := []

private theorem alignedRows874 :
    localRows874.map SemanticReceipt.core = localKeys874.map (fun c => c % 2^36) := by rfl

private def localPlan874 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[21]'(by decide), batch3[59]'(by decide), batch5[32]'(by decide), batch5[47]'(by decide), batch5[63]'(by decide), batch7[61]'(by decide),
  batch8[50]'(by decide), batch20[9]'(by decide), batch21[8]'(by decide), batch23[10]'(by decide), batch23[60]'(by decide), batch24[51]'(by decide),
  batch26[33]'(by decide), batch30[0]'(by decide), batch30[47]'(by decide), batch44[18]'(by decide), batch44[37]'(by decide), batch47[28]'(by decide),
  batch47[29]'(by decide), batch47[30]'(by decide), batch47[31]'(by decide), batch47[42]'(by decide), batch47[61]'(by decide), batch49[15]'(by decide),
  batch55[11]'(by decide), batch55[12]'(by decide), batch55[53]'(by decide), batch55[54]'(by decide), batch56[36]'(by decide), batch56[60]'(by decide),
  batch57[5]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys874.contains
  exactCore := true

private def localIndex874 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615833623, 3, [3, 5, 7, 8], 33⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩,
  ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4434154279447, 3, [3, 6, 7, 8], 39⟩, ⟨4434160568847, 3, [3, 6, 7, 8], 35⟩, ⟨4433615309495, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309431, 3, [3, 4, 5, 8], 39⟩, ⟨4433078440559, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433078440751, 3, [3, 4, 5, 8], 39⟩, ⟨4434152180327, 3, [3, 4, 5, 8], 35⟩, ⟨4434152180519, 3, [3, 4, 5, 8], 35⟩, ⟨4434152180391, 3, [3, 4, 5, 8], 35⟩, ⟨4434154277415, 3, [3, 6, 7, 8], 39⟩, ⟨4434154277399, 3, [3, 6, 7, 8], 29⟩,
  ⟨4433617406551, 3, [3, 6, 7, 8], 35⟩, ⟨4434154277655, 3, [3, 6, 7, 8], 35⟩, ⟨4433615309407, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309471, 3, [3, 4, 5, 8], 39⟩, ⟨4434160568863, 3, [3, 6, 7, 8], 39⟩, ⟨4433617382023, 3, [0, 3, 4, 8], 37⟩,
  ⟨4434160542279, 3, [2, 3, 4, 8], 39⟩
]

private theorem localIndexSound874 : checkSeedIndex localPlan874 localIndex874 = true :=
  index_of_summary_map localPlan874 (by decide +kernel)

private def localTags874 : Array Nat :=
  #[
  1724076483108315276409556645385394312102016235174494220, 393659797997767613040420709575130458068231932890354024467, 389142440860373558734779616120586145913509166330019845, 394330326088240849175004105117054912201787384999732707333,
  393091098480426405665818263026203240282899184323987832837, 383128271127734139030873405878278278972884232565821443, 393659811059557990901006307430941322734247203048096923653, 394138764145632613067709311738593349073569197435724894217,
  383128271127733798748506484939814815598276805094014981, 393659811059557990901011499727798648636056118915251437573, 484923321288954907019158914456857312194246244738404361, 6800558667051054040337026295898123933295177096786083853,
  393659799367523988367736666354320289536165247958932455430, 478910794162302895636813225524861444828988157225930774, 4405931987586821123977605348072829053403138693884936205, 9769751239256957062474679508075742743691218325708017686,
  393659811059557990900995924099948480444715677926767984647, 389129287278749275244431958987567800790649638426316830, 287354607644008408724359169801777389797091514117849093, 395102493031849547564975271174174713570883946159972614148,
  438091583505
]

private theorem localCoverage874 :
    indexedCliqueCoverage localPlan874 localIndex874 4434162665991 35184099261439 localTags874 = true := by decide +kernel

theorem localCovered874 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162665991 x) (upper : packedSubset x 35184099261439)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan874 localIndex874 localIndexSound874
    localCoverage874 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows874 kept (equal rfl ▸ correct) noClique absent

private def localKeys875 : List Nat := []

private def localRows875 : List SemanticReceipt := []

private theorem alignedRows875 :
    localRows875.map SemanticReceipt.core = localKeys875.map (fun c => c % 2^36) := by rfl

private def localPlan875 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[21]'(by decide), batch3[59]'(by decide), batch9[9]'(by decide), batch9[56]'(by decide), batch23[10]'(by decide), batch28[9]'(by decide),
  batch29[62]'(by decide), batch29[63]'(by decide), batch30[0]'(by decide), batch30[44]'(by decide), batch30[45]'(by decide), batch30[47]'(by decide),
  batch30[49]'(by decide), batch31[9]'(by decide), batch31[21]'(by decide), batch31[37]'(by decide), batch33[15]'(by decide), batch34[4]'(by decide),
  batch47[26]'(by decide), batch47[28]'(by decide), batch47[61]'(by decide), batch48[22]'(by decide), batch48[23]'(by decide), batch49[31]'(by decide),
  batch55[56]'(by decide), batch56[31]'(by decide), batch56[60]'(by decide), batch57[2]'(by decide), batch57[4]'(by decide), batch57[5]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys875.contains
  exactCore := true

private def localIndex875 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433078437479, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433617405463, 3, [3, 6, 7, 8], 35⟩, ⟨4433080534567, 3, [3, 6, 7, 8], 35⟩, ⟨4434154279447, 3, [3, 6, 7, 8], 39⟩, ⟨4434160567823, 3, [3, 6, 7, 8], 29⟩, ⟨4434160567831, 3, [3, 6, 7, 8], 39⟩, ⟨4434160568847, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434160570895, 3, [3, 6, 7, 8], 35⟩, ⟨4433087087119, 3, [5, 6, 7, 8], 33⟩, ⟨4433087317519, 3, [3, 5, 7, 8], 41⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433120379407, 3, [3, 6, 7, 8], 35⟩, ⟨4433153933839, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433078437679, 3, [3, 4, 5, 8], 39⟩, ⟨4433078440559, 3, [3, 4, 5, 8], 39⟩, ⟨4434154277415, 3, [3, 6, 7, 8], 39⟩, ⟨4434160567951, 3, [3, 6, 7, 8], 35⟩, ⟨4433086826255, 3, [3, 6, 7, 8], 35⟩, ⟨4434171053583, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433615308463, 3, [3, 4, 5, 8], 39⟩, ⟨4434154276391, 3, [3, 6, 7, 8], 39⟩, ⟨4433617382023, 3, [0, 3, 4, 8], 37⟩, ⟨4434154251015, 3, [0, 3, 4, 8], 39⟩, ⟨4434160575111, 3, [3, 4, 7, 8], 43⟩, ⟨4434160542279, 3, [2, 3, 4, 8], 39⟩
]

private theorem localIndexSound875 : checkSeedIndex localPlan875 localIndex875 = true :=
  index_of_summary_map localPlan875 (by decide +kernel)

private def localTags875 : Array Nat :=
  #[
  389119056432776780946045186070701996994252219842560011, 392612206777465158991151186330222828777687066338006990853, 478910794095395555805717542023302339391931566120046599, 393282664716952532951449208255647988935968102028873437206,
  394713449973457321389593696236279038889952013093490196484, 766258002685261070409854351677485168342833257530003466, 2298771080231360411963249405654202598231113666528542723, 393276675574119680732570461912896316348424365357800226841,
  394910963150911175235447539541720112092714049224761868351, 389124902840739518131269217357675791053722208415584274, 383128269899792550894314205985098351313836140156223493, 287435080037766025405329700609727164693914707194413061,
  484917566203939936415044088452617129608924692425801732, 1245159934552320872956173000527531371804415814944100360, 393091129081373768800406942543647754643327408704593858572, 670580887778798203502344628028280357740246892047302660,
  395102510478503038033713150724809248549307519868621488136, 393091129081373768800406942543581189880948402520309698579, 574703368096757100315138901844086291788775610571358212, 394240480275085931939411852041836944654404521093270863879,
  1245159934552321553494945358111784160410978433322582021, 394234545116936731121356708427858017545769820460643782667, 383128271127728354230635591482657151457964251481903114, 394048908193199979280310453519262916009420038138596556805,
  389124902729235792138616101649997199670759852656427013, 4405931987586821124263501989791934014558751810221047813, 393276675573963575856457921932352798419425938816820187156, 373668642893
]

private theorem localCoverage875 :
    indexedCliqueCoverage localPlan875 localIndex875 4434162664967 35184099262463 localTags875 = true := by decide +kernel

theorem localCovered875 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162664967 x) (upper : packedSubset x 35184099262463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan875 localIndex875 localIndexSound875
    localCoverage875 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows875 kept (equal rfl ▸ correct) noClique absent

private def localKeys876 : List Nat := []

private def localRows876 : List SemanticReceipt := []

private theorem alignedRows876 :
    localRows876.map SemanticReceipt.core = localKeys876.map (fun c => c % 2^36) := by rfl

private def localPlan876 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group13_sharedEarTable
  accepted := localKeys876.contains
  exactCore := true

private def localIndex876 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound876 : checkSeedIndex localPlan876 localIndex876 = true :=
  index_of_summary_map localPlan876 (by decide +kernel)

private def localTags876 : Array Nat :=
  #[
  245
]

private theorem localCoverage876 :
    indexedCliqueCoverage localPlan876 localIndex876 4434162795015 35184099393535 localTags876 = true := by decide +kernel

theorem localCovered876 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162795015 x) (upper : packedSubset x 35184099393535)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan876 localIndex876 localIndexSound876
    localCoverage876 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows876 kept (equal rfl ▸ correct) noClique absent

private def localKeys877 : List Nat := [4434162729487, 4434162729495, 4434162729503, 4434162729511, 4434162729519, 4434162729527]

private def localRows877 : List SemanticReceipt := [(ofCompact SevenBitmap.row654 SevenBitmap.bank654 SevenBitmap.checked654), (ofCompact SevenBitmap.row655 SevenBitmap.bank655 SevenBitmap.checked655), (ofCompact SevenBitmap.row656 SevenBitmap.bank656 SevenBitmap.checked656), (ofCompact SevenBitmap.row657 SevenBitmap.bank657 SevenBitmap.checked657), (ofCompact SevenBitmap.row658 SevenBitmap.bank658 SevenBitmap.checked658), (ofCompact SevenBitmap.row659 SevenBitmap.bank659 SevenBitmap.checked659)]

private theorem alignedRows877 :
    localRows877.map SemanticReceipt.core = localKeys877.map (fun c => c % 2^36) := by rfl

private def localPlan877 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[47]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide),
  batch1[55]'(by decide), batch1[62]'(by decide), batch2[10]'(by decide), batch2[17]'(by decide), batch2[21]'(by decide), batch2[27]'(by decide),
  batch2[33]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch5[49]'(by decide), batch6[58]'(by decide), batch7[21]'(by decide),
  batch7[34]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch7[61]'(by decide), batch8[49]'(by decide),
  batch8[50]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[32]'(by decide), batch9[38]'(by decide), batch9[56]'(by decide),
  batch10[1]'(by decide), batch10[2]'(by decide), batch10[42]'(by decide), batch11[4]'(by decide), batch11[10]'(by decide), batch12[15]'(by decide),
  batch12[41]'(by decide), batch13[9]'(by decide), batch13[18]'(by decide), batch13[19]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide),
  batch14[56]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch16[51]'(by decide), batch17[2]'(by decide), batch17[9]'(by decide),
  batch17[10]'(by decide), batch17[57]'(by decide), batch17[61]'(by decide), batch18[22]'(by decide), batch18[49]'(by decide), batch18[63]'(by decide),
  batch22[55]'(by decide), batch22[61]'(by decide), batch23[60]'(by decide), batch25[11]'(by decide), batch25[58]'(by decide), batch26[22]'(by decide),
  batch28[20]'(by decide), batch29[32]'(by decide), batch29[61]'(by decide), batch30[15]'(by decide), batch30[23]'(by decide), batch31[23]'(by decide),
  batch31[49]'(by decide), batch32[11]'(by decide), batch32[26]'(by decide), batch32[60]'(by decide), batch33[3]'(by decide), batch36[36]'(by decide),
  batch45[22]'(by decide), batch47[52]'(by decide), batch48[9]'(by decide), batch48[12]'(by decide), batch48[56]'(by decide), batch48[62]'(by decide),
  batch53[49]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide), batch53[55]'(by decide), batch55[18]'(by decide), batch55[37]'(by decide),
  batch55[42]'(by decide), batch55[52]'(by decide), batch56[12]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys877.contains
  exactCore := true

private def localIndex877 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩,
  ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433640505871, 3, [4, 5, 8, 9], 24⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩,
  ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4707958407719, 2, [3, 4, 7, 8, 9], 19⟩, ⟨22025801351703, 3, [7, 8, 9], 23⟩, ⟨22025264480807, 3, [7, 8, 9], 23⟩,
  ⟨4433617699351, 3, [5, 6, 7, 8], 33⟩, ⟨4433617961495, 3, [3, 5, 7, 8], 29⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433634214423, 3, [4, 5, 8, 9], 27⟩, ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4433080533799, 3, [3, 7, 8, 9], 25⟩, ⟨4433080795687, 3, [5, 6, 7, 8], 35⟩, ⟨4433081057831, 3, [3, 5, 7, 8], 29⟩, ⟨4433087349263, 3, [3, 5, 7, 8], 29⟩,
  ⟨4433095213863, 3, [3, 4, 5, 8], 39⟩, ⟨4433097802279, 3, [5, 6, 7, 8], 39⟩, ⟨4433104093711, 3, [5, 6, 7, 8], 39⟩, ⟨4433112515111, 3, [3, 5, 7, 8], 35⟩, ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩, ⟨4437381792295, 3, [3, 5, 7, 8], 39⟩,
  ⟨4433617961527, 3, [3, 5, 7, 8], 33⟩, ⟨4433078960943, 3, [3, 5, 7, 8], 37⟩, ⟨4433081057839, 3, [3, 5, 7, 8], 33⟩, ⟨4433081058087, 3, [3, 5, 7, 8], 37⟩, ⟨4433087349279, 3, [3, 5, 7, 8], 33⟩, ⟨4433087349519, 3, [3, 5, 7, 8], 37⟩,
  ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨4433103634983, 3, [4, 5, 8, 9], 27⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩,
  ⟨4708501570063, 3, [5, 7, 8, 9], 25⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩, ⟨4433634673175, 3, [5, 6, 7, 8], 39⟩
]

private theorem localIndexSound877 : checkSeedIndex localPlan877 localIndex877 = true :=
  index_of_summary_map localPlan877 (by decide +kernel)

private def localTags877 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 4501769958324537076477600872235381652551101162167795744, 395677237320387874419718563967065653827111527189972389941, 396826556362846678652931811797426469926445803027256709152,
  398742270785421832299082540605321846144355646128622342187, 3160818821779622307883271846162057882137265992822951999, 102683263547854352092292315526021412016801206910222336034, 397975954324456525641585224313752279166653565415239320625,
  396060362666213938164273462600162325827719646597451743257, 393665857384983253712500400787151494208969193473575358498, 3543948553069548463693038366298161444731910337900707853, 399891553221341544405502950118267297440241461213096509478,
  2969248110029162791114813746574814440863401341947875379, 397975951401430950915145591125118005863735127676643508256, 2969248110027757063383897408405693854016615717923197000, 4501769958324537076477600872235381652551101162167795744,
  392516462344326403582871312985872036511628702640782643212, 396635061647841910584068234661193628821517572950482620417, 398837975757949486384906108306458294459297885741438603306, 3256601254607680139049144342970379946981235082938617871,
  105743804447663784481708233155914420398016497076660404260, 18108616285581839050948352298638049437663304344233054217, 3065036388862362857052744223633632370134438331840139338, 393468298808875166357032767152984098399812755080557494305,
  392420628758874136253917015847498250663268500071871677519, 396251928993260203403399646888633003562600357707969531922, 4405931987586821124263502311668434519968341436049526822, 398257331297340047544614794546699670550533405495314743309,
  484932181198033959577980860713439029614283233101287428, 393564063703438262915892356776051848675701016933627461645, 1251159490585750246782900744849106561566432101894197248, 392324863772698178816746663968130152774107720970788864018,
  478910794407612135013609811838031864263551665520054316, 394904997301695915666955910424808369211367413665538113549, 1251172643877484217436533536375282220225525104052670513, 392708008118937573663977105576505388097974680934390366226,
  1245160027145017319481442235833359504602173007676969006, 392324863772698178816746663968130152774107720970788864018, 92166483620987225131094596327047969380544824283180
]

private theorem localCoverage877 :
    indexedCliqueCoverage localPlan877 localIndex877 4434162729479 35184099320639 localTags877 = true := by decide +kernel

theorem localCovered877 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162729479 x) (upper : packedSubset x 35184099320639)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan877 localIndex877 localIndexSound877
    localCoverage877 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows877 kept (equal rfl ▸ correct) noClique absent

private def localKeys878 : List Nat := []

private def localRows878 : List SemanticReceipt := []

private theorem alignedRows878 :
    localRows878.map SemanticReceipt.core = localKeys878.map (fun c => c % 2^36) := by rfl

private def localPlan878 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch5[47]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch7[34]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch7[61]'(by decide),
  batch8[50]'(by decide), batch9[13]'(by decide), batch9[32]'(by decide), batch9[38]'(by decide), batch9[44]'(by decide), batch10[42]'(by decide),
  batch10[52]'(by decide), batch10[55]'(by decide), batch11[10]'(by decide), batch12[15]'(by decide), batch12[39]'(by decide), batch13[19]'(by decide),
  batch14[49]'(by decide), batch14[52]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide), batch20[9]'(by decide),
  batch22[50]'(by decide), batch24[50]'(by decide), batch26[22]'(by decide), batch28[0]'(by decide), batch29[15]'(by decide), batch29[32]'(by decide),
  batch29[57]'(by decide), batch31[36]'(by decide), batch33[3]'(by decide), batch36[36]'(by decide), batch45[24]'(by decide), batch47[52]'(by decide),
  batch47[53]'(by decide), batch48[60]'(by decide), batch56[62]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys878.contains
  exactCore := true

private def localIndex878 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩,
  ⟨4433617437335, 3, [3, 7, 8, 9], 25⟩, ⟨4433632084631, 3, [3, 4, 5, 8], 39⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433080500903, 3, [0, 3, 8, 9], 29⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩, ⟨4437381792295, 3, [3, 5, 7, 8], 39⟩, ⟨4433617961623, 3, [3, 5, 7, 8], 37⟩, ⟨4433078960943, 3, [3, 5, 7, 8], 37⟩,
  ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩, ⟨4433624220303, 3, [3, 5, 7, 8], 35⟩, ⟨4433617445511, 3, [3, 4, 7, 8], 39⟩
]

private theorem localIndexSound878 : checkSeedIndex localPlan878 localIndex878 = true :=
  index_of_summary_map localPlan878 (by decide +kernel)

private def localTags878 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 396539241216240289673599681721001888162108978664319287328, 2969248110027757063383897408405693855174322408802750507, 395964546619383451176571006332599671101528686226250465312,
  3065036388862362857052744223633632371288767138318127141, 393474272056765455832099110697109567020915353137335894049, 2969248110027757063383897408405693854016615808114561070, 393665784308095016597849229294767277632295399835389984800,
  3065036388862362857052744223633632371286233824873222147, 392612208238743782745048503035850821027850147434355359777, 3065036388862362857052744223633632370134438379083927600, 392612208238743782745048502956622658384458601324844548129,
  2298771080231360412176133651123203738453581469090713646, 396635035341215236331367079134197489884050498080770490393, 2298771080231360411963576697204430150948334268306624539, 395102536877323769343574083912696622530854705452205867033,
  1724076483106915354918522957499890483116360519574884377, 392899540922500104243788403516633086259367644580816617491, 1819864762099035495105578004742272536578319473601941535, 395294063743312896918556926543908018987131962386286182424,
  1819864762097626386016269658660413687312379607406415900, 395198282771852669905413779362397276538126570911157518360, 26563386053791223816192355858714567446556
]

private theorem localCoverage878 :
    indexedCliqueCoverage localPlan878 localIndex878 4434162729607 35184099320767 localTags878 = true := by decide +kernel

theorem localCovered878 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162729607 x) (upper : packedSubset x 35184099320767)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan878 localIndex878 localIndexSound878
    localCoverage878 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows878 kept (equal rfl ▸ correct) noClique absent

private def localKeys879 : List Nat := []

private def localRows879 : List SemanticReceipt := []

private theorem alignedRows879 :
    localRows879.map SemanticReceipt.core = localKeys879.map (fun c => c % 2^36) := by rfl

private def localPlan879 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide), batch1[10]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[2]'(by decide), batch3[4]'(by decide),
  batch3[30]'(by decide), batch3[56]'(by decide), batch5[29]'(by decide), batch5[41]'(by decide), batch5[49]'(by decide), batch5[59]'(by decide),
  batch5[60]'(by decide), batch6[8]'(by decide), batch7[34]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide), batch8[48]'(by decide),
  batch8[50]'(by decide), batch9[10]'(by decide), batch9[31]'(by decide), batch9[32]'(by decide), batch9[44]'(by decide), batch10[0]'(by decide),
  batch10[42]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[39]'(by decide), batch12[41]'(by decide),
  batch13[18]'(by decide), batch13[19]'(by decide), batch14[49]'(by decide), batch14[52]'(by decide), batch14[56]'(by decide), batch15[22]'(by decide),
  batch15[60]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[10]'(by decide), batch17[48]'(by decide), batch20[9]'(by decide),
  batch20[62]'(by decide), batch21[0]'(by decide), batch24[7]'(by decide), batch26[22]'(by decide), batch28[0]'(by decide), batch28[20]'(by decide),
  batch30[32]'(by decide), batch30[41]'(by decide), batch33[0]'(by decide), batch33[3]'(by decide), batch36[16]'(by decide), batch47[53]'(by decide),
  batch47[56]'(by decide), batch48[59]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys879.contains
  exactCore := true

private def localIndex879 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340127, 3, [3, 7, 8, 9], 27⟩, ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩,
  ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433623728727, 3, [3, 7, 8, 9], 27⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433080500839, 3, [0, 3, 8, 9], 35⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩,
  ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433624253015, 3, [3, 5, 7, 8], 35⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩,
  ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩, ⟨4433086825039, 3, [3, 7, 8, 9], 25⟩, ⟨4433114055271, 3, [3, 5, 6, 8], 31⟩, ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩, ⟨4437373403751, 3, [3, 5, 7, 8], 41⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434152735335, 3, [3, 5, 7, 8], 35⟩, ⟨4433087349327, 3, [3, 5, 7, 8], 37⟩
]

private theorem localIndexSound879 : checkSeedIndex localPlan879 localIndex879 = true :=
  index_of_summary_map localPlan879 (by decide +kernel)

private def localTags879 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 395198322233690331971647404948260790931475816013140852767, 2490341791983227017628437837893593568263870986294464568, 394432073001287433541543876451516030023774996743583694879,
  2969248110027757063383897408405769486822772861098397747, 397209705092477342391090494301177290983222420479726911520, 2490341791983227017628437837893517659920170243952021522, 392612195085942682523246331611139382908892485786840072223,
  2969248110027757063383897408405769542163849554401890324, 394240468674418090311136360196941554042910123156524040224, 2969248110027757063383897408405693855171789030933925907, 394240468674418090311125975523986650171683902357571174432,
  1819864762097640316148803026286216837378017314961625106, 396251927531936961485331599120988089227885694559270273048, 1819864762097626386088963636943355617474010838915420218, 395964583156344559948509842813318726232997685244661923864,
  2298771080231360433329876210180496618486532229358948389, 395868796339970519126773763257741329972639128506970275865, 1819864762097626364566893079031513438352782429835825184, 396156148022981909420413651235792848377927788189061808152,
  1724076483106940216456264367507199509066260069960978467, 396347645658713885406788950670512095725802186399142117395, 287354607644008089751181012374165138967696792262742054, 3160818821779622307883271846162057882137266168646664196,
  397975964555480901715453750359607748658621721236562247714, 3160818821779622307883271846162057882137265992824524825, 397113919737092021399239766849292043424002754872850251810, 3256601254607680139049144342970379946981235082939797517,
  393570069104632195203658037442825926469156971156750401572, 3160818821779622307883271846162057882137265992552943663, 398167487036719793128249633806559890001989614792601763874, 3256601254607680139049144342970379946981235082937503745,
  392420712063664630142093661830478477064097660724510851108, 304947597324
]

private theorem localCoverage879 :
    indexedCliqueCoverage localPlan879 localIndex879 4434162729543 35184099320831 localTags879 = true := by decide +kernel

theorem localCovered879 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162729543 x) (upper : packedSubset x 35184099320831)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan879 localIndex879 localIndexSound879
    localCoverage879 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows879 kept (equal rfl ▸ correct) noClique absent

private def localKeys880 : List Nat := []

private def localRows880 : List SemanticReceipt := []

private theorem alignedRows880 :
    localRows880.map SemanticReceipt.core = localKeys880.map (fun c => c % 2^36) := by rfl

private def localPlan880 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch9[10]'(by decide), batch9[13]'(by decide), batch9[38]'(by decide), batch10[42]'(by decide), batch12[15]'(by decide), batch28[0]'(by decide),
  batch28[20]'(by decide), batch28[25]'(by decide), batch29[34]'(by decide), batch30[0]'(by decide), batch30[1]'(by decide), batch30[15]'(by decide),
  batch30[22]'(by decide), batch30[61]'(by decide), batch31[40]'(by decide), batch31[52]'(by decide), batch33[3]'(by decide), batch47[59]'(by decide),
  batch47[60]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys880.contains
  exactCore := true

private def localIndex880 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩,
  ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4433078448679, 3, [3, 4, 7, 8], 39⟩, ⟨4433078964775, 3, [3, 5, 7, 8], 33⟩, ⟨4434154279447, 3, [3, 6, 7, 8], 39⟩, ⟨4434154279463, 3, [3, 6, 7, 8], 29⟩, ⟨4433080795687, 3, [5, 6, 7, 8], 35⟩,
  ⟨4433081029159, 3, [3, 5, 7, 8], 41⟩, ⟨4434160603663, 3, [3, 6, 7, 8], 39⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095217671, 3, [3, 4, 6, 8], 39⟩, ⟨4433114087975, 3, [3, 6, 7, 8], 35⟩, ⟨4433080537703, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434154279591, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound880 : checkSeedIndex localPlan880 localIndex880 = true :=
  index_of_summary_map localPlan880 (by decide +kernel)

private def localTags880 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 484910166838982809516573253221439957435961561716490266, 2490341791983227017628437837943083635804101224978911241, 393564017026173586660275152114036916719850546815012831263,
  393186880913364574426095562092866389797246654470536364037, 394042942252461070002238245287568473519798199347349094404, 383128269899792551268479186122563471458998423801630721, 287435080060066770541227614026557884209166668499124229,
  484910166838982809537341569156596439741624650119315460, 392803749720617616513033345751229653235888546255614054409, 1309739957504652349449
]

private theorem localCoverage880 :
    indexedCliqueCoverage localPlan880 localIndex880 4434162733575 35184099324927 localTags880 = true := by decide +kernel

theorem localCovered880 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162733575 x) (upper : packedSubset x 35184099324927)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan880 localIndex880 localIndexSound880
    localCoverage880 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows880 kept (equal rfl ▸ correct) noClique absent

private def localKeys881 : List Nat := []

private def localRows881 : List SemanticReceipt := []

private theorem alignedRows881 :
    localRows881.map SemanticReceipt.core = localKeys881.map (fun c => c % 2^36) := by rfl

private def localPlan881 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch3[56]'(by decide), batch5[32]'(by decide), batch5[47]'(by decide), batch5[63]'(by decide), batch7[61]'(by decide), batch8[50]'(by decide),
  batch11[10]'(by decide), batch19[37]'(by decide), batch19[39]'(by decide), batch20[9]'(by decide), batch20[12]'(by decide), batch21[8]'(by decide),
  batch22[60]'(by decide), batch23[25]'(by decide), batch23[60]'(by decide), batch24[51]'(by decide), batch26[22]'(by decide), batch30[0]'(by decide),
  batch30[58]'(by decide), batch44[18]'(by decide), batch45[14]'(by decide), batch45[15]'(by decide), batch47[61]'(by decide), batch49[15]'(by decide),
  batch54[9]'(by decide), batch55[12]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys881.contains
  exactCore := true

private def localIndex881 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩,
  ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615317527, 3, [3, 4, 7, 8], 39⟩, ⟨4433615833623, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4434154279447, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434160601615, 3, [3, 6, 7, 8], 39⟩, ⟨4433615309495, 3, [3, 4, 5, 8], 39⟩, ⟨4433617439319, 3, [3, 6, 7, 8], 35⟩, ⟨4433617439383, 3, [3, 6, 7, 8], 29⟩, ⟨4434154277415, 3, [3, 6, 7, 8], 39⟩, ⟨4434154277399, 3, [3, 6, 7, 8], 29⟩,
  ⟨4433617439639, 3, [3, 6, 7, 8], 35⟩, ⟨4434154277655, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound881 : checkSeedIndex localPlan881 localIndex881 = true :=
  index_of_summary_map localPlan881 (by decide +kernel)

private def localTags881 : Array Nat :=
  #[
  1724076483108315276409556645385394312102016235174494220, 394432027694223749956223110192149317803913192734113398803, 1245160026296205732494694239206149091064929822381834244, 478910702594044550030624144410515689914356220448542745,
  392899561292424479337561262240866708157313153487577940014, 6040213810008320362062742451638105707034768954283266052, 394144690626050340578928599630627815398856735504701063171, 394426107059544967228651501806184032045495177746343657476,
  383128271127727333383534269091772582122598375088783365, 393564017026151285574789062901976682756470082077801185285, 1724076483108315276409556645385394312102016536090705925, 287354606081560066618110608726513109538517218427408404,
  383128271127730736207203874617219953214417543079723012, 383128269899811628031619752365638887842103197059383301, 766258003219103214894757899196904566507812582897614853, 287435080015465280144166367753158129777189319883358211,
  287354607644006367030157322300542061402659403287822340, 34709191173748638068024408864972888932356
]

private theorem localCoverage881 :
    indexedCliqueCoverage localPlan881 localIndex881 4434162731527 35184099326975 localTags881 = true := by decide +kernel

theorem localCovered881 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162731527 x) (upper : packedSubset x 35184099326975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan881 localIndex881 localIndexSound881
    localCoverage881 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows881 kept (equal rfl ▸ correct) noClique absent

private def localKeys882 : List Nat := []

private def localRows882 : List SemanticReceipt := []

private theorem alignedRows882 :
    localRows882.map SemanticReceipt.core = localKeys882.map (fun c => c % 2^36) := by rfl

private def localPlan882 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[21]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch3[30]'(by decide), batch3[33]'(by decide), batch4[28]'(by decide),
  batch5[49]'(by decide), batch6[8]'(by decide), batch6[12]'(by decide), batch7[34]'(by decide), batch19[29]'(by decide), batch19[30]'(by decide),
  batch19[32]'(by decide), batch19[33]'(by decide), batch29[63]'(by decide), batch30[0]'(by decide), batch30[44]'(by decide), batch30[45]'(by decide),
  batch30[61]'(by decide), batch31[21]'(by decide), batch47[26]'(by decide), batch48[22]'(by decide), batch48[23]'(by decide), batch48[27]'(by decide),
  batch49[18]'(by decide)
]
  ears := group13_sharedEarTable
  accepted := localKeys882.contains
  exactCore := true

private def localIndex882 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩, ⟨4433080534567, 3, [3, 6, 7, 8], 35⟩, ⟨4434154279447, 3, [3, 6, 7, 8], 39⟩, ⟨4434160567823, 3, [3, 6, 7, 8], 29⟩, ⟨4434160567831, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434160603663, 3, [3, 6, 7, 8], 39⟩, ⟨4433087317519, 3, [3, 5, 7, 8], 41⟩, ⟨4433078437679, 3, [3, 4, 5, 8], 39⟩, ⟨4434160567951, 3, [3, 6, 7, 8], 35⟩, ⟨4433086826255, 3, [3, 6, 7, 8], 35⟩, ⟨4434160600623, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434154309159, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound882 : checkSeedIndex localPlan882 localIndex882 = true :=
  index_of_summary_map localPlan882 (by decide +kernel)

private def localTags882 : Array Nat :=
  #[
  389135133106892637267859788594611904016006965642395659, 392803761412453697231726340142163683374386661076413251589, 393953156361609193952330594542734971008850626463979016198, 383128269899811628031619752368132297346448113772331012,
  393468237516460308237863583772096555429868171396704501765, 394330285166373410211598524853320538062507181256149762111, 4405931987586821123977600906422623961568017020348534784, 393851399309664021738431236146962474192912896793393565720,
  287435080082367515729698082772893303586487422318350338, 392612196547130708117148711462296743265170339158858989572, 389135133329900089253166020009969086762211438437404683, 766258001078234377128583724258124464420732344766103557,
  287435080193871241758372837175700199355287582646992899, 287354607331798656509664361967562247011204566603857924, 383128271127729034795369269924902599448455186772983812, 287354606081584587909825788235650239484277973593227269,
  766395383504658997306206145949159164339851385171673092, 214842993088450319197547245177558103015680364511235
]

private theorem localCoverage882 :
    indexedCliqueCoverage localPlan882 localIndex882 4434162730503 35184099327999 localTags882 = true := by decide +kernel

theorem localCovered882 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162730503 x) (upper : packedSubset x 35184099327999)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan882 localIndex882 localIndexSound882
    localCoverage882 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows882 kept (equal rfl ▸ correct) noClique absent

private def localKeys883 : List Nat := []

private def localRows883 : List SemanticReceipt := []

private theorem alignedRows883 :
    localRows883.map SemanticReceipt.core = localKeys883.map (fun c => c % 2^36) := by rfl

private def localPlan883 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group13_sharedEarTable
  accepted := localKeys883.contains
  exactCore := true

private def localIndex883 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound883 : checkSeedIndex localPlan883 localIndex883 = true :=
  index_of_summary_map localPlan883 (by decide +kernel)

private def localTags883 : Array Nat :=
  #[
  245
]

private theorem localCoverage883 :
    indexedCliqueCoverage localPlan883 localIndex883 4434162860551 35184099459071 localTags883 = true := by decide +kernel

theorem localCovered883 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434162860551 x) (upper : packedSubset x 35184099459071)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan883 localIndex883 localIndexSound883
    localCoverage883 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows883 kept (equal rfl ▸ correct) noClique absent

private def localKeys884 : List Nat := []

private def localRows884 : List SemanticReceipt := []

private theorem alignedRows884 :
    localRows884.map SemanticReceipt.core = localKeys884.map (fun c => c % 2^36) := by rfl

private def localPlan884 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group13_sharedEarTable
  accepted := localKeys884.contains
  exactCore := true

private def localIndex884 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound884 : checkSeedIndex localPlan884 localIndex884 = true :=
  index_of_summary_map localPlan884 (by decide +kernel)

private def localTags884 : Array Nat :=
  #[
  1881198624791
]

private theorem localCoverage884 :
    indexedCliqueCoverage localPlan884 localIndex884 4434158436871 35184103653375 localTags884 = true := by decide +kernel

theorem localCovered884 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434158436871 x) (upper : packedSubset x 35184103653375)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan884 localIndex884 localIndexSound884
    localCoverage884 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows884 kept (equal rfl ▸ correct) noClique absent

private def localKeys885 : List Nat := []

private def localRows885 : List SemanticReceipt := []

private theorem alignedRows885 :
    localRows885.map SemanticReceipt.core = localKeys885.map (fun c => c % 2^36) := by rfl

private def localPlan885 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group13_sharedEarTable
  accepted := localKeys885.contains
  exactCore := true

private def localIndex885 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound885 : checkSeedIndex localPlan885 localIndex885 = true :=
  index_of_summary_map localPlan885 (by decide +kernel)

private def localTags885 : Array Nat :=
  #[
  5736950073426474500125
]

private theorem localCoverage885 :
    indexedCliqueCoverage localPlan885 localIndex885 4432809968135 35184372088831 localTags885 = true := by decide +kernel

theorem localCovered885 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4432809968135 x) (upper : packedSubset x 35184372088831)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan885 localIndex885 localIndexSound885
    localCoverage885 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows885 kept (equal rfl ▸ correct) noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem covered_local {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4432541532679 x) (upper : packedSubset x 35184372088831)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  rcases regionSplit lower upper 28 with l0|r0
  · rcases regionSplit lower l0 29 with l1|r1
    · rcases regionSplit lower l1 30 with l2|r2
      · exact localCovered0 h F lower l2 correct sorted present noClique absent
      · rcases regionSplit r2 l1 21 with l4|r4
        · rcases regionSplit r2 l4 22 with l5|r5
          · rcases regionSplit r2 l5 23 with l6|r6
            · rcases regionSplit r2 l6 15 with l7|r7
              · rcases regionSplit r2 l7 16 with l8|r8
                · rcases regionSplit r2 l8 17 with l9|r9
                  · rcases regionSplit r2 l9 10 with l10|r10
                    · rcases regionSplit r2 l10 11 with l11|r11
                      · rcases regionSplit r2 l11 12 with l12|r12
                        · rcases regionSplit r2 l12 6 with l13|r13
                          · rcases regionSplit r2 l13 7 with l14|r14
                            · rcases regionSplit r2 l14 8 with l15|r15
                              · rcases regionSplit r2 l15 3 with l16|r16
                                · rcases regionSplit r2 l16 4 with l17|r17
                                  · exact localCovered1 h F r2 l17 correct sorted present noClique absent
                                  · rcases regionSplit r17 l16 5 with l19|r19
                                    · rcases regionSplit r17 l19 13 with l20|r20
                                      · rcases regionSplit r17 l20 18 with l21|r21
                                        · rcases regionSplit r17 l21 19 with l22|r22
                                          · rcases regionSplit r17 l22 24 with l23|r23
                                            · exact localCovered2 h F r17 l23 correct sorted present noClique absent
                                            · exact localCovered3 h F r23 l22 correct sorted present noClique absent
                                          · exact localCovered4 h F r22 l21 correct sorted present noClique absent
                                        · exact localCovered5 h F r21 l20 correct sorted present noClique absent
                                      · exact localCovered6 h F r20 l19 correct sorted present noClique absent
                                    · rcases regionSplit r19 l16 13 with l1273|r1273
                                      · rcases regionSplit r19 l1273 18 with l1274|r1274
                                        · rcases regionSplit r19 l1274 19 with l1275|r1275
                                          · exact localCovered7 h F r19 l1275 correct sorted present noClique absent
                                          · exact localCovered8 h F r1275 l1274 correct sorted present noClique absent
                                        · exact localCovered9 h F r1274 l1273 correct sorted present noClique absent
                                      · exact localCovered10 h F r1273 l16 correct sorted present noClique absent
                                · rcases regionSplit r16 l15 4 with l2226|r2226
                                  · exact localCovered11 h F r16 l2226 correct sorted present noClique absent
                                  · rcases regionSplit r2226 l15 5 with l2228|r2228
                                    · rcases regionSplit r2226 l2228 13 with l2229|r2229
                                      · rcases regionSplit r2226 l2229 18 with l2230|r2230
                                        · rcases regionSplit r2226 l2230 19 with l2231|r2231
                                          · rcases regionSplit r2226 l2231 24 with l2232|r2232
                                            · exact localCovered12 h F r2226 l2232 correct sorted present noClique absent
                                            · exact localCovered13 h F r2232 l2231 correct sorted present noClique absent
                                          · exact localCovered14 h F r2231 l2230 correct sorted present noClique absent
                                        · exact localCovered15 h F r2230 l2229 correct sorted present noClique absent
                                      · exact localCovered16 h F r2229 l2228 correct sorted present noClique absent
                                    · exact localCovered17 h F r2228 l15 correct sorted present noClique absent
                              · rcases regionSplit r15 l14 3 with l3437|r3437
                                · rcases regionSplit r15 l3437 4 with l3438|r3438
                                  · exact localCovered18 h F r15 l3438 correct sorted present noClique absent
                                  · rcases regionSplit r3438 l3437 5 with l3440|r3440
                                    · exact localCovered19 h F r3438 l3440 correct sorted present noClique absent
                                    · exact localCovered20 h F r3440 l3437 correct sorted present noClique absent
                                · exact localCovered21 h F r3437 l14 correct sorted present noClique absent
                            · rcases regionSplit r14 l13 8 with l4694|r4694
                              · rcases regionSplit r14 l4694 3 with l4695|r4695
                                · rcases regionSplit r14 l4695 4 with l4696|r4696
                                  · exact localCovered22 h F r14 l4696 correct sorted present noClique absent
                                  · rcases regionSplit r4696 l4695 5 with l4698|r4698
                                    · exact localCovered23 h F r4696 l4698 correct sorted present noClique absent
                                    · exact localCovered24 h F r4698 l4695 correct sorted present noClique absent
                                · exact localCovered25 h F r4695 l4694 correct sorted present noClique absent
                              · rcases regionSplit r4694 l13 3 with l5714|r5714
                                · exact localCovered26 h F r4694 l5714 correct sorted present noClique absent
                                · exact localCovered27 h F r5714 l13 correct sorted present noClique absent
                          · exact localCovered28 h F r13 l12 correct sorted present noClique absent
                        · rcases regionSplit r12 l11 6 with l6522|r6522
                          · rcases regionSplit r12 l6522 7 with l6523|r6523
                            · rcases regionSplit r12 l6523 8 with l6524|r6524
                              · rcases regionSplit r12 l6524 3 with l6525|r6525
                                · rcases regionSplit r12 l6525 4 with l6526|r6526
                                  · exact localCovered29 h F r12 l6526 correct sorted present noClique absent
                                  · rcases regionSplit r6526 l6525 5 with l6528|r6528
                                    · rcases regionSplit r6526 l6528 13 with l6529|r6529
                                      · exact localCovered30 h F r6526 l6529 correct sorted present noClique absent
                                      · exact localCovered31 h F r6529 l6528 correct sorted present noClique absent
                                    · exact localCovered32 h F r6528 l6525 correct sorted present noClique absent
                                · exact localCovered33 h F r6525 l6524 correct sorted present noClique absent
                              · rcases regionSplit r6524 l6523 3 with l7982|r7982
                                · exact localCovered34 h F r6524 l7982 correct sorted present noClique absent
                                · exact localCovered35 h F r7982 l6523 correct sorted present noClique absent
                            · rcases regionSplit r6523 l6522 8 with l8631|r8631
                              · exact localCovered36 h F r6523 l8631 correct sorted present noClique absent
                              · exact localCovered37 h F r8631 l6522 correct sorted present noClique absent
                          · exact localCovered38 h F r6522 l11 correct sorted present noClique absent
                      · rcases regionSplit r11 l10 12 with l9293|r9293
                        · rcases regionSplit r11 l9293 6 with l9294|r9294
                          · rcases regionSplit r11 l9294 7 with l9295|r9295
                            · rcases regionSplit r11 l9295 8 with l9296|r9296
                              · rcases regionSplit r11 l9296 3 with l9297|r9297
                                · rcases regionSplit r11 l9297 4 with l9298|r9298
                                  · exact localCovered39 h F r11 l9298 correct sorted present noClique absent
                                  · rcases regionSplit r9298 l9297 5 with l9300|r9300
                                    · rcases regionSplit r9298 l9300 13 with l9301|r9301
                                      · exact localCovered40 h F r9298 l9301 correct sorted present noClique absent
                                      · exact localCovered41 h F r9301 l9300 correct sorted present noClique absent
                                    · exact localCovered42 h F r9300 l9297 correct sorted present noClique absent
                                · rcases regionSplit r9297 l9296 4 with l10293|r10293
                                  · rcases regionSplit r9297 l10293 5 with l10294|r10294
                                    · exact localCovered43 h F r9297 l10294 correct sorted present noClique absent
                                    · exact localCovered44 h F r10294 l10293 correct sorted present noClique absent
                                  · exact localCovered45 h F r10293 l9296 correct sorted present noClique absent
                              · rcases regionSplit r9296 l9295 3 with l11194|r11194
                                · exact localCovered46 h F r9296 l11194 correct sorted present noClique absent
                                · exact localCovered47 h F r11194 l9295 correct sorted present noClique absent
                            · rcases regionSplit r9295 l9294 8 with l11915|r11915
                              · exact localCovered48 h F r9295 l11915 correct sorted present noClique absent
                              · exact localCovered49 h F r11915 l9294 correct sorted present noClique absent
                          · rcases regionSplit r9294 l9293 7 with l12574|r12574
                            · exact localCovered50 h F r9294 l12574 correct sorted present noClique absent
                            · exact localCovered51 h F r12574 l9293 correct sorted present noClique absent
                        · rcases regionSplit r9293 l10 6 with l13195|r13195
                          · rcases regionSplit r9293 l13195 7 with l13196|r13196
                            · rcases regionSplit r9293 l13196 8 with l13197|r13197
                              · rcases regionSplit r9293 l13197 3 with l13198|r13198
                                · rcases regionSplit r9293 l13198 4 with l13199|r13199
                                  · exact localCovered52 h F r9293 l13199 correct sorted present noClique absent
                                  · rcases regionSplit r13199 l13198 5 with l13201|r13201
                                    · exact localCovered53 h F r13199 l13201 correct sorted present noClique absent
                                    · exact localCovered54 h F r13201 l13198 correct sorted present noClique absent
                                · rcases regionSplit r13198 l13197 4 with l13876|r13876
                                  · rcases regionSplit r13198 l13876 5 with l13877|r13877
                                    · exact localCovered55 h F r13198 l13877 correct sorted present noClique absent
                                    · exact localCovered56 h F r13877 l13876 correct sorted present noClique absent
                                  · exact localCovered57 h F r13876 l13197 correct sorted present noClique absent
                              · rcases regionSplit r13197 l13196 3 with l14791|r14791
                                · exact localCovered58 h F r13197 l14791 correct sorted present noClique absent
                                · exact localCovered59 h F r14791 l13196 correct sorted present noClique absent
                            · exact localCovered60 h F r13196 l13195 correct sorted present noClique absent
                          · exact localCovered61 h F r13195 l10 correct sorted present noClique absent
                    · rcases regionSplit r10 l9 11 with l16140|r16140
                      · exact localCovered62 h F r10 l16140 correct sorted present noClique absent
                      · rcases regionSplit r16140 l9 12 with l16142|r16142
                        · rcases regionSplit r16140 l16142 6 with l16143|r16143
                          · rcases regionSplit r16140 l16143 7 with l16144|r16144
                            · rcases regionSplit r16140 l16144 8 with l16145|r16145
                              · rcases regionSplit r16140 l16145 3 with l16146|r16146
                                · rcases regionSplit r16140 l16146 4 with l16147|r16147
                                  · exact localCovered63 h F r16140 l16147 correct sorted present noClique absent
                                  · rcases regionSplit r16147 l16146 5 with l16149|r16149
                                    · exact localCovered64 h F r16147 l16149 correct sorted present noClique absent
                                    · exact localCovered65 h F r16149 l16146 correct sorted present noClique absent
                                · exact localCovered66 h F r16146 l16145 correct sorted present noClique absent
                              · exact localCovered67 h F r16145 l16144 correct sorted present noClique absent
                            · exact localCovered68 h F r16144 l16143 correct sorted present noClique absent
                          · exact localCovered69 h F r16143 l16142 correct sorted present noClique absent
                        · exact localCovered70 h F r16142 l9 correct sorted present noClique absent
                  · rcases regionSplit r9 l8 10 with l17705|r17705
                    · rcases regionSplit r9 l17705 11 with l17706|r17706
                      · rcases regionSplit r9 l17706 12 with l17707|r17707
                        · rcases regionSplit r9 l17707 6 with l17708|r17708
                          · rcases regionSplit r9 l17708 7 with l17709|r17709
                            · rcases regionSplit r9 l17709 8 with l17710|r17710
                              · rcases regionSplit r9 l17710 3 with l17711|r17711
                                · rcases regionSplit r9 l17711 4 with l17712|r17712
                                  · exact localCovered71 h F r9 l17712 correct sorted present noClique absent
                                  · rcases regionSplit r17712 l17711 5 with l17714|r17714
                                    · rcases regionSplit r17712 l17714 13 with l17715|r17715
                                      · exact localCovered72 h F r17712 l17715 correct sorted present noClique absent
                                      · exact localCovered73 h F r17715 l17714 correct sorted present noClique absent
                                    · exact localCovered74 h F r17714 l17711 correct sorted present noClique absent
                                · exact localCovered75 h F r17711 l17710 correct sorted present noClique absent
                              · rcases regionSplit r17710 l17709 3 with l19216|r19216
                                · exact localCovered76 h F r17710 l19216 correct sorted present noClique absent
                                · exact localCovered77 h F r19216 l17709 correct sorted present noClique absent
                            · rcases regionSplit r17709 l17708 8 with l19919|r19919
                              · rcases regionSplit r17709 l19919 3 with l19920|r19920
                                · exact localCovered78 h F r17709 l19920 correct sorted present noClique absent
                                · exact localCovered79 h F r19920 l19919 correct sorted present noClique absent
                              · exact localCovered80 h F r19919 l17708 correct sorted present noClique absent
                          · exact localCovered81 h F r17708 l17707 correct sorted present noClique absent
                        · rcases regionSplit r17707 l17706 6 with l20961|r20961
                          · rcases regionSplit r17707 l20961 7 with l20962|r20962
                            · rcases regionSplit r17707 l20962 8 with l20963|r20963
                              · rcases regionSplit r17707 l20963 3 with l20964|r20964
                                · exact localCovered82 h F r17707 l20964 correct sorted present noClique absent
                                · exact localCovered83 h F r20964 l20963 correct sorted present noClique absent
                              · exact localCovered84 h F r20963 l20962 correct sorted present noClique absent
                            · exact localCovered85 h F r20962 l20961 correct sorted present noClique absent
                          · exact localCovered86 h F r20961 l17706 correct sorted present noClique absent
                      · rcases regionSplit r17706 l17705 12 with l22156|r22156
                        · rcases regionSplit r17706 l22156 6 with l22157|r22157
                          · rcases regionSplit r17706 l22157 7 with l22158|r22158
                            · rcases regionSplit r17706 l22158 8 with l22159|r22159
                              · rcases regionSplit r17706 l22159 3 with l22160|r22160
                                · exact localCovered87 h F r17706 l22160 correct sorted present noClique absent
                                · exact localCovered88 h F r22160 l22159 correct sorted present noClique absent
                              · exact localCovered89 h F r22159 l22158 correct sorted present noClique absent
                            · exact localCovered90 h F r22158 l22157 correct sorted present noClique absent
                          · exact localCovered91 h F r22157 l22156 correct sorted present noClique absent
                        · rcases regionSplit r22156 l17705 6 with l23744|r23744
                          · rcases regionSplit r22156 l23744 7 with l23745|r23745
                            · rcases regionSplit r22156 l23745 8 with l23746|r23746
                              · exact localCovered92 h F r22156 l23746 correct sorted present noClique absent
                              · exact localCovered93 h F r23746 l23745 correct sorted present noClique absent
                            · exact localCovered94 h F r23745 l23744 correct sorted present noClique absent
                          · exact localCovered95 h F r23744 l17705 correct sorted present noClique absent
                    · rcases regionSplit r17705 l8 11 with l24721|r24721
                      · exact localCovered96 h F r17705 l24721 correct sorted present noClique absent
                      · rcases regionSplit r24721 l8 12 with l24723|r24723
                        · rcases regionSplit r24721 l24723 6 with l24724|r24724
                          · rcases regionSplit r24721 l24724 7 with l24725|r24725
                            · exact localCovered97 h F r24721 l24725 correct sorted present noClique absent
                            · exact localCovered98 h F r24725 l24724 correct sorted present noClique absent
                          · exact localCovered99 h F r24724 l24723 correct sorted present noClique absent
                        · exact localCovered100 h F r24723 l8 correct sorted present noClique absent
                · rcases regionSplit r8 l7 17 with l25246|r25246
                  · rcases regionSplit r8 l25246 10 with l25247|r25247
                    · rcases regionSplit r8 l25247 11 with l25248|r25248
                      · rcases regionSplit r8 l25248 12 with l25249|r25249
                        · rcases regionSplit r8 l25249 6 with l25250|r25250
                          · rcases regionSplit r8 l25250 7 with l25251|r25251
                            · rcases regionSplit r8 l25251 8 with l25252|r25252
                              · rcases regionSplit r8 l25252 3 with l25253|r25253
                                · rcases regionSplit r8 l25253 4 with l25254|r25254
                                  · exact localCovered101 h F r8 l25254 correct sorted present noClique absent
                                  · rcases regionSplit r25254 l25253 5 with l25256|r25256
                                    · rcases regionSplit r25254 l25256 13 with l25257|r25257
                                      · exact localCovered102 h F r25254 l25257 correct sorted present noClique absent
                                      · exact localCovered103 h F r25257 l25256 correct sorted present noClique absent
                                    · exact localCovered104 h F r25256 l25253 correct sorted present noClique absent
                                · rcases regionSplit r25253 l25252 4 with l26051|r26051
                                  · exact localCovered105 h F r25253 l26051 correct sorted present noClique absent
                                  · exact localCovered106 h F r26051 l25252 correct sorted present noClique absent
                              · rcases regionSplit r25252 l25251 3 with l26704|r26704
                                · exact localCovered107 h F r25252 l26704 correct sorted present noClique absent
                                · exact localCovered108 h F r26704 l25251 correct sorted present noClique absent
                            · rcases regionSplit r25251 l25250 8 with l27459|r27459
                              · exact localCovered109 h F r25251 l27459 correct sorted present noClique absent
                              · exact localCovered110 h F r27459 l25250 correct sorted present noClique absent
                          · rcases regionSplit r25250 l25249 7 with l28190|r28190
                            · rcases regionSplit r25250 l28190 8 with l28191|r28191
                              · exact localCovered111 h F r25250 l28191 correct sorted present noClique absent
                              · exact localCovered112 h F r28191 l28190 correct sorted present noClique absent
                            · exact localCovered113 h F r28190 l25249 correct sorted present noClique absent
                        · rcases regionSplit r25249 l25248 6 with l28981|r28981
                          · rcases regionSplit r25249 l28981 7 with l28982|r28982
                            · rcases regionSplit r25249 l28982 8 with l28983|r28983
                              · exact localCovered114 h F r25249 l28983 correct sorted present noClique absent
                              · exact localCovered115 h F r28983 l28982 correct sorted present noClique absent
                            · exact localCovered116 h F r28982 l28981 correct sorted present noClique absent
                          · exact localCovered117 h F r28981 l25248 correct sorted present noClique absent
                      · rcases regionSplit r25248 l25247 12 with l30142|r30142
                        · rcases regionSplit r25248 l30142 6 with l30143|r30143
                          · rcases regionSplit r25248 l30143 7 with l30144|r30144
                            · rcases regionSplit r25248 l30144 8 with l30145|r30145
                              · rcases regionSplit r25248 l30145 3 with l30146|r30146
                                · exact localCovered118 h F r25248 l30146 correct sorted present noClique absent
                                · exact localCovered119 h F r30146 l30145 correct sorted present noClique absent
                              · exact localCovered120 h F r30145 l30144 correct sorted present noClique absent
                            · exact localCovered121 h F r30144 l30143 correct sorted present noClique absent
                          · exact localCovered122 h F r30143 l30142 correct sorted present noClique absent
                        · rcases regionSplit r30142 l25247 6 with l31380|r31380
                          · exact localCovered123 h F r30142 l31380 correct sorted present noClique absent
                          · exact localCovered124 h F r31380 l25247 correct sorted present noClique absent
                    · rcases regionSplit r25247 l25246 11 with l31963|r31963
                      · rcases regionSplit r25247 l31963 12 with l31964|r31964
                        · rcases regionSplit r25247 l31964 6 with l31965|r31965
                          · rcases regionSplit r25247 l31965 7 with l31966|r31966
                            · exact localCovered125 h F r25247 l31966 correct sorted present noClique absent
                            · exact localCovered126 h F r31966 l31965 correct sorted present noClique absent
                          · exact localCovered127 h F r31965 l31964 correct sorted present noClique absent
                        · exact localCovered128 h F r31964 l31963 correct sorted present noClique absent
                      · exact localCovered129 h F r31963 l25246 correct sorted present noClique absent
                  · rcases regionSplit r25246 l7 10 with l33800|r33800
                    · rcases regionSplit r25246 l33800 11 with l33801|r33801
                      · rcases regionSplit r25246 l33801 12 with l33802|r33802
                        · rcases regionSplit r25246 l33802 6 with l33803|r33803
                          · rcases regionSplit r25246 l33803 7 with l33804|r33804
                            · rcases regionSplit r25246 l33804 8 with l33805|r33805
                              · rcases regionSplit r25246 l33805 3 with l33806|r33806
                                · rcases regionSplit r25246 l33806 4 with l33807|r33807
                                  · exact localCovered130 h F r25246 l33807 correct sorted present noClique absent
                                  · rcases regionSplit r33807 l33806 5 with l33809|r33809
                                    · exact localCovered131 h F r33807 l33809 correct sorted present noClique absent
                                    · exact localCovered132 h F r33809 l33806 correct sorted present noClique absent
                                · rcases regionSplit r33806 l33805 4 with l34394|r34394
                                  · exact localCovered133 h F r33806 l34394 correct sorted present noClique absent
                                  · exact localCovered134 h F r34394 l33805 correct sorted present noClique absent
                              · rcases regionSplit r33805 l33804 3 with l35065|r35065
                                · exact localCovered135 h F r33805 l35065 correct sorted present noClique absent
                                · exact localCovered136 h F r35065 l33804 correct sorted present noClique absent
                            · rcases regionSplit r33804 l33803 8 with l35772|r35772
                              · exact localCovered137 h F r33804 l35772 correct sorted present noClique absent
                              · exact localCovered138 h F r35772 l33803 correct sorted present noClique absent
                          · rcases regionSplit r33803 l33802 7 with l36383|r36383
                            · rcases regionSplit r33803 l36383 8 with l36384|r36384
                              · exact localCovered139 h F r33803 l36384 correct sorted present noClique absent
                              · exact localCovered140 h F r36384 l36383 correct sorted present noClique absent
                            · exact localCovered141 h F r36383 l33802 correct sorted present noClique absent
                        · rcases regionSplit r33802 l33801 6 with l37088|r37088
                          · rcases regionSplit r33802 l37088 7 with l37089|r37089
                            · rcases regionSplit r33802 l37089 8 with l37090|r37090
                              · exact localCovered142 h F r33802 l37090 correct sorted present noClique absent
                              · exact localCovered143 h F r37090 l37089 correct sorted present noClique absent
                            · exact localCovered144 h F r37089 l37088 correct sorted present noClique absent
                          · exact localCovered145 h F r37088 l33801 correct sorted present noClique absent
                      · rcases regionSplit r33801 l33800 12 with l37999|r37999
                        · rcases regionSplit r33801 l37999 6 with l38000|r38000
                          · rcases regionSplit r33801 l38000 7 with l38001|r38001
                            · rcases regionSplit r33801 l38001 8 with l38002|r38002
                              · exact localCovered146 h F r33801 l38002 correct sorted present noClique absent
                              · exact localCovered147 h F r38002 l38001 correct sorted present noClique absent
                            · exact localCovered148 h F r38001 l38000 correct sorted present noClique absent
                          · exact localCovered149 h F r38000 l37999 correct sorted present noClique absent
                        · exact localCovered150 h F r37999 l33800 correct sorted present noClique absent
                    · rcases regionSplit r33800 l7 11 with l38888|r38888
                      · rcases regionSplit r33800 l38888 12 with l38889|r38889
                        · rcases regionSplit r33800 l38889 6 with l38890|r38890
                          · exact localCovered151 h F r33800 l38890 correct sorted present noClique absent
                          · exact localCovered152 h F r38890 l38889 correct sorted present noClique absent
                        · exact localCovered153 h F r38889 l38888 correct sorted present noClique absent
                      · exact localCovered154 h F r38888 l7 correct sorted present noClique absent
              · rcases regionSplit r7 l6 16 with l40183|r40183
                · exact localCovered155 h F r7 l40183 correct sorted present noClique absent
                · rcases regionSplit r40183 l6 17 with l40185|r40185
                  · rcases regionSplit r40183 l40185 10 with l40186|r40186
                    · rcases regionSplit r40183 l40186 11 with l40187|r40187
                      · rcases regionSplit r40183 l40187 12 with l40188|r40188
                        · rcases regionSplit r40183 l40188 6 with l40189|r40189
                          · rcases regionSplit r40183 l40189 7 with l40190|r40190
                            · rcases regionSplit r40183 l40190 8 with l40191|r40191
                              · rcases regionSplit r40183 l40191 3 with l40192|r40192
                                · exact localCovered156 h F r40183 l40192 correct sorted present noClique absent
                                · exact localCovered157 h F r40192 l40191 correct sorted present noClique absent
                              · exact localCovered158 h F r40191 l40190 correct sorted present noClique absent
                            · exact localCovered159 h F r40190 l40189 correct sorted present noClique absent
                          · exact localCovered160 h F r40189 l40188 correct sorted present noClique absent
                        · exact localCovered161 h F r40188 l40187 correct sorted present noClique absent
                      · rcases regionSplit r40187 l40186 12 with l42251|r42251
                        · rcases regionSplit r40187 l42251 6 with l42252|r42252
                          · exact localCovered162 h F r40187 l42252 correct sorted present noClique absent
                          · exact localCovered163 h F r42252 l42251 correct sorted present noClique absent
                        · exact localCovered164 h F r42251 l40186 correct sorted present noClique absent
                    · exact localCovered165 h F r40186 l40185 correct sorted present noClique absent
                  · exact localCovered166 h F r40185 l6 correct sorted present noClique absent
            · rcases regionSplit r6 l5 15 with l43176|r43176
              · rcases regionSplit r6 l43176 16 with l43177|r43177
                · rcases regionSplit r6 l43177 17 with l43178|r43178
                  · rcases regionSplit r6 l43178 10 with l43179|r43179
                    · rcases regionSplit r6 l43179 11 with l43180|r43180
                      · rcases regionSplit r6 l43180 12 with l43181|r43181
                        · rcases regionSplit r6 l43181 6 with l43182|r43182
                          · rcases regionSplit r6 l43182 7 with l43183|r43183
                            · rcases regionSplit r6 l43183 8 with l43184|r43184
                              · rcases regionSplit r6 l43184 3 with l43185|r43185
                                · rcases regionSplit r6 l43185 4 with l43186|r43186
                                  · exact localCovered167 h F r6 l43186 correct sorted present noClique absent
                                  · rcases regionSplit r43186 l43185 5 with l43188|r43188
                                    · rcases regionSplit r43186 l43188 13 with l43189|r43189
                                      · exact localCovered168 h F r43186 l43189 correct sorted present noClique absent
                                      · exact localCovered169 h F r43189 l43188 correct sorted present noClique absent
                                    · rcases regionSplit r43188 l43185 13 with l43796|r43796
                                      · exact localCovered170 h F r43188 l43796 correct sorted present noClique absent
                                      · exact localCovered171 h F r43796 l43185 correct sorted present noClique absent
                                · rcases regionSplit r43185 l43184 4 with l44335|r44335
                                  · exact localCovered172 h F r43185 l44335 correct sorted present noClique absent
                                  · rcases regionSplit r44335 l43184 5 with l44337|r44337
                                    · rcases regionSplit r44335 l44337 13 with l44338|r44338
                                      · exact localCovered173 h F r44335 l44338 correct sorted present noClique absent
                                      · exact localCovered174 h F r44338 l44337 correct sorted present noClique absent
                                    · exact localCovered175 h F r44337 l43184 correct sorted present noClique absent
                              · rcases regionSplit r43184 l43183 3 with l44894|r44894
                                · exact localCovered176 h F r43184 l44894 correct sorted present noClique absent
                                · exact localCovered177 h F r44894 l43183 correct sorted present noClique absent
                            · rcases regionSplit r43183 l43182 8 with l45575|r45575
                              · rcases regionSplit r43183 l45575 3 with l45576|r45576
                                · exact localCovered178 h F r43183 l45576 correct sorted present noClique absent
                                · exact localCovered179 h F r45576 l45575 correct sorted present noClique absent
                              · exact localCovered180 h F r45575 l43182 correct sorted present noClique absent
                          · exact localCovered181 h F r43182 l43181 correct sorted present noClique absent
                        · rcases regionSplit r43181 l43180 6 with l46769|r46769
                          · rcases regionSplit r43181 l46769 7 with l46770|r46770
                            · rcases regionSplit r43181 l46770 8 with l46771|r46771
                              · rcases regionSplit r43181 l46771 3 with l46772|r46772
                                · rcases regionSplit r43181 l46772 4 with l46773|r46773
                                  · exact localCovered182 h F r43181 l46773 correct sorted present noClique absent
                                  · rcases regionSplit r46773 l46772 5 with l46775|r46775
                                    · exact localCovered183 h F r46773 l46775 correct sorted present noClique absent
                                    · exact localCovered184 h F r46775 l46772 correct sorted present noClique absent
                                · exact localCovered185 h F r46772 l46771 correct sorted present noClique absent
                              · exact localCovered186 h F r46771 l46770 correct sorted present noClique absent
                            · exact localCovered187 h F r46770 l46769 correct sorted present noClique absent
                          · exact localCovered188 h F r46769 l43180 correct sorted present noClique absent
                      · rcases regionSplit r43180 l43179 12 with l48478|r48478
                        · rcases regionSplit r43180 l48478 6 with l48479|r48479
                          · rcases regionSplit r43180 l48479 7 with l48480|r48480
                            · rcases regionSplit r43180 l48480 8 with l48481|r48481
                              · rcases regionSplit r43180 l48481 3 with l48482|r48482
                                · rcases regionSplit r43180 l48482 4 with l48483|r48483
                                  · exact localCovered189 h F r43180 l48483 correct sorted present noClique absent
                                  · rcases regionSplit r48483 l48482 5 with l48485|r48485
                                    · exact localCovered190 h F r48483 l48485 correct sorted present noClique absent
                                    · exact localCovered191 h F r48485 l48482 correct sorted present noClique absent
                                · rcases regionSplit r48482 l48481 4 with l49056|r49056
                                  · exact localCovered192 h F r48482 l49056 correct sorted present noClique absent
                                  · exact localCovered193 h F r49056 l48481 correct sorted present noClique absent
                              · exact localCovered194 h F r48481 l48480 correct sorted present noClique absent
                            · exact localCovered195 h F r48480 l48479 correct sorted present noClique absent
                          · exact localCovered196 h F r48479 l48478 correct sorted present noClique absent
                        · rcases regionSplit r48478 l43179 6 with l50720|r50720
                          · rcases regionSplit r48478 l50720 7 with l50721|r50721
                            · rcases regionSplit r48478 l50721 8 with l50722|r50722
                              · rcases regionSplit r48478 l50722 3 with l50723|r50723
                                · exact localCovered197 h F r48478 l50723 correct sorted present noClique absent
                                · rcases regionSplit r50723 l50722 4 with l51145|r51145
                                  · exact localCovered198 h F r50723 l51145 correct sorted present noClique absent
                                  · exact localCovered199 h F r51145 l50722 correct sorted present noClique absent
                              · exact localCovered200 h F r50722 l50721 correct sorted present noClique absent
                            · exact localCovered201 h F r50721 l50720 correct sorted present noClique absent
                          · exact localCovered202 h F r50720 l43179 correct sorted present noClique absent
                    · rcases regionSplit r43179 l43178 11 with l52575|r52575
                      · exact localCovered203 h F r43179 l52575 correct sorted present noClique absent
                      · rcases regionSplit r52575 l43178 12 with l52577|r52577
                        · rcases regionSplit r52575 l52577 6 with l52578|r52578
                          · rcases regionSplit r52575 l52578 7 with l52579|r52579
                            · rcases regionSplit r52575 l52579 8 with l52580|r52580
                              · rcases regionSplit r52575 l52580 3 with l52581|r52581
                                · exact localCovered204 h F r52575 l52581 correct sorted present noClique absent
                                · exact localCovered205 h F r52581 l52580 correct sorted present noClique absent
                              · exact localCovered206 h F r52580 l52579 correct sorted present noClique absent
                            · exact localCovered207 h F r52579 l52578 correct sorted present noClique absent
                          · exact localCovered208 h F r52578 l52577 correct sorted present noClique absent
                        · exact localCovered209 h F r52577 l43178 correct sorted present noClique absent
                  · rcases regionSplit r43178 l43177 10 with l53574|r53574
                    · rcases regionSplit r43178 l53574 11 with l53575|r53575
                      · rcases regionSplit r43178 l53575 12 with l53576|r53576
                        · rcases regionSplit r43178 l53576 6 with l53577|r53577
                          · rcases regionSplit r43178 l53577 7 with l53578|r53578
                            · rcases regionSplit r43178 l53578 8 with l53579|r53579
                              · rcases regionSplit r43178 l53579 3 with l53580|r53580
                                · rcases regionSplit r43178 l53580 4 with l53581|r53581
                                  · exact localCovered210 h F r43178 l53581 correct sorted present noClique absent
                                  · rcases regionSplit r53581 l53580 5 with l53583|r53583
                                    · exact localCovered211 h F r53581 l53583 correct sorted present noClique absent
                                    · exact localCovered212 h F r53583 l53580 correct sorted present noClique absent
                                · exact localCovered213 h F r53580 l53579 correct sorted present noClique absent
                              · exact localCovered214 h F r53579 l53578 correct sorted present noClique absent
                            · exact localCovered215 h F r53578 l53577 correct sorted present noClique absent
                          · exact localCovered216 h F r53577 l53576 correct sorted present noClique absent
                        · rcases regionSplit r53576 l53575 6 with l55500|r55500
                          · rcases regionSplit r53576 l55500 7 with l55501|r55501
                            · rcases regionSplit r53576 l55501 8 with l55502|r55502
                              · exact localCovered217 h F r53576 l55502 correct sorted present noClique absent
                              · exact localCovered218 h F r55502 l55501 correct sorted present noClique absent
                            · exact localCovered219 h F r55501 l55500 correct sorted present noClique absent
                          · exact localCovered220 h F r55500 l53575 correct sorted present noClique absent
                      · rcases regionSplit r53575 l53574 12 with l56381|r56381
                        · rcases regionSplit r53575 l56381 6 with l56382|r56382
                          · rcases regionSplit r53575 l56382 7 with l56383|r56383
                            · rcases regionSplit r53575 l56383 8 with l56384|r56384
                              · exact localCovered221 h F r53575 l56384 correct sorted present noClique absent
                              · exact localCovered222 h F r56384 l56383 correct sorted present noClique absent
                            · exact localCovered223 h F r56383 l56382 correct sorted present noClique absent
                          · exact localCovered224 h F r56382 l56381 correct sorted present noClique absent
                        · rcases regionSplit r56381 l53574 6 with l57501|r57501
                          · rcases regionSplit r56381 l57501 7 with l57502|r57502
                            · rcases regionSplit r56381 l57502 8 with l57503|r57503
                              · exact localCovered225 h F r56381 l57503 correct sorted present noClique absent
                              · exact localCovered226 h F r57503 l57502 correct sorted present noClique absent
                            · exact localCovered227 h F r57502 l57501 correct sorted present noClique absent
                          · exact localCovered228 h F r57501 l53574 correct sorted present noClique absent
                    · exact localCovered229 h F r53574 l43177 correct sorted present noClique absent
                · rcases regionSplit r43177 l43176 17 with l58847|r58847
                  · rcases regionSplit r43177 l58847 10 with l58848|r58848
                    · rcases regionSplit r43177 l58848 11 with l58849|r58849
                      · rcases regionSplit r43177 l58849 12 with l58850|r58850
                        · rcases regionSplit r43177 l58850 6 with l58851|r58851
                          · rcases regionSplit r43177 l58851 7 with l58852|r58852
                            · rcases regionSplit r43177 l58852 8 with l58853|r58853
                              · rcases regionSplit r43177 l58853 3 with l58854|r58854
                                · exact localCovered230 h F r43177 l58854 correct sorted present noClique absent
                                · exact localCovered231 h F r58854 l58853 correct sorted present noClique absent
                              · exact localCovered232 h F r58853 l58852 correct sorted present noClique absent
                            · exact localCovered233 h F r58852 l58851 correct sorted present noClique absent
                          · exact localCovered234 h F r58851 l58850 correct sorted present noClique absent
                        · rcases regionSplit r58850 l58849 6 with l60470|r60470
                          · rcases regionSplit r58850 l60470 7 with l60471|r60471
                            · rcases regionSplit r58850 l60471 8 with l60472|r60472
                              · exact localCovered235 h F r58850 l60472 correct sorted present noClique absent
                              · exact localCovered236 h F r60472 l60471 correct sorted present noClique absent
                            · exact localCovered237 h F r60471 l60470 correct sorted present noClique absent
                          · exact localCovered238 h F r60470 l58849 correct sorted present noClique absent
                      · rcases regionSplit r58849 l58848 12 with l61449|r61449
                        · rcases regionSplit r58849 l61449 6 with l61450|r61450
                          · exact localCovered239 h F r58849 l61450 correct sorted present noClique absent
                          · exact localCovered240 h F r61450 l61449 correct sorted present noClique absent
                        · exact localCovered241 h F r61449 l58848 correct sorted present noClique absent
                    · rcases regionSplit r58848 l58847 11 with l62372|r62372
                      · exact localCovered242 h F r58848 l62372 correct sorted present noClique absent
                      · exact localCovered243 h F r62372 l58847 correct sorted present noClique absent
                  · rcases regionSplit r58847 l43176 10 with l62965|r62965
                    · rcases regionSplit r58847 l62965 11 with l62966|r62966
                      · rcases regionSplit r58847 l62966 12 with l62967|r62967
                        · rcases regionSplit r58847 l62967 6 with l62968|r62968
                          · rcases regionSplit r58847 l62968 7 with l62969|r62969
                            · rcases regionSplit r58847 l62969 8 with l62970|r62970
                              · exact localCovered244 h F r58847 l62970 correct sorted present noClique absent
                              · exact localCovered245 h F r62970 l62969 correct sorted present noClique absent
                            · exact localCovered246 h F r62969 l62968 correct sorted present noClique absent
                          · exact localCovered247 h F r62968 l62967 correct sorted present noClique absent
                        · rcases regionSplit r62967 l62966 6 with l64515|r64515
                          · rcases regionSplit r62967 l64515 7 with l64516|r64516
                            · rcases regionSplit r62967 l64516 8 with l64517|r64517
                              · exact localCovered248 h F r62967 l64517 correct sorted present noClique absent
                              · exact localCovered249 h F r64517 l64516 correct sorted present noClique absent
                            · exact localCovered250 h F r64516 l64515 correct sorted present noClique absent
                          · exact localCovered251 h F r64515 l62966 correct sorted present noClique absent
                      · exact localCovered252 h F r62966 l62965 correct sorted present noClique absent
                    · exact localCovered253 h F r62965 l43176 correct sorted present noClique absent
              · rcases regionSplit r43176 l5 16 with l66342|r66342
                · exact localCovered254 h F r43176 l66342 correct sorted present noClique absent
                · rcases regionSplit r66342 l5 17 with l66344|r66344
                  · rcases regionSplit r66342 l66344 10 with l66345|r66345
                    · rcases regionSplit r66342 l66345 11 with l66346|r66346
                      · rcases regionSplit r66342 l66346 12 with l66347|r66347
                        · rcases regionSplit r66342 l66347 6 with l66348|r66348
                          · rcases regionSplit r66342 l66348 7 with l66349|r66349
                            · exact localCovered255 h F r66342 l66349 correct sorted present noClique absent
                            · exact localCovered256 h F r66349 l66348 correct sorted present noClique absent
                          · exact localCovered257 h F r66348 l66347 correct sorted present noClique absent
                        · exact localCovered258 h F r66347 l66346 correct sorted present noClique absent
                      · exact localCovered259 h F r66346 l66345 correct sorted present noClique absent
                    · exact localCovered260 h F r66345 l66344 correct sorted present noClique absent
                  · exact localCovered261 h F r66344 l5 correct sorted present noClique absent
          · rcases regionSplit r5 l4 23 with l67953|r67953
            · rcases regionSplit r5 l67953 15 with l67954|r67954
              · rcases regionSplit r5 l67954 16 with l67955|r67955
                · rcases regionSplit r5 l67955 17 with l67956|r67956
                  · rcases regionSplit r5 l67956 10 with l67957|r67957
                    · rcases regionSplit r5 l67957 11 with l67958|r67958
                      · rcases regionSplit r5 l67958 12 with l67959|r67959
                        · rcases regionSplit r5 l67959 6 with l67960|r67960
                          · rcases regionSplit r5 l67960 7 with l67961|r67961
                            · rcases regionSplit r5 l67961 8 with l67962|r67962
                              · rcases regionSplit r5 l67962 3 with l67963|r67963
                                · rcases regionSplit r5 l67963 4 with l67964|r67964
                                  · exact localCovered262 h F r5 l67964 correct sorted present noClique absent
                                  · rcases regionSplit r67964 l67963 5 with l67966|r67966
                                    · exact localCovered263 h F r67964 l67966 correct sorted present noClique absent
                                    · exact localCovered264 h F r67966 l67963 correct sorted present noClique absent
                                · exact localCovered265 h F r67963 l67962 correct sorted present noClique absent
                              · rcases regionSplit r67962 l67961 3 with l69024|r69024
                                · exact localCovered266 h F r67962 l69024 correct sorted present noClique absent
                                · exact localCovered267 h F r69024 l67961 correct sorted present noClique absent
                            · rcases regionSplit r67961 l67960 8 with l69771|r69771
                              · exact localCovered268 h F r67961 l69771 correct sorted present noClique absent
                              · exact localCovered269 h F r69771 l67960 correct sorted present noClique absent
                          · rcases regionSplit r67960 l67959 7 with l70382|r70382
                            · exact localCovered270 h F r67960 l70382 correct sorted present noClique absent
                            · exact localCovered271 h F r70382 l67959 correct sorted present noClique absent
                        · rcases regionSplit r67959 l67958 6 with l71115|r71115
                          · rcases regionSplit r67959 l71115 7 with l71116|r71116
                            · rcases regionSplit r67959 l71116 8 with l71117|r71117
                              · rcases regionSplit r67959 l71117 3 with l71118|r71118
                                · exact localCovered272 h F r67959 l71118 correct sorted present noClique absent
                                · exact localCovered273 h F r71118 l71117 correct sorted present noClique absent
                              · rcases regionSplit r71117 l71116 3 with l71749|r71749
                                · exact localCovered274 h F r71117 l71749 correct sorted present noClique absent
                                · exact localCovered275 h F r71749 l71116 correct sorted present noClique absent
                            · exact localCovered276 h F r71116 l71115 correct sorted present noClique absent
                          · exact localCovered277 h F r71115 l67958 correct sorted present noClique absent
                      · rcases regionSplit r67958 l67957 12 with l72940|r72940
                        · rcases regionSplit r67958 l72940 6 with l72941|r72941
                          · rcases regionSplit r67958 l72941 7 with l72942|r72942
                            · rcases regionSplit r67958 l72942 8 with l72943|r72943
                              · rcases regionSplit r67958 l72943 3 with l72944|r72944
                                · exact localCovered278 h F r67958 l72944 correct sorted present noClique absent
                                · exact localCovered279 h F r72944 l72943 correct sorted present noClique absent
                              · exact localCovered280 h F r72943 l72942 correct sorted present noClique absent
                            · exact localCovered281 h F r72942 l72941 correct sorted present noClique absent
                          · exact localCovered282 h F r72941 l72940 correct sorted present noClique absent
                        · rcases regionSplit r72940 l67957 6 with l74920|r74920
                          · rcases regionSplit r72940 l74920 7 with l74921|r74921
                            · rcases regionSplit r72940 l74921 8 with l74922|r74922
                              · exact localCovered283 h F r72940 l74922 correct sorted present noClique absent
                              · exact localCovered284 h F r74922 l74921 correct sorted present noClique absent
                            · exact localCovered285 h F r74921 l74920 correct sorted present noClique absent
                          · exact localCovered286 h F r74920 l67957 correct sorted present noClique absent
                    · rcases regionSplit r67957 l67956 11 with l76311|r76311
                      · rcases regionSplit r67957 l76311 12 with l76312|r76312
                        · rcases regionSplit r67957 l76312 6 with l76313|r76313
                          · rcases regionSplit r67957 l76313 7 with l76314|r76314
                            · rcases regionSplit r67957 l76314 8 with l76315|r76315
                              · exact localCovered287 h F r67957 l76315 correct sorted present noClique absent
                              · exact localCovered288 h F r76315 l76314 correct sorted present noClique absent
                            · exact localCovered289 h F r76314 l76313 correct sorted present noClique absent
                          · exact localCovered290 h F r76313 l76312 correct sorted present noClique absent
                        · rcases regionSplit r76312 l76311 6 with l77838|r77838
                          · rcases regionSplit r76312 l77838 7 with l77839|r77839
                            · rcases regionSplit r76312 l77839 8 with l77840|r77840
                              · exact localCovered291 h F r76312 l77840 correct sorted present noClique absent
                              · exact localCovered292 h F r77840 l77839 correct sorted present noClique absent
                            · exact localCovered293 h F r77839 l77838 correct sorted present noClique absent
                          · exact localCovered294 h F r77838 l76311 correct sorted present noClique absent
                      · rcases regionSplit r76311 l67956 12 with l79207|r79207
                        · rcases regionSplit r76311 l79207 6 with l79208|r79208
                          · rcases regionSplit r76311 l79208 7 with l79209|r79209
                            · rcases regionSplit r76311 l79209 8 with l79210|r79210
                              · exact localCovered295 h F r76311 l79210 correct sorted present noClique absent
                              · exact localCovered296 h F r79210 l79209 correct sorted present noClique absent
                            · exact localCovered297 h F r79209 l79208 correct sorted present noClique absent
                          · exact localCovered298 h F r79208 l79207 correct sorted present noClique absent
                        · exact localCovered299 h F r79207 l67956 correct sorted present noClique absent
                  · rcases regionSplit r67956 l67955 10 with l80552|r80552
                    · rcases regionSplit r67956 l80552 11 with l80553|r80553
                      · rcases regionSplit r67956 l80553 12 with l80554|r80554
                        · rcases regionSplit r67956 l80554 6 with l80555|r80555
                          · rcases regionSplit r67956 l80555 7 with l80556|r80556
                            · rcases regionSplit r67956 l80556 8 with l80557|r80557
                              · rcases regionSplit r67956 l80557 3 with l80558|r80558
                                · exact localCovered300 h F r67956 l80558 correct sorted present noClique absent
                                · exact localCovered301 h F r80558 l80557 correct sorted present noClique absent
                              · rcases regionSplit r80557 l80556 3 with l81289|r81289
                                · exact localCovered302 h F r80557 l81289 correct sorted present noClique absent
                                · exact localCovered303 h F r81289 l80556 correct sorted present noClique absent
                            · exact localCovered304 h F r80556 l80555 correct sorted present noClique absent
                          · rcases regionSplit r80555 l80554 7 with l82341|r82341
                            · exact localCovered305 h F r80555 l82341 correct sorted present noClique absent
                            · exact localCovered306 h F r82341 l80554 correct sorted present noClique absent
                        · rcases regionSplit r80554 l80553 6 with l82920|r82920
                          · rcases regionSplit r80554 l82920 7 with l82921|r82921
                            · rcases regionSplit r80554 l82921 8 with l82922|r82922
                              · exact localCovered307 h F r80554 l82922 correct sorted present noClique absent
                              · exact localCovered308 h F r82922 l82921 correct sorted present noClique absent
                            · exact localCovered309 h F r82921 l82920 correct sorted present noClique absent
                          · exact localCovered310 h F r82920 l80553 correct sorted present noClique absent
                      · rcases regionSplit r80553 l80552 12 with l84051|r84051
                        · rcases regionSplit r80553 l84051 6 with l84052|r84052
                          · rcases regionSplit r80553 l84052 7 with l84053|r84053
                            · rcases regionSplit r80553 l84053 8 with l84054|r84054
                              · exact localCovered311 h F r80553 l84054 correct sorted present noClique absent
                              · exact localCovered312 h F r84054 l84053 correct sorted present noClique absent
                            · exact localCovered313 h F r84053 l84052 correct sorted present noClique absent
                          · exact localCovered314 h F r84052 l84051 correct sorted present noClique absent
                        · rcases regionSplit r84051 l80552 6 with l85291|r85291
                          · rcases regionSplit r84051 l85291 7 with l85292|r85292
                            · rcases regionSplit r84051 l85292 8 with l85293|r85293
                              · exact localCovered315 h F r84051 l85293 correct sorted present noClique absent
                              · exact localCovered316 h F r85293 l85292 correct sorted present noClique absent
                            · exact localCovered317 h F r85292 l85291 correct sorted present noClique absent
                          · exact localCovered318 h F r85291 l80552 correct sorted present noClique absent
                    · rcases regionSplit r80552 l67955 11 with l86158|r86158
                      · rcases regionSplit r80552 l86158 12 with l86159|r86159
                        · rcases regionSplit r80552 l86159 6 with l86160|r86160
                          · rcases regionSplit r80552 l86160 7 with l86161|r86161
                            · rcases regionSplit r80552 l86161 8 with l86162|r86162
                              · exact localCovered319 h F r80552 l86162 correct sorted present noClique absent
                              · exact localCovered320 h F r86162 l86161 correct sorted present noClique absent
                            · exact localCovered321 h F r86161 l86160 correct sorted present noClique absent
                          · exact localCovered322 h F r86160 l86159 correct sorted present noClique absent
                        · rcases regionSplit r86159 l86158 6 with l87039|r87039
                          · rcases regionSplit r86159 l87039 7 with l87040|r87040
                            · rcases regionSplit r86159 l87040 8 with l87041|r87041
                              · exact localCovered323 h F r86159 l87041 correct sorted present noClique absent
                              · exact localCovered324 h F r87041 l87040 correct sorted present noClique absent
                            · exact localCovered325 h F r87040 l87039 correct sorted present noClique absent
                          · exact localCovered326 h F r87039 l86158 correct sorted present noClique absent
                      · rcases regionSplit r86158 l67955 12 with l87872|r87872
                        · rcases regionSplit r86158 l87872 6 with l87873|r87873
                          · rcases regionSplit r86158 l87873 7 with l87874|r87874
                            · rcases regionSplit r86158 l87874 8 with l87875|r87875
                              · exact localCovered327 h F r86158 l87875 correct sorted present noClique absent
                              · exact localCovered328 h F r87875 l87874 correct sorted present noClique absent
                            · exact localCovered329 h F r87874 l87873 correct sorted present noClique absent
                          · exact localCovered330 h F r87873 l87872 correct sorted present noClique absent
                        · exact localCovered331 h F r87872 l67955 correct sorted present noClique absent
                · rcases regionSplit r67955 l67954 17 with l88719|r88719
                  · rcases regionSplit r67955 l88719 10 with l88720|r88720
                    · rcases regionSplit r67955 l88720 11 with l88721|r88721
                      · rcases regionSplit r67955 l88721 12 with l88722|r88722
                        · rcases regionSplit r67955 l88722 6 with l88723|r88723
                          · rcases regionSplit r67955 l88723 7 with l88724|r88724
                            · rcases regionSplit r67955 l88724 8 with l88725|r88725
                              · exact localCovered332 h F r67955 l88725 correct sorted present noClique absent
                              · exact localCovered333 h F r88725 l88724 correct sorted present noClique absent
                            · exact localCovered334 h F r88724 l88723 correct sorted present noClique absent
                          · exact localCovered335 h F r88723 l88722 correct sorted present noClique absent
                        · rcases regionSplit r88722 l88721 6 with l90392|r90392
                          · rcases regionSplit r88722 l90392 7 with l90393|r90393
                            · exact localCovered336 h F r88722 l90393 correct sorted present noClique absent
                            · exact localCovered337 h F r90393 l90392 correct sorted present noClique absent
                          · exact localCovered338 h F r90392 l88721 correct sorted present noClique absent
                      · rcases regionSplit r88721 l88720 12 with l91107|r91107
                        · rcases regionSplit r88721 l91107 6 with l91108|r91108
                          · exact localCovered339 h F r88721 l91108 correct sorted present noClique absent
                          · exact localCovered340 h F r91108 l91107 correct sorted present noClique absent
                        · exact localCovered341 h F r91107 l88720 correct sorted present noClique absent
                    · rcases regionSplit r88720 l88719 11 with l92070|r92070
                      · rcases regionSplit r88720 l92070 12 with l92071|r92071
                        · exact localCovered342 h F r88720 l92071 correct sorted present noClique absent
                        · exact localCovered343 h F r92071 l92070 correct sorted present noClique absent
                      · exact localCovered344 h F r92070 l88719 correct sorted present noClique absent
                  · rcases regionSplit r88719 l67954 10 with l93051|r93051
                    · rcases regionSplit r88719 l93051 11 with l93052|r93052
                      · rcases regionSplit r88719 l93052 12 with l93053|r93053
                        · rcases regionSplit r88719 l93053 6 with l93054|r93054
                          · rcases regionSplit r88719 l93054 7 with l93055|r93055
                            · rcases regionSplit r88719 l93055 8 with l93056|r93056
                              · exact localCovered345 h F r88719 l93056 correct sorted present noClique absent
                              · exact localCovered346 h F r93056 l93055 correct sorted present noClique absent
                            · exact localCovered347 h F r93055 l93054 correct sorted present noClique absent
                          · exact localCovered348 h F r93054 l93053 correct sorted present noClique absent
                        · rcases regionSplit r93053 l93052 6 with l94433|r94433
                          · exact localCovered349 h F r93053 l94433 correct sorted present noClique absent
                          · exact localCovered350 h F r94433 l93052 correct sorted present noClique absent
                      · exact localCovered351 h F r93052 l93051 correct sorted present noClique absent
                    · exact localCovered352 h F r93051 l67954 correct sorted present noClique absent
              · rcases regionSplit r67954 l67953 16 with l95986|r95986
                · rcases regionSplit r67954 l95986 17 with l95987|r95987
                  · rcases regionSplit r67954 l95987 10 with l95988|r95988
                    · rcases regionSplit r67954 l95988 11 with l95989|r95989
                      · rcases regionSplit r67954 l95989 12 with l95990|r95990
                        · rcases regionSplit r67954 l95990 6 with l95991|r95991
                          · rcases regionSplit r67954 l95991 7 with l95992|r95992
                            · rcases regionSplit r67954 l95992 8 with l95993|r95993
                              · exact localCovered353 h F r67954 l95993 correct sorted present noClique absent
                              · exact localCovered354 h F r95993 l95992 correct sorted present noClique absent
                            · exact localCovered355 h F r95992 l95991 correct sorted present noClique absent
                          · exact localCovered356 h F r95991 l95990 correct sorted present noClique absent
                        · rcases regionSplit r95990 l95989 6 with l97290|r97290
                          · exact localCovered357 h F r95990 l97290 correct sorted present noClique absent
                          · exact localCovered358 h F r97290 l95989 correct sorted present noClique absent
                      · rcases regionSplit r95989 l95988 12 with l97893|r97893
                        · exact localCovered359 h F r95989 l97893 correct sorted present noClique absent
                        · exact localCovered360 h F r97893 l95988 correct sorted present noClique absent
                    · exact localCovered361 h F r95988 l95987 correct sorted present noClique absent
                  · rcases regionSplit r95987 l95986 10 with l98965|r98965
                    · rcases regionSplit r95987 l98965 11 with l98966|r98966
                      · rcases regionSplit r95987 l98966 12 with l98967|r98967
                        · rcases regionSplit r95987 l98967 6 with l98968|r98968
                          · rcases regionSplit r95987 l98968 7 with l98969|r98969
                            · rcases regionSplit r95987 l98969 8 with l98970|r98970
                              · exact localCovered362 h F r95987 l98970 correct sorted present noClique absent
                              · exact localCovered363 h F r98970 l98969 correct sorted present noClique absent
                            · exact localCovered364 h F r98969 l98968 correct sorted present noClique absent
                          · exact localCovered365 h F r98968 l98967 correct sorted present noClique absent
                        · rcases regionSplit r98967 l98966 6 with l100293|r100293
                          · exact localCovered366 h F r98967 l100293 correct sorted present noClique absent
                          · exact localCovered367 h F r100293 l98966 correct sorted present noClique absent
                      · rcases regionSplit r98966 l98965 12 with l100830|r100830
                        · exact localCovered368 h F r98966 l100830 correct sorted present noClique absent
                        · exact localCovered369 h F r100830 l98965 correct sorted present noClique absent
                    · exact localCovered370 h F r98965 l95986 correct sorted present noClique absent
                · rcases regionSplit r95986 l67953 17 with l101760|r101760
                  · rcases regionSplit r95986 l101760 10 with l101761|r101761
                    · rcases regionSplit r95986 l101761 11 with l101762|r101762
                      · rcases regionSplit r95986 l101762 12 with l101763|r101763
                        · rcases regionSplit r95986 l101763 6 with l101764|r101764
                          · rcases regionSplit r95986 l101764 7 with l101765|r101765
                            · rcases regionSplit r95986 l101765 8 with l101766|r101766
                              · exact localCovered371 h F r95986 l101766 correct sorted present noClique absent
                              · exact localCovered372 h F r101766 l101765 correct sorted present noClique absent
                            · exact localCovered373 h F r101765 l101764 correct sorted present noClique absent
                          · exact localCovered374 h F r101764 l101763 correct sorted present noClique absent
                        · exact localCovered375 h F r101763 l101762 correct sorted present noClique absent
                      · rcases regionSplit r101762 l101761 12 with l103590|r103590
                        · exact localCovered376 h F r101762 l103590 correct sorted present noClique absent
                        · exact localCovered377 h F r103590 l101761 correct sorted present noClique absent
                    · exact localCovered378 h F r101761 l101760 correct sorted present noClique absent
                  · exact localCovered379 h F r101760 l67953 correct sorted present noClique absent
            · rcases regionSplit r67953 l4 15 with l104535|r104535
              · rcases regionSplit r67953 l104535 16 with l104536|r104536
                · rcases regionSplit r67953 l104536 17 with l104537|r104537
                  · rcases regionSplit r67953 l104537 10 with l104538|r104538
                    · rcases regionSplit r67953 l104538 11 with l104539|r104539
                      · rcases regionSplit r67953 l104539 12 with l104540|r104540
                        · rcases regionSplit r67953 l104540 6 with l104541|r104541
                          · rcases regionSplit r67953 l104541 7 with l104542|r104542
                            · rcases regionSplit r67953 l104542 8 with l104543|r104543
                              · rcases regionSplit r67953 l104543 3 with l104544|r104544
                                · exact localCovered380 h F r67953 l104544 correct sorted present noClique absent
                                · exact localCovered381 h F r104544 l104543 correct sorted present noClique absent
                              · rcases regionSplit r104543 l104542 3 with l105391|r105391
                                · exact localCovered382 h F r104543 l105391 correct sorted present noClique absent
                                · exact localCovered383 h F r105391 l104542 correct sorted present noClique absent
                            · exact localCovered384 h F r104542 l104541 correct sorted present noClique absent
                          · rcases regionSplit r104541 l104540 7 with l106513|r106513
                            · exact localCovered385 h F r104541 l106513 correct sorted present noClique absent
                            · exact localCovered386 h F r106513 l104540 correct sorted present noClique absent
                        · rcases regionSplit r104540 l104539 6 with l107144|r107144
                          · rcases regionSplit r104540 l107144 7 with l107145|r107145
                            · rcases regionSplit r104540 l107145 8 with l107146|r107146
                              · rcases regionSplit r104540 l107146 3 with l107147|r107147
                                · exact localCovered387 h F r104540 l107147 correct sorted present noClique absent
                                · exact localCovered388 h F r107147 l107146 correct sorted present noClique absent
                              · exact localCovered389 h F r107146 l107145 correct sorted present noClique absent
                            · exact localCovered390 h F r107145 l107144 correct sorted present noClique absent
                          · exact localCovered391 h F r107144 l104539 correct sorted present noClique absent
                      · rcases regionSplit r104539 l104538 12 with l108735|r108735
                        · rcases regionSplit r104539 l108735 6 with l108736|r108736
                          · rcases regionSplit r104539 l108736 7 with l108737|r108737
                            · rcases regionSplit r104539 l108737 8 with l108738|r108738
                              · exact localCovered392 h F r104539 l108738 correct sorted present noClique absent
                              · exact localCovered393 h F r108738 l108737 correct sorted present noClique absent
                            · exact localCovered394 h F r108737 l108736 correct sorted present noClique absent
                          · exact localCovered395 h F r108736 l108735 correct sorted present noClique absent
                        · rcases regionSplit r108735 l104538 6 with l110197|r110197
                          · rcases regionSplit r108735 l110197 7 with l110198|r110198
                            · rcases regionSplit r108735 l110198 8 with l110199|r110199
                              · exact localCovered396 h F r108735 l110199 correct sorted present noClique absent
                              · exact localCovered397 h F r110199 l110198 correct sorted present noClique absent
                            · exact localCovered398 h F r110198 l110197 correct sorted present noClique absent
                          · exact localCovered399 h F r110197 l104538 correct sorted present noClique absent
                    · rcases regionSplit r104538 l104537 11 with l111368|r111368
                      · rcases regionSplit r104538 l111368 12 with l111369|r111369
                        · rcases regionSplit r104538 l111369 6 with l111370|r111370
                          · rcases regionSplit r104538 l111370 7 with l111371|r111371
                            · rcases regionSplit r104538 l111371 8 with l111372|r111372
                              · exact localCovered400 h F r104538 l111372 correct sorted present noClique absent
                              · exact localCovered401 h F r111372 l111371 correct sorted present noClique absent
                            · exact localCovered402 h F r111371 l111370 correct sorted present noClique absent
                          · exact localCovered403 h F r111370 l111369 correct sorted present noClique absent
                        · rcases regionSplit r111369 l111368 6 with l112709|r112709
                          · rcases regionSplit r111369 l112709 7 with l112710|r112710
                            · rcases regionSplit r111369 l112710 8 with l112711|r112711
                              · exact localCovered404 h F r111369 l112711 correct sorted present noClique absent
                              · exact localCovered405 h F r112711 l112710 correct sorted present noClique absent
                            · exact localCovered406 h F r112710 l112709 correct sorted present noClique absent
                          · exact localCovered407 h F r112709 l111368 correct sorted present noClique absent
                      · rcases regionSplit r111368 l104537 12 with l113888|r113888
                        · rcases regionSplit r111368 l113888 6 with l113889|r113889
                          · rcases regionSplit r111368 l113889 7 with l113890|r113890
                            · rcases regionSplit r111368 l113890 8 with l113891|r113891
                              · exact localCovered408 h F r111368 l113891 correct sorted present noClique absent
                              · exact localCovered409 h F r113891 l113890 correct sorted present noClique absent
                            · exact localCovered410 h F r113890 l113889 correct sorted present noClique absent
                          · exact localCovered411 h F r113889 l113888 correct sorted present noClique absent
                        · exact localCovered412 h F r113888 l104537 correct sorted present noClique absent
                  · rcases regionSplit r104537 l104536 10 with l115055|r115055
                    · rcases regionSplit r104537 l115055 11 with l115056|r115056
                      · rcases regionSplit r104537 l115056 12 with l115057|r115057
                        · rcases regionSplit r104537 l115057 6 with l115058|r115058
                          · rcases regionSplit r104537 l115058 7 with l115059|r115059
                            · rcases regionSplit r104537 l115059 8 with l115060|r115060
                              · rcases regionSplit r104537 l115060 3 with l115061|r115061
                                · exact localCovered413 h F r104537 l115061 correct sorted present noClique absent
                                · exact localCovered414 h F r115061 l115060 correct sorted present noClique absent
                              · rcases regionSplit r115060 l115059 3 with l115698|r115698
                                · exact localCovered415 h F r115060 l115698 correct sorted present noClique absent
                                · exact localCovered416 h F r115698 l115059 correct sorted present noClique absent
                            · exact localCovered417 h F r115059 l115058 correct sorted present noClique absent
                          · exact localCovered418 h F r115058 l115057 correct sorted present noClique absent
                        · rcases regionSplit r115057 l115056 6 with l117083|r117083
                          · rcases regionSplit r115057 l117083 7 with l117084|r117084
                            · rcases regionSplit r115057 l117084 8 with l117085|r117085
                              · exact localCovered419 h F r115057 l117085 correct sorted present noClique absent
                              · exact localCovered420 h F r117085 l117084 correct sorted present noClique absent
                            · exact localCovered421 h F r117084 l117083 correct sorted present noClique absent
                          · exact localCovered422 h F r117083 l115056 correct sorted present noClique absent
                      · rcases regionSplit r115056 l115055 12 with l118044|r118044
                        · rcases regionSplit r115056 l118044 6 with l118045|r118045
                          · rcases regionSplit r115056 l118045 7 with l118046|r118046
                            · rcases regionSplit r115056 l118046 8 with l118047|r118047
                              · exact localCovered423 h F r115056 l118047 correct sorted present noClique absent
                              · exact localCovered424 h F r118047 l118046 correct sorted present noClique absent
                            · exact localCovered425 h F r118046 l118045 correct sorted present noClique absent
                          · exact localCovered426 h F r118045 l118044 correct sorted present noClique absent
                        · rcases regionSplit r118044 l115055 6 with l119032|r119032
                          · rcases regionSplit r118044 l119032 7 with l119033|r119033
                            · rcases regionSplit r118044 l119033 8 with l119034|r119034
                              · exact localCovered427 h F r118044 l119034 correct sorted present noClique absent
                              · exact localCovered428 h F r119034 l119033 correct sorted present noClique absent
                            · exact localCovered429 h F r119033 l119032 correct sorted present noClique absent
                          · exact localCovered430 h F r119032 l115055 correct sorted present noClique absent
                    · rcases regionSplit r115055 l104536 11 with l119891|r119891
                      · rcases regionSplit r115055 l119891 12 with l119892|r119892
                        · rcases regionSplit r115055 l119892 6 with l119893|r119893
                          · rcases regionSplit r115055 l119893 7 with l119894|r119894
                            · rcases regionSplit r115055 l119894 8 with l119895|r119895
                              · exact localCovered431 h F r115055 l119895 correct sorted present noClique absent
                              · exact localCovered432 h F r119895 l119894 correct sorted present noClique absent
                            · exact localCovered433 h F r119894 l119893 correct sorted present noClique absent
                          · exact localCovered434 h F r119893 l119892 correct sorted present noClique absent
                        · rcases regionSplit r119892 l119891 6 with l120760|r120760
                          · rcases regionSplit r119892 l120760 7 with l120761|r120761
                            · rcases regionSplit r119892 l120761 8 with l120762|r120762
                              · exact localCovered435 h F r119892 l120762 correct sorted present noClique absent
                              · exact localCovered436 h F r120762 l120761 correct sorted present noClique absent
                            · exact localCovered437 h F r120761 l120760 correct sorted present noClique absent
                          · exact localCovered438 h F r120760 l119891 correct sorted present noClique absent
                      · rcases regionSplit r119891 l104536 12 with l121589|r121589
                        · rcases regionSplit r119891 l121589 6 with l121590|r121590
                          · rcases regionSplit r119891 l121590 7 with l121591|r121591
                            · rcases regionSplit r119891 l121591 8 with l121592|r121592
                              · exact localCovered439 h F r119891 l121592 correct sorted present noClique absent
                              · exact localCovered440 h F r121592 l121591 correct sorted present noClique absent
                            · exact localCovered441 h F r121591 l121590 correct sorted present noClique absent
                          · exact localCovered442 h F r121590 l121589 correct sorted present noClique absent
                        · exact localCovered443 h F r121589 l104536 correct sorted present noClique absent
                · rcases regionSplit r104536 l104535 17 with l122432|r122432
                  · rcases regionSplit r104536 l122432 10 with l122433|r122433
                    · rcases regionSplit r104536 l122433 11 with l122434|r122434
                      · rcases regionSplit r104536 l122434 12 with l122435|r122435
                        · rcases regionSplit r104536 l122435 6 with l122436|r122436
                          · rcases regionSplit r104536 l122436 7 with l122437|r122437
                            · rcases regionSplit r104536 l122437 8 with l122438|r122438
                              · exact localCovered444 h F r104536 l122438 correct sorted present noClique absent
                              · exact localCovered445 h F r122438 l122437 correct sorted present noClique absent
                            · exact localCovered446 h F r122437 l122436 correct sorted present noClique absent
                          · exact localCovered447 h F r122436 l122435 correct sorted present noClique absent
                        · rcases regionSplit r122435 l122434 6 with l123579|r123579
                          · exact localCovered448 h F r122435 l123579 correct sorted present noClique absent
                          · exact localCovered449 h F r123579 l122434 correct sorted present noClique absent
                      · rcases regionSplit r122434 l122433 12 with l124162|r124162
                        · exact localCovered450 h F r122434 l124162 correct sorted present noClique absent
                        · exact localCovered451 h F r124162 l122433 correct sorted present noClique absent
                    · exact localCovered452 h F r122433 l122432 correct sorted present noClique absent
                  · exact localCovered453 h F r122432 l104535 correct sorted present noClique absent
              · rcases regionSplit r104535 l4 16 with l125141|r125141
                · rcases regionSplit r104535 l125141 17 with l125142|r125142
                  · rcases regionSplit r104535 l125142 10 with l125143|r125143
                    · rcases regionSplit r104535 l125143 11 with l125144|r125144
                      · rcases regionSplit r104535 l125144 12 with l125145|r125145
                        · rcases regionSplit r104535 l125145 6 with l125146|r125146
                          · rcases regionSplit r104535 l125146 7 with l125147|r125147
                            · exact localCovered454 h F r104535 l125147 correct sorted present noClique absent
                            · exact localCovered455 h F r125147 l125146 correct sorted present noClique absent
                          · exact localCovered456 h F r125146 l125145 correct sorted present noClique absent
                        · rcases regionSplit r125145 l125144 6 with l126183|r126183
                          · exact localCovered457 h F r125145 l126183 correct sorted present noClique absent
                          · exact localCovered458 h F r126183 l125144 correct sorted present noClique absent
                      · exact localCovered459 h F r125144 l125143 correct sorted present noClique absent
                    · exact localCovered460 h F r125143 l125142 correct sorted present noClique absent
                  · rcases regionSplit r125142 l125141 10 with l127482|r127482
                    · rcases regionSplit r125142 l127482 11 with l127483|r127483
                      · rcases regionSplit r125142 l127483 12 with l127484|r127484
                        · rcases regionSplit r125142 l127484 6 with l127485|r127485
                          · rcases regionSplit r125142 l127485 7 with l127486|r127486
                            · exact localCovered461 h F r125142 l127486 correct sorted present noClique absent
                            · exact localCovered462 h F r127486 l127485 correct sorted present noClique absent
                          · exact localCovered463 h F r127485 l127484 correct sorted present noClique absent
                        · rcases regionSplit r127484 l127483 6 with l128532|r128532
                          · exact localCovered464 h F r127484 l128532 correct sorted present noClique absent
                          · exact localCovered465 h F r128532 l127483 correct sorted present noClique absent
                      · exact localCovered466 h F r127483 l127482 correct sorted present noClique absent
                    · exact localCovered467 h F r127482 l125141 correct sorted present noClique absent
                · rcases regionSplit r125141 l4 17 with l129693|r129693
                  · rcases regionSplit r125141 l129693 10 with l129694|r129694
                    · rcases regionSplit r125141 l129694 11 with l129695|r129695
                      · rcases regionSplit r125141 l129695 12 with l129696|r129696
                        · rcases regionSplit r125141 l129696 6 with l129697|r129697
                          · rcases regionSplit r125141 l129697 7 with l129698|r129698
                            · exact localCovered468 h F r125141 l129698 correct sorted present noClique absent
                            · exact localCovered469 h F r129698 l129697 correct sorted present noClique absent
                          · exact localCovered470 h F r129697 l129696 correct sorted present noClique absent
                        · exact localCovered471 h F r129696 l129695 correct sorted present noClique absent
                      · exact localCovered472 h F r129695 l129694 correct sorted present noClique absent
                    · exact localCovered473 h F r129694 l129693 correct sorted present noClique absent
                  · exact localCovered474 h F r129693 l4 correct sorted present noClique absent
        · rcases regionSplit r4 l1 22 with l131868|r131868
          · exact localCovered475 h F r4 l131868 correct sorted present noClique absent
          · rcases regionSplit r131868 l1 23 with l131870|r131870
            · rcases regionSplit r131868 l131870 15 with l131871|r131871
              · rcases regionSplit r131868 l131871 16 with l131872|r131872
                · rcases regionSplit r131868 l131872 17 with l131873|r131873
                  · rcases regionSplit r131868 l131873 10 with l131874|r131874
                    · rcases regionSplit r131868 l131874 11 with l131875|r131875
                      · rcases regionSplit r131868 l131875 12 with l131876|r131876
                        · rcases regionSplit r131868 l131876 6 with l131877|r131877
                          · rcases regionSplit r131868 l131877 7 with l131878|r131878
                            · rcases regionSplit r131868 l131878 8 with l131879|r131879
                              · exact localCovered476 h F r131868 l131879 correct sorted present noClique absent
                              · exact localCovered477 h F r131879 l131878 correct sorted present noClique absent
                            · exact localCovered478 h F r131878 l131877 correct sorted present noClique absent
                          · exact localCovered479 h F r131877 l131876 correct sorted present noClique absent
                        · rcases regionSplit r131876 l131875 6 with l133116|r133116
                          · rcases regionSplit r131876 l133116 7 with l133117|r133117
                            · rcases regionSplit r131876 l133117 8 with l133118|r133118
                              · exact localCovered480 h F r131876 l133118 correct sorted present noClique absent
                              · exact localCovered481 h F r133118 l133117 correct sorted present noClique absent
                            · exact localCovered482 h F r133117 l133116 correct sorted present noClique absent
                          · exact localCovered483 h F r133116 l131875 correct sorted present noClique absent
                      · rcases regionSplit r131875 l131874 12 with l133963|r133963
                        · rcases regionSplit r131875 l133963 6 with l133964|r133964
                          · rcases regionSplit r131875 l133964 7 with l133965|r133965
                            · rcases regionSplit r131875 l133965 8 with l133966|r133966
                              · exact localCovered484 h F r131875 l133966 correct sorted present noClique absent
                              · exact localCovered485 h F r133966 l133965 correct sorted present noClique absent
                            · exact localCovered486 h F r133965 l133964 correct sorted present noClique absent
                          · exact localCovered487 h F r133964 l133963 correct sorted present noClique absent
                        · rcases regionSplit r133963 l131874 6 with l135283|r135283
                          · rcases regionSplit r133963 l135283 7 with l135284|r135284
                            · rcases regionSplit r133963 l135284 8 with l135285|r135285
                              · exact localCovered488 h F r133963 l135285 correct sorted present noClique absent
                              · exact localCovered489 h F r135285 l135284 correct sorted present noClique absent
                            · exact localCovered490 h F r135284 l135283 correct sorted present noClique absent
                          · exact localCovered491 h F r135283 l131874 correct sorted present noClique absent
                    · rcases regionSplit r131874 l131873 11 with l136434|r136434
                      · exact localCovered492 h F r131874 l136434 correct sorted present noClique absent
                      · rcases regionSplit r136434 l131873 12 with l136436|r136436
                        · rcases regionSplit r136434 l136436 6 with l136437|r136437
                          · rcases regionSplit r136434 l136437 7 with l136438|r136438
                            · exact localCovered493 h F r136434 l136438 correct sorted present noClique absent
                            · exact localCovered494 h F r136438 l136437 correct sorted present noClique absent
                          · exact localCovered495 h F r136437 l136436 correct sorted present noClique absent
                        · exact localCovered496 h F r136436 l131873 correct sorted present noClique absent
                  · rcases regionSplit r131873 l131872 10 with l137081|r137081
                    · rcases regionSplit r131873 l137081 11 with l137082|r137082
                      · rcases regionSplit r131873 l137082 12 with l137083|r137083
                        · rcases regionSplit r131873 l137083 6 with l137084|r137084
                          · rcases regionSplit r131873 l137084 7 with l137085|r137085
                            · rcases regionSplit r131873 l137085 8 with l137086|r137086
                              · exact localCovered497 h F r131873 l137086 correct sorted present noClique absent
                              · exact localCovered498 h F r137086 l137085 correct sorted present noClique absent
                            · exact localCovered499 h F r137085 l137084 correct sorted present noClique absent
                          · exact localCovered500 h F r137084 l137083 correct sorted present noClique absent
                        · rcases regionSplit r137083 l137082 6 with l138109|r138109
                          · rcases regionSplit r137083 l138109 7 with l138110|r138110
                            · rcases regionSplit r137083 l138110 8 with l138111|r138111
                              · exact localCovered501 h F r137083 l138111 correct sorted present noClique absent
                              · exact localCovered502 h F r138111 l138110 correct sorted present noClique absent
                            · exact localCovered503 h F r138110 l138109 correct sorted present noClique absent
                          · exact localCovered504 h F r138109 l137082 correct sorted present noClique absent
                      · rcases regionSplit r137082 l137081 12 with l138736|r138736
                        · rcases regionSplit r137082 l138736 6 with l138737|r138737
                          · rcases regionSplit r137082 l138737 7 with l138738|r138738
                            · rcases regionSplit r137082 l138738 8 with l138739|r138739
                              · exact localCovered505 h F r137082 l138739 correct sorted present noClique absent
                              · exact localCovered506 h F r138739 l138738 correct sorted present noClique absent
                            · exact localCovered507 h F r138738 l138737 correct sorted present noClique absent
                          · exact localCovered508 h F r138737 l138736 correct sorted present noClique absent
                        · rcases regionSplit r138736 l137081 6 with l139604|r139604
                          · rcases regionSplit r138736 l139604 7 with l139605|r139605
                            · rcases regionSplit r138736 l139605 8 with l139606|r139606
                              · exact localCovered509 h F r138736 l139606 correct sorted present noClique absent
                              · exact localCovered510 h F r139606 l139605 correct sorted present noClique absent
                            · exact localCovered511 h F r139605 l139604 correct sorted present noClique absent
                          · exact localCovered512 h F r139604 l137081 correct sorted present noClique absent
                    · exact localCovered513 h F r137081 l131872 correct sorted present noClique absent
                · rcases regionSplit r131872 l131871 17 with l140936|r140936
                  · rcases regionSplit r131872 l140936 10 with l140937|r140937
                    · rcases regionSplit r131872 l140937 11 with l140938|r140938
                      · rcases regionSplit r131872 l140938 12 with l140939|r140939
                        · rcases regionSplit r131872 l140939 6 with l140940|r140940
                          · rcases regionSplit r131872 l140940 7 with l140941|r140941
                            · exact localCovered514 h F r131872 l140941 correct sorted present noClique absent
                            · exact localCovered515 h F r140941 l140940 correct sorted present noClique absent
                          · exact localCovered516 h F r140940 l140939 correct sorted present noClique absent
                        · rcases regionSplit r140939 l140938 6 with l141927|r141927
                          · exact localCovered517 h F r140939 l141927 correct sorted present noClique absent
                          · exact localCovered518 h F r141927 l140938 correct sorted present noClique absent
                      · exact localCovered519 h F r140938 l140937 correct sorted present noClique absent
                    · exact localCovered520 h F r140937 l140936 correct sorted present noClique absent
                  · rcases regionSplit r140936 l131871 10 with l143034|r143034
                    · rcases regionSplit r140936 l143034 11 with l143035|r143035
                      · rcases regionSplit r140936 l143035 12 with l143036|r143036
                        · rcases regionSplit r140936 l143036 6 with l143037|r143037
                          · rcases regionSplit r140936 l143037 7 with l143038|r143038
                            · exact localCovered521 h F r140936 l143038 correct sorted present noClique absent
                            · exact localCovered522 h F r143038 l143037 correct sorted present noClique absent
                          · exact localCovered523 h F r143037 l143036 correct sorted present noClique absent
                        · rcases regionSplit r143036 l143035 6 with l144028|r144028
                          · exact localCovered524 h F r143036 l144028 correct sorted present noClique absent
                          · exact localCovered525 h F r144028 l143035 correct sorted present noClique absent
                      · exact localCovered526 h F r143035 l143034 correct sorted present noClique absent
                    · exact localCovered527 h F r143034 l131871 correct sorted present noClique absent
              · exact localCovered528 h F r131871 l131870 correct sorted present noClique absent
            · exact localCovered529 h F r131870 l1 correct sorted present noClique absent
    · rcases regionSplit r1 l0 30 with l145003|r145003
      · exact localCovered530 h F r1 l145003 correct sorted present noClique absent
      · rcases regionSplit r145003 l0 21 with l145005|r145005
        · rcases regionSplit r145003 l145005 22 with l145006|r145006
          · rcases regionSplit r145003 l145006 23 with l145007|r145007
            · rcases regionSplit r145003 l145007 15 with l145008|r145008
              · rcases regionSplit r145003 l145008 16 with l145009|r145009
                · rcases regionSplit r145003 l145009 17 with l145010|r145010
                  · rcases regionSplit r145003 l145010 10 with l145011|r145011
                    · rcases regionSplit r145003 l145011 11 with l145012|r145012
                      · rcases regionSplit r145003 l145012 12 with l145013|r145013
                        · rcases regionSplit r145003 l145013 6 with l145014|r145014
                          · rcases regionSplit r145003 l145014 7 with l145015|r145015
                            · rcases regionSplit r145003 l145015 8 with l145016|r145016
                              · rcases regionSplit r145003 l145016 3 with l145017|r145017
                                · rcases regionSplit r145003 l145017 4 with l145018|r145018
                                  · rcases regionSplit r145003 l145018 5 with l145019|r145019
                                    · exact localCovered531 h F r145003 l145019 correct sorted present noClique absent
                                    · rcases regionSplit r145019 l145018 13 with l145021|r145021
                                      · rcases regionSplit r145019 l145021 18 with l145022|r145022
                                        · rcases regionSplit r145019 l145022 19 with l145023|r145023
                                          · exact localCovered532 h F r145019 l145023 correct sorted present noClique absent
                                          · exact localCovered533 h F r145023 l145022 correct sorted present noClique absent
                                        · exact localCovered534 h F r145022 l145021 correct sorted present noClique absent
                                      · exact localCovered535 h F r145021 l145018 correct sorted present noClique absent
                                  · rcases regionSplit r145018 l145017 5 with l145920|r145920
                                    · exact localCovered536 h F r145018 l145920 correct sorted present noClique absent
                                    · rcases regionSplit r145920 l145017 13 with l145922|r145922
                                      · rcases regionSplit r145920 l145922 18 with l145923|r145923
                                        · exact localCovered537 h F r145920 l145923 correct sorted present noClique absent
                                        · exact localCovered538 h F r145923 l145922 correct sorted present noClique absent
                                      · exact localCovered539 h F r145922 l145017 correct sorted present noClique absent
                                · rcases regionSplit r145017 l145016 4 with l146663|r146663
                                  · rcases regionSplit r145017 l146663 5 with l146664|r146664
                                    · rcases regionSplit r145017 l146664 13 with l146665|r146665
                                      · rcases regionSplit r145017 l146665 18 with l146666|r146666
                                        · rcases regionSplit r145017 l146666 19 with l146667|r146667
                                          · rcases regionSplit r145017 l146667 24 with l146668|r146668
                                            · exact localCovered540 h F r145017 l146668 correct sorted present noClique absent
                                            · exact localCovered541 h F r146668 l146667 correct sorted present noClique absent
                                          · exact localCovered542 h F r146667 l146666 correct sorted present noClique absent
                                        · exact localCovered543 h F r146666 l146665 correct sorted present noClique absent
                                      · exact localCovered544 h F r146665 l146664 correct sorted present noClique absent
                                    · rcases regionSplit r146664 l146663 13 with l147808|r147808
                                      · rcases regionSplit r146664 l147808 18 with l147809|r147809
                                        · rcases regionSplit r146664 l147809 19 with l147810|r147810
                                          · exact localCovered545 h F r146664 l147810 correct sorted present noClique absent
                                          · exact localCovered546 h F r147810 l147809 correct sorted present noClique absent
                                        · exact localCovered547 h F r147809 l147808 correct sorted present noClique absent
                                      · exact localCovered548 h F r147808 l146663 correct sorted present noClique absent
                                  · exact localCovered549 h F r146663 l145016 correct sorted present noClique absent
                              · rcases regionSplit r145016 l145015 3 with l148640|r148640
                                · rcases regionSplit r145016 l148640 4 with l148641|r148641
                                  · exact localCovered550 h F r145016 l148641 correct sorted present noClique absent
                                  · exact localCovered551 h F r148641 l148640 correct sorted present noClique absent
                                · exact localCovered552 h F r148640 l145015 correct sorted present noClique absent
                            · exact localCovered553 h F r145015 l145014 correct sorted present noClique absent
                          · rcases regionSplit r145014 l145013 7 with l149808|r149808
                            · rcases regionSplit r145014 l149808 8 with l149809|r149809
                              · rcases regionSplit r145014 l149809 3 with l149810|r149810
                                · exact localCovered554 h F r145014 l149810 correct sorted present noClique absent
                                · rcases regionSplit r149810 l149809 4 with l149988|r149988
                                  · rcases regionSplit r149810 l149988 5 with l149989|r149989
                                    · exact localCovered555 h F r149810 l149989 correct sorted present noClique absent
                                    · exact localCovered556 h F r149989 l149988 correct sorted present noClique absent
                                  · exact localCovered557 h F r149988 l149809 correct sorted present noClique absent
                              · exact localCovered558 h F r149809 l149808 correct sorted present noClique absent
                            · exact localCovered559 h F r149808 l145013 correct sorted present noClique absent
                        · rcases regionSplit r145013 l145012 6 with l150967|r150967
                          · rcases regionSplit r145013 l150967 7 with l150968|r150968
                            · rcases regionSplit r145013 l150968 8 with l150969|r150969
                              · rcases regionSplit r145013 l150969 3 with l150970|r150970
                                · rcases regionSplit r145013 l150970 4 with l150971|r150971
                                  · rcases regionSplit r145013 l150971 5 with l150972|r150972
                                    · exact localCovered560 h F r145013 l150972 correct sorted present noClique absent
                                    · rcases regionSplit r150972 l150971 13 with l150974|r150974
                                      · exact localCovered561 h F r150972 l150974 correct sorted present noClique absent
                                      · exact localCovered562 h F r150974 l150971 correct sorted present noClique absent
                                  · rcases regionSplit r150971 l150970 5 with l151497|r151497
                                    · exact localCovered563 h F r150971 l151497 correct sorted present noClique absent
                                    · exact localCovered564 h F r151497 l150970 correct sorted present noClique absent
                                · rcases regionSplit r150970 l150969 4 with l152112|r152112
                                  · rcases regionSplit r150970 l152112 5 with l152113|r152113
                                    · exact localCovered565 h F r150970 l152113 correct sorted present noClique absent
                                    · exact localCovered566 h F r152113 l152112 correct sorted present noClique absent
                                  · exact localCovered567 h F r152112 l150969 correct sorted present noClique absent
                              · exact localCovered568 h F r150969 l150968 correct sorted present noClique absent
                            · exact localCovered569 h F r150968 l150967 correct sorted present noClique absent
                          · rcases regionSplit r150967 l145012 7 with l153835|r153835
                            · exact localCovered570 h F r150967 l153835 correct sorted present noClique absent
                            · exact localCovered571 h F r153835 l145012 correct sorted present noClique absent
                      · rcases regionSplit r145012 l145011 12 with l154482|r154482
                        · exact localCovered572 h F r145012 l154482 correct sorted present noClique absent
                        · rcases regionSplit r154482 l145011 6 with l154484|r154484
                          · rcases regionSplit r154482 l154484 7 with l154485|r154485
                            · rcases regionSplit r154482 l154485 8 with l154486|r154486
                              · rcases regionSplit r154482 l154486 3 with l154487|r154487
                                · rcases regionSplit r154482 l154487 4 with l154488|r154488
                                  · exact localCovered573 h F r154482 l154488 correct sorted present noClique absent
                                  · exact localCovered574 h F r154488 l154487 correct sorted present noClique absent
                                · rcases regionSplit r154487 l154486 4 with l155027|r155027
                                  · rcases regionSplit r154487 l155027 5 with l155028|r155028
                                    · exact localCovered575 h F r154487 l155028 correct sorted present noClique absent
                                    · exact localCovered576 h F r155028 l155027 correct sorted present noClique absent
                                  · exact localCovered577 h F r155027 l154486 correct sorted present noClique absent
                              · exact localCovered578 h F r154486 l154485 correct sorted present noClique absent
                            · exact localCovered579 h F r154485 l154484 correct sorted present noClique absent
                          · exact localCovered580 h F r154484 l145011 correct sorted present noClique absent
                    · rcases regionSplit r145011 l145010 11 with l156151|r156151
                      · rcases regionSplit r145011 l156151 12 with l156152|r156152
                        · rcases regionSplit r145011 l156152 6 with l156153|r156153
                          · rcases regionSplit r145011 l156153 7 with l156154|r156154
                            · rcases regionSplit r145011 l156154 8 with l156155|r156155
                              · rcases regionSplit r145011 l156155 3 with l156156|r156156
                                · rcases regionSplit r145011 l156156 4 with l156157|r156157
                                  · exact localCovered581 h F r145011 l156157 correct sorted present noClique absent
                                  · exact localCovered582 h F r156157 l156156 correct sorted present noClique absent
                                · rcases regionSplit r156156 l156155 4 with l156776|r156776
                                  · rcases regionSplit r156156 l156776 5 with l156777|r156777
                                    · rcases regionSplit r156156 l156777 13 with l156778|r156778
                                      · exact localCovered583 h F r156156 l156778 correct sorted present noClique absent
                                      · exact localCovered584 h F r156778 l156777 correct sorted present noClique absent
                                    · exact localCovered585 h F r156777 l156776 correct sorted present noClique absent
                                  · exact localCovered586 h F r156776 l156155 correct sorted present noClique absent
                              · exact localCovered587 h F r156155 l156154 correct sorted present noClique absent
                            · exact localCovered588 h F r156154 l156153 correct sorted present noClique absent
                          · exact localCovered589 h F r156153 l156152 correct sorted present noClique absent
                        · rcases regionSplit r156152 l156151 6 with l158470|r158470
                          · rcases regionSplit r156152 l158470 7 with l158471|r158471
                            · rcases regionSplit r156152 l158471 8 with l158472|r158472
                              · rcases regionSplit r156152 l158472 3 with l158473|r158473
                                · rcases regionSplit r156152 l158473 4 with l158474|r158474
                                  · exact localCovered590 h F r156152 l158474 correct sorted present noClique absent
                                  · rcases regionSplit r158474 l158473 5 with l158796|r158796
                                    · exact localCovered591 h F r158474 l158796 correct sorted present noClique absent
                                    · exact localCovered592 h F r158796 l158473 correct sorted present noClique absent
                                · rcases regionSplit r158473 l158472 4 with l159419|r159419
                                  · rcases regionSplit r158473 l159419 5 with l159420|r159420
                                    · exact localCovered593 h F r158473 l159420 correct sorted present noClique absent
                                    · exact localCovered594 h F r159420 l159419 correct sorted present noClique absent
                                  · exact localCovered595 h F r159419 l158472 correct sorted present noClique absent
                              · exact localCovered596 h F r158472 l158471 correct sorted present noClique absent
                            · exact localCovered597 h F r158471 l158470 correct sorted present noClique absent
                          · exact localCovered598 h F r158470 l156151 correct sorted present noClique absent
                      · exact localCovered599 h F r156151 l145010 correct sorted present noClique absent
                  · rcases regionSplit r145010 l145009 10 with l161244|r161244
                    · rcases regionSplit r145010 l161244 11 with l161245|r161245
                      · rcases regionSplit r145010 l161245 12 with l161246|r161246
                        · rcases regionSplit r145010 l161246 6 with l161247|r161247
                          · rcases regionSplit r145010 l161247 7 with l161248|r161248
                            · rcases regionSplit r145010 l161248 8 with l161249|r161249
                              · rcases regionSplit r145010 l161249 3 with l161250|r161250
                                · rcases regionSplit r145010 l161250 4 with l161251|r161251
                                  · exact localCovered600 h F r145010 l161251 correct sorted present noClique absent
                                  · exact localCovered601 h F r161251 l161250 correct sorted present noClique absent
                                · rcases regionSplit r161250 l161249 4 with l162078|r162078
                                  · exact localCovered602 h F r161250 l162078 correct sorted present noClique absent
                                  · exact localCovered603 h F r162078 l161249 correct sorted present noClique absent
                              · exact localCovered604 h F r161249 l161248 correct sorted present noClique absent
                            · rcases regionSplit r161248 l161247 8 with l163102|r163102
                              · exact localCovered605 h F r161248 l163102 correct sorted present noClique absent
                              · exact localCovered606 h F r163102 l161247 correct sorted present noClique absent
                          · rcases regionSplit r161247 l161246 7 with l163713|r163713
                            · rcases regionSplit r161247 l163713 8 with l163714|r163714
                              · exact localCovered607 h F r161247 l163714 correct sorted present noClique absent
                              · exact localCovered608 h F r163714 l163713 correct sorted present noClique absent
                            · exact localCovered609 h F r163713 l161246 correct sorted present noClique absent
                        · rcases regionSplit r161246 l161245 6 with l164568|r164568
                          · rcases regionSplit r161246 l164568 7 with l164569|r164569
                            · rcases regionSplit r161246 l164569 8 with l164570|r164570
                              · exact localCovered610 h F r161246 l164570 correct sorted present noClique absent
                              · exact localCovered611 h F r164570 l164569 correct sorted present noClique absent
                            · exact localCovered612 h F r164569 l164568 correct sorted present noClique absent
                          · exact localCovered613 h F r164568 l161245 correct sorted present noClique absent
                      · rcases regionSplit r161245 l161244 12 with l165543|r165543
                        · rcases regionSplit r161245 l165543 6 with l165544|r165544
                          · rcases regionSplit r161245 l165544 7 with l165545|r165545
                            · exact localCovered614 h F r161245 l165545 correct sorted present noClique absent
                            · exact localCovered615 h F r165545 l165544 correct sorted present noClique absent
                          · exact localCovered616 h F r165544 l165543 correct sorted present noClique absent
                        · exact localCovered617 h F r165543 l161244 correct sorted present noClique absent
                    · rcases regionSplit r161244 l145009 11 with l166824|r166824
                      · rcases regionSplit r161244 l166824 12 with l166825|r166825
                        · rcases regionSplit r161244 l166825 6 with l166826|r166826
                          · rcases regionSplit r161244 l166826 7 with l166827|r166827
                            · exact localCovered618 h F r161244 l166827 correct sorted present noClique absent
                            · exact localCovered619 h F r166827 l166826 correct sorted present noClique absent
                          · exact localCovered620 h F r166826 l166825 correct sorted present noClique absent
                        · exact localCovered621 h F r166825 l166824 correct sorted present noClique absent
                      · exact localCovered622 h F r166824 l145009 correct sorted present noClique absent
                · rcases regionSplit r145009 l145008 17 with l168577|r168577
                  · exact localCovered623 h F r145009 l168577 correct sorted present noClique absent
                  · rcases regionSplit r168577 l145008 10 with l168579|r168579
                    · rcases regionSplit r168577 l168579 11 with l168580|r168580
                      · rcases regionSplit r168577 l168580 12 with l168581|r168581
                        · rcases regionSplit r168577 l168581 6 with l168582|r168582
                          · rcases regionSplit r168577 l168582 7 with l168583|r168583
                            · rcases regionSplit r168577 l168583 8 with l168584|r168584
                              · rcases regionSplit r168577 l168584 3 with l168585|r168585
                                · exact localCovered624 h F r168577 l168585 correct sorted present noClique absent
                                · exact localCovered625 h F r168585 l168584 correct sorted present noClique absent
                              · exact localCovered626 h F r168584 l168583 correct sorted present noClique absent
                            · exact localCovered627 h F r168583 l168582 correct sorted present noClique absent
                          · exact localCovered628 h F r168582 l168581 correct sorted present noClique absent
                        · rcases regionSplit r168581 l168580 6 with l170337|r170337
                          · exact localCovered629 h F r168581 l170337 correct sorted present noClique absent
                          · exact localCovered630 h F r170337 l168580 correct sorted present noClique absent
                      · exact localCovered631 h F r168580 l168579 correct sorted present noClique absent
                    · rcases regionSplit r168579 l145008 11 with l170931|r170931
                      · rcases regionSplit r168579 l170931 12 with l170932|r170932
                        · exact localCovered632 h F r168579 l170932 correct sorted present noClique absent
                        · exact localCovered633 h F r170932 l170931 correct sorted present noClique absent
                      · exact localCovered634 h F r170931 l145008 correct sorted present noClique absent
              · rcases regionSplit r145008 l145007 16 with l171684|r171684
                · rcases regionSplit r145008 l171684 17 with l171685|r171685
                  · rcases regionSplit r145008 l171685 10 with l171686|r171686
                    · rcases regionSplit r145008 l171686 11 with l171687|r171687
                      · rcases regionSplit r145008 l171687 12 with l171688|r171688
                        · rcases regionSplit r145008 l171688 6 with l171689|r171689
                          · rcases regionSplit r145008 l171689 7 with l171690|r171690
                            · rcases regionSplit r145008 l171690 8 with l171691|r171691
                              · rcases regionSplit r145008 l171691 3 with l171692|r171692
                                · exact localCovered635 h F r145008 l171692 correct sorted present noClique absent
                                · rcases regionSplit r171692 l171691 4 with l172108|r172108
                                  · rcases regionSplit r171692 l172108 5 with l172109|r172109
                                    · exact localCovered636 h F r171692 l172109 correct sorted present noClique absent
                                    · exact localCovered637 h F r172109 l172108 correct sorted present noClique absent
                                  · exact localCovered638 h F r172108 l171691 correct sorted present noClique absent
                              · exact localCovered639 h F r171691 l171690 correct sorted present noClique absent
                            · exact localCovered640 h F r171690 l171689 correct sorted present noClique absent
                          · rcases regionSplit r171689 l171688 7 with l173243|r173243
                            · rcases regionSplit r171689 l173243 8 with l173244|r173244
                              · exact localCovered641 h F r171689 l173244 correct sorted present noClique absent
                              · exact localCovered642 h F r173244 l173243 correct sorted present noClique absent
                            · exact localCovered643 h F r173243 l171688 correct sorted present noClique absent
                        · rcases regionSplit r171688 l171687 6 with l173826|r173826
                          · exact localCovered644 h F r171688 l173826 correct sorted present noClique absent
                          · exact localCovered645 h F r173826 l171687 correct sorted present noClique absent
                      · exact localCovered646 h F r171687 l171686 correct sorted present noClique absent
                    · rcases regionSplit r171686 l171685 11 with l174892|r174892
                      · rcases regionSplit r171686 l174892 12 with l174893|r174893
                        · rcases regionSplit r171686 l174893 6 with l174894|r174894
                          · rcases regionSplit r171686 l174894 7 with l174895|r174895
                            · exact localCovered647 h F r171686 l174895 correct sorted present noClique absent
                            · exact localCovered648 h F r174895 l174894 correct sorted present noClique absent
                          · exact localCovered649 h F r174894 l174893 correct sorted present noClique absent
                        · exact localCovered650 h F r174893 l174892 correct sorted present noClique absent
                      · exact localCovered651 h F r174892 l171685 correct sorted present noClique absent
                  · rcases regionSplit r171685 l171684 10 with l176065|r176065
                    · rcases regionSplit r171685 l176065 11 with l176066|r176066
                      · rcases regionSplit r171685 l176066 12 with l176067|r176067
                        · rcases regionSplit r171685 l176067 6 with l176068|r176068
                          · rcases regionSplit r171685 l176068 7 with l176069|r176069
                            · rcases regionSplit r171685 l176069 8 with l176070|r176070
                              · rcases regionSplit r171685 l176070 3 with l176071|r176071
                                · rcases regionSplit r171685 l176071 4 with l176072|r176072
                                  · exact localCovered652 h F r171685 l176072 correct sorted present noClique absent
                                  · exact localCovered653 h F r176072 l176071 correct sorted present noClique absent
                                · rcases regionSplit r176071 l176070 4 with l176717|r176717
                                  · exact localCovered654 h F r176071 l176717 correct sorted present noClique absent
                                  · exact localCovered655 h F r176717 l176070 correct sorted present noClique absent
                              · exact localCovered656 h F r176070 l176069 correct sorted present noClique absent
                            · rcases regionSplit r176069 l176068 8 with l177645|r177645
                              · exact localCovered657 h F r176069 l177645 correct sorted present noClique absent
                              · exact localCovered658 h F r177645 l176068 correct sorted present noClique absent
                          · rcases regionSplit r176068 l176067 7 with l178192|r178192
                            · rcases regionSplit r176068 l178192 8 with l178193|r178193
                              · exact localCovered659 h F r176068 l178193 correct sorted present noClique absent
                              · exact localCovered660 h F r178193 l178192 correct sorted present noClique absent
                            · exact localCovered661 h F r178192 l176067 correct sorted present noClique absent
                        · rcases regionSplit r176067 l176066 6 with l178965|r178965
                          · exact localCovered662 h F r176067 l178965 correct sorted present noClique absent
                          · exact localCovered663 h F r178965 l176066 correct sorted present noClique absent
                      · rcases regionSplit r176066 l176065 12 with l179510|r179510
                        · rcases regionSplit r176066 l179510 6 with l179511|r179511
                          · exact localCovered664 h F r176066 l179511 correct sorted present noClique absent
                          · exact localCovered665 h F r179511 l179510 correct sorted present noClique absent
                        · exact localCovered666 h F r179510 l176065 correct sorted present noClique absent
                    · rcases regionSplit r176065 l171684 11 with l180287|r180287
                      · rcases regionSplit r176065 l180287 12 with l180288|r180288
                        · rcases regionSplit r176065 l180288 6 with l180289|r180289
                          · exact localCovered667 h F r176065 l180289 correct sorted present noClique absent
                          · exact localCovered668 h F r180289 l180288 correct sorted present noClique absent
                        · exact localCovered669 h F r180288 l180287 correct sorted present noClique absent
                      · exact localCovered670 h F r180287 l171684 correct sorted present noClique absent
                · exact localCovered671 h F r171684 l145007 correct sorted present noClique absent
            · rcases regionSplit r145007 l145006 15 with l181087|r181087
              · rcases regionSplit r145007 l181087 16 with l181088|r181088
                · rcases regionSplit r145007 l181088 17 with l181089|r181089
                  · rcases regionSplit r145007 l181089 10 with l181090|r181090
                    · rcases regionSplit r145007 l181090 11 with l181091|r181091
                      · rcases regionSplit r145007 l181091 12 with l181092|r181092
                        · rcases regionSplit r145007 l181092 6 with l181093|r181093
                          · rcases regionSplit r145007 l181093 7 with l181094|r181094
                            · rcases regionSplit r145007 l181094 8 with l181095|r181095
                              · rcases regionSplit r145007 l181095 3 with l181096|r181096
                                · rcases regionSplit r145007 l181096 4 with l181097|r181097
                                  · exact localCovered672 h F r145007 l181097 correct sorted present noClique absent
                                  · exact localCovered673 h F r181097 l181096 correct sorted present noClique absent
                                · exact localCovered674 h F r181096 l181095 correct sorted present noClique absent
                              · exact localCovered675 h F r181095 l181094 correct sorted present noClique absent
                            · rcases regionSplit r181094 l181093 8 with l182744|r182744
                              · exact localCovered676 h F r181094 l182744 correct sorted present noClique absent
                              · exact localCovered677 h F r182744 l181093 correct sorted present noClique absent
                          · rcases regionSplit r181093 l181092 7 with l183391|r183391
                            · rcases regionSplit r181093 l183391 8 with l183392|r183392
                              · exact localCovered678 h F r181093 l183392 correct sorted present noClique absent
                              · exact localCovered679 h F r183392 l183391 correct sorted present noClique absent
                            · exact localCovered680 h F r183391 l181092 correct sorted present noClique absent
                        · rcases regionSplit r181092 l181091 6 with l184182|r184182
                          · rcases regionSplit r181092 l184182 7 with l184183|r184183
                            · rcases regionSplit r181092 l184183 8 with l184184|r184184
                              · rcases regionSplit r181092 l184184 3 with l184185|r184185
                                · exact localCovered681 h F r181092 l184185 correct sorted present noClique absent
                                · exact localCovered682 h F r184185 l184184 correct sorted present noClique absent
                              · exact localCovered683 h F r184184 l184183 correct sorted present noClique absent
                            · exact localCovered684 h F r184183 l184182 correct sorted present noClique absent
                          · rcases regionSplit r184182 l181091 7 with l185366|r185366
                            · exact localCovered685 h F r184182 l185366 correct sorted present noClique absent
                            · exact localCovered686 h F r185366 l181091 correct sorted present noClique absent
                      · rcases regionSplit r181091 l181090 12 with l185901|r185901
                        · rcases regionSplit r181091 l185901 6 with l185902|r185902
                          · rcases regionSplit r181091 l185902 7 with l185903|r185903
                            · rcases regionSplit r181091 l185903 8 with l185904|r185904
                              · rcases regionSplit r181091 l185904 3 with l185905|r185905
                                · exact localCovered687 h F r181091 l185905 correct sorted present noClique absent
                                · exact localCovered688 h F r185905 l185904 correct sorted present noClique absent
                              · exact localCovered689 h F r185904 l185903 correct sorted present noClique absent
                            · exact localCovered690 h F r185903 l185902 correct sorted present noClique absent
                          · exact localCovered691 h F r185902 l185901 correct sorted present noClique absent
                        · rcases regionSplit r185901 l181090 6 with l187371|r187371
                          · rcases regionSplit r185901 l187371 7 with l187372|r187372
                            · rcases regionSplit r185901 l187372 8 with l187373|r187373
                              · exact localCovered692 h F r185901 l187373 correct sorted present noClique absent
                              · exact localCovered693 h F r187373 l187372 correct sorted present noClique absent
                            · exact localCovered694 h F r187372 l187371 correct sorted present noClique absent
                          · exact localCovered695 h F r187371 l181090 correct sorted present noClique absent
                    · rcases regionSplit r181090 l181089 11 with l188652|r188652
                      · rcases regionSplit r181090 l188652 12 with l188653|r188653
                        · rcases regionSplit r181090 l188653 6 with l188654|r188654
                          · rcases regionSplit r181090 l188654 7 with l188655|r188655
                            · rcases regionSplit r181090 l188655 8 with l188656|r188656
                              · exact localCovered696 h F r181090 l188656 correct sorted present noClique absent
                              · exact localCovered697 h F r188656 l188655 correct sorted present noClique absent
                            · exact localCovered698 h F r188655 l188654 correct sorted present noClique absent
                          · exact localCovered699 h F r188654 l188653 correct sorted present noClique absent
                        · rcases regionSplit r188653 l188652 6 with l190043|r190043
                          · rcases regionSplit r188653 l190043 7 with l190044|r190044
                            · rcases regionSplit r188653 l190044 8 with l190045|r190045
                              · exact localCovered700 h F r188653 l190045 correct sorted present noClique absent
                              · exact localCovered701 h F r190045 l190044 correct sorted present noClique absent
                            · exact localCovered702 h F r190044 l190043 correct sorted present noClique absent
                          · exact localCovered703 h F r190043 l188652 correct sorted present noClique absent
                      · rcases regionSplit r188652 l181089 12 with l191272|r191272
                        · rcases regionSplit r188652 l191272 6 with l191273|r191273
                          · rcases regionSplit r188652 l191273 7 with l191274|r191274
                            · rcases regionSplit r188652 l191274 8 with l191275|r191275
                              · exact localCovered704 h F r188652 l191275 correct sorted present noClique absent
                              · exact localCovered705 h F r191275 l191274 correct sorted present noClique absent
                            · exact localCovered706 h F r191274 l191273 correct sorted present noClique absent
                          · exact localCovered707 h F r191273 l191272 correct sorted present noClique absent
                        · exact localCovered708 h F r191272 l181089 correct sorted present noClique absent
                  · rcases regionSplit r181089 l181088 10 with l192509|r192509
                    · rcases regionSplit r181089 l192509 11 with l192510|r192510
                      · rcases regionSplit r181089 l192510 12 with l192511|r192511
                        · rcases regionSplit r181089 l192511 6 with l192512|r192512
                          · rcases regionSplit r181089 l192512 7 with l192513|r192513
                            · rcases regionSplit r181089 l192513 8 with l192514|r192514
                              · exact localCovered709 h F r181089 l192514 correct sorted present noClique absent
                              · exact localCovered710 h F r192514 l192513 correct sorted present noClique absent
                            · exact localCovered711 h F r192513 l192512 correct sorted present noClique absent
                          · rcases regionSplit r192512 l192511 7 with l193608|r193608
                            · exact localCovered712 h F r192512 l193608 correct sorted present noClique absent
                            · exact localCovered713 h F r193608 l192511 correct sorted present noClique absent
                        · rcases regionSplit r192511 l192510 6 with l194151|r194151
                          · exact localCovered714 h F r192511 l194151 correct sorted present noClique absent
                          · exact localCovered715 h F r194151 l192510 correct sorted present noClique absent
                      · rcases regionSplit r192510 l192509 12 with l194776|r194776
                        · rcases regionSplit r192510 l194776 6 with l194777|r194777
                          · exact localCovered716 h F r192510 l194777 correct sorted present noClique absent
                          · exact localCovered717 h F r194777 l194776 correct sorted present noClique absent
                        · exact localCovered718 h F r194776 l192509 correct sorted present noClique absent
                    · rcases regionSplit r192509 l181088 11 with l195679|r195679
                      · rcases regionSplit r192509 l195679 12 with l195680|r195680
                        · exact localCovered719 h F r192509 l195680 correct sorted present noClique absent
                        · exact localCovered720 h F r195680 l195679 correct sorted present noClique absent
                      · exact localCovered721 h F r195679 l181088 correct sorted present noClique absent
                · rcases regionSplit r181088 l181087 17 with l196638|r196638
                  · rcases regionSplit r181088 l196638 10 with l196639|r196639
                    · rcases regionSplit r181088 l196639 11 with l196640|r196640
                      · rcases regionSplit r181088 l196640 12 with l196641|r196641
                        · rcases regionSplit r181088 l196641 6 with l196642|r196642
                          · rcases regionSplit r181088 l196642 7 with l196643|r196643
                            · rcases regionSplit r181088 l196643 8 with l196644|r196644
                              · exact localCovered722 h F r181088 l196644 correct sorted present noClique absent
                              · exact localCovered723 h F r196644 l196643 correct sorted present noClique absent
                            · exact localCovered724 h F r196643 l196642 correct sorted present noClique absent
                          · exact localCovered725 h F r196642 l196641 correct sorted present noClique absent
                        · rcases regionSplit r196641 l196640 6 with l198031|r198031
                          · exact localCovered726 h F r196641 l198031 correct sorted present noClique absent
                          · exact localCovered727 h F r198031 l196640 correct sorted present noClique absent
                      · rcases regionSplit r196640 l196639 12 with l198602|r198602
                        · exact localCovered728 h F r196640 l198602 correct sorted present noClique absent
                        · exact localCovered729 h F r198602 l196639 correct sorted present noClique absent
                    · rcases regionSplit r196639 l196638 11 with l199239|r199239
                      · exact localCovered730 h F r196639 l199239 correct sorted present noClique absent
                      · exact localCovered731 h F r199239 l196638 correct sorted present noClique absent
                  · rcases regionSplit r196638 l181087 10 with l199806|r199806
                    · rcases regionSplit r196638 l199806 11 with l199807|r199807
                      · rcases regionSplit r196638 l199807 12 with l199808|r199808
                        · rcases regionSplit r196638 l199808 6 with l199809|r199809
                          · rcases regionSplit r196638 l199809 7 with l199810|r199810
                            · rcases regionSplit r196638 l199810 8 with l199811|r199811
                              · exact localCovered732 h F r196638 l199811 correct sorted present noClique absent
                              · exact localCovered733 h F r199811 l199810 correct sorted present noClique absent
                            · exact localCovered734 h F r199810 l199809 correct sorted present noClique absent
                          · exact localCovered735 h F r199809 l199808 correct sorted present noClique absent
                        · exact localCovered736 h F r199808 l199807 correct sorted present noClique absent
                      · exact localCovered737 h F r199807 l199806 correct sorted present noClique absent
                    · exact localCovered738 h F r199806 l181087 correct sorted present noClique absent
              · rcases regionSplit r181087 l145006 16 with l202519|r202519
                · rcases regionSplit r181087 l202519 17 with l202520|r202520
                  · rcases regionSplit r181087 l202520 10 with l202521|r202521
                    · rcases regionSplit r181087 l202521 11 with l202522|r202522
                      · rcases regionSplit r181087 l202522 12 with l202523|r202523
                        · rcases regionSplit r181087 l202523 6 with l202524|r202524
                          · rcases regionSplit r181087 l202524 7 with l202525|r202525
                            · rcases regionSplit r181087 l202525 8 with l202526|r202526
                              · exact localCovered739 h F r181087 l202526 correct sorted present noClique absent
                              · exact localCovered740 h F r202526 l202525 correct sorted present noClique absent
                            · exact localCovered741 h F r202525 l202524 correct sorted present noClique absent
                          · exact localCovered742 h F r202524 l202523 correct sorted present noClique absent
                        · exact localCovered743 h F r202523 l202522 correct sorted present noClique absent
                      · exact localCovered744 h F r202522 l202521 correct sorted present noClique absent
                    · exact localCovered745 h F r202521 l202520 correct sorted present noClique absent
                  · rcases regionSplit r202520 l202519 10 with l205048|r205048
                    · rcases regionSplit r202520 l205048 11 with l205049|r205049
                      · rcases regionSplit r202520 l205049 12 with l205050|r205050
                        · rcases regionSplit r202520 l205050 6 with l205051|r205051
                          · rcases regionSplit r202520 l205051 7 with l205052|r205052
                            · rcases regionSplit r202520 l205052 8 with l205053|r205053
                              · exact localCovered746 h F r202520 l205053 correct sorted present noClique absent
                              · exact localCovered747 h F r205053 l205052 correct sorted present noClique absent
                            · exact localCovered748 h F r205052 l205051 correct sorted present noClique absent
                          · exact localCovered749 h F r205051 l205050 correct sorted present noClique absent
                        · exact localCovered750 h F r205050 l205049 correct sorted present noClique absent
                      · exact localCovered751 h F r205049 l205048 correct sorted present noClique absent
                    · exact localCovered752 h F r205048 l202519 correct sorted present noClique absent
                · rcases regionSplit r202519 l145006 17 with l207499|r207499
                  · rcases regionSplit r202519 l207499 10 with l207500|r207500
                    · rcases regionSplit r202519 l207500 11 with l207501|r207501
                      · rcases regionSplit r202519 l207501 12 with l207502|r207502
                        · rcases regionSplit r202519 l207502 6 with l207503|r207503
                          · rcases regionSplit r202519 l207503 7 with l207504|r207504
                            · rcases regionSplit r202519 l207504 8 with l207505|r207505
                              · exact localCovered753 h F r202519 l207505 correct sorted present noClique absent
                              · exact localCovered754 h F r207505 l207504 correct sorted present noClique absent
                            · exact localCovered755 h F r207504 l207503 correct sorted present noClique absent
                          · exact localCovered756 h F r207503 l207502 correct sorted present noClique absent
                        · exact localCovered757 h F r207502 l207501 correct sorted present noClique absent
                      · exact localCovered758 h F r207501 l207500 correct sorted present noClique absent
                    · exact localCovered759 h F r207500 l207499 correct sorted present noClique absent
                  · exact localCovered760 h F r207499 l145006 correct sorted present noClique absent
          · exact localCovered761 h F r145006 l145005 correct sorted present noClique absent
        · rcases regionSplit r145005 l0 22 with l209937|r209937
          · rcases regionSplit r145005 l209937 23 with l209938|r209938
            · rcases regionSplit r145005 l209938 15 with l209939|r209939
              · rcases regionSplit r145005 l209939 16 with l209940|r209940
                · rcases regionSplit r145005 l209940 17 with l209941|r209941
                  · rcases regionSplit r145005 l209941 10 with l209942|r209942
                    · rcases regionSplit r145005 l209942 11 with l209943|r209943
                      · rcases regionSplit r145005 l209943 12 with l209944|r209944
                        · rcases regionSplit r145005 l209944 6 with l209945|r209945
                          · rcases regionSplit r145005 l209945 7 with l209946|r209946
                            · rcases regionSplit r145005 l209946 8 with l209947|r209947
                              · rcases regionSplit r145005 l209947 3 with l209948|r209948
                                · exact localCovered762 h F r145005 l209948 correct sorted present noClique absent
                                · rcases regionSplit r209948 l209947 4 with l210250|r210250
                                  · rcases regionSplit r209948 l210250 5 with l210251|r210251
                                    · exact localCovered763 h F r209948 l210251 correct sorted present noClique absent
                                    · exact localCovered764 h F r210251 l210250 correct sorted present noClique absent
                                  · exact localCovered765 h F r210250 l209947 correct sorted present noClique absent
                              · exact localCovered766 h F r209947 l209946 correct sorted present noClique absent
                            · exact localCovered767 h F r209946 l209945 correct sorted present noClique absent
                          · rcases regionSplit r209945 l209944 7 with l211299|r211299
                            · rcases regionSplit r209945 l211299 8 with l211300|r211300
                              · exact localCovered768 h F r209945 l211300 correct sorted present noClique absent
                              · exact localCovered769 h F r211300 l211299 correct sorted present noClique absent
                            · exact localCovered770 h F r211299 l209944 correct sorted present noClique absent
                        · rcases regionSplit r209944 l209943 6 with l211838|r211838
                          · rcases regionSplit r209944 l211838 7 with l211839|r211839
                            · rcases regionSplit r209944 l211839 8 with l211840|r211840
                              · exact localCovered771 h F r209944 l211840 correct sorted present noClique absent
                              · exact localCovered772 h F r211840 l211839 correct sorted present noClique absent
                            · exact localCovered773 h F r211839 l211838 correct sorted present noClique absent
                          · exact localCovered774 h F r211838 l209943 correct sorted present noClique absent
                      · rcases regionSplit r209943 l209942 12 with l213241|r213241
                        · exact localCovered775 h F r209943 l213241 correct sorted present noClique absent
                        · rcases regionSplit r213241 l209942 6 with l213243|r213243
                          · exact localCovered776 h F r213241 l213243 correct sorted present noClique absent
                          · exact localCovered777 h F r213243 l209942 correct sorted present noClique absent
                    · rcases regionSplit r209942 l209941 11 with l214020|r214020
                      · rcases regionSplit r209942 l214020 12 with l214021|r214021
                        · rcases regionSplit r209942 l214021 6 with l214022|r214022
                          · rcases regionSplit r209942 l214022 7 with l214023|r214023
                            · rcases regionSplit r209942 l214023 8 with l214024|r214024
                              · exact localCovered778 h F r209942 l214024 correct sorted present noClique absent
                              · exact localCovered779 h F r214024 l214023 correct sorted present noClique absent
                            · exact localCovered780 h F r214023 l214022 correct sorted present noClique absent
                          · exact localCovered781 h F r214022 l214021 correct sorted present noClique absent
                        · rcases regionSplit r214021 l214020 6 with l215113|r215113
                          · rcases regionSplit r214021 l215113 7 with l215114|r215114
                            · rcases regionSplit r214021 l215114 8 with l215115|r215115
                              · exact localCovered782 h F r214021 l215115 correct sorted present noClique absent
                              · exact localCovered783 h F r215115 l215114 correct sorted present noClique absent
                            · exact localCovered784 h F r215114 l215113 correct sorted present noClique absent
                          · exact localCovered785 h F r215113 l214020 correct sorted present noClique absent
                      · exact localCovered786 h F r214020 l209941 correct sorted present noClique absent
                  · rcases regionSplit r209941 l209940 10 with l216349|r216349
                    · rcases regionSplit r209941 l216349 11 with l216350|r216350
                      · rcases regionSplit r209941 l216350 12 with l216351|r216351
                        · rcases regionSplit r209941 l216351 6 with l216352|r216352
                          · rcases regionSplit r209941 l216352 7 with l216353|r216353
                            · rcases regionSplit r209941 l216353 8 with l216354|r216354
                              · exact localCovered787 h F r209941 l216354 correct sorted present noClique absent
                              · exact localCovered788 h F r216354 l216353 correct sorted present noClique absent
                            · exact localCovered789 h F r216353 l216352 correct sorted present noClique absent
                          · exact localCovered790 h F r216352 l216351 correct sorted present noClique absent
                        · exact localCovered791 h F r216351 l216350 correct sorted present noClique absent
                      · exact localCovered792 h F r216350 l216349 correct sorted present noClique absent
                    · rcases regionSplit r216349 l209940 11 with l218093|r218093
                      · rcases regionSplit r216349 l218093 12 with l218094|r218094
                        · exact localCovered793 h F r216349 l218094 correct sorted present noClique absent
                        · exact localCovered794 h F r218094 l218093 correct sorted present noClique absent
                      · exact localCovered795 h F r218093 l209940 correct sorted present noClique absent
                · rcases regionSplit r209940 l209939 17 with l218762|r218762
                  · exact localCovered796 h F r209940 l218762 correct sorted present noClique absent
                  · rcases regionSplit r218762 l209939 10 with l218764|r218764
                    · rcases regionSplit r218762 l218764 11 with l218765|r218765
                      · rcases regionSplit r218762 l218765 12 with l218766|r218766
                        · rcases regionSplit r218762 l218766 6 with l218767|r218767
                          · rcases regionSplit r218762 l218767 7 with l218768|r218768
                            · exact localCovered797 h F r218762 l218768 correct sorted present noClique absent
                            · exact localCovered798 h F r218768 l218767 correct sorted present noClique absent
                          · exact localCovered799 h F r218767 l218766 correct sorted present noClique absent
                        · exact localCovered800 h F r218766 l218765 correct sorted present noClique absent
                      · exact localCovered801 h F r218765 l218764 correct sorted present noClique absent
                    · exact localCovered802 h F r218764 l209939 correct sorted present noClique absent
              · rcases regionSplit r209939 l209938 16 with l220213|r220213
                · rcases regionSplit r209939 l220213 17 with l220214|r220214
                  · rcases regionSplit r209939 l220214 10 with l220215|r220215
                    · rcases regionSplit r209939 l220215 11 with l220216|r220216
                      · rcases regionSplit r209939 l220216 12 with l220217|r220217
                        · rcases regionSplit r209939 l220217 6 with l220218|r220218
                          · rcases regionSplit r209939 l220218 7 with l220219|r220219
                            · rcases regionSplit r209939 l220219 8 with l220220|r220220
                              · exact localCovered803 h F r209939 l220220 correct sorted present noClique absent
                              · exact localCovered804 h F r220220 l220219 correct sorted present noClique absent
                            · exact localCovered805 h F r220219 l220218 correct sorted present noClique absent
                          · exact localCovered806 h F r220218 l220217 correct sorted present noClique absent
                        · exact localCovered807 h F r220217 l220216 correct sorted present noClique absent
                      · exact localCovered808 h F r220216 l220215 correct sorted present noClique absent
                    · rcases regionSplit r220215 l220214 11 with l221973|r221973
                      · rcases regionSplit r220215 l221973 12 with l221974|r221974
                        · exact localCovered809 h F r220215 l221974 correct sorted present noClique absent
                        · exact localCovered810 h F r221974 l221973 correct sorted present noClique absent
                      · exact localCovered811 h F r221973 l220214 correct sorted present noClique absent
                  · rcases regionSplit r220214 l220213 10 with l222666|r222666
                    · rcases regionSplit r220214 l222666 11 with l222667|r222667
                      · rcases regionSplit r220214 l222667 12 with l222668|r222668
                        · rcases regionSplit r220214 l222668 6 with l222669|r222669
                          · rcases regionSplit r220214 l222669 7 with l222670|r222670
                            · rcases regionSplit r220214 l222670 8 with l222671|r222671
                              · exact localCovered812 h F r220214 l222671 correct sorted present noClique absent
                              · exact localCovered813 h F r222671 l222670 correct sorted present noClique absent
                            · exact localCovered814 h F r222670 l222669 correct sorted present noClique absent
                          · exact localCovered815 h F r222669 l222668 correct sorted present noClique absent
                        · exact localCovered816 h F r222668 l222667 correct sorted present noClique absent
                      · exact localCovered817 h F r222667 l222666 correct sorted present noClique absent
                    · rcases regionSplit r222666 l220213 11 with l224474|r224474
                      · exact localCovered818 h F r222666 l224474 correct sorted present noClique absent
                      · exact localCovered819 h F r224474 l220213 correct sorted present noClique absent
                · exact localCovered820 h F r220213 l209938 correct sorted present noClique absent
            · rcases regionSplit r209938 l209937 15 with l225026|r225026
              · rcases regionSplit r209938 l225026 16 with l225027|r225027
                · rcases regionSplit r209938 l225027 17 with l225028|r225028
                  · rcases regionSplit r209938 l225028 10 with l225029|r225029
                    · rcases regionSplit r209938 l225029 11 with l225030|r225030
                      · rcases regionSplit r209938 l225030 12 with l225031|r225031
                        · rcases regionSplit r209938 l225031 6 with l225032|r225032
                          · rcases regionSplit r209938 l225032 7 with l225033|r225033
                            · rcases regionSplit r209938 l225033 8 with l225034|r225034
                              · rcases regionSplit r209938 l225034 3 with l225035|r225035
                                · exact localCovered821 h F r209938 l225035 correct sorted present noClique absent
                                · exact localCovered822 h F r225035 l225034 correct sorted present noClique absent
                              · exact localCovered823 h F r225034 l225033 correct sorted present noClique absent
                            · exact localCovered824 h F r225033 l225032 correct sorted present noClique absent
                          · rcases regionSplit r225032 l225031 7 with l226672|r226672
                            · exact localCovered825 h F r225032 l226672 correct sorted present noClique absent
                            · exact localCovered826 h F r226672 l225031 correct sorted present noClique absent
                        · rcases regionSplit r225031 l225030 6 with l227347|r227347
                          · rcases regionSplit r225031 l227347 7 with l227348|r227348
                            · rcases regionSplit r225031 l227348 8 with l227349|r227349
                              · exact localCovered827 h F r225031 l227349 correct sorted present noClique absent
                              · exact localCovered828 h F r227349 l227348 correct sorted present noClique absent
                            · exact localCovered829 h F r227348 l227347 correct sorted present noClique absent
                          · exact localCovered830 h F r227347 l225030 correct sorted present noClique absent
                      · rcases regionSplit r225030 l225029 12 with l228634|r228634
                        · rcases regionSplit r225030 l228634 6 with l228635|r228635
                          · rcases regionSplit r225030 l228635 7 with l228636|r228636
                            · rcases regionSplit r225030 l228636 8 with l228637|r228637
                              · exact localCovered831 h F r225030 l228637 correct sorted present noClique absent
                              · exact localCovered832 h F r228637 l228636 correct sorted present noClique absent
                            · exact localCovered833 h F r228636 l228635 correct sorted present noClique absent
                          · exact localCovered834 h F r228635 l228634 correct sorted present noClique absent
                        · rcases regionSplit r228634 l225029 6 with l229922|r229922
                          · rcases regionSplit r228634 l229922 7 with l229923|r229923
                            · rcases regionSplit r228634 l229923 8 with l229924|r229924
                              · exact localCovered835 h F r228634 l229924 correct sorted present noClique absent
                              · exact localCovered836 h F r229924 l229923 correct sorted present noClique absent
                            · exact localCovered837 h F r229923 l229922 correct sorted present noClique absent
                          · exact localCovered838 h F r229922 l225029 correct sorted present noClique absent
                    · rcases regionSplit r225029 l225028 11 with l231019|r231019
                      · rcases regionSplit r225029 l231019 12 with l231020|r231020
                        · rcases regionSplit r225029 l231020 6 with l231021|r231021
                          · rcases regionSplit r225029 l231021 7 with l231022|r231022
                            · rcases regionSplit r225029 l231022 8 with l231023|r231023
                              · exact localCovered839 h F r225029 l231023 correct sorted present noClique absent
                              · exact localCovered840 h F r231023 l231022 correct sorted present noClique absent
                            · exact localCovered841 h F r231022 l231021 correct sorted present noClique absent
                          · exact localCovered842 h F r231021 l231020 correct sorted present noClique absent
                        · rcases regionSplit r231020 l231019 6 with l232298|r232298
                          · rcases regionSplit r231020 l232298 7 with l232299|r232299
                            · rcases regionSplit r231020 l232299 8 with l232300|r232300
                              · exact localCovered843 h F r231020 l232300 correct sorted present noClique absent
                              · exact localCovered844 h F r232300 l232299 correct sorted present noClique absent
                            · exact localCovered845 h F r232299 l232298 correct sorted present noClique absent
                          · exact localCovered846 h F r232298 l231019 correct sorted present noClique absent
                      · rcases regionSplit r231019 l225028 12 with l233395|r233395
                        · rcases regionSplit r231019 l233395 6 with l233396|r233396
                          · rcases regionSplit r231019 l233396 7 with l233397|r233397
                            · rcases regionSplit r231019 l233397 8 with l233398|r233398
                              · exact localCovered847 h F r231019 l233398 correct sorted present noClique absent
                              · exact localCovered848 h F r233398 l233397 correct sorted present noClique absent
                            · exact localCovered849 h F r233397 l233396 correct sorted present noClique absent
                          · exact localCovered850 h F r233396 l233395 correct sorted present noClique absent
                        · exact localCovered851 h F r233395 l225028 correct sorted present noClique absent
                  · rcases regionSplit r225028 l225027 10 with l234494|r234494
                    · rcases regionSplit r225028 l234494 11 with l234495|r234495
                      · rcases regionSplit r225028 l234495 12 with l234496|r234496
                        · rcases regionSplit r225028 l234496 6 with l234497|r234497
                          · rcases regionSplit r225028 l234497 7 with l234498|r234498
                            · exact localCovered852 h F r225028 l234498 correct sorted present noClique absent
                            · exact localCovered853 h F r234498 l234497 correct sorted present noClique absent
                          · exact localCovered854 h F r234497 l234496 correct sorted present noClique absent
                        · exact localCovered855 h F r234496 l234495 correct sorted present noClique absent
                      · exact localCovered856 h F r234495 l234494 correct sorted present noClique absent
                    · exact localCovered857 h F r234494 l225027 correct sorted present noClique absent
                · rcases regionSplit r225027 l225026 17 with l236271|r236271
                  · rcases regionSplit r225027 l236271 10 with l236272|r236272
                    · rcases regionSplit r225027 l236272 11 with l236273|r236273
                      · rcases regionSplit r225027 l236273 12 with l236274|r236274
                        · rcases regionSplit r225027 l236274 6 with l236275|r236275
                          · rcases regionSplit r225027 l236275 7 with l236276|r236276
                            · exact localCovered858 h F r225027 l236276 correct sorted present noClique absent
                            · exact localCovered859 h F r236276 l236275 correct sorted present noClique absent
                          · exact localCovered860 h F r236275 l236274 correct sorted present noClique absent
                        · exact localCovered861 h F r236274 l236273 correct sorted present noClique absent
                      · exact localCovered862 h F r236273 l236272 correct sorted present noClique absent
                    · exact localCovered863 h F r236272 l236271 correct sorted present noClique absent
                  · rcases regionSplit r236271 l225026 10 with l238109|r238109
                    · rcases regionSplit r236271 l238109 11 with l238110|r238110
                      · rcases regionSplit r236271 l238110 12 with l238111|r238111
                        · rcases regionSplit r236271 l238111 6 with l238112|r238112
                          · rcases regionSplit r236271 l238112 7 with l238113|r238113
                            · exact localCovered864 h F r236271 l238113 correct sorted present noClique absent
                            · exact localCovered865 h F r238113 l238112 correct sorted present noClique absent
                          · exact localCovered866 h F r238112 l238111 correct sorted present noClique absent
                        · exact localCovered867 h F r238111 l238110 correct sorted present noClique absent
                      · exact localCovered868 h F r238110 l238109 correct sorted present noClique absent
                    · exact localCovered869 h F r238109 l225026 correct sorted present noClique absent
              · rcases regionSplit r225026 l209937 16 with l239808|r239808
                · rcases regionSplit r225026 l239808 17 with l239809|r239809
                  · rcases regionSplit r225026 l239809 10 with l239810|r239810
                    · rcases regionSplit r225026 l239810 11 with l239811|r239811
                      · rcases regionSplit r225026 l239811 12 with l239812|r239812
                        · rcases regionSplit r225026 l239812 6 with l239813|r239813
                          · rcases regionSplit r225026 l239813 7 with l239814|r239814
                            · exact localCovered870 h F r225026 l239814 correct sorted present noClique absent
                            · exact localCovered871 h F r239814 l239813 correct sorted present noClique absent
                          · exact localCovered872 h F r239813 l239812 correct sorted present noClique absent
                        · exact localCovered873 h F r239812 l239811 correct sorted present noClique absent
                      · exact localCovered874 h F r239811 l239810 correct sorted present noClique absent
                    · exact localCovered875 h F r239810 l239809 correct sorted present noClique absent
                  · exact localCovered876 h F r239809 l239808 correct sorted present noClique absent
                · rcases regionSplit r239808 l209937 17 with l241648|r241648
                  · rcases regionSplit r239808 l241648 10 with l241649|r241649
                    · rcases regionSplit r239808 l241649 11 with l241650|r241650
                      · rcases regionSplit r239808 l241650 12 with l241651|r241651
                        · rcases regionSplit r239808 l241651 6 with l241652|r241652
                          · rcases regionSplit r239808 l241652 7 with l241653|r241653
                            · exact localCovered877 h F r239808 l241653 correct sorted present noClique absent
                            · exact localCovered878 h F r241653 l241652 correct sorted present noClique absent
                          · exact localCovered879 h F r241652 l241651 correct sorted present noClique absent
                        · exact localCovered880 h F r241651 l241650 correct sorted present noClique absent
                      · exact localCovered881 h F r241650 l241649 correct sorted present noClique absent
                    · exact localCovered882 h F r241649 l241648 correct sorted present noClique absent
                  · exact localCovered883 h F r241648 l209937 correct sorted present noClique absent
          · exact localCovered884 h F r209937 l0 correct sorted present noClique absent
  · exact localCovered885 h F r0 upper correct sorted present noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end
