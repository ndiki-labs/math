module
import all RamseyC11.TriangleSevenEarLifts
import Lean
import all RamseyC11.SevenEdgeEars.Part04
import all RamseyC11.SevenEdgeEars.Part05
import all RamseyC11.SevenEdgeEars.Part06
import all RamseyC11.SevenEdgeEars.Part01
import all RamseyC11.SevenEdgeEars.Part02
import all RamseyC11.SevenEdgeEars.Part03

import all RamseyC11.SevenEdgeEars.Part07Segment005


section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def group58_sharedEarTable : Array Nat := #[
  15446009154, 15443060034, 15476483394, 15441831234, 15439587234, 15443056194, 15446009153, 15443060033, 15476483393,
  15441831233, 15443056193, 15693355074, 15693355073, 9757566817, 9757555297, 15389468513, 15389456993, 15695701314,
  15439587233, 15194350914, 15194350913, 10899383617, 14049323154, 14049507474, 14049376914, 14049388434, 14051604114,
  14051419794, 15693334674, 14103831954, 14100882834, 11151041857, 11148092737, 11181516097, 11146863937, 11144619937,
  11148088897, 14300981394, 14301165714, 14623982994, 14671168914, 14584096914, 14052534114, 14052522594, 15389468514,
  15389456994, 14052534113, 14052522593, 11094501217, 11094489697, 14938359954, 14049323393, 9754356097
]

private def localKeys192 : List Nat := [4433623665167, 4433623665199, 4433640442383, 4433640442415, 4433690774031, 4433690774063, 4433707551247, 4433707551279]

private def localRows192 : List SemanticReceipt := [(ofCompact SevenBitmap.row62 SevenBitmap.bank62 SevenBitmap.checked62), (ofCompact SevenBitmap.row65 SevenBitmap.bank65 SevenBitmap.checked65), (ofCompact SevenBitmap.row281 SevenBitmap.bank281 SevenBitmap.checked281), (ofCompact SevenBitmap.row284 SevenBitmap.bank284 SevenBitmap.checked284), (ofCompact SevenBitmap.row358 SevenBitmap.bank358 SevenBitmap.checked358), (ofCompact SevenBitmap.row361 SevenBitmap.bank361 SevenBitmap.checked361), (ofCompact SevenBitmap.row398 SevenBitmap.bank398 SevenBitmap.checked398), (ofCompact SevenBitmap.row401 SevenBitmap.bank401 SevenBitmap.checked401)]

private theorem alignedRows192 :
    localRows192.map SemanticReceipt.core = localKeys192.map (fun c => c % 2^36) := by rfl

private def localPlan192 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[11]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch1[6]'(by decide), batch1[50]'(by decide),
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[14]'(by decide), batch6[5]'(by decide), batch6[26]'(by decide),
  batch8[7]'(by decide), batch8[36]'(by decide), batch12[37]'(by decide), batch13[15]'(by decide), batch14[28]'(by decide), batch14[55]'(by decide),
  batch14[61]'(by decide), batch15[2]'(by decide), batch16[11]'(by decide), batch16[44]'(by decide), batch16[50]'(by decide), batch16[52]'(by decide),
  batch16[57]'(by decide), batch17[47]'(by decide), batch17[52]'(by decide), batch17[55]'(by decide), batch17[62]'(by decide), batch18[1]'(by decide),
  batch18[47]'(by decide), batch23[55]'(by decide), batch25[32]'(by decide), batch26[47]'(by decide), batch34[27]'(by decide), batch37[54]'(by decide),
  batch37[56]'(by decide), batch38[10]'(by decide), batch43[59]'(by decide), batch47[13]'(by decide), batch52[43]'(by decide), batch52[61]'(by decide),
  batch53[53]'(by decide), batch55[42]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys192.contains
  exactCore := true

private def localIndex192 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615284751, 3, [1, 3, 4, 9], 27⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4435762760207, 3, [1, 4, 7], 25⟩, ⟨4502334753295, 3, [3, 4, 8], 21⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨4433632061967, 3, [1, 4, 6, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433715939855, 3, [4, 5, 6, 8], 27⟩, ⟨4437910249999, 3, [1, 7], 25⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4442205219343, 3, [1, 3, 4, 6], 31⟩, ⟨4442213599759, 3, [4, 7, 8, 9], 21⟩,
  ⟨4442221988367, 3, [4, 6, 7, 8], 39⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450795153935, 3, [4, 6, 7], 23⟩, ⟨4450803534351, 3, [3, 7, 8], 23⟩, ⟨4450811922951, 3, [3, 4], 25⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334759439, 3, [3, 4, 7, 8], 23⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩,
  ⟨22025801320975, 3, [6, 7, 9], 19⟩, ⟨4433623935503, 3, [4, 6, 7, 8], 41⟩, ⟨4433648839183, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205473319, 3, [4, 7, 8], 26⟩,
  ⟨4442205473295, 3, [4, 7, 8], 30⟩, ⟨4442213597743, 3, [4, 6, 7, 8], 27⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩, ⟨4450795153935, 3, [3, 4, 7], 28⟩, ⟨4450803534351, 3, [5, 6, 7, 8], 31⟩,
  ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570063, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound192 : checkSeedIndex localPlan192 localIndex192 = true :=
  index_of_summary_map localPlan192 (by decide +kernel)

private def localTags192 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 393182464187712897596118119906303727065849144652117442597, 392707990671928658964693205231887139464473346083769487368, 4214425582865943753947872057650424778259874019039772703,
  3448164749817490510136383952120549348835003352953520175, 3256601254607680139049469579518456478105246117244502053, 3065036388862362878263602602672708422757655564475629604, 395192356292349291322685907558528196231383836593014046753,
  2975246203869599746315396759925677149761873834497475638, 4501769958324537076477600872235381652551101162167795744, 395581419810985295956600383003871903435423440216094281758, 392414692047788846272123596505689116787986962592257151009,
  3448164658739854662753715037587166028293970337721552934, 2298771080232750486731248305395286361859583473794879489, 393665801846449175065936189894988821904788452401535909913, 395581419810940695146757670525462937169827725843101585442,
  3065036388862362857052744223633632371294678074171985952, 395192356292349291322685907558528196231383836593014046753, 2975246203869606211680367227790370268443026322022138934, 4501769958324537076477600872235381652551101162167795744,
  395581419811409010795921621794862404526467382459256672286, 395581419811007597042065703414775033576435545780153942042, 3831295851576018959288342646390428755272122105245274151, 394719377915488196104012157381444293266711702462802886697,
  3735513418747962489246745536482261420731701646561775638, 392899593537051049165038166872556747197534673577326477352, 2969248110027757063384220664284766820023132858759909401, 2496309194736701336211886303475618637050677552771825696,
  393474266210758904807044449100347136780655274547254132767, 3448164658739854662753715032651046163324459491780595723, 392318911076484728218476199821453729402256202094517751808, 1404366606640555140242507672378900081020953
]

private theorem localCoverage192 :
    indexedCliqueCoverage localPlan192 localIndex192 4433623665167 35183560256047 localTags192 = true := by decide +kernel

theorem localCovered192 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623665167 x) (upper : packedSubset x 35183560256047)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan192 localIndex192 localIndexSound192
    localCoverage192 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows192 kept (equal rfl ▸ correct) noClique absent

private def localKeys193 : List Nat := [4433623665183, 4433640442399, 4433690774047, 4433707551263]

private def localRows193 : List SemanticReceipt := [(ofCompact SevenBitmap.row64 SevenBitmap.bank64 SevenBitmap.checked64), (ofCompact SevenBitmap.row283 SevenBitmap.bank283 SevenBitmap.checked283), (ofCompact SevenBitmap.row360 SevenBitmap.bank360 SevenBitmap.checked360), (ofCompact SevenBitmap.row400 SevenBitmap.bank400 SevenBitmap.checked400)]

private theorem alignedRows193 :
    localRows193.map SemanticReceipt.core = localKeys193.map (fun c => c % 2^36) := by rfl

private def localPlan193 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[11]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide),
  batch0[48]'(by decide), batch0[62]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[14]'(by decide),
  batch2[31]'(by decide), batch6[5]'(by decide), batch6[26]'(by decide), batch11[3]'(by decide), batch11[34]'(by decide), batch13[15]'(by decide),
  batch14[28]'(by decide), batch14[50]'(by decide), batch16[44]'(by decide), batch16[47]'(by decide), batch16[57]'(by decide), batch23[55]'(by decide),
  batch25[31]'(by decide), batch26[47]'(by decide), batch47[13]'(by decide), batch52[61]'(by decide), batch53[51]'(by decide), batch55[41]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys193.contains
  exactCore := true

private def localIndex193 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615284751, 3, [1, 3, 4, 9], 27⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩,
  ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩, ⟨4433632061967, 3, [1, 4, 6, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩,
  ⟨4442205219343, 3, [1, 3, 4, 6], 31⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4450803534351, 3, [3, 7, 8], 23⟩, ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩, ⟨4433623935503, 3, [4, 6, 7, 8], 41⟩,
  ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩, ⟨4450803534351, 3, [5, 6, 7, 8], 31⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound193 : checkSeedIndex localPlan193 localIndex193 = true :=
  index_of_summary_map localPlan193 (by decide +kernel)

private def localTags193 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 393374026130321127578330308707805173373058553270562586661, 3256601254607680160265193196617835055270715967882203138, 103349243627519899867950360833871244391536725799934951460,
  3065036388863753612317976477193046961573355950643613707, 2490341883373073638197519507617270729129766051417030689, 4214425582865943753947872057650424778259874019039772703, 393953149144598823429915471870633424816868622150948093999,
  4118641688536249953008549040915959535464155373025300496, 394144695010510646338612245012198344487677057857554939948, 3256601254607680139049144342970379948130515056573026321, 3160818821779622329057782324944861146866353985321959460,
  1730051193346277964384081991972897485323232723987595298, 394336245261171301063803905835386564894394052770734276627, 394048933038727811183494590621676254614410184363108012050, 4996353879500899970621593554961
]

private theorem localCoverage193 :
    indexedCliqueCoverage localPlan193 localIndex193 4433623665183 35183560256063 localTags193 = true := by decide +kernel

theorem localCovered193 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623665183 x) (upper : packedSubset x 35183560256063)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan193 localIndex193 localIndexSound193
    localCoverage193 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows193 kept (equal rfl ▸ correct) noClique absent

private def localKeys194 : List Nat := [4433623665431]

private def localRows194 : List SemanticReceipt := [(ofCompact SevenBitmap.row68 SevenBitmap.bank68 SevenBitmap.checked68)]

private theorem alignedRows194 :
    localRows194.map SemanticReceipt.core = localKeys194.map (fun c => c % 2^36) := by rfl

private def localPlan194 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide),
  batch0[62]'(by decide), batch1[48]'(by decide), batch1[62]'(by decide), batch2[13]'(by decide), batch2[29]'(by decide), batch3[58]'(by decide),
  batch3[63]'(by decide), batch4[12]'(by decide), batch4[21]'(by decide), batch5[36]'(by decide), batch5[48]'(by decide), batch6[0]'(by decide),
  batch6[1]'(by decide), batch6[25]'(by decide), batch6[26]'(by decide), batch7[14]'(by decide), batch7[39]'(by decide), batch8[7]'(by decide),
  batch11[33]'(by decide), batch11[34]'(by decide), batch12[55]'(by decide), batch13[14]'(by decide), batch13[15]'(by decide), batch14[50]'(by decide),
  batch14[51]'(by decide), batch14[54]'(by decide), batch15[2]'(by decide), batch16[2]'(by decide), batch16[3]'(by decide), batch16[25]'(by decide),
  batch16[56]'(by decide), batch17[47]'(by decide), batch17[55]'(by decide), batch23[0]'(by decide), batch23[10]'(by decide), batch23[11]'(by decide),
  batch24[0]'(by decide), batch24[14]'(by decide), batch24[39]'(by decide), batch24[40]'(by decide), batch24[41]'(by decide), batch25[23]'(by decide),
  batch26[47]'(by decide), batch27[33]'(by decide), batch27[34]'(by decide), batch34[27]'(by decide), batch37[54]'(by decide), batch37[56]'(by decide),
  batch38[10]'(by decide), batch38[12]'(by decide), batch41[24]'(by decide), batch43[59]'(by decide), batch46[59]'(by decide), batch46[60]'(by decide),
  batch46[61]'(by decide), batch47[13]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys194.contains
  exactCore := true

private def localIndex194 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩,
  ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433623665423, 3, [3, 4, 8, 9], 27⟩, ⟨4433623925527, 3, [4, 7, 8, 9], 21⟩, ⟨4433632054031, 3, [3, 4, 6, 8], 27⟩,
  ⟨4433632054039, 3, [3, 4, 6, 8], 27⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433649091351, 3, [0, 5, 8, 9], 23⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435771147031, 3, [0, 7, 8], 26⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450795146007, 3, [0, 3, 7, 8], 23⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩,
  ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4433623665463, 3, [3, 4, 8, 9], 28⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433623673623, 3, [0, 3, 4, 8], 31⟩,
  ⟨4433624189719, 3, [3, 5, 6, 7, 8], 31⟩, ⟨4433624451607, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4433632054047, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054063, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054071, 3, [3, 4, 6, 8], 31⟩, ⟨4433648831255, 3, [0, 3, 8, 9], 23⟩,
  ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4433690774287, 3, [3, 4, 6, 8], 27⟩, ⟨4433690774295, 3, [0, 3, 8, 9], 27⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205473319, 3, [4, 7, 8], 26⟩, ⟨4442205473295, 3, [4, 7, 8], 30⟩,
  ⟨4442213597743, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597967, 3, [4, 6, 7, 8], 27⟩, ⟨4450803532599, 3, [1, 3, 7, 8], 27⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4433690774303, 3, [3, 4, 6, 8], 31⟩, ⟨4433690774319, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433690774327, 3, [3, 4, 6, 8], 31⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩
]

private theorem localIndexSound194 : checkSeedIndex localPlan194 localIndex194 = true :=
  index_of_summary_map localPlan194 (by decide +kernel)

private def localTags194 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393276736866266930249737973774590309751860412690284544033, 2975231589120839803406849021468998588156498090071753776, 2969248201373004235317620167355508362251035868842229792,
  3065036480185308943479605577359853298636282909738205216, 394042953944743164263871366345101313863161428522687397921, 3160818821779622307883271846162133883878322133657583647, 2496300425526174387092867940582561560703393371049426978,
  392899567229664772787522966307404289269472856434454560799, 2969248110027757063383897408405769542170868651951525907, 2496379346614590596127627227434870245985395458307063840, 398071739680109448089398551226261415683837205226706698271,
  393372501760830026808597563397658060027748674543622623278, 3448164658739854662753715037579912307358682098262282240, 396245906054070319090097604927045601107822111982568345611, 3065036388862362857052744223633632370134420636574683150,
  2969248201908230286843585840074866692243499513188319265, 2400599837391929588837694636056471157889062493688496160, 2969248110027757063384220822759226049441222150132400154, 2496325271633829068283237819281923196988816993202274336,
  394527881740921952133819014215748998695979740094886051871, 3160818821779622307883271846162057882137283735331278868, 3065036388863768244636292883829308889408373184004358178, 392708034517825214695594426754492117441618999425510801441,
  395485670992381298950980639642088107284579834381876068371, 395868745095934173492671159431566915599548234894585630772, 1819864762097626386021462113942632915285286454516781089, 395102541261092761827839375698321646334039575016808972312,
  392995311662958249803137413432913115795272970496024055835, 3065036388862362857052744228568543696681986487798665245, 2969248200949289395954842446939484681182198416491544609, 394240473059369013804934939943774726475204055480838193184,
  270854000644
]

private theorem localCoverage194 :
    indexedCliqueCoverage localPlan194 localIndex194 4433623665415 35183560256319 localTags194 = true := by decide +kernel

theorem localCovered194 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623665415 x) (upper : packedSubset x 35183560256319)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan194 localIndex194 localIndexSound194
    localCoverage194 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows194 kept (equal rfl ▸ correct) noClique absent

private def localKeys195 : List Nat := [4433623665303, 4433623665559, 4433690774167]

private def localRows195 : List SemanticReceipt := [(ofCompact SevenBitmap.row67 SevenBitmap.bank67 SevenBitmap.checked67), (ofCompact SevenBitmap.row69 SevenBitmap.bank69 SevenBitmap.checked69), (ofCompact SevenBitmap.row363 SevenBitmap.bank363 SevenBitmap.checked363)]

private theorem alignedRows195 :
    localRows195.map SemanticReceipt.core = localKeys195.map (fun c => c % 2^36) := by rfl

private def localPlan195 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide),
  batch0[27]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[36]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide),
  batch1[49]'(by decide), batch1[62]'(by decide), batch2[12]'(by decide), batch2[28]'(by decide), batch3[55]'(by decide), batch4[12]'(by decide),
  batch5[47]'(by decide), batch5[52]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[63]'(by decide),
  batch7[19]'(by decide), batch7[51]'(by decide), batch8[12]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch10[57]'(by decide),
  batch11[34]'(by decide), batch12[60]'(by decide), batch13[12]'(by decide), batch13[14]'(by decide), batch13[16]'(by decide), batch14[21]'(by decide),
  batch14[51]'(by decide), batch14[53]'(by decide), batch15[59]'(by decide), batch16[55]'(by decide), batch22[63]'(by decide), batch24[0]'(by decide),
  batch25[22]'(by decide), batch26[27]'(by decide), batch27[34]'(by decide), batch27[47]'(by decide), batch41[26]'(by decide), batch46[23]'(by decide),
  batch46[57]'(by decide), batch46[58]'(by decide), batch53[51]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys195.contains
  exactCore := true

private def localIndex195 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩,
  ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433624189463, 3, [3, 5, 6, 7, 8], 23⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682385551, 3, [3, 4, 6, 8], 27⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762760343, 3, [0, 6, 7], 26⟩,
  ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437910768151, 3, [3, 5, 6, 7], 35⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4433623665335, 3, [3, 4, 8, 9], 28⟩, ⟨4433624189719, 3, [3, 5, 6, 7, 8], 31⟩,
  ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433657219735, 3, [3, 5, 6, 8], 23⟩, ⟨4433690774295, 3, [0, 3, 8, 9], 27⟩, ⟨4433715939991, 3, [3, 5, 6, 8], 27⟩, ⟨4450803534487, 2, [3, 5, 6, 7, 8], 23⟩, ⟨4433657219991, 3, [3, 5, 6, 8], 31⟩,
  ⟨4433690774159, 3, [3, 4, 6, 8], 35⟩, ⟨4433690774199, 3, [3, 4, 6, 8], 31⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound195 : checkSeedIndex localPlan195 localIndex195 = true :=
  index_of_summary_map localPlan195 (by decide +kernel)

private def localTags195 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 395102542723419537300922349612662463326556320817453469711, 4214425582865943753947872057650424778259874019039772703,
  395581451964489625399343769461297425390265642158069317679, 2975240358286771046788854705343809717377163203893137438, 396730797221652831439259800349982011085351860527314112557, 2298771080231360412487997016128661276611025916896677897,
  395581450502965687323382190899112348696281366557219225625, 1819864762097626364566575057190807368465278384538193947, 395677193474647416397950601575188726862163641258032562200, 2298771080231360433226029639131307012816111773466234912,
  395389887098231397102821909936566500158651511205883674649, 2298771080231360411963573924201816415448529400667049992, 395389887098231393019433506885304938598156222024665137177, 478972085685111491739883613380192912434424811581607944,
  3543948553069548463693038366298161444731910337900707853, 397113913822531944835166724541100497653144736475050868774, 3448164658739854662754039714622536981110293684286197761, 7471070772641438776490221288502186342238809552104460332,
  3256601254607680139049144342970379946981235082668605444, 392803758489405828565901991346037288753405510920649768996, 3448164658739854662753715032651046163324459491512881156, 392707976056577766991505470842632726185736247677817720835,
  3448164658739854662753715032651046163324459491512877061, 392707976056577766991505470842632726185736247677816934403, 78
]

private theorem localCoverage195 :
    indexedCliqueCoverage localPlan195 localIndex195 4433623665287 35183560256447 localTags195 = true := by decide +kernel

theorem localCovered195 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623665287 x) (upper : packedSubset x 35183560256447)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan195 localIndex195 localIndexSound195
    localCoverage195 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows195 kept (equal rfl ▸ correct) noClique absent

private def localKeys196 : List Nat := []

private def localRows196 : List SemanticReceipt := []

private theorem alignedRows196 :
    localRows196.map SemanticReceipt.core = localKeys196.map (fun c => c % 2^36) := by rfl

private def localPlan196 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[4]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide),
  batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide),
  batch1[62]'(by decide), batch2[12]'(by decide), batch2[13]'(by decide), batch2[15]'(by decide), batch2[28]'(by decide), batch2[29]'(by decide),
  batch2[42]'(by decide), batch2[43]'(by decide), batch2[44]'(by decide), batch2[47]'(by decide), batch2[55]'(by decide), batch3[55]'(by decide),
  batch3[56]'(by decide), batch3[59]'(by decide), batch4[12]'(by decide), batch5[35]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide),
  batch5[62]'(by decide), batch6[62]'(by decide), batch7[50]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch13[12]'(by decide),
  batch13[14]'(by decide), batch13[15]'(by decide), batch13[16]'(by decide), batch14[21]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide),
  batch14[53]'(by decide), batch14[54]'(by decide), batch15[59]'(by decide), batch15[60]'(by decide), batch16[1]'(by decide), batch17[47]'(by decide),
  batch19[24]'(by decide), batch19[25]'(by decide), batch23[9]'(by decide), batch23[63]'(by decide), batch25[21]'(by decide), batch26[26]'(by decide),
  batch27[32]'(by decide), batch34[26]'(by decide), batch37[17]'(by decide), batch38[11]'(by decide), batch43[59]'(by decide), batch46[54]'(by decide),
  batch46[55]'(by decide), batch46[56]'(by decide), batch46[57]'(by decide), batch46[62]'(by decide), batch53[51]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys196.contains
  exactCore := true

private def localIndex196 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615274583, 3, [3, 4, 5, 9], 15⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩,
  ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩,
  ⟨4433615276639, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276655, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276663, 3, [3, 4, 8, 9], 24⟩, ⟨4433615276879, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433623665231, 3, [3, 4, 8, 9], 27⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433682383447, 3, [3, 4, 5, 6], 23⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩,
  ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450795145807, 3, [3, 4, 7, 8], 33⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩,
  ⟨4433615284847, 3, [1, 3, 4, 8], 35⟩, ⟨4433615285071, 3, [1, 3, 4, 8], 35⟩, ⟨4433623673423, 3, [3, 4, 6, 8], 35⟩, ⟨4433624189527, 3, [3, 5, 7, 8], 39⟩, ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩, ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩,
  ⟨4433690774095, 3, [3, 4, 6, 8], 27⟩, ⟨4435762760263, 3, [3, 6, 7], 28⟩, ⟨4442205211215, 3, [3, 4, 6, 7], 33⟩, ⟨4442213597783, 2, [3, 4, 6, 7, 8], 24⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4433690774111, 3, [3, 4, 6, 8], 39⟩,
  ⟨4433690774127, 3, [3, 4, 6, 8], 39⟩, ⟨4433690774135, 3, [3, 4, 6, 8], 39⟩, ⟨4433690774159, 3, [3, 4, 6, 8], 35⟩, ⟨4433690774351, 3, [3, 4, 6, 8], 35⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound196 : checkSeedIndex localPlan196 localIndex196 = true :=
  index_of_summary_map localPlan196 (by decide +kernel)

private def localTags196 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 392606264221064651294141446751056908501634070297446449183, 2975246204382530157018523122722987506917913854026515504, 394623662712248378078599839164719054016019817327082143776,
  3448164658739854662753715032651046163324459491512881174, 394432061309029023634647319480560611055034940292614590484, 3256601254607680139049144342970379946981235082668605444, 394719379377502746831609140538303929329164608113141809188,
  3448164658739854662753715032651046163324459491512881202, 396922368024014016541783798371381974540198606836700483603, 3448164658739854662753715032651046163324459491512877061, 394432061308605309475766199248385875980679780265313177618,
  2969248110027757063383897408405693854028420031537414207, 392606265682610890455728985498051182403996783855165046816, 395581450503077206361873986204699189854698293818716852241, 397401286034696068822647891096136357320021772086972252191,
  3065036388862362857052744223633632371292144893873557533, 395102569030984223058738134088473744790898736538425884705, 2969248110027757063383897408405693854016615752280838195, 395294147049976666355724791064694094944232722978132000800,
  2490341791983227017628437837893519006531080301402591262, 397975971862520776123685170468485407912280372154040582175, 1245159935487556992208201850742354537107986919079088159, 3639730985919905678927973802494165374348972149657763858,
  392420719371417089498832467647630689270011131416965283879, 395383902158216505935192893875754348193776112405072318476, 1724076574831280979824679310290691021105206445181046784, 396539207601545128966069050280321241556481012404474871827,
  1245159934552325636899250219623063097309693766860673065, 393378441303528741428741763716132495891298427213897203730, 1724076574452162186138591414398700402989968642477068298, 393282670653366313858813173117895422928042034200997003283,
  103768290201903282858757699131679198400585517961255
]

private theorem localCoverage196 :
    indexedCliqueCoverage localPlan196 localIndex196 4433623665223 35183560256511 localTags196 = true := by decide +kernel

theorem localCovered196 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623665223 x) (upper : packedSubset x 35183560256511)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan196 localIndex196 localIndexSound196
    localCoverage196 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows196 kept (equal rfl ▸ correct) noClique absent

private def localKeys197 : List Nat := [4433623669271, 4433623669303, 4433640446487, 4433640446519, 4433690778135, 4433690778167, 4433707555351, 4433707555383]

private def localRows197 : List SemanticReceipt := [(ofCompact SevenBitmap.row80 SevenBitmap.bank80 SevenBitmap.checked80), (ofCompact SevenBitmap.row83 SevenBitmap.bank83 SevenBitmap.checked83), (ofCompact SevenBitmap.row296 SevenBitmap.bank296 SevenBitmap.checked296), (ofCompact SevenBitmap.row299 SevenBitmap.bank299 SevenBitmap.checked299), (ofCompact SevenBitmap.row371 SevenBitmap.bank371 SevenBitmap.checked371), (ofCompact SevenBitmap.row374 SevenBitmap.bank374 SevenBitmap.checked374), (ofCompact SevenBitmap.row410 SevenBitmap.bank410 SevenBitmap.checked410), (ofCompact SevenBitmap.row413 SevenBitmap.bank413 SevenBitmap.checked413)]

private theorem alignedRows197 :
    localRows197.map SemanticReceipt.core = localKeys197.map (fun c => c % 2^36) := by rfl

private def localPlan197 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[49]'(by decide), batch0[62]'(by decide),
  batch1[38]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch1[58]'(by decide), batch2[10]'(by decide),
  batch2[15]'(by decide), batch2[27]'(by decide), batch2[31]'(by decide), batch3[1]'(by decide), batch4[12]'(by decide), batch4[22]'(by decide),
  batch4[35]'(by decide), batch6[26]'(by decide), batch7[1]'(by decide), batch7[55]'(by decide), batch11[3]'(by decide), batch11[34]'(by decide),
  batch13[16]'(by decide), batch13[21]'(by decide), batch13[29]'(by decide), batch14[51]'(by decide), batch14[62]'(by decide), batch16[46]'(by decide),
  batch16[47]'(by decide), batch16[54]'(by decide), batch17[0]'(by decide), batch17[44]'(by decide), batch24[2]'(by decide), batch24[44]'(by decide),
  batch25[31]'(by decide), batch26[48]'(by decide), batch26[50]'(by decide), batch37[58]'(by decide), batch38[28]'(by decide), batch47[14]'(by decide),
  batch52[62]'(by decide), batch53[2]'(by decide), batch53[51]'(by decide), batch55[41]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys197.contains
  exactCore := true

private def localIndex197 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433648830999, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4442213597719, 3, [4, 7, 8, 9], 19⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩,
  ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩, ⟨4433615288855, 3, [0, 3, 4, 9], 16⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615809047, 2, [3, 4, 5, 6, 7], 29⟩,
  ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩, ⟨4433682393623, 3, [0, 3, 4, 9], 19⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩,
  ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442221988375, 3, [4, 6, 7, 8], 31⟩, ⟨4450803536407, 2, [4, 5, 7, 8, 9], 21⟩,
  ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4450870641175, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4459393466903, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4433624193559, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4433632066071, 3, [0, 4, 6, 8], 35⟩,
  ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433665608247, 3, [3, 4, 6, 8], 33⟩, ⟨4433665612311, 3, [3, 4, 6, 8], 33⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩, ⟨4442238769687, 3, [3, 4, 6, 8], 25⟩, ⟨4433715939895, 3, [3, 4, 6, 8], 33⟩,
  ⟨4450803536439, 3, [4, 5, 7, 8], 31⟩, ⟨4450803798551, 3, [5, 6, 7, 8], 35⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound197 : checkSeedIndex localPlan197 localIndex197 = true :=
  index_of_summary_map localPlan197 (by decide +kernel)

private def localTags197 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683208010792133517981423785997768798046459984785702946, 3543948553070931052201909582319478558799485704677884977, 3065036480140706432245827607393411938174971406727970854,
  393659860751483402464327560531377887047765097470830444577, 2496325271030464875480407194822622805880074761650897968, 394623646635262033754408531205136704747683986724339318815, 392324859479739209452135979769311751701772621573678632983,
  3543948553069548463693038366298161445884567981221220360, 396539225071703961851471315701690931449093139496037711910, 3448164658739854662754039318470843911380399866516213761, 393469798332481617855933746277920784016449931224604344357,
  2298771171933426993316688330207958980692942163404460076, 394623645174540922505417516750139793574476327017000861721, 396060314436593005008351984446908210106230506388908740631, 3065036388862362857052744223633708021388746670208389144,
  102774549030752268435099018533989125537089211417034358817, 3831295851576018959288342651338637103669742888112885772, 3160818821781014764591492960906168640196630907259195398, 392324859479739223084563628071994932678887006845255548962,
  2969248110027757063384221852709622422522884518055251998, 395772967138666362416281967846771754965337684613837946912, 3256601254607680139049144342970379946981235082937831443, 102774549030707668305847002099722417868254229055026823204,
  3160818821781015104873859644210919260724465962794618891, 102683206549290496187078505582312936081763440328853159970, 2969248201328401724052688574682093898585072290197341233, 2400570606734760744065041965600286967900798402556919840,
  4118641688536249953008549040915959535464155373025296410, 394910941319441953096689211418537360259432536481094107180, 3927078284404075429324747538668223777602414632609714200, 392995311663048849664367640055808372159213299769111478315,
  3160818821779622307883271846162133404267198333270495259, 3065036388863749869243094524168015805404054647117971490, 394048930115836047074539602384776440710487126629060575265, 94
]

private theorem localCoverage197 :
    indexedCliqueCoverage localPlan197 localIndex197 4433623669255 35183560260151 localTags197 = true := by decide +kernel

theorem localCovered197 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623669255 x) (upper : packedSubset x 35183560260151)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan197 localIndex197 localIndexSound197
    localCoverage197 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows197 kept (equal rfl ▸ correct) noClique absent

private def localKeys198 : List Nat := [4433623669263, 4433623669295, 4433640446479, 4433640446511, 4433690778127, 4433690778159, 4433707555343, 4433707555375]

private def localRows198 : List SemanticReceipt := [(ofCompact SevenBitmap.row79 SevenBitmap.bank79 SevenBitmap.checked79), (ofCompact SevenBitmap.row82 SevenBitmap.bank82 SevenBitmap.checked82), (ofCompact SevenBitmap.row295 SevenBitmap.bank295 SevenBitmap.checked295), (ofCompact SevenBitmap.row298 SevenBitmap.bank298 SevenBitmap.checked298), (ofCompact SevenBitmap.row370 SevenBitmap.bank370 SevenBitmap.checked370), (ofCompact SevenBitmap.row373 SevenBitmap.bank373 SevenBitmap.checked373), (ofCompact SevenBitmap.row409 SevenBitmap.bank409 SevenBitmap.checked409), (ofCompact SevenBitmap.row412 SevenBitmap.bank412 SevenBitmap.checked412)]

private theorem alignedRows198 :
    localRows198.map SemanticReceipt.core = localKeys198.map (fun c => c % 2^36) := by rfl

private def localPlan198 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[11]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide),
  batch2[8]'(by decide), batch2[14]'(by decide), batch6[5]'(by decide), batch6[26]'(by decide), batch8[7]'(by decide), batch13[15]'(by decide),
  batch14[28]'(by decide), batch14[55]'(by decide), batch14[61]'(by decide), batch15[2]'(by decide), batch16[44]'(by decide), batch16[50]'(by decide),
  batch16[51]'(by decide), batch16[52]'(by decide), batch16[57]'(by decide), batch17[40]'(by decide), batch17[47]'(by decide), batch17[51]'(by decide),
  batch18[47]'(by decide), batch23[55]'(by decide), batch25[32]'(by decide), batch26[47]'(by decide), batch34[27]'(by decide), batch37[54]'(by decide),
  batch37[56]'(by decide), batch38[10]'(by decide), batch47[13]'(by decide), batch52[43]'(by decide), batch52[61]'(by decide), batch53[53]'(by decide),
  batch55[42]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys198.contains
  exactCore := true

private def localIndex198 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615284751, 3, [1, 3, 4, 9], 27⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩,
  ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨4433632061967, 3, [1, 4, 6, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩,
  ⟨4442205219343, 3, [1, 3, 4, 6], 31⟩, ⟨4442213599759, 3, [4, 7, 8, 9], 21⟩, ⟨4442221988367, 3, [4, 6, 7, 8], 39⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450803534351, 3, [3, 7, 8], 23⟩, ⟨4450811922951, 3, [3, 4], 25⟩,
  ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩, ⟨4459385080335, 3, [4, 5, 6, 7], 24⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩,
  ⟨22025801320975, 3, [6, 7, 9], 19⟩, ⟨4433623935503, 3, [4, 6, 7, 8], 41⟩, ⟨4433648839183, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205473319, 3, [4, 7, 8], 26⟩,
  ⟨4442205473295, 3, [4, 7, 8], 30⟩, ⟨4442213597743, 3, [4, 6, 7, 8], 27⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩, ⟨4450795153935, 3, [3, 4, 7], 28⟩, ⟨4450803534351, 3, [5, 6, 7, 8], 31⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708501570063, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound198 : checkSeedIndex localPlan198 localIndex198 = true :=
  index_of_summary_map localPlan198 (by decide +kernel)

private def localTags198 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 392990902245104659447129125002279157637649157671235223589, 394336278875732646389865601253903524571584715729198714886, 3927078284404075429324747538668223777602414632610041867,
  394240497904428525635216854758240723878952561914986364971, 394144716933100723567276231141743928720951180072248345044, 3543948553069548463693038366298161445887101273429970959, 395677189022592519227067462713560062318061340183084072998,
  3448164658739854662754039714595940188795495471582023685, 392990902245104659447129125002279157637649157671235223589, 2298771171219799403883632713665354574553086438681088035, 393378479393871952949572374937010441454143999261290397721,
  393761587202325098819748034637094300803437311371992764444, 3065036388862362857052744223633707726238026762563620875, 3160818821781016806218193201308966196357574082022211617, 394719372069503942081180038001682382673325935144261124130,
  3543948553069548463693038366298161444731910337900707853, 395677189022592519227067462713560062318061340183084072998, 3448164658739854662754039714595940502394929794953515013, 392990902245104659447129125002279157637649157671235223589,
  3160818821779622329166820162850204935663747964969685027, 2969248110029153603532443513055989611456504438200729634, 4501769958324537076477600872235381652551101162167795744, 395006728137064833628867219017120271161811898431763255320,
  4214425582865943753947872057650424778259874019039772703, 393378456009488943391682728200932390108995302719875448879, 3448164658739854662753715032651046163324477015248801820, 3256601254607680139049467678058271931608742688472829953,
  1819864853197565679567666490525216928473009334016606244, 393474264749413366205965801877011276677823817176097292312, 393378453086530270220252859328904954214229430465592037387, 76020185829838438404124
]

private theorem localCoverage198 :
    indexedCliqueCoverage localPlan198 localIndex198 4433623669263 35183560260143 localTags198 = true := by decide +kernel

theorem localCovered198 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623669263 x) (upper : packedSubset x 35183560260143)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan198 localIndex198 localIndexSound198
    localCoverage198 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows198 kept (equal rfl ▸ correct) noClique absent

private def localKeys199 : List Nat := [4433623669279, 4433640446495, 4433690778143, 4433707555359]

private def localRows199 : List SemanticReceipt := [(ofCompact SevenBitmap.row81 SevenBitmap.bank81 SevenBitmap.checked81), (ofCompact SevenBitmap.row297 SevenBitmap.bank297 SevenBitmap.checked297), (ofCompact SevenBitmap.row372 SevenBitmap.bank372 SevenBitmap.checked372), (ofCompact SevenBitmap.row411 SevenBitmap.bank411 SevenBitmap.checked411)]

private theorem alignedRows199 :
    localRows199.map SemanticReceipt.core = localKeys199.map (fun c => c % 2^36) := by rfl

private def localPlan199 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[11]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide),
  batch0[62]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[14]'(by decide), batch2[31]'(by decide),
  batch6[5]'(by decide), batch6[26]'(by decide), batch11[3]'(by decide), batch11[34]'(by decide), batch13[15]'(by decide), batch14[28]'(by decide),
  batch14[50]'(by decide), batch16[47]'(by decide), batch16[57]'(by decide), batch23[55]'(by decide), batch25[31]'(by decide), batch26[47]'(by decide),
  batch47[13]'(by decide), batch52[61]'(by decide), batch53[51]'(by decide), batch55[41]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys199.contains
  exactCore := true

private def localIndex199 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615284751, 3, [1, 3, 4, 9], 27⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩,
  ⟨4433632061967, 3, [1, 4, 6, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4442205219343, 3, [1, 3, 4, 6], 31⟩,
  ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩, ⟨4433623935503, 3, [4, 6, 7, 8], 41⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩, ⟨4450803534351, 3, [5, 6, 7, 8], 31⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound199 : checkSeedIndex localPlan199 localIndex199 = true :=
  index_of_summary_map localPlan199 (by decide +kernel)

private def localTags199 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 393278245159017009184400545097669815585707774643657900069, 3256601254607680160260000820529928879791953613087117338, 103349243627497599122751830210729708673264077438428971044,
  3065036388863753272030417180165468304666369807345127434, 2490341883328471807512898964307829561497097702612271137, 4214425582865943753947872057650424778259874019039772703, 393857366711770767300161436117681434731495056542127554607,
  4118641688536249953008549040915959535464155373025300495, 394048912577704890613769178446203550374437908761501696044, 3256601254607680139049144342970379948130233573006315536, 3160818821779622329052589948856954860706564242611044388,
  1730049731822339547995073868120159301233730477728464930, 394144683318540764211310581833851240528169062018955345939, 393953149144420418127758990604171231394493366420043206673, 4996351461630813715805967880208
]

private theorem localCoverage199 :
    indexedCliqueCoverage localPlan199 localIndex199 4433623669279 35183560260159 localTags199 = true := by decide +kernel

theorem localCovered199 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623669279 x) (upper : packedSubset x 35183560260159)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan199 localIndex199 localIndexSound199
    localCoverage199 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows199 kept (equal rfl ▸ correct) noClique absent

private def localKeys200 : List Nat := []

private def localRows200 : List SemanticReceipt := []

private theorem alignedRows200 :
    localRows200.map SemanticReceipt.core = localKeys200.map (fun c => c % 2^36) := by rfl

private def localPlan200 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[23]'(by decide), batch0[24]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch0[62]'(by decide),
  batch1[48]'(by decide), batch3[63]'(by decide), batch4[21]'(by decide), batch4[35]'(by decide), batch5[36]'(by decide), batch6[0]'(by decide),
  batch6[1]'(by decide), batch6[26]'(by decide), batch7[1]'(by decide), batch7[4]'(by decide), batch7[39]'(by decide), batch8[7]'(by decide),
  batch11[34]'(by decide), batch12[55]'(by decide), batch13[14]'(by decide), batch13[15]'(by decide), batch13[25]'(by decide), batch13[35]'(by decide),
  batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch15[2]'(by decide), batch16[2]'(by decide), batch16[25]'(by decide),
  batch16[56]'(by decide), batch17[47]'(by decide), batch17[51]'(by decide), batch17[55]'(by decide), batch23[0]'(by decide), batch23[5]'(by decide),
  batch23[10]'(by decide), batch23[11]'(by decide), batch24[0]'(by decide), batch24[2]'(by decide), batch24[39]'(by decide), batch24[40]'(by decide),
  batch24[41]'(by decide), batch26[47]'(by decide), batch27[33]'(by decide), batch34[27]'(by decide), batch37[53]'(by decide), batch37[56]'(by decide),
  batch38[10]'(by decide), batch38[12]'(by decide), batch41[24]'(by decide), batch41[31]'(by decide), batch46[59]'(by decide), batch46[60]'(by decide),
  batch46[61]'(by decide), batch47[13]'(by decide), batch47[17]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys200.contains
  exactCore := true

private def localIndex200 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433623665423, 3, [3, 4, 8, 9], 27⟩, ⟨4433632054031, 3, [3, 4, 6, 8], 27⟩,
  ⟨4433632054039, 3, [3, 4, 6, 8], 27⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩, ⟨4433648833303, 3, [4, 5, 8, 9], 27⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩,
  ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩,
  ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4433623665463, 3, [3, 4, 8, 9], 28⟩, ⟨4433623669527, 3, [3, 4, 8, 9], 24⟩,
  ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433623673623, 3, [0, 3, 4, 8], 31⟩, ⟨4433624189719, 3, [3, 5, 6, 7, 8], 31⟩, ⟨4433624193559, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4433632054047, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054063, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632054071, 3, [3, 4, 6, 8], 31⟩, ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4433690774287, 3, [3, 4, 6, 8], 27⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442205473295, 3, [4, 7, 8], 30⟩,
  ⟨4442213597743, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597967, 3, [4, 6, 7, 8], 27⟩, ⟨4450803532599, 3, [1, 3, 7, 8], 27⟩, ⟨4450803536663, 3, [5, 6, 7, 8], 25⟩, ⟨4433690774303, 3, [3, 4, 6, 8], 31⟩, ⟨4433690774319, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433690774327, 3, [3, 4, 6, 8], 31⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩, ⟨4433715942167, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound200 : checkSeedIndex localPlan200 localIndex200 = true :=
  index_of_summary_map localPlan200 (by decide +kernel)

private def localTags200 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 3160818821781013403441255772867180451456801794928279585, 3160818821779622329114897907312274843120656618182934562, 2969248110029161770257327360060525028742711743990726690,
  2394559359067368190282937749589706724413159237703831564, 394048930116304364765273137589294052861127468401077190682, 394144721317673919363091771303157140239199695642144935941, 1819864762099020862994953229869109577966302519972139026,
  394719442221404130703964369902007031019063765590712320024, 392899530691854838456276792351990042935750634537261076500, 3065036388862362857052744228610856063473884431522402329, 2969248200926986268743396982301475165551494192452206625,
  393570004798582442500222231074518568977891912560888840224, 3065036388862362857052744223633632370134420636312539145, 396635052787824142323763936715418843299473150805306114081, 396635019264541127280641001965112376808589821980987818010,
  396443492397838376837756853773362271279481255734629961783, 395389837316410308562628339578212778545948963343965556739, 392414692047788846272123596505689192199435585996800856092, 1819864762099030731157630556265393896774648820129337377,
  396922372409054139592367936487333764857750791492583620632, 395006757366873185442524677597136175085273526544819359765, 3065036388862362857052744228567334715520732348510703643, 2969248201194604398760057662073853911039333419735711777,
  393570022337204211271883658288179842942872597230180696096, 3160818821779622307883271846162057882137265992823476227, 3065036388863765862488378007066847353097340195008938018, 392612246238856793541688269582043329629783324759215439905,
  395006712060255525948938621413481753725681954413677641747, 392324846234678530845911645523912160179858794671355662360, 21459244011399794803767260038260374310918
]

private theorem localCoverage200 :
    indexedCliqueCoverage localPlan200 localIndex200 4433623669511 35183560260415 localTags200 = true := by decide +kernel

theorem localCovered200 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623669511 x) (upper : packedSubset x 35183560260415)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan200 localIndex200 localIndexSound200
    localCoverage200 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows200 kept (equal rfl ▸ correct) noClique absent

private def localKeys201 : List Nat := []

private def localRows201 : List SemanticReceipt := []

private theorem alignedRows201 :
    localRows201.map SemanticReceipt.core = localKeys201.map (fun c => c % 2^36) := by rfl

private def localPlan201 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide),
  batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch1[58]'(by decide),
  batch2[12]'(by decide), batch2[15]'(by decide), batch3[55]'(by decide), batch3[61]'(by decide), batch5[37]'(by decide), batch5[59]'(by decide),
  batch5[63]'(by decide), batch6[63]'(by decide), batch7[3]'(by decide), batch10[52]'(by decide), batch11[34]'(by decide), batch13[12]'(by decide),
  batch13[16]'(by decide), batch14[21]'(by decide), batch14[51]'(by decide), batch14[53]'(by decide), batch15[59]'(by decide), batch16[55]'(by decide),
  batch22[63]'(by decide), batch24[1]'(by decide), batch24[2]'(by decide), batch25[22]'(by decide), batch27[35]'(by decide), batch27[51]'(by decide),
  batch41[26]'(by decide), batch46[57]'(by decide), batch46[58]'(by decide), batch53[51]'(by decide), batch55[41]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys201.contains
  exactCore := true

private def localIndex201 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩,
  ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433623667351, 3, [3, 4, 8, 9], 16⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833175, 2, [3, 4, 5, 8, 9], 21⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩,
  ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩,
  ⟨4433623665335, 3, [3, 4, 8, 9], 28⟩, ⟨4433624191639, 3, [3, 4, 5, 8], 31⟩, ⟨4433624193559, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433690776215, 3, [3, 4, 8, 9], 19⟩, ⟨4433715942039, 3, [3, 4, 5, 6, 8], 39⟩,
  ⟨4450803534487, 2, [3, 5, 6, 7, 8], 23⟩, ⟨4433690774159, 3, [3, 4, 6, 8], 35⟩, ⟨4433690774199, 3, [3, 4, 6, 8], 31⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound201 : checkSeedIndex localPlan201 localIndex201 = true :=
  index_of_summary_map localPlan201 (by decide +kernel)

private def localTags201 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 102683210933706204178130459888951553567450536510639636512, 3065036480118405687016146055302428693906484598179365937, 393378494008999826581941886993432156664723420974283882529,
  394234530502567089291424133600430184447210648124199342080, 1724076485360688180674670169300973045272256817945710592, 395006712060902247559696009484586289555588756897351073811, 1245159934550960423996431237432448284195116471090155546,
  393282657409221348713288530619565936134756216706895642642, 1724076574407560015166411574050799784905180481853132808, 393091107249211838930218400289533730127261375431779549203, 1724076483108308832094481135562692003727373629266530329,
  393091092634195465621189218252685402964431178872454119443, 149074573349538315837000177777581158646462153166873
]

private theorem localCoverage201 :
    indexedCliqueCoverage localPlan201 localIndex201 4433623669383 35183560260543 localTags201 = true := by decide +kernel

theorem localCovered201 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623669383 x) (upper : packedSubset x 35183560260543)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan201 localIndex201 localIndexSound201
    localCoverage201 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows201 kept (equal rfl ▸ correct) noClique absent

private def localKeys202 : List Nat := []

private def localRows202 : List SemanticReceipt := []

private theorem alignedRows202 :
    localRows202.map SemanticReceipt.core = localKeys202.map (fun c => c % 2^36) := by rfl

private def localPlan202 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide),
  batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch2[42]'(by decide), batch2[43]'(by decide), batch2[44]'(by decide),
  batch2[47]'(by decide), batch2[51]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch5[35]'(by decide),
  batch5[59]'(by decide), batch5[60]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide),
  batch13[12]'(by decide), batch13[14]'(by decide), batch13[15]'(by decide), batch13[16]'(by decide), batch14[21]'(by decide), batch14[50]'(by decide),
  batch14[51]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch15[60]'(by decide), batch16[1]'(by decide), batch17[47]'(by decide),
  batch17[51]'(by decide), batch19[24]'(by decide), batch19[25]'(by decide), batch20[61]'(by decide), batch23[9]'(by decide), batch25[21]'(by decide),
  batch25[26]'(by decide), batch27[32]'(by decide), batch34[26]'(by decide), batch35[62]'(by decide), batch37[17]'(by decide), batch37[25]'(by decide),
  batch46[54]'(by decide), batch46[55]'(by decide), batch46[56]'(by decide), batch46[57]'(by decide), batch46[62]'(by decide), batch47[3]'(by decide),
  batch56[44]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys202.contains
  exactCore := true

private def localIndex202 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433615276639, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276655, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276663, 3, [3, 4, 8, 9], 24⟩,
  ⟨4433615276879, 3, [3, 4, 8, 9], 27⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433623665231, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩,
  ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450795145807, 3, [3, 4, 7, 8], 33⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩,
  ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433615284847, 3, [1, 3, 4, 8], 35⟩, ⟨4433615285071, 3, [1, 3, 4, 8], 35⟩, ⟨4433615802967, 3, [3, 4, 5, 8], 35⟩, ⟨4433623673423, 3, [3, 4, 6, 8], 35⟩, ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4433690774095, 3, [3, 4, 6, 8], 27⟩, ⟨4435762760263, 3, [3, 6, 7], 28⟩, ⟨4437918630583, 3, [3, 5, 6, 8], 31⟩, ⟨4442205211215, 3, [3, 4, 6, 7], 33⟩, ⟨4442205213271, 3, [3, 4, 7, 8], 31⟩,
  ⟨4433690774111, 3, [3, 4, 6, 8], 39⟩, ⟨4433690774127, 3, [3, 4, 6, 8], 39⟩, ⟨4433690774135, 3, [3, 4, 6, 8], 39⟩, ⟨4433690774159, 3, [3, 4, 6, 8], 35⟩, ⟨4433690774351, 3, [3, 4, 6, 8], 35⟩, ⟨4433690776151, 3, [3, 4, 6, 8], 35⟩,
  ⟨4437918636567, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound202 : checkSeedIndex localPlan202 localIndex202 = true :=
  index_of_summary_map localPlan202 (by decide +kernel)

private def localTags202 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 397401269957977352836996175368757842307838106434963243039, 2969248110027757063383897408405769579057056132355002410, 396251937762782934341149171410488299168061086666640654368,
  2490341791983227017628437837893517659908911253472874515, 2975260819131290780502189138325725078684424224878100511, 2394559359065967566777468086752154637655813673638957099, 396539245601168912081990057025604185061928329574988316698,
  2394559359065967566777140795238195875245547236839723057, 394527845203403319946555608568847952103156199934685806618, 1245159935487556992208206213166890523019516061624373296, 392324863772698178816746663968130152774107720970788864018,
  1724076574652871955632823682114893196834965057722912801, 395485616916999123669160911090881582528289294004419821587, 1245159934552322914598775526498246062818726478483951646, 395772977278144791417150026575533515720966864339769425938,
  479017484339344660868803323873937615789195522992902178, 393180939818221790701302770019264271379796332153081561101, 7381141653826278832073757555602616021586837804834426880, 2969248110027757063383897408405693854028420031537414152,
  396347723118591964387510515007598226505408335473323081760, 3065036388862362857052744223633632371289893055404380179, 394048962269875601548159160161158811568464368131975020577, 2969248110027757063383897408405693854016615717920509991,
  394336319797823096909871647820374124000021475850438377504, 3065036388862362857052744223633632371286515304141950981, 392803780412867014042869583970945661221637785070776483873, 1881589023742672179204
]

private theorem localCoverage202 :
    indexedCliqueCoverage localPlan202 localIndex202 4433623669319 35183560260607 localTags202 = true := by decide +kernel

theorem localCovered202 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623669319 x) (upper : packedSubset x 35183560260607)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan202 localIndex202 localIndexSound202
    localCoverage202 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows202 kept (equal rfl ▸ correct) noClique absent

private def localKeys203 : List Nat := []

private def localRows203 : List SemanticReceipt := []

private theorem alignedRows203 :
    localRows203.map SemanticReceipt.core = localKeys203.map (fun c => c % 2^36) := by rfl

private def localPlan203 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group58_sharedEarTable
  accepted := localKeys203.contains
  exactCore := true

private def localIndex203 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound203 : checkSeedIndex localPlan203 localIndex203 = true :=
  index_of_summary_map localPlan203 (by decide +kernel)

private def localTags203 : Array Nat :=
  #[
  45
]

private theorem localCoverage203 :
    indexedCliqueCoverage localPlan203 localIndex203 4433623664135 35183560259583 localTags203 = true := by decide +kernel

theorem localCovered203 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623664135 x) (upper : packedSubset x 35183560259583)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan203 localIndex203 localIndexSound203
    localCoverage203 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows203 kept (equal rfl ▸ correct) noClique absent

private def localKeys204 : List Nat := [4433623666199, 4433623666231, 4433640443415, 4433640443447, 4433690775063, 4433690775095, 4433707552279, 4433707552311]

private def localRows204 : List SemanticReceipt := [(ofCompact SevenBitmap.row70 SevenBitmap.bank70 SevenBitmap.checked70), (ofCompact SevenBitmap.row72 SevenBitmap.bank72 SevenBitmap.checked72), (ofCompact SevenBitmap.row286 SevenBitmap.bank286 SevenBitmap.checked286), (ofCompact SevenBitmap.row288 SevenBitmap.bank288 SevenBitmap.checked288), (ofCompact SevenBitmap.row364 SevenBitmap.bank364 SevenBitmap.checked364), (ofCompact SevenBitmap.row366 SevenBitmap.bank366 SevenBitmap.checked366), (ofCompact SevenBitmap.row403 SevenBitmap.bank403 SevenBitmap.checked403), (ofCompact SevenBitmap.row405 SevenBitmap.bank405 SevenBitmap.checked405)]

private theorem alignedRows204 :
    localRows204.map SemanticReceipt.core = localKeys204.map (fun c => c % 2^36) := by rfl

private def localPlan204 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[62]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide),
  batch1[55]'(by decide), batch1[62]'(by decide), batch2[10]'(by decide), batch2[15]'(by decide), batch2[27]'(by decide), batch2[31]'(by decide),
  batch2[61]'(by decide), batch3[58]'(by decide), batch3[60]'(by decide), batch4[12]'(by decide), batch4[14]'(by decide), batch6[26]'(by decide),
  batch7[27]'(by decide), batch11[3]'(by decide), batch11[34]'(by decide), batch13[16]'(by decide), batch13[21]'(by decide), batch13[29]'(by decide),
  batch14[51]'(by decide), batch14[62]'(by decide), batch16[47]'(by decide), batch16[54]'(by decide), batch17[0]'(by decide), batch17[44]'(by decide),
  batch24[42]'(by decide), batch24[43]'(by decide), batch25[31]'(by decide), batch26[48]'(by decide), batch26[49]'(by decide), batch36[11]'(by decide),
  batch37[26]'(by decide), batch37[57]'(by decide), batch38[13]'(by decide), batch38[23]'(by decide), batch41[27]'(by decide), batch45[35]'(by decide),
  batch47[14]'(by decide), batch47[16]'(by decide), batch52[60]'(by decide), batch53[51]'(by decide), batch55[41]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys204.contains
  exactCore := true

private def localIndex204 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩,
  ⟨4433615283735, 3, [0, 3, 4, 9], 27⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩, ⟨4433615537687, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433648829975, 3, [4, 5, 8, 9], 27⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442221988375, 3, [4, 6, 7, 8], 31⟩, ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4450870641175, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4459393466903, 2, [4, 5, 6, 7, 8], 22⟩,
  ⟨4433632062007, 3, [1, 4, 6, 8], 35⟩, ⟨4433632060951, 3, [0, 4, 6, 8], 35⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433665608247, 3, [3, 4, 6, 8], 33⟩, ⟨4433665607191, 3, [3, 4, 6, 8], 33⟩, ⟨4437985739319, 3, [2, 5, 6, 8], 31⟩,
  ⟨4442205218327, 3, [0, 3, 4, 6], 31⟩, ⟨4442205472279, 3, [4, 7, 8], 30⟩, ⟨4442213598743, 3, [4, 7, 8, 9], 21⟩, ⟨4442238764567, 3, [4, 6, 7, 8], 33⟩, ⟨4450803533335, 3, [3, 7, 8], 23⟩, ⟨4433623934487, 3, [4, 6, 7, 8], 41⟩,
  ⟨4433715939895, 3, [3, 4, 6, 8], 33⟩, ⟨4433715938839, 3, [3, 4, 6, 8], 33⟩, ⟨4450803533335, 3, [5, 6, 7, 8], 31⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound204 : checkSeedIndex localPlan204 localIndex204 = true :=
  index_of_summary_map localPlan204 (by decide +kernel)

private def localTags204 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683203626287221525272669174943270649197401016988074018, 392995367109390239890620177803799545627763528072954446897, 3735513418747962489246745536482261420727761022658351104,
  392995313125353301556327436619872120950512077814255648808, 394336286183151628043206571535430975901681800103816073216, 394336302259781140027009047456048775722615133139302486036, 3735513418747962489246745536482261419576510792906510356,
  392995313125353301556327436619872120950512077814255648808, 3639730985919905678927973802494240822684046823172345856, 396730835311482089645015749897873589374070702905735249959, 2490341791983227038886027364050143113287847727842988039,
  392612217008132730287959848615069871046531973312419987487, 394240494982161175564780799077829226892826454839871340570, 3256601254607680139049144342970379946981252688008777731, 3448164658739854662754039001554567224443506219050336292,
  1724076575254992416233980082944849233835935344856403980, 3735513418747962489246745536482261419576510792636825619, 392899532154049183162397673009735554237341684558176256040, 3639730985919905678927973802494240822684046818880000000,
  396730835311459788899817219195503891141533716950685319207, 3448164658739854662753715037596837195045747649029345286, 3160818821779622307883597795775686262943255018392784914, 102683202164785584194369750971258437932914381361055531042,
  3065036480073803175756404620327161835671917128642462769, 393276736866266930249737973774590309751860412690284544033, 395485646147300868963900348690708758410281574255622685744, 392324863772698178816746663968130152774107720970788868111,
  393564063703438262915892356776051923828888186432085561388, 2394559359065967588060691087622959518416031438518685696, 394144714010567154969482209469043775933643935825201659930, 395389863714762722521846631806420404008552320571266826271,
  17768549191710
]

private theorem localCoverage204 :
    indexedCliqueCoverage localPlan204 localIndex204 4433623666183 35183560257079 localTags204 = true := by decide +kernel

theorem localCovered204 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623666183 x) (upper : packedSubset x 35183560257079)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan204 localIndex204 localIndexSound204
    localCoverage204 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows204 kept (equal rfl ▸ correct) noClique absent

private def localKeys205 : List Nat := [4433623666207, 4433640443423, 4433690775071, 4433707552287]

private def localRows205 : List SemanticReceipt := [(ofCompact SevenBitmap.row71 SevenBitmap.bank71 SevenBitmap.checked71), (ofCompact SevenBitmap.row287 SevenBitmap.bank287 SevenBitmap.checked287), (ofCompact SevenBitmap.row365 SevenBitmap.bank365 SevenBitmap.checked365), (ofCompact SevenBitmap.row404 SevenBitmap.bank404 SevenBitmap.checked404)]

private theorem alignedRows205 :
    localRows205.map SemanticReceipt.core = localKeys205.map (fun c => c % 2^36) := by rfl

private def localPlan205 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch0[62]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[14]'(by decide), batch2[31]'(by decide), batch6[26]'(by decide),
  batch11[34]'(by decide), batch13[15]'(by decide), batch14[50]'(by decide), batch16[57]'(by decide), batch26[47]'(by decide), batch47[13]'(by decide),
  batch52[60]'(by decide), batch53[51]'(by decide), batch55[41]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys205.contains
  exactCore := true

private def localIndex205 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩, ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩,
  ⟨4450803533335, 3, [5, 6, 7, 8], 31⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound205 : checkSeedIndex localPlan205 localIndex205 = true :=
  index_of_summary_map localPlan205 (by decide +kernel)

private def localTags205 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 103257887992610292516254131106439803876771408531874381858, 3065036479895394491857302408296095342790113790570071095, 393276736866266930249737973774590309751860412690284544033,
  2496309194268385346656527111018994065244845886886315062, 393953138914198870603525257483852906567685280318225383455, 3927078284404075429324747538668223777602414632341471257, 392899530691722422358332732140095913478954664615320748075,
  3831295851576018959288342646390428755272139637569425422, 392324856556178421285719535478146904910867038190973943849, 3065036388862362857052744228567334254340589894287364102, 2969248200926984227018040803996399578609192173962395681,
  393378442855840399879875899011399833048846468237465026592, 270588907523
]

private theorem localCoverage205 :
    indexedCliqueCoverage localPlan205 localIndex205 4433623666191 35183560257087 localTags205 = true := by decide +kernel

theorem localCovered205 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623666191 x) (upper : packedSubset x 35183560257087)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan205 localIndex205 localIndexSound205
    localCoverage205 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows205 kept (equal rfl ▸ correct) noClique absent

private def localKeys206 : List Nat := []

private def localRows206 : List SemanticReceipt := []

private theorem alignedRows206 :
    localRows206.map SemanticReceipt.core = localKeys206.map (fun c => c % 2^36) := by rfl

private def localPlan206 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide),
  batch3[58]'(by decide), batch3[60]'(by decide), batch4[14]'(by decide), batch5[36]'(by decide), batch6[1]'(by decide), batch6[26]'(by decide),
  batch7[27]'(by decide), batch7[39]'(by decide), batch11[34]'(by decide), batch12[55]'(by decide), batch13[14]'(by decide), batch13[15]'(by decide),
  batch13[25]'(by decide), batch13[35]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch15[2]'(by decide),
  batch16[2]'(by decide), batch16[25]'(by decide), batch23[0]'(by decide), batch23[2]'(by decide), batch23[10]'(by decide), batch24[39]'(by decide),
  batch24[41]'(by decide), batch37[53]'(by decide), batch41[24]'(by decide), batch45[26]'(by decide), batch46[59]'(by decide), batch46[61]'(by decide),
  batch47[0]'(by decide), batch47[16]'(by decide), batch52[41]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys206.contains
  exactCore := true

private def localIndex206 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩, ⟨4433615537687, 3, [4, 7, 8, 9], 29⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433623665423, 3, [3, 4, 8, 9], 27⟩, ⟨4433632054039, 3, [3, 4, 6, 8], 27⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433648829975, 3, [4, 5, 8, 9], 27⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩,
  ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩,
  ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4433623665463, 3, [3, 4, 8, 9], 28⟩, ⟨4433623664407, 3, [3, 4, 8, 9], 27⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433632054047, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632054071, 3, [3, 4, 6, 8], 31⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4450803532599, 3, [1, 3, 7, 8], 27⟩, ⟨4433623672599, 3, [3, 4, 6, 8], 39⟩, ⟨4433690774303, 3, [3, 4, 6, 8], 31⟩, ⟨4433690774327, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433690773271, 3, [3, 4, 6, 8], 27⟩, ⟨4433715938839, 3, [3, 4, 6, 8], 33⟩, ⟨4450795144983, 3, [3, 4, 7, 8], 31⟩
]

private theorem localIndexSound206 : checkSeedIndex localPlan206 localIndex206 = true :=
  index_of_summary_map localPlan206 (by decide +kernel)

private def localTags206 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393665830985383373464691955548303116805960209624113217569, 393665801846493769410403868418644336564935928779712167962, 393570017952097175394466529992825080018375160452215279653,
  392324855003688354831329154746021156476409603035193610248, 392989377875613554594007976640870557903476214459346063385, 1819864762099029710336491119270636008759058483779014656, 394336292029158183810863320111384757123067867549234954264,
  392803749720506118912232334416510077175229166537507999760, 3065036388862362857052744228573379141699554000854257685, 2969248200904684162394629171054460522931611127588716577, 393378441394383364720023044784013765829248023787137466400,
  2969248110027757063383897408405693854028138556831109128, 2496341347326708052309955442862679338360640510059675680, 395581418349461357199814777032048420580107792362210590751, 392414692047788846272123596505689116787986962592257151005,
  3448164658739854662753715037577494252802171761413591040, 92166572819544088866712098642699872644485856890881
]

private theorem localCoverage206 :
    indexedCliqueCoverage localPlan206 localIndex206 4433623666439 35183560257343 localTags206 = true := by decide +kernel

theorem localCovered206 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623666439 x) (upper : packedSubset x 35183560257343)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan206 localIndex206 localIndexSound206
    localCoverage206 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows206 kept (equal rfl ▸ correct) noClique absent

private def localKeys207 : List Nat := []

private def localRows207 : List SemanticReceipt := []

private theorem alignedRows207 :
    localRows207.map SemanticReceipt.core = localKeys207.map (fun c => c % 2^36) := by rfl

private def localPlan207 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide),
  batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch3[55]'(by decide), batch4[14]'(by decide), batch5[47]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[63]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide),
  batch11[34]'(by decide), batch13[12]'(by decide), batch13[14]'(by decide), batch13[15]'(by decide), batch13[16]'(by decide), batch14[21]'(by decide),
  batch14[51]'(by decide), batch14[53]'(by decide), batch15[59]'(by decide), batch19[22]'(by decide), batch19[23]'(by decide), batch23[1]'(by decide),
  batch25[22]'(by decide), batch25[24]'(by decide), batch40[32]'(by decide), batch45[26]'(by decide), batch46[57]'(by decide), batch46[58]'(by decide),
  batch46[63]'(by decide), batch54[54]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys207.contains
  exactCore := true

private def localIndex207 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4433615275703, 3, [3, 4, 8, 9], 27⟩, ⟨4433615275927, 3, [3, 4, 8, 9], 27⟩, ⟨4433623664279, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4450795144855, 3, [3, 4, 7, 8], 33⟩, ⟨4433623672599, 3, [3, 4, 6, 8], 39⟩, ⟨4433690774159, 3, [3, 4, 6, 8], 35⟩, ⟨4433690774199, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433690773143, 3, [3, 4, 6, 8], 27⟩, ⟨4433690773399, 3, [3, 4, 6, 8], 35⟩
]

private theorem localIndexSound207 : checkSeedIndex localPlan207 localIndex207 = true :=
  index_of_summary_map localPlan207 (by decide +kernel)

private def localTags207 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 395767018826913221979973330517496367814952470813754851360, 2490341791983227017628437838015694854679797326206144530, 395677202243880255002499169162134758381381565926921469983,
  2394559359065967566777140790246467268401391425947439134, 392899558460588038399738251484500633731118011853110706202, 2490341791983227017628437842841726579005755513440768034, 395581406657492861063845978639208172594245286615727472671,
  2490341791983227017628437837893593180876052748386504719, 395581406657492861063845978005382872480130585867375869983, 1724076483106929646393377957518785825699374713316642831, 395389835946074118283888534995090795414948144954885013523,
  478910704268002764552149934484601747451157305793712153, 392414692047788846272123596505689116787986962591989760013, 1251141952075466485350290893679570124987188184848207880, 393091094005111475275090819037487314770520854660690149394,
  1245160025851570014219992578416134152601071154168795143, 392324846234678530845911645523912160178711485099598348306, 114088517560472716864487849296229571280500470255623
]

private theorem localCoverage207 :
    indexedCliqueCoverage localPlan207 localIndex207 4433623666311 35183560257471 localTags207 = true := by decide +kernel

theorem localCovered207 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623666311 x) (upper : packedSubset x 35183560257471)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan207 localIndex207 localIndexSound207
    localCoverage207 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows207 kept (equal rfl ▸ correct) noClique absent

private def localKeys208 : List Nat := []

private def localRows208 : List SemanticReceipt := []

private theorem alignedRows208 :
    localRows208.map SemanticReceipt.core = localKeys208.map (fun c => c % 2^36) := by rfl

private def localPlan208 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group58_sharedEarTable
  accepted := localKeys208.contains
  exactCore := true

private def localIndex208 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound208 : checkSeedIndex localPlan208 localIndex208 = true :=
  index_of_summary_map localPlan208 (by decide +kernel)

private def localTags208 : Array Nat :=
  #[
  425204711431
]

private theorem localCoverage208 :
    indexedCliqueCoverage localPlan208 localIndex208 4433623666247 35183560257535 localTags208 = true := by decide +kernel

theorem localCovered208 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623666247 x) (upper : packedSubset x 35183560257535)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan208 localIndex208 localIndexSound208
    localCoverage208 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows208 kept (equal rfl ▸ correct) noClique absent

private def localKeys209 : List Nat := []

private def localRows209 : List SemanticReceipt := []

private theorem alignedRows209 :
    localRows209.map SemanticReceipt.core = localKeys209.map (fun c => c % 2^36) := by rfl

private def localPlan209 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group58_sharedEarTable
  accepted := localKeys209.contains
  exactCore := true

private def localIndex209 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound209 : checkSeedIndex localPlan209 localIndex209 = true :=
  index_of_summary_map localPlan209 (by decide +kernel)

private def localTags209 : Array Nat :=
  #[
  87
]

private theorem localCoverage209 :
    indexedCliqueCoverage localPlan209 localIndex209 4433623670279 35183560261631 localTags209 = true := by decide +kernel

theorem localCovered209 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623670279 x) (upper : packedSubset x 35183560261631)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan209 localIndex209 localIndexSound209
    localCoverage209 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows209 kept (equal rfl ▸ correct) noClique absent

private def localKeys210 : List Nat := []

private def localRows210 : List SemanticReceipt := []

private theorem alignedRows210 :
    localRows210.map SemanticReceipt.core = localKeys210.map (fun c => c % 2^36) := by rfl

private def localPlan210 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group58_sharedEarTable
  accepted := localKeys210.contains
  exactCore := true

private def localIndex210 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound210 : checkSeedIndex localPlan210 localIndex210 = true :=
  index_of_summary_map localPlan210 (by decide +kernel)

private def localTags210 : Array Nat :=
  #[
  46
]

private theorem localCoverage210 :
    indexedCliqueCoverage localPlan210 localIndex210 4433623794183 35183560385063 localTags210 = true := by decide +kernel

theorem localCovered210 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623794183 x) (upper : packedSubset x 35183560385063)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan210 localIndex210 localIndexSound210
    localCoverage210 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows210 kept (equal rfl ▸ correct) noClique absent

private def localKeys211 : List Nat := [4433623794199, 4433623802391, 4433624056343, 4433624318487, 4433640571415, 4433690903063]

private def localRows211 : List SemanticReceipt := [(ofCompact SevenBitmap.row111 SevenBitmap.bank111 SevenBitmap.checked111), (ofCompact SevenBitmap.row124 SevenBitmap.bank124 SevenBitmap.checked124), (ofCompact SevenBitmap.row148 SevenBitmap.bank148 SevenBitmap.checked148), (ofCompact SevenBitmap.row164 SevenBitmap.bank164 SevenBitmap.checked164), (ofCompact SevenBitmap.row301 SevenBitmap.bank301 SevenBitmap.checked301), (ofCompact SevenBitmap.row375 SevenBitmap.bank375 SevenBitmap.checked375)]

private theorem alignedRows211 :
    localRows211.map SemanticReceipt.core = localKeys211.map (fun c => c % 2^36) := by rfl

private def localPlan211 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[54]'(by decide), batch0[62]'(by decide),
  batch1[14]'(by decide), batch1[23]'(by decide), batch1[36]'(by decide), batch1[38]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide),
  batch1[59]'(by decide), batch1[60]'(by decide), batch1[61]'(by decide), batch1[62]'(by decide), batch2[18]'(by decide), batch2[32]'(by decide),
  batch2[34]'(by decide), batch2[35]'(by decide), batch2[37]'(by decide), batch4[10]'(by decide), batch5[53]'(by decide), batch5[55]'(by decide),
  batch6[31]'(by decide), batch6[39]'(by decide), batch7[44]'(by decide), batch8[5]'(by decide), batch8[16]'(by decide), batch8[32]'(by decide),
  batch8[38]'(by decide), batch11[38]'(by decide), batch11[55]'(by decide), batch11[62]'(by decide), batch12[57]'(by decide), batch13[20]'(by decide),
  batch15[0]'(by decide), batch16[47]'(by decide), batch16[61]'(by decide), batch17[44]'(by decide), batch25[47]'(by decide), batch25[63]'(by decide),
  batch26[36]'(by decide), batch26[42]'(by decide), batch34[33]'(by decide), batch37[59]'(by decide), batch38[17]'(by decide), batch38[34]'(by decide),
  batch47[8]'(by decide), batch51[5]'(by decide), batch53[51]'(by decide), batch55[41]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys211.contains
  exactCore := true

private def localIndex211 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433648960023, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442213597719, 3, [4, 7, 8, 9], 19⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨22025801327127, 2, [4, 5, 6, 7, 9], 13⟩,
  ⟨22025801581079, 3, [0, 7, 8, 9], 15⟩, ⟨22025801843223, 3, [0, 7, 8, 9], 15⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4433615675927, 3, [0, 4, 5, 8], 15⟩, ⟨4433624195607, 2, [4, 5, 6, 7, 8], 29⟩, ⟨4433624449559, 2, [4, 5, 7, 8, 9], 21⟩,
  ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433632707095, 3, [5, 7, 8, 9], 28⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433682522647, 3, [0, 4, 8, 9], 19⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩,
  ⟨4433716068887, 3, [4, 5, 6, 8], 27⟩, ⟨4435771277847, 3, [0, 4, 8], 26⟩, ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩, ⟨4435829998103, 2, [1, 4, 6, 7, 8], 25⟩, ⟨4437910635031, 3, [2, 5, 7, 8], 43⟩, ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩,
  ⟨4442230374935, 3, [4, 6, 7, 8], 39⟩, ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450862383639, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4459393466903, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4433648968215, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433649746455, 3, [0, 3, 5, 8], 33⟩,
  ⟨4433657348631, 3, [0, 3, 8, 9], 27⟩, ⟨4433657872919, 3, [3, 5, 6, 8], 29⟩, ⟨4435762897431, 3, [0, 4, 7, 8], 37⟩, ⟨4442205479447, 3, [0, 4, 7], 30⟩, ⟨4442213859863, 2, [1, 4, 6, 7, 8], 24⟩, ⟨4441173541399, 3, [4, 6, 7, 8], 27⟩,
  ⟨4433699299863, 3, [4, 5, 6, 8], 39⟩, ⟨4435763413527, 3, [0, 5, 7, 8], 37⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound211 : checkSeedIndex localPlan211 localIndex211 = true :=
  index_of_summary_map localPlan211 (by decide +kernel)

private def localTags211 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516430122937552906216783354244056096692459506120458278, 392324866786266165019327057974200660996195695375057620993, 3831295851576018959288342646390428755272139719175245863,
  392324866786266162658503989010931135936262148477523001385, 395964521773610298826235130259913753688309212845730566182, 396826566591530861770522279492476326310263542349568086051, 3639730985919905678927973802494165374348989767882838051,
  392420628758382477218447131200609750651260730791931936807, 2969248110027757084688216814011134631834300078746505231, 4501769958324537076477600872235381652551101162167795744, 392899581844278498478797429915058419665425234545244901395,
  393282654577316618868050215963334513132654433577634304028, 3160818821779622307883271846162133588732105907245355016, 102683213856798682841593096600737099663178538608515874850, 2496298964158344249717665618674584073900794311179502641,
  392803796489050527116040515030669988409004150397402611743, 47896472054622315925140693473050509438035807192223322136, 2969248110027757063383897413370828418273613436214710280, 4501769958324537076477600872235381652551101162167795744,
  3543948553070943642499231665224083565065128369194012689, 3065036480319106609054604124008375969142872065127677990, 395868740802239278536992143127399177466273173249867251745, 392324862402876304259275617980540782340678651779555262498,
  392606253990397082379418389884082905437096747739082068005, 2490341791983227038917180511409902312171468156884881408, 4214425582865943753947872057650424778259874019039772703, 395581463656458122556164861547634480893249460333607718933,
  75964851790204234960940
]

private theorem localCoverage211 :
    indexedCliqueCoverage localPlan211 localIndex211 4433623794199 35183560385047 localTags211 = true := by decide +kernel

theorem localCovered211 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623794199 x) (upper : packedSubset x 35183560385047)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan211 localIndex211 localIndexSound211
    localCoverage211 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows211 kept (equal rfl ▸ correct) noClique absent

private def localKeys212 : List Nat := [4433623794231, 4433623802423, 4433624056375, 4433624064567, 4433624318519, 4433640571447]

private def localRows212 : List SemanticReceipt := [(ofCompact SevenBitmap.row113 SevenBitmap.bank113 SevenBitmap.checked113), (ofCompact SevenBitmap.row126 SevenBitmap.bank126 SevenBitmap.checked126), (ofCompact SevenBitmap.row150 SevenBitmap.bank150 SevenBitmap.checked150), (ofCompact SevenBitmap.row153 SevenBitmap.bank153 SevenBitmap.checked153), (ofCompact SevenBitmap.row166 SevenBitmap.bank166 SevenBitmap.checked166), (ofCompact SevenBitmap.row303 SevenBitmap.bank303 SevenBitmap.checked303)]

private theorem alignedRows212 :
    localRows212.map SemanticReceipt.core = localKeys212.map (fun c => c % 2^36) := by rfl

private def localPlan212 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[62]'(by decide), batch1[36]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch5[53]'(by decide),
  batch5[55]'(by decide), batch6[31]'(by decide), batch6[32]'(by decide), batch7[44]'(by decide), batch7[63]'(by decide), batch8[16]'(by decide),
  batch8[32]'(by decide), batch11[38]'(by decide), batch11[55]'(by decide), batch11[62]'(by decide), batch12[57]'(by decide), batch13[20]'(by decide),
  batch14[51]'(by decide), batch16[47]'(by decide), batch16[54]'(by decide), batch25[43]'(by decide), batch25[47]'(by decide), batch25[63]'(by decide),
  batch26[42]'(by decide), batch27[9]'(by decide), batch34[33]'(by decide), batch47[8]'(by decide), batch47[18]'(by decide), batch51[5]'(by decide),
  batch51[11]'(by decide), batch53[51]'(by decide), batch55[41]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys212.contains
  exactCore := true

private def localIndex212 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433624195607, 2, [4, 5, 6, 7, 8], 29⟩,
  ⟨4433624449559, 2, [4, 5, 7, 8, 9], 21⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433632576055, 3, [5, 7, 8, 9], 28⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433682514487, 3, [4, 5, 8, 9], 19⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩,
  ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩, ⟨4435771277847, 3, [0, 4, 8], 26⟩, ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩, ⟨4435829998103, 2, [1, 4, 6, 7, 8], 25⟩, ⟨4437910635031, 3, [2, 5, 7, 8], 43⟩, ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4433648960055, 3, [1, 3, 8, 9], 27⟩, ⟨4433648968215, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433649746455, 3, [0, 3, 5, 8], 33⟩,
  ⟨4433657872919, 3, [3, 5, 6, 8], 29⟩, ⟨4433682522679, 3, [4, 5, 6, 8], 23⟩, ⟨4435762897431, 3, [0, 4, 7, 8], 37⟩, ⟨4433699299863, 3, [4, 5, 6, 8], 39⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4435763413527, 3, [0, 5, 7, 8], 37⟩,
  ⟨4435771277847, 3, [0, 4, 5], 30⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound212 : checkSeedIndex localPlan212 localIndex212 = true :=
  index_of_summary_map localPlan212 (by decide +kernel)

private def localTags212 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516419892426091605551130956932732382730768347191246886, 3448164658739854662754039001556984853702304227238875137, 394336278876178665738582838942804103324912070827165745189,
  394240497904874541219570472256201967600033669031766458394, 3831295851576018959288342646390428755272122105245274146, 392324856555754713252030057739973839963925939757876183081, 2969248110027757084631100914726159746500071538176823302,
  4501769958324537076477600872235381652551101162167795744, 395677212474011371828141323112756780870568064942227853322, 392899530691854838456276792351990042935750616820521766929, 3160818821779622307883271846162133385814824811566141445,
  102683202164785584194369750971258437932914381361055531042, 2496297502768206561304766948548102088424336144091120689, 392707997979459144662942890971458203478310258071165730847, 47896472054377007727956856618493616537036675215657537549,
  2969248110027757063383897413357530012896642095671283717, 4501769958324537076477600872235381652551101162167795744, 395389869560523963988421835603031477425273380658125737994, 395006742752281916026675321682468498288886042222504443935,
  394527842279887116915880713949433586930166871607154966553, 3256601254607680139049144342970379948132203863484731424, 102774549030640766070251410230297810713436283970508881956, 393570038412807895101756077309020558702508535483457671177,
  4107
]

private theorem localCoverage212 :
    indexedCliqueCoverage localPlan212 localIndex212 4433623794231 35183560385079 localTags212 = true := by decide +kernel

theorem localCovered212 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623794231 x) (upper : packedSubset x 35183560385079)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan212 localIndex212 localIndexSound212
    localCoverage212 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows212 kept (equal rfl ▸ correct) noClique absent

private def localKeys213 : List Nat := [4433623794207, 4433623802399, 4433624056351, 4433624064543, 4433624318495, 4433640571423]

private def localRows213 : List SemanticReceipt := [(ofCompact SevenBitmap.row112 SevenBitmap.bank112 SevenBitmap.checked112), (ofCompact SevenBitmap.row125 SevenBitmap.bank125 SevenBitmap.checked125), (ofCompact SevenBitmap.row149 SevenBitmap.bank149 SevenBitmap.checked149), (ofCompact SevenBitmap.row152 SevenBitmap.bank152 SevenBitmap.checked152), (ofCompact SevenBitmap.row165 SevenBitmap.bank165 SevenBitmap.checked165), (ofCompact SevenBitmap.row302 SevenBitmap.bank302 SevenBitmap.checked302)]

private theorem alignedRows213 :
    localRows213.map SemanticReceipt.core = localKeys213.map (fun c => c % 2^36) := by rfl

private def localPlan213 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[62]'(by decide), batch1[36]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[18]'(by decide), batch2[32]'(by decide), batch2[37]'(by decide),
  batch5[53]'(by decide), batch5[55]'(by decide), batch6[31]'(by decide), batch6[39]'(by decide), batch7[44]'(by decide), batch7[62]'(by decide),
  batch8[16]'(by decide), batch8[32]'(by decide), batch11[38]'(by decide), batch11[55]'(by decide), batch11[62]'(by decide), batch12[57]'(by decide),
  batch13[20]'(by decide), batch14[50]'(by decide), batch16[47]'(by decide), batch16[61]'(by decide), batch25[44]'(by decide), batch25[47]'(by decide),
  batch25[63]'(by decide), batch26[42]'(by decide), batch27[8]'(by decide), batch34[33]'(by decide), batch47[8]'(by decide), batch47[18]'(by decide),
  batch51[5]'(by decide), batch51[11]'(by decide), batch53[51]'(by decide), batch53[56]'(by decide), batch53[57]'(by decide), batch55[41]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys213.contains
  exactCore := true

private def localIndex213 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨22025801327127, 2, [4, 5, 6, 7, 9], 13⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩,
  ⟨4433624195607, 2, [4, 5, 6, 7, 8], 29⟩, ⟨4433624449559, 2, [4, 5, 7, 8, 9], 21⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433632707095, 3, [5, 7, 8, 9], 28⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433682514463, 3, [4, 5, 8, 9], 19⟩,
  ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩, ⟨4435771277847, 3, [0, 4, 8], 26⟩, ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩, ⟨4435829998103, 2, [1, 4, 6, 7, 8], 25⟩, ⟨4437910635031, 3, [2, 5, 7, 8], 43⟩,
  ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450862383639, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4433648960031, 3, [1, 3, 8, 9], 27⟩, ⟨4433648968215, 2, [1, 3, 4, 6, 8], 28⟩,
  ⟨4433649746455, 3, [0, 3, 5, 8], 33⟩, ⟨4433657872919, 3, [3, 5, 6, 8], 29⟩, ⟨4433682522655, 3, [4, 5, 6, 8], 23⟩, ⟨4435762897431, 3, [0, 4, 7, 8], 37⟩, ⟨4433699299863, 3, [4, 5, 6, 8], 39⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩,
  ⟨4435763413527, 3, [0, 5, 7, 8], 37⟩, ⟨4435771277847, 3, [0, 4, 5], 30⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨22025801843223, 3, [4, 5, 7, 9], 19⟩, ⟨22025801581079, 3, [4, 5, 7, 9], 19⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound213 : checkSeedIndex localPlan213 localIndex213 = true :=
  index_of_summary_map localPlan213 (by decide +kernel)

private def localTags213 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 103253483026675377174858665200353996999750165551189852194, 3065036480073804196608412458616035738689754750838703159, 394910931089108895019661745388280048279235125961088434209,
  392995311663471166942703617765168437315543882656042717209, 3543948553069548463693038366298161445887945668296183833, 395964534859508148049747989329359457963384996628078723110, 2304753097867406949987448508969934272471415692835950593,
  3927078284404075429324747538668223777602414632341471257, 47896472054289186655143539795363914437618720734721081387, 3448164658739854662753715032651121851468051621197910021, 2490341791983227038886026096418885753506883028119457807,
  4214425582865943753947872057650424778259874019039772703, 394527843661061470041702610832124077969844669541480136751, 394719379376833723433444685617928443438646275795270766629, 3448164658739854662753715032651046164475991153561636887,
  2298771080232754570218304363146127532391476991780458509, 3927078284404075429324747538668223777602414632341471257, 394815150117804776966014348066515155879302626744709414955, 394719407145364834081729599171694118901522096607314055193,
  392324849157681805507717481931281825611277542025392951320, 2969248110027757063384221456545840223738126673580199942, 4501769958324537076477600872235381652551101162167795744, 395485650531850383127550129836356727982128136913004400650,
  1163301193500615053316
]

private theorem localCoverage213 :
    indexedCliqueCoverage localPlan213 localIndex213 4433623794191 35183560385087 localTags213 = true := by decide +kernel

theorem localCovered213 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623794191 x) (upper : packedSubset x 35183560385087)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan213 localIndex213 localIndexSound213
    localCoverage213 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows213 kept (equal rfl ▸ correct) noClique absent

private def localKeys214 : List Nat := [4433623794455, 4433623794463, 4433623794487]

private def localRows214 : List SemanticReceipt := [(ofCompact SevenBitmap.row115 SevenBitmap.bank115 SevenBitmap.checked115), (ofCompact SevenBitmap.row116 SevenBitmap.bank116 SevenBitmap.checked116), (ofCompact SevenBitmap.row117 SevenBitmap.bank117 SevenBitmap.checked117)]

private theorem alignedRows214 :
    localRows214.map SemanticReceipt.core = localKeys214.map (fun c => c % 2^36) := by rfl

private def localPlan214 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[62]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch1[62]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide),
  batch2[27]'(by decide), batch2[29]'(by decide), batch3[51]'(by decide), batch3[63]'(by decide), batch4[21]'(by decide), batch5[38]'(by decide),
  batch5[48]'(by decide), batch6[4]'(by decide), batch6[19]'(by decide), batch6[25]'(by decide), batch6[31]'(by decide), batch6[34]'(by decide),
  batch7[14]'(by decide), batch7[39]'(by decide), batch8[16]'(by decide), batch8[32]'(by decide), batch11[33]'(by decide), batch11[55]'(by decide),
  batch11[58]'(by decide), batch12[50]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch16[10]'(by decide),
  batch16[25]'(by decide), batch16[54]'(by decide), batch16[56]'(by decide), batch23[51]'(by decide), batch23[52]'(by decide), batch24[12]'(by decide),
  batch24[13]'(by decide), batch25[30]'(by decide), batch25[43]'(by decide), batch25[44]'(by decide), batch26[36]'(by decide), batch26[42]'(by decide),
  batch27[2]'(by decide), batch27[3]'(by decide), batch27[10]'(by decide), batch34[33]'(by decide), batch40[54]'(by decide), batch41[24]'(by decide),
  batch41[41]'(by decide), batch45[41]'(by decide), batch45[42]'(by decide), batch47[18]'(by decide), batch51[5]'(by decide), batch51[11]'(by decide),
  batch53[51]'(by decide), batch54[35]'(by decide), batch54[51]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys214.contains
  exactCore := true

private def localIndex214 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩,
  ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615414039, 3, [4, 5, 8, 9], 22⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433623671575, 3, [0, 4, 8, 9], 28⟩,
  ⟨4433623925527, 3, [4, 7, 8, 9], 21⟩, ⟨4433632060183, 3, [1, 3, 4, 8], 29⟩, ⟨4433632183063, 3, [4, 5, 8, 9], 24⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩,
  ⟨4433649091351, 3, [0, 5, 8, 9], 23⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩, ⟨4435771147031, 3, [0, 7, 8], 26⟩, ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩,
  ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩,
  ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩, ⟨4433623925535, 3, [4, 7, 8, 9], 25⟩, ⟨4433623925559, 3, [4, 7, 8, 9], 25⟩, ⟨4433624318743, 3, [5, 7, 8, 9], 17⟩,
  ⟨4433624449815, 3, [4, 5, 7, 8], 31⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433648960055, 3, [1, 3, 8, 9], 27⟩, ⟨4433648960031, 3, [1, 3, 8, 9], 27⟩, ⟨4433657348631, 3, [0, 3, 8, 9], 27⟩, ⟨4433657872919, 3, [3, 5, 6, 8], 29⟩,
  ⟨4433682514719, 3, [4, 5, 6, 8], 27⟩, ⟨4433682514711, 3, [3, 4, 8, 9], 31⟩, ⟨4433682522903, 3, [0, 3, 4, 8], 31⟩, ⟨4435762897431, 3, [0, 4, 7, 8], 37⟩, ⟨4450795275039, 3, [1, 3, 7, 8], 25⟩, ⟨4450803532599, 3, [1, 3, 7, 8], 27⟩,
  ⟨4450804056855, 3, [3, 5, 7, 8], 29⟩, ⟨4433624318751, 3, [5, 7, 8, 9], 23⟩, ⟨4433624318775, 3, [5, 7, 8, 9], 23⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4435763413527, 3, [0, 5, 7, 8], 37⟩, ⟨4435771277847, 3, [0, 4, 5], 30⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433624449823, 3, [4, 5, 7, 8], 33⟩, ⟨4433657872951, 3, [3, 5, 6, 8], 33⟩
]

private theorem localIndexSound214 : checkSeedIndex localPlan214 localIndex214 = true :=
  index_of_summary_map localPlan214 (by decide +kernel)

private def localTags214 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393564079780179284410680163842180992723788926275693969441, 2975237435216593109811707495109647350756905417826174000, 2969248201484509322455318015848970300080230005810987040,
  2400593990894764891715831329529488226173639292555952160, 397975967477971250730462860599300800621495408486265061402, 3448164658739854662753715032651046164479087489974992927, 392324858017256358409437799722665684644184199781971001381,
  2969248110027757063384222328093104433486978021784293430, 397975967477971261279216234281813379876930059771196801056, 395294104665336434654198107733886300065005578150485823491, 3160818821779622307883271846162057883298367932658290717,
  394138733546290919240554616582990384534732282744944197666, 3160818821779622307883271846162057882137283627957882905, 102683205087788858856175587378628103365480420672920616994, 3065036480943535641369502686138466166541415933566125105,
  3065036388863758376343806635563432122623192773205032993, 2490341884064401163095432062415039028503767290904444961, 2975282741767350046217265875998135653138370384803921951, 3256601254607680139049144342970455616681742313342042144,
  2298771171688126962925237162510945890690988015969894436, 395294103204503819679334184974184096138958497281000210457, 395485625685765034615109343979080326874667914881648496699, 3065036388862362857052744223633634714028642164790857759,
  2400573530340164713875883231310444507964509992303853601, 1819864762097626364779451147116949902007642898910347290, 3831295851576018959288342646390428755272122105245270040, 392324855094253083747631963786966965256359897582711537705,
  3256601254607680139049469262645625544367386939130646580, 3065036388862362878492063268326771320008594219649007652, 394904991455623866772927874087399215114149260559806234657, 397586864498211221169083017722321410282700224747584491551,
  2490341791983227038922066829078210941149981539225047040, 392612274006919591943705591810663331371885308108741804063, 395102538338803107970926267103384450700061997618262114330, 3256601254607680139049144342970379946981252881282633731,
  394138734916047288442720792023529116658586687973115363364, 1163302037934134857778
]

private theorem localCoverage214 :
    indexedCliqueCoverage localPlan214 localIndex214 4433623794439 35183560385343 localTags214 = true := by decide +kernel

theorem localCovered214 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623794439 x) (upper : packedSubset x 35183560385343)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan214 localIndex214 localIndexSound214
    localCoverage214 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows214 kept (equal rfl ▸ correct) noClique absent

private def localKeys215 : List Nat := [4433623794327, 4433623794583, 4433624318615]

private def localRows215 : List SemanticReceipt := [(ofCompact SevenBitmap.row114 SevenBitmap.bank114 SevenBitmap.checked114), (ofCompact SevenBitmap.row118 SevenBitmap.bank118 SevenBitmap.checked118), (ofCompact SevenBitmap.row167 SevenBitmap.bank167 SevenBitmap.checked167)]

private theorem alignedRows215 :
    localRows215.map SemanticReceipt.core = localKeys215.map (fun c => c % 2^36) := by rfl

private def localPlan215 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[19]'(by decide), batch0[21]'(by decide),
  batch0[41]'(by decide), batch1[4]'(by decide), batch1[36]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide),
  batch1[55]'(by decide), batch1[62]'(by decide), batch2[10]'(by decide), batch2[12]'(by decide), batch2[28]'(by decide), batch3[55]'(by decide),
  batch5[47]'(by decide), batch5[51]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[18]'(by decide), batch6[33]'(by decide),
  batch7[44]'(by decide), batch8[0]'(by decide), batch8[1]'(by decide), batch8[10]'(by decide), batch8[16]'(by decide), batch8[28]'(by decide),
  batch10[52]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide), batch12[49]'(by decide), batch12[50]'(by decide), batch13[20]'(by decide),
  batch14[41]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[52]'(by decide), batch14[53]'(by decide), batch15[59]'(by decide),
  batch20[15]'(by decide), batch20[16]'(by decide), batch21[10]'(by decide), batch23[40]'(by decide), batch23[42]'(by decide), batch23[49]'(by decide),
  batch26[34]'(by decide), batch26[35]'(by decide), batch26[42]'(by decide), batch41[41]'(by decide), batch45[43]'(by decide), batch46[25]'(by decide),
  batch46[38]'(by decide), batch46[39]'(by decide), batch46[40]'(by decide), batch47[18]'(by decide), batch52[50]'(by decide), batch53[51]'(by decide),
  batch54[51]'(by decide), batch55[41]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys215.contains
  exactCore := true

private def localIndex215 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615405711, 3, [3, 5, 8, 9], 21⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433624187535, 3, [3, 5, 8, 9], 23⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632182935, 3, [3, 4, 5, 8], 27⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433682514575, 3, [4, 5, 6, 8], 27⟩, ⟨4433682514583, 3, [3, 4, 5, 6, 8], 27⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433699160727, 2, [3, 4, 5, 6, 8], 26⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩,
  ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩,
  ⟨4433615405727, 3, [3, 5, 8, 9], 27⟩, ⟨4433615405743, 3, [3, 5, 8, 9], 27⟩, ⟨4433615930039, 3, [3, 5, 8, 9], 23⟩, ⟨4433623794359, 3, [3, 5, 8, 9], 17⟩, ⟨4433623794319, 3, [3, 5, 8, 9], 27⟩, ⟨4433623802519, 2, [3, 4, 5, 6, 8], 32⟩,
  ⟨4433657348751, 3, [3, 5, 6, 8], 31⟩, ⟨4433657348759, 3, [3, 5, 6, 8], 23⟩, ⟨4433657872919, 3, [3, 5, 6, 8], 29⟩, ⟨4450804056855, 3, [3, 5, 7, 8], 29⟩, ⟨4433624318871, 3, [3, 5, 8, 9], 21⟩, ⟨4433657348791, 3, [3, 5, 6, 8], 27⟩,
  ⟨4433682514839, 3, [3, 4, 5, 6, 8], 41⟩, ⟨4433682514575, 3, [3, 5, 6, 8], 39⟩, ⟨4433682514615, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4450795275159, 3, [0, 3, 7, 8], 25⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4433657872951, 3, [3, 5, 6, 8], 33⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound215 : checkSeedIndex localPlan215 localIndex215 = true :=
  index_of_summary_map localPlan215 (by decide +kernel)

private def localTags215 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 395389887098899191719982723695478652559265814118463967248, 397784406996886964609204283546779244946074834590053830682,
  3256601254607680139049144342970455598234716725732573209, 102774549030774570541442593969147025023072174139544764452, 394527880279420314802926478224585511077158570471418695695, 3256601254607680139049144342970379946981235082939797522,
  393474217982186103958755926540845673708653424459565563940, 394240546134562393242439823757070099770037626755430813696, 393091152555719391216656031561880967698667752687681470488, 1819864762097626364566894901284086434767249310706700323,
  396060315898339950876721106426088399186887265452908150808, 3256601254607680139049144342970455266198671436670242849, 392612195085273662889455883851022533305065285514299637796, 396437492842561804525314257451958678394986152787721715725,
  2969248110027757084584372382204539553447177165447172107, 396922370947017292224462692985170223204286897996179767328, 3065036388862362857052744223633632370134438224465301510, 392899600844849144842405669610486340784121553535813943329,
  393091105787666988120703476020504734193245937903634808856, 478972085685111491739883534152030398181627709259976737, 3543948553069548463693038366298161444731910337900707853, 397975944025770644648901405244415914112841827383540908070,
  3160818821779622329301821465738987885696151184103772161, 2394559450455827458457187839168878891380729691450376226, 392324863864600949701574836555677067584965211050446094362, 478910704268007528541633772489466149964459662417334323,
  396724835756474158686256447519549361366914666373131141133, 2969248110027757084584372382204539553447177165447172107, 396922370947017292224462692985170223204286897996179767328, 3160818821779622307883271846162057882137283576417554438,
  2304738483430865287428304318645522104682496572298362914, 395485673915519763394807773770764119271253725084644933657, 2394559359065967566777140795197092194465028104307544071, 392995359893227290199329130464629997529432347520591134746,
  396341711871257686471666860762761784071009999129207115830, 114088539861898490516953410323254997606693589291008
]

private theorem localCoverage215 :
    indexedCliqueCoverage localPlan215 localIndex215 4433623794311 35183560385471 localTags215 = true := by decide +kernel

theorem localCovered215 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623794311 x) (upper : packedSubset x 35183560385471)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan215 localIndex215 localIndexSound215
    localCoverage215 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows215 kept (equal rfl ▸ correct) noClique absent

private def localKeys216 : List Nat := []

private def localRows216 : List SemanticReceipt := []

private theorem alignedRows216 :
    localRows216.map SemanticReceipt.core = localKeys216.map (fun c => c % 2^36) := by rfl

private def localPlan216 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[36]'(by decide), batch2[55]'(by decide), batch3[55]'(by decide), batch3[56]'(by decide), batch5[59]'(by decide),
  batch5[60]'(by decide), batch8[16]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch13[20]'(by decide), batch14[51]'(by decide),
  batch14[53]'(by decide), batch15[59]'(by decide), batch15[60]'(by decide), batch20[14]'(by decide), batch21[11]'(by decide), batch23[41]'(by decide),
  batch46[26]'(by decide), batch46[37]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys216.contains
  exactCore := true

private def localIndex216 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433615405687, 3, [3, 5, 8, 9], 27⟩, ⟨4433615929943, 3, [3, 5, 8, 9], 25⟩, ⟨4433623794263, 3, [3, 5, 8, 9], 27⟩,
  ⟨4433657348695, 3, [3, 5, 6, 8], 31⟩, ⟨4433682514519, 3, [3, 5, 6, 8], 39⟩
]

private theorem localIndexSound216 : checkSeedIndex localPlan216 localIndex216 = true :=
  index_of_summary_map localPlan216 (by decide +kernel)

private def localTags216 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377401466887, 393186888220740350767305372203722495206323626107008385050, 393851406617350617076834546843642531647629548055656796179, 1724076574385259269973074198491241439089748455679987712,
  393569997491005965577007099799509838921856463547714240531, 3160818821779622307883271851096968636822536157833859083, 392612195085541257880162554167589688969966669778919882786, 1309739940049905258498
]

private theorem localCoverage216 :
    indexedCliqueCoverage localPlan216 localIndex216 4433623794247 35183560385535 localTags216 = true := by decide +kernel

theorem localCovered216 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623794247 x) (upper : packedSubset x 35183560385535)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan216 localIndex216 localIndexSound216
    localCoverage216 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows216 kept (equal rfl ▸ correct) noClique absent

private def localKeys217 : List Nat := [4433623798295]

private def localRows217 : List SemanticReceipt := [(ofCompact SevenBitmap.row123 SevenBitmap.bank123 SevenBitmap.checked123)]

private theorem alignedRows217 :
    localRows217.map SemanticReceipt.core = localKeys217.map (fun c => c % 2^36) := by rfl

private def localPlan217 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[28]'(by decide), batch0[62]'(by decide),
  batch1[36]'(by decide), batch1[38]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide),
  batch1[58]'(by decide), batch2[10]'(by decide), batch2[16]'(by decide), batch3[54]'(by decide), batch4[23]'(by decide), batch4[35]'(by decide),
  batch6[31]'(by decide), batch6[36]'(by decide), batch7[0]'(by decide), batch7[1]'(by decide), batch7[20]'(by decide), batch7[44]'(by decide),
  batch8[13]'(by decide), batch11[15]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide), batch12[53]'(by decide), batch12[57]'(by decide),
  batch13[20]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch15[0]'(by decide), batch16[29]'(by decide), batch16[47]'(by decide),
  batch17[44]'(by decide), batch18[50]'(by decide), batch20[35]'(by decide), batch20[36]'(by decide), batch20[57]'(by decide), batch23[45]'(by decide),
  batch23[46]'(by decide), batch25[17]'(by decide), batch25[33]'(by decide), batch26[36]'(by decide), batch34[33]'(by decide), batch37[58]'(by decide),
  batch38[30]'(by decide), batch40[59]'(by decide), batch40[60]'(by decide), batch41[7]'(by decide), batch46[6]'(by decide), batch47[7]'(by decide),
  batch47[18]'(by decide), batch51[2]'(by decide), batch53[51]'(by decide), batch54[47]'(by decide), batch55[41]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys217.contains
  exactCore := true

private def localIndex217 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442213597719, 3, [4, 7, 8, 9], 19⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩, ⟨4433615417879, 3, [0, 4, 8, 9], 16⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433632580119, 3, [5, 6, 7, 8], 31⟩, ⟨4433648833055, 3, [4, 5, 8, 9], 27⟩, ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩,
  ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4435762893335, 3, [4, 7, 8], 26⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4437910635031, 3, [2, 5, 7, 8], 43⟩,
  ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442230374935, 3, [4, 6, 7, 8], 39⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩, ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩,
  ⟨4459393466903, 2, [4, 5, 6, 7, 8], 22⟩, ⟨22025801454103, 3, [4, 5, 8, 9], 19⟩, ⟨4433615417887, 3, [1, 4, 8, 9], 24⟩, ⟨4433615417911, 3, [0, 4, 8, 9], 24⟩, ⟨4433615680023, 3, [0, 4, 5, 8], 35⟩, ⟨4433623798303, 3, [4, 5, 8, 9], 16⟩,
  ⟨4433623798327, 3, [4, 5, 8, 9], 16⟩, ⟨4433640575511, 3, [4, 5, 8, 9], 24⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433657348631, 3, [0, 3, 8, 9], 27⟩, ⟨4435762897431, 3, [0, 4, 7, 8], 37⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩,
  ⟨4441165156887, 3, [4, 6, 7, 8], 27⟩, ⟨4450795278879, 3, [4, 5, 7, 8], 27⟩, ⟨4450795278903, 3, [4, 5, 7, 8], 27⟩, ⟨4450795541015, 3, [4, 5, 7, 8], 39⟩, ⟨4433640583703, 3, [4, 5, 6, 8], 27⟩, ⟨4433699172887, 3, [0, 4, 6, 8], 35⟩,
  ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4435762893335, 3, [4, 5, 8], 30⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433649357335, 3, [3, 5, 6, 8], 33⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound217 : checkSeedIndex localPlan217 localIndex217 = true :=
  index_of_summary_map localPlan217 (by decide +kernel)

private def localTags217 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395862823091478117698217684382906456499217034958969372705, 3639730985919905681353098423611253511551126444327371824, 2969248115626638266387063455698139494450092292224516135,
  2400589606345250387835607103080503361801156961973108768, 394815191040408143243038587206670382281363638664273264666, 392324850619183442838620400134966658327560544067664675092, 2969248110027757063384222011150231194044929333006831650,
  2496298964693560092793680290407884696253916475297955872, 392803789181408536330606722600570856219105737850000244767, 3448164658739854662753715032651046163324459491781578770, 392420707679426291596807652557161997564057272350209867813,
  397688599717927559916053196865625052418909746355666685964, 397299514276612271691109031194403472456838345315540799546, 2969248110027757063383897408405770058672683455062806554, 102683248932748774781606333184757204190809047564885753888,
  2490708720930769389053666663816560133728477651879658545, 397497056775310315855093656557163486808072078260309065759, 395006758828465407321945796145521184821998401406478450713, 392702034961701200433065786573279799759915493786782011418,
  2490341791983227038901606076878321754721805324687380480, 392803830103454376491865812660869148257180927089086300191, 394910973473191598222672735228222536496151284843846500378, 3256601254607680139049144342970379946981252692303810565,
  2969248110029157666940891025676938732084581818194919460, 1245159935465256268469759301190698683125324248509579296, 3639730985919905678927973802494165374348972149657763858, 392324859478757994379226827604843214551103826463499485223,
  394234530502567089291424133600430113574828642660675162161, 3256601254607680139049144347958483585304627485644230656, 2490341791984622176672751828595115643040205988982095908, 394623668558232610663741733061474742048751513258613014559,
  392606253990397082379418389884082905435939304982531215417, 3448164658739854662753715037578703934941952634623430656, 2298771080232755591003097642876382283548537537114935299, 395006757367565890111377243282365142360934235029561278489,
  394527884663880624624761384176430283559218270678029701166, 270854000656
]

private theorem localCoverage217 :
    indexedCliqueCoverage localPlan217 localIndex217 4433623798279 35183560389183 localTags217 = true := by decide +kernel

theorem localCovered217 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623798279 x) (upper : packedSubset x 35183560389183)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan217 localIndex217 localIndexSound217
    localCoverage217 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows217 kept (equal rfl ▸ correct) noClique absent

private def localKeys218 : List Nat := []

private def localRows218 : List SemanticReceipt := []

private theorem alignedRows218 :
    localRows218.map SemanticReceipt.core = localKeys218.map (fun c => c % 2^36) := by rfl

private def localPlan218 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide),
  batch1[55]'(by decide), batch1[58]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide), batch3[63]'(by decide), batch4[21]'(by decide),
  batch4[35]'(by decide), batch5[38]'(by decide), batch6[4]'(by decide), batch6[19]'(by decide), batch6[31]'(by decide), batch7[0]'(by decide),
  batch7[1]'(by decide), batch7[4]'(by decide), batch7[39]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide), batch12[50]'(by decide),
  batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch16[10]'(by decide), batch16[25]'(by decide), batch20[27]'(by decide),
  batch20[28]'(by decide), batch23[48]'(by decide), batch25[30]'(by decide), batch27[10]'(by decide), batch34[33]'(by decide), batch37[52]'(by decide),
  batch37[53]'(by decide), batch40[54]'(by decide), batch40[60]'(by decide), batch40[62]'(by decide), batch47[17]'(by decide), batch51[2]'(by decide),
  batch53[51]'(by decide), batch54[45]'(by decide), batch55[41]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys218.contains
  exactCore := true

private def localIndex218 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩,
  ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433623671575, 3, [0, 4, 8, 9], 28⟩, ⟨4433632060183, 3, [1, 3, 4, 8], 29⟩, ⟨4433632183063, 3, [4, 5, 8, 9], 24⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433648833055, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩, ⟨4433648833303, 3, [4, 5, 8, 9], 27⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩,
  ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4433615409951, 3, [4, 5, 8, 9], 24⟩,
  ⟨4433615409975, 3, [4, 5, 8, 9], 18⟩, ⟨4433623798551, 3, [4, 5, 8, 9], 18⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433682522903, 3, [0, 3, 4, 8], 31⟩, ⟨4435762897431, 3, [0, 4, 7, 8], 37⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩,
  ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4450795275039, 3, [1, 3, 7, 8], 25⟩, ⟨4450795278903, 3, [4, 5, 7, 8], 27⟩, ⟨4450795279127, 3, [4, 5, 7, 8], 29⟩, ⟨4433715942167, 3, [3, 4, 6, 8], 31⟩, ⟨4435762893335, 3, [4, 5, 8], 30⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433632314135, 3, [1, 4, 5, 8], 42⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound218 : checkSeedIndex localPlan218 localIndex218 = true :=
  index_of_summary_map localPlan218 (by decide +kernel)

private def localTags218 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 392995313125286399336589037588031252252214893480826241057, 3448164658739854662753715032954562416660171613079539712, 3160818821779622307883597637321779122947860187026821139,
  1820078232836726463841450041003039390296527430622642210, 394815191039672216588711824640106774756826066538750083096, 392803749720283111460247028185094719992502682785011011607, 2969248110027757063383897413356320847269072977461186586,
  395389884175763344069006591253074018763758254609890607136, 2394559359065967566777465709901234875779177045162590233, 395192347523250262995329231031835484330171145115253276698, 2490708720618557254826056306395048704244981830443861041,
  396156115869432970341696866936599763079773629924851580959, 394527843741344152756448878469137766141446960496026189849, 3256601254607680139049144342970379947022348051536941077, 3160818821779622329037015118222038358559105530885963812,
  10350348841875084358629286089378633774346945330218795042, 3160818821779622307883271846162057882137265992555626500, 3065036388862448289283083198767105910887275329688436770, 2490341883685286112702303934516737399011996356850090017,
  26441565174035645591383823418770565435266308847639199775, 392510473019092964325770993194886011111963133787135807508, 3448164658739854662753715037576285825046898939390595072, 2298771080232753889721070301185065889082675894012612625,
  394527842280355432565101780003991185290177792162072756249, 393282670653992127521300309053604441476885193091165786146, 63
]

private theorem localCoverage218 :
    indexedCliqueCoverage localPlan218 localIndex218 4433623798535 35183560389439 localTags218 = true := by decide +kernel

theorem localCovered218 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623798535 x) (upper : packedSubset x 35183560389439)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan218 localIndex218 localIndexSound218
    localCoverage218 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows218 kept (equal rfl ▸ correct) noClique absent

private def localKeys219 : List Nat := []

private def localRows219 : List SemanticReceipt := []

private theorem alignedRows219 :
    localRows219.map SemanticReceipt.core = localKeys219.map (fun c => c % 2^36) := by rfl

private def localPlan219 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch3[47]'(by decide), batch3[55]'(by decide), batch3[61]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide),
  batch6[2]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide), batch12[50]'(by decide), batch12[53]'(by decide),
  batch13[20]'(by decide), batch14[51]'(by decide), batch14[53]'(by decide), batch15[59]'(by decide), batch20[24]'(by decide), batch20[60]'(by decide),
  batch23[47]'(by decide), batch23[49]'(by decide), batch24[1]'(by decide), batch25[25]'(by decide), batch25[27]'(by decide), batch25[46]'(by decide),
  batch27[51]'(by decide), batch40[61]'(by decide), batch46[38]'(by decide), batch46[40]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys219.contains
  exactCore := true

private def localIndex219 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615409815, 3, [3, 4, 5, 8, 9], 28⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩,
  ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4433615409823, 3, [3, 4, 5, 8], 35⟩, ⟨4433615803063, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433623798415, 3, [3, 4, 5, 8], 35⟩, ⟨4433623802519, 2, [3, 4, 5, 6, 8], 32⟩, ⟨4433624191639, 3, [3, 4, 5, 8], 31⟩, ⟨4433648833207, 3, [3, 5, 6, 8], 27⟩, ⟨4433648833431, 3, [3, 5, 6, 8], 27⟩, ⟨4433648964247, 3, [3, 5, 6, 8], 27⟩,
  ⟨4433715942039, 3, [3, 4, 5, 6, 8], 39⟩, ⟨4450795278999, 2, [3, 4, 5, 7, 8], 23⟩, ⟨4433682514839, 3, [3, 4, 5, 6, 8], 41⟩, ⟨4433682514615, 2, [3, 4, 5, 6, 8], 28⟩
]

private theorem localIndexSound219 : checkSeedIndex localPlan219 localIndex219 = true :=
  index_of_summary_map localPlan219 (by decide +kernel)

private def localTags219 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 2490708719904929325027557019194348276285809605560303648, 2298771080231360433303913933569929341743536172311183391, 393378454547920396338956244453094446972536375311154675737,
  393947170141311307892044208186865408273442923622780571655, 478972085685111491739884559166383146672117772307271684, 392414692047788846272123596505689116787986962591989760013, 393091107249657852473043967628382430293440839284772376576,
  114088828377789558486443123445768346016131370520600
]

private theorem localCoverage219 :
    indexedCliqueCoverage localPlan219 localIndex219 4433623798407 35183560389567 localTags219 = true := by decide +kernel

theorem localCovered219 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623798407 x) (upper : packedSubset x 35183560389567)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan219 localIndex219 localIndexSound219
    localCoverage219 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows219 kept (equal rfl ▸ correct) noClique absent

private def localKeys220 : List Nat := []

private def localRows220 : List SemanticReceipt := []

private theorem alignedRows220 :
    localRows220.map SemanticReceipt.core = localKeys220.map (fun c => c % 2^36) := by rfl

private def localPlan220 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch45[34]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys220.contains
  exactCore := true

private def localIndex220 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433623798359, 3, [3, 4, 5, 8], 35⟩
]

private theorem localIndexSound220 : checkSeedIndex localPlan220 localIndex220 = true :=
  index_of_summary_map localPlan220 (by decide +kernel)

private def localTags220 : Array Nat :=
  #[
  103768288821696724594345512565977131355951233564679
]

private theorem localCoverage220 :
    indexedCliqueCoverage localPlan220 localIndex220 4433623798343 35183560389631 localTags220 = true := by decide +kernel

theorem localCovered220 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623798343 x) (upper : packedSubset x 35183560389631)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan220 localIndex220 localIndexSound220
    localCoverage220 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows220 kept (equal rfl ▸ correct) noClique absent

private def localKeys221 : List Nat := [4433623796247, 4433624058391, 4433624066583]

private def localRows221 : List SemanticReceipt := [(ofCompact SevenBitmap.row119 SevenBitmap.bank119 SevenBitmap.checked119), (ofCompact SevenBitmap.row151 SevenBitmap.bank151 SevenBitmap.checked151), (ofCompact SevenBitmap.row154 SevenBitmap.bank154 SevenBitmap.checked154)]

private theorem alignedRows221 :
    localRows221.map SemanticReceipt.core = localKeys221.map (fun c => c % 2^36) := by rfl

private def localPlan221 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch0[62]'(by decide),
  batch1[36]'(by decide), batch1[48]'(by decide), batch1[59]'(by decide), batch1[62]'(by decide), batch2[15]'(by decide), batch2[31]'(by decide),
  batch3[42]'(by decide), batch3[52]'(by decide), batch3[53]'(by decide), batch4[12]'(by decide), batch4[22]'(by decide), batch5[52]'(by decide),
  batch6[20]'(by decide), batch6[21]'(by decide), batch7[19]'(by decide), batch8[3]'(by decide), batch8[4]'(by decide), batch8[12]'(by decide),
  batch11[3]'(by decide), batch11[34]'(by decide), batch12[51]'(by decide), batch12[52]'(by decide), batch13[15]'(by decide), batch14[50]'(by decide),
  batch14[51]'(by decide), batch15[2]'(by decide), batch16[22]'(by decide), batch16[47]'(by decide), batch16[61]'(by decide), batch17[44]'(by decide),
  batch17[47]'(by decide), batch17[55]'(by decide), batch20[32]'(by decide), batch24[14]'(by decide), batch25[31]'(by decide), batch25[45]'(by decide),
  batch27[4]'(by decide), batch27[11]'(by decide), batch34[27]'(by decide), batch37[54]'(by decide), batch37[56]'(by decide), batch37[59]'(by decide),
  batch38[10]'(by decide), batch38[14]'(by decide), batch38[15]'(by decide), batch38[16]'(by decide), batch38[33]'(by decide), batch43[59]'(by decide),
  batch44[27]'(by decide), batch47[18]'(by decide), batch52[6]'(by decide), batch52[52]'(by decide), batch53[3]'(by decide), batch53[51]'(by decide),
  batch55[41]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys221.contains
  exactCore := true

private def localIndex221 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩,
  ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615415831, 3, [0, 3, 4, 8], 15⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615809047, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433624189463, 3, [3, 5, 6, 7, 8], 23⟩,
  ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4433682516503, 3, [3, 4, 8, 9], 19⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩,
  ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450795276815, 3, [4, 5, 7, 8], 27⟩, ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450862383639, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4459393466903, 2, [4, 5, 6, 7, 8], 22⟩,
  ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4433615415863, 3, [0, 3, 4, 8], 31⟩, ⟨4433624451607, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433648962071, 3, [0, 3, 8, 9], 23⟩,
  ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4433682524695, 2, [0, 3, 4, 8, 9], 22⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205473319, 3, [4, 7, 8], 26⟩, ⟨4442205473295, 3, [4, 7, 8], 30⟩, ⟨4442205479447, 3, [0, 4, 7], 30⟩,
  ⟨4442213597743, 3, [4, 6, 7, 8], 27⟩, ⟨4441139989007, 3, [4, 6, 7, 8], 29⟩, ⟨4441139989015, 3, [3, 4, 8, 9], 23⟩, ⟨4442213861895, 3, [0, 4, 8], 26⟩, ⟨4442247154199, 3, [3, 4, 6, 8], 25⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩,
  ⟨4433615677991, 3, [0, 3, 4, 8], 35⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4442213739031, 2, [0, 3, 4, 6, 8], 25⟩, ⟨4450795538983, 3, [3, 4, 7, 8], 39⟩, ⟨4450804058647, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound221 : checkSeedIndex localPlan221 localIndex221 = true :=
  index_of_summary_map localPlan221 (by decide +kernel)

private def localTags221 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393372517837571048303385370463787204075836583885421019169, 392324917848258760062579762125582424636322758630258574384, 394426096829769441733372041191325481930098273459950522403,
  394719408607624685881687157339196086314597762206214983739, 394719408608026101676977987074083045396381484062961762330, 392899615459016705203671713817170114348288002518722744375, 3160818821779622307883271846162133459602645479795003419,
  102683203626287221525272669174943270649197401016988074018, 2496298964024537396575874917548799584998328551386776625, 392803786258382962284721438660142378447653774819682418719, 3448164658739854662753715032651046163324459491783020563,
  393278236389873380748888154272938609633093173124648009765, 3256601254607680160306732363812469314075750103053832251, 2298771171532007114466434662423394295432882504172503076, 3927078284404075429324747538668223777602414632341471257,
  395485616916933623418314811539512900715103270859117953067, 2394559359065967566777466185279881736849119857885253679, 394719408607534259245242294926068688142006853236189757466, 394910974934135713861133071223198509690699097151765090346,
  3256601254607680139049144342970379948133329780572033049, 3160818821779622329047398444293343581107106686413045796, 1730100884513450260557951655109698241982351179952422946, 2490341791983227017628437837893517659920170256836198419,
  394336309567757659004601778712796091361205823136962969631, 396539245600834400223457747875724154416496087126712975386, 3448164658739854662753715032651046163324477023838146581, 3256601254607680139049468549587402678336236455911034883,
  1251158028615782634517137697836353419955179004576858148, 395772964124630055439023762742370021274419687436376539154, 392606253990397082379418389884082980921174623228410204192, 2490341791983227038823718534098334303611090190626459684,
  394336309567757657643472309682163474765213654319642968095, 396539248523837674885258391986235285021433595942248841242, 2969248110027757063383897408405693855172070454368276501, 2496322348050734350626256164453495013517602050241789984,
  394336281799226542911669182803459016537613146172820553759, 392606253990397082379418389884082905435939304982530232338, 3448164658739854662753715037578703381539067464792412160, 92166238309046711987364103738565574563658538684419
]

private theorem localCoverage221 :
    indexedCliqueCoverage localPlan221 localIndex221 4433623796231 35183560387135 localTags221 = true := by decide +kernel

theorem localCovered221 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623796231 x) (upper : packedSubset x 35183560387135)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan221 localIndex221 localIndexSound221
    localCoverage221 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows221 kept (equal rfl ▸ correct) noClique absent

private def localKeys222 : List Nat := [4433623796503]

private def localRows222 : List SemanticReceipt := [(ofCompact SevenBitmap.row121 SevenBitmap.bank121 SevenBitmap.checked121)]

private theorem alignedRows222 :
    localRows222.map SemanticReceipt.core = localKeys222.map (fun c => c % 2^36) := by rfl

private def localPlan222 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide),
  batch1[62]'(by decide), batch2[13]'(by decide), batch2[29]'(by decide), batch3[42]'(by decide), batch3[52]'(by decide), batch3[63]'(by decide),
  batch4[21]'(by decide), batch5[48]'(by decide), batch6[20]'(by decide), batch6[21]'(by decide), batch6[26]'(by decide), batch8[3]'(by decide),
  batch11[34]'(by decide), batch12[50]'(by decide), batch12[51]'(by decide), batch13[15]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide),
  batch14[54]'(by decide), batch15[2]'(by decide), batch16[2]'(by decide), batch16[25]'(by decide), batch17[47]'(by decide), batch17[55]'(by decide),
  batch20[32]'(by decide), batch20[33]'(by decide), batch24[0]'(by decide), batch24[14]'(by decide), batch24[42]'(by decide), batch25[23]'(by decide),
  batch26[36]'(by decide), batch27[4]'(by decide), batch27[6]'(by decide), batch34[27]'(by decide), batch37[53]'(by decide), batch37[56]'(by decide),
  batch38[10]'(by decide), batch38[12]'(by decide), batch41[24]'(by decide), batch43[59]'(by decide), batch47[18]'(by decide), batch52[48]'(by decide),
  batch53[51]'(by decide), batch54[27]'(by decide), batch55[41]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys222.contains
  exactCore := true

private def localIndex222 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩,
  ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433623925527, 3, [4, 7, 8, 9], 21⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩,
  ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩,
  ⟨4433615415863, 3, [0, 3, 4, 8], 31⟩, ⟨4433615416087, 3, [0, 3, 4, 8], 31⟩, ⟨4433624189719, 3, [3, 5, 6, 7, 8], 31⟩, ⟨4433624451607, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4433632062007, 3, [1, 4, 6, 8], 35⟩, ⟨4433648831255, 3, [0, 3, 8, 9], 23⟩,
  ⟨4433657348631, 3, [0, 3, 8, 9], 27⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4433682516759, 3, [3, 4, 6, 8], 27⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442205473295, 3, [4, 7, 8], 30⟩,
  ⟨4442213597743, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597967, 3, [4, 6, 7, 8], 27⟩, ⟨4450803532599, 3, [1, 3, 7, 8], 27⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4450795277079, 3, [0, 3, 7, 8], 25⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433624189495, 2, [3, 5, 6, 7, 8], 32⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound222 : checkSeedIndex localPlan222 localIndex222 = true :=
  index_of_summary_map localPlan222 (by decide +kernel)

private def localTags222 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393085174923658694142443180396196521103908070300011593761, 2975222819932607474492026226817007208199556274320376880, 394623595482526333099968020967931127925726317310647603238,
  3160818821779622307883271846162133699408911161919410195, 394048930116259762594311342823015464843989940859528544290, 394144718394648343956263942365836123227731044843967352836, 1819864762099022224145189625688127656399584079129088018,
  394527871509786062104192894278042659489048119470638825496, 392803749720439216676636742547085470020411221461580255251, 3065036388862362857052744228622944823603155658507227159, 2969248200904685523544866200701196567112911710345887777,
  393857346250993159330230349078045047661268165550298693664, 1724076483106915375838286525195541002666813375030366241, 394815215885243270477473677824046973028738144901875105811, 395102495863999591732589067714306928291454156776160890923,
  2969248110027757063384220743489959430126898652953251866, 2496316502356393418162117635052727913347210530825240608, 393953178374921488242696986036725230537597320054582542367, 3160818821779622307883271846162057882137283606482194446,
  3065036388863753952714574008271618143052676948748927010, 392612208239033704002193529895244003144913778410344546337, 394815191039715435852124068361404816851926810751021875219, 395006714892695473678941671025110033967477985581024481321,
  1819864762097626385865693128953589758202733282354335770, 394432064231452469712316401475949532028355342446339096600, 392803749720283111460247028185094719992502682845139046419, 3065036388862362857052744228567334217448509143226978326,
  2969248200904685523544866121471825127026989162790256673, 393857346250993159330152464625167025117712999589393530912, 270852034563
]

private theorem localCoverage222 :
    indexedCliqueCoverage localPlan222 localIndex222 4433623796487 35183560387391 localTags222 = true := by decide +kernel

theorem localCovered222 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623796487 x) (upper : packedSubset x 35183560387391)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan222 localIndex222 localIndexSound222
    localCoverage222 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows222 kept (equal rfl ▸ correct) noClique absent

private def localKeys223 : List Nat := [4433623796375, 4433623796631]

private def localRows223 : List SemanticReceipt := [(ofCompact SevenBitmap.row120 SevenBitmap.bank120 SevenBitmap.checked120), (ofCompact SevenBitmap.row122 SevenBitmap.bank122 SevenBitmap.checked122)]

private theorem alignedRows223 :
    localRows223.map SemanticReceipt.core = localKeys223.map (fun c => c % 2^36) := by rfl

private def localPlan223 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch1[36]'(by decide), batch1[62]'(by decide), batch2[12]'(by decide), batch2[13]'(by decide),
  batch2[28]'(by decide), batch3[42]'(by decide), batch3[55]'(by decide), batch4[31]'(by decide), batch5[47]'(by decide), batch5[59]'(by decide),
  batch5[61]'(by decide), batch5[63]'(by decide), batch7[19]'(by decide), batch8[1]'(by decide), batch8[12]'(by decide), batch10[52]'(by decide),
  batch10[55]'(by decide), batch11[13]'(by decide), batch12[50]'(by decide), batch12[52]'(by decide), batch14[51]'(by decide), batch14[53]'(by decide),
  batch15[59]'(by decide), batch20[20]'(by decide), batch23[44]'(by decide), batch23[49]'(by decide), batch24[0]'(by decide), batch25[22]'(by decide),
  batch27[4]'(by decide), batch41[26]'(by decide), batch46[23]'(by decide), batch46[27]'(by decide), batch46[38]'(by decide), batch53[51]'(by decide),
  batch54[27]'(by decide), batch55[41]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys223.contains
  exactCore := true

private def localIndex223 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩,
  ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615931927, 3, [3, 5, 7, 8, 9], 33⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682514583, 3, [3, 4, 5, 6, 8], 27⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4433615407775, 3, [3, 4, 5, 8], 35⟩, ⟨4433623796367, 3, [3, 5, 6, 8], 35⟩, ⟨4433623802519, 2, [3, 4, 5, 6, 8], 32⟩, ⟨4433624189719, 3, [3, 5, 6, 7, 8], 31⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4450803534487, 2, [3, 5, 6, 7, 8], 23⟩, ⟨4433657219991, 3, [3, 5, 6, 8], 31⟩, ⟨4433657350807, 3, [3, 5, 6, 8], 31⟩, ⟨4433682514839, 3, [3, 4, 5, 6, 8], 41⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4433624189495, 2, [3, 5, 6, 7, 8], 32⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound223 : checkSeedIndex localPlan223 localIndex223 = true :=
  index_of_summary_map localPlan223 (by decide +kernel)

private def localTags223 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 394144714010544855925695512742450618234775528548567355398, 3256601254607680139049144342970455395321657802217160735,
  394910945704236776478240120145534712265320112336587522084, 392989377875613554594007976640870482731843989762808610829, 389149747990851890156225259107497200736016978402611200, 2298771080231360411963252728277938890521672411676741658,
  3927078284404075429324747538668223777602414632341471257, 395294054974213875758408310343081125383763888476141649963, 7476941624540181183771779535316486174115708030948741143, 1440005996150114615300
]

private theorem localCoverage223 :
    indexedCliqueCoverage localPlan223 localIndex223 4433623796359 35183560387519 localTags223 = true := by decide +kernel

theorem localCovered223 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623796359 x) (upper : packedSubset x 35183560387519)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan223 localIndex223 localIndexSound223
    localCoverage223 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows223 kept (equal rfl ▸ correct) noClique absent

private def localKeys224 : List Nat := []

private def localRows224 : List SemanticReceipt := []

private theorem alignedRows224 :
    localRows224.map SemanticReceipt.core = localKeys224.map (fun c => c % 2^36) := by rfl

private def localPlan224 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch2[55]'(by decide), batch3[52]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide),
  batch5[60]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch8[3]'(by decide), batch10[53]'(by decide), batch12[50]'(by decide),
  batch12[52]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch15[60]'(by decide), batch20[17]'(by decide), batch20[18]'(by decide),
  batch20[19]'(by decide), batch21[16]'(by decide), batch23[41]'(by decide), batch23[43]'(by decide), batch23[44]'(by decide), batch26[26]'(by decide),
  batch38[11]'(by decide), batch45[32]'(by decide), batch46[37]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys224.contains
  exactCore := true

private def localIndex224 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩,
  ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433615407711, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407727, 3, [3, 4, 5, 8], 29⟩,
  ⟨4433615407735, 3, [3, 4, 5, 8], 35⟩, ⟨4433615931991, 3, [3, 5, 7, 8], 33⟩, ⟨4433623794263, 3, [3, 5, 8, 9], 27⟩, ⟨4433623796303, 3, [3, 5, 6, 8], 27⟩, ⟨4433623796367, 3, [3, 5, 6, 8], 35⟩, ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩,
  ⟨4442213597783, 2, [3, 4, 6, 7, 8], 24⟩, ⟨4433623796559, 3, [3, 5, 6, 8], 29⟩, ⟨4433682514519, 3, [3, 5, 6, 8], 39⟩
]

private theorem localIndexSound224 : checkSeedIndex localPlan224 localIndex224 = true :=
  index_of_summary_map localPlan224 (by decide +kernel)

private def localTags224 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 394815164732910361082212668240386010400520285756193767455, 2298771080231360411963249405663873950588915686966693911, 1819864762099019501849905808263129148768558697150021657,
  287435080216171986879343605204109170264088286489804824, 3160818821779622307883271846162057882137265992555692036, 394144692088020294260791828684912174230776198137072844834, 393091129080905459616680656596746248587927384569726242820,
  4405930526062884749646580399046271062854941373720760327, 3448164658739854662753715032651046163324459491512877061, 392516412652757802900606288697438447864553435197599649812, 1309739957543307055122
]

private theorem localCoverage224 :
    indexedCliqueCoverage localPlan224 localIndex224 4433623796295 35183560387583 localTags224 = true := by decide +kernel

theorem localCovered224 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623796295 x) (upper : packedSubset x 35183560387583)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan224 localIndex224 localIndexSound224
    localCoverage224 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows224 kept (equal rfl ▸ correct) noClique absent

private def localKeys225 : List Nat := []

private def localRows225 : List SemanticReceipt := []

private theorem alignedRows225 :
    localRows225.map SemanticReceipt.core = localKeys225.map (fun c => c % 2^36) := by rfl

private def localPlan225 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[20]'(by decide), batch0[24]'(by decide), batch0[27]'(by decide), batch0[62]'(by decide),
  batch1[48]'(by decide), batch1[58]'(by decide), batch2[15]'(by decide), batch3[42]'(by decide), batch3[49]'(by decide), batch3[52]'(by decide),
  batch4[22]'(by decide), batch4[35]'(by decide), batch6[20]'(by decide), batch6[21]'(by decide), batch6[26]'(by decide), batch8[3]'(by decide),
  batch11[3]'(by decide), batch11[34]'(by decide), batch12[51]'(by decide), batch12[52]'(by decide), batch13[15]'(by decide), batch14[50]'(by decide),
  batch14[51]'(by decide), batch15[2]'(by decide), batch16[22]'(by decide), batch16[47]'(by decide), batch17[44]'(by decide), batch17[47]'(by decide),
  batch17[51]'(by decide), batch17[55]'(by decide), batch20[37]'(by decide), batch20[57]'(by decide), batch24[2]'(by decide), batch25[31]'(by decide),
  batch25[45]'(by decide), batch27[4]'(by decide), batch34[27]'(by decide), batch37[45]'(by decide), batch37[53]'(by decide), batch37[56]'(by decide),
  batch37[58]'(by decide), batch38[10]'(by decide), batch38[14]'(by decide), batch38[30]'(by decide), batch40[60]'(by decide), batch41[7]'(by decide),
  batch47[18]'(by decide), batch52[6]'(by decide), batch53[51]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys225.contains
  exactCore := true

private def localIndex225 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615411735, 3, [3, 4, 8, 9], 16⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615809047, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩,
  ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450795276815, 3, [4, 5, 7, 8], 27⟩, ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4459393466903, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩,
  ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4433615419927, 3, [0, 3, 4, 8, 9], 40⟩, ⟨4433615680023, 3, [0, 4, 5, 8], 35⟩, ⟨4433624193559, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩,
  ⟨4433648962071, 3, [0, 3, 8, 9], 23⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205346327, 3, [3, 4, 8, 9], 23⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442205473295, 3, [4, 7, 8], 30⟩,
  ⟨4442205475351, 3, [4, 7, 8], 30⟩, ⟨4442213597743, 3, [4, 6, 7, 8], 27⟩, ⟨4441139989007, 3, [4, 6, 7, 8], 29⟩, ⟨4441165156887, 3, [4, 6, 7, 8], 27⟩, ⟨4450795278903, 3, [4, 5, 7, 8], 27⟩, ⟨4450795541015, 3, [4, 5, 7, 8], 39⟩,
  ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4442213739031, 2, [0, 3, 4, 6, 8], 25⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound225 : checkSeedIndex localPlan225 localIndex225 = true :=
  index_of_summary_map localPlan225 (by decide +kernel)

private def localTags225 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 102774549030640764709106365418281446945725969609504456737, 394336286183151638910922417269410094608279816508944814088, 396634997341414449897748636565689204908883539495962808339,
  3160818821779622307883271846162133736302399317928513557, 3065036388863749869222325099067522931624859687337590818, 393570019413308906121540710441284664923787474962068144161, 392324891541229288103902109838141974383485094433507180562,
  1819864762099029710357260623654831351922650165904740379, 394623655404093454819646127374609219245590329977640386584, 392899530691743334730284139236282364344387392656716795925, 3065036388862362857052744228604810936308936225181732888,
  2969248200926986609036148417749397508852555194281623585, 393857347712517098086896531825976505536837386024817590304, 3065036388862362857052744223633632370134420636311621645, 2969248201194602016778296680959169426909846263314907169,
  393665803308352223768848588942272920184407015727795601440, 395198276835303709786236464403503822614279640609625149444, 392510473019092964325770993194886086523409786862804996122, 1819864762099022224103649908890504525175404066217005087,
  396443464629485670449669120020188848661761740027878506520, 394815192501217073183026986565089649568209847965050081300, 3065036388862362857052744228568543143268123858301227033, 2969248201194602016788681036991751520927150401631944737,
  393857365250960460556708116162542426833288958352430268448, 3160818821779622307883271846162057882137265992821837828, 3065036388863753952610728071077951999901507768497209378, 392707989210337815250193588007191124139967999135667322913,
  394815150117669590586842358658229500796002260384910671891, 392324847696180168176814563727596992896141814331583303703, 21459114204057563222368270238816778391558
]

private theorem localCoverage225 :
    indexedCliqueCoverage localPlan225 localIndex225 4433623800327 35183560391231 localTags225 = true := by decide +kernel

theorem localCovered225 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623800327 x) (upper : packedSubset x 35183560391231)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan225 localIndex225 localIndexSound225
    localCoverage225 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows225 kept (equal rfl ▸ correct) noClique absent

private def localKeys226 : List Nat := []

private def localRows226 : List SemanticReceipt := []

private theorem alignedRows226 :
    localRows226.map SemanticReceipt.core = localKeys226.map (fun c => c % 2^36) := by rfl

private def localPlan226 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[24]'(by decide), batch0[27]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide),
  batch3[42]'(by decide), batch3[52]'(by decide), batch3[63]'(by decide), batch4[21]'(by decide), batch4[35]'(by decide), batch6[20]'(by decide),
  batch6[21]'(by decide), batch6[26]'(by decide), batch7[4]'(by decide), batch8[3]'(by decide), batch8[7]'(by decide), batch11[34]'(by decide),
  batch12[50]'(by decide), batch12[51]'(by decide), batch13[15]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide),
  batch15[2]'(by decide), batch16[2]'(by decide), batch16[25]'(by decide), batch17[47]'(by decide), batch17[51]'(by decide), batch17[55]'(by decide),
  batch20[29]'(by decide), batch20[33]'(by decide), batch24[2]'(by decide), batch24[44]'(by decide), batch26[47]'(by decide), batch26[48]'(by decide),
  batch27[4]'(by decide), batch34[27]'(by decide), batch37[52]'(by decide), batch37[53]'(by decide), batch37[56]'(by decide), batch37[58]'(by decide),
  batch38[10]'(by decide), batch38[12]'(by decide), batch38[22]'(by decide), batch40[60]'(by decide), batch40[62]'(by decide), batch43[59]'(by decide),
  batch47[17]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys226.contains
  exactCore := true

private def localIndex226 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433648833303, 3, [4, 5, 8, 9], 27⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩,
  ⟨4433615411991, 3, [3, 4, 8, 9], 24⟩, ⟨4433615416087, 3, [0, 3, 4, 8], 31⟩, ⟨4433624193559, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4433632066071, 3, [0, 4, 6, 8], 35⟩, ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4433665608247, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442205473295, 3, [4, 7, 8], 30⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩,
  ⟨4442213597743, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597967, 3, [4, 6, 7, 8], 27⟩, ⟨4442238765623, 3, [4, 6, 7, 8], 31⟩, ⟨4450795278903, 3, [4, 5, 7, 8], 27⟩, ⟨4450795279127, 3, [4, 5, 7, 8], 29⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩,
  ⟨4433715942167, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound226 : checkSeedIndex localPlan226 localIndex226 = true :=
  index_of_summary_map localPlan226 (by decide +kernel)

private def localTags226 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 2969248115626635544076204089694581192081028312209686561, 393474286671826428589799996692715018722717791768461508640, 392324847696180168176814563727596992894994504755530895392,
  393659844674742380969539753465248818171310257263116488730, 395288103648558223649650756075220826316319997117342224384, 3160818821779622307883271846162057882137283597892653089, 3065036388863760417965314816734154544901835580833529890,
  393468266747005976419143672239299840859704772630553952289, 392893596904309436540360579951673588407867818567941492771, 3448164658739854662753715037577494308143248489076887552, 478910704937024780236085826145139865398947647634542598,
  392414692047788846272123596505689116787986962591989760013, 3448164658739854662753715037590792861094172376346202140, 2394559359067356280374133794784457861385093162045607937, 395868770032896454187370591801070498319552983832543035418,
  394240499366398486781888861835030453388025231418978865167, 2969248110027757063383897408405769449926469804998201381, 2496313579308517265964412199008602674400259999879200800, 393761613509287676388110266251565708493454862246578487327,
  3256601254607680139049144342970379948129952145273978905, 3160818821779622329099322363608179732285594021813878820, 392995316047642954769645531090940944794761075409289478178, 3448164658739854662753715032651046163324459491512877061,
  3256601254607680139049468074185786448039626412767842305, 392612237468931247588501510758020428131072821600811286564, 394719369146343171787996431345891070753753440828268216339, 392324846234678530845911645523912160179858513192083918886,
  21459093434790897293747585628313845501957
]

private theorem localCoverage226 :
    indexedCliqueCoverage localPlan226 localIndex226 4433623800583 35183560391487 localTags226 = true := by decide +kernel

theorem localCovered226 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623800583 x) (upper : packedSubset x 35183560391487)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan226 localIndex226 localIndexSound226
    localCoverage226 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows226 kept (equal rfl ▸ correct) noClique absent

private def localKeys227 : List Nat := []

private def localRows227 : List SemanticReceipt := []

private theorem alignedRows227 :
    localRows227.map SemanticReceipt.core = localKeys227.map (fun c => c % 2^36) := by rfl

private def localPlan227 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch3[42]'(by decide), batch3[47]'(by decide), batch3[61]'(by decide), batch5[59]'(by decide), batch5[63]'(by decide),
  batch10[52]'(by decide), batch11[13]'(by decide), batch12[52]'(by decide), batch14[51]'(by decide), batch14[53]'(by decide), batch20[20]'(by decide),
  batch23[44]'(by decide), batch23[49]'(by decide), batch24[2]'(by decide), batch25[22]'(by decide), batch27[4]'(by decide), batch40[60]'(by decide),
  batch40[61]'(by decide), batch46[13]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys227.contains
  exactCore := true

private def localIndex227 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615409815, 3, [3, 4, 5, 8, 9], 28⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4433615407775, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433623796367, 3, [3, 5, 6, 8], 35⟩, ⟨4433623802519, 2, [3, 4, 5, 6, 8], 32⟩, ⟨4433624193559, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4450795278903, 3, [4, 5, 7, 8], 27⟩,
  ⟨4450795278999, 2, [3, 4, 5, 7, 8], 23⟩, ⟨4433648966295, 3, [3, 5, 6, 8], 35⟩
]

private theorem localIndexSound227 : checkSeedIndex localPlan227 localIndex227 = true :=
  index_of_summary_map localPlan227 (by decide +kernel)

private def localTags227 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 394139100382399048177967687394165500296262966433875558432, 3065036388862362857052744223633632371289611528886423557, 392707990671817147412159704647192466339252330501157027873,
  34709128866027880533896765747487010131982
]

private theorem localCoverage227 :
    indexedCliqueCoverage localPlan227 localIndex227 4433623800455 35183560391615 localTags227 = true := by decide +kernel

theorem localCovered227 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623800455 x) (upper : packedSubset x 35183560391615)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan227 localIndex227 localIndexSound227
    localCoverage227 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows227 kept (equal rfl ▸ correct) noClique absent

private def localKeys228 : List Nat := []

private def localRows228 : List SemanticReceipt := []

private theorem alignedRows228 :
    localRows228.map SemanticReceipt.core = localKeys228.map (fun c => c % 2^36) := by rfl

private def localPlan228 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[27]'(by decide), batch3[52]'(by decide), batch3[59]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch8[3]'(by decide),
  batch20[17]'(by decide), batch20[18]'(by decide), batch20[19]'(by decide), batch20[21]'(by decide), batch23[10]'(by decide), batch23[43]'(by decide),
  batch23[44]'(by decide), batch23[49]'(by decide), batch34[26]'(by decide), batch45[32]'(by decide), batch45[34]'(by decide), batch56[63]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys228.contains
  exactCore := true

private def localIndex228 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433615407711, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407727, 3, [3, 4, 5, 8], 29⟩, ⟨4433615407735, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407791, 3, [3, 4, 5, 8], 35⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433623796303, 3, [3, 5, 6, 8], 27⟩,
  ⟨4433623796367, 3, [3, 5, 6, 8], 35⟩, ⟨4433623802519, 2, [3, 4, 5, 6, 8], 32⟩, ⟨4435762760263, 3, [3, 6, 7], 28⟩, ⟨4433623796559, 3, [3, 5, 6, 8], 29⟩, ⟨4433623798359, 3, [3, 4, 5, 8], 35⟩, ⟨4433623804487, 3, [3, 4, 6, 8], 39⟩
]

private theorem localIndexSound228 : checkSeedIndex localPlan228 localIndex228 = true :=
  index_of_summary_map localPlan228 (by decide +kernel)

private def localTags228 : Array Nat :=
  #[
  2298771080231360411963249405661381351589760591733456903, 1251140490551527048108988917837431823571174904397692953, 392420628758026695005435217694260042467996200503403020306, 389135132973076958083330936058786624112484670754914309,
  392324849248313417944106387948942688607597364244281884677, 4405930526062884749646579928630263878486054986215133186, 7189584095587759512226257304694980874794102718748164101, 102
]

private theorem localCoverage228 :
    indexedCliqueCoverage localPlan228 localIndex228 4433623800391 35183560391679 localTags228 = true := by decide +kernel

theorem localCovered228 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623800391 x) (upper : packedSubset x 35183560391679)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan228 localIndex228 localIndexSound228
    localCoverage228 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows228 kept (equal rfl ▸ correct) noClique absent

private def localKeys229 : List Nat := []

private def localRows229 : List SemanticReceipt := []

private theorem alignedRows229 :
    localRows229.map SemanticReceipt.core = localKeys229.map (fun c => c % 2^36) := by rfl

private def localPlan229 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch3[42]'(by decide),
  batch3[45]'(by decide), batch3[52]'(by decide), batch4[14]'(by decide), batch5[47]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide),
  batch5[63]'(by decide), batch6[20]'(by decide), batch6[21]'(by decide), batch6[26]'(by decide), batch8[3]'(by decide), batch11[13]'(by decide),
  batch11[34]'(by decide), batch12[50]'(by decide), batch12[51]'(by decide), batch12[52]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide),
  batch14[54]'(by decide), batch15[2]'(by decide), batch16[2]'(by decide), batch16[22]'(by decide), batch16[25]'(by decide), batch20[20]'(by decide),
  batch20[21]'(by decide), batch20[34]'(by decide), batch23[10]'(by decide), batch23[44]'(by decide), batch25[22]'(by decide), batch25[24]'(by decide),
  batch26[47]'(by decide), batch26[48]'(by decide), batch27[4]'(by decide), batch27[7]'(by decide), batch37[52]'(by decide), batch37[53]'(by decide),
  batch37[57]'(by decide), batch38[22]'(by decide), batch38[23]'(by decide), batch40[58]'(by decide), batch44[24]'(by decide), batch45[33]'(by decide),
  batch52[5]'(by decide), batch54[23]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys229.contains
  exactCore := true

private def localIndex229 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩,
  ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩,
  ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450795276815, 3, [4, 5, 7, 8], 27⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4433615407775, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615407791, 3, [3, 4, 5, 8], 35⟩, ⟨4433615414807, 3, [0, 3, 4, 8], 35⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433623796367, 3, [3, 5, 6, 8], 35⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4433665608247, 3, [3, 4, 6, 8], 33⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩,
  ⟨4442205472279, 3, [4, 7, 8], 30⟩, ⟨4442238765623, 3, [4, 6, 7, 8], 31⟩, ⟨4442238764567, 3, [4, 6, 7, 8], 33⟩, ⟨4450795275799, 3, [4, 5, 7, 8], 27⟩, ⟨4433615406775, 3, [3, 4, 5, 8], 29⟩, ⟨4433623795351, 3, [3, 5, 6, 8], 27⟩,
  ⟨4441139987991, 3, [4, 6, 7, 8], 29⟩, ⟨4433623795607, 3, [3, 5, 6, 8], 29⟩
]

private theorem localIndexSound229 : checkSeedIndex localPlan229 localIndex229 = true :=
  index_of_summary_map localPlan229 (by decide +kernel)

private def localTags229 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925163302923, 396634988572537036586937018245536635824640106538527621139, 392324853542186717500426236542336323761283463100226670640, 2969248110027757063384221139630772407271045272068427780,
  2496296040865155476639680420570504275589189943552966688, 392612214085129457327358154938041458419140834272829505567, 3160818821779622307883271846162057882137283696676835342, 3065036388863761098535241193155312767892208346210762786,
  393091113096022602773669950929010070204585307242651320353, 396634988572514735841738487622395100106367458177021640723, 392324852080685080169523318338651491044990310345132544023, 1245159935465256268423027995628912791457476475850657796,
  392324846234678530845911645523912160178711485099598348306, 392414692047788846272123596505689192180981242094423511067, 2490341791983227038813333544234406968317514754386300928, 392612214085129450521830239347012445558006813907163807775,
  394048933039285330174821270270832433476791335963687059482, 1819864762097626364784643439009142771787455539832623107, 394623653942591816467896108408108996139183488026403209240, 392707968749068196387393753988463968541617105190515773459,
  3065036388862362857052744228573378846552774738588143640, 2969248200882384778346335656789032288923371146628431905, 393761563818187403945690418699652227706661465877215510560, 3256601254607680139049144342970379946981235082938748936,
  3160818821779622329218743686018183757310746661384159268, 395868761172208271114313885638477902125881918162546720802, 392324852080685080169523318338651491043843563723328524296, 392797815933005318486713183262476769237078253912451518492,
  478970624184877506300219836765291626556980370602201088, 392414692047788846272123596505689116787986962591989760013, 3448164658739854662753715037592001436425649514845179904, 1825827780636102440163681964798648469282640386605453313,
  396156121714926594337687174960555166396551816527027437592, 392707968748956692661401100872756289950253863228367048723, 4405930526062884749573887534921528641524746695455477785, 395677235858306417692526065000921300807825579498254696453,
  395964588911585686260570698657641445961042726092741808140, 383128271127734819595608114301219485925545913940054050, 393378486701491652156283317632925173225552264438552526894, 1245160026520601536578903090593503565755865998509543432,
  6892969823227244672903664373789
]

private theorem localCoverage229 :
    indexedCliqueCoverage localPlan229 localIndex229 4433623795207 35183560392703 localTags229 = true := by decide +kernel

theorem localCovered229 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623795207 x) (upper : packedSubset x 35183560392703)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan229 localIndex229 localIndexSound229
    localCoverage229 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows229 kept (equal rfl ▸ correct) noClique absent

private def localKeys230 : List Nat := [4433623728663, 4433623728695, 4433623736855, 4433624252951, 4433640505879, 4450803597847, 4450804122135]

private def localRows230 : List SemanticReceipt := [(ofCompact SevenBitmap.row90 SevenBitmap.bank90 SevenBitmap.checked90), (ofCompact SevenBitmap.row93 SevenBitmap.bank93 SevenBitmap.checked93), (ofCompact SevenBitmap.row104 SevenBitmap.bank104 SevenBitmap.checked104), (ofCompact SevenBitmap.row163 SevenBitmap.bank163 SevenBitmap.checked163), (ofCompact SevenBitmap.row300 SevenBitmap.bank300 SevenBitmap.checked300), (ofCompact SevenBitmap.row1177 SevenBitmap.bank1177 SevenBitmap.checked1177), (ofCompact SevenBitmap.row1180 SevenBitmap.bank1180 SevenBitmap.checked1180)]

private theorem alignedRows230 :
    localRows230.map SemanticReceipt.core = localKeys230.map (fun c => c % 2^36) := by rfl

private def localPlan230 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[62]'(by decide), batch1[14]'(by decide),
  batch1[23]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch1[59]'(by decide),
  batch1[61]'(by decide), batch1[62]'(by decide), batch2[10]'(by decide), batch2[21]'(by decide), batch2[27]'(by decide), batch2[32]'(by decide),
  batch2[35]'(by decide), batch2[37]'(by decide), batch5[50]'(by decide), batch5[53]'(by decide), batch6[59]'(by decide), batch7[16]'(by decide),
  batch7[35]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[60]'(by decide), batch8[15]'(by decide), batch8[26]'(by decide),
  batch8[31]'(by decide), batch8[37]'(by decide), batch11[4]'(by decide), batch11[9]'(by decide), batch11[22]'(by decide), batch11[37]'(by decide),
  batch13[19]'(by decide), batch14[51]'(by decide), batch14[57]'(by decide), batch16[47]'(by decide), batch20[51]'(by decide), batch23[32]'(by decide),
  batch23[56]'(by decide), batch23[59]'(by decide), batch24[5]'(by decide), batch24[15]'(by decide), batch24[54]'(by decide), batch25[13]'(by decide),
  batch25[40]'(by decide), batch25[55]'(by decide), batch26[29]'(by decide), batch26[41]'(by decide), batch41[34]'(by decide), batch46[5]'(by decide),
  batch46[8]'(by decide), batch53[51]'(by decide), batch53[56]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys230.contains
  exactCore := true

private def localIndex230 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩,
  ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩,
  ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801327127, 2, [4, 5, 6, 7, 9], 13⟩,
  ⟨22025801843223, 3, [0, 7, 8, 9], 15⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4433623990807, 3, [4, 5, 7, 8, 9], 33⟩, ⟨4433624195607, 2, [4, 5, 6, 7, 8], 29⟩, ⟨4433640964631, 3, [5, 7, 8, 9], 28⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩,
  ⟨4433657283095, 3, [3, 7, 8, 9], 19⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682457111, 2, [3, 4, 6, 7, 8], 26⟩, ⟨4433682973207, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433690837527, 3, [3, 6, 7, 8], 23⟩,
  ⟨4433699226135, 3, [3, 6, 7, 8], 27⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762831895, 3, [0, 4, 7], 32⟩, ⟨4435763085847, 3, [4, 5, 7], 30⟩, ⟨4435771212311, 3, [1, 7, 8], 28⟩,
  ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4433615610423, 3, [4, 5, 7, 8], 33⟩, ⟨4433623736887, 3, [4, 7, 8, 9], 23⟩,
  ⟨4433623990839, 3, [4, 5, 7, 8], 33⟩, ⟨4433623998999, 2, [4, 5, 6, 7, 8], 31⟩, ⟨4433624252983, 3, [5, 7, 8, 9], 23⟩, ⟨4433624515095, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632379415, 3, [4, 5, 7, 8], 40⟩, ⟨4433640505911, 3, [4, 5, 8, 9], 24⟩,
  ⟨4433648902679, 2, [3, 4, 6, 8], 28⟩, ⟨4433649418807, 3, [3, 5, 7, 8], 29⟩, ⟨4433657283127, 3, [3, 6, 7, 8], 27⟩, ⟨4433657807383, 3, [3, 5, 6, 7, 8], 41⟩, ⟨4450803597879, 3, [1, 3, 7, 8], 27⟩, ⟨4433640514103, 3, [4, 6, 7, 8], 31⟩,
  ⟨4433641030199, 3, [5, 6, 7, 8], 31⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨22025801843223, 3, [4, 5, 7, 9], 19⟩
]

private theorem localIndexSound230 : checkSeedIndex localPlan230 localIndex230 = true :=
  index_of_summary_map localPlan230 (by decide +kernel)

private def localTags230 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102678795737349031522071366861487798339610118724438458402, 3927078284404075429324747543578955646950096028358870065, 395964521773565697335588839241040033982892051315200622635,
  3065036388863760077781603120679489792124775265688817700, 395773015367930476481585562349098468019578092329533308961, 3735513418747962489246745536482261419576510792905723939, 393569998952219079876369201485607903195449787064324259880,
  3065036388862362857053069222522609114277886506585034752, 394042984636699874678917147288165464343669782251376345121, 3831295851576018959288664476113009399100476872318846000, 392324863863262906031658407116441555700405382177981399081,
  3448164658739854662753715032651122220405747712012849159, 2490341791983227038932757560426115640348910644405211158, 395773015367729776559297899975548564637174565466953220127, 3065036388862362857052744223633708519458436562045636642,
  393947203665395756625269750598968570019693611056239869985, 394910979318618338039513751893217361820694338317612811312, 395964533465288886954704587757711315782254335193505140784, 2490341791983227017628437842891292869657259705377034276,
  4214425582865943753947872057650424778259874019039772703, 395773013907387771194203884049897545453535319558546522159, 3448164658739854662753715032651121759243320816769306656, 2969248110027757084683024279469321205679396971056468015,
  397018150457377292597866964609936248548212053918997348384, 3448164658739854662753715032651046163324459491783217206, 6044862585580449877825653100307713017828679637536809
]

private theorem localCoverage230 :
    indexedCliqueCoverage localPlan230 localIndex230 4433623728647 35183560319543 localTags230 = true := by decide +kernel

theorem localCovered230 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623728647 x) (upper : packedSubset x 35183560319543)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan230 localIndex230 localIndexSound230
    localCoverage230 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows230 kept (equal rfl ▸ correct) noClique absent

private def localKeys231 : List Nat := [4433623728655, 4433623728671, 4433623728687]

private def localRows231 : List SemanticReceipt := [(ofCompact SevenBitmap.row89 SevenBitmap.bank89 SevenBitmap.checked89), (ofCompact SevenBitmap.row91 SevenBitmap.bank91 SevenBitmap.checked91), (ofCompact SevenBitmap.row92 SevenBitmap.bank92 SevenBitmap.checked92)]

private theorem alignedRows231 :
    localRows231.map SemanticReceipt.core = localKeys231.map (fun c => c % 2^36) := by rfl

private def localPlan231 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[36]'(by decide),
  batch1[45]'(by decide), batch1[47]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[17]'(by decide),
  batch2[33]'(by decide), batch5[46]'(by decide), batch5[49]'(by decide), batch5[54]'(by decide), batch6[58]'(by decide), batch7[21]'(by decide),
  batch7[34]'(by decide), batch13[18]'(by decide), batch14[41]'(by decide), batch14[50]'(by decide), batch14[56]'(by decide), batch16[51]'(by decide),
  batch17[47]'(by decide), batch17[53]'(by decide), batch17[54]'(by decide), batch24[3]'(by decide), batch24[4]'(by decide), batch25[19]'(by decide),
  batch41[32]'(by decide), batch41[33]'(by decide), batch41[42]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys231.contains
  exactCore := true

private def localIndex231 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450795209231, 3, [5, 7, 8, 9], 21⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩,
  ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433623736847, 3, [3, 4, 7, 8], 33⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433624252943, 3, [5, 7, 8, 9], 19⟩, ⟨4433640505871, 3, [4, 5, 8, 9], 24⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩,
  ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502343205391, 3, [5, 6, 7, 8], 23⟩, ⟨4433624252959, 3, [3, 5, 7, 8], 23⟩, ⟨4433624252975, 3, [3, 5, 7, 8], 23⟩, ⟨4433641030159, 3, [5, 6, 7, 8], 31⟩,
  ⟨4450803597855, 3, [5, 7, 8], 25⟩, ⟨4450803597871, 3, [5, 7, 8], 25⟩, ⟨4450804122127, 3, [3, 5, 7, 8], 31⟩
]

private theorem localIndexSound231 : checkSeedIndex localPlan231 localIndex231 = true :=
  index_of_summary_map localPlan231 (by decide +kernel)

private def localTags231 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 103349243627519899867950360833871244391536725799934951460, 392612193624061926398787131422742783972543633809363046411, 394432059847527381858722579959713451041839644922451922962,
  3448164658739854662753715032651046164477117049172398099, 393953125760483429620091555041595523673899705973996912677, 3160818821779622307883271846162057882137283619367817245, 103257890915613567178059967513809469309337447843739467810,
  394048906731787547673749336245280116213048985917865002039, 394144715472046490874704617340366527292492644475062583321, 395294095805605796612675113845192090672256469486478233604, 1819864762097626385881270891054697933640895307420209172,
  3831295851576018959288342646390428755272122105245270040, 392324856555754701342157600576220917078468942122378264617, 3256601254607680139049144347914961813069887615345692702, 2490341791984620495111066371050988519379575364136206372,
  395102517877133463047061941290314548186358938539934089247, 270852231182
]

private theorem localCoverage231 :
    indexedCliqueCoverage localPlan231 localIndex231 4433623728655 35183560319551 localTags231 = true := by decide +kernel

theorem localCovered231 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623728655 x) (upper : packedSubset x 35183560319551)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan231 localIndex231 localIndexSound231
    localCoverage231 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows231 kept (equal rfl ▸ correct) noClique absent

private def localKeys232 : List Nat := [4433623728911, 4433623728919, 4433623728927, 4433623728943, 4433623728951]

private def localRows232 : List SemanticReceipt := [(ofCompact SevenBitmap.row95 SevenBitmap.bank95 SevenBitmap.checked95), (ofCompact SevenBitmap.row96 SevenBitmap.bank96 SevenBitmap.checked96), (ofCompact SevenBitmap.row97 SevenBitmap.bank97 SevenBitmap.checked97), (ofCompact SevenBitmap.row98 SevenBitmap.bank98 SevenBitmap.checked98), (ofCompact SevenBitmap.row99 SevenBitmap.bank99 SevenBitmap.checked99)]

private theorem alignedRows232 :
    localRows232.map SemanticReceipt.core = localKeys232.map (fun c => c % 2^36) := by rfl

private def localPlan232 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[36]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch1[62]'(by decide), batch2[6]'(by decide),
  batch2[8]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide), batch2[17]'(by decide), batch2[27]'(by decide), batch2[29]'(by decide),
  batch2[33]'(by decide), batch3[31]'(by decide), batch3[32]'(by decide), batch3[63]'(by decide), batch4[21]'(by decide), batch5[49]'(by decide),
  batch5[54]'(by decide), batch6[10]'(by decide), batch6[11]'(by decide), batch6[34]'(by decide), batch7[21]'(by decide), batch7[34]'(by decide),
  batch7[39]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch12[41]'(by decide),
  batch13[14]'(by decide), batch14[41]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch14[56]'(by decide),
  batch16[10]'(by decide), batch16[43]'(by decide), batch16[51]'(by decide), batch17[47]'(by decide), batch17[53]'(by decide), batch17[54]'(by decide),
  batch23[56]'(by decide), batch23[57]'(by decide), batch24[3]'(by decide), batch24[4]'(by decide), batch24[5]'(by decide), batch24[9]'(by decide),
  batch24[58]'(by decide), batch25[30]'(by decide), batch26[29]'(by decide), batch26[31]'(by decide), batch26[41]'(by decide), batch40[39]'(by decide),
  batch40[40]'(by decide), batch41[2]'(by decide), batch41[10]'(by decide), batch41[24]'(by decide), batch41[41]'(by decide), batch45[57]'(by decide),
  batch53[51]'(by decide), batch53[53]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys232.contains
  exactCore := true

private def localIndex232 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩,
  ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩,
  ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433615348503, 3, [4, 7, 8, 9], 28⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩,
  ⟨4433624252943, 3, [5, 7, 8, 9], 19⟩, ⟨4433632117519, 3, [4, 5, 8, 9], 24⟩, ⟨4433632117527, 3, [4, 5, 8, 9], 24⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩,
  ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450803532567, 3, [0, 3, 7, 8], 21⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502343205391, 3, [5, 6, 7, 8], 23⟩,
  ⟨4433623990839, 3, [4, 5, 7, 8], 33⟩, ⟨4433623991063, 3, [4, 5, 7, 8], 31⟩, ⟨4433624252959, 3, [3, 5, 7, 8], 23⟩, ⟨4433624252975, 3, [3, 5, 7, 8], 23⟩, ⟨4433624252983, 3, [5, 7, 8, 9], 23⟩, ⟨4433624253207, 3, [5, 7, 8, 9], 17⟩,
  ⟨4433632576271, 3, [5, 6, 7, 8], 31⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433657283127, 3, [3, 6, 7, 8], 27⟩, ⟨4433657283351, 3, [3, 6, 7, 8], 23⟩, ⟨4433657807383, 3, [3, 5, 6, 7, 8], 41⟩, ⟨4450795209503, 3, [1, 3, 7, 8], 25⟩,
  ⟨4450795209519, 3, [1, 3, 7, 8], 25⟩, ⟨4450795209487, 3, [5, 7, 8, 9], 23⟩, ⟨4450795733775, 3, [3, 5, 7, 8], 25⟩, ⟨4450803532599, 3, [1, 3, 7, 8], 27⟩, ⟨4450804056855, 3, [3, 5, 7, 8], 29⟩, ⟨4433632125703, 3, [3, 4, 7, 8], 33⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound232 : checkSeedIndex localPlan232 localIndex232 = true :=
  index_of_summary_map localPlan232 (by decide +kernel)

private def localTags232 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393947203665395756625269750598968570019693611056239869985, 392324859479693225394472055748366607353983486296895587376, 396156093947665244959575597787599481565104664625623076904,
  392324882772219464118484600616032978085786994124727128100, 3160818821779622307883271851127192040571541164046946310, 392420722294442664921813209569096929469668905397180956706, 1819864854245706829230440921219865492486051844237299722,
  396156145098952798097498837717343295661197672225544142872, 2394559359065967566777466581424321546812327339063644196, 4118641688536249953008549040915959535464155373025296410, 396060394819183060270792931776497185008795006045669752876,
  3065036388862362878357063866947663426756755558670340132, 2304773559091041074661825437255794259348217701236604961, 395772967139580684802712093104117134027818674607183495193, 3065036388862362857052744223633708574793320908942413857,
  398550688381768362286514883736971951785348381179576975393, 3065036388862362857052744223633632370134420636575272982, 394042984636699874678917147288165464343669782251376345121, 395677238781978719474267244667244555377651192921010406454,
  396826586962011375309009326804602178596384020627321982980, 3160818821779622307883271851125982579787904143699021868, 395868831416099020771497184985817533122067829831141425186, 2394559359065967566777466422969205241181482021418176547,
  4118641688536249953008549040915959535464155373025296410, 396251952378289917579082404712083048119663883420039053356, 394713435359087679559661117046414580564569417678489653283, 3065036388862362857053069539402617602356294145958219821,
  397497058236254425028262038045844091971179264362386948129, 3160818821779622307883271846162057882137265992822362135, 103257898223121753832574558532233632890752546123402182690, 395102497416132851708471649529557462612565525873667474487,
  395677234396559456192404559602271743053670872051091111961, 397107959641690630900846034276336938662819368789080215556, 92166372119983314875094731713163759587453755396096
]

private theorem localCoverage232 :
    indexedCliqueCoverage localPlan232 localIndex232 4433623728903 35183560319807 localTags232 = true := by decide +kernel

theorem localCovered232 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623728903 x) (upper : packedSubset x 35183560319807)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan232 localIndex232 localIndexSound232
    localCoverage232 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows232 kept (equal rfl ▸ correct) noClique absent

private def localKeys233 : List Nat := [4433623728791]

private def localRows233 : List SemanticReceipt := [(ofCompact SevenBitmap.row94 SevenBitmap.bank94 SevenBitmap.checked94)]

private theorem alignedRows233 :
    localRows233.map SemanticReceipt.core = localKeys233.map (fun c => c % 2^36) := by rfl

private def localPlan233 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[13]'(by decide), batch0[21]'(by decide),
  batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide), batch1[36]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide),
  batch1[49]'(by decide), batch1[62]'(by decide), batch2[12]'(by decide), batch2[28]'(by decide), batch3[55]'(by decide), batch4[27]'(by decide),
  batch5[47]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[9]'(by decide), batch6[33]'(by decide), batch7[34]'(by decide),
  batch7[35]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch8[15]'(by decide), batch8[28]'(by decide),
  batch8[37]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[5]'(by decide), batch11[37]'(by decide), batch12[39]'(by decide),
  batch13[14]'(by decide), batch13[19]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[52]'(by decide), batch14[53]'(by decide),
  batch15[59]'(by decide), batch19[27]'(by decide), batch19[28]'(by decide), batch23[15]'(by decide), batch23[16]'(by decide), batch23[17]'(by decide),
  batch23[33]'(by decide), batch24[8]'(by decide), batch26[29]'(by decide), batch26[31]'(by decide), batch26[41]'(by decide), batch27[39]'(by decide),
  batch41[36]'(by decide), batch45[37]'(by decide), batch45[38]'(by decide), batch52[63]'(by decide), batch53[51]'(by decide), batch53[58]'(by decide),
  batch53[59]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys233.contains
  exactCore := true

private def localIndex233 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340175, 3, [3, 7, 8, 9], 21⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩,
  ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632117399, 3, [3, 4, 5, 8], 27⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433657283095, 3, [3, 7, 8, 9], 19⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682973207, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433699160727, 2, [3, 4, 5, 6, 8], 26⟩,
  ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762823831, 3, [2, 3, 7], 26⟩, ⟨4435771212311, 3, [1, 7, 8], 28⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4433615340207, 3, [3, 7, 8, 9], 27⟩, ⟨4433615340191, 3, [3, 7, 8, 9], 27⟩, ⟨4433623728823, 3, [3, 7, 8, 9], 23⟩, ⟨4433623728783, 3, [3, 7, 8, 9], 27⟩, ⟨4433623729047, 3, [3, 7, 8, 9], 17⟩,
  ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433624253079, 3, [3, 5, 7, 8, 9], 33⟩, ⟨4433657283127, 3, [3, 6, 7, 8], 27⟩, ⟨4433657283351, 3, [3, 6, 7, 8], 23⟩, ⟨4433657807383, 3, [3, 5, 6, 7, 8], 41⟩, ⟨4433690837655, 3, [3, 6, 7, 8], 27⟩,
  ⟨4450803597975, 2, [3, 5, 7, 8, 9], 22⟩, ⟨4433624253111, 3, [3, 5, 7, 8], 31⟩, ⟨4433624253335, 3, [3, 5, 7, 8], 27⟩, ⟨4450803532695, 3, [3, 5, 7, 8], 29⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433615864479, 3, [3, 5, 7, 8], 37⟩,
  ⟨4433615864495, 3, [3, 5, 7, 8], 37⟩
]

private theorem localIndexSound233 : checkSeedIndex localPlan233 localIndex233 = true :=
  index_of_summary_map localPlan233 (by decide +kernel)

private def localTags233 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 396251864688391000162968334177816009455144614162710138895, 3735513418747962489246745536482261419576528505350983717,
  2490341883462282744178094257268445660990547279138656280, 397012178670386512847198637587140044338843197576765575189, 396922357793837073889637823602827786459512529270440464384, 396629054785170040632609050830352467042938495177994665997,
  394144721318231454986056310817618101529578560101236215808, 2969248110027757063383897408405693854016615863949463607, 394527817434403895691003445413233183898141001326551695392, 3065036388862362857052744223633632371286796787709448198,
  392899564306237776140595996359913038208564446978937847841, 3065036388862362857052744223633632370134438224465301521, 392899564306237776140595996201456712958675124382312038433, 2298771080231360411963252728277938890521672317455896593,
  3927078284404075429324747538668223777602414632341471257, 394910977857785724085507314490050035791683132588840521775, 395389888560424357194581659353103386205904533018256539674, 394048931578385820790939275930569732803463058957081514011,
  3065036388862362857052744223633632370134420636310573104, 392899564306237776140595996359913038208565291403867979809, 3160818821779622307883271846162057882137283576417554449, 398071711911489127994959738751944298375848354974968053794,
  3160818821779622307883271846162057882137265992821313541, 397975930940185009941312342062744986200229576826056605730, 335276085253
]

private theorem localCoverage233 :
    indexedCliqueCoverage localPlan233 localIndex233 4433623728775 35183560319935 localTags233 = true := by decide +kernel

theorem localCovered233 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623728775 x) (upper : packedSubset x 35183560319935)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan233 localIndex233 localIndexSound233
    localCoverage233 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows233 kept (equal rfl ▸ correct) noClique absent

private def localKeys234 : List Nat := []

private def localRows234 : List SemanticReceipt := []

private theorem alignedRows234 :
    localRows234.map SemanticReceipt.core = localKeys234.map (fun c => c % 2^36) := by rfl

private def localPlan234 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide),
  batch1[10]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide),
  batch2[17]'(by decide), batch2[55]'(by decide), batch3[2]'(by decide), batch3[4]'(by decide), batch3[30]'(by decide), batch3[55]'(by decide),
  batch3[56]'(by decide), batch4[2]'(by decide), batch4[27]'(by decide), batch5[40]'(by decide), batch5[41]'(by decide), batch5[59]'(by decide),
  batch5[60]'(by decide), batch6[8]'(by decide), batch7[21]'(by decide), batch7[34]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide),
  batch10[52]'(by decide), batch10[53]'(by decide), batch12[39]'(by decide), batch12[41]'(by decide), batch13[14]'(by decide), batch13[18]'(by decide),
  batch13[19]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[52]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide),
  batch14[56]'(by decide), batch14[57]'(by decide), batch15[59]'(by decide), batch15[60]'(by decide), batch17[47]'(by decide), batch17[48]'(by decide),
  batch19[27]'(by decide), batch20[62]'(by decide), batch21[0]'(by decide), batch23[14]'(by decide), batch23[16]'(by decide), batch24[6]'(by decide),
  batch24[7]'(by decide), batch26[30]'(by decide), batch40[38]'(by decide), batch41[35]'(by decide), batch45[36]'(by decide), batch53[52]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys234.contains
  exactCore := true

private def localIndex234 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩,
  ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340127, 3, [3, 7, 8, 9], 27⟩, ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩, ⟨4433623728719, 3, [3, 7, 8, 9], 17⟩, ⟨4433623728727, 3, [3, 7, 8, 9], 27⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩,
  ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩,
  ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433615340207, 3, [3, 7, 8, 9], 27⟩, ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433623728751, 3, [3, 7, 8, 9], 23⟩, ⟨4433623728783, 3, [3, 7, 8, 9], 27⟩, ⟨4433624253007, 3, [3, 5, 7, 8], 29⟩,
  ⟨4433624253015, 3, [3, 5, 7, 8], 35⟩, ⟨4433657283159, 3, [3, 6, 7, 8], 35⟩, ⟨4450795143791, 3, [1, 3, 7, 8], 27⟩, ⟨4450803597903, 3, [3, 5, 7, 8], 39⟩, ⟨4433624253039, 3, [3, 5, 7, 8], 33⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩
]

private theorem localIndexSound234 : checkSeedIndex localPlan234 localIndex234 = true :=
  index_of_summary_map localPlan234 (by decide +kernel)

private def localTags234 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 395102538338892323542401615944344306137548458144152158239, 2969248110027757063383897408405769560611156548000419895, 397592839208182974836519611177363185728040976133996478496,
  2490341791983227017628437837893517659908629791381786648, 393378453086551183272893938168376642463233062722701623327, 397395285108727874493351155480813665546928936480617861130, 3160818821779622307883271846162057882137283632253046809,
  397880177737501203134757028379598432865182123038030954530, 3160818821779622307883271846162057882137265992822165523, 397018147534262503321027539973135506401088356661349056546, 2394559359065967566777140790297240270102682613891010578,
  395294104666116976048728899270827871290433184978599608346, 2490341791983227017628437842855025039736751370448343069, 395006757367543602296945323404163560579416650662939721759, 2394559359065967566777140790246541110720451931872432183,
  394330318781513200512502660829063435414385604359025000474, 394910936935070853741932870788289285004648896686677820471, 1724076483106940216477033792582305162003747877854646297, 396634988572715442548525263230668921570821293430575464467,
  287354607644008430059509496840718938794472069507649573, 3160818821779622307883271846162057882137265992555692036, 397497052391407522962012361391239724699404996477062479906, 3256601254607680139049144342970379946981235082937569298,
  393953194451484110581507539824681776997795319690877141028, 3160818821779622307883271846162057882137265992552943629, 394240468674908695816286561174503478744079642371255697442, 3256601254607680139049144342970379946981235082936782850,
  392516491573489413992018431761785598123939632958395121700, 304947597313
]

private theorem localCoverage234 :
    indexedCliqueCoverage localPlan234 localIndex234 4433623728711 35183560319999 localTags234 = true := by decide +kernel

theorem localCovered234 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623728711 x) (upper : packedSubset x 35183560319999)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan234 localIndex234 localIndexSound234
    localCoverage234 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows234 kept (equal rfl ▸ correct) noClique absent

private def localKeys235 : List Nat := [4433623732759]

private def localRows235 : List SemanticReceipt := [(ofCompact SevenBitmap.row102 SevenBitmap.bank102 SevenBitmap.checked102)]

private theorem alignedRows235 :
    localRows235.map SemanticReceipt.core = localKeys235.map (fun c => c % 2^36) := by rfl

private def localPlan235 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[28]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide),
  batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch1[58]'(by decide), batch2[10]'(by decide),
  batch2[16]'(by decide), batch3[22]'(by decide), batch3[23]'(by decide), batch3[24]'(by decide), batch4[6]'(by decide), batch4[23]'(by decide),
  batch5[39]'(by decide), batch5[45]'(by decide), batch5[46]'(by decide), batch6[16]'(by decide), batch6[36]'(by decide), batch7[9]'(by decide),
  batch7[10]'(by decide), batch7[20]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[60]'(by decide), batch8[13]'(by decide),
  batch8[26]'(by decide), batch8[37]'(by decide), batch11[4]'(by decide), batch11[9]'(by decide), batch11[35]'(by decide), batch11[37]'(by decide),
  batch12[46]'(by decide), batch12[61]'(by decide), batch13[17]'(by decide), batch14[34]'(by decide), batch14[51]'(by decide), batch14[57]'(by decide),
  batch16[18]'(by decide), batch16[29]'(by decide), batch16[46]'(by decide), batch16[47]'(by decide), batch16[60]'(by decide), batch17[47]'(by decide),
  batch17[51]'(by decide), batch18[48]'(by decide), batch19[61]'(by decide), batch20[48]'(by decide), batch23[58]'(by decide), batch24[10]'(by decide),
  batch24[49]'(by decide), batch25[19]'(by decide), batch25[33]'(by decide), batch25[37]'(by decide), batch26[41]'(by decide), batch40[44]'(by decide),
  batch47[9]'(by decide), batch53[51]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys235.contains
  exactCore := true

private def localIndex235 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩,
  ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩, ⟨4433615344159, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344175, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344183, 3, [4, 5, 8, 9], 18⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩,
  ⟨4433623675415, 3, [0, 4, 8, 9], 16⟩, ⟨4433623732751, 3, [4, 5, 8, 9], 24⟩, ⟨4433623736847, 3, [3, 4, 7, 8], 33⟩, ⟨4433632121367, 3, [4, 5, 8, 9], 24⟩, ⟨4433632580119, 3, [5, 6, 7, 8], 31⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433648898583, 2, [3, 4, 5, 8, 9], 21⟩, ⟨4433649357335, 3, [5, 6, 7, 8], 29⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682457111, 2, [3, 4, 6, 7, 8], 26⟩, ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩,
  ⟨4433690837527, 3, [3, 6, 7, 8], 23⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762831895, 3, [0, 4, 7], 32⟩, ⟨4435771150871, 3, [1, 4, 8], 26⟩, ⟨4435771212311, 3, [1, 7, 8], 28⟩,
  ⟨4436836569615, 3, [3, 5, 8], 27⟩, ⟨4437910770199, 3, [3, 5, 7, 8], 39⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4450795213327, 3, [4, 5, 7, 8], 39⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩, ⟨4450803536407, 2, [4, 5, 7, 8, 9], 21⟩, ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450862318103, 2, [2, 3, 6, 7, 8], 22⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩,
  ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨22025801388567, 2, [3, 4, 7, 8, 9], 14⟩, ⟨4433615352375, 3, [4, 7, 8, 9], 28⟩, ⟨4433615606327, 3, [4, 5, 7, 8], 33⟩, ⟨4433623994903, 3, [4, 5, 7, 8], 33⟩, ⟨4433624257039, 3, [3, 5, 7, 8], 23⟩,
  ⟨4433632129543, 3, [3, 4, 7, 8], 33⟩, ⟨4433641030159, 3, [5, 6, 7, 8], 31⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433648898615, 3, [3, 6, 7, 8], 27⟩, ⟨4433657807383, 3, [3, 5, 6, 7, 8], 41⟩, ⟨4450795213367, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433699230215, 3, [0, 3, 6, 8], 29⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound235 : checkSeedIndex localPlan235 localIndex235 = true :=
  index_of_summary_map localPlan235 (by decide +kernel)

private def localTags235 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 397012194747127534341986444653269188386931089300607074337, 395964581694842932826078254067507960210142014037614986288, 2969248201596015430460886289997128982602845480128811042,
  2400555991986001141444056455608364572173289469505503264, 395677234397339984656200215767465005328970528382139695130, 392324849157681805507717481931281825611277524411732332604, 2394559359065967588247614170697622418420695009851740203,
  4118641688536249953008549040915959535464155373025296410, 395485672454731761479635364518132564442873394854263525394, 2969248110027757063383897408405770280033893947698319388, 392420714986868609788198584542121810822799474772366393376,
  394910977858252642513849273206701429794559532340648873993, 395964580233497385760330347512939487865923951324554723353, 392606253990397082379418389884082905435939322604782555168, 2298771080232767160624346341310892660151125718487207936,
  395964580234344814078025087801215355161511973455329361945, 2298771080231360411963249405703768779351433463125970976, 395773016830168054737624435352143793227955377663274254361, 396922359164305669377239214271690076622662073861093462021,
  3160818821779622307883271851118729043317241921631883306, 1251168259394865483677890100616940932775912662694690850, 396826570885493364669077226564069018717270786798135738386, 3256601254607680139049144347921006460614986382921109546,
  2490341791984622196528093351850555249130174461640572964, 392707976057246800236595784568000805842268595858601672735, 2969248110027757063383897408405693855174040830747283479, 394527813049832081802976276092120700742864198316371017760,
  395773016829387512322091097555992587880660345307715469337, 392606253990397082379418389884082905435939322591896145925, 92166394418346510875390871726873212283525672865792
]

private theorem localCoverage235 :
    indexedCliqueCoverage localPlan235 localIndex235 4433623732743 35183560323647 localTags235 = true := by decide +kernel

theorem localCovered235 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623732743 x) (upper : packedSubset x 35183560323647)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan235 localIndex235 localIndexSound235
    localCoverage235 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows235 kept (equal rfl ▸ correct) noClique absent

private def localKeys236 : List Nat := [4433623733015]

private def localRows236 : List SemanticReceipt := [(ofCompact SevenBitmap.row103 SevenBitmap.bank103 SevenBitmap.checked103)]

private theorem alignedRows236 :
    localRows236.map SemanticReceipt.core = localKeys236.map (fun c => c % 2^36) := by rfl

private def localPlan236 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[28]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[36]'(by decide),
  batch1[47]'(by decide), batch1[55]'(by decide), batch1[58]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide), batch2[29]'(by decide),
  batch3[22]'(by decide), batch3[23]'(by decide), batch3[24]'(by decide), batch3[31]'(by decide), batch3[32]'(by decide), batch3[63]'(by decide),
  batch4[6]'(by decide), batch4[21]'(by decide), batch4[29]'(by decide), batch5[45]'(by decide), batch6[11]'(by decide), batch6[34]'(by decide),
  batch7[9]'(by decide), batch7[39]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide),
  batch12[41]'(by decide), batch12[61]'(by decide), batch13[14]'(by decide), batch13[19]'(by decide), batch14[34]'(by decide), batch14[51]'(by decide),
  batch14[54]'(by decide), batch16[10]'(by decide), batch16[18]'(by decide), batch16[29]'(by decide), batch17[47]'(by decide), batch17[51]'(by decide),
  batch20[48]'(by decide), batch20[49]'(by decide), batch24[49]'(by decide), batch24[58]'(by decide), batch25[30]'(by decide), batch25[37]'(by decide),
  batch25[38]'(by decide), batch26[41]'(by decide), batch40[44]'(by decide), batch40[45]'(by decide), batch53[51]'(by decide), batch55[37]'(by decide),
  batch56[7]'(by decide), batch56[13]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys236.contains
  exactCore := true

private def localIndex236 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩,
  ⟨4433615344159, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344175, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344183, 3, [4, 5, 8, 9], 18⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433615348503, 3, [4, 7, 8, 9], 28⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩,
  ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433615802895, 3, [5, 7, 8, 9], 24⟩, ⟨4433623732751, 3, [4, 5, 8, 9], 24⟩, ⟨4433632117527, 3, [4, 5, 8, 9], 24⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩,
  ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩,
  ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910770199, 3, [3, 5, 7, 8], 39⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450795213327, 3, [4, 5, 7, 8], 39⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩,
  ⟨4433615606327, 3, [4, 5, 7, 8], 33⟩, ⟨4433615606551, 3, [4, 5, 7, 8], 33⟩, ⟨4433632129543, 3, [3, 4, 7, 8], 33⟩, ⟨4433632576271, 3, [5, 6, 7, 8], 31⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433648898615, 3, [3, 6, 7, 8], 27⟩,
  ⟨4433648898839, 3, [3, 6, 7, 8], 27⟩, ⟨4433657807383, 3, [3, 5, 6, 7, 8], 41⟩, ⟨4450795213367, 3, [4, 5, 7, 8], 33⟩, ⟨4450795213591, 3, [3, 4, 7, 8], 29⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩,
  ⟨4433632580119, 3, [3, 4, 5, 8], 33⟩, ⟨4433641030159, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound236 : checkSeedIndex localPlan236 localIndex236 = true :=
  index_of_summary_map localPlan236 (by decide +kernel)

private def localTags236 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393372517837571048303385370463787204075836583885421019169, 394910973473191607410561449000579823857999498025288926256, 3448164658739854662753715032651121777684171602375147546,
  2969248110027757084683024358693856868697632898671448086, 397018151918812025991752070715820973677347390527039930400, 3448164658739854662753715032651046163324459491783282711, 1251163874956851983578115878687004851043013455993901072,
  3639730985919905678927973802494165374348972149657763858, 395677251934445302074170672857374555609021355351704338471, 2490341883373077721669001522079910080630677079659909152, 394815191040408152430693644451283951877443391695441887263,
  396060302744623125284258515617789127007692485921684852761, 1724076483106915355074293764783819612137418430443622435, 395964581695309851956402847119359552698500439488396263443, 3448164658739854662753715032651121722336620843141828642,
  2969248110027757084677830160329198516340583467988881429, 394623592559612259738802060627704687744568462359767613472, 3160818821779622307883271846162057882137283627958013997, 2490341883328467724062189301513233012927617965062619170,
  392612193624307238679421681589545061339316377910356475935, 395964580233629808663911683930542434236036232940415881240, 1819864762097626365106891477000934849384918742896349218, 395581453425121537729743849399914891145211706976849428504,
  393468282732134144862244960086854954352877784766831923230, 3065036388862362857053069143261805031033198773287653376, 397497052390247875704624403509101002226962723043746644001, 1163302600879524417554
]

private theorem localCoverage236 :
    indexedCliqueCoverage localPlan236 localIndex236 4433623732999 35183560323903 localTags236 = true := by decide +kernel

theorem localCovered236 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623732999 x) (upper : packedSubset x 35183560323903)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan236 localIndex236 localIndexSound236
    localCoverage236 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows236 kept (equal rfl ▸ correct) noClique absent

private def localKeys237 : List Nat := []

private def localRows237 : List SemanticReceipt := []

private theorem alignedRows237 :
    localRows237.map SemanticReceipt.core = localKeys237.map (fun c => c % 2^36) := by rfl

private def localPlan237 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch1[48]'(by decide), batch1[58]'(by decide), batch2[12]'(by decide), batch3[55]'(by decide),
  batch3[61]'(by decide), batch5[37]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide), batch7[3]'(by decide),
  batch7[56]'(by decide), batch7[59]'(by decide), batch8[37]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[37]'(by decide),
  batch13[14]'(by decide), batch13[17]'(by decide), batch13[19]'(by decide), batch14[51]'(by decide), batch14[53]'(by decide), batch15[59]'(by decide),
  batch19[46]'(by decide), batch19[48]'(by decide), batch19[49]'(by decide), batch20[60]'(by decide), batch23[29]'(by decide), batch23[33]'(by decide),
  batch24[1]'(by decide), batch25[25]'(by decide), batch25[27]'(by decide), batch27[39]'(by decide), batch40[45]'(by decide), batch41[30]'(by decide),
  batch53[51]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys237.contains
  exactCore := true

private def localIndex237 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433623667351, 3, [3, 4, 8, 9], 16⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833175, 2, [3, 4, 5, 8, 9], 21⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435771212311, 3, [1, 7, 8], 28⟩,
  ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩,
  ⟨4433615344287, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344311, 3, [3, 7, 8, 9], 28⟩, ⟨4433615344535, 3, [3, 7, 8, 9], 24⟩, ⟨4433615803063, 3, [3, 4, 5, 8], 31⟩, ⟨4433623732879, 3, [3, 4, 5, 8], 35⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩,
  ⟨4433624191639, 3, [3, 4, 5, 8], 31⟩, ⟨4433648833207, 3, [3, 5, 6, 8], 27⟩, ⟨4433648833431, 3, [3, 5, 6, 8], 27⟩, ⟨4433690837655, 3, [3, 6, 7, 8], 27⟩, ⟨4450795213591, 3, [3, 4, 7, 8], 29⟩, ⟨4450803536535, 2, [3, 4, 5, 7, 8], 23⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound237 : checkSeedIndex localPlan237 localIndex237 = true :=
  index_of_summary_map localPlan237 (by decide +kernel)

private def localTags237 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 102683197780191468200004196055788059120903359607246749728, 395479675912978566052969932411057641316062649428195148849, 394144715471578167058732706667578479949633798039353823249,
  2490341791983227017628437842874367631482901093155737617, 393474238442316999181247857584103336334180020655690350623, 392803761412853724675178207415780490968694498559159894042, 1724076483106929646393377957518786230375385883084066845,
  395581397888637752900786267127201512626355190622146002963, 393186892605334467782668281002309766004337463534369771542, 114089006783751198654396841079975280810075203960856
]

private theorem localCoverage237 :
    indexedCliqueCoverage localPlan237 localIndex237 4433623732871 35183560324031 localTags237 = true := by decide +kernel

theorem localCovered237 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623732871 x) (upper : packedSubset x 35183560324031)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan237 localIndex237 localIndexSound237
    localCoverage237 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows237 kept (equal rfl ▸ correct) noClique absent

private def localKeys238 : List Nat := []

private def localRows238 : List SemanticReceipt := []

private theorem alignedRows238 :
    localRows238.map SemanticReceipt.core = localKeys238.map (fun c => c % 2^36) := by rfl

private def localPlan238 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch2[51]'(by decide), batch2[55]'(by decide), batch3[30]'(by decide),
  batch3[56]'(by decide), batch4[2]'(by decide), batch5[60]'(by decide), batch6[8]'(by decide), batch7[9]'(by decide), batch7[57]'(by decide),
  batch10[53]'(by decide), batch13[14]'(by decide), batch13[17]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch14[57]'(by decide),
  batch15[60]'(by decide), batch19[43]'(by decide), batch19[44]'(by decide), batch19[45]'(by decide), batch20[61]'(by decide), batch23[28]'(by decide),
  batch23[29]'(by decide), batch25[26]'(by decide), batch45[36]'(by decide), batch45[39]'(by decide), batch54[28]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys238.contains
  exactCore := true

private def localIndex238 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433615344223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344239, 3, [3, 4, 5, 8], 27⟩, ⟨4433615344247, 3, [3, 4, 5, 8], 35⟩, ⟨4433615802967, 3, [3, 4, 5, 8], 35⟩, ⟨4433623732815, 3, [3, 4, 5, 8], 27⟩,
  ⟨4433623732879, 3, [3, 4, 5, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4433624253039, 3, [3, 5, 7, 8], 33⟩, ⟨4433624191567, 3, [3, 4, 5, 8], 31⟩, ⟨4433624257103, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound238 : checkSeedIndex localPlan238 localIndex238 = true :=
  index_of_summary_map localPlan238 (by decide +kernel)

private def localTags238 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 393378453086396464047743624000071140910318944634663862303, 2298771080231360411963249405667500764941810684748369945, 1819864762099020182425026303791768990178077600032358425,
  392803759951331175291426546661015082527453195341819084824, 2394559359065967566777140790297240270102682613891399685, 393474235519246821262879905949493397853989495523696902170, 1819864762097626364566892841336144769974368532344410123,
  392803759951375776781823607907298154019338724285959700504, 1819864762097626364784643439009141756083313302315532365, 393761585740310545029843645943031073493632594264691638296, 7189594234645261288165228986391945991661753244314243086,
  71
]

private theorem localCoverage238 :
    indexedCliqueCoverage localPlan238 localIndex238 4433623732807 35183560324095 localTags238 = true := by decide +kernel

theorem localCovered238 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623732807 x) (upper : packedSubset x 35183560324095)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan238 localIndex238 localIndexSound238
    localCoverage238 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows238 kept (equal rfl ▸ correct) noClique absent

private def localKeys239 : List Nat := [4433623730711, 4433623730839]

private def localRows239 : List SemanticReceipt := [(ofCompact SevenBitmap.row100 SevenBitmap.bank100 SevenBitmap.checked100), (ofCompact SevenBitmap.row101 SevenBitmap.bank101 SevenBitmap.checked101)]

private theorem alignedRows239 :
    localRows239.map SemanticReceipt.core = localKeys239.map (fun c => c % 2^36) := by rfl

private def localPlan239 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[27]'(by decide), batch0[60]'(by decide), batch0[62]'(by decide),
  batch1[10]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[62]'(by decide), batch2[12]'(by decide), batch2[13]'(by decide),
  batch2[15]'(by decide), batch2[28]'(by decide), batch2[31]'(by decide), batch3[19]'(by decide), batch3[31]'(by decide), batch3[55]'(by decide),
  batch4[5]'(by decide), batch4[12]'(by decide), batch5[44]'(by decide), batch5[46]'(by decide), batch5[47]'(by decide), batch5[50]'(by decide),
  batch5[52]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[26]'(by decide), batch6[35]'(by decide),
  batch7[8]'(by decide), batch7[16]'(by decide), batch7[19]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide),
  batch8[12]'(by decide), batch8[26]'(by decide), batch8[31]'(by decide), batch8[37]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide),
  batch11[4]'(by decide), batch11[6]'(by decide), batch11[7]'(by decide), batch11[22]'(by decide), batch11[34]'(by decide), batch12[60]'(by decide),
  batch13[14]'(by decide), batch13[16]'(by decide), batch14[51]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch14[57]'(by decide),
  batch15[59]'(by decide), batch16[45]'(by decide), batch16[60]'(by decide), batch19[40]'(by decide), batch19[41]'(by decide), batch20[47]'(by decide),
  batch23[10]'(by decide), batch23[17]'(by decide), batch23[24]'(by decide), batch23[26]'(by decide), batch23[33]'(by decide), batch23[34]'(by decide),
  batch23[57]'(by decide), batch24[0]'(by decide), batch24[14]'(by decide), batch24[39]'(by decide), batch24[40]'(by decide), batch24[41]'(by decide),
  batch24[46]'(by decide), batch25[14]'(by decide), batch25[15]'(by decide), batch25[22]'(by decide), batch25[35]'(by decide), batch26[32]'(by decide),
  batch27[39]'(by decide), batch40[43]'(by decide), batch41[26]'(by decide), batch46[4]'(by decide), batch46[23]'(by decide), batch46[24]'(by decide),
  batch52[44]'(by decide), batch53[3]'(by decide), batch53[51]'(by decide), batch54[27]'(by decide), batch55[37]'(by decide)
]
  ears := group58_sharedEarTable
  accepted := localKeys239.contains
  exactCore := true

private def localIndex239 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩,
  ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩, ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433615604239, 3, [4, 5, 7, 8], 41⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433623730703, 3, [3, 6, 7, 8], 27⟩, ⟨4433623736847, 3, [3, 4, 7, 8], 33⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433623990807, 3, [4, 5, 7, 8, 9], 33⟩,
  ⟨4433624189463, 3, [3, 5, 6, 7, 8], 23⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433632578055, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433648896527, 3, [3, 6, 7, 8], 39⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433690837527, 3, [3, 6, 7, 8], 23⟩, ⟨4433699226135, 3, [3, 6, 7, 8], 27⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435762825751, 3, [3, 6, 7], 26⟩, ⟨4435763085847, 3, [4, 5, 7], 30⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437910768151, 3, [3, 5, 6, 7], 35⟩,
  ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450803534359, 3, [0, 3, 7, 8], 15⟩, ⟨4450862318103, 2, [2, 3, 6, 7, 8], 22⟩, ⟨4433615342263, 2, [3, 4, 5, 8, 9], 22⟩, ⟨4433615342391, 3, [3, 7, 8, 9], 28⟩, ⟨4433615604279, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433623729047, 3, [3, 7, 8, 9], 17⟩, ⟨4433623730743, 3, [3, 7, 8, 9], 28⟩, ⟨4433623730967, 3, [3, 7, 8, 9], 17⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433623738903, 2, [3, 4, 6, 7, 8], 32⟩,
  ⟨4433623991063, 3, [4, 5, 7, 8], 31⟩, ⟨4433624189719, 3, [3, 5, 6, 7, 8], 31⟩, ⟨4433624451607, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4433632054047, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054063, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054071, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632119559, 3, [3, 4, 6, 8], 31⟩, ⟨4433640507919, 3, [3, 6, 7, 8], 31⟩, ⟨4433640507911, 3, [3, 4, 8, 9], 19⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433648896567, 3, [3, 6, 7, 8], 39⟩, ⟨4433657285143, 3, [3, 6, 7, 8], 27⟩,
  ⟨4433690837655, 3, [3, 6, 7, 8], 27⟩, ⟨4450795211319, 3, [4, 5, 7, 8], 33⟩, ⟨4450803534487, 2, [3, 5, 6, 7, 8], 23⟩, ⟨4433640507959, 3, [3, 6, 7, 8], 31⟩, ⟨4433657219991, 3, [3, 5, 6, 8], 31⟩, ⟨4433657285399, 3, [3, 6, 7, 8], 35⟩,
  ⟨4450795211543, 3, [0, 3, 7, 8], 25⟩, ⟨4450804058647, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433624189495, 2, [3, 5, 6, 7, 8], 32⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound239 : checkSeedIndex localPlan239 localIndex239 = true :=
  index_of_summary_map localPlan239 (by decide +kernel)

private def localTags239 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 4214425582865943753947872057650424778259874019039772703, 3639730985921287927045761529883968798189854813781360687, 392420751524430810033498137347162012424056201015972069415,
  397401318187752993967264134264885272399119790470273699849, 3448164658739854662753715032651121999058593599365976113, 396730841158470903168918413041972468955009853225630564389, 394617651464757985758721793712767465283164500295873331231,
  2969248110027757063384222803443945816242847251522064469, 396635060187166782393131181433619687328775247013513068576, 2969248110027757063383897408405770519855922018063945733, 399604248374824590569449367955423825037634533357804126240,
  394234514425826066435480896653191302722463454774445674577, 394234515887350006212999372777719083150844441051137642526, 2394559359065967566777140795218853099024920070120673284, 4405930526062903486153640522548207985836871758919237658,
  3448164658739854662753715032651046163324459491512877061, 392324858017256367256779339667092331059955514849788035109, 398550707382068775109834310954937201998388104709673324628, 397874207412123575330025207789912093254628720714768842765,
  389205286190425824304433282451662676091166341213392896, 392612293006418566972255324835820968352911136538070155269, 392707977518390229104137318321158897215196202887787057170, 2490341791983227017628437837893594250791431143900450846,
  287354607331813990551322412525927722647305532497723423, 3160818821779622307883271846162057882137265992555692036, 102683206549290496187078505582312936081763440328853159970, 399789819622310610286481759298341148879938419406087521329,
  1724076575767911576906928500623726393481803666325901358, 397497017315411437074888650228527006372330713731560898579, 484913089842276186930480786445522219866184002151977010, 2490341791983227017628437837893518433516408450907574287,
  398161560556703498405690454724476779292251999615362007071, 395677238782001016838138211351613215020109892307146310704, 114088806077044344378929406306397296607613775646802
]

private theorem localCoverage239 :
    indexedCliqueCoverage localPlan239 localIndex239 4433623730695 35183560321983 localTags239 = true := by decide +kernel

theorem localCovered239 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623730695 x) (upper : packedSubset x 35183560321983)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan239 localIndex239 localIndexSound239
    localCoverage239 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows239 kept (equal rfl ▸ correct) noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def group59_sharedEarTable : Array Nat := #[
  15446009154, 15443060034, 15476483394, 15441831234, 15439587234, 15443056194, 15446009153, 15443060033, 15476483393,
  15441831233, 15443056193, 15693355074, 15693355073, 9757566817, 9757555297, 15389468513, 15389456993, 15695701314,
  15439587233, 15194350914, 15194350913, 10899383617, 14049323154, 14049507474, 14049376914, 14049388434, 14051604114,
  14051419794, 15693334674, 14103831954, 14100882834, 11151041857, 11148092737, 11181516097, 11146863937, 11144619937,
  11148088897, 14300981394, 14301165714, 14623982994, 14671168914, 14584096914, 14052534114, 14052522594, 15389468514,
  15389456994, 14052534113, 14052522593, 11094501217, 11094489697, 14938359954, 14049323393, 9754356097
]

private def localKeys240 : List Nat := []

private def localRows240 : List SemanticReceipt := []

private theorem alignedRows240 :
    localRows240.map SemanticReceipt.core = localKeys240.map (fun c => c % 2^36) := by rfl

private def localPlan240 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch2[55]'(by decide), batch3[18]'(by decide), batch3[19]'(by decide), batch3[56]'(by decide), batch5[60]'(by decide),
  batch7[57]'(by decide), batch10[53]'(by decide), batch13[14]'(by decide), batch13[16]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide),
  batch14[57]'(by decide), batch15[60]'(by decide), batch19[37]'(by decide), batch19[39]'(by decide), batch19[42]'(by decide), batch23[25]'(by decide),
  batch23[63]'(by decide), batch26[26]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys240.contains
  exactCore := true

private def localIndex240 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615342167, 3, [3, 7, 8, 9], 25⟩, ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342415, 3, [3, 4, 5, 8], 35⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433624189527, 3, [3, 5, 7, 8], 39⟩, ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩
]

private theorem localIndexSound240 : checkSeedIndex localPlan240 localIndex240 = true :=
  index_of_summary_map localPlan240 (by decide +kernel)

private def localTags240 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 392899540922256181697561600330968626736824444302127005727, 287435080171570496554649917175629230320112233366229011, 3160818821779622307883271846162057882137265992555692036,
  394048909655125329089784475752431316209903328822743531554, 4405930526062884749646580240590020465785963617993166852, 3448164658739854662753715032651046163324459491512877061, 392420631681431383761457223692160537930329213810820255746,
  1309739957461702676495
]

private theorem localCoverage240 :
    indexedCliqueCoverage localPlan240 localIndex240 4433623730759 35183560322047 localTags240 = true := by decide +kernel

theorem localCovered240 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623730759 x) (upper : packedSubset x 35183560322047)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan240 localIndex240 localIndexSound240
    localCoverage240 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows240 kept (equal rfl ▸ correct) noClique absent

private def localKeys241 : List Nat := []

private def localRows241 : List SemanticReceipt := []

private theorem alignedRows241 :
    localRows241.map SemanticReceipt.core = localKeys241.map (fun c => c % 2^36) := by rfl

private def localPlan241 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[27]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[58]'(by decide),
  batch2[15]'(by decide), batch2[28]'(by decide), batch2[55]'(by decide), batch3[19]'(by decide), batch3[56]'(by decide), batch3[61]'(by decide),
  batch4[5]'(by decide), batch5[37]'(by decide), batch5[44]'(by decide), batch5[46]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide),
  batch5[63]'(by decide), batch7[8]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide), batch7[59]'(by decide), batch8[26]'(by decide),
  batch8[37]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch11[34]'(by decide),
  batch12[41]'(by decide), batch13[14]'(by decide), batch13[16]'(by decide), batch13[19]'(by decide), batch14[51]'(by decide), batch14[53]'(by decide),
  batch14[54]'(by decide), batch14[57]'(by decide), batch16[46]'(by decide), batch16[60]'(by decide), batch19[37]'(by decide), batch19[39]'(by decide),
  batch19[40]'(by decide), batch19[41]'(by decide), batch19[52]'(by decide), batch19[53]'(by decide), batch19[54]'(by decide), batch19[62]'(by decide),
  batch20[47]'(by decide), batch20[49]'(by decide), batch20[50]'(by decide), batch20[61]'(by decide), batch23[25]'(by decide), batch23[31]'(by decide),
  batch23[33]'(by decide), batch23[34]'(by decide), batch24[2]'(by decide), batch24[39]'(by decide), batch24[40]'(by decide), batch24[41]'(by decide),
  batch24[46]'(by decide), batch24[47]'(by decide), batch25[22]'(by decide), batch25[26]'(by decide), batch25[35]'(by decide), batch25[39]'(by decide),
  batch27[39]'(by decide), batch40[43]'(by decide), batch40[45]'(by decide), batch41[26]'(by decide), batch45[28]'(by decide), batch46[12]'(by decide),
  batch53[51]'(by decide), batch55[37]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys241.contains
  exactCore := true

private def localIndex241 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩,
  ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433615604239, 3, [4, 5, 7, 8], 41⟩, ⟨4433623667351, 3, [3, 4, 8, 9], 16⟩, ⟨4433623730703, 3, [3, 6, 7, 8], 27⟩, ⟨4433623736847, 3, [3, 4, 7, 8], 33⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648896527, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433690837527, 3, [3, 6, 7, 8], 23⟩,
  ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩,
  ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450803536407, 2, [4, 5, 7, 8, 9], 21⟩, ⟨4450862318103, 2, [2, 3, 6, 7, 8], 22⟩, ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615342263, 2, [3, 4, 5, 8, 9], 22⟩, ⟨4433615342391, 3, [3, 7, 8, 9], 28⟩, ⟨4433615346231, 3, [3, 7, 8, 9], 28⟩, ⟨4433615346255, 3, [3, 4, 5, 8], 35⟩, ⟨4433615346455, 3, [3, 7, 8, 9], 24⟩, ⟨4433615354383, 3, [3, 4, 7, 8], 39⟩,
  ⟨4433615604279, 3, [4, 5, 7, 8], 33⟩, ⟨4433615606551, 3, [4, 5, 7, 8], 33⟩, ⟨4433615608343, 3, [3, 4, 7, 8], 33⟩, ⟨4433615802967, 3, [3, 4, 5, 8], 35⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623734807, 3, [3, 7, 8, 9], 16⟩,
  ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433623738903, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433624193559, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4433632054047, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054063, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054071, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632119559, 3, [3, 4, 6, 8], 31⟩, ⟨4433632123399, 3, [3, 4, 6, 8], 31⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4433648896567, 3, [3, 6, 7, 8], 39⟩, ⟨4433648900631, 3, [3, 6, 7, 8], 27⟩,
  ⟨4433690837655, 3, [3, 6, 7, 8], 27⟩, ⟨4450795211319, 3, [4, 5, 7, 8], 33⟩, ⟨4450795213591, 3, [3, 4, 7, 8], 29⟩, ⟨4450803534487, 2, [3, 5, 6, 7, 8], 23⟩, ⟨4433623734871, 3, [3, 6, 7, 8], 27⟩, ⟨4433648900887, 3, [3, 6, 7, 8], 39⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound241 : checkSeedIndex localPlan241 localIndex241 = true :=
  index_of_summary_map localPlan241 (by decide +kernel)

private def localTags241 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 4118641688536249953008549040915959535464155373025296410, 395868740802817716025202256816938561844032688209571876917, 395389890021881389292100577300949836413199673747056693280,
  1724076575567214418743693837920235425448888645960994845, 398742169942075062084723909087246668246476510568757329939, 1245159934552336866347166428236435424103360538626494498, 393761576971345342292380180335009002345401906222280671250,
  398167511881868515425558187804114053336985789402707001357, 393659837367055785631136442768568685544960572179989925890, 478972085685111491739887020199643432766467074915766276, 396724835756474158686256447519549361366914666373131141133,
  1251219412688096997306025006268456838377095394136166400, 392324907617747298743834210078675134262598310648765153298, 396916372945390433262486859722551689063742375141830692931, 393659837367055785631136442768568685544960554403123105848,
  2394559359065967566777468641344456497345489154804486148, 392516434576150704595662048379426161081687599686757580826, 393659838828668927028319573701900216732987228564233326604, 766339937429481534817061791495143274762714638228656158,
  3065036388862362857052744223633632370134420816694345731, 392995330572005414216449527074790120321557741502864687137, 2975238896740531545225291229399788132158267930908361776, 394048937423879455016849965314986613472396555869929734176,
  3160818821779622307883271846162057882137283795461279800, 397688602642158762575901067194856480816976739438357119010, 383128269899792551392774075451036834227789609183875083, 394336283261708019894127957268279540962083924398787854382,
  287435080751389871861830430925965279446701395844075583, 399023573221699538032573788296926298875652815491607429124, 484967165402849603797278368935777019118157947247136801, 2394559359065967566777140790297240270102682377403568168,
  393091107250305962797574885603800974922285027676034891802, 1881589023957152174121
]

private theorem localCoverage241 :
    indexedCliqueCoverage localPlan241 localIndex241 4433623734791 35183560326143 localTags241 = true := by decide +kernel

theorem localCovered241 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623734791 x) (upper : packedSubset x 35183560326143)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan241 localIndex241 localIndexSound241
    localCoverage241 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows241 kept (equal rfl ▸ correct) noClique absent

private def localKeys242 : List Nat := []

private def localRows242 : List SemanticReceipt := []

private theorem alignedRows242 :
    localRows242.map SemanticReceipt.core = localKeys242.map (fun c => c % 2^36) := by rfl

private def localPlan242 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide), batch1[10]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch3[30]'(by decide), batch3[31]'(by decide), batch3[33]'(by decide), batch3[34]'(by decide),
  batch3[61]'(by decide), batch4[2]'(by decide), batch4[4]'(by decide), batch4[6]'(by decide), batch4[14]'(by decide), batch4[27]'(by decide),
  batch4[28]'(by decide), batch5[42]'(by decide), batch5[43]'(by decide), batch5[49]'(by decide), batch6[2]'(by decide), batch6[8]'(by decide),
  batch6[12]'(by decide), batch7[7]'(by decide), batch7[9]'(by decide), batch7[34]'(by decide), batch11[37]'(by decide), batch12[39]'(by decide),
  batch12[41]'(by decide), batch12[43]'(by decide), batch13[17]'(by decide), batch13[19]'(by decide), batch14[52]'(by decide), batch14[56]'(by decide),
  batch14[57]'(by decide), batch16[15]'(by decide), batch16[16]'(by decide), batch17[48]'(by decide), batch17[54]'(by decide), batch19[29]'(by decide),
  batch19[30]'(by decide), batch19[31]'(by decide), batch19[32]'(by decide), batch19[33]'(by decide), batch19[50]'(by decide), batch19[51]'(by decide),
  batch23[18]'(by decide), batch23[19]'(by decide), batch23[20]'(by decide), batch23[21]'(by decide), batch23[22]'(by decide), batch23[23]'(by decide),
  batch23[30]'(by decide), batch27[40]'(by decide), batch45[27]'(by decide), batch47[4]'(by decide), batch54[20]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys242.contains
  exactCore := true

private def localIndex242 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615349271, 3, [3, 4, 6, 7], 35⟩,
  ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩,
  ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩, ⟨4433623729679, 3, [3, 7, 8, 9], 25⟩, ⟨4433623729687, 3, [3, 6, 7, 8], 23⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433648895511, 3, [3, 6, 7, 8], 39⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4435771212311, 3, [1, 7, 8], 28⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910308367, 3, [3, 5, 7, 8], 43⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩,
  ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795210255, 3, [1, 3, 7, 8], 31⟩, ⟨4450795210263, 3, [3, 4, 7, 8], 29⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4502343205391, 3, [5, 6, 7, 8], 23⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩, ⟨4433615345231, 3, [3, 4, 5, 8], 35⟩, ⟨4433615345295, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433623729695, 3, [3, 6, 7, 8], 35⟩, ⟨4433623729711, 3, [3, 6, 7, 8], 27⟩, ⟨4433623729719, 3, [3, 6, 7, 8], 35⟩, ⟨4433623729751, 3, [3, 6, 7, 8], 35⟩, ⟨4433623729815, 3, [3, 6, 7, 8], 27⟩, ⟨4433623729943, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433623733775, 3, [3, 6, 7, 8], 27⟩, ⟨4433690838551, 3, [3, 6, 7, 8], 27⟩, ⟨4433623730071, 3, [3, 6, 7, 8], 35⟩, ⟨4433690838679, 3, [3, 6, 7, 8], 31⟩, ⟨4433623733903, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound242 : checkSeedIndex localPlan242 localIndex242 = true :=
  index_of_summary_map localPlan242 (by decide +kernel)

private def localTags242 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 394623624713785618343221396591772079591524454598574735385, 2490341791983227017628437837893517659919044335452950544, 392612195085831177095800305040458611964535810638282227743,
  397012164055169429768773876764429018343240065388641783835, 4405930526062903486293506989217338741147256245221789699, 1819864762097626364566895138961320311960121913790758917, 395677232935816050642406121257657625727433044998670057496,
  2298771080231360433251992391089088802619316360391757854, 484905874057038881019805710281843856861910088944320537, 2394559359065967566777140790297240270102682377402650672, 1245159934552335164743213512141101486121502329248415770,
  392995339340836829177695950014617409339639037272339447826, 484957026146024028616214038640067498430116964681781254, 2298771080231360411963249405709738384374345758725312556, 395102542722728200928853921317769081522532835300944248857,
  670580888581625030789636937144827714037310910460268548, 2394559359065967566777140790246541810551668737552089096, 392803795027571187467940210974095569436290601890279784474, 383128271127738902984011883572839203180993065793556483,
  3065036388862362857052744223633632370134420636577234990, 394527846664325128374546227755217194103797609307727593505, 397203755227342089698971075204842718169941707163456835602, 3256601254607680139049144342970379946981235082668605444,
  392420652142097501957050583925963535218784313339232321572, 1245159935487556992208201850657653875583622302344548352, 395773015368174402430630842288804896896730690338415640594, 389183362595405250332824640782877776468679425003360288,
  394048937423812542572726250076587990633873596977756569605, 392612195086231195330344391499381706004843814520391077903, 478972085685111491739887094467583456712985901094408218, 1724076483106915376040786023426057992429539801829605389,
  393761585740845770762199444442153688138477802259748487187, 392803793566380365050520468454356821693706862309841637386, 383128269899811628192580954970622898547823758829817859, 397784401151258131073666523270189759128884456228458397742,
  287435080840592852666337517220058195511682517857341465, 766258002685272640010332827732103537426043324521644036, 287354608177849532486777158394415730680822090533437443, 34368908810392966918182552957765280464900
]

private theorem localCoverage242 :
    indexedCliqueCoverage localPlan242 localIndex242 4433623729671 35183560325119 localTags242 = true := by decide +kernel

theorem localCovered242 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623729671 x) (upper : packedSubset x 35183560325119)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan242 localIndex242 localIndexSound242
    localCoverage242 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows242 kept (equal rfl ▸ correct) noClique absent

private def localKeys243 : List Nat := []

private def localRows243 : List SemanticReceipt := []

private theorem alignedRows243 :
    localRows243.map SemanticReceipt.core = localKeys243.map (fun c => c % 2^36) := by rfl

private def localPlan243 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch3[19]'(by decide), batch3[34]'(by decide), batch4[4]'(by decide), batch4[14]'(by decide), batch5[43]'(by decide), batch5[63]'(by decide),
  batch6[12]'(by decide), batch7[7]'(by decide), batch11[34]'(by decide), batch13[16]'(by decide), batch14[57]'(by decide), batch16[16]'(by decide),
  batch19[29]'(by decide), batch19[31]'(by decide), batch19[32]'(by decide), batch23[18]'(by decide), batch23[20]'(by decide), batch23[21]'(by decide),
  batch23[22]'(by decide), batch23[23]'(by decide), batch23[25]'(by decide), batch23[27]'(by decide), batch27[40]'(by decide), batch45[27]'(by decide),
  batch47[4]'(by decide), batch54[19]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys243.contains
  exactCore := true

private def localIndex243 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615349271, 3, [3, 4, 6, 7], 35⟩, ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433623729687, 3, [3, 6, 7, 8], 23⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433648895511, 3, [3, 6, 7, 8], 39⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795210263, 3, [3, 4, 7, 8], 29⟩,
  ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433623729695, 3, [3, 6, 7, 8], 35⟩, ⟨4433623729719, 3, [3, 6, 7, 8], 35⟩, ⟨4433623729751, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433623729815, 3, [3, 6, 7, 8], 27⟩, ⟨4433623729943, 3, [3, 6, 7, 8], 31⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623731727, 3, [3, 6, 7, 8], 35⟩, ⟨4433690838551, 3, [3, 6, 7, 8], 27⟩, ⟨4433623730071, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433690838679, 3, [3, 6, 7, 8], 31⟩, ⟨4433623730831, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound243 : checkSeedIndex localPlan243 localIndex243 = true :=
  index_of_summary_map localPlan243 (by decide +kernel)

private def localTags243 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 2975208204693221949337478690502245434910954929771905049, 393755580430549674563793472749344421202094473658608652310, 392420628758093602664358593325487380753884966552877596735,
  1245159935487556992208201850725429445347904125361459216, 392612195085295955467778955597884318082052637161132589074, 478972085685111491739883291515782586401322935947169794, 4405930526062884749282800017503889747878608582204067863,
  393570022244966943819857868569827602155911405590955692049, 6892969823818694811828327022596
]

private theorem localCoverage243 :
    indexedCliqueCoverage localPlan243 localIndex243 4433623731719 35183560327167 localTags243 = true := by decide +kernel

theorem localCovered243 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623731719 x) (upper : packedSubset x 35183560327167)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan243 localIndex243 localIndexSound243
    localCoverage243 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows243 kept (equal rfl ▸ correct) noClique absent

private def localKeys244 : List Nat := [4433623859727, 4433623859735, 4433623859743, 4433623859759, 4433623859767, 4433623867927, 4433624384023]

private def localRows244 : List SemanticReceipt := [(ofCompact SevenBitmap.row127 SevenBitmap.bank127 SevenBitmap.checked127), (ofCompact SevenBitmap.row128 SevenBitmap.bank128 SevenBitmap.checked128), (ofCompact SevenBitmap.row129 SevenBitmap.bank129 SevenBitmap.checked129), (ofCompact SevenBitmap.row130 SevenBitmap.bank130 SevenBitmap.checked130), (ofCompact SevenBitmap.row131 SevenBitmap.bank131 SevenBitmap.checked131), (ofCompact SevenBitmap.row141 SevenBitmap.bank141 SevenBitmap.checked141), (ofCompact SevenBitmap.row168 SevenBitmap.bank168 SevenBitmap.checked168)]

private theorem alignedRows244 :
    localRows244.map SemanticReceipt.core = localKeys244.map (fun c => c % 2^36) := by rfl

private def localPlan244 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[60]'(by decide), batch0[62]'(by decide), batch1[10]'(by decide),
  batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch1[59]'(by decide),
  batch1[62]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[10]'(by decide), batch2[17]'(by decide), batch2[18]'(by decide),
  batch2[27]'(by decide), batch2[32]'(by decide), batch2[33]'(by decide), batch5[46]'(by decide), batch5[49]'(by decide), batch5[50]'(by decide),
  batch5[53]'(by decide), batch5[54]'(by decide), batch6[31]'(by decide), batch6[58]'(by decide), batch7[16]'(by decide), batch7[21]'(by decide),
  batch7[34]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[60]'(by decide), batch8[6]'(by decide), batch8[15]'(by decide),
  batch8[37]'(by decide), batch11[4]'(by decide), batch11[9]'(by decide), batch11[17]'(by decide), batch12[57]'(by decide), batch13[18]'(by decide),
  batch13[19]'(by decide), batch14[41]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[56]'(by decide), batch14[57]'(by decide),
  batch16[47]'(by decide), batch16[51]'(by decide), batch16[60]'(by decide), batch17[47]'(by decide), batch17[53]'(by decide), batch17[54]'(by decide),
  batch18[51]'(by decide), batch20[51]'(by decide), batch23[32]'(by decide), batch23[56]'(by decide), batch23[59]'(by decide), batch24[3]'(by decide),
  batch24[4]'(by decide), batch24[5]'(by decide), batch24[15]'(by decide), batch25[13]'(by decide), batch25[18]'(by decide), batch25[19]'(by decide),
  batch25[40]'(by decide), batch26[29]'(by decide), batch26[37]'(by decide), batch26[41]'(by decide), batch41[32]'(by decide), batch41[33]'(by decide),
  batch41[34]'(by decide), batch41[42]'(by decide), batch46[5]'(by decide), batch46[7]'(by decide), batch46[8]'(by decide), batch46[10]'(by decide),
  batch47[11]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys244.contains
  exactCore := true

private def localIndex244 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩,
  ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩,
  ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801327127, 2, [4, 5, 6, 7, 9], 13⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433623736847, 3, [3, 4, 7, 8], 33⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433623990807, 3, [4, 5, 7, 8, 9], 33⟩,
  ⟨4433624195607, 2, [4, 5, 6, 7, 8], 29⟩, ⟨4433624252943, 3, [5, 7, 8, 9], 19⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433640505871, 3, [4, 5, 8, 9], 24⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682457111, 2, [3, 4, 6, 7, 8], 26⟩, ⟨4433682579991, 3, [3, 6, 7, 8], 23⟩, ⟨4433682973207, 2, [3, 5, 6, 7, 8], 26⟩,
  ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762831895, 3, [0, 4, 7], 32⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩, ⟨4437910635031, 3, [2, 5, 7, 8], 43⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩,
  ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450862318103, 2, [2, 3, 6, 7, 8], 22⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502343205391, 3, [5, 6, 7, 8], 23⟩,
  ⟨22025801515543, 3, [0, 7, 8, 9], 19⟩, ⟨4433615610423, 3, [4, 5, 7, 8], 33⟩, ⟨4433623736887, 3, [4, 7, 8, 9], 23⟩, ⟨4433623990839, 3, [4, 5, 7, 8], 33⟩, ⟨4433623998999, 2, [4, 5, 6, 7, 8], 31⟩, ⟨4433624252959, 3, [3, 5, 7, 8], 23⟩,
  ⟨4433624252975, 3, [3, 5, 7, 8], 23⟩, ⟨4433624252983, 3, [5, 7, 8, 9], 23⟩, ⟨4433624515095, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433640505911, 3, [4, 5, 8, 9], 24⟩, ⟨4433640636951, 3, [4, 5, 8, 9], 24⟩, ⟨4433641030159, 3, [5, 6, 7, 8], 31⟩,
  ⟨4433648902679, 2, [3, 4, 6, 8], 28⟩, ⟨4433657283127, 3, [3, 6, 7, 8], 27⟩, ⟨4433657414167, 3, [3, 6, 7, 8], 23⟩, ⟨4433657807383, 3, [3, 5, 6, 7, 8], 41⟩, ⟨4450803597855, 3, [5, 7, 8], 25⟩, ⟨4450803597871, 3, [5, 7, 8], 25⟩,
  ⟨4450803597879, 3, [1, 3, 7, 8], 27⟩, ⟨4450804122127, 3, [3, 5, 7, 8], 31⟩, ⟨4433640514103, 3, [4, 6, 7, 8], 31⟩, ⟨4433640645143, 3, [4, 6, 7, 8], 31⟩, ⟨4433641030199, 3, [5, 6, 7, 8], 31⟩, ⟨4433641161239, 3, [5, 6, 7, 8], 31⟩,
  ⟨4433699357207, 3, [3, 6, 7, 8], 39⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound244 : checkSeedIndex localPlan244 localIndex244 = true :=
  index_of_summary_map localPlan244 (by decide +kernel)

private def localTags244 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 397491099603648124610223428099253660006811945276289450017, 2975253511979916370598414562403351932197994135930602544, 3160818821779622329223937884386469348291565338650279968,
  3160818821779622307883597320429681155318006896702783522, 2394559450678843077260839181809400355637806635451416610, 4118641688536249953008549040915959535464155373025296410, 392894275131656171747498235542983102216851105240274894892,
  3160818821779622307883271846162134529527594080348344362, 398263303084241613425619410155690817740281438172002648098, 3639730985919905678927973802494165374348972149657763858, 392420741294030852443170363428255243009061555066699776039,
  1251223796635496825447636307115744329626595701077053451, 3639730985919905678927973802494165374348972149657763858, 392420741293986250952773302102744009058251920750143864871, 395389890022504426888586154298672279452790115050203385866,
  396347711426222044629652601756209691503642015230590582809, 398161550326035929490967397857502776226557251944173277221, 2298771080232769202598932768818386510580331529164558336, 396347711427136375182756011227002912159420884578031239193,
  2298771080231360411963249405708604611762730038275870757, 3927078284404075429324747538668223777602414632341471257, 47896549513898270021460523695055447416146983260219244587, 3448164658739854662753715032651121833017085289694826542,
  2969248110027757084708983941481616610848943632909930523, 397305468525338112947204743686515948206794918923327307808, 1819864762099025627020784502379560747910792552945225801, 3831295851576018959288342646390428755272122105245270040,
  397209687554033994893510698724138613365744457817585811497, 3256601254607680139049144347929468922905544734909796423, 2490341791984624578499469501567309423351147991546920996, 392612195086054187270221085604131214609141103907827613727,
  2969248110027757063383897408405693855174322331494453277, 4501769958324537076477600872235381652551101162167795744, 392803809642788278712871776645332053077350972895868096532, 392995311663448866197505087142026901597271216715235987459,
  3256601254607680139049144342970455708907862745850384428, 394336277415591359981682353703677098848974770952325496868, 63
]

private theorem localCoverage244 :
    indexedCliqueCoverage localPlan244 localIndex244 4433623859719 35183560450623 localTags244 = true := by decide +kernel

theorem localCovered244 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623859719 x) (upper : packedSubset x 35183560450623)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan244 localIndex244 localIndexSound244
    localCoverage244 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows244 kept (equal rfl ▸ correct) noClique absent

private def localKeys245 : List Nat := [4433623859983, 4433623859991, 4433623859999, 4433623860015, 4433623860023]

private def localRows245 : List SemanticReceipt := [(ofCompact SevenBitmap.row133 SevenBitmap.bank133 SevenBitmap.checked133), (ofCompact SevenBitmap.row134 SevenBitmap.bank134 SevenBitmap.checked134), (ofCompact SevenBitmap.row135 SevenBitmap.bank135 SevenBitmap.checked135), (ofCompact SevenBitmap.row136 SevenBitmap.bank136 SevenBitmap.checked136), (ofCompact SevenBitmap.row137 SevenBitmap.bank137 SevenBitmap.checked137)]

private theorem alignedRows245 :
    localRows245.map SemanticReceipt.core = localKeys245.map (fun c => c % 2^36) := by rfl

private def localPlan245 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch1[62]'(by decide), batch2[6]'(by decide), batch2[10]'(by decide),
  batch2[13]'(by decide), batch2[17]'(by decide), batch2[27]'(by decide), batch2[29]'(by decide), batch2[33]'(by decide), batch3[31]'(by decide),
  batch3[32]'(by decide), batch3[63]'(by decide), batch4[8]'(by decide), batch4[21]'(by decide), batch5[49]'(by decide), batch5[54]'(by decide),
  batch6[10]'(by decide), batch6[11]'(by decide), batch6[34]'(by decide), batch7[21]'(by decide), batch7[34]'(by decide), batch7[39]'(by decide),
  batch7[56]'(by decide), batch7[59]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch12[41]'(by decide), batch12[50]'(by decide),
  batch14[41]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch14[56]'(by decide), batch16[10]'(by decide),
  batch16[51]'(by decide), batch17[47]'(by decide), batch17[53]'(by decide), batch17[54]'(by decide), batch23[56]'(by decide), batch23[57]'(by decide),
  batch24[5]'(by decide), batch24[9]'(by decide), batch24[15]'(by decide), batch24[58]'(by decide), batch25[30]'(by decide), batch26[29]'(by decide),
  batch26[31]'(by decide), batch26[41]'(by decide), batch40[39]'(by decide), batch40[40]'(by decide), batch41[10]'(by decide), batch41[24]'(by decide),
  batch41[41]'(by decide), batch41[42]'(by decide), batch45[57]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide), batch54[30]'(by decide),
  batch54[34]'(by decide), batch55[36]'(by decide), batch55[37]'(by decide), batch55[38]'(by decide), batch55[42]'(by decide), batch56[13]'(by decide),
  batch56[15]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys245.contains
  exactCore := true

private def localIndex245 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩,
  ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩,
  ⟨4433615348503, 3, [4, 7, 8, 9], 28⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615610383, 3, [4, 5, 7, 8], 45⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433624252943, 3, [5, 7, 8, 9], 19⟩,
  ⟨4433632117519, 3, [4, 5, 8, 9], 24⟩, ⟨4433632117527, 3, [4, 5, 8, 9], 24⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩,
  ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩,
  ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502343205391, 3, [5, 6, 7, 8], 23⟩, ⟨4433623990839, 3, [4, 5, 7, 8], 33⟩, ⟨4433623991063, 3, [4, 5, 7, 8], 31⟩,
  ⟨4433624252983, 3, [5, 7, 8, 9], 23⟩, ⟨4433624253207, 3, [5, 7, 8, 9], 17⟩, ⟨4433624515095, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632576271, 3, [5, 6, 7, 8], 31⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433657283127, 3, [3, 6, 7, 8], 27⟩,
  ⟨4433657283351, 3, [3, 6, 7, 8], 23⟩, ⟨4433657807383, 3, [3, 5, 6, 7, 8], 41⟩, ⟨4450795209503, 3, [1, 3, 7, 8], 25⟩, ⟨4450795209519, 3, [1, 3, 7, 8], 25⟩, ⟨4450795733775, 3, [3, 5, 7, 8], 25⟩, ⟨4450803532599, 3, [1, 3, 7, 8], 27⟩,
  ⟨4450804056855, 3, [3, 5, 7, 8], 29⟩, ⟨4450804122127, 3, [3, 5, 7, 8], 31⟩, ⟨4433632125703, 3, [3, 4, 7, 8], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4433624252959, 3, [5, 7, 8, 9], 25⟩,
  ⟨4433624252975, 3, [5, 7, 8, 9], 25⟩, ⟨4502343205391, 3, [4, 5, 7, 8], 33⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩, ⟨4708493705743, 3, [5, 7, 8, 9], 25⟩, ⟨4708501570063, 3, [5, 7, 8, 9], 25⟩, ⟨4433641030159, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433641161239, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound245 : checkSeedIndex localPlan245 localIndex245 = true :=
  index_of_summary_map localPlan245 (by decide +kernel)

private def localTags245 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393755641722787520517974957220574781371741268665966919713, 395294103204481532186269094561271422128550019559230342192, 395485668070182234725517242225324546602972363456239304730,
  396060310052088100501855302096499908151622810919744639007, 3448164658739854662753715032651046164480213394177200163, 398838042987269061017106599606622200332884061473363853349, 397113962028582029177138872464017882211862338611194105865,
  392324871080206365471261254986554316355522819250451578898, 1819864762099024946450858125987417261107886220911251497, 3831295851576018959288342646390428755272122105245270040, 392324856557248872027683534028573852864977210492247015465,
  395198320771675781563241599564322055877589522823340494907, 395677234396537155447206028979130207335398223689585131545, 3543948553069548463693038366298161444731927973305651232, 1730111116206868086544810034767625403572310372296167472,
  396251864687588173314729798966447487148007202096053485587, 1724076483106915375879825613151132582006302928818868262, 3735513418747962489246745536482261419576510792636825619, 392995326279291753054386404233004876578193284998447562792,
  3160818821779622307883596686559650066450886956716134445, 2394559450611914980018438000320554240525496947598164002, 393570031014757291505423921942236097824730391690843455514, 394432100769595523126346310052627940383474564355005419584,
  3448164658739854662753715032651046163324459491512881169, 393565588072929365046754569769952815874509325387908382757, 2490341883417670364568752893202281557479093432125624384, 392516411191590688317380460139992182989718320782791147551,
  398167546959311375386032685419626894904787592556169400348, 1245160026252988170551726258509561648355583521003278376, 3639730985919905678927973802494165374348972149657763858, 398838042987269063058831952219651500352534946032801808423,
  3065036388862362878341484520235023547597099295735549959, 2304770635441034593617208578453085486031239193777274913, 395581451964957941048782590233374337905275912574513840153, 21459155743457448271682841865639856050179
]

private theorem localCoverage245 :
    indexedCliqueCoverage localPlan245 localIndex245 4433623859975 35183560450879 localTags245 = true := by decide +kernel

theorem localCovered245 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623859975 x) (upper : packedSubset x 35183560450879)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan245 localIndex245 localIndexSound245
    localCoverage245 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows245 kept (equal rfl ▸ correct) noClique absent

private def localKeys246 : List Nat := [4433623859863]

private def localRows246 : List SemanticReceipt := [(ofCompact SevenBitmap.row132 SevenBitmap.bank132 SevenBitmap.checked132)]

private theorem alignedRows246 :
    localRows246.map SemanticReceipt.core = localKeys246.map (fun c => c % 2^36) := by rfl

private def localPlan246 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide),
  batch1[4]'(by decide), batch1[36]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch1[62]'(by decide),
  batch2[12]'(by decide), batch2[13]'(by decide), batch2[28]'(by decide), batch3[55]'(by decide), batch4[27]'(by decide), batch5[47]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch6[33]'(by decide), batch7[34]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide),
  batch8[15]'(by decide), batch8[37]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide), batch12[39]'(by decide),
  batch12[50]'(by decide), batch13[19]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[52]'(by decide), batch14[53]'(by decide),
  batch15[59]'(by decide), batch19[27]'(by decide), batch19[28]'(by decide), batch23[15]'(by decide), batch23[16]'(by decide), batch23[17]'(by decide),
  batch23[33]'(by decide), batch24[8]'(by decide), batch24[52]'(by decide), batch26[29]'(by decide), batch26[35]'(by decide), batch26[36]'(by decide),
  batch26[41]'(by decide), batch45[37]'(by decide), batch46[42]'(by decide), batch52[50]'(by decide), batch53[51]'(by decide), batch53[58]'(by decide),
  batch53[59]'(by decide), batch54[33]'(by decide), batch55[37]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys246.contains
  exactCore := true

private def localIndex246 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩,
  ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682973207, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4433615340207, 3, [3, 7, 8, 9], 27⟩, ⟨4433615340191, 3, [3, 7, 8, 9], 27⟩, ⟨4433623728823, 3, [3, 7, 8, 9], 23⟩, ⟨4433623728783, 3, [3, 7, 8, 9], 27⟩, ⟨4433623729047, 3, [3, 7, 8, 9], 17⟩,
  ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433624253079, 3, [3, 5, 7, 8, 9], 33⟩, ⟨4433632248471, 3, [3, 4, 5, 8], 39⟩, ⟨4433657283127, 3, [3, 6, 7, 8], 27⟩, ⟨4433657348759, 3, [3, 5, 6, 8], 23⟩, ⟨4433657348631, 3, [0, 3, 8, 9], 27⟩,
  ⟨4433657807383, 3, [3, 5, 6, 7, 8], 41⟩, ⟨4433624253111, 3, [3, 5, 7, 8], 31⟩, ⟨4433682580119, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4450795275159, 3, [0, 3, 7, 8], 25⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433615864479, 3, [3, 5, 7, 8], 37⟩,
  ⟨4433615864495, 3, [3, 5, 7, 8], 37⟩, ⟨4433624253071, 3, [3, 5, 7, 8], 37⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound246 : checkSeedIndex localPlan246 localIndex246 = true :=
  index_of_summary_map localPlan246 (by decide +kernel)

private def localTags246 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 395006757367564666455788810849787741700673492980117540878, 395294106126904974220810848337883506143934213810179149874,
  396437492842561804525314257451958678394986170487550840860, 1724076575277293501657763629237610298022631380329172992, 395772959831535898695661958606435265611851961711996698643, 394048934500809277438779957259144717405690776328521846817,
  2394559359065967566777140790246541645675185507081977880, 392899573075849720246244024980459724969888174961642635290, 2490341791983227017628437842841726579009133208866721797, 392803758489896448703168009469595073664446819654986367007,
  2490341791983227017628437837893593180876052963134803989, 392803758489896448022603274835437730520873843485185146911, 1724076483106929646393377957518785825699374923769974805, 3735513418747962489246745536482261419576510792636825619,
  397209674400474649258397730290402495597395611267468165160, 392324913463753848067445882893414465128882765432488857635, 478910704268005827124291309827728632985806104552476681, 396150149928649450364372067384367995423057639202312290317,
  1251141952075483839745812040016588166283652820906807306, 393282708561778655294890667748535081204661904664534646802, 1245160025851570014479607342121966039725368048917549064, 392324900310239112089319619060250970681183212369102438418,
  114088517560472971286954696593289067046898889658376
]

private theorem localCoverage246 :
    indexedCliqueCoverage localPlan246 localIndex246 4433623859847 35183560451007 localTags246 = true := by decide +kernel

theorem localCovered246 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623859847 x) (upper : packedSubset x 35183560451007)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan246 localIndex246 localIndexSound246
    localCoverage246 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows246 kept (equal rfl ▸ correct) noClique absent

private def localKeys247 : List Nat := []

private def localRows247 : List SemanticReceipt := []

private theorem alignedRows247 :
    localRows247.map SemanticReceipt.core = localKeys247.map (fun c => c % 2^36) := by rfl

private def localPlan247 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide),
  batch1[10]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[17]'(by decide),
  batch2[55]'(by decide), batch3[2]'(by decide), batch3[4]'(by decide), batch3[30]'(by decide), batch3[56]'(by decide), batch4[2]'(by decide),
  batch5[40]'(by decide), batch5[41]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch6[8]'(by decide), batch7[21]'(by decide),
  batch7[34]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[39]'(by decide),
  batch12[41]'(by decide), batch12[50]'(by decide), batch13[18]'(by decide), batch13[19]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide),
  batch14[52]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch14[56]'(by decide), batch14[57]'(by decide), batch15[60]'(by decide),
  batch17[47]'(by decide), batch17[48]'(by decide), batch19[27]'(by decide), batch20[62]'(by decide), batch21[0]'(by decide), batch23[14]'(by decide),
  batch23[16]'(by decide), batch24[6]'(by decide), batch24[7]'(by decide), batch26[30]'(by decide), batch40[38]'(by decide), batch41[35]'(by decide),
  batch45[36]'(by decide), batch53[52]'(by decide), batch54[33]'(by decide), batch55[42]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys247.contains
  exactCore := true

private def localIndex247 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩,
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340127, 3, [3, 7, 8, 9], 27⟩, ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩,
  ⟨4433623728719, 3, [3, 7, 8, 9], 17⟩, ⟨4433623728727, 3, [3, 7, 8, 9], 27⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4433615340207, 3, [3, 7, 8, 9], 27⟩, ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433623728751, 3, [3, 7, 8, 9], 23⟩,
  ⟨4433623728783, 3, [3, 7, 8, 9], 27⟩, ⟨4433624253007, 3, [3, 5, 7, 8], 29⟩, ⟨4433624253015, 3, [3, 5, 7, 8], 35⟩, ⟨4433657283159, 3, [3, 6, 7, 8], 35⟩, ⟨4450795143791, 3, [1, 3, 7, 8], 27⟩, ⟨4450803597903, 3, [3, 5, 7, 8], 39⟩,
  ⟨4433624253039, 3, [3, 5, 7, 8], 33⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4433624253071, 3, [3, 5, 7, 8], 37⟩, ⟨4708501570063, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound247 : checkSeedIndex localPlan247 localIndex247 = true :=
  index_of_summary_map localPlan247 (by decide +kernel)

private def localTags247 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 394815191040408154132287209446021361383856152338281529375, 2969248110027757063383897408405769542163849507157381171, 397209710938394687372762999969792858179955779068957360160,
  2490341791983227017628437837893517659908348307814879253, 103353680655793703384783452577390038081770080286673993759, 394432061308538399413681358909694863411832059397555032075, 2394559359065967566777466106049301038909226335906365464,
  392899577460466150937535731282584546182546541772114165786, 2394559359065967566777140795211599525674843226131402756, 392899577460354643468218962874737781248676859188812382234, 1245159935487556992208206213164472689838571359619780612,
  392324872541708002802164173190239149071805838906384121874, 1724076574608270805575244780681373190422635486256697385, 396251864687498970333935676473881344274916608650029563923, 1245159934552322234039234536079409599648038408584892451,
  3639730985919905678927973802494165374348972149657763858, 396443439784582274745981738121036769618529163826694717479, 392708040271750584429268290597198772168116961703912476725, 2490341791983227017628437837893519006521510117835673623,
  392707977518614631394890488407560725008170676164587683871, 1245159935487556992208201850742354352638294545378119704, 392324872541708002802164173190239149071805838906384121874, 1724076574608270805575244780681373190422635494846566441,
  396251864687498970333935676473881344274916608650029563923, 1245159934552322234039234536078200673828423775115350051, 393091162695688429827527974610674452435822778489519669266, 1724076574362957844469423387997634108227667216738553863,
  392995323355841077513103453364911670538170396108029165587, 103768290200542132625610228731927368671491977449508
]

private theorem localCoverage247 :
    indexedCliqueCoverage localPlan247 localIndex247 4433623859783 35183560451071 localTags247 = true := by decide +kernel

theorem localCovered247 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623859783 x) (upper : packedSubset x 35183560451071)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan247 localIndex247 localIndexSound247
    localCoverage247 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows247 kept (equal rfl ▸ correct) noClique absent

private def localKeys248 : List Nat := [4433623863831]

private def localRows248 : List SemanticReceipt := [(ofCompact SevenBitmap.row140 SevenBitmap.bank140 SevenBitmap.checked140)]

private theorem alignedRows248 :
    localRows248.map SemanticReceipt.core = localKeys248.map (fun c => c % 2^36) := by rfl

private def localPlan248 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[28]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[36]'(by decide),
  batch1[47]'(by decide), batch1[55]'(by decide), batch1[58]'(by decide), batch2[10]'(by decide), batch2[16]'(by decide), batch2[32]'(by decide),
  batch3[22]'(by decide), batch3[23]'(by decide), batch3[24]'(by decide), batch3[54]'(by decide), batch4[6]'(by decide), batch4[23]'(by decide),
  batch4[29]'(by decide), batch5[45]'(by decide), batch5[46]'(by decide), batch6[16]'(by decide), batch6[36]'(by decide), batch7[9]'(by decide),
  batch7[43]'(by decide), batch7[56]'(by decide), batch7[60]'(by decide), batch8[13]'(by decide), batch8[37]'(by decide), batch11[4]'(by decide),
  batch11[9]'(by decide), batch11[17]'(by decide), batch12[46]'(by decide), batch12[53]'(by decide), batch12[61]'(by decide), batch13[18]'(by decide),
  batch13[19]'(by decide), batch14[34]'(by decide), batch14[51]'(by decide), batch14[57]'(by decide), batch16[18]'(by decide), batch16[29]'(by decide),
  batch16[47]'(by decide), batch17[47]'(by decide), batch17[51]'(by decide), batch18[48]'(by decide), batch19[61]'(by decide), batch20[48]'(by decide),
  batch20[57]'(by decide), batch20[58]'(by decide), batch24[49]'(by decide), batch25[19]'(by decide), batch25[33]'(by decide), batch25[37]'(by decide),
  batch25[48]'(by decide), batch26[41]'(by decide), batch40[44]'(by decide), batch47[9]'(by decide), batch53[51]'(by decide), batch55[37]'(by decide),
  batch56[7]'(by decide), batch56[13]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys248.contains
  exactCore := true

private def localIndex248 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801327127, 2, [4, 5, 6, 7, 9], 13⟩,
  ⟨4433615344159, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344175, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344183, 3, [4, 5, 8, 9], 18⟩, ⟨4433615417879, 3, [0, 4, 8, 9], 16⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩,
  ⟨4433615802895, 3, [5, 7, 8, 9], 24⟩, ⟨4433623732751, 3, [4, 5, 8, 9], 24⟩, ⟨4433623736847, 3, [3, 4, 7, 8], 33⟩, ⟨4433632121367, 3, [4, 5, 8, 9], 24⟩, ⟨4433632580119, 3, [5, 6, 7, 8], 31⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682457111, 2, [3, 4, 6, 7, 8], 26⟩, ⟨4433682911767, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435762831895, 3, [0, 4, 7], 32⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩, ⟨4436836569615, 3, [3, 5, 8], 27⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4437910770199, 3, [3, 5, 7, 8], 39⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩,
  ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795213327, 3, [4, 5, 7, 8], 39⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩,
  ⟨4450803540503, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨22025801388567, 2, [3, 4, 7, 8, 9], 14⟩, ⟨4433615352375, 3, [4, 7, 8, 9], 28⟩, ⟨4433615606327, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433615680023, 3, [0, 4, 5, 8], 35⟩, ⟨4433615737367, 3, [4, 5, 7, 8], 33⟩, ⟨4433632129543, 3, [3, 4, 7, 8], 33⟩, ⟨4433641030159, 3, [5, 6, 7, 8], 31⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433648898615, 3, [3, 6, 7, 8], 27⟩,
  ⟨4433649029655, 3, [3, 6, 7, 8], 27⟩, ⟨4433657807383, 3, [3, 5, 6, 7, 8], 41⟩, ⟨4450795213367, 3, [4, 5, 7, 8], 33⟩, ⟨4433699230215, 3, [0, 3, 6, 8], 29⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩,
  ⟨4433632580119, 3, [3, 4, 5, 8], 33⟩, ⟨4433641030159, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound248 : checkSeedIndex localPlan248 localIndex248 = true :=
  index_of_summary_map localPlan248 (by decide +kernel)

private def localTags248 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 396629070861911062127396857896481611091026404520061173793, 26441579789275031437941546810377434701382389041139352624, 3448164658739854662753715032651121796131478651807924250,
  2969248110027757084677834438682615339086047965649834005, 397592837746681336484598246097618663013027604471495065632, 3448164658739854662753715032651046163324459491783675926, 393278236389873380748893346569797144460721703620977229861,
  393953194452130822324086672019976056439122015744312414266, 3448164658739854662753715032651046163324459491512881200, 392324855095546526288571621021878453292295894593540849701, 394719411530672580047494392130424621734897691439298646072,
  395773015367863574246031187104034498067132921260910706713, 392510473019092964325770993194886011111963151401056014365, 2298771080232765799692185700494456806763536304323497984, 395773015368666401073308096958593154615661524683356504089,
  2298771080231360411963249405700142001891463658515009565, 395389890021903705009702483257949625209440927120778461209, 396539235279089197162649627514902499326757389080547495940, 3160818821779622307883271851118729024870216355765620776,
  393857414941681612163955366484222313422779627828548993058, 3448164658739854662753715032651046163324459491512881172, 3065036388862362878315523115171720812644910820672344077, 2304763327955149024588707401009769110785338169599590433,
  395677232935816058830331152623450635752223650296444354585, 1819864762097626385896848252034219142524811893696303108, 395868799262037166552491875874875239549706259874123939864, 393468282732134144862244960086854954352877503291855212576,
  3065036388862362857053069064033642516770268567512158208, 398071736756570946695626634865718580159483094582931095585, 1163302319426022543376
]

private theorem localCoverage248 :
    indexedCliqueCoverage localPlan248 localIndex248 4433623863815 35183560454719 localTags248 = true := by decide +kernel

theorem localCovered248 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623863815 x) (upper : packedSubset x 35183560454719)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan248 localIndex248 localIndexSound248
    localCoverage248 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows248 kept (equal rfl ▸ correct) noClique absent

private def localKeys249 : List Nat := []

private def localRows249 : List SemanticReceipt := []

private theorem alignedRows249 :
    localRows249.map SemanticReceipt.core = localKeys249.map (fun c => c % 2^36) := by rfl

private def localPlan249 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[47]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide),
  batch1[58]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide), batch3[22]'(by decide), batch3[23]'(by decide), batch3[24]'(by decide),
  batch3[31]'(by decide), batch3[32]'(by decide), batch3[63]'(by decide), batch4[6]'(by decide), batch4[21]'(by decide), batch5[45]'(by decide),
  batch6[11]'(by decide), batch7[9]'(by decide), batch7[39]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch11[4]'(by decide),
  batch11[6]'(by decide), batch11[9]'(by decide), batch11[17]'(by decide), batch12[41]'(by decide), batch12[50]'(by decide), batch14[34]'(by decide),
  batch14[51]'(by decide), batch14[54]'(by decide), batch14[57]'(by decide), batch16[10]'(by decide), batch16[18]'(by decide), batch17[47]'(by decide),
  batch17[51]'(by decide), batch20[49]'(by decide), batch23[48]'(by decide), batch24[49]'(by decide), batch25[30]'(by decide), batch25[37]'(by decide),
  batch25[38]'(by decide), batch40[44]'(by decide), batch40[45]'(by decide), batch50[2]'(by decide), batch53[51]'(by decide), batch55[36]'(by decide),
  batch55[37]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys249.contains
  exactCore := true

private def localIndex249 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨4433615344159, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344175, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344183, 3, [4, 5, 8, 9], 18⟩,
  ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433615348503, 3, [4, 7, 8, 9], 28⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433623732751, 3, [4, 5, 8, 9], 24⟩,
  ⟨4433632117527, 3, [4, 5, 8, 9], 24⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435762831895, 3, [0, 4, 7], 32⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795152151, 2, [1, 3, 4, 7, 8], 22⟩, ⟨4450795213327, 3, [4, 5, 7, 8], 39⟩, ⟨4502334751279, 3, [5, 7, 8], 27⟩,
  ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433615606551, 3, [4, 5, 7, 8], 33⟩, ⟨4433623798551, 3, [4, 5, 8, 9], 18⟩, ⟨4433632129543, 3, [3, 4, 7, 8], 33⟩, ⟨4433648837399, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433648898615, 3, [3, 6, 7, 8], 27⟩,
  ⟨4433648898839, 3, [3, 6, 7, 8], 27⟩, ⟨4450795213367, 3, [4, 5, 7, 8], 33⟩, ⟨4450795213591, 3, [3, 4, 7, 8], 29⟩, ⟨4433665671719, 3, [3, 4, 5, 8], 35⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4502343205391, 3, [4, 5, 7, 8], 33⟩,
  ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound249 : checkSeedIndex localPlan249 localIndex249 = true :=
  index_of_summary_map localPlan249 (by decide +kernel)

private def localTags249 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 396730781168306690558634491706939118143287487186931417121, 396341706025184232551699076564912682002973243093882900528, 392324871080206365471261254986554316355522836834316587036,
  2394559359065967588169416449658973844574077716849954819, 394719410069059432206053299917807127677277228734011605018, 2969248110027757063383897408405769579057337607333089302, 102683203626198017523615868870527389986035438230976921632,
  2496322348006133540799121928415673026307569211817788465, 3065036388862362878305140106046915662346461076472725535, 394336278876267870761294431092097559803805730030840053793, 2490341791983227017628437837893517658782431280971911213,
  392420628758628823973292855825322729122814000122065584159, 395102542723642534863637967031535584735886282527059021843, 1819864762099023585274331765869137544818598568798588955, 395102542723374923539279031107267911872992250166609772568,
  3543948553069548463693038366298161445883441982768025627, 10350353137734539631587644550012542709742038966325219338, 3448164658739854662753715032651046163324459491512877061, 3065036388862362878294753769278838529726912195784085513,
  392420628758628823973292852973093237633445336937192882209, 21459129781898871866018286911023592247315
]

private theorem localCoverage249 :
    indexedCliqueCoverage localPlan249 localIndex249 4433623864071 35183560454975 localTags249 = true := by decide +kernel

theorem localCovered249 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623864071 x) (upper : packedSubset x 35183560454975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan249 localIndex249 localIndexSound249
    localCoverage249 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows249 kept (equal rfl ▸ correct) noClique absent

private def localKeys250 : List Nat := []

private def localRows250 : List SemanticReceipt := []

private theorem alignedRows250 :
    localRows250.map SemanticReceipt.core = localKeys250.map (fun c => c % 2^36) := by rfl

private def localPlan250 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch3[47]'(by decide), batch3[61]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide),
  batch7[56]'(by decide), batch7[59]'(by decide), batch8[37]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide),
  batch12[50]'(by decide), batch12[53]'(by decide), batch13[19]'(by decide), batch14[51]'(by decide), batch14[53]'(by decide), batch19[46]'(by decide),
  batch19[47]'(by decide), batch20[60]'(by decide), batch23[29]'(by decide), batch23[33]'(by decide), batch24[1]'(by decide), batch25[25]'(by decide),
  batch25[27]'(by decide), batch25[46]'(by decide), batch26[41]'(by decide), batch40[44]'(by decide), batch40[45]'(by decide), batch40[61]'(by decide),
  batch46[42]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys250.contains
  exactCore := true

private def localIndex250 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615409815, 3, [3, 4, 5, 8, 9], 28⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4433615344287, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615344303, 3, [3, 4, 5, 8], 35⟩, ⟨4433615803063, 3, [3, 4, 5, 8], 31⟩, ⟨4433623732879, 3, [3, 4, 5, 8], 35⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433624191639, 3, [3, 4, 5, 8], 31⟩, ⟨4433648833207, 3, [3, 5, 6, 8], 27⟩,
  ⟨4433648833431, 3, [3, 5, 6, 8], 27⟩, ⟨4433648964247, 3, [3, 5, 6, 8], 27⟩, ⟨4433657807383, 3, [3, 5, 6, 7, 8], 41⟩, ⟨4450795213367, 3, [4, 5, 7, 8], 33⟩, ⟨4450795213591, 3, [3, 4, 7, 8], 29⟩, ⟨4450795278999, 2, [3, 4, 5, 7, 8], 23⟩,
  ⟨4433682580119, 2, [3, 4, 5, 6, 8], 28⟩
]

private theorem localIndexSound250 : checkSeedIndex localPlan250 localIndex250 = true :=
  index_of_summary_map localPlan250 (by decide +kernel)

private def localTags250 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 2496335501253255472234821204590024041520407899233386528, 394336248184220566248576974096349740137242126693557075999, 392414692047788846272123596505689116787986962591989760013,
  393857373928513538067963482256662822555216485015474606080, 389140978847212204307307562818509358843366872791453710, 2298771080231360411963252728277938890521672377317003284, 393474239904019336072893293854185803782906034173666525209,
  392707978979670246335480916362853595101853155662655590410, 1245159936871601755097393980392241863777774804228243620, 335277264913
]

private theorem localCoverage250 :
    indexedCliqueCoverage localPlan250 localIndex250 4433623863943 35183560455103 localTags250 = true := by decide +kernel

theorem localCovered250 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623863943 x) (upper : packedSubset x 35183560455103)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan250 localIndex250 localIndexSound250
    localCoverage250 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows250 kept (equal rfl ▸ correct) noClique absent

private def localKeys251 : List Nat := []

private def localRows251 : List SemanticReceipt := []

private theorem alignedRows251 :
    localRows251.map SemanticReceipt.core = localKeys251.map (fun c => c % 2^36) := by rfl

private def localPlan251 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[60]'(by decide), batch1[10]'(by decide), batch3[30]'(by decide), batch4[2]'(by decide), batch4[6]'(by decide), batch6[8]'(by decide),
  batch7[9]'(by decide), batch12[41]'(by decide), batch13[18]'(by decide), batch19[43]'(by decide), batch19[44]'(by decide), batch19[45]'(by decide),
  batch19[47]'(by decide), batch23[28]'(by decide), batch23[29]'(by decide), batch23[33]'(by decide), batch45[34]'(by decide), batch45[36]'(by decide),
  batch54[28]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys251.contains
  exactCore := true

private def localIndex251 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4433615344223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344239, 3, [3, 4, 5, 8], 27⟩, ⟨4433615344247, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615344303, 3, [3, 4, 5, 8], 35⟩, ⟨4433623732815, 3, [3, 4, 5, 8], 27⟩, ⟨4433623732879, 3, [3, 4, 5, 8], 35⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433623798359, 3, [3, 4, 5, 8], 35⟩, ⟨4433624253039, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433624257103, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound251 : checkSeedIndex localPlan251 localIndex251 = true :=
  index_of_summary_map localPlan251 (by decide +kernel)

private def localTags251 : Array Nat :=
  #[
  2298771080231360411963249405661381351589760591733456903, 1251141952075471249303427073723492413750329719266082841, 392899530691566313058507561357543894177167447535805202450, 393851361311067458892887235231230604129915442114365296645,
  2969248110027757063383897408405693854016598529461125133, 479017483536513750405988807096005223775913596886515744, 393372468237234797589604742114643883788841694480831152141, 24160437798332997268934933805007016038415
]

private theorem localCoverage251 :
    indexedCliqueCoverage localPlan251 localIndex251 4433623863879 35183560455167 localTags251 = true := by decide +kernel

theorem localCovered251 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623863879 x) (upper : packedSubset x 35183560455167)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan251 localIndex251 localIndexSound251
    localCoverage251 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows251 kept (equal rfl ▸ correct) noClique absent

private def localKeys252 : List Nat := [4433623861783, 4433623861911]

private def localRows252 : List SemanticReceipt := [(ofCompact SevenBitmap.row138 SevenBitmap.bank138 SevenBitmap.checked138), (ofCompact SevenBitmap.row139 SevenBitmap.bank139 SevenBitmap.checked139)]

private theorem alignedRows252 :
    localRows252.map SemanticReceipt.core = localKeys252.map (fun c => c % 2^36) := by rfl

private def localPlan252 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[27]'(by decide), batch0[60]'(by decide), batch0[62]'(by decide), batch1[10]'(by decide),
  batch1[36]'(by decide), batch1[62]'(by decide), batch2[13]'(by decide), batch2[15]'(by decide), batch2[28]'(by decide), batch2[31]'(by decide),
  batch2[55]'(by decide), batch3[18]'(by decide), batch3[19]'(by decide), batch3[42]'(by decide), batch3[52]'(by decide), batch3[56]'(by decide),
  batch4[5]'(by decide), batch4[31]'(by decide), batch5[44]'(by decide), batch5[47]'(by decide), batch5[50]'(by decide), batch5[59]'(by decide),
  batch5[60]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[20]'(by decide), batch6[21]'(by decide), batch6[26]'(by decide),
  batch7[8]'(by decide), batch7[16]'(by decide), batch7[19]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide), batch7[59]'(by decide),
  batch8[6]'(by decide), batch8[12]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch10[55]'(by decide), batch11[4]'(by decide),
  batch11[6]'(by decide), batch11[13]'(by decide), batch11[17]'(by decide), batch12[41]'(by decide), batch12[50]'(by decide), batch12[52]'(by decide),
  batch14[51]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch14[57]'(by decide), batch15[60]'(by decide), batch16[60]'(by decide),
  batch19[37]'(by decide), batch19[39]'(by decide), batch20[40]'(by decide), batch20[47]'(by decide), batch21[16]'(by decide), batch23[17]'(by decide),
  batch23[25]'(by decide), batch23[26]'(by decide), batch23[33]'(by decide), batch23[34]'(by decide), batch23[57]'(by decide), batch24[0]'(by decide),
  batch24[14]'(by decide), batch25[22]'(by decide), batch25[35]'(by decide), batch26[26]'(by decide), batch40[43]'(by decide), batch41[26]'(by decide),
  batch46[23]'(by decide), batch46[24]'(by decide), batch46[27]'(by decide), batch46[28]'(by decide), batch46[42]'(by decide), batch52[44]'(by decide),
  batch53[3]'(by decide), batch53[51]'(by decide), batch54[19]'(by decide), batch54[27]'(by decide), batch55[37]'(by decide), batch56[6]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys252.contains
  exactCore := true

private def localIndex252 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩,
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615342167, 3, [3, 7, 8, 9], 25⟩, ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615604239, 3, [4, 5, 7, 8], 41⟩, ⟨4433615931927, 3, [3, 5, 7, 8, 9], 33⟩, ⟨4433623730703, 3, [3, 6, 7, 8], 27⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433623990807, 3, [4, 5, 7, 8, 9], 33⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433648896527, 3, [3, 6, 7, 8], 39⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682579991, 3, [3, 6, 7, 8], 23⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450862318103, 2, [2, 3, 6, 7, 8], 22⟩,
  ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩, ⟨4433615473231, 3, [3, 4, 5, 8], 35⟩, ⟨4433615604279, 3, [4, 5, 7, 8], 33⟩, ⟨4433615931991, 3, [3, 5, 7, 8], 33⟩, ⟨4433623729047, 3, [3, 7, 8, 9], 17⟩,
  ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623730967, 3, [3, 7, 8, 9], 17⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433623738903, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433623991063, 3, [4, 5, 7, 8], 31⟩, ⟨4433624189719, 3, [3, 5, 6, 7, 8], 31⟩,
  ⟨4433624451607, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433648896567, 3, [3, 6, 7, 8], 39⟩, ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩, ⟨4450795211319, 3, [4, 5, 7, 8], 33⟩, ⟨4450803534487, 2, [3, 5, 6, 7, 8], 23⟩,
  ⟨4433657219991, 3, [3, 5, 6, 8], 31⟩, ⟨4433657285399, 3, [3, 6, 7, 8], 35⟩, ⟨4433657350807, 3, [3, 5, 6, 8], 31⟩, ⟨4433657416215, 3, [3, 6, 7, 8], 35⟩, ⟨4433682580119, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4450795211543, 3, [0, 3, 7, 8], 25⟩,
  ⟨4450804058647, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433623730831, 3, [3, 6, 7, 8], 39⟩, ⟨4433624189495, 2, [3, 5, 6, 7, 8], 32⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩, ⟨4433632643591, 2, [3, 4, 5, 6, 8], 32⟩
]

private theorem localIndexSound252 : checkSeedIndex localPlan252 localIndex252 = true :=
  index_of_summary_map localPlan252 (by decide +kernel)

private def localTags252 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 3927078284404075429324747538668223777602414632341471257, 47896472054266885910157893343415052986509789206059679787, 397209751859816112772070172274057708518042508165360062515,
  3448164658739854662753715032651046164479932108179771439, 2394559359067364787542346795303314118559172509562834963, 396539276292813564531770339972760209849583490589498736666, 2969248110027757063383897408405770482961870920691421188,
  398837999142867707383593626466374841933887210116834459680, 2490341791983227017628437837893517659922703707723075612, 2394559359065967566777466185278672110059422903003451412, 1245160026163785551224542265795225133040497430169059354,
  392516446267540768687616681650182052851350138342117408786, 2394559359065967566777140790297240270102682613891207186, 4118641688536249953008549040915959535464155373025296410, 396347712888682640205507797191101363162000405537473171517,
  398359142515633545856178222303992205491050761259709960227, 393755625646046499023187150154445637323653359323900411917, 12074507169519712272354153674456805691309425216603951104, 392803778859618723953010947347984981117053962636239310911,
  2490341791983227017628437842858651817180958572066770947, 394048905270865732419015078489546320383470017754238550047, 396635017711805748545522372519787349100685588680744964112, 287354607331799018127177811958224656448027755192455173,
  3160818821779622307883271846162057882137265992555692036, 102683202164785584194369750971258437932914381361055531042, 399412747815307422424705742982373783309944181855223350321, 3065036388862362857052744223633632371303403879795920922,
  394527905125059655196025253064426967182404436780413747233, 478972085685111491739884400710058044356466475066003537, 3543948553069548463693038366298161444731910337900707853, 399891553221341544405498083290700371210511764995315269670,
  394330495714222063754104648873636221333224338635910221906, 4405930526062884749282800017583678851988655231453761598, 3448164658739854662753715032651046163324459491512877061, 393474241366190003926882337406075413448813289160073809933,
  1724076483106929646393377957518786783777708214629699639, 397305455371821968178858509431905646120381843435024810003, 398065722678492971502612487090676496901618387523558314034, 2298771080231360411963252728277938890506173919381553157,
  396826622129752717755175521215375859929497601281311244313, 6800558667897080054460317403360316327098120514599784487, 150
]

private theorem localCoverage252 :
    indexedCliqueCoverage localPlan252 localIndex252 4433623861767 35183560457215 localTags252 = true := by decide +kernel

theorem localCovered252 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623861767 x) (upper : packedSubset x 35183560457215)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan252 localIndex252 localIndexSound252
    localCoverage252 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows252 kept (equal rfl ▸ correct) noClique absent

private def localKeys253 : List Nat := []

private def localRows253 : List SemanticReceipt := []

private theorem alignedRows253 :
    localRows253.map SemanticReceipt.core = localKeys253.map (fun c => c % 2^36) := by rfl

private def localPlan253 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide), batch1[10]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch3[30]'(by decide), batch3[33]'(by decide), batch4[2]'(by decide), batch4[6]'(by decide),
  batch4[28]'(by decide), batch5[42]'(by decide), batch5[49]'(by decide), batch6[8]'(by decide), batch6[12]'(by decide), batch7[9]'(by decide),
  batch7[34]'(by decide), batch12[39]'(by decide), batch12[41]'(by decide), batch12[43]'(by decide), batch14[34]'(by decide), batch14[52]'(by decide),
  batch14[56]'(by decide), batch16[15]'(by decide), batch17[48]'(by decide), batch17[54]'(by decide), batch19[29]'(by decide), batch19[30]'(by decide),
  batch19[32]'(by decide), batch19[33]'(by decide), batch20[38]'(by decide), batch23[18]'(by decide), batch23[19]'(by decide), batch23[20]'(by decide),
  batch23[25]'(by decide), batch23[27]'(by decide), batch23[30]'(by decide), batch23[34]'(by decide), batch23[50]'(by decide), batch45[26]'(by decide),
  batch54[19]'(by decide), batch54[20]'(by decide), batch54[24]'(by decide), batch54[25]'(by decide), batch54[26]'(by decide), batch55[36]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys253.contains
  exactCore := true

private def localIndex253 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩,
  ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩, ⟨4433623729679, 3, [3, 7, 8, 9], 25⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910308367, 3, [3, 5, 7, 8], 43⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4450795210255, 3, [1, 3, 7, 8], 31⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4502343205391, 3, [5, 6, 7, 8], 23⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩, ⟨4433615472215, 3, [3, 4, 5, 8], 35⟩, ⟨4433623729695, 3, [3, 6, 7, 8], 35⟩, ⟨4433623729711, 3, [3, 6, 7, 8], 27⟩, ⟨4433623729719, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623731727, 3, [3, 6, 7, 8], 35⟩, ⟨4433623733775, 3, [3, 6, 7, 8], 27⟩, ⟨4433623738903, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433623860759, 3, [3, 6, 7, 8], 35⟩, ⟨4433623672599, 3, [3, 4, 6, 8], 39⟩,
  ⟨4433623730831, 3, [3, 6, 7, 8], 39⟩, ⟨4433623733903, 3, [3, 4, 5, 8], 39⟩, ⟨4433623860887, 3, [3, 6, 7, 8], 39⟩, ⟨4433623860823, 3, [3, 6, 7, 8], 39⟩, ⟨4433623733839, 3, [3, 4, 5, 8], 39⟩, ⟨4502343205391, 3, [4, 5, 7, 8], 33⟩
]

private theorem localIndexSound253 : checkSeedIndex localPlan253 localIndex253 = true :=
  index_of_summary_map localPlan253 (by decide +kernel)

private def localTags253 : Array Nat :=
  #[
  1245159934552331740833301444443696236576775088911417355, 394910949997909366265226374576446299521464343239473692690, 1724076574541367889217611392574808111320758284472291353, 393665796000353420039287358178183625547233174199329095699,
  1724076483106915375988541304308814074510112090138939401, 394719437837187735282815954396776637038327144995169501203, 1819864762099021543590838877141391551422974765061902360, 393474239903796329641776180828874794638009372027980939288,
  478910794763037385980961362413151999089638293115572238, 393564063703438262915892356776051848675701016933627461645, 395294054974169265760780731310629196123446888035384692743, 1819864762097626364566894658682821729420925562727038981,
  394527815972879950107401184583763620151700340802816901144, 7476945917589743582526358525030754362592716398268780563, 2298771080231360411963249405680724164703594658528755719, 394336280337702603814751465323714375253419946274761343001,
  287435080483780929396711038919811275282896670272196613, 2969248110027757063383897408405693854016615850798088196, 394048906731809848759240617907710627907094887599821619232, 4405930526062884749646581349784295906448410286052085775,
  3160818821779622307883271846162057882137265992552943660, 393474219442773407009130133601187216163533031473523458082, 396150164542996791108849706072711433263213635472816345089, 392612195085985887133160554644824813103844682543556526084,
  2969248110027757063383897408405769486822209747936088081, 395479637913757586765594954288712112931152947318582542368, 1245159934552332102326201750546883548015506040872435775, 393953125760505730705665589405630909496939126174564679698,
  3065036388862362857052744223633632371288485663339188240, 484904412331049982740704401101069864473286206919147553, 484954011888114625447449647720844612284873084061679629, 670580888269414597999499417857158401029901028746530846,
  766395383504665122388812941230052456739830752008667144, 766258001078214300603615659307709678565819198019469315, 4405930526062903486215622536371881452396693572135682051, 484904412910817975373808300860087748168324082953617413,
  484952550386477294544531444036011896001853428129136653, 670580888269414597994307120998623573401370532417310750, 383128271127734479313241431047243822455843754634051592, 51042869081635318591213257134310964396078
]

private theorem localCoverage253 :
    indexedCliqueCoverage localPlan253 localIndex253 4433623860743 35183560458239 localTags253 = true := by decide +kernel

theorem localCovered253 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623860743 x) (upper : packedSubset x 35183560458239)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan253 localIndex253 localIndexSound253
    localCoverage253 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows253 kept (equal rfl ▸ correct) noClique absent

private def localKeys254 : List Nat := []

private def localRows254 : List SemanticReceipt := []

private theorem alignedRows254 :
    localRows254.map SemanticReceipt.core = localKeys254.map (fun c => c % 2^36) := by rfl

private def localPlan254 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group59_sharedEarTable
  accepted := localKeys254.contains
  exactCore := true

private def localIndex254 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound254 : checkSeedIndex localPlan254 localIndex254 = true :=
  index_of_summary_map localPlan254 (by decide +kernel)

private def localTags254 : Array Nat :=
  #[
  45
]

private theorem localCoverage254 :
    indexedCliqueCoverage localPlan254 localIndex254 4433623695879 35183560425471 localTags254 = true := by decide +kernel

theorem localCovered254 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623695879 x) (upper : packedSubset x 35183560425471)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan254 localIndex254 localIndexSound254
    localCoverage254 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows254 kept (equal rfl ▸ correct) noClique absent

private def localKeys255 : List Nat := [4433623761431, 4433623761439, 4433623761463, 4433623761687, 4433623761695, 4433623761719]

private def localRows255 : List SemanticReceipt := [(ofCompact SevenBitmap.row105 SevenBitmap.bank105 SevenBitmap.checked105), (ofCompact SevenBitmap.row106 SevenBitmap.bank106 SevenBitmap.checked106), (ofCompact SevenBitmap.row107 SevenBitmap.bank107 SevenBitmap.checked107), (ofCompact SevenBitmap.row108 SevenBitmap.bank108 SevenBitmap.checked108), (ofCompact SevenBitmap.row109 SevenBitmap.bank109 SevenBitmap.checked109), (ofCompact SevenBitmap.row110 SevenBitmap.bank110 SevenBitmap.checked110)]

private theorem alignedRows255 :
    localRows255.map SemanticReceipt.core = localKeys255.map (fun c => c % 2^36) := by rfl

private def localPlan255 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[36]'(by decide),
  batch1[47]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch1[62]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide),
  batch2[17]'(by decide), batch2[21]'(by decide), batch2[27]'(by decide), batch2[29]'(by decide), batch2[33]'(by decide), batch3[31]'(by decide),
  batch3[63]'(by decide), batch5[46]'(by decide), batch5[49]'(by decide), batch6[10]'(by decide), batch6[11]'(by decide), batch6[34]'(by decide),
  batch6[58]'(by decide), batch7[21]'(by decide), batch7[34]'(by decide), batch7[39]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide),
  batch7[59]'(by decide), batch7[61]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch11[10]'(by decide), batch12[41]'(by decide),
  batch13[14]'(by decide), batch13[18]'(by decide), batch13[19]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide),
  batch14[57]'(by decide), batch18[49]'(by decide), batch20[10]'(by decide), batch23[39]'(by decide), batch23[56]'(by decide), batch23[60]'(by decide),
  batch24[3]'(by decide), batch24[5]'(by decide), batch24[11]'(by decide), batch25[13]'(by decide), batch25[16]'(by decide), batch25[19]'(by decide),
  batch25[58]'(by decide), batch26[33]'(by decide), batch40[39]'(by decide), batch40[50]'(by decide), batch41[24]'(by decide), batch41[32]'(by decide),
  batch41[34]'(by decide), batch41[37]'(by decide), batch41[41]'(by decide), batch46[8]'(by decide), batch46[9]'(by decide), batch53[4]'(by decide),
  batch53[51]'(by decide), batch54[30]'(by decide), batch54[31]'(by decide), batch55[37]'(by decide), batch56[13]'(by decide), batch56[14]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys255.contains
  exactCore := true

private def localIndex255 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩,
  ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩,
  ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩, ⟨4433623736847, 3, [3, 4, 7, 8], 33⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433632117519, 3, [4, 5, 8, 9], 24⟩, ⟨4433632117527, 3, [4, 5, 8, 9], 24⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩,
  ⟨4433640505871, 3, [4, 5, 8, 9], 24⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨22025801351703, 3, [7, 8, 9], 23⟩, ⟨4433615315735, 3, [3, 4, 7, 8], 33⟩, ⟨4433623704087, 3, [3, 4, 7, 8], 33⟩, ⟨4433623990839, 3, [4, 5, 7, 8], 33⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩,
  ⟨4433624252959, 3, [3, 5, 7, 8], 23⟩, ⟨4433624252983, 3, [5, 7, 8, 9], 23⟩, ⟨4433624220183, 3, [5, 7, 8, 9], 19⟩, ⟨4433640505911, 3, [4, 5, 8, 9], 24⟩, ⟨4433640473111, 3, [4, 5, 8, 9], 24⟩, ⟨4433641030159, 3, [5, 6, 7, 8], 31⟩,
  ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4450795209503, 3, [1, 3, 7, 8], 25⟩, ⟨4450795176727, 3, [5, 7, 8, 9], 23⟩, ⟨4450803532599, 3, [1, 3, 7, 8], 27⟩, ⟨4450803597855, 3, [5, 7, 8], 25⟩,
  ⟨4450803597879, 3, [1, 3, 7, 8], 27⟩, ⟨4450803565079, 3, [5, 7, 8, 9], 29⟩, ⟨4450804056855, 3, [3, 5, 7, 8], 29⟩, ⟨4433641030199, 3, [5, 6, 7, 8], 31⟩, ⟨4433640997399, 3, [5, 6, 7, 8], 31⟩, ⟨4450804089367, 3, [3, 5, 7, 8], 31⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433624252959, 3, [5, 7, 8, 9], 25⟩, ⟨4433624220215, 3, [5, 7, 8, 9], 25⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩, ⟨4433641030159, 3, [3, 5, 7, 8], 33⟩, ⟨4433640997399, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound255 : checkSeedIndex localPlan255 localIndex255 = true :=
  index_of_summary_map localPlan255 (by decide +kernel)

private def localTags255 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 396347645659851223433005444912091003749971692039235964971, 397299521584298867008140827654730727311933358416830009382,
  3065036388862362857053069460208305564444332809815199744, 398550607998687681803606737127471906452924274221948993569, 2298771080231360433438917137984179109224912846762414085, 3927078284404075429324747538668223777602414632341471257,
  398071703142144790790171219890469446916758612552712978475, 3448164658739854662753715032651122294193005597792014376, 2969248110027757084698601407729413268252333804435279923, 397497059698402795539367052548960375794782543850254696480,
  2490341791983227017628437837893518415069682150040014911, 4214425582865943753947872057650424778259874019039772703, 395868797801851269126031254617956621970664014102494445615, 392324879849216189456678764208663312653220954787090206724,
  3160818821779622307883271851122355802329060264764706822, 394240541749945960530747851290764754883365421108456325154, 2490341791983227017628437837893518433516408450907574291, 4214425582865943753947872057650424778259874019039772703,
  392324928078771603624592852657729966948410060689416060975, 3448164658739854662753715032651122294193287077063561257, 2969248110027757084693409190100249843814548858382323734, 398933828343056836000618992658781009652705474433196818464,
  1251203336125473637627598098990357512329908167106367497, 3639730985919905678927973802494165374348972149657763858, 398933828343033489573065686887609669128531714310595412007, 3065036388862362878481678674610910664367694549316800520,
  2304769174541527251284027331924993380099527264954351649, 395964580234634723765699447245508946396369951088833069081, 1245159935465256268355530983733677959344969664090148896, 3639730985919905678927973802494165374348972149657763858,
  398933828343055792359989572896761357107087527834229932071, 3065036388862362878331100005747325350871297549458739207, 2304767712460061017297462170479488017088431562848075809, 395677235859309935254643269169941038753620480797185802265,
  21459150551160589736818319565512541147140
]

private theorem localCoverage255 :
    indexedCliqueCoverage localPlan255 localIndex255 4433623761415 35183560352575 localTags255 = true := by decide +kernel

theorem localCovered255 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623761415 x) (upper : packedSubset x 35183560352575)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan255 localIndex255 localIndexSound255
    localCoverage255 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows255 kept (equal rfl ▸ correct) noClique absent

private def localKeys256 : List Nat := []

private def localRows256 : List SemanticReceipt := []

private theorem alignedRows256 :
    localRows256.map SemanticReceipt.core = localKeys256.map (fun c => c % 2^36) := by rfl

private def localPlan256 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide),
  batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[62]'(by decide), batch2[12]'(by decide), batch2[13]'(by decide),
  batch3[55]'(by decide), batch4[27]'(by decide), batch5[47]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[33]'(by decide),
  batch7[34]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch7[61]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide),
  batch11[10]'(by decide), batch12[39]'(by decide), batch13[14]'(by decide), batch13[19]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide),
  batch14[52]'(by decide), batch14[53]'(by decide), batch15[59]'(by decide), batch19[27]'(by decide), batch19[28]'(by decide), batch20[9]'(by decide),
  batch23[15]'(by decide), batch23[16]'(by decide), batch23[17]'(by decide), batch23[35]'(by decide), batch24[50]'(by decide), batch25[58]'(by decide),
  batch26[33]'(by decide), batch45[40]'(by decide), batch48[60]'(by decide), batch52[46]'(by decide), batch53[0]'(by decide), batch53[51]'(by decide),
  batch54[29]'(by decide), batch55[37]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys256.contains
  exactCore := true

private def localIndex256 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩,
  ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4433615340207, 3, [3, 7, 8, 9], 27⟩, ⟨4433615340191, 3, [3, 7, 8, 9], 27⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩,
  ⟨4433623728823, 3, [3, 7, 8, 9], 23⟩, ⟨4433623728783, 3, [3, 7, 8, 9], 27⟩, ⟨4433623729047, 3, [3, 7, 8, 9], 17⟩, ⟨4433623696023, 3, [3, 7, 8, 9], 17⟩, ⟨4433632084631, 3, [3, 4, 5, 8], 39⟩, ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4433624220311, 3, [3, 5, 7, 8], 29⟩, ⟨4433624220303, 3, [3, 5, 7, 8], 35⟩, ⟨4450795176855, 3, [3, 5, 7, 8], 33⟩, ⟨4450803565207, 3, [3, 5, 7, 8], 39⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4433624220343, 3, [3, 5, 7, 8], 33⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound256 : checkSeedIndex localPlan256 localIndex256 = true :=
  index_of_summary_map localPlan256 (by decide +kernel)

private def localTags256 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 393278236458179179682750903809286466898734303458178957344, 2304788174352718497424132764389308654001132224531992623, 2490341791983227017628437842881621333970882416329031705,
  394144715472135695556993972858655530701844938347251761183, 2394559359065967566777140790246541516547132695031779370, 392899567229753967601545477920814230570240821686830039066, 2490341791983227017628437842841726579008288783936393221,
  392803758489807244361239226837955381378422132281773654047, 2490341791983227017628437837893593180876052920185131026, 392803758489807243680674492362254363263377831299060334623, 1724076483106929646393377957518785825699374885115269138,
  3735513418747962489246745536482261419576510792636825619, 396634988572605337064113758819619814806698863257595740200, 396251893918178435159881028029450116825658765122354155551, 2490341791983227017628437837893517658774004233273217040,
  392803758489807244361239226837960217081700590798472478751, 2969248110027757063383897408405769357692749569593708562, 394048909654835425867687971897936669788001536875264278560, 2969248110027757063383897408405693855168974225331195908,
  394048909654835425867677587304209928744634302922917740576, 1439999539809247563780
]

private theorem localCoverage256 :
    indexedCliqueCoverage localPlan256 localIndex256 4433623761543 35183560352703 localTags256 = true := by decide +kernel

theorem localCovered256 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623761543 x) (upper : packedSubset x 35183560352703)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan256 localIndex256 localIndexSound256
    localCoverage256 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows256 kept (equal rfl ▸ correct) noClique absent

private def localKeys257 : List Nat := []

private def localRows257 : List SemanticReceipt := []

private theorem alignedRows257 :
    localRows257.map SemanticReceipt.core = localKeys257.map (fun c => c % 2^36) := by rfl

private def localPlan257 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch2[55]'(by decide), batch3[4]'(by decide), batch3[56]'(by decide), batch5[41]'(by decide), batch5[59]'(by decide),
  batch5[60]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch13[19]'(by decide),
  batch14[51]'(by decide), batch14[53]'(by decide), batch15[60]'(by decide), batch21[0]'(by decide), batch24[7]'(by decide), batch26[30]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys257.contains
  exactCore := true

private def localIndex257 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433623728727, 3, [3, 7, 8, 9], 27⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433624253015, 3, [3, 5, 7, 8], 35⟩, ⟨4433657283159, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound257 : checkSeedIndex localPlan257 localIndex257 = true :=
  index_of_summary_map localPlan257 (by decide +kernel)

private def localTags257 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377401466887, 393282670653568406897054216689779645279419076603512029210, 2490341791983227017628437842840517653189518588281688072, 392995324816608175903417086970676792757540482028469747743,
  24160437477216293242394374818680860381201
]

private theorem localCoverage257 :
    indexedCliqueCoverage localPlan257 localIndex257 4433623761479 35183560352767 localTags257 = true := by decide +kernel

theorem localCovered257 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623761479 x) (upper : packedSubset x 35183560352767)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan257 localIndex257 localIndexSound257
    localCoverage257 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows257 kept (equal rfl ▸ correct) noClique absent

private def localKeys258 : List Nat := []

private def localRows258 : List SemanticReceipt := []

private theorem alignedRows258 :
    localRows258.map SemanticReceipt.core = localKeys258.map (fun c => c % 2^36) := by rfl

private def localPlan258 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[28]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide),
  batch1[54]'(by decide), batch1[55]'(by decide), batch3[22]'(by decide), batch3[31]'(by decide), batch3[61]'(by decide), batch3[63]'(by decide),
  batch4[6]'(by decide), batch4[21]'(by decide), batch5[46]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide),
  batch6[11]'(by decide), batch6[16]'(by decide), batch6[36]'(by decide), batch7[9]'(by decide), batch7[39]'(by decide), batch7[43]'(by decide),
  batch7[56]'(by decide), batch7[59]'(by decide), batch7[61]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[4]'(by decide),
  batch11[6]'(by decide), batch11[10]'(by decide), batch12[41]'(by decide), batch12[46]'(by decide), batch12[61]'(by decide), batch13[14]'(by decide),
  batch13[17]'(by decide), batch13[18]'(by decide), batch13[19]'(by decide), batch14[34]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide),
  batch14[57]'(by decide), batch16[18]'(by decide), batch16[29]'(by decide), batch19[45]'(by decide), batch19[46]'(by decide), batch19[47]'(by decide),
  batch20[4]'(by decide), batch20[9]'(by decide), batch20[10]'(by decide), batch20[48]'(by decide), batch20[49]'(by decide), batch20[54]'(by decide),
  batch23[29]'(by decide), batch23[38]'(by decide), batch23[39]'(by decide), batch25[42]'(by decide), batch40[44]'(by decide), batch40[45]'(by decide),
  batch40[52]'(by decide), batch44[20]'(by decide), batch45[30]'(by decide), batch45[46]'(by decide), batch53[60]'(by decide), batch54[30]'(by decide),
  batch54[31]'(by decide), batch54[32]'(by decide), batch56[7]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys258.contains
  exactCore := true

private def localIndex258 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615802903, 3, [5, 7, 8, 9], 24⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615344159, 3, [4, 5, 8, 9], 24⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615545111, 3, [0, 4, 5, 8], 37⟩,
  ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615807255, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433623736847, 3, [3, 4, 7, 8], 33⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632117527, 3, [4, 5, 8, 9], 24⟩, ⟨4433632121367, 3, [4, 5, 8, 9], 24⟩, ⟨4433632580119, 3, [5, 6, 7, 8], 31⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4436836569615, 3, [3, 5, 8], 27⟩, ⟨4437910770199, 3, [3, 5, 7, 8], 39⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩,
  ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795213327, 3, [4, 5, 7, 8], 39⟩, ⟨4450795672087, 2, [3, 4, 5, 7, 8], 22⟩, ⟨4433615344247, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344287, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344303, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615311415, 3, [4, 5, 8, 9], 24⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615315735, 3, [3, 4, 7, 8], 33⟩, ⟨4433615606327, 3, [4, 5, 7, 8], 33⟩, ⟨4433615606551, 3, [4, 5, 7, 8], 33⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩,
  ⟨4433623732879, 3, [3, 4, 5, 8], 35⟩, ⟨4433623699991, 3, [4, 5, 8, 9], 24⟩, ⟨4433623704087, 3, [3, 4, 7, 8], 33⟩, ⟨4433648865815, 3, [3, 6, 7, 8], 39⟩, ⟨4450795213367, 3, [4, 5, 7, 8], 33⟩, ⟨4450795213591, 3, [3, 4, 7, 8], 29⟩,
  ⟨4450795180567, 3, [4, 5, 7, 8], 39⟩, ⟨4433615311543, 3, [3, 4, 5, 8], 27⟩, ⟨4433623700119, 3, [3, 4, 5, 8], 27⟩, ⟨4433623700055, 3, [3, 4, 5, 8], 35⟩, ⟨4433615835831, 3, [3, 5, 7, 8], 33⟩, ⟨4433624252959, 3, [5, 7, 8, 9], 25⟩,
  ⟨4433624220215, 3, [5, 7, 8, 9], 25⟩, ⟨4433624224407, 3, [3, 5, 7, 8], 33⟩, ⟨4433632580119, 3, [3, 4, 5, 8], 33⟩
]

private theorem localIndexSound258 : checkSeedIndex localPlan258 localIndex258 = true :=
  index_of_summary_map localPlan258 (by decide +kernel)

private def localTags258 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 395294107589142556559968772729945387362614124715444207642, 392803749720662224128622048778500827203137687432916963354, 3256601254607680139049144342970455579787128266016690218,
  397688656716782725111423522772376147933825073884426207268, 396916397699082394793551240897943150014867008763404091405, 3160818821779622307883598984202959827764107877975461888, 2394559450500418740372857180493626736254372345536577570,
  395102542723486438855953206684562670661282497330629509146, 1724076483106929306111339521485328915970339148932911128, 396443426629973401970039286113425918613233060871266631699, 3448164658739854662753715032651121666996107142741692455,
  2969248110027757084662253190524222722499655505396371464, 394336248184175968862913851297425410591954713736713928736, 1724076483106929646393377957518786010169894143099932740, 397975922171887425852728572428228406555666272984231313427,
  3448164658739854662753715032651122331085367836714143785, 2969248110027757084667447309664345319604467293791195154, 397784396766286298270556492914172991010761881556445364256, 2969248110027757063383897408405769523726657853033025604,
  397784395304740060810380789960294681950501162182208716832, 397880141199514259701059586543554311310465097738592321561, 3256601254607680139049144342970456206975863813598220330, 10350408763999751930870396818755822268466420726028697636,
  3160818821779622307883271846162057882137265992555626500, 2490341883261565148179038372753997316955744633413173282, 395389892944973866934612589454459287509296257671066812447, 398544674211252401705556984614290353522461936681767538691,
  393180914972338530824876767761256919097980644001405669376, 2298771080231360411963252728277938890506173859249197069, 1251210642808547692028587737856228596066234305659666457, 397784395304695459320092440364640598676126785895138525202,
  4405930526062903486283122395553385950503589433015537679, 395006767598678088619214836036204017212967385745018650629, 396820583205030475838237116004943446382258311237744529433, 4405930526062884749480101668054362149834989639383187564,
  24160437477216293243279830338567168524293
]

private theorem localCoverage258 :
    indexedCliqueCoverage localPlan258 localIndex258 4433623765511 35183560356863 localTags258 = true := by decide +kernel

theorem localCovered258 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623765511 x) (upper : packedSubset x 35183560356863)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan258 localIndex258 localIndexSound258
    localCoverage258 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows258 kept (equal rfl ▸ correct) noClique absent

private def localKeys259 : List Nat := []

private def localRows259 : List SemanticReceipt := []

private theorem alignedRows259 :
    localRows259.map SemanticReceipt.core = localKeys259.map (fun c => c % 2^36) := by rfl

private def localPlan259 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch2[55]'(by decide), batch3[18]'(by decide), batch3[19]'(by decide), batch3[56]'(by decide), batch5[47]'(by decide),
  batch5[60]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide), batch7[59]'(by decide),
  batch7[61]'(by decide), batch10[53]'(by decide), batch10[55]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch11[10]'(by decide),
  batch13[14]'(by decide), batch13[16]'(by decide), batch13[19]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch14[57]'(by decide),
  batch15[60]'(by decide), batch19[37]'(by decide), batch19[39]'(by decide), batch19[62]'(by decide), batch20[9]'(by decide), batch20[12]'(by decide),
  batch20[47]'(by decide), batch20[50]'(by decide), batch20[54]'(by decide), batch21[8]'(by decide), batch23[25]'(by decide), batch23[36]'(by decide),
  batch23[37]'(by decide), batch23[60]'(by decide), batch24[2]'(by decide), batch24[46]'(by decide), batch24[47]'(by decide), batch24[51]'(by decide),
  batch25[35]'(by decide), batch25[42]'(by decide), batch26[26]'(by decide), batch26[33]'(by decide), batch40[51]'(by decide), batch44[18]'(by decide),
  batch45[29]'(by decide), batch45[31]'(by decide), batch54[19]'(by decide), batch54[21]'(by decide), batch54[22]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys259.contains
  exactCore := true

private def localIndex259 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615342167, 3, [3, 7, 8, 9], 25⟩, ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩,
  ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩, ⟨4433615354383, 3, [3, 4, 7, 8], 39⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615317527, 3, [3, 4, 7, 8], 39⟩,
  ⟨4433615604279, 3, [4, 5, 7, 8], 33⟩, ⟨4433615608343, 3, [3, 4, 7, 8], 33⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩, ⟨4433615833623, 3, [3, 5, 7, 8], 33⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623763471, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433623697943, 3, [3, 7, 8, 9], 25⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433624193559, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4433632119559, 3, [3, 4, 6, 8], 31⟩, ⟨4433632123399, 3, [3, 4, 6, 8], 31⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩,
  ⟨4433648896567, 3, [3, 6, 7, 8], 39⟩, ⟨4433648865815, 3, [3, 6, 7, 8], 39⟩, ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4450795178519, 3, [0, 3, 7, 8], 31⟩, ⟨4433615309495, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433623697975, 3, [3, 6, 7, 8], 27⟩, ⟨4433623702039, 3, [3, 6, 7, 8], 27⟩, ⟨4433623730831, 3, [3, 6, 7, 8], 39⟩, ⟨4433623702103, 3, [3, 4, 5, 8], 39⟩, ⟨4433623702167, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound259 : checkSeedIndex localPlan259 localIndex259 = true :=
  index_of_summary_map localPlan259 (by decide +kernel)

private def localTags259 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 394144716934061037178500779710954254960626608009780002841, 2394559359065967566777467215267754957921496572489371665, 395671198395310206911431453638846106525374003785238511642,
  2394559359065967566777140790297240270102682613892448261, 393857366712105294131081543864360692986157317429401681946, 2490341791983227017628437842874368203332811927638052875, 389152671640847142028118910463078108271663360921042975,
  1819864762097626364784643439009141756079372721361063971, 394336312490181109846327844172357049784776217049972670488, 484895551822622431352333455017877851967934779259686931, 2490341791983227017628437837893518433516408450907574275,
  393378456009533544542015496142122744231665440502621143071, 670580888715429502006457958701318564316978909129674797, 2969248110027757063383897408405693854028420031537414152, 396539222216406785091694044940699402011146022465956806688,
  383128271127733458466140509775528054455481594871353350, 3256601254607680139049144342970379946981235082668605486, 392708016978623624847167253988399056553463399338341433380, 478972085685111491453988551287085447524513432202776577,
  392510473019092964325770993194886011111963133787126235149, 394815151579217222204992734524836724433678932818741694464, 1245159935487556992208201850657653875583622302344019972, 395485675377779626402608425912393868559414752672688046098,
  394240534351248642469619164993040307057205859168714297375, 6040238655536160772212590362543571769566171078477811727, 3065036388862362857052744223633632370134420816694345731, 1819864762099028349331640303185924122440981222234787889,
  396347658812341513484175763422406275279617617370474414104, 1245160026409099511998084738034467320933465771953492009, 397107914426840528052396346671011749016444380731477266467, 394713390143880764788029747173966284597049196331858788415,
  287354607644012492112763562984297827739814860108791871, 8081363322076487699861173305348
]

private theorem localCoverage259 :
    indexedCliqueCoverage localPlan259 localIndex259 4433623763463 35183560358911 localTags259 = true := by decide +kernel

theorem localCovered259 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623763463 x) (upper : packedSubset x 35183560358911)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan259 localIndex259 localIndexSound259
    localCoverage259 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows259 kept (equal rfl ▸ correct) noClique absent

private def localKeys260 : List Nat := []

private def localRows260 : List SemanticReceipt := []

private theorem alignedRows260 :
    localRows260.map SemanticReceipt.core = localKeys260.map (fun c => c % 2^36) := by rfl

private def localPlan260 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group59_sharedEarTable
  accepted := localKeys260.contains
  exactCore := true

private def localIndex260 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound260 : checkSeedIndex localPlan260 localIndex260 = true :=
  index_of_summary_map localPlan260 (by decide +kernel)

private def localTags260 : Array Nat :=
  #[
  631363141643
]

private theorem localCoverage260 :
    indexedCliqueCoverage localPlan260 localIndex260 4433623762439 35183560359935 localTags260 = true := by decide +kernel

theorem localCovered260 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623762439 x) (upper : packedSubset x 35183560359935)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan260 localIndex260 localIndexSound260
    localCoverage260 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows260 kept (equal rfl ▸ correct) noClique absent

private def localKeys261 : List Nat := []

private def localRows261 : List SemanticReceipt := []

private theorem alignedRows261 :
    localRows261.map SemanticReceipt.core = localKeys261.map (fun c => c % 2^36) := by rfl

private def localPlan261 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group59_sharedEarTable
  accepted := localKeys261.contains
  exactCore := true

private def localIndex261 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound261 : checkSeedIndex localPlan261 localIndex261 = true :=
  index_of_summary_map localPlan261 (by decide +kernel)

private def localTags261 : Array Nat :=
  #[
  119
]

private theorem localCoverage261 :
    indexedCliqueCoverage localPlan261 localIndex261 4433623892487 35183560491007 localTags261 = true := by decide +kernel

theorem localCovered261 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433623892487 x) (upper : packedSubset x 35183560491007)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan261 localIndex261 localIndexSound261
    localCoverage261 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows261 kept (equal rfl ▸ correct) noClique absent

private def localKeys262 : List Nat := []

private def localRows262 : List SemanticReceipt := []

private theorem alignedRows262 :
    localRows262.map SemanticReceipt.core = localKeys262.map (fun c => c % 2^36) := by rfl

private def localPlan262 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group59_sharedEarTable
  accepted := localKeys262.contains
  exactCore := true

private def localIndex262 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound262 : checkSeedIndex localPlan262 localIndex262 = true :=
  index_of_summary_map localPlan262 (by decide +kernel)

private def localTags262 : Array Nat :=
  #[
  46
]

private theorem localCoverage262 :
    indexedCliqueCoverage localPlan262 localIndex262 4433619468807 35183556059687 localTags262 = true := by decide +kernel

theorem localCovered262 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619468807 x) (upper : packedSubset x 35183556059687)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan262 localIndex262 localIndexSound262
    localCoverage262 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows262 kept (equal rfl ▸ correct) noClique absent

private def localKeys263 : List Nat := [4433619468823, 4433619730967, 4433619993111, 4433636246039, 4433686577687, 4435766952471, 4442209403415, 4442276512279, 4450799338007, 4571058422295]

private def localRows263 : List SemanticReceipt := [(ofOriginal (liftPart7_2[5]'(by decide))), (ofCompact SevenBitmap.row23 SevenBitmap.bank23 SevenBitmap.checked23), (ofCompact SevenBitmap.row32 SevenBitmap.bank32 SevenBitmap.checked32), (ofCompact SevenBitmap.row268 SevenBitmap.bank268 SevenBitmap.checked268), (ofCompact SevenBitmap.row346 SevenBitmap.bank346 SevenBitmap.checked346), (ofCompact SevenBitmap.row807 SevenBitmap.bank807 SevenBitmap.checked807), (ofCompact SevenBitmap.row1051 SevenBitmap.bank1051 SevenBitmap.checked1051), (ofCompact SevenBitmap.row1067 SevenBitmap.bank1067 SevenBitmap.checked1067), (ofCompact SevenBitmap.row1171 SevenBitmap.bank1171 SevenBitmap.checked1171), (ofOriginal (liftPart7_2[5]'(by decide)))]

private theorem alignedRows263 :
    localRows263.map SemanticReceipt.core = localKeys263.map (fun c => c % 2^36) := by rfl

private def localPlan263 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[38]'(by decide), batch0[51]'(by decide), batch0[56]'(by decide),
  batch0[62]'(by decide), batch1[14]'(by decide), batch1[18]'(by decide), batch1[19]'(by decide), batch1[23]'(by decide), batch1[28]'(by decide),
  batch1[35]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[59]'(by decide), batch1[60]'(by decide),
  batch1[61]'(by decide), batch1[63]'(by decide), batch2[0]'(by decide), batch2[2]'(by decide), batch2[3]'(by decide), batch2[4]'(by decide),
  batch2[5]'(by decide), batch2[20]'(by decide), batch2[34]'(by decide), batch2[35]'(by decide), batch2[36]'(by decide), batch5[9]'(by decide),
  batch5[22]'(by decide), batch5[27]'(by decide), batch6[40]'(by decide), batch6[48]'(by decide), batch6[55]'(by decide), batch6[57]'(by decide),
  batch8[20]'(by decide), batch8[24]'(by decide), batch8[34]'(by decide), batch11[27]'(by decide), batch11[30]'(by decide), batch11[48]'(by decide),
  batch11[56]'(by decide), batch12[1]'(by decide), batch13[7]'(by decide), batch13[8]'(by decide), batch13[28]'(by decide), batch13[41]'(by decide),
  batch13[42]'(by decide), batch13[49]'(by decide), batch14[8]'(by decide), batch14[47]'(by decide), batch14[63]'(by decide), batch15[5]'(by decide),
  batch15[34]'(by decide), batch15[37]'(by decide), batch15[51]'(by decide), batch16[37]'(by decide), batch16[40]'(by decide), batch16[41]'(by decide),
  batch16[63]'(by decide), batch17[22]'(by decide), batch17[32]'(by decide), batch17[33]'(by decide), batch17[43]'(by decide), batch26[10]'(by decide),
  batch38[48]'(by decide), batch39[58]'(by decide), batch44[15]'(by decide), batch53[51]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys263.contains
  exactCore := true

private def localIndex263 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433619477015, 3, [0, 3, 4, 8], 14⟩, ⟨4433648837143, 3, [4, 5, 6, 8], 27⟩, ⟨4433653023255, 3, [0, 3, 8, 9], 19⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4435796312599, 3, [0, 3, 4, 9], 26⟩, ⟨4435829867031, 3, [0, 3, 4, 9], 21⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4437914436119, 3, [3, 7, 8, 9], 17⟩,
  ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩,
  ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4573201711623, 3, [0, 3, 4, 7], 21⟩, ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩,
  ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533131096599, 3, [0, 3, 8, 9], 31⟩, ⟨22025801581079, 3, [0, 7, 8, 9], 15⟩, ⟨22025801843223, 3, [0, 7, 8, 9], 15⟩, ⟨22025805513239, 3, [0, 4, 9], 14⟩, ⟨4433619739159, 3, [0, 4, 5, 8], 41⟩,
  ⟨4433620001303, 2, [0, 3, 4, 5, 8], 29⟩, ⟨4433620255255, 3, [0, 3, 5, 8], 28⟩, ⟨4433632838167, 3, [0, 4, 5], 30⟩, ⟨4433636254231, 3, [0, 3, 4, 8], 27⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433636770327, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433686585879, 2, [0, 3, 4, 8, 9], 21⟩, ⟨4433687101975, 3, [3, 5, 6, 8], 25⟩, ⟨4433703354903, 3, [3, 4, 8, 9], 19⟩, ⟨4435766960647, 3, [0, 3, 4, 8], 26⟩, ⟨4435767214599, 3, [0, 4, 5], 23⟩, ⟨4435783729687, 3, [0, 3, 4, 8], 26⟩,
  ⟨4435813089815, 3, [0, 6, 7, 8], 31⟩, ⟨4435863421463, 3, [0, 6, 7, 8], 26⟩, ⟨4437914698263, 2, [2, 3, 5, 7, 8], 24⟩, ⟨4437914960407, 3, [3, 7, 8, 9], 27⟩, ⟨4437931213335, 3, [3, 6, 7, 8], 31⟩, ⟨4437944320535, 3, [3, 5, 6, 7], 27⟩,
  ⟨4437947990551, 3, [0, 3, 5, 8], 39⟩, ⟨4437981544983, 3, [3, 7, 8, 9], 21⟩, ⟨4440061919767, 3, [0, 3, 7], 26⟩, ⟨4442209411607, 3, [0, 3, 4, 8], 23⟩, ⟨4442226180631, 2, [0, 3, 4, 6, 8], 23⟩, ⟨4442242957847, 3, [0, 3, 8, 9], 21⟩,
  ⟨4444356887047, 3, [0, 3, 4, 9], 21⟩, ⟨4444419801623, 3, [0, 4, 6, 7], 30⟩, ⟨4446504370711, 3, [3, 4, 7], 30⟩, ⟨4450799346199, 2, [2, 3, 4, 7, 8], 22⟩, ⟨4450799600151, 3, [2, 5, 7, 8], 25⟩, ⟨4450799862295, 3, [0, 3, 7, 8], 19⟩,
  ⟨4450866446871, 2, [2, 3, 6, 7, 8], 22⟩, ⟨4452946821655, 3, [0, 3, 7], 26⟩, ⟨4455090635287, 3, [0, 3, 5, 7], 35⟩, ⟨4455094305303, 3, [2, 3, 7, 8], 29⟩, ⟨4459389272599, 3, [0, 3, 7, 8], 28⟩, ⟨4433653031447, 2, [0, 3, 4, 6, 8], 28⟩,
  ⟨4442276520471, 2, [0, 3, 4, 6, 8], 24⟩, ⟨4444390441495, 3, [0, 4, 7], 23⟩, ⟨22025805513239, 3, [0, 3, 8, 9], 17⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound263 : checkSeedIndex localPlan263 localIndex263 = true :=
  index_of_summary_map localPlan263 (by decide +kernel)

private def localTags263 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516443276452288900091283559343682740572631776037896230, 394714950959435157317303040130618898715384660806133485569, 4501769958324537076477600872235381652551118608591294466,
  3639730985919905700024599828365095840528337522694033436, 392420628758583183925233907442708872229829266793837363239, 392420628758270621635117923711117645109933828549336109079, 3831295851576018959288342646390428756432098235636518934,
  392324875555275986643968228904767001631591816441151291433, 3448164658739854662754041457675961535347633993870872637, 394714950959435157317303040130618898715384660806133481509, 3927078284404075429324747538668299834672162387383095298,
  398071703142412399732221281557644084281784704677616287787, 393180939818221790701303096523514931395995056162862137377, 392797817394551557648300722009475803690692514093782011904, 3256601254609079741635145372821790558916538567005048851,
  3256601254607680160431346537692577650591432063026987044, 397395304017149224244550271668221544424952661235168772132, 3448164658739854662753715032651122072837424664817963027, 394714950959435157317303040130618898715384660806133481509,
  3256601254607680160395002915737813101016573895644352514, 2496351578551805465117416280367405080408932455962443812, 393665778462400668519257756632181002141093270486834479135, 392797820317599434821366297474978278422503363211351167028,
  2969248110027757084771294910651841671204675714522615877, 4501769958324537076477600872235381652551101162167795744, 397969991306497871323022951445313347926144005219273412635, 392995330663752059148926058045734580852249096299234856961,
  392797818856075496404972097054267005410783922952144748575, 2394559359067367149580492928257570990966269142600126465, 4118641688536249953008549040915959535464155373025296410, 393474301286463688890057560446676688583937914557701226540,
  3065036388863750209634502372875026541244624276404834348, 393468279900052390963295359626819251513346728522865049633, 393761559433458096467912501913321042330909614588969095183, 2969248110027757063383897413380499639215516188041154604,
  102683191934184918876392523241048728255771280983516577824, 3065036480497513591562646543966296172166544284985132081, 395479667143678839185556558400717478675351986545860149281, 17717010501697
]

private theorem localCoverage263 :
    indexedCliqueCoverage localPlan263 localIndex263 4433619468823 35183556059671 localTags263 = true := by decide +kernel

theorem localCovered263 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619468823 x) (upper : packedSubset x 35183556059671)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan263 localIndex263 localIndexSound263
    localCoverage263 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows263 kept (equal rfl ▸ correct) noClique absent

private def localKeys264 : List Nat := [4433619468855, 4433636246071]

private def localRows264 : List SemanticReceipt := [(ofCompact SevenBitmap.row1310 SevenBitmap.bank1310 SevenBitmap.checked1310), (ofCompact SevenBitmap.row271 SevenBitmap.bank271 SevenBitmap.checked271)]

private theorem alignedRows264 :
    localRows264.map SemanticReceipt.core = localKeys264.map (fun c => c % 2^36) := by rfl

private def localPlan264 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[62]'(by decide), batch1[14]'(by decide), batch1[36]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch4[49]'(by decide),
  batch5[6]'(by decide), batch5[14]'(by decide), batch6[55]'(by decide), batch6[57]'(by decide), batch7[23]'(by decide), batch8[17]'(by decide),
  batch11[23]'(by decide), batch13[0]'(by decide), batch14[42]'(by decide), batch16[31]'(by decide), batch22[43]'(by decide), batch26[18]'(by decide),
  batch26[51]'(by decide), batch27[28]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys264.contains
  exactCore := true

private def localIndex264 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩,
  ⟨4433619730999, 3, [4, 7, 8, 9], 28⟩, ⟨4433619993143, 3, [5, 7, 8, 9], 28⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433636770327, 3, [3, 4, 5, 8], 31⟩, ⟨4433653023287, 3, [1, 3, 8, 9], 31⟩, ⟨4433686577719, 3, [1, 3, 8, 9], 25⟩,
  ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4450799338039, 3, [3, 7, 8], 23⟩, ⟨4433620255287, 3, [5, 6, 7, 8], 35⟩, ⟨4433653547575, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433669800503, 3, [1, 3, 6, 8], 31⟩, ⟨4433687102007, 3, [5, 6, 7, 8], 33⟩
]

private theorem localIndexSound264 : checkSeedIndex localPlan264 localIndex264 = true :=
  index_of_summary_map localPlan264 (by decide +kernel)

private def localTags264 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516419892426091605551130956932732382730768347191246886, 3448164658739854662754038922323986563390626812920336385, 3448164658739854662753715037594419306511904317584183313,
  393851406617350617076834546848584695846549209202915545104, 3448164658739854662753715032651121611660660069229858816, 393182455418569262333862088526576247191022987912122073125, 3256601254607680160275577948792438406621649736279592962,
  2969248110027757084677831348769769933124544609114980388, 394527843741344159221762250333425176250245510049772404768, 392324862311196541485843745764445320057824701314856325135, 393468282732134144862244960086855029504911452278405468181,
  1397561063148390419260705892587057143287808
]

private theorem localCoverage264 :
    indexedCliqueCoverage localPlan264 localIndex264 4433619468855 35183556059703 localTags264 = true := by decide +kernel

theorem localCovered264 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619468855 x) (upper : packedSubset x 35183556059703)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan264 localIndex264 localIndexSound264
    localCoverage264 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows264 kept (equal rfl ▸ correct) noClique absent

private def localKeys265 : List Nat := [4433619468815, 4433619468831, 4433619468847, 4433636246031, 4433636246047, 4433636246063]

private def localRows265 : List SemanticReceipt := [(ofCompact SevenBitmap.row1307 SevenBitmap.bank1307 SevenBitmap.checked1307), (ofCompact SevenBitmap.row1308 SevenBitmap.bank1308 SevenBitmap.checked1308), (ofCompact SevenBitmap.row1309 SevenBitmap.bank1309 SevenBitmap.checked1309), (ofCompact SevenBitmap.row267 SevenBitmap.bank267 SevenBitmap.checked267), (ofCompact SevenBitmap.row269 SevenBitmap.bank269 SevenBitmap.checked269), (ofCompact SevenBitmap.row270 SevenBitmap.bank270 SevenBitmap.checked270)]

private theorem alignedRows265 :
    localRows265.map SemanticReceipt.core = localKeys265.map (fun c => c % 2^36) := by rfl

private def localPlan265 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[37]'(by decide), batch0[39]'(by decide), batch0[40]'(by decide),
  batch0[55]'(by decide), batch0[62]'(by decide), batch1[0]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide),
  batch1[46]'(by decide), batch1[52]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[19]'(by decide),
  batch2[36]'(by decide), batch2[37]'(by decide), batch5[12]'(by decide), batch5[13]'(by decide), batch5[26]'(by decide), batch6[54]'(by decide),
  batch6[56]'(by decide), batch7[31]'(by decide), batch7[47]'(by decide), batch8[7]'(by decide), batch8[23]'(by decide), batch18[52]'(by decide),
  batch19[9]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys265.contains
  exactCore := true

private def localIndex265 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433619730959, 3, [4, 7, 8, 9], 21⟩, ⟨4433619993103, 3, [5, 7, 8, 9], 19⟩,
  ⟨4433653023247, 3, [1, 3, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4433686577679, 3, [1, 3, 8, 9], 27⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533131096591, 2, [3, 5, 8, 9], 16⟩,
  ⟨22025805513239, 3, [0, 4, 9], 14⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4433619993119, 3, [5, 6, 7, 8], 29⟩, ⟨4433619993135, 3, [5, 6, 7, 8], 29⟩, ⟨4433620255247, 3, [5, 6, 7, 8], 37⟩, ⟨4433636508175, 3, [4, 5, 8], 30⟩,
  ⟨4433636770319, 3, [5, 6, 7, 8], 39⟩, ⟨4433653547535, 3, [3, 5, 6, 8], 29⟩, ⟨4433669800463, 3, [1, 3, 6, 8], 31⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433687101967, 3, [5, 6, 7, 8], 29⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩,
  ⟨22025818096143, 2, [2, 4, 7, 8, 9], 14⟩
]

private theorem localIndexSound265 : checkSeedIndex localPlan265 localIndex265 = true :=
  index_of_summary_map localPlan265 (by decide +kernel)

private def localTags265 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 103349243560283153094380532062141053799501915859403997220, 3160818821781010340848029327366075423671774990721617937, 3160818821779622329068166443285702032488552510121050146,
  3256601254607680160228846564001282107893428872947171362, 3160818821779622307883595181234233849553149737239445540, 103257917222643039134312495180136458202431801650525241378, 3065036479828491235399032410127234375716124618814194743,
  2394559450567315871634289456334882555000988751016099873, 393378453086374162281630171162929751001817277367156932634, 3160818821779622307883271846162133551837773244700102666, 3065036388863757355382473519581105846632767788704596002,
  394432059847549680243077513051754859486706703949971456033, 3448164658739854662753715032651046163324459491512881155, 393948711958145841685014926498940418194283906781441032229, 3256601254607680160228846564001282107893428907573973008,
  3256601254607680139049467598808348752586556604984852516, 3448164658739854662754038209259643436611826926110507044, 3256601254607680139049144347904081609822534763511877638, 103349243627899012536325381427277351602171747945536618532,
  3160818821781010340848029327366075423671774990721617937, 2298771171643513222274693912872118649457001862799818786, 393282670653546105811593766349878909567931707821609582617, 393378453086374159538264548827789854627698042543701430281,
  2394559359065967566777140795197092508064462341778509834, 4118641688536249953008549040915959535464155373025296410, 393378453086084252594028825625152427624944253118723325996, 393282670653546101387943765565113023854575933194207039498,
  393282670653546101387933380971395954199318872201281277961, 393186888220718049341542106867194244904394049352982532105, 3927078284404075429324747538668223777602414632341471257, 393474216519680928685955056103525895972762256337124720683,
  393378453086084250531248384568826817216902846226830594059, 3256601254607680139049144342970379948134737185518194698, 3160818821779622329057781770339260918700513711964291108, 392612219931180596231510009042798058528876288047558426658,
  63
]

private theorem localCoverage265 :
    indexedCliqueCoverage localPlan265 localIndex265 4433619468815 35183556059711 localTags265 = true := by decide +kernel

theorem localCovered265 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619468815 x) (upper : packedSubset x 35183556059711)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan265 localIndex265 localIndexSound265
    localCoverage265 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows265 kept (equal rfl ▸ correct) noClique absent

private def localKeys266 : List Nat := [4433619469079, 4433619469111, 4433619731223, 4433619993367, 4571058422551]

private def localRows266 : List SemanticReceipt := [(ofOriginal (liftPart7_3[4]'(by decide))), (ofCompact SevenBitmap.row1311 SevenBitmap.bank1311 SevenBitmap.checked1311), (ofCompact SevenBitmap.row24 SevenBitmap.bank24 SevenBitmap.checked24), (ofCompact SevenBitmap.row34 SevenBitmap.bank34 SevenBitmap.checked34), (ofOriginal (liftPart7_3[4]'(by decide)))]

private theorem alignedRows266 :
    localRows266.map SemanticReceipt.core = localKeys266.map (fun c => c % 2^36) := by rfl

private def localPlan266 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[62]'(by decide), batch1[14]'(by decide), batch1[18]'(by decide),
  batch1[35]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch1[60]'(by decide),
  batch1[61]'(by decide), batch2[0]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide), batch2[27]'(by decide), batch2[29]'(by decide),
  batch4[49]'(by decide), batch4[51]'(by decide), batch5[6]'(by decide), batch5[14]'(by decide), batch6[25]'(by decide), batch6[34]'(by decide),
  batch6[42]'(by decide), batch7[14]'(by decide), batch7[23]'(by decide), batch7[26]'(by decide), batch7[39]'(by decide), batch8[17]'(by decide),
  batch8[18]'(by decide), batch11[23]'(by decide), batch11[25]'(by decide), batch11[42]'(by decide), batch11[58]'(by decide), batch12[55]'(by decide),
  batch13[0]'(by decide), batch13[1]'(by decide), batch13[25]'(by decide), batch13[33]'(by decide), batch14[2]'(by decide), batch14[42]'(by decide),
  batch14[44]'(by decide), batch14[60]'(by decide), batch15[44]'(by decide), batch16[25]'(by decide), batch16[31]'(by decide), batch16[33]'(by decide),
  batch22[43]'(by decide), batch22[44]'(by decide), batch26[18]'(by decide), batch27[28]'(by decide), batch27[29]'(by decide), batch36[9]'(by decide),
  batch51[17]'(by decide), batch52[14]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys266.contains
  exactCore := true

private def localIndex266 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4435796312599, 3, [0, 3, 4, 9], 26⟩,
  ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩,
  ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619730999, 3, [4, 7, 8, 9], 28⟩, ⟨4433619993143, 3, [5, 7, 8, 9], 28⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩,
  ⟨4433636246295, 3, [3, 4, 8, 9], 29⟩, ⟨4433649091351, 3, [0, 5, 8, 9], 23⟩, ⟨4433653023287, 3, [1, 3, 8, 9], 31⟩, ⟨4433653023511, 3, [0, 3, 8, 9], 23⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433686577719, 3, [1, 3, 8, 9], 25⟩,
  ⟨4433686577943, 3, [0, 3, 8, 9], 21⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435766952727, 3, [0, 5, 8], 23⟩, ⟨4435779535639, 3, [0, 7, 8], 26⟩, ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩,
  ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914436375, 3, [3, 7, 8, 9], 29⟩, ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4440057725719, 3, [0, 3, 7, 8], 26⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442209403671, 3, [0, 3, 8, 9], 21⟩, ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450799338039, 3, [3, 7, 8], 23⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩,
  ⟨4433620255287, 3, [5, 6, 7, 8], 35⟩, ⟨4433620255511, 3, [0, 3, 5, 8], 30⟩, ⟨4433653547575, 3, [5, 6, 7, 8], 29⟩, ⟨4433687102007, 3, [5, 6, 7, 8], 33⟩, ⟨4433687102231, 3, [5, 6, 7, 8], 29⟩, ⟨4437981545239, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435796836887, 3, [0, 5, 7, 8], 37⟩, ⟨4442310066967, 3, [0, 3, 6, 8], 29⟩
]

private theorem localIndexSound266 : checkSeedIndex localPlan266 localIndex266 = true :=
  index_of_summary_map localPlan266 (by decide +kernel)

private def localTags266 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683212395297045510690178397052266946895518952583331874, 393947203665395756625269750598968570020836416908109481009, 396826550515948099521379239689686793493356739732165428272,
  395383899326512482116171754158367399816272927343100690465, 3448164750397300357516199266270988198190473947459883055, 3256601254607680139049469579564396083517834451920748581, 3160818913303268635565784994371094058610469339542519844,
  3160818821781020549313843787143119224900547264387219490, 3065036388862362878372641232891109222589717410224537634, 3160818821781018507770222277224538231636676016368386081, 2490341791984623898095699476836742274458681168462348322,
  4214425582865943753947872057650424778259874019039772703, 3166768686647245640455040399292121069059564274996805679, 3160818821779622329291434732828889477283263304006107170, 2298771171688123560246950759801184532069404528454402082,
  3927078284404075429324747538668223777602414632341471257, 396634988572649922220723554819135222815030570337763590187, 392893596904310834441591539337133100071029620370265473058, 392324881310717826787581682412348145370650703536799420416,
  392797815933005318486713508102874286083726832405984710665, 394144754932568390918054148901623906170157159788363452416, 3543948553069548463693038366298161444731910337900707853, 392516427199934278260096875756508104929917049604829282342,
  3448164658739854662754039952310651375149126647280177153, 3448164658739854662753715037610135655767454836097814557, 394809216330391797613308513740569355435566471569714712602, 3448164658739854662753715032651121851473118192252555264,
  394617654387783561506013720362175566787614129175146795032, 3160818821779622307883271851124774170486130803414142976, 1825858472482709773933139260083062725283096784080732194, 396251930454761828143854989017594688134022902388478246936,
  393186873605900997088410166158429940217315038072663904291, 325949670448244813762330865373225
]

private theorem localCoverage266 :
    indexedCliqueCoverage localPlan266 localIndex266 4433619469063 35183556059959 localTags266 = true := by decide +kernel

theorem localCovered266 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619469063 x) (upper : packedSubset x 35183556059959)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan266 localIndex266 localIndexSound266
    localCoverage266 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows266 kept (equal rfl ▸ correct) noClique absent

private def localKeys267 : List Nat := []

private def localRows267 : List SemanticReceipt := []

private theorem alignedRows267 :
    localRows267.map SemanticReceipt.core = localKeys267.map (fun c => c % 2^36) := by rfl

private def localPlan267 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide),
  batch1[37]'(by decide), batch1[46]'(by decide), batch1[52]'(by decide), batch5[12]'(by decide), batch5[13]'(by decide), batch5[17]'(by decide),
  batch5[26]'(by decide), batch6[25]'(by decide), batch6[34]'(by decide), batch6[54]'(by decide), batch6[56]'(by decide), batch7[31]'(by decide),
  batch7[39]'(by decide), batch7[47]'(by decide), batch8[7]'(by decide), batch8[23]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys267.contains
  exactCore := true

private def localIndex267 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩,
  ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433619993119, 3, [5, 6, 7, 8], 29⟩, ⟨4433619993135, 3, [5, 6, 7, 8], 29⟩, ⟨4433619993359, 3, [5, 6, 7, 8], 25⟩,
  ⟨4433620255247, 3, [5, 6, 7, 8], 37⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433636508175, 3, [4, 5, 8], 30⟩, ⟨4433636770319, 3, [5, 6, 7, 8], 39⟩, ⟨4433653547535, 3, [3, 5, 6, 8], 29⟩,
  ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433669800463, 3, [1, 3, 6, 8], 31⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433687101967, 3, [5, 6, 7, 8], 29⟩
]

private theorem localIndexSound267 : checkSeedIndex localPlan267 localIndex267 = true :=
  index_of_summary_map localPlan267 (by decide +kernel)

private def localTags267 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 3448164658739854662754037813112786143956938047610748964, 3448164658739854662753715037577494086778941767401607169, 392414692047788846272123596510614355767173678785815384065,
  3448164658739854662753715032651121353402302327492644872, 392414692047788846272123596510614355767173678785815384065, 392707984734799869921237286830576427804432131821238947848, 3448164658739854662753715032651046163324477075377688597,
  3256601254607680139049468470310882743894429041032695809, 1251141952276176935320986213609665595309747093595291684, 393091094005111475275090819037487314770520854660690149394, 392995323354882145469566636569825634653593263124945178631,
  392995323354882145469566636569825634652446534065530933254, 392899540922233877188108486642981223518165826819680702470, 392995323354882145469566636569825634652446516563539136517, 392899540922233877188108486642981223518165826819680702470,
  3065036388862362857052744228583050178165571852184064005, 2969248201261492682695525774904850874117023617198981153, 393761588663403023374120540095961300402900330499859873824, 3160818821779622307883271846162057882137265992821248012,
  3256601254607680160202884683561750677093635712987955234, 3256601254607680139049467202661491459931667692125224996, 3448164658739854662754037813112786143956938013251010596, 3256601254607680139049144347898036888489333852731346945,
  3448164658739854662754037813112786143956938013251010596, 2298771171487402199894979049063695696395400971947085825, 392803758489405820739163191906986966268517023656760180761, 392899540922055471226520241657848937771984622429935964164,
  4996328492187815271834696552453
]

private theorem localCoverage267 :
    indexedCliqueCoverage localPlan267 localIndex267 4433619469071 35183556059967 localTags267 = true := by decide +kernel

theorem localCovered267 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619469071 x) (upper : packedSubset x 35183556059967)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan267 localIndex267 localIndexSound267
    localCoverage267 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows267 kept (equal rfl ▸ correct) noClique absent

private def localKeys268 : List Nat := [4433619468951, 4433619993239, 4433686577815]

private def localRows268 : List SemanticReceipt := [(ofOriginal (liftPart7_3[3]'(by decide))), (ofCompact SevenBitmap.row33 SevenBitmap.bank33 SevenBitmap.checked33), (ofCompact SevenBitmap.row347 SevenBitmap.bank347 SevenBitmap.checked347)]

private theorem alignedRows268 :
    localRows268.map SemanticReceipt.core = localKeys268.map (fun c => c % 2^36) := by rfl

private def localPlan268 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[32]'(by decide),
  batch0[41]'(by decide), batch0[42]'(by decide), batch0[56]'(by decide), batch0[57]'(by decide), batch1[4]'(by decide), batch1[14]'(by decide),
  batch1[27]'(by decide), batch1[28]'(by decide), batch1[36]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[49]'(by decide), batch1[56]'(by decide), batch1[61]'(by decide), batch1[63]'(by decide), batch2[0]'(by decide),
  batch2[3]'(by decide), batch2[12]'(by decide), batch2[28]'(by decide), batch3[55]'(by decide), batch3[62]'(by decide), batch4[20]'(by decide),
  batch4[38]'(by decide), batch4[49]'(by decide), batch4[50]'(by decide), batch5[8]'(by decide), batch5[12]'(by decide), batch5[13]'(by decide),
  batch5[16]'(by decide), batch5[59]'(by decide), batch6[3]'(by decide), batch6[33]'(by decide), batch7[25]'(by decide), batch8[10]'(by decide),
  batch8[24]'(by decide), batch8[28]'(by decide), batch10[52]'(by decide), batch11[24]'(by decide), batch11[57]'(by decide), batch12[59]'(by decide),
  batch13[0]'(by decide), batch13[24]'(by decide), batch13[41]'(by decide), batch13[42]'(by decide), batch13[48]'(by decide), batch13[49]'(by decide),
  batch14[42]'(by decide), batch14[43]'(by decide), batch14[63]'(by decide), batch15[51]'(by decide), batch15[59]'(by decide), batch16[32]'(by decide),
  batch16[55]'(by decide), batch17[32]'(by decide), batch17[33]'(by decide), batch17[43]'(by decide), batch26[3]'(by decide), batch26[10]'(by decide),
  batch26[19]'(by decide), batch27[28]'(by decide), batch38[31]'(by decide), batch38[47]'(by decide), batch41[20]'(by decide), batch51[17]'(by decide),
  batch51[39]'(by decide), batch53[51]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys268.contains
  exactCore := true

private def localIndex268 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433632051863, 2, [3, 4, 5, 8, 9], 20⟩, ⟨4433653023255, 3, [0, 3, 8, 9], 19⟩, ⟨4433682383503, 3, [3, 4, 5, 6], 23⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4437914436119, 3, [3, 7, 8, 9], 17⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054228119, 3, [3, 4, 7, 9], 14⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩,
  ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615544983, 2, [3, 4, 5, 6, 7], 30⟩, ⟨4433615807127, 2, [3, 4, 5, 6, 7], 29⟩,
  ⟨4433619468983, 3, [0, 3, 8, 9], 36⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477143, 3, [0, 3, 4, 8], 25⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433619993119, 3, [5, 6, 7, 8], 29⟩, ⟨4433619993135, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433619993231, 3, [5, 6, 7, 8], 25⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632060055, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩, ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩,
  ⟨4433687101975, 3, [3, 5, 6, 8], 25⟩, ⟨4433699160727, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435766952599, 3, [0, 3, 7], 26⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩, ⟨4437910766231, 3, [3, 5, 7, 9], 27⟩,
  ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437927019159, 3, [3, 4, 5, 8], 43⟩, ⟨4437944320535, 3, [3, 5, 6, 7], 27⟩, ⟨4437947990551, 3, [0, 3, 5, 8], 39⟩, ⟨4437977874967, 3, [5, 6, 7, 8], 27⟩, ⟨4437981544983, 3, [3, 7, 8, 9], 21⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442209403543, 3, [3, 4, 7, 9], 21⟩, ⟨4442226180631, 2, [0, 3, 4, 6, 8], 23⟩, ⟨4446504370711, 3, [3, 4, 7], 30⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450799338135, 2, [0, 3, 7, 8, 9], 21⟩,
  ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4455090635287, 3, [0, 3, 5, 7], 35⟩, ⟨4455094305303, 3, [2, 3, 7, 8], 29⟩, ⟨4459389272599, 3, [0, 3, 7, 8], 28⟩, ⟨4433653023415, 3, [3, 5, 6, 8], 35⟩, ⟨4433653031447, 2, [0, 3, 4, 6, 8], 28⟩,
  ⟨4433653547671, 3, [3, 5, 8, 9], 25⟩, ⟨4433687102007, 3, [5, 6, 7, 8], 33⟩, ⟨4442242957975, 3, [3, 7, 8, 9], 31⟩, ⟨4442276512407, 3, [3, 4, 6, 7], 27⟩, ⟨4450799862423, 3, [2, 3, 7, 8], 25⟩, ⟨4435796836887, 3, [0, 5, 7, 8], 37⟩,
  ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound268 : checkSeedIndex localPlan268 localIndex268 = true :=
  index_of_summary_map localPlan268 (by decide +kernel)

private def localTags268 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394809232407132819108096320801740618935479151812468146209, 394234542194780897367734729214398460806516002342262866992, 3448164749349185388608735833832457283258592854014955546,
  394719388055390334840163500175750502549614267198752165943, 3448164658739854662754041061530314404430437971614830594, 394714950959435156636738306288741971788635445942597058597, 394527884572780688712521972813154966388280979658176008194,
  3639730985919905678927973802494165375507540887989915648, 396635063109389530973222099384759013094716927877637541896, 394432027695539492880945960606284692652440047158267215903, 3448164658739854662753715032651122128178501542806163456,
  2969248110027757064334414237765810747430132147797626887, 4501769958324537076477600872235381652551101162167795744, 3256601345551526147377216015501247043345894179400060954, 2496358886193793166825013176659620691471797449623797796,
  27591009905369045497907843644892905700346550465402503199, 3065036480631325527594081694184047365002225332600770599, 2394559359065967566777467136029921129340717717835485216, 396539277754383347490037579788840445005614711759345483802,
  398454891334325353407354340181330583670513981074251448351, 397880141200025789169117910160493119274873892751445332005, 1724076483106915375942133650792302675015672226858930190, 393857368173226421573119429505696986320435866980782178323,
  392899589151832514362566816977565890845551569822680879119, 1251143413599405242198206012334796156745425596127445016, 394144690535463323188823855433392483199390816430921547794, 393474238442250092841053008087334803532824310859523100688,
  1819864762097626385829347130159919551755460742937579530, 393761582817307271048602543377538334987815769816362975256, 396156098331168010770740112605673521970815072969859665932, 4996329700966058963682234732550
]

private theorem localCoverage268 :
    indexedCliqueCoverage localPlan268 localIndex268 4433619468935 35183556059839 localTags268 = true := by decide +kernel

theorem localCovered268 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619468935 x) (upper : packedSubset x 35183556059839)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan268 localIndex268 localIndexSound268
    localCoverage268 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows268 kept (equal rfl ▸ correct) noClique absent

private def localKeys269 : List Nat := []

private def localRows269 : List SemanticReceipt := []

private theorem alignedRows269 :
    localRows269.map SemanticReceipt.core = localKeys269.map (fun c => c % 2^36) := by rfl

private def localPlan269 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[32]'(by decide),
  batch0[41]'(by decide), batch0[57]'(by decide), batch1[4]'(by decide), batch1[27]'(by decide), batch1[36]'(by decide), batch1[37]'(by decide),
  batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch2[12]'(by decide), batch4[39]'(by decide), batch4[51]'(by decide),
  batch5[8]'(by decide), batch5[12]'(by decide), batch5[13]'(by decide), batch5[16]'(by decide), batch5[61]'(by decide), batch7[25]'(by decide),
  batch7[26]'(by decide), batch8[10]'(by decide), batch10[55]'(by decide), batch12[59]'(by decide), batch13[1]'(by decide), batch13[33]'(by decide),
  batch15[44]'(by decide), batch15[63]'(by decide), batch16[33]'(by decide), batch22[21]'(by decide), batch27[14]'(by decide), batch27[29]'(by decide),
  batch36[9]'(by decide), batch38[0]'(by decide), batch38[47]'(by decide), batch44[2]'(by decide), batch47[20]'(by decide), batch53[51]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys269.contains
  exactCore := true

private def localIndex269 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682383503, 3, [3, 4, 5, 6], 23⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨4433619469207, 3, [0, 3, 8, 9], 17⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433619993119, 3, [5, 6, 7, 8], 29⟩, ⟨4433619993135, 3, [5, 6, 7, 8], 29⟩, ⟨4433619993231, 3, [5, 6, 7, 8], 25⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩,
  ⟨4433653023511, 3, [0, 3, 8, 9], 23⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4437910766231, 3, [3, 5, 7, 9], 27⟩, ⟨4437914436375, 3, [3, 7, 8, 9], 29⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩,
  ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795144087, 3, [0, 3, 7, 8], 23⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4433619993495, 3, [0, 3, 8, 9], 19⟩, ⟨4433686578071, 3, [0, 3, 8, 9], 27⟩, ⟨4433687102231, 3, [5, 6, 7, 8], 29⟩,
  ⟨4437981545239, 3, [3, 6, 7, 8], 39⟩, ⟨4442209403799, 3, [3, 7, 8, 9], 31⟩, ⟨4442276512407, 3, [3, 4, 6, 7], 27⟩, ⟨4571054228375, 3, [0, 3, 5, 8], 26⟩, ⟨4433720132503, 3, [3, 5, 6, 8], 35⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound269 : checkSeedIndex localPlan269 localIndex269 = true :=
  index_of_summary_map localPlan269 (by decide +kernel)

private def localTags269 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 396060304206126149286980823789423200254366124410625196065, 392324885695222738780290761546870661162594273554069393408, 395964568541328193445127999195239668337659654913155534880,
  3262558425913060800822458408576483792234289481020739620, 2969248110027757084667448498080738238442880066869788708, 392324901862305471871274522939392199778671380247808639008, 2496342809095952283963345259474243420193455733920632864,
  395677216859052728763897428808670767548246056632229822495, 2490341791983227017628437837893517658774004155964067862, 2975208204693222289625038705497570232270960826511261727, 2394559450121305731606429134468053048740149199454142496,
  1251143413599405242109935698086685510279793193930129434, 393665785678942732920586871987408011579509960455239172114, 393474236980501762704015251730485245444263956399333773324, 392612193623772017051457123448456995998132225780960792587,
  3448164658739854662753715032651046163324459491512877061, 392797815933005318486713183267406768840145205774256181253, 392899564306503997049878927437874653129308747750177509376, 335276085252
]

private theorem localCoverage269 :
    indexedCliqueCoverage localPlan269 localIndex269 4433619469191 35183556060095 localTags269 = true := by decide +kernel

theorem localCovered269 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619469191 x) (upper : packedSubset x 35183556060095)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan269 localIndex269 localIndexSound269
    localCoverage269 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows269 kept (equal rfl ▸ correct) noClique absent

private def localKeys270 : List Nat := []

private def localRows270 : List SemanticReceipt := []

private theorem alignedRows270 :
    localRows270.map SemanticReceipt.core = localKeys270.map (fun c => c % 2^36) := by rfl

private def localPlan270 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[30]'(by decide), batch0[31]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide), batch1[0]'(by decide),
  batch1[14]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide), batch1[36]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide),
  batch1[48]'(by decide), batch1[52]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[55]'(by decide),
  batch3[56]'(by decide), batch4[37]'(by decide), batch5[7]'(by decide), batch5[12]'(by decide), batch5[13]'(by decide), batch5[15]'(by decide),
  batch5[17]'(by decide), batch5[60]'(by decide), batch6[41]'(by decide), batch7[24]'(by decide), batch7[31]'(by decide), batch7[50]'(by decide),
  batch8[23]'(by decide), batch10[53]'(by decide), batch13[0]'(by decide), batch13[33]'(by decide), batch13[41]'(by decide), batch13[42]'(by decide),
  batch14[42]'(by decide), batch15[44]'(by decide), batch15[51]'(by decide), batch15[60]'(by decide), batch26[0]'(by decide), batch26[1]'(by decide),
  batch26[2]'(by decide), batch26[4]'(by decide), batch27[13]'(by decide), batch27[45]'(by decide), batch27[53]'(by decide), batch36[6]'(by decide),
  batch38[37]'(by decide), batch47[19]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys270.contains
  exactCore := true

private def localIndex270 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433619468879, 3, [1, 3, 8, 9], 17⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433686577679, 3, [1, 3, 8, 9], 27⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468911, 3, [1, 3, 8, 9], 39⟩, ⟨4433619731023, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433619993119, 3, [5, 6, 7, 8], 29⟩, ⟨4433619993135, 3, [5, 6, 7, 8], 29⟩, ⟨4433619993167, 3, [3, 5, 8, 9], 23⟩,
  ⟨4433619993359, 3, [5, 6, 7, 8], 25⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433636246095, 3, [3, 5, 6, 8], 31⟩, ⟨4433653023311, 3, [3, 5, 6, 8], 23⟩, ⟨4433653547535, 3, [3, 5, 6, 8], 29⟩, ⟨4433682383447, 3, [3, 4, 5, 6], 23⟩,
  ⟨4433687101967, 3, [5, 6, 7, 8], 29⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4437944320535, 3, [3, 5, 6, 7], 27⟩, ⟨4437947990551, 3, [0, 3, 5, 8], 39⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446504370711, 3, [3, 4, 7], 30⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433653023327, 3, [3, 5, 6, 8], 35⟩, ⟨4433653023343, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433653023351, 3, [3, 5, 6, 8], 35⟩, ⟨4433653023567, 3, [3, 5, 6, 8], 31⟩, ⟨4433682907735, 3, [3, 5, 6, 8], 33⟩, ⟨4433715937879, 3, [3, 5, 6, 8], 27⟩, ⟨4433720132175, 3, [3, 5, 6, 8], 27⟩, ⟨4437977350743, 3, [3, 6, 7, 8], 31⟩,
  ⟨4442272318039, 3, [3, 6, 7, 8], 31⟩, ⟨4433720132183, 3, [3, 5, 6, 8], 35⟩
]

private theorem localIndexSound270 : checkSeedIndex localPlan270 localIndex270 = true :=
  index_of_summary_map localPlan270 (by decide +kernel)

private def localTags270 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 396060302744623125284258840616624910073830110170143850528, 395096554859754637631842934817806127803224078759036583969, 393474216519411937835778805009472980260335881271225815088,
  2490341791984622877305713424858426055628390344922759202, 3448164658741240654143692785985053216099227444604567583, 3448164658739854662753715037625851138011115570467966978, 1724076574719775212002826139026167477077906300621295618,
  396060302744623125284258515617789127007692485921684848659, 395294101743002195619386461263197921417576034231912501284, 392324847696180168176814563727596992894994504755799724074, 1245159934552323935461452070722771085313434659402092583,
  3639730985919905678927973802494165374348972149657763858, 3065036479783889064432044945880538670528744942391590951, 3065036388863750549729942803953301769956563476159791137, 3065036388862362857053069301770113925139342683451097121,
  394815191040341240667202164181567839496759552040341995553, 3256601254607680139049144342970379946981235082936979476, 3448164658739854662754038050800900537996896931987783716, 394240502289333463710242495945413884313123778241999212549,
  3256601254607680139049144342970379946981235082668609540, 395096556321278576026959100176901791276560913789198925860, 6040193440619162153516379391950201999836400949809254411, 3065036388862362857052744223633632370134420816694345731,
  3166815453651505864438862759498132578147149044456226849, 395096556321278576026959102078412751002626322201477120034, 392324847696180168176814563727596992896149132801238634535, 2394559450545028737839475647780691825917843333034676236,
  3256601345440011872631186840456590594173808899698655258, 3256601254607680139049470371819424157164391212809060388, 1251163874934544773004229480915079009449702535433682980, 392324847696180168176814563727596992894994504755530891282,
  396060302744623125284258515617789127008846832423695290407, 3256601254607680139049144342970455616685120013062901796, 393953147683476313059423525409810060007499472316712222756, 3256601254607680139049144342970379946981235082668605444,
  3448164658739854662754038050800900537996896931986735140, 2969248110027757084688217923176395113794866952912310275, 1245159936180273911293802260783160445132489679655403552, 392324847696180168176814563727596992894994504755530891282,
  393378435548107819782131408320276085937507283457352011787, 392707995056522777681322886781743141052740770334945841162, 77
]

private theorem localCoverage270 :
    indexedCliqueCoverage localPlan270 localIndex270 4433619468871 35183556060031 localTags270 = true := by decide +kernel

theorem localCovered270 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619468871 x) (upper : packedSubset x 35183556060031)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan270 localIndex270 localIndexSound270
    localCoverage270 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows270 kept (equal rfl ▸ correct) noClique absent

private def localKeys271 : List Nat := []

private def localRows271 : List SemanticReceipt := []

private theorem alignedRows271 :
    localRows271.map SemanticReceipt.core = localKeys271.map (fun c => c % 2^36) := by rfl

private def localPlan271 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[31]'(by decide), batch0[32]'(by decide), batch0[41]'(by decide),
  batch0[57]'(by decide), batch1[4]'(by decide), batch1[27]'(by decide), batch1[36]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide),
  batch1[48]'(by decide), batch1[49]'(by decide), batch2[55]'(by decide), batch3[55]'(by decide), batch3[56]'(by decide), batch5[13]'(by decide),
  batch5[16]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch7[25]'(by decide), batch7[50]'(by decide), batch8[10]'(by decide),
  batch10[52]'(by decide), batch10[53]'(by decide), batch13[0]'(by decide), batch13[41]'(by decide), batch13[42]'(by decide), batch14[42]'(by decide),
  batch15[51]'(by decide), batch15[59]'(by decide), batch15[60]'(by decide), batch26[2]'(by decide), batch27[13]'(by decide), batch36[6]'(by decide),
  batch38[37]'(by decide), batch47[19]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys271.contains
  exactCore := true

private def localIndex271 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433682383503, 3, [3, 4, 5, 6], 23⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433619993135, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433619993231, 3, [5, 6, 7, 8], 25⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩, ⟨4433682383447, 3, [3, 4, 5, 6], 23⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437944320535, 3, [3, 5, 6, 7], 27⟩, ⟨4437947990551, 3, [0, 3, 5, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4446504370711, 3, [3, 4, 7], 30⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433653023351, 3, [3, 5, 6, 8], 35⟩, ⟨4433682907735, 3, [3, 5, 6, 8], 33⟩, ⟨4437977350743, 3, [3, 6, 7, 8], 31⟩,
  ⟨4442272318039, 3, [3, 6, 7, 8], 31⟩, ⟨4433720132183, 3, [3, 5, 6, 8], 35⟩
]

private theorem localIndexSound271 : checkSeedIndex localPlan271 localIndex271 = true :=
  index_of_summary_map localPlan271 (by decide +kernel)

private def localTags271 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 395389835945516599653925593860791047942865941084596404256, 3256601254607680160311924898326476856084814800143646753, 392606253990397082379418389884082980994959066291406639126,
  2304758944208469514523351257713053692264130543398686720, 3166771609316009124235865037330817094374930839684907033, 3160818821779622329197975053169092954458871841180352546, 393665801846449177788325256494381708284123506591968526370,
  392606253990397082379418389884082905435939304982262710285, 392324849157681805507717481931281901133400982771881414656, 3160818821779622307883271851113893874999709524117229599, 393761587202548117522257113519386368103088434765088686114,
  3160818821779622307883271846162057882137265992552943630, 3256601254607680160218461811826678479841333981726638114, 3065036388862362857053067637948477980097887489659441158, 2298771080231360433210452510870006319572309829296328722,
  393091107249413931628197524144658752485423697413898108953, 392995323355084237487028079238055419372870633122762264583, 103768290200542132621728070529262894956176822571029
]

private theorem localCoverage271 :
    indexedCliqueCoverage localPlan271 localIndex271 4433619468999 35183556060159 localTags271 = true := by decide +kernel

theorem localCovered271 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619468999 x) (upper : packedSubset x 35183556060159)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan271 localIndex271 localIndexSound271
    localCoverage271 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows271 kept (equal rfl ▸ correct) noClique absent

private def localKeys272 : List Nat := [4433619472919, 4433686581783]

private def localRows272 : List SemanticReceipt := [(ofCompact SevenBitmap.row1316 SevenBitmap.bank1316 SevenBitmap.checked1316), (ofCompact SevenBitmap.row351 SevenBitmap.bank351 SevenBitmap.checked351)]

private theorem alignedRows272 :
    localRows272.map SemanticReceipt.core = localKeys272.map (fun c => c % 2^36) := by rfl

private def localPlan272 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[56]'(by decide), batch0[62]'(by decide),
  batch1[23]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[58]'(by decide), batch2[16]'(by decide), batch2[36]'(by decide),
  batch4[23]'(by decide), batch4[35]'(by decide), batch4[46]'(by decide), batch4[49]'(by decide), batch4[53]'(by decide), batch5[9]'(by decide),
  batch5[21]'(by decide), batch6[47]'(by decide), batch6[55]'(by decide), batch11[21]'(by decide), batch11[23]'(by decide), batch11[26]'(by decide),
  batch13[0]'(by decide), batch13[4]'(by decide), batch13[7]'(by decide), batch13[28]'(by decide), batch13[36]'(by decide), batch14[42]'(by decide),
  batch14[46]'(by decide), batch14[63]'(by decide), batch15[47]'(by decide), batch16[31]'(by decide), batch16[36]'(by decide), batch16[37]'(by decide),
  batch16[40]'(by decide), batch16[54]'(by decide), batch16[63]'(by decide), batch17[33]'(by decide), batch17[43]'(by decide), batch19[17]'(by decide),
  batch25[1]'(by decide), batch25[33]'(by decide), batch26[51]'(by decide), batch26[52]'(by decide), batch37[58]'(by decide), batch38[3]'(by decide),
  batch38[32]'(by decide), batch44[15]'(by decide), batch47[22]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys272.contains
  exactCore := true

private def localIndex272 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433653023255, 3, [0, 3, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025805513239, 3, [0, 4, 9], 14⟩,
  ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433619472951, 3, [3, 4, 8, 9], 28⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619481111, 3, [0, 3, 4, 9], 24⟩, ⟨4433619739159, 3, [0, 4, 5, 8], 41⟩,
  ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433636250135, 3, [3, 4, 8, 9], 27⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4435763024407, 3, [4, 7, 8], 26⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩,
  ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914440215, 3, [3, 7, 8, 9], 21⟩, ⟨4437914698263, 2, [2, 3, 5, 7, 8], 24⟩, ⟨4437931213335, 3, [3, 6, 7, 8], 31⟩, ⟨4437943800343, 3, [3, 6, 7, 8], 27⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442209407511, 3, [3, 4, 8, 9], 15⟩, ⟨4442226180631, 2, [0, 3, 4, 6, 8], 23⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450799338039, 3, [3, 7, 8], 23⟩, ⟨4450799342103, 2, [3, 4, 7, 8, 9], 21⟩, ⟨4450799346199, 2, [2, 3, 4, 7, 8], 22⟩,
  ⟨4450799600151, 3, [2, 5, 7, 8], 25⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4450866446871, 2, [2, 3, 6, 7, 8], 22⟩, ⟨4455094305303, 3, [2, 3, 7, 8], 29⟩, ⟨4459389272599, 3, [0, 3, 7, 8], 28⟩, ⟨22034391257623, 3, [4, 6, 9], 17⟩,
  ⟨4433636258327, 3, [0, 4, 6, 8], 35⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433669800503, 3, [1, 3, 6, 8], 31⟩, ⟨4433669804567, 3, [0, 3, 6, 8], 31⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩, ⟨4442209415703, 3, [0, 3, 4, 6], 29⟩,
  ⟨4442242961943, 3, [3, 4, 6, 8], 25⟩, ⟨22025805513239, 3, [0, 3, 8, 9], 17⟩, ⟨4433720136247, 3, [3, 4, 6, 8], 31⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound272 : checkSeedIndex localPlan272 localIndex272 = true :=
  index_of_summary_map localPlan272 (by decide +kernel)

private def localTags272 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683203626287221525272669174943270649197401016988074018, 3543948553070931052227871066612152678495394112614302769, 393186875067002605960367780124141306692900005313205698598,
  3065036480140709154535916756070387584853796211653087232, 397012194747127534341986444653269188386931089300607074337, 3639730985919905700221905207523190336172106200009212976, 392420701833330539292401859314724793373534985287572652071,
  395389891482513300622812488163508597326828545205656883209, 393186875067045823176716905361989638282197891861089751063, 3639730985919905678927973802494240878026249467922485248, 2490341883306175486151291020548136968026617292442042407,
  2975230127619202472363738802616948796547300825155764255, 394048968115280032452749646777461875739523756552701935648, 395772959830733071868514856173339979754036620697781403667, 392324849157681805507717481931281825612424833996106108974,
  2490341791983227017628762361417145707384438256779005960, 2975230127150892267857850763695462522955414151515602975, 396347708503575599245341215981465904789494112625918804000, 3256601254607680139049144342970379946981235082937831436,
  3448164658739854662754039239242681415570124696076550180, 3448164658739854662753715037599255102026616546340638734, 3160818821779622307883598429603404284038824633990909966, 3256601254607680160296347532378270639280735451101790242,
  2394559359067361384780983959774480853956995474376228900, 394432061309095928251949475759727807651151786161725177882, 394623630558744023114439762903337716272103437804966121477, 75835721485377624936470
]

private theorem localCoverage272 :
    indexedCliqueCoverage localPlan272 localIndex272 4433619472903 35183556063799 localTags272 = true := by decide +kernel

theorem localCovered272 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619472903 x) (upper : packedSubset x 35183556063799)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan272 localIndex272 localIndexSound272
    localCoverage272 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows272 kept (equal rfl ▸ correct) noClique absent

private def localKeys273 : List Nat := []

private def localRows273 : List SemanticReceipt := []

private theorem alignedRows273 :
    localRows273.map SemanticReceipt.core = localKeys273.map (fun c => c % 2^36) := by rfl

private def localPlan273 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[24]'(by decide), batch0[36]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[52]'(by decide), batch4[35]'(by decide), batch5[20]'(by decide),
  batch5[21]'(by decide), batch5[26]'(by decide), batch6[54]'(by decide), batch7[47]'(by decide), batch8[7]'(by decide), batch22[24]'(by decide),
  batch27[54]'(by decide), batch47[21]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys273.contains
  exactCore := true

private def localIndex273 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433619472911, 3, [3, 4, 8, 9], 27⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433619997199, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433620255247, 3, [5, 6, 7, 8], 37⟩, ⟨4433636508175, 3, [4, 5, 8], 30⟩, ⟨4433669800463, 3, [1, 3, 6, 8], 31⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433619997199, 3, [3, 4, 5, 8], 41⟩,
  ⟨4433720136207, 3, [4, 5, 6, 8], 27⟩, ⟨4433720136207, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound273 : checkSeedIndex localPlan273 localIndex273 = true :=
  index_of_summary_map localPlan273 (by decide +kernel)

private def localTags273 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 3448164658739854662754037892342157602487915823310700580, 3448164658739854662753715037578703031045581949557608450, 3160818821779622307883595894281651756598987168355520514,
  3256601254607680160208077059649656963255395784830746658, 2394559359067359002653837557407202796032468535079993380, 392803758489405823461463987474161503408367686868396867610, 392899540922233879931458532008314935025048860251578306576,
  2969248110027757063383897408405769376142308264222134277, 3065036479739286893454672729455612355769213639771357216, 3065036388863749869154824130671190793910610232040620065, 2490341883216964678644652799120380569214615323580432417,
  2975203820121406700170454957686032415810873206562095135, 393953143298525373912386832376098830937244057196501729312, 393091105787710201599315482085848897410978355775847006227, 393186876437917230659641133930369041811930451252424871943,
  1819864762097626385829347843223053237350852197796483080, 392995323354861226951352923471669128275618420712506195992, 392899540922233876868917229719868763854677393365931462662, 392899540922233876868917229719868763854677393365664403461,
  393091092634195465621189218252685402964431178872722231301, 392995323354861226951352923471669128275618438214765121543, 3256601254607680139049144342970379948132485338459607046, 3160818821779622329042204562846170601691011137356759076,
  392612202392960240533020344723139228934265487435004903458, 63
]

private theorem localCoverage273 :
    indexedCliqueCoverage localPlan273 localIndex273 4433619472911 35183556063807 localTags273 = true := by decide +kernel

theorem localCovered273 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619472911 x) (upper : packedSubset x 35183556063807)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan273 localIndex273 localIndexSound273
    localCoverage273 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows273 kept (equal rfl ▸ correct) noClique absent

private def localKeys274 : List Nat := []

private def localRows274 : List SemanticReceipt := []

private theorem alignedRows274 :
    localRows274.map SemanticReceipt.core = localKeys274.map (fun c => c % 2^36) := by rfl

private def localPlan274 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[58]'(by decide), batch4[35]'(by decide), batch4[46]'(by decide), batch4[48]'(by decide), batch4[49]'(by decide),
  batch4[51]'(by decide), batch5[21]'(by decide), batch6[25]'(by decide), batch6[42]'(by decide), batch6[55]'(by decide), batch7[4]'(by decide),
  batch7[39]'(by decide), batch8[18]'(by decide), batch10[62]'(by decide), batch11[23]'(by decide), batch11[26]'(by decide), batch12[55]'(by decide),
  batch13[0]'(by decide), batch13[1]'(by decide), batch13[25]'(by decide), batch13[33]'(by decide), batch14[26]'(by decide), batch14[42]'(by decide),
  batch14[60]'(by decide), batch15[44]'(by decide), batch16[25]'(by decide), batch16[33]'(by decide), batch36[9]'(by decide), batch37[58]'(by decide),
  batch38[27]'(by decide), batch47[17]'(by decide), batch52[12]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys274.contains
  exactCore := true

private def localIndex274 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433619472951, 3, [3, 4, 8, 9], 28⟩, ⟨4433619473175, 3, [3, 4, 8, 9], 18⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩,
  ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433636246295, 3, [3, 4, 8, 9], 29⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433648833303, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433686577943, 3, [0, 3, 8, 9], 21⟩, ⟨4435762762519, 3, [0, 4, 8], 26⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩,
  ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914436375, 3, [3, 7, 8, 9], 29⟩, ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4442205213463, 3, [3, 4, 8, 9], 23⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4437981545239, 3, [3, 6, 7, 8], 39⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩,
  ⟨4442238767895, 3, [4, 6, 7, 8], 31⟩, ⟨4433715942167, 3, [3, 4, 6, 8], 31⟩, ⟨4442276516631, 3, [3, 4, 6, 8], 25⟩
]

private theorem localIndexSound274 : checkSeedIndex localPlan274 localIndex274 = true :=
  index_of_summary_map localPlan274 (by decide +kernel)

private def localTags274 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 3262587655945801655166824357005607202676245531547926562, 394240509597088344191733508663345963574561892732071837732, 395581453425857458259024351566121208742775340815660089375,
  394910983703123237101378011306458644408267219207500468246, 392803749720573021147827926285934684330047093986891730966, 395198281310351034616205062684343224602091213421108924446, 3256601254607680139049144342970379948132766826322333722,
  3160818821779622329042205909745485599633788386882551844, 393474228211694028354129348912049317115719467885274595362, 393180939818221790701302770019264271379796332153081561101, 392324857926691629493134991153390897375758305536394727424,
  392324857926691629493134991153390821910127455544213835809, 3448164658739854662753715032651121962149360436846071814, 393180939818221790701302770024210062448411108359232557065, 2969248110027757063384221535776420349831487313932521472,
  2496297502433695723635423446429805573491852158060003360, 392707999440983084440450982106089340182439681650923143199, 17639699648528
]

private theorem localCoverage274 :
    indexedCliqueCoverage localPlan274 localIndex274 4433619473159 35183556064055 localTags274 = true := by decide +kernel

theorem localCovered274 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619473159 x) (upper : packedSubset x 35183556064055)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan274 localIndex274 localIndexSound274
    localCoverage274 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows274 kept (equal rfl ▸ correct) noClique absent

private def localKeys275 : List Nat := []

private def localRows275 : List SemanticReceipt := []

private theorem alignedRows275 :
    localRows275.map SemanticReceipt.core = localKeys275.map (fun c => c % 2^36) := by rfl

private def localPlan275 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[24]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[52]'(by decide), batch4[35]'(by decide), batch5[21]'(by decide),
  batch5[26]'(by decide), batch6[54]'(by decide), batch6[55]'(by decide), batch7[39]'(by decide), batch7[47]'(by decide), batch8[7]'(by decide),
  batch12[55]'(by decide), batch13[25]'(by decide), batch22[24]'(by decide), batch36[54]'(by decide), batch47[17]'(by decide), batch47[21]'(by decide),
  batch54[44]'(by decide), batch56[42]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys275.contains
  exactCore := true

private def localIndex275 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433620255247, 3, [5, 6, 7, 8], 37⟩, ⟨4433636508175, 3, [4, 5, 8], 30⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433669800463, 3, [1, 3, 6, 8], 31⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4433619997199, 3, [3, 4, 5, 8], 41⟩, ⟨4437944058383, 3, [2, 5, 7, 8], 43⟩, ⟨4433715942167, 3, [3, 4, 6, 8], 31⟩, ⟨4433720136207, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433636508175, 3, [1, 5, 6, 8], 36⟩, ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound275 : checkSeedIndex localPlan275 localIndex275 = true :=
  index_of_summary_map localPlan275 (by decide +kernel)

private def localTags275 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 3448164658739854662754037892342157602487915823310700580, 3448164658739854662753715037578703031045581949557608450, 3160818821779622307883596290422464327920675136075272194,
  3256601254607680160208077059649656963255395784830746658, 2394559359067362065200332142711908794032465917323116580, 392803758489405823461463987474161503408367686868396867610, 392899540922233879931458532008314935025048860251578306577,
  2969248110027757063383897408405769376142026784950521861, 3065036479739286893454672729455612355769213639771357216, 3065036388863749869154824130671190793910610232040620065, 2490341883306167659438775291686523442305208769604354081,
  2975203820121406700170454957686032415810873206562095135, 394240487673939371869596912145205152429573131641439715360, 393091105787710201599315482085848897410978355775847006227, 393186876437917230659641133930369041811930732727401582599,
  1819864762097626385829347764006979999729405034133655560, 392995323354861226951352923471669128275618420712506195992, 392899540922233876868917229719868763854677393365931462662, 392899540922233876868917229719868763854677393365664403461,
  393091092634195465621189218252685402964431178872722427909, 392995323354861226951352923471669128275618438214765121543, 3256601254607680139049144342970379948132203863482896403, 3160818821779622329042204562846170601691011137356759076,
  392612202392960240533020345673877179105437538557532307490, 63
]

private theorem localCoverage275 :
    indexedCliqueCoverage localPlan275 localIndex275 4433619473167 35183556064063 localTags275 = true := by decide +kernel

theorem localCovered275 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619473167 x) (upper : packedSubset x 35183556064063)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan275 localIndex275 localIndexSound275
    localCoverage275 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows275 kept (equal rfl ▸ correct) noClique absent

private def localKeys276 : List Nat := []

private def localRows276 : List SemanticReceipt := []

private theorem alignedRows276 :
    localRows276.map SemanticReceipt.core = localKeys276.map (fun c => c % 2^36) := by rfl

private def localPlan276 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide),
  batch0[41]'(by decide), batch1[4]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide),
  batch1[49]'(by decide), batch1[58]'(by decide), batch2[12]'(by decide), batch2[28]'(by decide), batch3[55]'(by decide), batch3[61]'(by decide),
  batch4[15]'(by decide), batch4[20]'(by decide), batch4[38]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[50]'(by decide),
  batch4[51]'(by decide), batch5[21]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide), batch7[2]'(by decide),
  batch7[52]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[24]'(by decide), batch11[26]'(by decide), batch13[0]'(by decide),
  batch13[1]'(by decide), batch13[4]'(by decide), batch13[36]'(by decide), batch14[42]'(by decide), batch15[44]'(by decide), batch15[47]'(by decide),
  batch15[59]'(by decide), batch16[6]'(by decide), batch16[33]'(by decide), batch16[55]'(by decide), batch17[33]'(by decide), batch21[26]'(by decide),
  batch25[33]'(by decide), batch26[3]'(by decide), batch26[9]'(by decide), batch27[22]'(by decide), batch27[51]'(by decide), batch36[9]'(by decide),
  batch38[2]'(by decide), batch46[14]'(by decide), batch46[45]'(by decide), batch46[46]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide),
  batch55[39]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys276.contains
  exactCore := true

private def localIndex276 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433615807127, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433619468983, 3, [0, 3, 8, 9], 36⟩, ⟨4433619473047, 3, [3, 4, 8, 9], 14⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477143, 3, [0, 3, 4, 8], 25⟩,
  ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433682387599, 3, [3, 4, 6, 8], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435766952599, 3, [0, 3, 7], 26⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩,
  ⟨4437914436375, 3, [3, 7, 8, 9], 29⟩, ⟨4437914440215, 3, [3, 7, 8, 9], 21⟩, ⟨4437943800343, 3, [3, 6, 7, 8], 27⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795147927, 2, [3, 4, 7, 8, 9], 21⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4455094305303, 3, [2, 3, 7, 8], 29⟩, ⟨4433619473303, 3, [3, 4, 8, 9], 24⟩,
  ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433653023415, 3, [3, 5, 6, 8], 35⟩, ⟨4433653027479, 3, [3, 5, 6, 8], 23⟩, ⟨4433686581911, 3, [3, 4, 8, 9], 17⟩, ⟨4433715942039, 3, [3, 4, 5, 6, 8], 39⟩, ⟨4437981545239, 3, [3, 6, 7, 8], 39⟩,
  ⟨4442209407639, 3, [3, 4, 6, 7], 27⟩, ⟨4433653027735, 3, [3, 5, 6, 8], 35⟩, ⟨4433686581903, 3, [3, 4, 6, 8], 35⟩, ⟨4433686581943, 3, [3, 4, 6, 8], 39⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708497375767, 3, [3, 7, 8, 9], 27⟩
]

private theorem localIndexSound276 : checkSeedIndex localPlan276 localIndex276 = true :=
  index_of_summary_map localPlan276 (by decide +kernel)

private def localTags276 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 394330323166085015421382125903595280235567865367621599264, 397497017315099226663200654282818742765835707722918531087, 3065036480363719669098871353927228197827399062414032929,
  397975942564270053665138927860807765676545727272287600673, 398071757127029160488520241266512682668724207845806772225, 393378508532559456819591380542320599676001607287148908557, 2490341791983227017628762678335840817823138280831848502,
  395581482656358528331613326204543300587580050401870741535, 3065036388862362857052744223633632371290737497513660464, 394815221732477752903440773699128543773290698672949035041, 2969248110027757063383897408405693854016615752280313881,
  395102536876743952690671545542071073412189242104655970336, 3065036388862362857052744223633632371287078262686224390, 392899573076340336300318944723765342950071679396738105377, 3065036388862362857052744223633632370134438228760268818,
  392899573076340336300318944723765342728710750512223485985, 2298771080231360411963252728277938890521672321750863890, 3166837377157297957478012742622250362037937533206790169, 3448164658739854662754040031543649648019207284075003938,
  7476937240191378831118643936245103522117350008830300207, 3256601254607680139049144342970379946981235082668605444, 392803776027403177833274218988355627818254552381392093220, 3448164658739854662753715032651046163324459491512881156,
  392707976056845375593636625814367991052970513562849775619, 3448164658739854662753715032651046163324459491512877061, 392707976056845375593636625814367991052970513562848989187, 78
]

private theorem localCoverage276 :
    indexedCliqueCoverage localPlan276 localIndex276 4433619473031 35183556064191 localTags276 = true := by decide +kernel

theorem localCovered276 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619473031 x) (upper : packedSubset x 35183556064191)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan276 localIndex276 localIndexSound276
    localCoverage276 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows276 kept (equal rfl ▸ correct) noClique absent

private def localKeys277 : List Nat := []

private def localRows277 : List SemanticReceipt := []

private theorem alignedRows277 :
    localRows277.map SemanticReceipt.core = localKeys277.map (fun c => c % 2^36) := by rfl

private def localPlan277 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[31]'(by decide), batch0[33]'(by decide),
  batch0[36]'(by decide), batch0[37]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide),
  batch1[37]'(by decide), batch1[42]'(by decide), batch1[46]'(by decide), batch1[49]'(by decide), batch1[52]'(by decide), batch2[55]'(by decide),
  batch3[55]'(by decide), batch3[56]'(by decide), batch4[15]'(by decide), batch5[7]'(by decide), batch5[21]'(by decide), batch5[59]'(by decide),
  batch5[60]'(by decide), batch6[41]'(by decide), batch7[2]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch13[0]'(by decide),
  batch14[42]'(by decide), batch15[44]'(by decide), batch15[47]'(by decide), batch15[59]'(by decide), batch15[60]'(by decide), batch22[24]'(by decide),
  batch25[26]'(by decide), batch26[1]'(by decide), batch26[4]'(by decide), batch26[8]'(by decide), batch26[59]'(by decide), batch27[21]'(by decide),
  batch37[25]'(by decide), batch46[44]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys277.contains
  exactCore := true

private def localIndex277 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩,
  ⟨4433619472911, 3, [3, 4, 8, 9], 27⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩,
  ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433619731023, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433636246095, 3, [3, 5, 6, 8], 31⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433619997199, 3, [3, 4, 5, 8], 41⟩,
  ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4433653023343, 3, [3, 5, 6, 8], 35⟩, ⟨4433653023567, 3, [3, 5, 6, 8], 31⟩, ⟨4433653027407, 3, [3, 5, 6, 8], 35⟩, ⟨4433682387543, 3, [3, 4, 6, 8], 27⟩, ⟨4433686581839, 3, [3, 4, 6, 8], 31⟩,
  ⟨4442205213271, 3, [3, 4, 7, 8], 31⟩, ⟨4433686581847, 3, [3, 4, 6, 8], 35⟩
]

private theorem localIndexSound277 : checkSeedIndex localPlan277 localIndex277 = true :=
  index_of_summary_map localPlan277 (by decide +kernel)

private def localTags277 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 3448164658741251883435839692664091220957849469658857503, 1251163874956844497251813800219803187580676093037776900, 392324850619183442838620400134966658327560544067395977234,
  478910794251504876727193792108700309166885839189184546, 392893596904309436540360579951673588407867818567672135693, 1251149259985077102295655516398803449359526380075618320, 393857349083052606358784583569486632943745322501444665362,
  1245160025963079865456213058220581523638300205378179086, 392324850619183442838620400134966658327560544067395977234, 287435080016863840719268199704684702287664759565979662, 3160818821779622307883271846162057882137265992555692036,
  395581397888147136506418593423051651854044172853014954018, 2298771080231360433293530607505878098399877107227037727, 395102536877346070088746653051545484110984701332065746969, 1819864762097626364566892524441628895359705845355712540,
  393474236980748454149031006872842558075683590703184150552, 1724076483106940216430303279323905981620846352539455499, 393665778462064775433470659634149840344833502766284931091, 287354607644006388370498128908085267069354204243628044,
  3160818821779622307883271846162057882137265992555692036, 395581397888147136506418593423051651854044172853014954018, 2298771080231360433293530607505878098399877107227037728, 395102536877323769343548122428403948392712052970559766553,
  1819864762097626364566892524440419969539809741204295707, 393474235519224514711800090362262335787629492958672781336, 2298771080231360433215644886974837308952568969525006347, 393378453086374162621891768817203494770327170408733343769,
  24160437798332986464289546536607524917257
]

private theorem localCoverage277 :
    indexedCliqueCoverage localPlan277 localIndex277 4433619472967 35183556064255 localTags277 = true := by decide +kernel

theorem localCovered277 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619472967 x) (upper : packedSubset x 35183556064255)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan277 localIndex277 localIndexSound277
    localCoverage277 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows277 kept (equal rfl ▸ correct) noClique absent

private def localKeys278 : List Nat := [4433619470871, 4433619733015, 4433686579735, 4442209405463, 4442276514327]

private def localRows278 : List SemanticReceipt := [(ofOriginal (liftPart8_0[1]'(by decide))), (ofCompact SevenBitmap.row25 SevenBitmap.bank25 SevenBitmap.checked25), (ofCompact SevenBitmap.row349 SevenBitmap.bank349 SevenBitmap.checked349), (ofCompact SevenBitmap.row1052 SevenBitmap.bank1052 SevenBitmap.checked1052), (ofCompact SevenBitmap.row1068 SevenBitmap.bank1068 SevenBitmap.checked1068)]

private theorem alignedRows278 :
    localRows278.map SemanticReceipt.core = localKeys278.map (fun c => c % 2^36) := by rfl

private def localPlan278 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[49]'(by decide), batch0[62]'(by decide), batch1[7]'(by decide),
  batch1[14]'(by decide), batch1[18]'(by decide), batch1[23]'(by decide), batch1[35]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[57]'(by decide), batch1[60]'(by decide), batch1[63]'(by decide), batch2[0]'(by decide), batch2[4]'(by decide),
  batch2[15]'(by decide), batch2[31]'(by decide), batch3[58]'(by decide), batch4[12]'(by decide), batch4[22]'(by decide), batch4[45]'(by decide),
  batch4[49]'(by decide), batch4[52]'(by decide), batch5[9]'(by decide), batch5[19]'(by decide), batch6[26]'(by decide), batch6[35]'(by decide),
  batch6[46]'(by decide), batch7[19]'(by decide), batch8[12]'(by decide), batch11[3]'(by decide), batch11[20]'(by decide), batch11[23]'(by decide),
  batch11[43]'(by decide), batch11[50]'(by decide), batch11[59]'(by decide), batch12[60]'(by decide), batch13[0]'(by decide), batch13[3]'(by decide),
  batch13[7]'(by decide), batch13[28]'(by decide), batch13[35]'(by decide), batch14[3]'(by decide), batch14[42]'(by decide), batch14[47]'(by decide),
  batch14[62]'(by decide), batch15[46]'(by decide), batch16[31]'(by decide), batch16[35]'(by decide), batch16[37]'(by decide), batch16[40]'(by decide),
  batch16[63]'(by decide), batch17[16]'(by decide), batch17[33]'(by decide), batch17[43]'(by decide), batch22[45]'(by decide), batch24[61]'(by decide),
  batch25[0]'(by decide), batch25[31]'(by decide), batch27[19]'(by decide), batch38[48]'(by decide), batch39[57]'(by decide), batch41[21]'(by decide),
  batch51[39]'(by decide), batch53[51]'(by decide), batch55[39]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys278.contains
  exactCore := true

private def localIndex278 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433648830999, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435762760215, 3, [0, 7, 8, 9], 21⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4435796312599, 3, [0, 3, 4, 9], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4442205471255, 3, [0, 4, 7], 23⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054230039, 3, [3, 4, 7, 9], 14⟩, ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩, ⟨4571087782423, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩,
  ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615809047, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433619470903, 3, [3, 4, 8, 9], 30⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619479063, 3, [0, 3, 4, 8, 9], 33⟩, ⟨4433619739159, 3, [0, 4, 5, 8], 41⟩, ⟨4433619995159, 3, [3, 7, 8, 9], 21⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433632578055, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433636248087, 3, [3, 4, 8, 9], 21⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435763022343, 3, [0, 4, 7], 23⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩,
  ⟨4435779537431, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4435796314647, 3, [0, 4, 7], 23⟩, ⟨4435829869079, 3, [0, 4, 6, 7], 30⟩, ⟨4437910768151, 3, [3, 5, 6, 7], 35⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914438167, 3, [3, 7, 8, 9], 21⟩,
  ⟨4437914698263, 2, [2, 3, 5, 7, 8], 24⟩, ⟨4437931213335, 3, [3, 6, 7, 8], 31⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4440057727511, 3, [0, 6, 7], 26⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442209411607, 3, [0, 3, 4, 8], 23⟩,
  ⟨4442221988375, 3, [4, 6, 7, 8], 31⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450799338039, 3, [3, 7, 8], 23⟩, ⟨4450799340055, 2, [0, 3, 7, 8, 9], 21⟩, ⟨4450799346199, 2, [2, 3, 4, 7, 8], 22⟩, ⟨4450799600151, 3, [2, 5, 7, 8], 25⟩,
  ⟨4450866446871, 2, [2, 3, 6, 7, 8], 22⟩, ⟨4452942629399, 3, [0, 3, 6, 7], 37⟩, ⟨4455094305303, 3, [2, 3, 7, 8], 29⟩, ⟨4459389272599, 3, [0, 3, 7, 8], 28⟩, ⟨4433620257303, 3, [3, 5, 7, 8], 47⟩, ⟨4433636248119, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433636256279, 2, [0, 3, 4, 6, 8], 29⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩, ⟨4442276520471, 2, [0, 3, 4, 6, 8], 24⟩, ⟨4435766954503, 3, [0, 3, 4, 9], 25⟩, ⟨4450799864343, 3, [2, 3, 7, 8], 25⟩,
  ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708497375767, 3, [3, 7, 8, 9], 27⟩
]

private theorem localIndexSound278 : checkSeedIndex localPlan278 localIndex278 = true :=
  index_of_summary_map localPlan278 (by decide +kernel)

private def localTags278 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 102683215318300320172496014804421932379461558264448417826, 394144702227654830860218287345152852210414601696372196401, 3543948553070931052316140113207244600606741504032048176,
  392516433045940827583724125461823040277934719717547114534, 3071049098612602191667238731548412111307241256838565889, 396635068954994688639897902337501416475127072421371314209, 4214425582865943753947872057650424778259874019039772703,
  3448164750553405573833543222723370879143990607876390959, 394044484160306327879229961017794467277179995554264252453, 392324868248658447889492181894472445387783490870815297603, 393474216519434238580977335632614515978608529662796697654,
  395862804091711520477473421878327693850998314836573814818, 3448164658739854662754040982247749084587262279141167116, 393761658815457931923898274520913335670370619813391433765, 395192340215608269827898100492399052184452807105056608256,
  395192341677154508989485639239398237532425990268707868672, 3448164658739854662753715037616180413994706668156358672, 3256601254607680160369041193755815661462230930764791845, 2304782328368479106567395439789343966663453653929885732,
  396060317361045827108436128014951681326994320787037093913, 3256601254607680139049144342970379948137270481784934406, 102774549030841472777038185838571632177890119224062705700, 3160818913370185843631928097830773050442300470553874450,
  2969248200904693690498208574144930439713892745821159458, 393180939818223177373049790532415437396821626627049979936, 3448164749616774275448204628570937023191597518607355904, 2490341791983227017628765926694130237395150890369814535,
  393091168633284139702871540228768758695086457750755999775, 395485713377268225521261317560503824447855685114854838305, 3065036388862362857052744223633632371293270785191055421, 2969248202198134529968920055168921606428825212869017633,
  397976012784544320643773542796093987902036408362705420320, 392324874003209640133067091393923981788088858562316668949, 394234530502567089291424133600430184115172351078006919221, 1401984728727174956235341254854451833606144
]

private theorem localCoverage278 :
    indexedCliqueCoverage localPlan278 localIndex278 4433619470855 35183556061751 localTags278 = true := by decide +kernel

theorem localCovered278 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619470855 x) (upper : packedSubset x 35183556061751)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan278 localIndex278 localIndexSound278
    localCoverage278 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows278 kept (equal rfl ▸ correct) noClique absent

private def localKeys279 : List Nat := []

private def localRows279 : List SemanticReceipt := []

private theorem alignedRows279 :
    localRows279.map SemanticReceipt.core = localKeys279.map (fun c => c % 2^36) := by rfl

private def localPlan279 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[35]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide),
  batch1[6]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[50]'(by decide),
  batch1[52]'(by decide), batch6[26]'(by decide), batch6[45]'(by decide), batch8[7]'(by decide), batch8[19]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys279.contains
  exactCore := true

private def localIndex279 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619470863, 3, [3, 4, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435762760207, 3, [1, 4, 7], 25⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502334753295, 3, [3, 4, 8], 21⟩,
  ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433636248079, 3, [3, 4, 6, 8], 29⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩
]

private theorem localIndexSound279 : checkSeedIndex localPlan279 localIndex279 = true :=
  index_of_summary_map localPlan279 (by decide +kernel)

private def localTags279 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 3160818821779622329104512204379168936030995089818058788, 1825827780145487087817294973769099514039974505769861154, 393186888220740346322553553814192547512033975320947785752,
  393282672114801048954120499452155648489507126321915301896, 2394559359065967566777465234521379328684344725981368329, 392995323355061936401541989317888722849330509239614898202, 393091105787889993211808516100035385759864891468362158096,
  3256601254607680139049144342970379948129670584398254087, 3160818821779622329099319986748796622666802191327625252, 392707971672228962937362286042214836479147366055860764706, 3448164658739854662753715032651046163324459491512877061,
  3256601254607680139049468153401859519636999213324177411, 2298771171219794980150554862243007859588173938963972132, 393091105787889989128409728455056754544112541294485176345, 393186888220472737380171186336494118892762194983143149575,
  4996330909854987060364540579848
]

private theorem localCoverage279 :
    indexedCliqueCoverage localPlan279 localIndex279 4433619470863 35183556061759 localTags279 = true := by decide +kernel

theorem localCovered279 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619470863 x) (upper : packedSubset x 35183556061759)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan279 localIndex279 localIndexSound279
    localCoverage279 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows279 kept (equal rfl ▸ correct) noClique absent

private def localKeys280 : List Nat := [4433619471127, 4433619733271]

private def localRows280 : List SemanticReceipt := [(ofCompact SevenBitmap.row1314 SevenBitmap.bank1314 SevenBitmap.checked1314), (ofCompact SevenBitmap.row26 SevenBitmap.bank26 SevenBitmap.checked26)]

private theorem alignedRows280 :
    localRows280.map SemanticReceipt.core = localKeys280.map (fun c => c % 2^36) := by rfl

private def localPlan280 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[33]'(by decide),
  batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide), batch1[18]'(by decide), batch1[27]'(by decide), batch1[35]'(by decide),
  batch1[36]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide), batch1[52]'(by decide), batch2[0]'(by decide),
  batch2[4]'(by decide), batch2[13]'(by decide), batch2[29]'(by decide), batch3[58]'(by decide), batch4[12]'(by decide), batch4[45]'(by decide),
  batch4[49]'(by decide), batch4[51]'(by decide), batch6[25]'(by decide), batch6[26]'(by decide), batch6[34]'(by decide), batch6[45]'(by decide),
  batch7[14]'(by decide), batch7[19]'(by decide), batch7[26]'(by decide), batch8[7]'(by decide), batch8[12]'(by decide), batch8[18]'(by decide),
  batch8[19]'(by decide), batch10[58]'(by decide), batch11[18]'(by decide), batch11[23]'(by decide), batch11[58]'(by decide), batch12[36]'(by decide),
  batch12[55]'(by decide), batch12[60]'(by decide), batch13[0]'(by decide), batch13[33]'(by decide), batch13[34]'(by decide), batch14[2]'(by decide),
  batch14[42]'(by decide), batch14[44]'(by decide), batch15[44]'(by decide), batch16[3]'(by decide), batch16[25]'(by decide), batch16[33]'(by decide),
  batch18[7]'(by decide), batch22[23]'(by decide), batch22[43]'(by decide), batch22[45]'(by decide), batch24[39]'(by decide), batch24[40]'(by decide),
  batch24[41]'(by decide), batch24[62]'(by decide), batch27[19]'(by decide), batch36[8]'(by decide), batch51[8]'(by decide), batch52[13]'(by decide),
  batch53[46]'(by decide), batch53[51]'(by decide), batch55[31]'(by decide), batch55[39]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys280.contains
  exactCore := true

private def localIndex280 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩,
  ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4435796312599, 3, [0, 3, 4, 9], 26⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442205471255, 3, [0, 4, 7], 23⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩,
  ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433619470903, 3, [3, 4, 8, 9], 30⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433636248079, 3, [3, 4, 6, 8], 29⟩,
  ⟨4433649091351, 3, [0, 5, 8, 9], 23⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433653023511, 3, [0, 3, 8, 9], 23⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433686577943, 3, [0, 3, 8, 9], 21⟩,
  ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩, ⟨4435762760471, 3, [0, 4, 7], 23⟩, ⟨4435763020311, 3, [0, 4, 7, 9], 29⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4437910244119, 3, [3, 7, 8, 9], 31⟩,
  ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437910768151, 3, [3, 5, 6, 7], 35⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4440057725719, 3, [0, 3, 7, 8], 26⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442209403671, 3, [0, 3, 8, 9], 21⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795146007, 3, [0, 3, 7, 8], 23⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩,
  ⟨4571054230295, 3, [3, 7, 8, 9], 20⟩, ⟨4433619995415, 3, [3, 7, 8, 9], 23⟩, ⟨4433620255287, 3, [5, 6, 7, 8], 35⟩, ⟨4433620257303, 3, [3, 5, 7, 8], 47⟩, ⟨4433632054047, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054063, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632054071, 3, [3, 4, 6, 8], 31⟩, ⟨4433636248343, 3, [3, 4, 6, 8], 29⟩, ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩, ⟨4437977352983, 3, [3, 6, 7, 8], 31⟩, ⟨4435767478791, 2, [2, 3, 5, 6, 7], 27⟩, ⟨4442305874711, 3, [0, 3, 6, 8], 29⟩,
  ⟨4571054492423, 3, [3, 7, 8, 9], 23⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4442205473287, 3, [0, 4, 7, 9], 29⟩, ⟨4708497375767, 3, [3, 7, 8, 9], 27⟩
]

private theorem localIndexSound280 : checkSeedIndex localPlan280 localIndex280 = true :=
  index_of_summary_map localPlan280 (by decide +kernel)

private def localTags280 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394234546579308110786211940666559252991622124641649295393, 3448164750486503338160071094605115425529411707815920688, 397113970888511996419834610189553207457328921259948441637,
  2975265204238307240597644578123181816225924122557874208, 3543948553070949087017102796421340114872452835044294688, 3160818821779622329229131845043669608046902057147498534, 3071043251691722314869079696279378574146093995450957858,
  396635010494929176688250993538444260305419418169736560673, 398167542574339551430087652794984481039368543446237184031, 393474293978955515145186672893209635687089355088868212760, 3160818821779622307883271846162133625626438415171981355,
  102683216779801957503398933008106765095744577920380960802, 397305455371777366688461774214424471617145268008563967025, 392324900310239112110686242621333258239383367851643506730, 393761559433948712862279852525026663343898548875723149364,
  392324857926691629493134991158355955606228367882450108450, 1251175567817372823060522221574335419599216626903420943, 392324878387714552125775846004978479936937917530114293778, 394521873416479443452366323668020868157013146855657181237,
  2490341791983227038917183205184352666402364103607652352, 392995368662348631182021598833041359234425875271616823327, 396060364128719114133050125068490371224912689771103322138, 2490341791983227017628437837893517659911726179332853767,
  395772971522903661723372510319153050187356631485984538655, 393091107249458533458939581936665743671504540092118007834, 3448164658739854662753715032651046163324477023838867492, 3256601254607680139049469500281831224844966997252902915,
  1251147798104324380800317270557919849211426853989056548, 393857347621550969027881665365801800227462302845512122386, 392797815933005318486713183262476769845817993556443074574, 2490341791983227038823721782471130611655860633067196432,
  395485628608991307562430320251559949363788888642225700895, 393091159863517477371444637110863396429164572518601654298, 2969248110027757063383897408405693855170100129531891745, 2496344270196176201194059715460980671213079357697359904,
  395772971522903661723372509051502449959127229989281333279, 392606253990397082379418389884082905435939304982530232378, 3448164658739854662753715037581120919579143801731420160, 92166082203830369003832275575552614683622158372867
]

private theorem localCoverage280 :
    indexedCliqueCoverage localPlan280 localIndex280 4433619471111 35183556062015 localTags280 = true := by decide +kernel

theorem localCovered280 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619471111 x) (upper : packedSubset x 35183556062015)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan280 localIndex280 localIndexSound280
    localCoverage280 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows280 kept (equal rfl ▸ correct) noClique absent

private def localKeys281 : List Nat := [4433619470999]

private def localRows281 : List SemanticReceipt := [(ofCompact SevenBitmap.row1313 SevenBitmap.bank1313 SevenBitmap.checked1313)]

private theorem alignedRows281 :
    localRows281.map SemanticReceipt.core = localKeys281.map (fun c => c % 2^36) := by rfl

private def localPlan281 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide),
  batch0[27]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[27]'(by decide), batch1[36]'(by decide), batch1[37]'(by decide),
  batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch2[0]'(by decide), batch2[3]'(by decide), batch2[4]'(by decide),
  batch2[12]'(by decide), batch2[28]'(by decide), batch3[55]'(by decide), batch4[12]'(by decide), batch4[38]'(by decide), batch4[39]'(by decide),
  batch4[49]'(by decide), batch4[51]'(by decide), batch5[8]'(by decide), batch5[19]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide),
  batch5[63]'(by decide), batch6[63]'(by decide), batch7[19]'(by decide), batch7[26]'(by decide), batch7[51]'(by decide), batch8[12]'(by decide),
  batch8[19]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch10[57]'(by decide), batch11[57]'(by decide), batch12[36]'(by decide),
  batch12[60]'(by decide), batch13[0]'(by decide), batch13[3]'(by decide), batch13[33]'(by decide), batch13[35]'(by decide), batch14[42]'(by decide),
  batch14[43]'(by decide), batch15[44]'(by decide), batch15[46]'(by decide), batch15[59]'(by decide), batch16[32]'(by decide), batch16[33]'(by decide),
  batch16[55]'(by decide), batch17[33]'(by decide), batch17[43]'(by decide), batch18[6]'(by decide), batch22[23]'(by decide), batch25[22]'(by decide),
  batch26[7]'(by decide), batch27[14]'(by decide), batch27[19]'(by decide), batch27[20]'(by decide), batch36[8]'(by decide), batch38[0]'(by decide),
  batch38[47]'(by decide), batch41[20]'(by decide), batch44[2]'(by decide), batch47[15]'(by decide), batch51[8]'(by decide), batch51[18]'(by decide),
  batch53[48]'(by decide), batch53[51]'(by decide), batch55[39]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys281.contains
  exactCore := true

private def localIndex281 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4575349195287, 2, [2, 3, 7, 8, 9], 19⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩,
  ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433619468983, 3, [0, 3, 8, 9], 36⟩, ⟨4433619469207, 3, [0, 3, 8, 9], 17⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433619995159, 3, [3, 7, 8, 9], 21⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩, ⟨4433653023511, 3, [0, 3, 8, 9], 23⟩, ⟨4433682385551, 3, [3, 4, 6, 8], 27⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩,
  ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762760343, 3, [0, 6, 7], 26⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩, ⟨4437910244119, 3, [3, 7, 8, 9], 31⟩,
  ⟨4437910768151, 3, [3, 5, 6, 7], 35⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914438167, 3, [3, 7, 8, 9], 21⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442209403543, 3, [3, 4, 7, 9], 21⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450799338135, 2, [0, 3, 7, 8, 9], 21⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩,
  ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4455094305303, 3, [2, 3, 7, 8], 29⟩, ⟨4459389272599, 3, [0, 3, 7, 8], 28⟩, ⟨4571054230167, 3, [3, 4, 7, 9], 18⟩, ⟨4433619995415, 3, [3, 7, 8, 9], 23⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433648831127, 3, [3, 5, 8, 9], 27⟩, ⟨4433686578071, 3, [0, 3, 8, 9], 27⟩, ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩, ⟨4433686579863, 3, [0, 3, 8, 9], 17⟩, ⟨4437977352983, 3, [3, 6, 7, 8], 31⟩, ⟨4442209403799, 3, [3, 7, 8, 9], 31⟩,
  ⟨4442276512407, 3, [3, 4, 6, 7], 27⟩, ⟨4450799862423, 3, [2, 3, 7, 8], 25⟩, ⟨4571054228375, 3, [0, 3, 5, 8], 26⟩, ⟨4433715940247, 3, [3, 5, 6, 8], 35⟩, ⟨4435767478791, 2, [2, 3, 5, 6, 7], 27⟩, ⟨4435800507015, 3, [0, 3, 5], 30⟩,
  ⟨4571054752279, 3, [3, 4, 5, 7], 27⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708497375767, 3, [3, 7, 8, 9], 27⟩
]

private theorem localIndexSound281 : checkSeedIndex localPlan281 localIndex281 = true :=
  index_of_summary_map localPlan281 (by decide +kernel)

private def localTags281 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 399316882077219153411597144558696686464727380000292999187, 397688579257129041254221107024729858696757184424216367105,
  3065036480497527202878088052953054033077582987817779233, 399316882008534259823202557375565178637839491809146961953, 399412700955798274555904222341063032439735204328550371329, 398065769354731811437320001168305957738306207721786970127,
  2304773472095846985975728466432439342131419289110777856, 398742169942700873684331949538972353084344248878623227929, 2298771080231360412487997649963632944859129734912151562, 396443495321510670133628298099803894931411003294357258265,
  1819864762097626364566893079039975402584065554320855077, 393378453086396459262615978688115999955846868609634205720, 2298771080231360433226029639131307012818363611934625801, 393186889682241988098223544284761943879701613561912098841,
  2298771080231360411963573924201816415448529435026001928, 393186889682241983334270407391623455392457109517157138457, 478972085685111491739883613380192912434424845940559880, 3543948553069548463693038366298161444731910337900707853,
  397401236344354009126587627166418429858882600982475636774, 397018189917207878366187213500356313133352750266406141986, 395964615310852443703570426241695551766879207662540492838, 398065769354733198449349390023590570979303726703089483802,
  3160818821779622307883271851125983797282583200685428736, 394815192501887489016564188858868757721435286473497903138, 3065036388862362857052744223633632370134420636310573081, 392995356970201714452089124733756929549225453194573905953,
  3160818821779622307883271846162057882137283580712521734, 392899540922746806258680119371377279598715381754221559842, 3160818821779622307883271846162057882137265992821379077, 392899540922746806258680119371377279598711441104547610658,
  335276150789
]

private theorem localCoverage281 :
    indexedCliqueCoverage localPlan281 localIndex281 4433619470983 35183556062143 localTags281 = true := by decide +kernel

theorem localCovered281 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619470983 x) (upper : packedSubset x 35183556062143)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan281 localIndex281 localIndexSound281
    localCoverage281 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows281 kept (equal rfl ▸ correct) noClique absent

private def localKeys282 : List Nat := []

private def localRows282 : List SemanticReceipt := []

private theorem alignedRows282 :
    localRows282.map SemanticReceipt.core = localKeys282.map (fun c => c % 2^36) := by rfl

private def localPlan282 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[31]'(by decide),
  batch0[33]'(by decide), batch0[35]'(by decide), batch0[37]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[15]'(by decide),
  batch1[27]'(by decide), batch1[36]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide),
  batch1[49]'(by decide), batch1[52]'(by decide), batch2[55]'(by decide), batch3[55]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide),
  batch4[12]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch7[19]'(by decide),
  batch7[50]'(by decide), batch8[12]'(by decide), batch8[19]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[60]'(by decide),
  batch13[0]'(by decide), batch13[33]'(by decide), batch13[35]'(by decide), batch14[42]'(by decide), batch15[44]'(by decide), batch15[46]'(by decide),
  batch15[59]'(by decide), batch15[60]'(by decide), batch25[21]'(by decide), batch27[19]'(by decide), batch36[6]'(by decide), batch38[37]'(by decide),
  batch47[12]'(by decide), batch54[6]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys282.contains
  exactCore := true

private def localIndex282 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩,
  ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619470863, 3, [3, 4, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433649355287, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433682383447, 3, [3, 4, 5, 6], 23⟩, ⟨4433682909719, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910768151, 3, [3, 5, 6, 7], 35⟩,
  ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩, ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩, ⟨4437977350743, 3, [3, 6, 7, 8], 31⟩, ⟨4442272318039, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433715939927, 3, [3, 5, 6, 8], 35⟩, ⟨4433619995191, 2, [3, 5, 6, 7, 8], 32⟩
]

private theorem localIndexSound282 : checkSeedIndex localPlan282 localIndex282 = true :=
  index_of_summary_map localPlan282 (by decide +kernel)

private def localTags282 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 392324852080685080190843211227968279527159276605316005919, 3160818821781018848068166088728934862424134458798051371, 3448164658739854662753715037613762617695428293399805986,
  394815220270463200814854755176360863676480659758287687685, 393570060335243242875686541498635029679504958136268685336, 2394559359065967566777466502196158313117652517157736483, 395581450502988002700515129310749458589139487199078580250,
  2298771080231360411963249405666292171168655949108613165, 393474236980748458934101215248099724500956938705301012505, 2394559359065967566777465551459416661936283439356448779, 393378453086396463707466449925676484232435222890510483482,
  2394559359065967566777140795203137155603931536805335072, 393378453086396463707367796126907997478964468273167400986, 1245159935487556992208206213159637097229036832608227360, 392324852080685080169523318338651491043843563723328520210,
  396443426629906499734443694248966444786734068013935497259, 396730838235244618332893974135667200087473311550391062568, 3448164749728278001430473150561545959297760693780615202, 3065036388862362857053069301772532274848824736346017797,
  394815192501865187931067712126636334717607885522828656673, 3256601254607680139049144342970379946981235082938028054, 394432097846569962011419430169590667104279250756199317540, 3160818821779622307883271846162057882137265992552943636,
  392708008210104413172734207641765403145032889510758973474, 3065036388862362857052744223633632370134420950107033623, 394815191040385843518749462615957598543660084487988052001, 1819864762097626364784643439009141756083313255340445700,
  3262602270962174262545033021290659476607337955132506136, 395581457810585377703707704643195471903217174461548920868, 2496341348040342447535730858760559950106191901042409503, 392324852080685080190708211509646374008817483700756283423,
  3256601254607680139049144342970455635133552949518012433, 394240496443417512865437649321608746173831878684992405540, 392797815933005318486713183262476694083891647372535660557, 389139517769304685160159250813717031380042365847343104,
  3448164658739854662753715032651046163324459491512877061, 392516411190921655412598473869107618988033471932269727745, 392414692047788846272123596505689116787986962591989760013, 7189562172930785811509655841284852429606089657695539218,
  71
]

private theorem localCoverage282 :
    indexedCliqueCoverage localPlan282 localIndex282 4433619470919 35183556062207 localTags282 = true := by decide +kernel

theorem localCovered282 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619470919 x) (upper : packedSubset x 35183556062207)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan282 localIndex282 localIndexSound282
    localCoverage282 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows282 kept (equal rfl ▸ correct) noClique absent

private def localKeys283 : List Nat := [4433619474967, 4433686583831, 4442276518423]

private def localRows283 : List SemanticReceipt := [(ofCompact SevenBitmap.row1318 SevenBitmap.bank1318 SevenBitmap.checked1318), (ofCompact SevenBitmap.row353 SevenBitmap.bank353 SevenBitmap.checked353), (ofCompact SevenBitmap.row1069 SevenBitmap.bank1069 SevenBitmap.checked1069)]

private theorem alignedRows283 :
    localRows283.map SemanticReceipt.core = localKeys283.map (fun c => c % 2^36) := by rfl

private def localPlan283 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[23]'(by decide), batch0[24]'(by decide), batch0[27]'(by decide),
  batch0[35]'(by decide), batch0[37]'(by decide), batch0[49]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide),
  batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide), batch1[52]'(by decide), batch1[58]'(by decide), batch2[15]'(by decide),
  batch2[31]'(by decide), batch4[12]'(by decide), batch4[22]'(by decide), batch4[35]'(by decide), batch4[45]'(by decide), batch4[49]'(by decide),
  batch4[52]'(by decide), batch5[9]'(by decide), batch5[21]'(by decide), batch6[26]'(by decide), batch6[45]'(by decide), batch8[7]'(by decide),
  batch8[19]'(by decide), batch11[3]'(by decide), batch11[23]'(by decide), batch11[26]'(by decide), batch13[0]'(by decide), batch13[3]'(by decide),
  batch13[7]'(by decide), batch13[34]'(by decide), batch13[35]'(by decide), batch14[42]'(by decide), batch14[46]'(by decide), batch15[46]'(by decide),
  batch16[35]'(by decide), batch16[37]'(by decide), batch16[40]'(by decide), batch16[63]'(by decide), batch17[33]'(by decide), batch17[43]'(by decide),
  batch24[44]'(by decide), batch24[61]'(by decide), batch24[63]'(by decide), batch25[31]'(by decide), batch27[19]'(by decide), batch37[58]'(by decide),
  batch38[3]'(by decide), batch38[28]'(by decide), batch45[62]'(by decide), batch45[63]'(by decide), batch51[39]'(by decide), batch52[59]'(by decide),
  batch53[51]'(by decide), batch55[39]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys283.contains
  exactCore := true

private def localIndex283 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433619470863, 3, [3, 4, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433648830999, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩,
  ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩,
  ⟨22025801320983, 3, [3, 4, 7, 9], 19⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433615809047, 2, [3, 4, 5, 6, 7], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433619470903, 3, [3, 4, 8, 9], 30⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩,
  ⟨4433619479063, 3, [0, 3, 4, 8, 9], 33⟩, ⟨4433619739159, 3, [0, 4, 5, 8], 41⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433636248079, 3, [3, 4, 6, 8], 29⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩, ⟨4435762768407, 3, [0, 4, 6, 7], 30⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914438167, 3, [3, 7, 8, 9], 21⟩,
  ⟨4437914698263, 2, [2, 3, 5, 7, 8], 24⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442209407511, 3, [3, 4, 8, 9], 15⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩,
  ⟨4450799340055, 2, [0, 3, 7, 8, 9], 21⟩, ⟨4450799346199, 2, [2, 3, 4, 7, 8], 22⟩, ⟨4450799600151, 3, [2, 5, 7, 8], 25⟩, ⟨4450866446871, 2, [2, 3, 6, 7, 8], 22⟩, ⟨4455094305303, 3, [2, 3, 7, 8], 29⟩, ⟨4459389272599, 3, [0, 3, 7, 8], 28⟩,
  ⟨4433632066071, 3, [0, 4, 6, 8], 35⟩, ⟨4433636248119, 3, [3, 4, 6, 8], 33⟩, ⟨4433636252183, 3, [3, 4, 6, 8], 29⟩, ⟨4433648839191, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩,
  ⟨4442209415703, 3, [0, 3, 4, 6], 29⟩, ⟨4442238769687, 3, [3, 4, 6, 8], 25⟩, ⟨4433636248095, 3, [3, 4, 6, 8], 33⟩, ⟨4433636248111, 3, [3, 4, 6, 8], 33⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4450799338039, 3, [5, 6, 7, 8], 25⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708497375767, 3, [3, 7, 8, 9], 27⟩
]

private theorem localIndexSound283 : checkSeedIndex localPlan283 localIndex283 = true :=
  index_of_summary_map localPlan283 (by decide +kernel)

private def localTags283 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394042984636699874678917147288165464343669782251376345121, 3448164749349179603808498177896712274731281010102699056, 393948703189002209506531499262208019662890416417540538405,
  392324868248524643418300998155623230949020392185812553788, 3831295851576018959288342646390428755272139727765573678, 392324868247767819725789380925905440120408264496315564073, 394042984636699874678917147288165464343669782251376349229,
  3543948553069548485028508225438135776950997073974592560, 3160818821779622329192784024004679094274562982141952038, 3065036480363718648298502372017210034169220551093256226, 397586861666107166524929699095979014531740010556059418657,
  3160818821779622307883271846162133588738298288013709326, 3065036388863751230424486127276600214563308970266853410, 394336284721850706266380047109179924949221047367425458209, 392324879849216189456678764208663312653220937186046836754,
  396443426630330213893215776083690490106749781269043089451, 2394559359065967566777466898334553438634673297627418678, 395389885637376497375932371606880182665108563495479083034, 395581454886935381431232749211316362709273315914947366964,
  3256601254607680139049144342970379948134455809328549920, 3160818821779622329068168186333083138225931719448723492, 394527837895850523635033305686750233429599502020263542818, 3256601254607680139049144342970379946981235082668605444,
  3160818821779622329177204677314933412687692963365912612, 1825832164962614277274192330207305064429139395493494818, 393474235519224515392364824204139262714378707822209204248, 393570019413262916598168505377083901046829995658264055819,
  2394559359065967566777465472209493907194559088630108172, 393282670653546105811651203757033993540728453442264039450, 393378453086374162621917730301496168908469822890379448350, 3256601254607680139049144342970379948130515194012897290,
  3160818821779622329172012380456398585059162467036495908, 392995318970958444287761375526175950372337821958841565218, 3448164658739854662753715032651046163324459491512877061, 3256601254607680139049469262599761552137646069407289350,
  2298771171286711507678249804790682438531991420570828836, 393378453086374157517666649596843612474965119924868612121, 393474235518890004214386864857016226940288982399886888970, 4996334536687790077140047368228
]

private theorem localCoverage283 :
    indexedCliqueCoverage localPlan283 localIndex283 4433619474951 35183556065855 localTags283 = true := by decide +kernel

theorem localCovered283 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619474951 x) (upper : packedSubset x 35183556065855)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan283 localIndex283 localIndexSound283
    localCoverage283 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows283 kept (equal rfl ▸ correct) noClique absent

private def localKeys284 : List Nat := []

private def localRows284 : List SemanticReceipt := []

private theorem alignedRows284 :
    localRows284.map SemanticReceipt.core = localKeys284.map (fun c => c % 2^36) := by rfl

private def localPlan284 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[23]'(by decide), batch0[24]'(by decide), batch0[27]'(by decide), batch0[33]'(by decide),
  batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide),
  batch1[48]'(by decide), batch1[52]'(by decide), batch1[58]'(by decide), batch2[13]'(by decide), batch4[35]'(by decide), batch4[45]'(by decide),
  batch4[48]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[21]'(by decide), batch6[26]'(by decide), batch6[45]'(by decide),
  batch7[4]'(by decide), batch7[39]'(by decide), batch7[47]'(by decide), batch8[7]'(by decide), batch8[18]'(by decide), batch8[19]'(by decide),
  batch11[23]'(by decide), batch11[26]'(by decide), batch11[51]'(by decide), batch12[36]'(by decide), batch12[55]'(by decide), batch13[0]'(by decide),
  batch13[33]'(by decide), batch13[34]'(by decide), batch14[26]'(by decide), batch14[42]'(by decide), batch15[44]'(by decide), batch16[25]'(by decide),
  batch16[33]'(by decide), batch24[39]'(by decide), batch24[40]'(by decide), batch24[41]'(by decide), batch24[62]'(by decide), batch27[19]'(by decide),
  batch35[58]'(by decide), batch36[8]'(by decide), batch37[58]'(by decide), batch38[27]'(by decide), batch47[13]'(by decide), batch47[17]'(by decide),
  batch52[12]'(by decide), batch53[51]'(by decide), batch55[39]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys284.contains
  exactCore := true

private def localIndex284 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩,
  ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433619470903, 3, [3, 4, 8, 9], 30⟩,
  ⟨4433619473175, 3, [3, 4, 8, 9], 18⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433636248079, 3, [3, 4, 6, 8], 29⟩,
  ⟨4433648833303, 3, [4, 5, 8, 9], 27⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433669800463, 3, [1, 3, 6, 8], 31⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433686577943, 3, [0, 3, 8, 9], 21⟩, ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩,
  ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4437910244119, 3, [3, 7, 8, 9], 31⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩,
  ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4442205213463, 3, [3, 4, 8, 9], 23⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩,
  ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4433632054047, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054063, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054071, 3, [3, 4, 6, 8], 31⟩, ⟨4433636248343, 3, [3, 4, 6, 8], 29⟩, ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩,
  ⟨4437910506247, 2, [0, 3, 5, 7, 8], 25⟩, ⟨4437977352983, 3, [3, 6, 7, 8], 31⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩, ⟨4442238767895, 3, [4, 6, 7, 8], 31⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩, ⟨4433715942167, 3, [3, 4, 6, 8], 31⟩,
  ⟨4442276516631, 3, [3, 4, 6, 8], 25⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708497375767, 3, [3, 7, 8, 9], 27⟩
]

private theorem localIndexSound284 : checkSeedIndex localPlan284 localIndex284 = true :=
  index_of_summary_map localPlan284 (by decide +kernel)

private def localTags284 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393665779924705137441328414179719304878669268684688719905, 392324893002730925434805353357576449905099491842881884160, 397688620088297952295804390676561534961423388604799389738,
  3160818821779622329182400064109283770649683793994059790, 394719436284611254163741512906156156165639109534479024162, 392324849157681805507717481931281825611277524411463438357, 392606253990397082379418389884082980662916547056139112489,
  1819864762099025286707260393452304372330704729522573312, 396060364127648679023004340265331010947097678735103033368, 393474216519746449013756764356596016034425606762533883939, 3065036388862362857052744228589095454059083054209765415,
  2969248200971591842606746841932912886556420876309495841, 394432036463590393691436163373794895243660928751664955424, 3065036388862362857052744223633632370134420636575141904, 2969248201462200750632538571284151355154065742471757857,
  2400553068380596490928291551287417879857549048916541472, 3448164658739854662753715032651046163324477023838670871, 3256601254607680139049469024912856120811352924464418818, 1251147798104322679357328884747034508355725045945991204,
  393570004707638614866939475298211117255533789260102696978, 392797815933005318486713183262476769716690785036181049355, 2490341791983227038823720594068035710812230608189329421, 394910942782014026537227425904680249372670458014535254047,
  393091146709935838136860103675656137440525699152854581274, 2969248110027757063383897408405693855170100129531564059, 2496334039684714544575688240468596168178730064781836320, 397305467064371669681228505250083228663098061087834112031,
  392510473019092964325770993194886011111963133787393757227, 3448164658739854662753715037581120919585899188287377408, 92166082203830343042347982901266897234113020825602
]

private theorem localCoverage284 :
    indexedCliqueCoverage localPlan284 localIndex284 4433619475207 35183556066111 localTags284 = true := by decide +kernel

theorem localCovered284 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619475207 x) (upper : packedSubset x 35183556066111)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan284 localIndex284 localIndexSound284
    localCoverage284 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows284 kept (equal rfl ▸ correct) noClique absent

private def localKeys285 : List Nat := [4433619475095]

private def localRows285 : List SemanticReceipt := [(ofCompact SevenBitmap.row1319 SevenBitmap.bank1319 SevenBitmap.checked1319)]

private theorem alignedRows285 :
    localRows285.map SemanticReceipt.core = localKeys285.map (fun c => c % 2^36) := by rfl

private def localPlan285 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide),
  batch0[41]'(by decide), batch1[4]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide),
  batch1[49]'(by decide), batch1[58]'(by decide), batch2[12]'(by decide), batch2[15]'(by decide), batch2[28]'(by decide), batch3[55]'(by decide),
  batch3[61]'(by decide), batch4[38]'(by decide), batch4[49]'(by decide), batch5[21]'(by decide), batch5[59]'(by decide), batch5[63]'(by decide),
  batch6[63]'(by decide), batch7[3]'(by decide), batch8[19]'(by decide), batch10[52]'(by decide), batch11[26]'(by decide), batch13[0]'(by decide),
  batch13[3]'(by decide), batch13[35]'(by decide), batch14[42]'(by decide), batch15[46]'(by decide), batch15[47]'(by decide), batch15[59]'(by decide),
  batch16[6]'(by decide), batch16[55]'(by decide), batch17[33]'(by decide), batch25[22]'(by decide), batch27[19]'(by decide), batch27[20]'(by decide),
  batch27[51]'(by decide), batch38[2]'(by decide), batch53[51]'(by decide), batch55[39]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys285.contains
  exactCore := true

private def localIndex285 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433619468983, 3, [0, 3, 8, 9], 36⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833175, 2, [3, 4, 5, 8, 9], 21⟩, ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩,
  ⟨4437914438167, 3, [3, 7, 8, 9], 21⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩,
  ⟨4450795147927, 2, [3, 4, 7, 8, 9], 21⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4455094305303, 3, [2, 3, 7, 8], 29⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩, ⟨4433686579863, 3, [0, 3, 8, 9], 17⟩,
  ⟨4433715942039, 3, [3, 4, 5, 6, 8], 39⟩, ⟨4442209407639, 3, [3, 4, 6, 7], 27⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708497375767, 3, [3, 7, 8, 9], 27⟩
]

private theorem localIndexSound285 : checkSeedIndex localPlan285 localIndex285 = true :=
  index_of_summary_map localPlan285 (by decide +kernel)

private def localTags285 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 396443426630597822856689576339662155948952537141676609552, 395006760290636067008649189374250089858808968863434276897,
  396245941130621137332742520940538892812728575712632504351, 3448164658741252223733783504189115224634756400015279152, 2496332578762906116688917214666048236173855985066442789, 396347686581229442520939827083955198247115189917929439263,
  3065036388862362857052744223633632370162867261538635799, 394432083231865793350286362292575869204063235448420565025, 2969248110027757063383897408405693854016615743690444821, 394623626174216813098822889281347270908729563431533871136,
  3065036388862362857052744223633632371286796783413694470, 392899565768163127289848435011095107820476848796919267361, 3065036388862362857052744223633632370134438224465235973, 392899565768163127289848435011095107599115919912404647969,
  1881585646047246684165
]

private theorem localCoverage285 :
    indexedCliqueCoverage localPlan285 localIndex285 4433619475079 35183556066239 localTags285 = true := by decide +kernel

theorem localCovered285 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619475079 x) (upper : packedSubset x 35183556066239)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan285 localIndex285 localIndexSound285
    localCoverage285 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows285 kept (equal rfl ▸ correct) noClique absent

private def localKeys286 : List Nat := []

private def localRows286 : List SemanticReceipt := []

private theorem alignedRows286 :
    localRows286.map SemanticReceipt.core = localKeys286.map (fun c => c % 2^36) := by rfl

private def localPlan286 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[31]'(by decide),
  batch0[33]'(by decide), batch0[35]'(by decide), batch0[37]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[15]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[46]'(by decide), batch1[49]'(by decide), batch1[52]'(by decide),
  batch2[55]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch5[21]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide),
  batch5[62]'(by decide), batch6[62]'(by decide), batch8[19]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch13[0]'(by decide),
  batch14[42]'(by decide), batch15[44]'(by decide), batch15[46]'(by decide), batch15[47]'(by decide), batch15[60]'(by decide), batch25[21]'(by decide),
  batch25[26]'(by decide), batch27[19]'(by decide), batch27[21]'(by decide), batch37[25]'(by decide), batch46[44]'(by decide), batch56[42]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys286.contains
  exactCore := true

private def localIndex286 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩,
  ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619470863, 3, [3, 4, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩,
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩, ⟨4433686581839, 3, [3, 4, 6, 8], 31⟩, ⟨4442205213271, 3, [3, 4, 7, 8], 31⟩, ⟨4433686581847, 3, [3, 4, 6, 8], 35⟩, ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound286 : checkSeedIndex localPlan286 localIndex286 = true :=
  index_of_summary_map localPlan286 (by decide +kernel)

private def localTags286 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 3448164658741250862588738929849909756653641803528929311, 1251165336458481487867172786107637612860557820872888325, 392324852080685080169523318338651491043843563723328520210,
  478910794273805621920532039162329649046587039389978658, 392989377875613554594007976640870482731843989762808610829, 1251150721464403139241475141778789186580616599103803409, 393953131515858361743334898462368359984004513352513683474,
  1245160025985380270211415478566404221251302978898169871, 392324852080685080169523318338651491043843563723328520210, 287435080039164585824337400151132548265786046308749327, 3160818821779622307883271846162057882137265992555692036,
  395581397888169437251617124046189560794857977331291783202, 2298771080231360433298722904363203981762048887787098143, 395102536877346070088751845348404018938613231828394967065, 1819864762097626364566892603669791391177017885918040092,
  393570019413576510619062219309804284297590037347527360536, 1724076483106940216435495496916801576126582438077599756, 393761559433391194232316586946488270387082322322927386643, 287354607644006728652863623738414344951241091607760909,
  3160818821779622307883271846162057882137265992555692036, 395581397888169437251617124046189560794857977331291783202, 2298771080231360433298722904363203981762048887787098145, 395102536877346070088751845348404018938613231828394967065,
  1819864762097626364566892603669791391176736410941329435, 393570017952052570841548935878285598546161332171247779864, 2298771080231360433215644886955494514285197437038104588, 396251883687021642647697485240875156387542581712034332697,
  34709191172882078831359011743283668193290
]

private theorem localCoverage286 :
    indexedCliqueCoverage localPlan286 localIndex286 4433619475015 35183556066303 localTags286 = true := by decide +kernel

theorem localCovered286 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619475015 x) (upper : packedSubset x 35183556066303)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan286 localIndex286 localIndexSound286
    localCoverage286 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows286 kept (equal rfl ▸ correct) noClique absent

private def localKeys287 : List Nat := [4433619469847, 4433686578711]

private def localRows287 : List SemanticReceipt := [(ofCompact SevenBitmap.row1312 SevenBitmap.bank1312 SevenBitmap.checked1312), (ofCompact SevenBitmap.row348 SevenBitmap.bank348 SevenBitmap.checked348)]

private theorem alignedRows287 :
    localRows287.map SemanticReceipt.core = localKeys287.map (fun c => c % 2^36) := by rfl

private def localPlan287 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[34]'(by decide), batch0[37]'(by decide), batch0[39]'(by decide),
  batch0[55]'(by decide), batch0[62]'(by decide), batch1[0]'(by decide), batch1[15]'(by decide), batch1[23]'(by decide), batch1[27]'(by decide),
  batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide), batch1[52]'(by decide), batch1[54]'(by decide), batch2[0]'(by decide),
  batch2[4]'(by decide), batch2[20]'(by decide), batch2[36]'(by decide), batch2[61]'(by decide), batch3[60]'(by decide), batch4[14]'(by decide),
  batch4[40]'(by decide), batch4[41]'(by decide), batch4[42]'(by decide), batch4[49]'(by decide), batch5[9]'(by decide), batch5[18]'(by decide),
  batch5[26]'(by decide), batch6[43]'(by decide), batch6[44]'(by decide), batch6[54]'(by decide), batch6[55]'(by decide), batch7[27]'(by decide),
  batch8[7]'(by decide), batch10[59]'(by decide), batch11[23]'(by decide), batch11[27]'(by decide), batch13[0]'(by decide), batch13[2]'(by decide),
  batch13[7]'(by decide), batch13[42]'(by decide), batch14[42]'(by decide), batch14[45]'(by decide), batch15[51]'(by decide), batch16[31]'(by decide),
  batch16[34]'(by decide), batch18[8]'(by decide), batch22[22]'(by decide), batch26[10]'(by decide), batch27[15]'(by decide), batch27[16]'(by decide),
  batch27[17]'(by decide), batch27[24]'(by decide), batch27[48]'(by decide), batch34[29]'(by decide), batch37[26]'(by decide), batch37[57]'(by decide),
  batch38[23]'(by decide), batch44[15]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide)
]
  ears := group59_sharedEarTable
  accepted := localKeys287.contains
  exactCore := true

private def localIndex287 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433619469839, 3, [1, 3, 8, 9], 19⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433619730959, 3, [4, 7, 8, 9], 21⟩,
  ⟨4433653023247, 3, [1, 3, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4433686577679, 3, [1, 3, 8, 9], 27⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩,
  ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571121336855, 2, [0, 3, 4, 8, 9], 19⟩,
  ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533131096599, 3, [0, 3, 8, 9], 31⟩, ⟨22025805513239, 3, [0, 4, 9], 14⟩, ⟨4433615283735, 3, [0, 3, 4, 9], 27⟩, ⟨4433615537687, 3, [4, 7, 8, 9], 29⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433619469855, 3, [3, 4, 8, 9], 33⟩, ⟨4433619469871, 3, [3, 4, 8, 9], 33⟩, ⟨4433619469879, 3, [3, 4, 8, 9], 33⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619739159, 3, [0, 4, 5, 8], 41⟩, ⟨4433619994127, 3, [3, 6, 7, 8], 29⟩,
  ⟨4433620255247, 3, [5, 6, 7, 8], 37⟩, ⟨4433636247055, 3, [3, 4, 6, 8], 29⟩, ⟨4433636247063, 3, [3, 4, 6, 8], 29⟩, ⟨4433636508175, 3, [4, 5, 8], 30⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433648829975, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4435762759191, 3, [0, 4, 7], 25⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435766960647, 3, [0, 3, 4, 8], 26⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914437143, 3, [3, 7, 8, 9], 21⟩,
  ⟨4437914698263, 2, [2, 3, 5, 7, 8], 24⟩, ⟨4437947990551, 3, [0, 3, 5, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442209404439, 3, [3, 4, 8, 9], 17⟩, ⟨4446504370711, 3, [3, 4, 7], 30⟩, ⟨4450799338039, 3, [3, 7, 8], 23⟩,
  ⟨4450799339031, 3, [3, 4, 7, 8], 33⟩, ⟨4571054229015, 2, [3, 4, 7, 8, 9], 20⟩, ⟨4433619994127, 3, [3, 5, 7, 8], 41⟩, ⟨4433653031447, 2, [0, 3, 4, 6, 8], 28⟩, ⟨4433686578719, 3, [3, 4, 6, 8], 33⟩, ⟨4433686578735, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433686578743, 3, [3, 4, 6, 8], 33⟩, ⟨4433686586903, 3, [3, 4, 6, 8], 23⟩, ⟨4433715938839, 3, [4, 5, 6, 8], 27⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4442205218327, 3, [0, 3, 4, 6], 31⟩, ⟨4442205472279, 3, [4, 7, 8], 30⟩,
  ⟨4442238764567, 3, [4, 6, 7, 8], 33⟩, ⟨22025805513239, 3, [0, 3, 8, 9], 17⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound287 : checkSeedIndex localPlan287 localIndex287 = true :=
  index_of_summary_map localPlan287 (by decide +kernel)

private def localTags287 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394234546579308110786211940666559252991622124641649295393, 3639730985919905700273828176156895645241996368944366640, 3448164658741253924953504551208061272957834413222658087,
  3639730985919905678927973802494241136285733049436475433, 392420628758449379454042726318389020890916517211751841831, 102779034288513202997277863941699155477554601482910699537, 393953181206936332419802574233730219300015949961043578899,
  392324895925734200096610864449196472533496099792112062464, 2969248110027757063384222328074971099594799372016816142, 2496301887741441009012022161817040791847247130730233888, 392995394969378106881182855349068331700576366596517265439,
  3448164658739854662753715032651046163324459491781972000, 396922411778320011459059649065997328994614478384188624917, 2394559359065967566777467136022667463738624898099974202, 395964580234322529325838511345529311994589011602380357658,
  396156148022268276407652489552356031545059563350745813046, 3256601254607680139049144342970379948135581636221079590, 3160818821779622329057784067992242215707430331558002724, 394910964704226375047284863627547527939684831542101934114,
  3256601254607680139049144342970379946981235082668605444, 3160818821781010340853221703453981728278308755335348260, 3160818821779622329068166522515073491019811756502679586, 3256601254607680160228846643230653566424688119328800802,
  2394559359067365127819519200954797157222441537426030628, 393186889682241987758003806988608936702487944653583613978, 393378453086374162621917730301496168908469822890379448356, 2969248110027757063383897408405769394593837485551521801,
  2496369115746311912019374346114572944007902123763236896, 397401249496597606371192143565302670250059348928276463647, 394713435359087679559661117046414580563415071275535699999, 3448164658739854662753715037616179786794993592189128719,
  1245160025896180692391539755001013064491505673464385542, 392324879849216189456678764208663312653220937186046836754, 392893596904309436540360579951673664464942351410203987981, 2490341791983227038922373204414084768757347055278297088,
  392995324816608175903411894673842436446304244115634651167, 393186889682241987757925922614959076802324324802189262874, 1163298941739456335879
]

private theorem localCoverage287 :
    indexedCliqueCoverage localPlan287 localIndex287 4433619469831 35183556060735 localTags287 = true := by decide +kernel

theorem localCovered287 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433619469831 x) (upper : packedSubset x 35183556060735)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan287 localIndex287 localIndexSound287
    localCoverage287 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows287 kept (equal rfl ▸ correct) noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end
