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

import all RamseyC11.EightEdgeEars.Part11Segment005


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys306 : List Nat := [17902641103415, 17902641111607, 17902641365559, 17902641627703, 17902657880631, 17902674657847, 17902708212279, 17902708220471, 17904788587063, 17911231038007, 17911264592439]

private def localRows306 : List LiftReceipt := [liftRows134[2]'(by decide), liftRows134[11]'(by decide), liftRows134[10]'(by decide), liftRows134[9]'(by decide), liftRows134[8]'(by decide), liftRows134[6]'(by decide), liftRows134[5]'(by decide), liftRows134[12]'(by decide), liftRows134[4]'(by decide), liftRows134[3]'(by decide), liftRows134[7]'(by decide)]

private theorem alignedRows306 :
    localRows306.map (fun row => row.record.core) = localKeys306 := by rfl

private def localPlan306 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[54]'(by decide), batch0[62]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide),
  batch1[31]'(by decide), batch1[33]'(by decide), batch6[31]'(by decide), batch9[24]'(by decide), batch16[37]'(by decide), batch16[40]'(by decide),
  batch17[7]'(by decide), batch17[56]'(by decide), batch18[20]'(by decide), batch18[23]'(by decide), batch18[45]'(by decide), batch18[48]'(by decide),
  batch19[24]'(by decide), batch20[0]'(by decide), batch20[20]'(by decide), batch20[41]'(by decide), batch21[50]'(by decide), batch28[24]'(by decide),
  batch28[25]'(by decide), batch28[45]'(by decide), batch28[55]'(by decide), batch29[9]'(by decide), batch29[13]'(by decide), batch29[16]'(by decide),
  batch30[50]'(by decide), batch31[7]'(by decide), batch31[10]'(by decide), batch31[28]'(by decide), batch31[63]'(by decide), batch34[9]'(by decide),
  batch34[12]'(by decide), batch34[23]'(by decide), batch34[24]'(by decide), batch34[27]'(by decide), batch34[47]'(by decide), batch37[6]'(by decide),
  batch39[23]'(by decide), batch45[4]'(by decide), batch45[28]'(by decide), batch46[8]'(by decide), batch46[18]'(by decide), batch46[48]'(by decide),
  batch47[23]'(by decide), batch48[22]'(by decide), batch53[62]'(by decide), batch54[34]'(by decide), batch54[52]'(by decide), batch55[16]'(by decide),
  batch56[59]'(by decide), batch57[4]'(by decide), batch58[0]'(by decide), batch58[7]'(by decide), batch58[9]'(by decide), batch59[25]'(by decide),
  batch60[22]'(by decide), batch61[23]'(by decide), batch61[58]'(by decide), batch62[39]'(by decide), batch62[43]'(by decide), batch62[44]'(by decide),
  batch62[46]'(by decide), batch63[50]'(by decide), batch64[26]'(by decide), batch81[48]'(by decide), batch82[19]'(by decide), batch82[22]'(by decide),
  batch92[47]'(by decide), batch92[63]'(by decide), batch93[10]'(by decide)
]
  ears := #[]
  accepted := localKeys306.contains
  exactCore := true

private def localIndex306 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918747230743, 3, [0, 7, 8, 9], 19⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩,
  ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901567894039, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901626606135, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17903714853399, 3, [0, 4, 9], 26⟩, ⟨17903715369495, 3, [0, 4, 5, 9], 33⟩,
  ⟨17903781954071, 3, [0, 6, 8, 9], 28⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905862853143, 3, [0, 3, 5, 9], 33⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17905895883287, 3, [0, 5, 8, 9], 23⟩, ⟨17905921049143, 3, [0, 6, 9], 24⟩,
  ⟨17908009812503, 3, [0, 7, 9], 23⟩, ⟨17910149177879, 3, [0, 4, 9], 24⟩, ⟨17910165684791, 3, [0, 1, 6, 9], 29⟩, ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩, ⟨17918755619383, 3, [0, 4, 7], 26⟩, ⟨18451323437591, 3, [0, 4, 9], 20⟩,
  ⟨18451323699735, 3, [0, 5, 9], 28⟩, ⟨18451356729879, 3, [0, 6, 9], 20⟩, ⟨18451390284311, 3, [0, 6, 9], 24⟩, ⟨18452388536855, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452388790807, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452396917271, 2, [0, 1, 7, 8, 9], 18⟩,
  ⟨19001071387159, 3, [0, 2, 5, 7], 21⟩, ⟨19001079513623, 3, [0, 5, 8, 9], 27⟩, ⟨19001087377975, 3, [0, 8, 9], 19⟩, ⟨19001137709623, 3, [0, 6, 8], 26⟩, ⟨19002144342583, 2, [0, 3, 7, 8, 9], 17⟩, ⟨20100590625303, 3, [0, 6, 8, 9], 20⟩,
  ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩, ⟨20100607394327, 3, [6, 8, 9], 21⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100649337399, 3, [0, 4, 6], 24⟩, ⟨20101655970359, 3, [4, 7, 8, 9], 25⟩, ⟨22299622261303, 3, [1, 4, 8], 21⟩,
  ⟨26697660383799, 3, [0, 1, 8, 9], 17⟩, ⟨17901567631927, 3, [0, 1, 4, 9], 22⟩, ⟨17901568148023, 3, [0, 4, 5, 9], 19⟩, ⟨17901576020535, 2, [0, 1, 4, 5, 6], 26⟩, ⟨17901576536631, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901584663095, 2, [0, 1, 5, 6, 9], 26⟩,
  ⟨17901601440311, 3, [0, 5, 8, 9], 19⟩, ⟨17901668024887, 3, [0, 6, 8, 9], 22⟩, ⟨17902649754167, 3, [0, 1, 4, 9], 22⟩, ⟨17902666531383, 3, [0, 1, 5, 9], 16⟩, ⟨17902691435031, 3, [0, 6, 8, 9], 22⟩, ⟨17902750155287, 2, [4, 5, 6, 8, 9], 24⟩,
  ⟨17903731884567, 3, [0, 4, 8, 9], 33⟩, ⟨17903765176855, 3, [0, 6, 8, 9], 34⟩, ⟨17904788849175, 3, [0, 7, 8, 9], 21⟩, ⟨17904805364247, 3, [0, 1, 3, 4], 24⟩, ⟨17904813752887, 3, [0, 5, 6, 9], 28⟩, ⟨17906936070711, 3, [0, 3, 7, 9], 25⟩,
  ⟨17910157304375, 3, [0, 4, 6, 9], 34⟩, ⟨17911222911543, 3, [0, 4, 7, 9], 24⟩, ⟨17913370133047, 3, [0, 4, 7, 9], 24⟩, ⟨17918747238935, 2, [4, 5, 6, 7, 9], 20⟩, ⟨17918747492887, 3, [0, 5, 7, 9], 23⟩, ⟨17918747755063, 3, [0, 5, 7, 9], 23⟩,
  ⟨17918805951031, 3, [6, 7, 8, 9], 30⟩, ⟨17920894714391, 3, [0, 7, 8, 9], 31⟩, ⟨17927337165335, 3, [0, 7, 8, 9], 39⟩, ⟨22299614396983, 3, [0, 5, 8, 9], 19⟩, ⟨22300679234071, 2, [4, 5, 7, 8, 9], 16⟩, ⟨22300679225911, 3, [0, 1, 7, 9], 19⟩,
  ⟨17902657888823, 2, [0, 1, 4, 6, 9], 27⟩, ⟨17902683308599, 2, [0, 1, 5, 6, 9], 26⟩, ⟨17902724989495, 2, [0, 4, 6, 8, 9], 25⟩
]

private theorem localIndexSound306 : checkSeedIndex localPlan306 localIndex306 = true :=
  index_of_summary_map localPlan306 (by decide +kernel)

private def localTags306 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 395102497325569523415523816733466737204798294775233642537, 395102542723486448043613138753861207823542864437750202402, 392893612981028156949667489473722733200520369904809611332,
  3735507572652208823696228989966654212561792863035723847, 394336341720793674839984450733952087124031734305446756392, 4118643150060188369397556847851211903877053527530147857, 4022860717232131899340705073247758889121337494089629743,
  3065036480921229791784889738587672222260580228050911275, 3735507572652208823695905100241804472908146266726268961, 394240496443484416121911496289605477833305128276951892008, 397401316725762129295981615274994622708642193745087369231,
  4118643150060188369397556847851211903877053527262560280, 2496304809718871863483216544370378163895467434163437615, 393665781385069439829715397903173107377696583411451297823, 3735507572652208823695905100241729135252990793930575883,
  398167577649888220428745685284455172417629894831204007976, 3065036388863748508061706803315557215837600410540969997, 395581450503701626206850227962249185118909594692858544161, 397107955257141116737144330325523871278725850829764694044,
  3256601254607680139049144342970456502117295175859245076, 2969248200837780905941550439809454101403969810602655783, 392516412652869314793443249196022769093602248391940702240, 3160818821779622307883271846162057883299493746666311693,
  394910980780766707870225055728869996087851240179701841954, 4022860717232131899340382847367440086444286369131663423, 392324859479114794392775138983316734851638243831824973867, 393570025260161494708863917602488621903359717464787652680,
  75706603283975013208074
]

private theorem localCoverage306 :
    indexedCliqueCoverage localPlan306 localIndex306 17902641103415 34977401823799 localTags306 = true := by decide +kernel

theorem localCovered306 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641103415 x) (upper : packedSubset x 34977401823799)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan306 localIndex306 localIndexSound306
    localCoverage306 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows306 kept (equal rfl ▸ correct) noClique

private def localKeys307 : List Nat := [17902641103391, 17902657880607]

private def localRows307 : List LiftReceipt := [liftRows134[13]'(by decide), liftRows134[14]'(by decide)]

private theorem alignedRows307 :
    localRows307.map (fun row => row.record.core) = localKeys307 := by rfl

private def localPlan307 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch1[24]'(by decide), batch6[6]'(by decide), batch6[27]'(by decide), batch9[47]'(by decide),
  batch9[63]'(by decide), batch16[37]'(by decide), batch17[7]'(by decide), batch17[55]'(by decide), batch18[34]'(by decide), batch18[35]'(by decide),
  batch18[47]'(by decide), batch19[38]'(by decide), batch20[0]'(by decide), batch20[19]'(by decide), batch20[35]'(by decide), batch20[41]'(by decide),
  batch20[57]'(by decide), batch21[49]'(by decide), batch28[55]'(by decide), batch29[9]'(by decide), batch29[16]'(by decide), batch31[9]'(by decide),
  batch31[27]'(by decide), batch32[12]'(by decide), batch34[1]'(by decide), batch37[5]'(by decide), batch45[3]'(by decide), batch46[46]'(by decide),
  batch48[16]'(by decide), batch53[29]'(by decide), batch54[41]'(by decide), batch56[56]'(by decide), batch57[53]'(by decide), batch57[61]'(by decide),
  batch59[24]'(by decide), batch62[39]'(by decide), batch62[41]'(by decide), batch82[21]'(by decide), batch92[46]'(by decide), batch92[48]'(by decide),
  batch92[59]'(by decide), batch93[0]'(by decide)
]
  ears := #[]
  accepted := localKeys307.contains
  exactCore := true

private def localIndex307 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨17901567369759, 3, [0, 1, 8, 9], 17⟩, ⟨17901567885855, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901634470431, 3, [0, 1, 8, 9], 17⟩,
  ⟨17901659636255, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17903714853399, 3, [0, 4, 9], 26⟩, ⟨17903781954071, 3, [0, 6, 8, 9], 28⟩, ⟨17905854202399, 2, [0, 1, 4, 5, 7], 21⟩, ⟨17905879106071, 3, [0, 5, 6, 9], 37⟩, ⟨17905887494687, 3, [1, 5, 9], 26⟩,
  ⟨17905921049119, 3, [1, 6, 9], 26⟩, ⟨17910148915743, 3, [0, 1, 2, 9], 22⟩, ⟨17910149177879, 3, [0, 4, 9], 24⟩, ⟨17910165684767, 3, [0, 1, 6], 23⟩, ⟨17910216016415, 3, [0, 1, 2, 9], 22⟩, ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩,
  ⟨17911222649375, 3, [0, 1, 2, 9], 22⟩, ⟨17918755619359, 2, [0, 1, 4, 7, 9], 19⟩, ⟨18451390284311, 3, [0, 6, 9], 24⟩, ⟨18452388536855, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452396917271, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001087377951, 3, [1, 6, 8], 19⟩,
  ⟨19001137709599, 3, [1, 6, 8], 26⟩, ⟨19002152731159, 3, [0, 5, 8, 9], 35⟩, ⟨20100590617119, 2, [0, 1, 6, 8, 9], 16⟩, ⟨22299622261279, 3, [1, 4, 8], 25⟩, ⟨17901567631903, 3, [0, 1, 4, 9], 22⟩, ⟨17901584409111, 2, [0, 1, 4, 5, 6], 26⟩,
  ⟨17901651247647, 2, [0, 1, 6, 8, 9], 24⟩, ⟨17902641365535, 3, [0, 1, 4, 9], 22⟩, ⟨17902674657823, 3, [0, 1, 8, 9], 22⟩, ⟨17903731622431, 3, [1, 4, 8, 9], 32⟩, ⟨17904780460575, 2, [0, 1, 4, 7, 9], 23⟩, ⟨17904788587039, 2, [0, 1, 7, 8, 9], 23⟩,
  ⟨17906936070687, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17918747238935, 2, [4, 5, 6, 7, 9], 20⟩, ⟨17918747230751, 2, [0, 1, 7, 8, 9], 20⟩, ⟨22300679225887, 2, [0, 1, 2, 7, 9], 16⟩, ⟨17902657888799, 2, [0, 1, 4, 8, 9], 27⟩, ⟨17902658142751, 2, [0, 1, 4, 8, 9], 27⟩,
  ⟨17902674919967, 2, [0, 1, 5, 8, 9], 26⟩, ⟨17902691435039, 2, [0, 1, 6, 8, 9], 26⟩
]

private theorem localIndexSound307 : checkSeedIndex localPlan307 localIndex307 = true :=
  index_of_summary_map localPlan307 (by decide +kernel)

private def localTags307 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 394432062770530664351758231313629741057344258372046094370, 392797823240647311654123544297561501105730204203715006502, 393378482225485382692346226707923158916113255852425089050,
  4022860717232131899340382847367440085295850725933715491, 395198322232619887354651781077652914340353292231964033067, 392420675526279805807899063522655585394263739329992200235, 3256601254607680139049144342970379946981252636470743082,
  2975206743793705759776989144595891017595060933225873447, 394240499366420778339473870661927982945893046934577414176, 2969248110027757063384220822749553702097560118362181669, 92166037610846890923118903465734316336204449120288
]

private theorem localCoverage307 :
    indexedCliqueCoverage localPlan307 localIndex307 17902641103375 34977401823807 localTags307 = true := by decide +kernel

theorem localCovered307 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641103375 x) (upper : packedSubset x 34977401823807)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan307 localIndex307 localIndexSound307
    localCoverage307 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows307 kept (equal rfl ▸ correct) noClique

private def localKeys308 : List Nat := [17902641103639, 17902641103647, 17902641103671, 17902641627927, 17902641627959, 17902657880855, 17906936070935]

private def localRows308 : List LiftReceipt := [liftRows134[15]'(by decide), liftRows134[21]'(by decide), liftRows134[19]'(by decide), liftRows134[18]'(by decide), liftRows134[20]'(by decide), liftRows134[17]'(by decide), liftRows134[16]'(by decide)]

private theorem alignedRows308 :
    localRows308.map (fun row => row.record.core) = localKeys308 := by rfl

private def localPlan308 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch1[0]'(by decide), batch6[9]'(by decide), batch6[27]'(by decide), batch7[26]'(by decide), batch8[51]'(by decide),
  batch9[24]'(by decide), batch9[48]'(by decide), batch9[55]'(by decide), batch14[61]'(by decide), batch15[20]'(by decide), batch16[4]'(by decide),
  batch16[35]'(by decide), batch18[2]'(by decide), batch18[25]'(by decide), batch18[38]'(by decide), batch18[48]'(by decide), batch18[49]'(by decide),
  batch20[22]'(by decide), batch20[36]'(by decide), batch20[57]'(by decide), batch21[12]'(by decide), batch21[52]'(by decide), batch28[25]'(by decide),
  batch28[45]'(by decide), batch29[6]'(by decide), batch29[16]'(by decide), batch31[7]'(by decide), batch31[12]'(by decide), batch31[63]'(by decide),
  batch32[2]'(by decide), batch34[1]'(by decide), batch34[5]'(by decide), batch37[8]'(by decide), batch37[46]'(by decide), batch39[23]'(by decide),
  batch39[60]'(by decide), batch44[62]'(by decide), batch47[25]'(by decide), batch47[61]'(by decide), batch52[17]'(by decide), batch53[30]'(by decide),
  batch53[47]'(by decide), batch53[48]'(by decide), batch54[43]'(by decide), batch59[24]'(by decide), batch59[25]'(by decide), batch60[19]'(by decide),
  batch60[42]'(by decide), batch61[28]'(by decide), batch62[36]'(by decide), batch81[24]'(by decide), batch81[39]'(by decide), batch81[49]'(by decide),
  batch81[52]'(by decide), batch81[63]'(by decide), batch82[15]'(by decide), batch90[23]'(by decide), batch92[56]'(by decide), batch93[13]'(by decide),
  batch98[0]'(by decide)
]
  ears := #[]
  accepted := localKeys308.contains
  exactCore := true

private def localIndex308 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901567370007, 3, [0, 4, 6, 9], 33⟩, ⟨17901567885855, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩, ⟨17901609304855, 3, [0, 6, 8, 9], 28⟩,
  ⟨17901626606135, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901634470679, 3, [0, 6, 8, 9], 22⟩, ⟨17901642859287, 3, [0, 6, 8, 9], 30⟩, ⟨17902700347927, 2, [5, 6, 7, 8, 9], 23⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706981143, 3, [0, 5, 7, 9], 25⟩,
  ⟨17903714845463, 3, [0, 7, 8, 9], 33⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905870717719, 3, [0, 5, 6, 9], 37⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17905921049143, 3, [0, 6, 9], 24⟩, ⟨17905921049367, 3, [0, 6, 9], 24⟩,
  ⟨17910165685015, 2, [0, 1, 4, 6, 9], 20⟩, ⟨17910216016663, 3, [0, 6, 9], 24⟩, ⟨17911222649375, 3, [0, 1, 2, 9], 22⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17918755619607, 2, [0, 5, 6, 7, 9], 19⟩, ⟨18451323699735, 3, [0, 5, 9], 28⟩,
  ⟨18451356729879, 3, [0, 6, 9], 20⟩, ⟨18452388528919, 3, [0, 7, 9], 19⟩, ⟨18452396917271, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001079513623, 3, [0, 5, 8, 9], 27⟩, ⟨19001087378199, 2, [0, 2, 6, 8, 9], 17⟩, ⟨19002144342583, 2, [0, 3, 7, 8, 9], 17⟩,
  ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩, ⟨20100590617119, 2, [0, 1, 6, 8, 9], 16⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨22299622261527, 3, [4, 5, 8], 23⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨26697660383799, 3, [0, 1, 8, 9], 17⟩,
  ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨17901567623967, 3, [1, 8, 9], 32⟩, ⟨17901601440535, 3, [0, 5, 8, 9], 19⟩, ⟨17901634470687, 2, [0, 1, 6, 8, 9], 24⟩, ⟨17902632977207, 3, [0, 1, 5, 9], 32⟩, ⟨17902641365783, 3, [0, 7, 8, 9], 29⟩,
  ⟨17902649492255, 2, [0, 1, 3, 4, 9], 26⟩, ⟨17902649492279, 3, [0, 4, 8, 9], 28⟩, ⟨17902674658071, 3, [0, 5, 8, 9], 16⟩, ⟨17906936070687, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17906936070711, 3, [0, 3, 7, 9], 25⟩, ⟨17910157296439, 3, [0, 3, 4, 9], 28⟩,
  ⟨17910190850839, 3, [0, 3, 6, 9], 22⟩, ⟨17911231038231, 3, [0, 7, 8, 9], 36⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨22299606008631, 3, [0, 3, 5, 7], 21⟩, ⟨22299613872927, 3, [1, 5, 8], 21⟩, ⟨22299614397207, 3, [0, 5, 8, 9], 27⟩,
  ⟨22299639038775, 3, [0, 3, 8, 9], 19⟩, ⟨22299647427351, 3, [0, 3, 8, 9], 23⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨17901601440567, 2, [0, 3, 5, 6, 9], 26⟩, ⟨17902674658079, 2, [0, 1, 5, 8, 9], 26⟩, ⟨17902741766935, 2, [0, 5, 6, 8, 9], 25⟩,
  ⟨26701946962455, 3, [0, 2, 5, 8], 22⟩
]

private theorem localIndexSound308 : checkSeedIndex localPlan308 localIndex308 = true :=
  index_of_summary_map localPlan308 (by decide +kernel)

private def localTags308 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395198320772143007968632114129907999741810363575595827233, 398065785431450531846626910690355026695233632107379167257, 393474241365051274825976345873194140201932674698936586274,
  395389916329020985448456074326267291012453826015245828122, 3160818821779622307883599142644777488206368015247740958, 394815191040385850988553554894690250031486247698816237602, 3160818821779622307883271851096968452353125121671696406,
  394527846664971866318888058239758894780007963405075284002, 3831295851486814617343983044943417829374583522671464498, 1251141952922894802915223443554029119907159328710922278, 3927078284404074068174510350563953649944489787382759442,
  393282721806883951065706605863318658245739551776985251882, 3256601254607680139049467678043764969341109681816338463, 392420663834712722426310900580832351304840918553661538343, 3256601254607680139049144342970455948731298324243484719,
  397113927044064993571911945598618865731710682723479191591, 1245159935465256268272453922019306058793936388136701952, 3927078284404074068174510350563953649944489787382759442, 393474282287388429721738154292433103297809180569325207594,
  4996328492648981059095175499815
]

private theorem localCoverage308 :
    indexedCliqueCoverage localPlan308 localIndex308 17902641103623 34977401824063 localTags308 = true := by decide +kernel

theorem localCovered308 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641103623 x) (upper : packedSubset x 34977401824063)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan308 localIndex308 localIndexSound308
    localCoverage308 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows308 kept (equal rfl ▸ correct) noClique

private def localKeys309 : List Nat := [17902641103511, 17902641103767, 17902641627799, 17902674657943, 17902675182231, 17902708212375]

private def localRows309 : List LiftReceipt := [liftRows134[22]'(by decide), liftRows134[27]'(by decide), liftRows134[25]'(by decide), liftRows134[24]'(by decide), liftRows134[26]'(by decide), liftRows134[23]'(by decide)]

private theorem alignedRows309 :
    localRows309.map (fun row => row.record.core) = localKeys309 := by rfl

private def localPlan309 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[9]'(by decide), batch0[26]'(by decide), batch0[32]'(by decide), batch0[54]'(by decide), batch0[57]'(by decide), batch1[0]'(by decide),
  batch1[7]'(by decide), batch1[24]'(by decide), batch1[45]'(by decide), batch1[46]'(by decide), batch1[49]'(by decide), batch1[50]'(by decide),
  batch2[58]'(by decide), batch2[60]'(by decide), batch5[58]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch6[7]'(by decide),
  batch6[24]'(by decide), batch6[28]'(by decide), batch6[48]'(by decide), batch6[50]'(by decide), batch7[25]'(by decide), batch7[49]'(by decide),
  batch8[60]'(by decide), batch9[48]'(by decide), batch14[41]'(by decide), batch14[61]'(by decide), batch15[17]'(by decide), batch15[21]'(by decide),
  batch15[22]'(by decide), batch16[2]'(by decide), batch16[33]'(by decide), batch16[34]'(by decide), batch18[1]'(by decide), batch18[2]'(by decide),
  batch18[15]'(by decide), batch18[16]'(by decide), batch19[27]'(by decide), batch19[28]'(by decide), batch20[14]'(by decide), batch20[36]'(by decide),
  batch20[41]'(by decide), batch21[23]'(by decide), batch21[61]'(by decide), batch27[28]'(by decide), batch27[30]'(by decide), batch28[2]'(by decide),
  batch28[17]'(by decide), batch31[1]'(by decide), batch31[2]'(by decide), batch34[4]'(by decide), batch37[20]'(by decide), batch38[56]'(by decide),
  batch39[60]'(by decide), batch39[61]'(by decide), batch45[18]'(by decide), batch45[19]'(by decide), batch45[21]'(by decide), batch47[24]'(by decide),
  batch53[15]'(by decide), batch54[20]'(by decide), batch54[24]'(by decide), batch54[42]'(by decide), batch55[15]'(by decide), batch60[41]'(by decide),
  batch61[19]'(by decide), batch61[27]'(by decide), batch62[36]'(by decide), batch62[42]'(by decide), batch81[62]'(by decide), batch82[15]'(by decide),
  batch82[23]'(by decide), batch90[7]'(by decide), batch90[8]'(by decide), batch90[21]'(by decide), batch92[54]'(by decide), batch93[12]'(by decide)
]
  ears := #[]
  accepted := localKeys309.contains
  exactCore := true

private def localIndex309 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901626081935, 2, [0, 1, 3, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918738842255, 3, [1, 2, 3, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩,
  ⟨18451314786959, 3, [2, 3, 8], 28⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨17901558981295, 2, [1, 3, 4, 5, 6], 28⟩, ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981519, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩,
  ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901567361695, 2, [0, 1, 3, 8, 9], 29⟩, ⟨17901567361711, 3, [1, 3, 8, 9], 19⟩, ⟨17901567361719, 3, [0, 1, 3, 9], 19⟩, ⟨17901567369871, 2, [0, 1, 3, 4], 28⟩,
  ⟨17901567623831, 3, [3, 4, 5, 9], 29⟩, ⟨17901567885967, 3, [1, 3, 5, 9], 23⟩, ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901584138903, 3, [0, 1, 3, 6], 26⟩,
  ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901634470679, 3, [0, 6, 8, 9], 22⟩, ⟨17902641103503, 3, [1, 3, 8, 9], 19⟩, ⟨17902700347927, 2, [5, 6, 7, 8, 9], 23⟩, ⟨17903706456759, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17903706456975, 2, [0, 1, 3, 7, 9], 22⟩,
  ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706981007, 2, [1, 3, 5, 7, 9], 22⟩, ⟨17903714845327, 2, [1, 3, 7, 9], 22⟩, ⟨17903714845335, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17905854464655, 3, [1, 3, 5, 9], 41⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩,
  ⟨17905862328975, 3, [1, 3, 8, 9], 28⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩, ⟨17910148907695, 3, [0, 1, 3, 9], 35⟩, ⟨17910148907703, 3, [0, 1, 3, 9], 29⟩, ⟨17910157296271, 3, [1, 3, 9], 23⟩, ⟨17910216016663, 3, [0, 6, 9], 24⟩,
  ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩, ⟨17918738842295, 3, [0, 1, 3, 9], 25⟩, ⟨17918805951127, 2, [3, 4, 5, 6, 7], 19⟩, ⟨18451314786999, 3, [1, 3, 8], 23⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451315311255, 2, [0, 2, 3, 4, 5], 18⟩,
  ⟨18451323175575, 3, [0, 8, 9], 26⟩, ⟨19001078989455, 3, [1, 3, 8, 9], 22⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨20100590617239, 3, [0, 6, 8, 9], 20⟩, ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩,
  ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨26698759291415, 3, [5, 6, 8, 9], 17⟩, ⟨17901567885999, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901567886007, 3, [0, 3, 5, 9], 23⟩, ⟨17901567886231, 3, [0, 3, 5, 9], 23⟩, ⟨17901601440399, 2, [1, 3, 5, 8, 9], 25⟩,
  ⟨17902641111703, 3, [0, 1, 3, 4], 30⟩, ⟨17902666269359, 2, [0, 1, 3, 5, 9], 25⟩, ⟨17902666269591, 3, [0, 3, 5, 9], 23⟩, ⟨17902674657935, 2, [1, 3, 5, 8, 9], 25⟩, ⟨17902741766679, 3, [5, 6, 8, 9], 17⟩, ⟨17910190850711, 3, [0, 3, 6, 9], 32⟩,
  ⟨17911222649751, 3, [0, 3, 7, 9], 27⟩, ⟨17911231038103, 3, [3, 4, 7, 9], 25⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨17918747230871, 3, [0, 7, 8, 9], 29⟩, ⟨22299647427223, 3, [0, 3, 5, 8], 32⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩,
  ⟨22300679226007, 3, [5, 7, 8, 9], 25⟩, ⟨17901576274703, 3, [1, 5, 8, 9], 30⟩, ⟨17901584138895, 2, [1, 3, 6, 8, 9], 27⟩, ⟨17901601440439, 2, [0, 3, 5, 6, 9], 26⟩, ⟨17902674657975, 2, [0, 3, 5, 6, 9], 26⟩, ⟨17902733378455, 2, [0, 3, 5, 6, 9], 25⟩
]

private theorem localIndexSound309 : checkSeedIndex localPlan309 localIndex309 = true :=
  index_of_summary_map localPlan309 (by decide +kernel)

private def localTags309 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 397209779558143086120818691172736556581498998844247048224, 3831295851486814617343983049903640983778003929575460914, 395868802186021686274538934813188068973289172726916448297,
  4501768496800599000376152045404177440928872420400042017, 3160818821781018507765031723381952825815780234816262199, 396347652967070898960731989868165076149502000342409609250, 3831295851486814617343983044943342565509500500743098405,
  395868745188015348659006023527158161776442482665768747049, 4118643150060188369397556847851211903877053527531130913, 394432065693690043565750296838283975843207231530127982639, 3256601254607680139049144342970379946981235082940649490,
  2394559450433534199434382923291194245872543450415497255, 389123441050577470512255953134234680948569272198561818, 394809213407366221866016587091161253929959962819150282757, 394138742223576375899373749312006127509944376425613627396,
  2490341791983227017628437842859860410979446210229833759, 392516453575182771723200105239181259517021023401230204959, 478972085685111491739884400710057934827797611742367805, 3831295851486814617343983044943342565509482891107762189,
  395868837262596199420408972815221414776359106493360504873, 398257325451266593624688549753700675712779790235966836766, 395198325156692209753006752310977164840133578021888987173, 393570028182809350244504618569014483843448829884059226139,
  3065036388862362857052744223633632370134420636310573067, 399412728814871800444677943893546496191793981962426908705, 392324951554654571072455763030193005739722652248371167256, 3735507572652208823695905100241729135252973076922306570,
  397688687409231420898009957233666361696818702868248723496, 1440002899925369622528
]

private theorem localCoverage309 :
    indexedCliqueCoverage localPlan309 localIndex309 17902641103495 34977401824191 localTags309 = true := by decide +kernel

theorem localCovered309 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641103495 x) (upper : packedSubset x 34977401824191)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan309 localIndex309 localIndexSound309
    localCoverage309 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows309 kept (equal rfl ▸ correct) noClique

private def localKeys310 : List Nat := []

private def localRows310 : List LiftReceipt := []

private theorem alignedRows310 :
    localRows310.map (fun row => row.record.core) = localKeys310 := by rfl

private def localPlan310 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[46]'(by decide), batch1[47]'(by decide), batch2[58]'(by decide), batch2[59]'(by decide), batch5[60]'(by decide), batch5[61]'(by decide),
  batch6[48]'(by decide), batch7[25]'(by decide), batch8[60]'(by decide), batch8[61]'(by decide), batch14[45]'(by decide), batch15[17]'(by decide),
  batch15[18]'(by decide), batch18[16]'(by decide), batch19[28]'(by decide), batch19[29]'(by decide), batch21[23]'(by decide), batch21[24]'(by decide),
  batch27[28]'(by decide), batch27[29]'(by decide), batch31[2]'(by decide), batch45[20]'(by decide), batch89[44]'(by decide), batch90[22]'(by decide),
  batch92[49]'(by decide), batch92[55]'(by decide)
]
  ears := #[]
  accepted := localKeys310.contains
  exactCore := true

private def localIndex310 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981335, 3, [1, 4, 9], 33⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901567361719, 3, [0, 1, 3, 9], 19⟩, ⟨17901567361751, 3, [0, 3, 8, 9], 19⟩,
  ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩, ⟨17902649492119, 2, [3, 4, 5, 8, 9], 25⟩, ⟨17903706456759, 2, [0, 3, 4, 5, 9], 22⟩,
  ⟨17903706456791, 2, [0, 2, 3, 7, 9], 22⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩, ⟨17910148907703, 3, [0, 1, 3, 9], 29⟩, ⟨17910148907735, 3, [0, 2, 3, 9], 29⟩, ⟨17918738842295, 3, [0, 1, 3, 9], 25⟩, ⟨17918738842199, 3, [0, 2, 3, 9], 25⟩,
  ⟨18451314786999, 3, [1, 3, 8], 23⟩, ⟨18451314786903, 3, [2, 3, 8], 28⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨17901567885911, 3, [0, 3, 5, 9], 23⟩, ⟨17901567885943, 2, [0, 1, 3, 5, 9], 28⟩, ⟨17901601440343, 2, [0, 3, 5, 8, 9], 26⟩,
  ⟨17902666269303, 2, [0, 1, 3, 5, 9], 26⟩, ⟨17902674657879, 2, [0, 3, 5, 8, 9], 26⟩
]

private theorem localIndexSound310 : checkSeedIndex localPlan310 localIndex310 = true :=
  index_of_summary_map localPlan310 (by decide +kernel)

private def localTags310 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377401466887, 393474235519224520177497662204185512203271838235289911322, 393186891143765928535184489838345928467191213142442577929, 3065036388862362857052744223633632371286233829165436951,
  393091108710960170789842501175249181421715009554861916193, 24160437477216293242375927793162238955544
]

private theorem localCoverage310 :
    indexedCliqueCoverage localPlan310 localIndex310 17902641103431 34977401824255 localTags310 = true := by decide +kernel

theorem localCovered310 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641103431 x) (upper : packedSubset x 34977401824255)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan310 localIndex310 localIndexSound310
    localCoverage310 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows310 kept (equal rfl ▸ correct) noClique

private def localKeys311 : List Nat := [17902641107479, 17902641107511, 17902641107607, 17902641107735, 17902641107863, 17902641369655, 17902657884951, 17902674661943, 17911231042071, 17911231042103, 17911264596503, 17911264596535]

private def localRows311 : List LiftReceipt := [liftRows134[28]'(by decide), liftRows134[31]'(by decide), liftRows135[6]'(by decide), liftRows135[4]'(by decide), liftRows135[7]'(by decide), liftRows135[3]'(by decide), liftRows135[5]'(by decide), liftRows135[1]'(by decide), liftRows134[29]'(by decide), liftRows135[0]'(by decide), liftRows134[30]'(by decide), liftRows135[2]'(by decide)]

private theorem alignedRows311 :
    localRows311.map (fun row => row.record.core) = localKeys311 := by rfl

private def localPlan311 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide),
  batch3[2]'(by decide), batch3[9]'(by decide), batch3[28]'(by decide), batch3[30]'(by decide), batch3[54]'(by decide), batch6[4]'(by decide),
  batch6[9]'(by decide), batch6[30]'(by decide), batch6[50]'(by decide), batch6[57]'(by decide), batch8[51]'(by decide), batch8[54]'(by decide),
  batch9[55]'(by decide), batch10[2]'(by decide), batch14[17]'(by decide), batch14[54]'(by decide), batch15[22]'(by decide), batch16[34]'(by decide),
  batch16[35]'(by decide), batch16[37]'(by decide), batch17[42]'(by decide), batch17[43]'(by decide), batch17[56]'(by decide), batch17[60]'(by decide),
  batch18[17]'(by decide), batch20[22]'(by decide), batch20[24]'(by decide), batch21[45]'(by decide), batch21[52]'(by decide), batch21[54]'(by decide),
  batch27[30]'(by decide), batch27[34]'(by decide), batch27[63]'(by decide), batch28[17]'(by decide), batch28[19]'(by decide), batch28[29]'(by decide),
  batch28[39]'(by decide), batch31[2]'(by decide), batch31[12]'(by decide), batch31[14]'(by decide), batch31[63]'(by decide), batch32[2]'(by decide),
  batch32[4]'(by decide), batch32[12]'(by decide), batch33[52]'(by decide), batch34[4]'(by decide), batch34[5]'(by decide), batch34[23]'(by decide),
  batch34[24]'(by decide), batch34[47]'(by decide), batch34[59]'(by decide), batch37[8]'(by decide), batch38[56]'(by decide), batch38[61]'(by decide),
  batch39[35]'(by decide), batch44[9]'(by decide), batch44[10]'(by decide), batch44[11]'(by decide), batch44[18]'(by decide), batch44[19]'(by decide),
  batch45[2]'(by decide), batch46[40]'(by decide), batch47[0]'(by decide), batch47[41]'(by decide), batch48[0]'(by decide), batch48[2]'(by decide),
  batch48[17]'(by decide), batch53[13]'(by decide), batch53[17]'(by decide), batch54[16]'(by decide), batch54[28]'(by decide), batch54[29]'(by decide),
  batch54[35]'(by decide), batch55[5]'(by decide), batch56[57]'(by decide), batch57[47]'(by decide), batch57[55]'(by decide), batch57[62]'(by decide),
  batch61[19]'(by decide), batch61[21]'(by decide), batch61[23]'(by decide), batch61[25]'(by decide), batch61[27]'(by decide), batch62[6]'(by decide),
  batch62[36]'(by decide), batch62[38]'(by decide), batch82[15]'(by decide), batch82[18]'(by decide), batch86[32]'(by decide), batch92[1]'(by decide),
  batch92[42]'(by decide), batch92[45]'(by decide), batch98[21]'(by decide)
]
  ears := #[]
  accepted := localKeys311.contains
  exactCore := true

private def localIndex311 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901567365775, 3, [1, 3, 8, 9], 36⟩,
  ⟨17901567370007, 3, [0, 4, 6, 9], 33⟩, ⟨17901567889943, 3, [0, 3, 5, 9], 33⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901609304855, 3, [0, 6, 8, 9], 28⟩, ⟨17901609308695, 3, [0, 6, 8, 9], 26⟩,
  ⟨17901642859287, 3, [0, 6, 8, 9], 30⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17902632981015, 3, [0, 4, 9], 15⟩, ⟨17902666273303, 3, [0, 8, 9], 15⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903714845335, 2, [0, 3, 4, 5, 9], 22⟩,
  ⟨17903714845463, 3, [0, 7, 8, 9], 33⟩, ⟨17903714853399, 3, [0, 4, 9], 26⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854206487, 2, [0, 4, 5, 7, 9], 21⟩,
  ⟨17905862332951, 3, [0, 5, 9], 25⟩, ⟨17910165685015, 2, [0, 1, 4, 6, 9], 20⟩, ⟨17910165688855, 3, [0, 4, 6, 9], 30⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨17918755619607, 2, [0, 5, 6, 7, 9], 19⟩, ⟨17918755623447, 2, [0, 1, 5, 6, 7], 19⟩,
  ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451315053079, 2, [0, 1, 4, 5, 6], 18⟩, ⟨18451323175575, 3, [0, 8, 9], 26⟩, ⟨18451323179543, 3, [4, 8, 9], 20⟩, ⟨18451331568151, 3, [0, 4, 9], 26⟩,
  ⟨18451348345367, 2, [0, 4, 6, 8, 9], 18⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨19001087378199, 2, [0, 2, 6, 8, 9], 17⟩, ⟨19001087382039, 3, [0, 8, 9], 26⟩, ⟨19002144342583, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩,
  ⟨19002144346647, 3, [0, 5, 9], 19⟩, ⟨19002152731159, 3, [0, 5, 8, 9], 35⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100590617239, 3, [0, 6, 8, 9], 20⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨20100607394327, 3, [6, 8, 9], 21⟩,
  ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101655970359, 3, [4, 7, 8, 9], 25⟩, ⟨20101664358935, 3, [6, 8, 9], 25⟩, ⟨22299622261527, 3, [4, 5, 8], 23⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩,
  ⟨26697685553687, 3, [6, 8, 9], 16⟩, ⟨17901567365791, 3, [0, 1, 9], 37⟩, ⟨17901567365815, 3, [0, 3, 4, 9], 33⟩, ⟨17901567365719, 3, [0, 3, 8, 9], 36⟩, ⟨17901567373879, 3, [0, 1, 4, 9], 30⟩, ⟨17901567373975, 2, [0, 3, 4, 6, 9], 29⟩,
  ⟨17901567628055, 3, [0, 4, 5, 9], 32⟩, ⟨17901584151063, 3, [0, 4, 8, 9], 34⟩, ⟨17901592531863, 3, [0, 3, 6, 9], 29⟩, ⟨17901626086295, 3, [0, 3, 5, 6], 26⟩, ⟨17901634474551, 3, [0, 6, 8, 9], 30⟩, ⟨17901634474775, 3, [0, 6, 8, 9], 35⟩,
  ⟨17901651251735, 3, [0, 6, 8, 9], 35⟩, ⟨17902641107487, 3, [0, 1, 9], 33⟩, ⟨17902641115671, 3, [0, 4, 6, 9], 22⟩, ⟨17902657884695, 3, [0, 6, 9], 15⟩, ⟨17902666273431, 3, [3, 5, 6, 9], 27⟩, ⟨17902666273559, 3, [0, 5, 8, 9], 36⟩,
  ⟨17902666535447, 3, [0, 5, 8, 9], 40⟩, ⟨17902708216343, 3, [0, 6, 8, 9], 26⟩, ⟨17903731626519, 3, [0, 4, 8, 9], 28⟩, ⟨17904780202551, 3, [0, 1, 7, 9], 25⟩, ⟨17904780464663, 3, [0, 4, 7, 9], 29⟩, ⟨17904788591127, 3, [0, 7, 8, 9], 29⟩,
  ⟨17911222649751, 3, [0, 3, 7, 9], 27⟩, ⟨17911222653719, 3, [0, 6, 7, 9], 24⟩, ⟨17911222911543, 3, [0, 4, 7, 9], 24⟩, ⟨17911222915607, 3, [0, 6, 7, 9], 36⟩, ⟨17911231038103, 3, [3, 4, 7, 9], 25⟩, ⟨17918738846615, 3, [0, 5, 6, 7], 25⟩,
  ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨22300679229975, 3, [0, 7, 9], 19⟩, ⟨26698725741207, 3, [6, 8, 9], 24⟩, ⟨17902641107767, 3, [0, 1, 3, 9], 33⟩,
  ⟨17902649758231, 3, [0, 1, 4, 9], 42⟩, ⟨17902657884727, 3, [0, 4, 8, 9], 30⟩, ⟨26697652261399, 3, [0, 8, 9], 26⟩
]

private theorem localIndexSound311 : checkSeedIndex localPlan311 localIndex311 = true :=
  index_of_summary_map localPlan311 (by decide +kernel)

private def localTags311 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 90800429487839815745778331746718035379676420444096757786, 4501768496800599000376152045404254069858945579768877149, 3065036388863775050449784960572748053998219085532172291,
  396922410409479373433460818657582777861555628066637742113, 397688715176467708458586950415081563520438254700123525160, 3256601254607680139049144347916172214636346417665937457, 395677237320432477952271685569365772645756326833446977575,
  3065036388862362857052744228579423531000369046110474272, 396922404563472837040573896541646523777030101353770385441, 2298771080232753209431534134897287042615201490245062694, 392995330663863562875095572906623315119697149188948754457,
  3831295851486814617343983044943342565509482891107762189, 3735507665290899897724715605460857176763754016777306153, 395198407000316983216321666577369582262115020684862750760, 4118643150060188369397556847851211903877053527533949009,
  4022860717232131899340704914805941191793751910707298351, 401615626850556232329629414997379128011198671190282403883, 3927078284404074068174510350563953649944489787382763528, 400083144463316584196418816388881587683915236585270607914,
  478972085685111513059133239372231800242003253534789633, 3831295851486814617343983044943342565509482891107762189, 394911055318576742523748347165425184593288260740186767401, 3927078284404074068174510350563953649944507607473917976,
  394623627636253677161998238578108008928008605508221730858, 383128269901208806307933426041941190415618562447118354, 3256601254607680139049144342970379946981235082668605486, 401040970251916849454661443725264284873736130071607377959,
  393372455084747310125188091344123262107445696991478812760, 2969248110027757063383897408405693854028420031537418301, 397209808859672021845366233038196723689270038951071121440, 392707976056644671609311286181068982477819339563302391851,
  389202271551967080103849754726647600203956344125132862, 305215111213
]

private theorem localCoverage311 :
    indexedCliqueCoverage localPlan311 localIndex311 17902641107463 34977401828351 localTags311 = true := by decide +kernel

theorem localCovered311 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641107463 x) (upper : packedSubset x 34977401828351)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan311 localIndex311 localIndexSound311
    localCoverage311 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows311 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys312 : List Nat := [17902641105431, 17902641105463, 17902641105559, 17902641105687, 17902641367575, 17902641367607, 17902708214295, 17902708214423, 17911231040023, 17911231040055]

private def localRows312 : List LiftReceipt := [liftRows135[8]'(by decide), liftRows135[12]'(by decide), liftRows135[16]'(by decide), liftRows135[15]'(by decide), liftRows135[11]'(by decide), liftRows135[14]'(by decide), liftRows135[10]'(by decide), liftRows135[17]'(by decide), liftRows135[9]'(by decide), liftRows135[13]'(by decide)]

private theorem alignedRows312 :
    localRows312.map (fun row => row.record.core) = localKeys312 := by rfl

private def localPlan312 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch1[24]'(by decide), batch1[33]'(by decide), batch1[34]'(by decide), batch1[50]'(by decide),
  batch1[52]'(by decide), batch1[56]'(by decide), batch2[60]'(by decide), batch3[22]'(by decide), batch3[25]'(by decide), batch3[35]'(by decide),
  batch5[63]'(by decide), batch6[1]'(by decide), batch6[24]'(by decide), batch6[29]'(by decide), batch6[50]'(by decide), batch6[55]'(by decide),
  batch6[63]'(by decide), batch7[22]'(by decide), batch7[51]'(by decide), batch8[63]'(by decide), batch10[1]'(by decide), batch13[52]'(by decide),
  batch13[54]'(by decide), batch14[42]'(by decide), batch14[45]'(by decide), batch14[47]'(by decide), batch15[22]'(by decide), batch15[26]'(by decide),
  batch15[28]'(by decide), batch16[37]'(by decide), batch17[1]'(by decide), batch17[32]'(by decide), batch17[56]'(by decide), batch17[59]'(by decide),
  batch18[16]'(by decide), batch18[50]'(by decide), batch19[10]'(by decide), batch20[41]'(by decide), batch21[25]'(by decide), batch21[61]'(by decide),
  batch27[31]'(by decide), batch27[32]'(by decide), batch28[18]'(by decide), batch31[2]'(by decide), batch31[63]'(by decide), batch32[2]'(by decide),
  batch32[3]'(by decide), batch34[4]'(by decide), batch34[5]'(by decide), batch34[7]'(by decide), batch39[23]'(by decide), batch39[59]'(by decide),
  batch44[0]'(by decide), batch44[1]'(by decide), batch44[4]'(by decide), batch44[5]'(by decide), batch46[59]'(by decide), batch47[36]'(by decide),
  batch47[62]'(by decide), batch53[11]'(by decide), batch53[15]'(by decide), batch53[16]'(by decide), batch53[30]'(by decide), batch54[25]'(by decide),
  batch54[44]'(by decide), batch60[21]'(by decide), batch60[23]'(by decide), batch61[23]'(by decide), batch61[24]'(by decide), batch61[28]'(by decide),
  batch62[36]'(by decide), batch62[37]'(by decide), batch81[41]'(by decide), batch81[42]'(by decide), batch82[17]'(by decide), batch91[63]'(by decide),
  batch92[0]'(by decide), batch92[21]'(by decide), batch92[57]'(by decide), batch92[60]'(by decide), batch98[42]'(by decide)
]
  ears := #[]
  accepted := localKeys312.contains
  exactCore := true

private def localIndex312 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558975071, 2, [0, 1, 4, 5, 6], 30⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩,
  ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559507479, 2, [3, 4, 5, 6, 7], 26⟩,
  ⟨17901567363663, 2, [1, 3, 4, 8, 9], 30⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨17901567623831, 3, [3, 4, 5, 9], 29⟩, ⟨17901567887895, 3, [3, 5, 6, 9], 29⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩,
  ⟨17901575760407, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901584140823, 3, [0, 6, 8, 9], 26⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17902632716831, 2, [0, 1, 2, 4, 9], 30⟩,
  ⟨17902632716887, 3, [0, 2, 3, 9], 31⟩, ⟨17902641105423, 3, [1, 4, 8, 9], 30⟩, ⟨17902649492119, 2, [3, 4, 5, 8, 9], 25⟩, ⟨17902649494039, 3, [4, 6, 8, 9], 30⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩,
  ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903714853399, 3, [0, 4, 9], 26⟩, ⟨17903773567511, 3, [0, 4, 6, 9], 33⟩, ⟨17904780200471, 3, [0, 4, 7, 9], 24⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩,
  ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩, ⟨17905921051159, 3, [0, 6, 9], 24⟩, ⟨17906927684119, 3, [0, 3, 7, 9], 35⟩, ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨17918805951127, 2, [3, 4, 5, 6, 7], 19⟩,
  ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451323177495, 3, [6, 8, 9], 25⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨19002144342583, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩,
  ⟨19002144344599, 2, [0, 3, 7, 8, 9], 17⟩, ⟨20100590617239, 3, [0, 6, 8, 9], 20⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨26697660383799, 3, [0, 1, 8, 9], 17⟩, ⟨26698725739031, 3, [6, 8, 9], 19⟩,
  ⟨17901567363767, 3, [0, 3, 6, 9], 47⟩, ⟨17901567363799, 3, [0, 3, 8, 9], 33⟩, ⟨17901567363919, 3, [1, 4, 8, 9], 42⟩, ⟨17901567363991, 3, [0, 3, 4, 5], 23⟩, ⟨17901592529815, 3, [0, 3, 5, 6], 27⟩, ⟨17901626084247, 2, [0, 3, 4, 5, 6], 24⟩,
  ⟨17901634472727, 3, [0, 6, 8, 9], 26⟩, ⟨17902641105679, 3, [0, 1, 9], 32⟩, ⟨17902641111703, 3, [0, 1, 3, 4], 30⟩, ⟨17902641113623, 3, [0, 1, 3, 4], 16⟩, ⟨17902641365783, 3, [0, 7, 8, 9], 29⟩, ⟨17902666271287, 3, [0, 3, 8, 9], 36⟩,
  ⟨17902674659863, 3, [0, 3, 8, 9], 24⟩, ⟨17910157298327, 3, [0, 3, 6, 9], 24⟩, ⟨17910157306391, 3, [0, 4, 6, 9], 34⟩, ⟨17911222911543, 3, [0, 4, 7, 9], 24⟩, ⟨17911222913559, 3, [0, 4, 7, 9], 32⟩, ⟨17911231038231, 3, [0, 7, 8, 9], 36⟩,
  ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨22299613874967, 3, [0, 3, 8, 9], 17⟩, ⟨22299613882903, 3, [3, 4, 8], 19⟩, ⟨22300679227927, 3, [5, 7, 8, 9], 25⟩, ⟨17902641105719, 3, [0, 3, 6, 9], 40⟩,
  ⟨17902641105495, 3, [0, 3, 8, 9], 39⟩, ⟨17902641375767, 3, [4, 6, 7, 9], 30⟩, ⟨17902674659991, 3, [3, 5, 8, 9], 31⟩, ⟨17902674922007, 3, [0, 5, 8, 9], 28⟩, ⟨17904788851207, 3, [0, 7, 8, 9], 36⟩
]

private theorem localIndexSound312 : checkSeedIndex localPlan312 localIndex312 = true :=
  index_of_summary_map localPlan312 (by decide +kernel)

private def localTags312 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 397395318632321705471095133865976766427400416075953668122, 4501768496800599000376152045404253737818678152903462988, 3256601254607680160353463907069622361501382589345959939,
  399316920076062414869043045191370696815909272145082449959, 2490341791983227038880833957999751766548663587809071143, 399604276052121955389837411022281650768210667644043395103, 1730065808474180180223186108767121281424835501901221939,
  4022860717232131899340382847367440085295850725666455571, 3160818821781017827205490416130255151434364187329630271, 396539277754316426198904634694902055365167514216280031266, 2298771080231360433615452378904901151252343444906381385,
  4501768496800599000376152045404177440928872420400037913, 4118643150060188369397556852811510285244205011590451252, 394911026087005242104968070025868170472437958174027481135, 3927078284404074068174510350563953649944489787382763529,
  400178934203251415949111231637644498088942403125699608618, 478972085685111512799841330435897490344634591324737537, 3831295851486814617343983044943342565509482891107762189, 395964625541497706428784772203731548408400669355639701545,
  399699989886075103811901989636013477517967835061840252958, 2490341791983227017628437837893518433516408450903969853, 399604276052121955389837411022281650768210667644043395103, 3735507572652208823696229861445009798171910971107119153,
  396060362667105983284879982422957194737165688849992056872, 4405930526064280268781551921955477852974380260179906596, 395006764675563310231416346513126673189038104625623662597, 383128269899792572198631393095526850023031951949697083,
  287354698519567211303056950281097634075686529997996078, 1310875427741094510596
]

private theorem localCoverage312 :
    indexedCliqueCoverage localPlan312 localIndex312 17902641105415 34977401826303 localTags312 = true := by decide +kernel

theorem localCovered312 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641105415 x) (upper : packedSubset x 34977401826303)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan312 localIndex312 localIndexSound312
    localCoverage312 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows312 kept (equal rfl ▸ correct) noClique

private def localKeys313 : List Nat := [17902641109527, 17902641109559, 17902641371671, 17902641371703, 17911231044119, 17911231044151]

private def localRows313 : List LiftReceipt := [liftRows135[18]'(by decide), liftRows135[21]'(by decide), liftRows135[20]'(by decide), liftRows135[23]'(by decide), liftRows135[19]'(by decide), liftRows135[22]'(by decide)]

private theorem alignedRows313 :
    localRows313.map (fun row => row.record.core) = localKeys313 := by rfl

private def localPlan313 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide), batch3[22]'(by decide), batch3[31]'(by decide), batch6[1]'(by decide),
  batch6[59]'(by decide), batch17[32]'(by decide), batch17[44]'(by decide), batch21[25]'(by decide), batch21[45]'(by decide), batch27[31]'(by decide),
  batch27[37]'(by decide), batch31[63]'(by decide), batch32[3]'(by decide), batch33[52]'(by decide), batch34[7]'(by decide), batch38[61]'(by decide),
  batch39[59]'(by decide), batch41[5]'(by decide), batch44[1]'(by decide), batch44[11]'(by decide), batch44[13]'(by decide), batch44[15]'(by decide),
  batch44[20]'(by decide), batch48[0]'(by decide), batch53[14]'(by decide), batch54[25]'(by decide), batch54[30]'(by decide), batch55[5]'(by decide),
  batch57[47]'(by decide), batch57[55]'(by decide), batch61[23]'(by decide), batch61[24]'(by decide), batch62[37]'(by decide), batch82[17]'(by decide),
  batch92[2]'(by decide), batch92[3]'(by decide)
]
  ears := #[]
  accepted := localKeys313.contains
  exactCore := true

private def localIndex313 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩,
  ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17904780200471, 3, [0, 4, 7, 9], 24⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩,
  ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨19002144342583, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19002144344599, 2, [0, 3, 7, 8, 9], 17⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩,
  ⟨26698725739031, 3, [6, 8, 9], 19⟩, ⟨17901558979407, 3, [1, 4, 5, 6], 37⟩, ⟨17901567363799, 3, [0, 3, 8, 9], 33⟩, ⟨17901567365719, 3, [0, 3, 8, 9], 36⟩, ⟨17901567367759, 3, [1, 4, 8, 9], 34⟩, ⟨17901567367951, 3, [1, 4, 8, 9], 33⟩,
  ⟨17901567375895, 3, [0, 4, 6, 9], 30⟩, ⟨17901634474551, 3, [0, 6, 8, 9], 30⟩, ⟨17902641109519, 3, [1, 4, 8, 9], 39⟩, ⟨17902666271287, 3, [0, 3, 8, 9], 36⟩, ⟨17902666275351, 3, [0, 3, 8, 9], 36⟩, ⟨17902708216343, 3, [0, 6, 8, 9], 26⟩,
  ⟨17904780202551, 3, [0, 1, 7, 9], 25⟩, ⟨17904780464663, 3, [0, 4, 7, 9], 29⟩, ⟨17911222911543, 3, [0, 4, 7, 9], 24⟩, ⟨17911222913559, 3, [0, 4, 7, 9], 32⟩, ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨22300679227927, 3, [5, 7, 8, 9], 25⟩,
  ⟨17902641109655, 3, [0, 3, 6, 9], 35⟩, ⟨17902641109783, 3, [0, 3, 6, 9], 36⟩
]

private theorem localIndexSound313 : checkSeedIndex localPlan313 localIndex313 = true :=
  index_of_summary_map localPlan313 (by decide +kernel)

private def localTags313 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 394042984636677573593436249744085465088234424246177038362, 4501768496800599000376152045404253018386651932945027107, 392707977518570028202905055097245914787998091038368665601,
  4022860717232131899340382847367440085295850725666455571, 392324890170448475718062855860966370966111152636720775211, 3065036388862362857052744223633632371292707757924683804, 393570020875479565106701840838868084270594044718118731809,
  393857391557163419629924765787202421580430970127565525003, 2394559359067356280348173261215226969042053321577926669, 393947203665373455539788853054888570764258253051040563226, 392612196547243599535995102202294462263990081955054948387,
  395767040657780318894260445107117351018626105679067877378, 4405930526064283331151182622901815860927827964154220549, 34730183630502342212812002170647419752469
]

private theorem localCoverage313 :
    indexedCliqueCoverage localPlan313 localIndex313 17902641109511 34977401830399 localTags313 = true := by decide +kernel

theorem localCovered313 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641109511 x) (upper : packedSubset x 34977401830399)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan313 localIndex313 localIndexSound313
    localCoverage313 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows313 kept (equal rfl ▸ correct) noClique

private def localKeys314 : List Nat := []

private def localRows314 : List LiftReceipt := []

private theorem alignedRows314 :
    localRows314.map (fun row => row.record.core) = localKeys314 := by rfl

private def localPlan314 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[1]'(by decide), batch13[57]'(by decide), batch41[3]'(by decide), batch44[6]'(by decide), batch44[7]'(by decide), batch44[8]'(by decide),
  batch53[12]'(by decide)
]
  ears := #[]
  accepted := localKeys314.contains
  exactCore := true

private def localIndex314 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨17902632717847, 3, [0, 3, 4, 6], 31⟩, ⟨17901558976407, 3, [0, 2, 4, 9], 37⟩, ⟨17901567362711, 2, [0, 3, 4, 8, 9], 31⟩, ⟨17901567364879, 3, [1, 4, 8, 9], 35⟩, ⟨17901567362839, 3, [1, 3, 6, 9], 38⟩,
  ⟨17902641106447, 3, [1, 4, 8, 9], 39⟩
]

private theorem localIndexSound314 : checkSeedIndex localPlan314 localIndex314 = true :=
  index_of_summary_map localPlan314 (by decide +kernel)

private def localTags314 : Array Nat :=
  #[
  293338084994854256102272381943940632140370388756267019, 383128361066631358140628654742992916193909995436113924, 6892969823227244690178020868142
]

private theorem localCoverage314 :
    indexedCliqueCoverage localPlan314 localIndex314 17902641104391 34977401831423 localTags314 = true := by decide +kernel

theorem localCovered314 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641104391 x) (upper : packedSubset x 34977401831423)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan314 localIndex314 localIndexSound314
    localCoverage314 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows314 kept (equal rfl ▸ correct) noClique

private def localKeys315 : List Nat := [17902641234455, 17902641234463, 17902641234487, 17902641234711, 17902641242647, 17902641496599, 17902641758743, 17902641758775, 17902642020887]

private def localRows315 : List LiftReceipt := [liftRows135[24]'(by decide), liftRows135[31]'(by decide), liftRows135[29]'(by decide), liftRows136[0]'(by decide), liftRows135[28]'(by decide), liftRows135[26]'(by decide), liftRows135[25]'(by decide), liftRows135[30]'(by decide), liftRows135[27]'(by decide)]

private theorem alignedRows315 :
    localRows315.map (fun row => row.record.core) = localKeys315 := by rfl

private def localPlan315 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[54]'(by decide), batch3[2]'(by decide), batch3[9]'(by decide), batch3[18]'(by decide),
  batch3[30]'(by decide), batch6[9]'(by decide), batch6[27]'(by decide), batch6[30]'(by decide), batch6[31]'(by decide), batch6[57]'(by decide),
  batch7[25]'(by decide), batch8[19]'(by decide), batch8[21]'(by decide), batch9[15]'(by decide), batch9[16]'(by decide), batch9[17]'(by decide),
  batch9[18]'(by decide), batch9[29]'(by decide), batch14[11]'(by decide), batch14[45]'(by decide), batch14[60]'(by decide), batch15[54]'(by decide),
  batch16[35]'(by decide), batch16[37]'(by decide), batch16[40]'(by decide), batch17[42]'(by decide), batch17[56]'(by decide), batch17[62]'(by decide),
  batch18[16]'(by decide), batch18[17]'(by decide), batch18[20]'(by decide), batch19[24]'(by decide), batch19[55]'(by decide), batch19[58]'(by decide),
  batch20[0]'(by decide), batch20[18]'(by decide), batch21[38]'(by decide), batch27[56]'(by decide), batch27[58]'(by decide), batch28[23]'(by decide),
  batch30[35]'(by decide), batch30[36]'(by decide), batch30[39]'(by decide), batch30[41]'(by decide), batch30[48]'(by decide), batch31[2]'(by decide),
  batch31[6]'(by decide), batch33[40]'(by decide), batch33[41]'(by decide), batch33[43]'(by decide), batch33[55]'(by decide), batch34[5]'(by decide),
  batch34[9]'(by decide), batch34[11]'(by decide), batch39[23]'(by decide), batch39[60]'(by decide), batch42[15]'(by decide), batch44[10]'(by decide),
  batch44[11]'(by decide), batch44[19]'(by decide), batch44[40]'(by decide), batch44[42]'(by decide), batch44[43]'(by decide), batch44[45]'(by decide),
  batch44[54]'(by decide), batch44[55]'(by decide), batch45[16]'(by decide), batch46[13]'(by decide), batch46[20]'(by decide), batch46[40]'(by decide),
  batch46[43]'(by decide), batch46[48]'(by decide), batch46[49]'(by decide), batch47[9]'(by decide), batch47[27]'(by decide), batch52[3]'(by decide),
  batch52[28]'(by decide), batch52[29]'(by decide), batch53[13]'(by decide), batch53[24]'(by decide), batch53[26]'(by decide), batch53[30]'(by decide),
  batch53[57]'(by decide), batch54[2]'(by decide), batch54[18]'(by decide), batch54[32]'(by decide), batch54[46]'(by decide), batch57[61]'(by decide),
  batch57[62]'(by decide), batch57[63]'(by decide), batch58[51]'(by decide), batch59[25]'(by decide), batch59[27]'(by decide), batch62[32]'(by decide),
  batch62[38]'(by decide), batch62[39]'(by decide), batch62[41]'(by decide), batch62[42]'(by decide), batch62[43]'(by decide), batch62[44]'(by decide),
  batch63[50]'(by decide), batch81[48]'(by decide), batch81[51]'(by decide), batch82[15]'(by decide), batch82[18]'(by decide), batch82[19]'(by decide),
  batch82[21]'(by decide), batch82[22]'(by decide), batch82[23]'(by decide), batch82[24]'(by decide), batch82[25]'(by decide), batch82[26]'(by decide),
  batch85[24]'(by decide), batch85[56]'(by decide), batch85[59]'(by decide), batch90[19]'(by decide), batch92[6]'(by decide), batch92[7]'(by decide),
  batch92[10]'(by decide), batch92[11]'(by decide), batch92[12]'(by decide), batch92[13]'(by decide), batch92[15]'(by decide), batch92[16]'(by decide),
  batch92[22]'(by decide), batch92[26]'(by decide), batch92[58]'(by decide), batch93[50]'(by decide), batch98[38]'(by decide)
]
  ears := #[]
  accepted := localKeys315.contains
  exactCore := true

private def localIndex315 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩, ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩,
  ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901567370007, 3, [0, 4, 6, 9], 33⟩, ⟨17901567885855, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901567889943, 3, [0, 3, 5, 9], 33⟩, ⟨17901567894039, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩,
  ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901626212895, 2, [0, 1, 6, 8, 9], 23⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩,
  ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626737175, 3, [0, 8, 9], 30⟩, ⟨17902632845967, 3, [1, 3, 5, 9], 35⟩, ⟨17902649492119, 2, [3, 4, 5, 8, 9], 25⟩, ⟨17902699954711, 2, [0, 6, 7, 8, 9], 23⟩, ⟨17903706587799, 3, [3, 4, 5, 9], 29⟩,
  ⟨17903714845463, 3, [0, 7, 8, 9], 33⟩, ⟨17903714853399, 3, [0, 4, 9], 26⟩, ⟨17903715369495, 3, [0, 4, 5, 9], 33⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩,
  ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩, ⟨17905862332951, 3, [0, 5, 9], 25⟩, ⟨17905862853143, 3, [0, 3, 5, 9], 33⟩, ⟨17908009812503, 3, [0, 7, 9], 23⟩, ⟨17910149038623, 3, [0, 1, 9], 24⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩,
  ⟨17910149177879, 3, [0, 4, 9], 24⟩, ⟨17910157427223, 3, [0, 7, 8, 9], 28⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451314918039, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨18451323306519, 3, [0, 4, 5], 22⟩,
  ⟨19001070731807, 3, [1, 5, 9], 19⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070735895, 3, [0, 5, 9], 19⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩,
  ⟨19001079120407, 2, [0, 3, 5, 7, 8], 17⟩, ⟨20100582359583, 3, [1, 4, 8], 21⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨20100582621719, 3, [4, 7, 8], 18⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩,
  ⟨20100590625303, 3, [0, 6, 8, 9], 20⟩, ⟨20100590748183, 3, [6, 8, 9], 21⟩, ⟨26697660383799, 3, [0, 1, 8, 9], 17⟩, ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨17901559374391, 2, [0, 1, 4, 5, 9], 28⟩, ⟨17901567365815, 3, [0, 3, 4, 9], 33⟩,
  ⟨17901567365719, 3, [0, 3, 8, 9], 36⟩, ⟨17901567373975, 2, [0, 3, 4, 6, 9], 29⟩, ⟨17901567492767, 3, [0, 1, 9], 37⟩, ⟨17901567492791, 3, [0, 3, 5, 9], 45⟩, ⟨17901567492823, 3, [0, 3, 8, 9], 41⟩, ⟨17901567493015, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901567500855, 3, [0, 1, 4, 9], 22⟩, ⟨17901567500951, 2, [3, 4, 5, 6, 9], 29⟩, ⟨17901567762967, 3, [0, 4, 5, 9], 21⟩, ⟨17901576151575, 2, [0, 1, 4, 5, 9], 26⟩, ⟨17901576667671, 2, [0, 1, 4, 5, 9], 26⟩, ⟨17901584151063, 3, [0, 4, 8, 9], 34⟩,
  ⟨17901584278039, 2, [0, 1, 4, 6, 9], 26⟩, ⟨17901584663095, 2, [0, 1, 5, 6, 9], 26⟩, ⟨17901584794135, 2, [0, 4, 5, 8, 9], 26⟩, ⟨17901593182775, 3, [0, 3, 5, 9], 33⟩, ⟨17901601571351, 3, [0, 5, 8, 9], 29⟩, ⟨17902632850063, 3, [0, 1, 5, 9], 39⟩,
  ⟨17902633108023, 3, [0, 1, 5, 9], 16⟩, ⟨17902633112087, 3, [0, 4, 7, 9], 29⟩, ⟨17902641107487, 3, [0, 1, 9], 33⟩, ⟨17902641234583, 3, [0, 7, 8, 9], 17⟩, ⟨17902641238551, 3, [0, 6, 7, 9], 15⟩, ⟨17902641365783, 3, [0, 7, 8, 9], 29⟩,
  ⟨17902649623319, 3, [0, 8, 9], 32⟩, ⟨17902649885207, 2, [0, 1, 4, 5, 9], 26⟩, ⟨17902658011671, 3, [0, 1, 6, 9], 28⟩, ⟨17902666400311, 3, [0, 1, 3, 9], 29⟩, ⟨17902674788887, 3, [0, 7, 8, 9], 25⟩, ⟨17904788587039, 2, [0, 1, 7, 8, 9], 23⟩,
  ⟨17904788591127, 3, [0, 7, 8, 9], 29⟩, ⟨17904788718103, 3, [0, 7, 8, 9], 21⟩, ⟨17905862459935, 3, [1, 5, 9], 30⟩, ⟨17906936070711, 3, [0, 3, 7, 9], 25⟩, ⟨17906936201751, 3, [0, 3, 7, 9], 29⟩, ⟨17918739243543, 2, [0, 4, 5, 7, 9], 20⟩,
  ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩, ⟨17918747238935, 2, [4, 5, 6, 7, 9], 20⟩, ⟨17918747230751, 2, [0, 1, 7, 8, 9], 20⟩, ⟨17918747230871, 3, [0, 7, 8, 9], 29⟩, ⟨17918747492887, 3, [0, 5, 7, 9], 23⟩, ⟨17918747755063, 3, [0, 5, 7, 9], 23⟩,
  ⟨17920894714391, 3, [0, 7, 8, 9], 31⟩, ⟨22299614396983, 3, [0, 5, 8, 9], 19⟩, ⟨22299614659095, 3, [0, 5, 8, 9], 19⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨22300679229975, 3, [0, 7, 9], 19⟩, ⟨22300679234071, 2, [4, 5, 7, 8, 9], 16⟩,
  ⟨22300679225887, 2, [0, 1, 2, 7, 9], 16⟩, ⟨22300679225911, 3, [0, 1, 7, 9], 19⟩, ⟨22300679226007, 3, [5, 7, 8, 9], 25⟩, ⟨22300679488023, 3, [5, 7, 8, 9], 19⟩, ⟨22300679750167, 3, [5, 7, 8, 9], 19⟩, ⟨22300687614487, 3, [0, 7, 8, 9], 19⟩,
  ⟨26697652126487, 3, [0, 5, 8], 23⟩, ⟨26697660523031, 2, [4, 5, 6, 8, 9], 15⟩, ⟨26697660776983, 3, [4, 5, 8, 9], 21⟩, ⟨17901601047071, 3, [1, 8, 9], 26⟩, ⟨17902641234719, 3, [0, 1, 9], 39⟩, ⟨17902641234743, 3, [0, 7, 8, 9], 33⟩,
  ⟨17902641238583, 3, [0, 7, 8, 9], 33⟩, ⟨17902641238679, 3, [3, 4, 5, 9], 23⟩, ⟨17902641238799, 3, [1, 5, 6, 9], 34⟩, ⟨17902641238807, 3, [0, 5, 6, 9], 34⟩, ⟨17902641242655, 2, [0, 1, 7, 8, 9], 30⟩, ⟨17902641246743, 3, [0, 4, 6, 9], 24⟩,
  ⟨17902641496607, 2, [0, 1, 7, 8, 9], 29⟩, ⟨17902641758999, 3, [0, 5, 7, 9], 29⟩, ⟨17902674788887, 3, [0, 5, 8, 9], 32⟩, ⟨17904788980247, 3, [0, 4, 5, 9], 28⟩, ⟨17902642020919, 2, [0, 4, 5, 7, 9], 29⟩
]

private theorem localIndexSound315 : checkSeedIndex localPlan315 localIndex315 = true :=
  index_of_summary_map localPlan315 (by decide +kernel)

private def localTags315 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 395868873708011355717552338600721472044707734027410408372, 3735507572652208823695905100241729136424771298071547937,
  392511151247354042336494000133721755820410168360085028904, 3160818821779622307883271846162134474189332115336335392, 396251931917423135212459922141259195672419056359263633442, 3065036388862362857053073976330834073297254406399791204,
  396730849928618081812273031360378575992642494953632694305, 2394559359065967588341079792443010810995801673651458089, 403333738853177024797233728596184214513923030174415126554, 393282759804878377116940078938173227120764281449543503979,
  395102545647716262649363601644614160163855257543124713491, 2969248110027757063383897408405769505285279318754267161, 397114052733851136926671384565358914105559905183775916064, 401232529272837568456584061500475716002855621403047694379,
  3831295851486814617343983044943342565509500771329576976, 395389838870706742864488554135186790074393200595722436649, 3256601254607680139049144342970379948149655569737715738, 401903001916657186259094557158523154316274336698542325799,
  2490341791983227017628771631190741567213709634853146661, 397880155815980175344069587858306573589667324285058809887, 3160818821779622307883271846162057882137265992555626500, 396251926071349682615457899748022189882821670337136492578,
  287435082626087439087924403904465130655698023836946530, 3160818821779622307883271846162057882137265992555692036, 396251928994442159254148030237683215522620959825636818978, 389284206119201581899725452335807197325653941902708774,
  2394559359065967566777140790297240270102682377674686509, 396060371436294225460741437963704060631933136025837043738, 3065036388862362857053068905589406986242034900612223075, 401807218022438996864723007748028517056892598548412104737,
  398263294223352739299060763464835047843338582500801646594, 383128269899805481629773308890633895799700053601550339, 4405930526062884749282794308193413943603660721364140078, 3735507572652208823695905100241729135252973076922302469,
  395677319164412662034386467016421224786184773273687490600, 2490341791983227017628767590462574958998695188264259615, 399981401933661309554701696777813857399100194974661935135, 1724076483106929646393377957452297119263618538993352707,
  393378454547965005655983075852229137835700508195252862995, 4310154032259199359089172806638052931273140590136725510, 5630244462622701134890674618376
]

private theorem localCoverage315 :
    indexedCliqueCoverage localPlan315 localIndex315 17902641234439 34977401959423 localTags315 = true := by decide +kernel

theorem localCovered315 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641234439 x) (upper : packedSubset x 34977401959423)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan315 localIndex315 localIndexSound315
    localCoverage315 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows315 kept (equal rfl ▸ correct) noClique

private def localKeys316 : List Nat := []

private def localRows316 : List LiftReceipt := []

private theorem alignedRows316 :
    localRows316.map (fun row => row.record.core) = localKeys316 := by rfl

private def localPlan316 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch3[31]'(by decide), batch3[51]'(by decide), batch6[1]'(by decide), batch6[23]'(by decide), batch7[17]'(by decide), batch9[20]'(by decide),
  batch14[12]'(by decide), batch44[0]'(by decide), batch44[1]'(by decide), batch44[11]'(by decide), batch44[45]'(by decide), batch44[47]'(by decide),
  batch44[56]'(by decide), batch52[1]'(by decide), batch52[9]'(by decide), batch53[25]'(by decide), batch89[32]'(by decide), batch91[43]'(by decide),
  batch92[8]'(by decide), batch92[9]'(by decide), batch92[14]'(by decide), batch92[23]'(by decide), batch92[58]'(by decide), batch98[37]'(by decide)
]
  ears := #[]
  accepted := localKeys316.contains
  exactCore := true

private def localIndex316 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩,
  ⟨17902632847887, 3, [1, 4, 7, 9], 42⟩, ⟨17901567363767, 3, [0, 3, 6, 9], 47⟩, ⟨17901567363799, 3, [0, 3, 8, 9], 33⟩, ⟨17901567365719, 3, [0, 3, 8, 9], 36⟩, ⟨17901567493015, 3, [0, 3, 5, 9], 35⟩, ⟨17901567494743, 3, [3, 5, 6, 9], 33⟩,
  ⟨17901567502871, 3, [4, 5, 6, 9], 30⟩, ⟨17902632847927, 3, [0, 3, 4, 9], 36⟩, ⟨17902632856087, 3, [0, 3, 4, 9], 39⟩, ⟨17902641236503, 3, [0, 7, 8, 9], 24⟩, ⟨17901567498903, 3, [0, 3, 6, 9], 35⟩, ⟨17902632852247, 3, [0, 4, 5, 9], 36⟩,
  ⟨17902641236631, 3, [3, 5, 6, 9], 31⟩, ⟨17902641236759, 3, [0, 7, 8, 9], 36⟩, ⟨17902641240599, 3, [0, 7, 8, 9], 28⟩, ⟨17902641498647, 3, [0, 7, 8, 9], 28⟩, ⟨17902674788887, 3, [0, 5, 8, 9], 32⟩, ⟨17902633112087, 3, [0, 4, 5, 9], 36⟩
]

private theorem localIndexSound316 : checkSeedIndex localPlan316 localIndex316 = true :=
  index_of_summary_map localPlan316 (by decide +kernel)

private def localTags316 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 393570015028714791807324531404908146676230942934542450713, 394042923253675695000182024252068276753389117832842907651, 4405930526062884749283118831625012199452301025303728135,
  393085173461265013392133336462694115133489592766455549963, 1819864762097626364784643439009141756063592405929496582, 772242941872256447515745803138774942126429402954731540, 393180954432569131445780408707723840458596990909101113347,
  392899543754739335058377899089523308219047055965060009990, 102
]

private theorem localCoverage316 :
    indexedCliqueCoverage localPlan316 localIndex316 17902641236487 34977401961471 localTags316 = true := by decide +kernel

theorem localCovered316 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641236487 x) (upper : packedSubset x 34977401961471)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan316 localIndex316 localIndexSound316
    localCoverage316 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows316 kept (equal rfl ▸ correct) noClique

private def localKeys317 : List Nat := []

private def localRows317 : List LiftReceipt := []

private theorem alignedRows317 :
    localRows317.map (fun row => row.record.core) = localKeys317 := by rfl

private def localPlan317 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[23]'(by decide), batch14[12]'(by decide), batch41[3]'(by decide), batch44[6]'(by decide), batch44[8]'(by decide), batch44[49]'(by decide)
]
  ears := #[]
  accepted := localKeys317.contains
  exactCore := true

private def localIndex317 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨17902632847887, 3, [1, 4, 7, 9], 42⟩, ⟨17901558976407, 3, [0, 2, 4, 9], 37⟩, ⟨17901567362711, 2, [0, 3, 4, 8, 9], 31⟩, ⟨17901567362839, 3, [1, 3, 6, 9], 38⟩, ⟨17901567493655, 3, [0, 4, 8, 9], 33⟩
]

private theorem localIndexSound317 : checkSeedIndex localPlan317 localIndex317 = true :=
  index_of_summary_map localPlan317 (by decide +kernel)

private def localTags317 : Array Nat :=
  #[
  293329316074233251478885652401087207532845899184930827, 383128361088932103339159277884528634465713927716995076, 6892969823227244690165135966254
]

private theorem localCoverage317 :
    indexedCliqueCoverage localPlan317 localIndex317 17902641235463 34977401962495 localTags317 = true := by decide +kernel

theorem localCovered317 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641235463 x) (upper : packedSubset x 34977401962495)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan317 localIndex317 localIndexSound317
    localCoverage317 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows317 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys318 : List Nat := [17902641168919, 17902641169047, 17902641169175, 17902641173015, 17902641173271]

private def localRows318 : List LiftReceipt := [liftRows136[1]'(by decide), liftRows136[3]'(by decide), liftRows136[2]'(by decide), liftRows136[4]'(by decide), liftRows136[5]'(by decide)]

private theorem alignedRows318 :
    localRows318.map (fun row => row.record.core) = localKeys318 := by rfl

private def localPlan318 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[50]'(by decide), batch1[56]'(by decide), batch2[2]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch2[18]'(by decide),
  batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide), batch2[26]'(by decide), batch2[34]'(by decide), batch2[60]'(by decide),
  batch3[2]'(by decide), batch3[25]'(by decide), batch3[30]'(by decide), batch6[11]'(by decide), batch6[13]'(by decide), batch6[14]'(by decide),
  batch6[19]'(by decide), batch6[24]'(by decide), batch6[29]'(by decide), batch6[30]'(by decide), batch6[50]'(by decide), batch6[55]'(by decide),
  batch6[57]'(by decide), batch7[7]'(by decide), batch7[11]'(by decide), batch7[53]'(by decide), batch8[14]'(by decide), batch8[16]'(by decide),
  batch9[8]'(by decide), batch9[28]'(by decide), batch9[50]'(by decide), batch14[3]'(by decide), batch14[4]'(by decide), batch14[43]'(by decide),
  batch14[59]'(by decide), batch15[22]'(by decide), batch15[42]'(by decide), batch15[44]'(by decide), batch16[9]'(by decide), batch16[39]'(by decide),
  batch17[42]'(by decide), batch17[43]'(by decide), batch17[53]'(by decide), batch18[16]'(by decide), batch20[61]'(by decide), batch27[30]'(by decide),
  batch27[45]'(by decide), batch27[47]'(by decide), batch28[19]'(by decide), batch29[11]'(by decide), batch30[33]'(by decide), batch31[2]'(by decide),
  batch31[5]'(by decide), batch33[37]'(by decide), batch34[4]'(by decide), batch34[5]'(by decide), batch34[10]'(by decide), batch37[46]'(by decide),
  batch39[2]'(by decide), batch41[10]'(by decide), batch44[19]'(by decide), batch44[27]'(by decide), batch44[31]'(by decide), batch44[33]'(by decide),
  batch45[2]'(by decide), batch45[10]'(by decide), batch47[26]'(by decide), batch51[43]'(by decide), batch51[45]'(by decide), batch51[47]'(by decide),
  batch51[49]'(by decide), batch52[23]'(by decide), batch53[18]'(by decide), batch53[19]'(by decide), batch53[20]'(by decide), batch53[21]'(by decide),
  batch53[32]'(by decide), batch53[33]'(by decide), batch54[31]'(by decide), batch54[45]'(by decide), batch59[26]'(by decide), batch62[6]'(by decide),
  batch62[14]'(by decide), batch62[15]'(by decide), batch62[36]'(by decide), batch62[38]'(by decide), batch62[40]'(by decide), batch82[15]'(by decide),
  batch82[18]'(by decide), batch82[20]'(by decide), batch85[52]'(by decide), batch89[46]'(by decide), batch92[4]'(by decide), batch92[5]'(by decide),
  batch92[24]'(by decide), batch92[25]'(by decide), batch98[36]'(by decide)
]
  ears := #[]
  accepted := localKeys318.contains
  exactCore := true

private def localIndex318 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩,
  ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901567427103, 3, [5, 8, 9], 32⟩, ⟨17901567427151, 3, [1, 3, 5, 9], 33⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩,
  ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17901567623831, 3, [3, 4, 5, 9], 29⟩, ⟨17901567887895, 3, [3, 5, 6, 9], 29⟩, ⟨17901567889943, 3, [0, 3, 5, 9], 33⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩,
  ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩,
  ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626671639, 2, [3, 5, 6, 7, 8], 23⟩, ⟨17901634535959, 3, [3, 6, 8, 9], 25⟩, ⟨17902632780431, 3, [1, 5, 7, 9], 39⟩, ⟨17902632780559, 3, [1, 5, 7, 9], 35⟩, ⟨17902641168911, 3, [0, 1, 7, 9], 31⟩,
  ⟨17902699889175, 2, [3, 6, 7, 8, 9], 23⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903707046423, 3, [0, 5, 7, 9], 25⟩, ⟨17903714910743, 3, [0, 7, 9], 31⟩,
  ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩, ⟨17911222714903, 3, [0, 3, 7, 9], 35⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩,
  ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451323179543, 3, [4, 8, 9], 20⟩, ⟨18452388594199, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070670359, 3, [0, 3, 8], 19⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩,
  ⟨19001079054871, 3, [0, 3, 8, 9], 36⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨20100590617239, 3, [0, 6, 8, 9], 20⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨20100590682647, 2, [0, 3, 4, 6, 8], 16⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩,
  ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901567373975, 2, [0, 3, 4, 6, 9], 29⟩, ⟨17901567431247, 3, [1, 5, 8, 9], 43⟩, ⟨17901567435415, 3, [3, 4, 6, 9], 34⟩, ⟨17901567439383, 3, [0, 4, 6, 9], 32⟩,
  ⟨17901567628055, 3, [0, 4, 5, 9], 32⟩, ⟨17901567693335, 3, [0, 4, 5, 9], 29⟩, ⟨17901601505815, 3, [0, 5, 8, 9], 27⟩, ⟨17902632782391, 3, [0, 4, 5, 9], 45⟩, ⟨17902632784439, 3, [0, 3, 7, 9], 37⟩, ⟨17902632784535, 3, [0, 3, 9], 17⟩,
  ⟨17902632786455, 3, [0, 3, 4, 9], 41⟩, ⟨17902633042711, 3, [0, 5, 7, 9], 29⟩, ⟨17902641168951, 3, [0, 7, 8, 9], 31⟩, ⟨17902641170967, 3, [3, 6, 7, 9], 25⟩, ⟨17902641173007, 3, [1, 6, 7, 9], 37⟩, ⟨17902641177111, 3, [0, 3, 4, 9], 31⟩,
  ⟨17902641431063, 3, [4, 5, 7, 9], 29⟩, ⟨17902641693207, 3, [0, 3, 5, 9], 23⟩, ⟨17902666334999, 3, [0, 3, 5, 9], 35⟩, ⟨17902674723351, 3, [0, 5, 8, 9], 27⟩, ⟨17906936136215, 3, [0, 5, 9], 17⟩, ⟨17918738846615, 3, [0, 5, 6, 7], 25⟩,
  ⟨17918738911895, 3, [0, 3, 7, 9], 25⟩, ⟨17918738912023, 3, [0, 3, 7, 9], 23⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩, ⟨17918747296279, 3, [0, 7, 8, 9], 29⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩,
  ⟨22300679229975, 3, [0, 7, 9], 19⟩, ⟨22300679291415, 3, [5, 7, 8, 9], 29⟩, ⟨26697660449431, 3, [3, 8, 9], 23⟩, ⟨17901567951767, 3, [0, 3, 5, 9], 37⟩, ⟨17902641169303, 3, [0, 3, 9], 17⟩, ⟨17902641171095, 3, [3, 6, 7, 9], 31⟩,
  ⟨17902641693335, 3, [3, 5, 7, 9], 31⟩, ⟨17902641693463, 3, [0, 3, 5, 9], 31⟩, ⟨17902641433351, 3, [0, 7, 8, 9], 39⟩
]

private theorem localIndexSound318 : checkSeedIndex localPlan318 localIndex318 = true :=
  index_of_summary_map localPlan318 (by decide +kernel)

private def localTags318 : Array Nat :=
  #[
  1819864762097626364784643439009141756063592405925625867, 4118643150060188369397556847851211903877053527262560280, 3831295851486814638684652173062465255177549228392316975, 2304769175701166001623197101328563156750231351231381545,
  395677287012201779556040620663695044586719402622468096025, 3065036388862362857052744223633632370134420816694345731, 397497100621719790746127182697015750633052000699304509473, 397784446458477914430796828050307337271350839907202764849,
  399412651356868397955062791868831381733982358850461831222, 2490341791983227017628437837893518433516408450903969826, 401041047620247582099762171303943541562891002152459698207, 394144823623256875738482618237097313764931584024439492664,
  2394559359065967566777140790297240270102700077227315264, 397688709332490525246619344949353853055137021075526713370, 392324860942311288699137020830209323634516955122839261237, 293351238844087141682236081340764452977214636838424578,
  574789685853112966382588646268501913462482363401240580, 2490341791983227017628437837893518433516408450903965703, 400940531383638511920659794675888646481931145735883980831, 398742200633209424055967568361644500053039270060325343287,
  2394559359065967566777140790297240270102700261915365441, 398065785431450531846626910690355026695233614441908994074, 394336281799293447529407500025789030806687611577152507993, 1819864762097626364784643439009141757224131602235920450,
  399119368808243041611261503095843403981607062270086021144, 393665813538662981781273411096008459681983855321800970330, 2298771080231360411963252728277938891666149568470192140, 399119370269766980027650511536608792222754196382677598233,
  394432068616626415992163044202110076775919057915327615036, 398359059119074064116279510368795733898229319567353253902, 6806483594397495800092283731955599805420903865424019459, 2298771080231360411963252728277938890506173618462261260,
  4405930526064281970271272168025626642929776654488895513, 393570031105834927693410556298200283405816203740418211845, 392995314587968580984119936638579274253745024762671861858, 392803758398930305012021747784321364682077759804736274435,
  6806461671806033600952918807258501611209758762565107715, 399215155624728568846886300696588631523938506728815394822, 383128269899792551393095028813545200857280831767973906, 4405930526062884770607881866262984638899464898848620590,
  438356283398
]

private theorem localCoverage318 :
    indexedCliqueCoverage localPlan318 localIndex318 17902641168903 34977401895935 localTags318 = true := by decide +kernel

theorem localCovered318 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641168903 x) (upper : packedSubset x 34977401895935)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan318 localIndex318 localIndexSound318
    localCoverage318 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows318 kept (equal rfl ▸ correct) noClique

private def localKeys319 : List Nat := []

private def localRows319 : List LiftReceipt := []

private theorem alignedRows319 :
    localRows319.map (fun row => row.record.core) = localKeys319 := by rfl

private def localPlan319 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[8]'(by decide), batch2[10]'(by decide), batch2[11]'(by decide), batch2[15]'(by decide), batch2[26]'(by decide),
  batch6[18]'(by decide), batch6[19]'(by decide), batch14[3]'(by decide), batch14[4]'(by decide), batch14[5]'(by decide), batch44[27]'(by decide),
  batch51[48]'(by decide)
]
  ears := #[]
  accepted := localKeys319.contains
  exactCore := true

private def localIndex319 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039519, 3, [1, 5, 9], 33⟩, ⟨17901559039567, 2, [1, 2, 3, 5, 9], 30⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17902632780431, 3, [1, 5, 7, 9], 39⟩, ⟨17902632780559, 3, [1, 5, 7, 9], 35⟩, ⟨17902632781327, 3, [1, 3, 7, 9], 33⟩, ⟨17901567431247, 3, [1, 5, 8, 9], 43⟩,
  ⟨17902632785423, 3, [1, 4, 7, 9], 43⟩
]

private theorem localIndexSound319 : checkSeedIndex localPlan319 localIndex319 = true :=
  index_of_summary_map localPlan319 (by decide +kernel)

private def localTags319 : Array Nat :=
  #[
  392420640358785145300068458124151327077186892325515427851, 293341008109632643900761905021360251979224270573404163, 392510426341693103392429977189064797424445663205049368580, 393091096928337747180255183245811727180739427643875856385,
  4405930526064279928249628960639158812753796201527509063, 392893611518656777306106191011949531923779621712883683334, 383128269899824558730733322055464693154919305905115144, 392893611518656777284838218640017025159673232748513132590,
  392995320341538541119316541167666913264653550600444907527, 392995315957033629126607786551660654978251377292687441923, 6892969898085283075059085475843
]

private theorem localCoverage319 :
    indexedCliqueCoverage localPlan319 localIndex319 17902641169927 34977401896959 localTags319 = true := by decide +kernel

theorem localCovered319 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641169927 x) (upper : packedSubset x 34977401896959)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan319 localIndex319 localIndexSound319
    localCoverage319 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows319 kept (equal rfl ▸ correct) noClique

private def localKeys320 : List Nat := []

private def localRows320 : List LiftReceipt := []

private theorem alignedRows320 :
    localRows320.map (fun row => row.record.core) = localKeys320 := by rfl

private def localPlan320 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide),
  batch6[19]'(by decide), batch7[53]'(by decide), batch8[23]'(by decide), batch9[23]'(by decide), batch14[3]'(by decide), batch14[4]'(by decide),
  batch15[59]'(by decide), batch19[61]'(by decide), batch41[10]'(by decide), batch41[61]'(by decide), batch44[27]'(by decide), batch44[45]'(by decide),
  batch44[61]'(by decide), batch51[48]'(by decide), batch52[13]'(by decide), batch53[18]'(by decide), batch53[27]'(by decide), batch53[28]'(by decide),
  batch53[32]'(by decide), batch59[27]'(by decide), batch89[34]'(by decide), batch91[47]'(by decide), batch92[13]'(by decide), batch92[17]'(by decide),
  batch92[18]'(by decide), batch92[19]'(by decide), batch92[20]'(by decide), batch92[27]'(by decide)
]
  ears := #[]
  accepted := localKeys320.contains
  exactCore := true

private def localIndex320 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩,
  ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩, ⟨17901592723991, 3, [0, 3, 5, 9], 37⟩, ⟨17901626278423, 3, [4, 5, 6, 9], 35⟩, ⟨17902632780431, 3, [1, 5, 7, 9], 39⟩, ⟨17902632780559, 3, [1, 5, 7, 9], 35⟩,
  ⟨17903706653207, 3, [0, 5, 7, 9], 25⟩, ⟨17910149104151, 3, [0, 3, 7, 9], 37⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901559173783, 3, [0, 3, 5, 9], 33⟩, ⟨17901567431247, 3, [1, 5, 8, 9], 43⟩, ⟨17901567493015, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901567566359, 3, [4, 5, 6, 9], 31⟩, ⟨17902632785423, 3, [1, 4, 7, 9], 43⟩, ⟨17902632915471, 3, [1, 5, 7, 9], 43⟩, ⟨17902641168951, 3, [0, 7, 8, 9], 31⟩, ⟨17902641299983, 3, [1, 5, 7, 9], 35⟩, ⟨17902641299991, 3, [0, 3, 7, 9], 21⟩,
  ⟨17902641431063, 3, [4, 5, 7, 9], 29⟩, ⟨17906936201751, 3, [0, 3, 7, 9], 29⟩, ⟨17901567560343, 3, [0, 3, 5, 9], 33⟩, ⟨17902632913687, 3, [0, 3, 7, 9], 35⟩, ⟨17902641238807, 3, [0, 5, 6, 9], 34⟩, ⟨17902641300119, 3, [0, 3, 7, 9], 33⟩,
  ⟨17902641300247, 3, [0, 7, 8, 9], 35⟩, ⟨17902641302039, 3, [0, 3, 7, 9], 33⟩, ⟨17902641304087, 3, [0, 6, 7, 9], 37⟩, ⟨17902641824279, 2, [0, 3, 5, 7, 9], 28⟩
]

private theorem localIndexSound320 : checkSeedIndex localPlan320 localIndex320 = true :=
  index_of_summary_map localPlan320 (by decide +kernel)

private def localTags320 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 393186891144033534776528839367832068591397645350208012307, 393378479302794309275576490440655334561760497054096232456, 676467816574687717480021928689674258023612435713425416,
  772250249001330433655316228179800736314554848538460168, 4405930526062884749282794308193412985514350099145424899, 393755640260393839767665113683233739711577927796101746720, 392606268604744423123896028577383013698246646328916643850,
  393282658870945983287549976624207933680330999292498219024, 383128361200445357238086179869184199166713586411896903, 4405930526064277886659273372179074585076779125663531054, 4405930526064277886534658247574238721992029625869799438,
  1149387735512563244827631759532612456299300420338454528, 392797830547352659252531486399543962672338539872543768582, 393282661793949257949356137708580254303909488695423012875, 393378435457745189348488944330086099514364154216725348359,
  383128269899792550894314210858277960097652248978587656, 4405930526062884770571535867481403359764089022382932014, 4405930526062884749283119148531617627411578253606522885, 574703368098128778452797357660016565055839122586865667,
  392899537908732785734766550634880026950947453540701306887, 676461970300529451485981636247078627619437188183425032, 9488311330167886661053823926653677786723713112080580616, 150
]

private theorem localCoverage320 :
    indexedCliqueCoverage localPlan320 localIndex320 17902641299975 34977402028031 localTags320 = true := by decide +kernel

theorem localCovered320 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641299975 x) (upper : packedSubset x 34977402028031)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan320 localIndex320 localIndexSound320
    localCoverage320 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows320 kept (equal rfl ▸ correct) noClique

private def localKeys321 : List Nat := []

private def localRows321 : List LiftReceipt := []

private theorem alignedRows321 :
    localRows321.map (fun row => row.record.core) = localKeys321 := by rfl

private def localPlan321 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[19]'(by decide), batch14[3]'(by decide),
  batch14[4]'(by decide), batch41[10]'(by decide), batch41[25]'(by decide), batch41[27]'(by decide), batch41[28]'(by decide), batch41[30]'(by decide),
  batch44[35]'(by decide), batch44[37]'(by decide), batch51[49]'(by decide), batch51[56]'(by decide), batch51[57]'(by decide), batch51[58]'(by decide),
  batch53[22]'(by decide), batch53[23]'(by decide)
]
  ears := #[]
  accepted := localKeys321.contains
  exactCore := true

private def localIndex321 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17902632780431, 3, [1, 5, 7, 9], 39⟩,
  ⟨17902632780559, 3, [1, 5, 7, 9], 35⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901559006103, 3, [0, 3, 5, 9], 35⟩, ⟨17901559007895, 2, [0, 2, 3, 5, 9], 31⟩, ⟨17901559008023, 3, [3, 5, 6, 7], 39⟩, ⟨17901559009943, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901567394455, 3, [0, 3, 5, 9], 33⟩, ⟨17901567460119, 3, [0, 5, 8, 9], 46⟩, ⟨17902632786455, 3, [0, 3, 4, 9], 41⟩, ⟨17902632749591, 3, [0, 3, 7, 9], 33⟩, ⟨17902632817167, 3, [1, 5, 7, 9], 43⟩, ⟨17902632751639, 3, [0, 3, 7, 9], 33⟩,
  ⟨17902641201679, 3, [1, 5, 7, 9], 35⟩, ⟨17902641136151, 2, [0, 1, 3, 7, 9], 31⟩
]

private theorem localIndexSound321 : checkSeedIndex localPlan321 localIndex321 = true :=
  index_of_summary_map localPlan321 (by decide +kernel)

private def localTags321 : Array Nat :=
  #[
  4405930526062884749282794308122010821588872357925945360, 393468297346481485606722923219484110281033506805351845907, 4405930526062884749480101672917869964675214243872837637, 293352700368039488307944389056839287332940985846272003,
  383128361178137806392217137958379214554574241424867332, 6806442672195545318420859666789458365486214201936969774, 4405930526064277206037424264858264554413711214344798220, 392989392489960895359732818751396774480034683703334801418,
  392318925690832068984201041293193214098086784588759633924, 287354606081560066618429502066126687271141755794755588, 383128269901185347910536746318874685503903915517542404, 293335161991579594296435974574275199601370232747786286,
  1053739848946755793290696294608908042387432859725856772, 511110742061
]

private theorem localCoverage321 :
    indexedCliqueCoverage localPlan321 localIndex321 17902641136135 34977402060799 localTags321 = true := by decide +kernel

theorem localCovered321 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641136135 x) (upper : packedSubset x 34977402060799)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan321 localIndex321 localIndexSound321
    localCoverage321 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows321 kept (equal rfl ▸ correct) noClique

private def localKeys322 : List Nat := [17902636909071, 17902636909079, 17902636909111, 17902636917271, 17902637171223, 17902637433367, 17902653686295, 17902670463511, 17902670725655, 17902704017943, 17904784392727, 17904784392759, 17904801169943, 26698729931279, 26698729931287]

private def localRows322 : List LiftReceipt := [liftRows136[19]'(by decide), liftRows136[6]'(by decide), liftRows136[17]'(by decide), liftRows136[16]'(by decide), liftRows136[14]'(by decide), liftRows136[13]'(by decide), liftRows136[11]'(by decide), liftRows136[10]'(by decide), liftRows136[15]'(by decide), liftRows136[9]'(by decide), liftRows136[8]'(by decide), liftRows136[18]'(by decide), liftRows136[12]'(by decide), liftRows136[20]'(by decide), liftRows136[7]'(by decide)]

private theorem alignedRows322 :
    localRows322.map (fun row => row.record.core) = localKeys322 := by rfl

private def localPlan322 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[52]'(by decide), batch0[54]'(by decide), batch0[55]'(by decide),
  batch0[60]'(by decide), batch0[61]'(by decide), batch1[11]'(by decide), batch1[20]'(by decide), batch1[23]'(by decide), batch1[24]'(by decide),
  batch1[26]'(by decide), batch1[31]'(by decide), batch4[28]'(by decide), batch5[13]'(by decide), batch5[26]'(by decide), batch8[32]'(by decide),
  batch8[58]'(by decide), batch9[30]'(by decide), batch9[32]'(by decide), batch9[61]'(by decide), batch14[22]'(by decide), batch14[24]'(by decide),
  batch14[25]'(by decide), batch14[34]'(by decide), batch14[39]'(by decide), batch14[40]'(by decide), batch14[51]'(by decide), batch14[56]'(by decide),
  batch14[61]'(by decide), batch14[62]'(by decide), batch16[11]'(by decide), batch16[23]'(by decide), batch16[50]'(by decide), batch17[6]'(by decide),
  batch17[35]'(by decide), batch18[11]'(by decide), batch18[33]'(by decide), batch18[54]'(by decide), batch19[12]'(by decide), batch20[8]'(by decide),
  batch20[19]'(by decide), batch20[30]'(by decide), batch20[40]'(by decide), batch20[57]'(by decide), batch20[62]'(by decide), batch28[5]'(by decide),
  batch28[10]'(by decide), batch28[14]'(by decide), batch28[15]'(by decide), batch28[35]'(by decide), batch28[44]'(by decide), batch28[54]'(by decide),
  batch29[15]'(by decide), batch30[51]'(by decide), batch31[19]'(by decide), batch31[20]'(by decide), batch31[63]'(by decide), batch32[8]'(by decide),
  batch32[9]'(by decide), batch32[10]'(by decide), batch32[11]'(by decide), batch32[14]'(by decide), batch32[15]'(by decide), batch32[25]'(by decide),
  batch33[56]'(by decide), batch33[57]'(by decide), batch34[24]'(by decide), batch34[54]'(by decide), batch34[57]'(by decide), batch34[58]'(by decide),
  batch36[63]'(by decide), batch37[2]'(by decide), batch37[16]'(by decide), batch39[14]'(by decide), batch39[22]'(by decide), batch39[60]'(by decide),
  batch39[61]'(by decide), batch47[31]'(by decide), batch52[45]'(by decide), batch52[63]'(by decide), batch53[1]'(by decide), batch53[3]'(by decide),
  batch53[6]'(by decide), batch54[7]'(by decide), batch54[10]'(by decide), batch54[13]'(by decide), batch54[14]'(by decide), batch54[37]'(by decide),
  batch54[40]'(by decide), batch54[51]'(by decide), batch55[3]'(by decide), batch55[11]'(by decide), batch55[14]'(by decide), batch57[59]'(by decide),
  batch57[60]'(by decide), batch58[9]'(by decide), batch58[11]'(by decide), batch61[26]'(by decide), batch75[40]'(by decide), batch82[22]'(by decide),
  batch82[24]'(by decide), batch82[27]'(by decide), batch82[35]'(by decide), batch86[46]'(by decide), batch86[49]'(by decide), batch86[53]'(by decide)
]
  ears := #[]
  accepted := localKeys322.contains
  exactCore := true

private def localIndex322 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17910153101839, 3, [2, 6, 9], 20⟩,
  ⟨17918743036431, 3, [8, 9], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨18451318981135, 3, [1, 4, 8], 24⟩, ⟨20100586422799, 3, [6, 8, 9], 21⟩, ⟨22299609678351, 3, [2, 3, 8], 24⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩,
  ⟨22300679225879, 3, [5, 7, 8, 9], 15⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨17901563175455, 3, [1, 3, 4, 8], 31⟩, ⟨17901563429407, 3, [4, 8, 9], 32⟩, ⟨17901563691551, 2, [1, 5, 8, 9], 26⟩, ⟨17901596721695, 3, [6, 8, 9], 32⟩,
  ⟨17901613498895, 3, [6, 8, 9], 28⟩, ⟨17901630276127, 3, [6, 8, 9], 30⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17901647053327, 3, [6, 8, 9], 26⟩, ⟨17902633247255, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17902636909087, 3, [1, 6, 9], 17⟩,
  ⟨17902636909103, 2, [1, 3, 4, 8, 9], 29⟩, ⟨17902636917263, 2, [1, 3, 4, 8, 9], 28⟩, ⟨17902637171215, 2, [0, 1, 5, 8, 9], 27⟩, ⟨17902637433359, 2, [0, 1, 3, 8, 9], 26⟩, ⟨17902653686287, 3, [0, 6, 9], 16⟩, ⟨17902670463503, 2, [0, 1, 3, 8, 9], 24⟩,
  ⟨17902700347927, 2, [5, 6, 7, 8, 9], 23⟩, ⟨17902704017935, 2, [0, 1, 3, 8, 9], 23⟩, ⟨17903710650911, 3, [1, 4, 8], 26⟩, ⟨17903710659095, 3, [0, 4, 9], 24⟩, ⟨17903727428111, 3, [1, 6, 8], 26⟩, ⟨17903777759767, 3, [0, 6, 9], 24⟩,
  ⟨17904784392719, 3, [1, 6, 9], 28⟩, ⟨17905858396695, 2, [3, 5, 7, 8, 9], 21⟩, ⟨17905874911767, 3, [5, 6, 9], 24⟩, ⟨17905925243415, 3, [0, 3, 6], 35⟩, ⟨17906931876375, 3, [0, 3, 5, 9], 31⟩, ⟨17910153110039, 3, [0, 4, 6], 26⟩,
  ⟨17910165684767, 3, [0, 1, 6], 23⟩, ⟨17910169879063, 3, [0, 6, 9], 21⟩, ⟨17910220210711, 3, [0, 3, 4, 6], 30⟩, ⟨17911222649375, 3, [0, 1, 2, 9], 22⟩, ⟨17911226843671, 3, [0, 3, 6, 9], 24⟩, ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩,
  ⟨18451318989335, 2, [0, 2, 4, 6, 8], 18⟩, ⟨18451319243287, 3, [0, 6, 8], 19⟩, ⟨18451319505431, 2, [0, 2, 5, 6, 8], 18⟩, ⟨18451335758359, 3, [0, 6, 8], 26⟩, ⟨18451352535575, 3, [5, 6, 8], 20⟩, ⟨18451386090007, 3, [0, 6, 8], 35⟩,
  ⟨18452392722967, 3, [0, 7, 9], 19⟩, ⟨19001074795039, 2, [1, 2, 6, 8], 17⟩, ⟨19001091572239, 2, [1, 2, 6, 8, 9], 17⟩, ⟨19001091572247, 3, [0, 6, 8], 24⟩, ⟨19002144342583, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19002144604695, 2, [0, 2, 5, 7, 9], 17⟩,
  ⟨19002144866839, 3, [3, 5, 7, 9], 21⟩, ⟨19002148536847, 2, [3, 5, 8, 9], 17⟩, ⟨19002148536855, 3, [3, 5, 9], 17⟩, ⟨19002177896983, 3, [3, 5, 8, 9], 27⟩, ⟨19002211451415, 2, [3, 6, 7, 8, 9], 17⟩, ⟨19004291826199, 3, [0, 3, 7, 9], 33⟩,
  ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101655978519, 3, [4, 6, 7, 9], 22⟩, ⟨20101656232471, 2, [0, 4, 7, 8, 9], 16⟩, ⟨20101660164631, 3, [3, 6, 9], 19⟩,
  ⟨22299609686551, 3, [0, 7, 8], 16⟩, ⟨22299610202647, 3, [0, 5, 7, 8], 27⟩, ⟨22299626455575, 2, [0, 2, 3, 4, 8], 15⟩, ⟨26697656189495, 3, [6, 8, 9], 17⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩,
  ⟨26698759291415, 3, [5, 6, 8, 9], 17⟩, ⟨17901613498935, 3, [6, 8, 9], 28⟩, ⟨17902636917303, 2, [0, 3, 4, 8, 9], 29⟩, ⟨17902637171255, 3, [0, 5, 8, 9], 28⟩, ⟨17902637179415, 3, [4, 7, 8, 9], 33⟩, ⟨17902637433399, 3, [0, 5, 6, 9], 33⟩,
  ⟨17902637695511, 3, [0, 3, 5, 9], 27⟩, ⟨17902653686327, 3, [6, 7, 8, 9], 24⟩, ⟨17902653694487, 3, [4, 6, 8, 9], 31⟩, ⟨17902653948439, 3, [4, 8, 9], 26⟩, ⟨17902654210583, 2, [5, 6, 7, 8, 9], 26⟩, ⟨17902670463543, 3, [0, 3, 8, 9], 21⟩,
  ⟨17902670987799, 3, [0, 3, 5, 9], 23⟩, ⟨17902687240727, 3, [6, 8, 9], 26⟩, ⟨17902704026135, 3, [0, 4, 6, 9], 22⟩, ⟨17902720795159, 3, [6, 8, 9], 24⟩, ⟨17902737572375, 3, [6, 8, 9], 24⟩, ⟨17904784654871, 3, [0, 6, 7, 9], 33⟩,
  ⟨17904784917015, 2, [0, 5, 6, 7, 9], 23⟩, ⟨17904813752887, 3, [0, 5, 6, 9], 28⟩, ⟨17904817947159, 3, [0, 6, 7, 9], 33⟩, ⟨17911226843663, 3, [3, 8, 9], 21⟩, ⟨19001074803223, 2, [0, 2, 4, 6, 8], 18⟩, ⟨22300679225911, 3, [0, 1, 7, 9], 19⟩,
  ⟨22300679488023, 3, [5, 7, 8, 9], 19⟩, ⟨22300712780311, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22302826709527, 3, [5, 7, 8, 9], 19⟩, ⟨26698729939479, 2, [0, 4, 6, 8, 9], 15⟩, ⟨26698746708503, 3, [0, 6, 9], 15⟩, ⟨26698797040151, 3, [6, 8, 9], 24⟩
]

private theorem localIndexSound322 : checkSeedIndex localPlan322 localIndex322 = true :=
  index_of_summary_map localPlan322 (by decide +kernel)

private def localTags322 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 398263368851457102207414674944133941939567784471910547489, 4118643150060188369397556847851211905032525985012453430, 3160818821781020889788326246503822369524903583371034671,
  397401329880525703942969869152064935314290265732516610082, 3927078284404074068174510350563953651100243698637344775, 401711438512614200424054699479163851014408203709551673386, 4118643150060188369397556847851211903877053527262564446,
  3256601254609076338956861030070926793389139837378494511, 392995386200702798157443247361900598198089786740466778151, 3735507572652208823695905100241729136426178694430986286, 392707978980562292477235372223672927825028417404984164392,
  2394559359067385204473982132411175340917825079225618472, 399598280972316420704985257717505335878852353564092596250, 3065036388863748508487473244217751171546637260953096294, 397976021555048306786395035219388761883584220498113986593,
  2394559359065967588413772819972287327530535225989206068, 402375929140135844260759761704215271274161318223050375194, 396060437112098928069952419761760644321452772225773277256, 2969248110027757063383897408405770833437623671303704609,
  398742317554431759350225864491916634530070977122249277472, 4022860717232131899340382847367515810338841822663479354, 2496320886883615003234406384265757724254353525809545259, 394240588426675417221378577644259105951596948940725944351,
  2490341791983227017628437837893517659927488885406502991, 393276736866333832485338758020102823192836740129744748575, 2969248110029152582700921621505759192732417310569861129, 401807169792015237583071421146795621933034588176329539616,
  1819864762097626385938387028004742101475263343262568451, 393091173017253835831174291788599351893896061424695312408, 3256601254607680139049144347913753182406059396153806854, 394144730086616855404794190827833464897298517879920525351,
  1163301756454862589969
]

private theorem localCoverage322 :
    indexedCliqueCoverage localPlan322 localIndex322 17902636909063 34977397629503 localTags322 = true := by decide +kernel

theorem localCovered322 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902636909063 x) (upper : packedSubset x 34977397629503)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan322 localIndex322 localIndexSound322
    localCoverage322 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows322 kept (equal rfl ▸ correct) noClique

private def localKeys323 : List Nat := [17902636909335, 17902637171479, 17902637433623, 17902670463767, 17902670725911]

private def localRows323 : List LiftReceipt := [liftRows136[21]'(by decide), liftRows136[24]'(by decide), liftRows136[23]'(by decide), liftRows136[22]'(by decide), liftRows136[25]'(by decide)]

private theorem alignedRows323 :
    localRows323.map (fun row => row.record.core) = localKeys323 := by rfl

private def localPlan323 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch4[34]'(by decide), batch7[26]'(by decide),
  batch8[51]'(by decide), batch9[32]'(by decide), batch9[55]'(by decide), batch14[29]'(by decide), batch14[61]'(by decide), batch15[20]'(by decide),
  batch16[4]'(by decide), batch16[18]'(by decide), batch17[58]'(by decide), batch18[2]'(by decide), batch18[7]'(by decide), batch20[62]'(by decide),
  batch28[7]'(by decide), batch30[46]'(by decide), batch32[2]'(by decide), batch33[51]'(by decide), batch33[59]'(by decide), batch34[24]'(by decide),
  batch34[57]'(by decide), batch34[58]'(by decide), batch36[61]'(by decide), batch39[8]'(by decide), batch39[16]'(by decide), batch39[22]'(by decide),
  batch39[60]'(by decide), batch39[61]'(by decide), batch43[51]'(by decide), batch46[21]'(by decide), batch52[17]'(by decide), batch52[40]'(by decide),
  batch53[3]'(by decide), batch54[8]'(by decide), batch54[40]'(by decide), batch55[0]'(by decide), batch92[44]'(by decide), batch92[52]'(by decide),
  batch93[4]'(by decide)
]
  ears := #[]
  accepted := localKeys323.contains
  exactCore := true

private def localIndex323 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩,
  ⟨17901609304855, 3, [0, 6, 8, 9], 28⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17901642859287, 3, [0, 6, 8, 9], 30⟩, ⟨17902636909327, 3, [1, 5, 8, 9], 46⟩, ⟨17902700347927, 2, [5, 6, 7, 8, 9], 23⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩,
  ⟨17903706981143, 3, [0, 5, 7, 9], 25⟩, ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17911226843671, 3, [0, 3, 6, 9], 24⟩,
  ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩, ⟨20100582490903, 3, [4, 7, 8], 18⟩, ⟨20100586423063, 3, [0, 3, 8], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩,
  ⟨20101656232471, 2, [0, 4, 7, 8, 9], 16⟩, ⟨20101660164631, 3, [3, 6, 9], 19⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨26697652257559, 3, [5, 8, 9], 16⟩, ⟨26697656189719, 3, [0, 6, 8], 15⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩,
  ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨26698759291415, 3, [5, 6, 8, 9], 17⟩, ⟨17901563953943, 3, [0, 3, 5, 9], 39⟩, ⟨17901579944759, 3, [6, 8, 9], 28⟩, ⟨17902632977207, 3, [0, 1, 5, 9], 32⟩, ⟨17902636909367, 3, [0, 3, 8, 9], 21⟩,
  ⟨17902637433399, 3, [0, 5, 6, 9], 33⟩, ⟨17902653686551, 3, [0, 6, 9], 24⟩, ⟨17902670987799, 3, [0, 3, 5, 9], 23⟩, ⟨17902704018199, 3, [6, 8, 9], 24⟩, ⟨17902653948439, 3, [4, 7, 8, 9], 33⟩, ⟨17902670463799, 3, [0, 5, 8, 9], 28⟩,
  ⟨17902704018199, 3, [6, 7, 8, 9], 27⟩
]

private theorem localIndexSound323 : checkSeedIndex localPlan323 localIndex323 = true :=
  index_of_summary_map localPlan323 (by decide +kernel)

private def localTags323 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394240496443417512503970387407404617468792207515565817889, 3735507572652208823695905105210489609970734756318547986, 393953124299294003062266008898044462589441548642417180712,
  2969248110027757084584369213056203109589848293167140880, 394719407146032467745382460227915511879576136463807479840, 393761614879711678892353322845276057519787575030496497684, 3735507572652208823695905100241729135252990613542014988,
  393953124299294002721973257383384093767531421701291704360, 4022860717232131899340382847367440085295868210746036238, 392324863863552802788447295595838457055961518759352401963, 3160818821779622307883271846162057882137283580714291240,
  5999555655704058085062239939179959213288272205778979
]

private theorem localCoverage323 :
    indexedCliqueCoverage localPlan323 localIndex323 17902636909319 34977397629759 localTags323 = true := by decide +kernel

theorem localCovered323 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902636909319 x) (upper : packedSubset x 34977397629759)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan323 localIndex323 localIndexSound323
    localCoverage323 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows323 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys324 : List Nat := [17902636909207, 17902636909463, 17902637433495, 17902637433751]

private def localRows324 : List LiftReceipt := [liftRows136[26]'(by decide), liftRows136[28]'(by decide), liftRows136[27]'(by decide), liftRows136[29]'(by decide)]

private theorem alignedRows324 :
    localRows324.map (fun row => row.record.core) = localKeys324 := by rfl

private def localPlan324 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch0[61]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide), batch5[16]'(by decide), batch6[50]'(by decide),
  batch7[25]'(by decide), batch14[28]'(by decide), batch14[45]'(by decide), batch14[61]'(by decide), batch15[22]'(by decide), batch16[16]'(by decide),
  batch18[2]'(by decide), batch18[7]'(by decide), batch18[54]'(by decide), batch19[12]'(by decide), batch20[62]'(by decide), batch27[30]'(by decide),
  batch28[2]'(by decide), batch28[6]'(by decide), batch28[36]'(by decide), batch32[1]'(by decide), batch34[24]'(by decide), batch34[49]'(by decide),
  batch36[61]'(by decide), batch37[2]'(by decide), batch38[56]'(by decide), batch39[60]'(by decide), batch47[14]'(by decide), batch47[51]'(by decide),
  batch48[21]'(by decide), batch52[39]'(by decide), batch52[46]'(by decide), batch54[38]'(by decide), batch54[63]'(by decide), batch82[23]'(by decide),
  batch86[44]'(by decide), batch92[53]'(by decide), batch98[44]'(by decide)
]
  ears := #[]
  accepted := localKeys324.contains
  exactCore := true

private def localIndex324 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩,
  ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17902636909199, 2, [0, 1, 5, 8, 9], 31⟩, ⟨17902649492119, 2, [3, 4, 5, 8, 9], 25⟩, ⟨17902700347927, 2, [5, 6, 7, 8, 9], 23⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903710651031, 3, [0, 3, 5, 9], 33⟩,
  ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905925243415, 3, [0, 3, 6], 35⟩, ⟨17906931876375, 3, [0, 3, 5, 9], 31⟩, ⟨17911226843671, 3, [0, 3, 6, 9], 24⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩,
  ⟨18451315311255, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451318981271, 3, [0, 6, 8], 19⟩, ⟨18451348341399, 2, [0, 2, 3, 5, 6], 18⟩, ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101655970455, 2, [3, 4, 7, 8, 9], 16⟩,
  ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22299610202647, 3, [0, 5, 7, 8], 27⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨17901597246103, 3, [0, 3, 5, 6], 27⟩, ⟨17901630276503, 3, [0, 3, 5, 6], 31⟩,
  ⟨17901663830679, 3, [3, 5, 6, 8], 26⟩, ⟨17902636909239, 3, [0, 3, 8, 9], 31⟩, ⟨17902636917399, 3, [3, 4, 8, 9], 31⟩, ⟨17902670463639, 3, [3, 5, 8, 9], 17⟩, ⟨17902704018071, 3, [0, 3, 6, 9], 22⟩, ⟨22300679226007, 3, [5, 7, 8, 9], 25⟩,
  ⟨26698729931415, 3, [6, 8, 9], 24⟩, ⟨17902670463895, 3, [0, 3, 5, 9], 25⟩, ⟨17918743560727, 3, [0, 3, 5, 7], 33⟩
]

private theorem localIndexSound324 : checkSeedIndex localPlan324 localIndex324 = true :=
  index_of_summary_map localPlan324 (by decide +kernel)

private def localTags324 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 394527858357072772087405114421534431987806861145963298848, 2496307732789055545419777000804410638642690004662554645, 392420655065524489076372114882035923971666433645358350367,
  3256601254607680139049144342970455303087092974379536400, 392420652142521214754807430430104289162999345174268084263, 383128361222746123631897103059007586380105563939737600, 3256601254607680139049144342970379946981235082668605486,
  392420650681019577423899319850332759104823457428462370855, 2969248110027757084579178579989081082666454528335613968, 394527842280331753995487707949585914925967161315645521952, 395294057897217139531142059522989594267204633644315512853,
  4103
]

private theorem localCoverage324 :
    indexedCliqueCoverage localPlan324 localIndex324 17902636909191 34977397629887 localTags324 = true := by decide +kernel

theorem localCovered324 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902636909191 x) (upper : packedSubset x 34977397629887)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan324 localIndex324 localIndexSound324
    localCoverage324 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows324 kept (equal rfl ▸ correct) noClique

private def localKeys325 : List Nat := []

private def localRows325 : List LiftReceipt := []

private theorem alignedRows325 :
    localRows325.map (fun row => row.record.core) = localKeys325 := by rfl

private def localPlan325 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[47]'(by decide), batch2[59]'(by decide), batch3[56]'(by decide), batch4[31]'(by decide), batch5[30]'(by decide), batch6[49]'(by decide),
  batch8[61]'(by decide), batch14[26]'(by decide), batch14[27]'(by decide), batch14[28]'(by decide), batch14[29]'(by decide), batch14[45]'(by decide),
  batch52[38]'(by decide), batch92[43]'(by decide)
]
  ears := #[]
  accepted := localKeys325.contains
  exactCore := true

private def localIndex325 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558981335, 3, [1, 4, 9], 33⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901563167327, 3, [1, 8, 9], 33⟩, ⟨17901563175511, 2, [4, 6, 8, 9], 28⟩, ⟨17901563691607, 3, [0, 1, 3, 5], 31⟩, ⟨17901575750231, 3, [3, 5, 8], 26⟩,
  ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩, ⟨17902636909135, 2, [0, 1, 3, 8, 9], 30⟩, ⟨17902636909143, 3, [0, 3, 5, 9], 25⟩, ⟨17902636909199, 2, [0, 1, 5, 8, 9], 31⟩, ⟨17902636909327, 3, [1, 5, 8, 9], 46⟩, ⟨17902649492119, 2, [3, 4, 5, 8, 9], 25⟩,
  ⟨17902636909175, 2, [0, 3, 5, 8, 9], 30⟩, ⟨17902649492055, 2, [3, 5, 8, 9], 27⟩
]

private theorem localIndexSound325 : checkSeedIndex localPlan325 localIndex325 = true :=
  index_of_summary_map localPlan325 (by decide +kernel)

private def localTags325 : Array Nat :=
  #[
  392803761321442968383773299145670538354851205180882944007, 1245159935487556992208525898794097338108744613205446660, 392612189239222500165455269397392617763805754217014165522, 2394559359065967566777140790297240270102682377667612684,
  103858162207435306684208132300438007801293561270280
]

private theorem localCoverage325 :
    indexedCliqueCoverage localPlan325 localIndex325 17902636909127 34977397629951 localTags325 = true := by decide +kernel

theorem localCovered325 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902636909127 x) (upper : packedSubset x 34977397629951)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan325 localIndex325 localIndexSound325
    localCoverage325 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows325 kept (equal rfl ▸ correct) noClique

private def localKeys326 : List Nat := [17902636913175, 17902636913303, 17902636913431, 17902636913559]

private def localRows326 : List LiftReceipt := [liftRows136[30]'(by decide), liftRows137[0]'(by decide), liftRows136[31]'(by decide), liftRows137[1]'(by decide)]

private theorem alignedRows326 :
    localRows326.map (fun row => row.record.core) = localKeys326 := by rfl

private def localPlan326 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[61]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide), batch3[2]'(by decide), batch3[9]'(by decide),
  batch3[30]'(by decide), batch4[19]'(by decide), batch4[20]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide), batch4[24]'(by decide),
  batch4[34]'(by decide), batch4[38]'(by decide), batch5[36]'(by decide), batch6[50]'(by decide), batch6[57]'(by decide), batch8[54]'(by decide),
  batch14[29]'(by decide), batch14[33]'(by decide), batch15[22]'(by decide), batch16[16]'(by decide), batch16[18]'(by decide), batch16[23]'(by decide),
  batch17[42]'(by decide), batch17[43]'(by decide), batch19[12]'(by decide), batch20[62]'(by decide), batch27[30]'(by decide), batch28[7]'(by decide),
  batch28[9]'(by decide), batch32[1]'(by decide), batch32[2]'(by decide), batch32[4]'(by decide), batch34[49]'(by decide), batch34[58]'(by decide),
  batch36[61]'(by decide), batch38[56]'(by decide), batch42[50]'(by decide), batch42[55]'(by decide), batch42[56]'(by decide), batch43[30]'(by decide),
  batch46[23]'(by decide), batch47[0]'(by decide), batch47[41]'(by decide), batch52[42]'(by decide), batch52[43]'(by decide), batch52[48]'(by decide),
  batch53[0]'(by decide), batch54[9]'(by decide), batch54[10]'(by decide), batch54[28]'(by decide), batch54[29]'(by decide), batch54[39]'(by decide),
  batch55[2]'(by decide), batch57[58]'(by decide), batch62[6]'(by decide), batch81[33]'(by decide), batch82[18]'(by decide), batch86[32]'(by decide),
  batch86[45]'(by decide), batch91[54]'(by decide), batch93[3]'(by decide), batch93[4]'(by decide), batch93[6]'(by decide), batch93[9]'(by decide)
]
  ears := #[]
  accepted := localKeys326.contains
  exactCore := true

private def localIndex326 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩,
  ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901563171359, 2, [1, 4, 6, 8, 9], 30⟩, ⟨17901563171375, 2, [1, 4, 6, 8, 9], 29⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563171599, 3, [6, 8, 9], 32⟩,
  ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17901563179535, 2, [0, 1, 3, 4, 8], 28⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901609308695, 3, [0, 6, 8, 9], 26⟩,
  ⟨17902636909327, 3, [1, 5, 8, 9], 46⟩, ⟨17902636913167, 3, [0, 1, 3, 9], 28⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903710651031, 3, [0, 3, 5, 9], 33⟩, ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩, ⟨17903710659095, 3, [0, 4, 9], 24⟩,
  ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17906931876375, 3, [0, 3, 5, 9], 31⟩, ⟨17911226843671, 3, [0, 3, 6, 9], 24⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩,
  ⟨18451318985239, 3, [0, 6, 8], 35⟩, ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩, ⟨19002144346647, 3, [0, 5, 9], 19⟩, ⟨20101655970455, 2, [3, 4, 7, 8, 9], 16⟩, ⟨20101660164631, 3, [3, 6, 9], 19⟩,
  ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨17901563171511, 3, [0, 3, 8, 9], 39⟩, ⟨17901563179575, 3, [0, 4, 8, 9], 34⟩, ⟨17901563179671, 3, [0, 3, 4], 33⟩, ⟨17901563433751, 3, [0, 5, 8, 9], 32⟩,
  ⟨17901579948823, 3, [0, 6, 8, 9], 39⟩, ⟨17901592531863, 3, [0, 3, 6, 9], 29⟩, ⟨17901626086295, 3, [0, 3, 5, 6], 26⟩, ⟨17902636913207, 3, [0, 3, 8, 9], 29⟩, ⟨17902636913231, 3, [1, 6, 9], 37⟩, ⟨17902636921367, 3, [0, 3, 4, 9], 22⟩,
  ⟨17902637175319, 3, [0, 5, 8, 9], 40⟩, ⟨17902653690391, 3, [0, 6, 9], 24⟩, ⟨17902653694487, 3, [4, 6, 8, 9], 31⟩, ⟨17902666273431, 3, [3, 5, 6, 9], 27⟩, ⟨17902666273559, 3, [0, 5, 8, 9], 36⟩, ⟨17902670467607, 3, [0, 3, 8, 9], 29⟩,
  ⟨17902704022039, 3, [0, 6, 9], 24⟩, ⟨17904784396823, 3, [0, 6, 7, 9], 25⟩, ⟨17918738846615, 3, [0, 5, 6, 7], 25⟩, ⟨22299609682583, 3, [0, 3, 8], 19⟩, ⟨22300679229975, 3, [0, 7, 9], 19⟩, ⟨26698725741207, 3, [6, 8, 9], 24⟩,
  ⟨26698729935383, 3, [6, 8, 9], 24⟩, ⟨17902636913463, 3, [0, 3, 8, 9], 33⟩, ⟨17902704022167, 3, [0, 3, 6, 9], 40⟩, ⟨17902704018199, 3, [6, 7, 8, 9], 27⟩, ⟨17902704030231, 3, [0, 4, 6, 9], 40⟩, ⟨17902720795159, 3, [6, 7, 8, 9], 27⟩
]

private theorem localIndexSound326 : checkSeedIndex localPlan326 localIndex326 = true :=
  index_of_summary_map localPlan326 (by decide +kernel)

private def localTags326 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 398065785431450531846626910690355026695233614441908994074, 2490341883975206689485097163343568463667456612453519418, 3065036388862362857052744223633708574789661558153744433,
  389167286834225810236374444481837255285730649642242095, 1724076483106929646393377962402846247625755835310604293, 4022860717232131899340382847367440085295850725666455571, 398359078209472287746356673190156255687975329659903475755,
  478972085685111491454307840825614949304064454876074036, 3831295851486814617343983044943342565509482891107762189, 394623627635584653444860928439247154773139996359334166569, 4405930526064279247851372666371865482758985136188821525,
  3735507572652208823695905100241729135252973076922302469, 394911012933646610662646017208465589589808386548758544424, 766258092512672279249548005595559562938710924408918040, 287354697672115414275575726148762141629542851754065923,
  1310874583118595883012
]

private theorem localCoverage326 :
    indexedCliqueCoverage localPlan326 localIndex326 17902636913159 34977397634047 localTags326 = true := by decide +kernel

theorem localCovered326 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902636913159 x) (upper : packedSubset x 34977397634047)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan326 localIndex326 localIndexSound326
    localCoverage326 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows326 kept (equal rfl ▸ correct) noClique

private def localKeys327 : List Nat := [17902636911127, 17902636911255, 17902636911383, 17902637173271, 17902637173527, 17902670465559, 17902670465815, 17902670727703, 17902670727959]

private def localRows327 : List LiftReceipt := [liftRows137[2]'(by decide), liftRows137[10]'(by decide), liftRows137[6]'(by decide), liftRows137[4]'(by decide), liftRows137[8]'(by decide), liftRows137[3]'(by decide), liftRows137[7]'(by decide), liftRows137[5]'(by decide), liftRows137[9]'(by decide)]

private theorem alignedRows327 :
    localRows327.map (fun row => row.record.core) = localKeys327 := by rfl

private def localPlan327 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[50]'(by decide), batch1[56]'(by decide), batch2[60]'(by decide),
  batch3[25]'(by decide), batch3[31]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[22]'(by decide),
  batch4[27]'(by decide), batch5[16]'(by decide), batch5[34]'(by decide), batch6[50]'(by decide), batch6[55]'(by decide), batch6[59]'(by decide),
  batch7[22]'(by decide), batch7[40]'(by decide), batch10[1]'(by decide), batch13[54]'(by decide), batch14[32]'(by decide), batch15[26]'(by decide),
  batch15[28]'(by decide), batch17[1]'(by decide), batch17[32]'(by decide), batch17[58]'(by decide), batch17[59]'(by decide), batch18[7]'(by decide),
  batch18[8]'(by decide), batch20[40]'(by decide), batch20[62]'(by decide), batch21[44]'(by decide), batch27[32]'(by decide), batch28[7]'(by decide),
  batch28[8]'(by decide), batch29[13]'(by decide), batch30[46]'(by decide), batch32[1]'(by decide), batch32[2]'(by decide), batch32[3]'(by decide),
  batch34[24]'(by decide), batch34[49]'(by decide), batch34[52]'(by decide), batch36[61]'(by decide), batch39[22]'(by decide), batch39[34]'(by decide),
  batch39[59]'(by decide), batch42[44]'(by decide), batch42[45]'(by decide), batch42[48]'(by decide), batch42[57]'(by decide), batch47[52]'(by decide),
  batch47[53]'(by decide), batch52[41]'(by decide), batch52[44]'(by decide), batch52[46]'(by decide), batch52[47]'(by decide), batch53[0]'(by decide),
  batch54[26]'(by decide), batch54[30]'(by decide), batch55[1]'(by decide), batch57[59]'(by decide), batch82[17]'(by decide), batch91[53]'(by decide),
  batch91[55]'(by decide), batch91[56]'(by decide), batch93[5]'(by decide)
]
  ears := #[]
  accepted := localKeys327.contains
  exactCore := true

private def localIndex327 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩, ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩,
  ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17902632716887, 3, [0, 2, 3, 9], 31⟩, ⟨17902636911119, 3, [6, 7, 8, 9], 44⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩,
  ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903773567511, 3, [0, 4, 6, 9], 33⟩, ⟨17904780200471, 3, [0, 4, 7, 9], 24⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩,
  ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17910220210711, 3, [0, 3, 4, 6], 30⟩, ⟨17911226843671, 3, [0, 3, 6, 9], 24⟩, ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩,
  ⟨18451318983191, 3, [3, 4, 8], 20⟩, ⟨18452388790807, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩, ⟨19002144344599, 2, [0, 3, 7, 8, 9], 17⟩,
  ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101655970455, 2, [3, 4, 7, 8, 9], 16⟩, ⟨20101655972375, 3, [0, 2, 6, 9], 26⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩,
  ⟨26698725739031, 3, [6, 8, 9], 19⟩, ⟨17901563169463, 3, [0, 3, 8, 9], 47⟩, ⟨17901563169495, 3, [0, 2, 3, 9], 33⟩, ⟨17901563169687, 3, [0, 3, 5, 6], 27⟩, ⟨17901563181591, 3, [0, 3, 4, 6], 39⟩, ⟨17901630278295, 3, [0, 3, 4, 6], 26⟩,
  ⟨17901630278423, 3, [0, 4, 5, 6], 29⟩, ⟨17902636911159, 3, [0, 3, 8, 9], 36⟩, ⟨17902636915223, 3, [0, 3, 4, 9], 24⟩, ⟨17902636917399, 3, [3, 4, 8, 9], 31⟩, ⟨17902636919319, 3, [0, 3, 4, 9], 30⟩, ⟨17902637175319, 3, [0, 5, 8, 9], 40⟩,
  ⟨17902666271383, 3, [3, 5, 8, 9], 25⟩, ⟨17902666275351, 3, [0, 3, 8, 9], 36⟩, ⟨17902704019991, 3, [0, 3, 6, 9], 21⟩, ⟨17904784654871, 3, [0, 6, 7, 9], 33⟩, ⟨22300679227927, 3, [5, 7, 8, 9], 25⟩, ⟨17902636911191, 3, [3, 5, 8, 9], 33⟩,
  ⟨17902636915351, 3, [0, 3, 4, 9], 35⟩, ⟨17902636915479, 3, [0, 3, 4, 9], 36⟩, ⟨17902704024087, 2, [0, 3, 4, 6, 9], 25⟩
]

private theorem localIndexSound327 : checkSeedIndex localPlan327 localIndex327 = true :=
  index_of_summary_map localPlan327 (by decide +kernel)

private def localTags327 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 3160818821781016125752114584268765893428753445114875952, 3927078284404074068174510350563953651097428910214680638,
  394815193963389114777856247077739286342615319491979706410, 3735507572652208823695905100241729135252990652197310484, 395389837407755557095686338833285961202113711902976180264, 4022860717232131899340382847367440085295868210746888220,
  392324936938946884870602947526641694556919673312756301867, 1819864762097626364784643439009217573348185471464640530, 4118643150060188369397556847851211903877053527262560280, 2496370577582466546086701460271708950770784411428323375,
  396635057172684471741350604435068930427251242659217408031, 2298771171308998641706719824214551718290649457782951980, 4501768496800599000376152045404177440928872420400037913, 2969248200815484584486484321694829924239155923482644526,
  396539273369698631975014933162932897136863136418214510624, 393282734959439740027819983113891991286615704765028569126, 2969248110027757063383897408405693854028420031537414152, 396443520166970224698920043590030895858809635408808312864,
  393665806231690023198664608037755966709275155005574352935, 2298771080231360411963252728277938891659394370892271629, 4405930526062884749283119069356722615017235673217175603, 397107974256037971645323997567485283763276648124709867541,
  1819864762097626364784643439009141756063592405929496584, 393474296903118429939562963888014738275995313226208837656, 9775658630057001997807789727690874156726570932618133507, 393091108620350845827478853393846390480044276828705652743,
  8086234083779451731265714323464
]

private theorem localCoverage327 :
    indexedCliqueCoverage localPlan327 localIndex327 17902636911111 34977397636095 localTags327 = true := by decide +kernel

theorem localCovered327 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902636911111 x) (upper : packedSubset x 34977397636095)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan327 localIndex327 localIndexSound327
    localCoverage327 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows327 kept (equal rfl ▸ correct) noClique

private def localKeys328 : List Nat := []

private def localRows328 : List LiftReceipt := []

private theorem alignedRows328 :
    localRows328.map (fun row => row.record.core) = localKeys328 := by rfl

private def localPlan328 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch13[57]'(by decide), batch14[28]'(by decide), batch14[29]'(by decide),
  batch14[30]'(by decide), batch14[31]'(by decide)
]
  ears := #[]
  accepted := localKeys328.contains
  exactCore := true

private def localIndex328 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17902632717847, 3, [0, 3, 4, 6], 31⟩, ⟨17902636909199, 2, [0, 1, 5, 8, 9], 31⟩, ⟨17902636909327, 3, [1, 5, 8, 9], 46⟩,
  ⟨17902636910095, 3, [1, 4, 8, 9], 32⟩, ⟨17902636910103, 2, [3, 4, 6, 8, 9], 30⟩
]

private theorem localIndexSound328 : checkSeedIndex localPlan328 localIndex328 = true :=
  index_of_summary_map localPlan328 (by decide +kernel)

private def localTags328 : Array Nat :=
  #[
  383128361334243703346665341826056168059669983619973131, 4405930526064279247721241196771975679404312421929582638, 4405930526064279928285975038648902606153509676100751360, 766258001078234398058732514568487831423008473501863936,
  287354697426804154550436583145697350835643639625154563, 287354606082953884092011325696186875134655462965641220, 9679873272887626494341270415805728990042904428557500420, 4405930526064277206006270483707055588642528236369477644,
  392318925690832068984190657650214094614001774718896771072, 392318925690832068984185465353355559786373244222299377666, 373668646913
]

private theorem localCoverage328 :
    indexedCliqueCoverage localPlan328 localIndex328 17902636910087 34977397637119 localTags328 = true := by decide +kernel

theorem localCovered328 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902636910087 x) (upper : packedSubset x 34977397637119)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan328 localIndex328 localIndexSound328
    localCoverage328 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows328 kept (equal rfl ▸ correct) noClique

private def localKeys329 : List Nat := [17902637040151, 17902637040407, 17902637044247, 17902637044503, 17902637302295, 17902637302551, 17902670594583, 17902670594839, 17902670856727, 17902670856983]

private def localRows329 : List LiftReceipt := [liftRows137[11]'(by decide), liftRows137[15]'(by decide), liftRows137[19]'(by decide), liftRows137[20]'(by decide), liftRows137[13]'(by decide), liftRows137[17]'(by decide), liftRows137[12]'(by decide), liftRows137[16]'(by decide), liftRows137[14]'(by decide), liftRows137[18]'(by decide)]

private theorem alignedRows329 :
    localRows329.map (fun row => row.record.core) = localKeys329 := by rfl

private def localPlan329 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch3[2]'(by decide),
  batch3[18]'(by decide), batch3[30]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide), batch4[34]'(by decide), batch5[3]'(by decide),
  batch5[4]'(by decide), batch5[6]'(by decide), batch5[7]'(by decide), batch5[12]'(by decide), batch5[25]'(by decide), batch5[36]'(by decide),
  batch5[41]'(by decide), batch6[57]'(by decide), batch7[26]'(by decide), batch7[45]'(by decide), batch7[46]'(by decide), batch8[19]'(by decide),
  batch8[21]'(by decide), batch8[44]'(by decide), batch9[17]'(by decide), batch9[18]'(by decide), batch9[42]'(by decide), batch9[43]'(by decide),
  batch10[4]'(by decide), batch14[38]'(by decide), batch14[60]'(by decide), batch15[54]'(by decide), batch16[18]'(by decide), batch16[27]'(by decide),
  batch16[28]'(by decide), batch17[43]'(by decide), batch17[58]'(by decide), batch17[62]'(by decide), batch18[7]'(by decide), batch18[10]'(by decide),
  batch19[58]'(by decide), batch20[11]'(by decide), batch21[38]'(by decide), batch27[56]'(by decide), batch27[58]'(by decide), batch28[7]'(by decide),
  batch28[13]'(by decide), batch28[42]'(by decide), batch29[12]'(by decide), batch30[39]'(by decide), batch30[41]'(by decide), batch30[48]'(by decide),
  batch30[61]'(by decide), batch33[43]'(by decide), batch33[55]'(by decide), batch33[62]'(by decide), batch34[56]'(by decide), batch36[61]'(by decide),
  batch37[1]'(by decide), batch39[20]'(by decide), batch39[22]'(by decide), batch42[50]'(by decide), batch42[56]'(by decide), batch43[10]'(by decide),
  batch43[11]'(by decide), batch43[13]'(by decide), batch43[17]'(by decide), batch43[22]'(by decide), batch43[30]'(by decide), batch43[46]'(by decide),
  batch43[47]'(by decide), batch43[51]'(by decide), batch47[15]'(by decide), batch51[62]'(by decide), batch52[8]'(by decide), batch52[29]'(by decide),
  batch52[56]'(by decide), batch52[57]'(by decide), batch52[58]'(by decide), batch52[59]'(by decide), batch52[60]'(by decide), batch53[5]'(by decide),
  batch60[15]'(by decide), batch81[59]'(by decide), batch91[62]'(by decide)
]
  ears := #[]
  accepted := localKeys329.contains
  exactCore := true

private def localIndex329 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩,
  ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17901563298351, 3, [5, 8, 9], 32⟩,
  ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298447, 3, [5, 8, 9], 33⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩, ⟨17901563306511, 2, [1, 3, 4, 8, 9], 28⟩, ⟨17901563560463, 3, [5, 8, 9], 30⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩,
  ⟨17901563822607, 2, [1, 3, 5, 8, 9], 26⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩, ⟨17901580075535, 2, [1, 6, 8, 9], 25⟩, ⟨17901580075543, 2, [0, 3, 4, 8, 9], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901596852751, 3, [5, 8, 9], 28⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901630407183, 2, [4, 5, 6, 8, 9], 23⟩, ⟨17901630407191, 3, [0, 3, 8, 9], 24⟩,
  ⟨17901659767319, 3, [5, 6, 8, 9], 34⟩, ⟨17902637040143, 3, [1, 7, 9], 19⟩, ⟨17902699954711, 2, [0, 6, 7, 8, 9], 23⟩, ⟨17903706587799, 3, [3, 4, 5, 9], 29⟩, ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩, ⟨17903710781967, 2, [0, 1, 8, 9], 22⟩,
  ⟨17903710781975, 3, [0, 5, 6, 9], 40⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩,
  ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨17910153232919, 3, [0, 6, 7, 9], 32⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451314918039, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩,
  ⟨18451319112215, 3, [0, 8, 9], 19⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18452388659735, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070735895, 3, [0, 5, 9], 19⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩,
  ⟨19001074926103, 3, [0, 3, 5], 23⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨20100582621719, 3, [4, 7, 8], 18⟩, ⟨20100586553879, 3, [4, 7, 8], 18⟩, ⟨20101656101399, 3, [7, 8, 9], 25⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩,
  ⟨22299609809431, 3, [0, 5, 7, 8], 17⟩, ⟨26697656320535, 3, [0, 3, 8], 17⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨17901563171511, 3, [0, 3, 8, 9], 39⟩, ⟨17901563179671, 3, [0, 3, 4], 33⟩, ⟨17901563298487, 3, [0, 3, 8, 9], 47⟩,
  ⟨17901563298519, 3, [3, 5, 8, 9], 33⟩, ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩, ⟨17901563302551, 3, [3, 4, 5, 9], 25⟩, ⟨17901563310615, 3, [0, 3, 4, 9], 31⟩, ⟨17901563433751, 3, [0, 5, 8, 9], 32⟩, ⟨17901563822743, 3, [0, 3, 5, 9], 31⟩,
  ⟨17901563822871, 3, [0, 3, 5, 9], 25⟩, ⟨17901563953943, 3, [0, 3, 5, 9], 39⟩, ⟨17901597377047, 3, [0, 3, 5, 9], 31⟩, ⟨17902632845911, 3, [0, 3, 5, 9], 35⟩, ⟨17902632854167, 3, [3, 4, 9], 33⟩, ⟨17902633112087, 3, [0, 4, 7, 9], 29⟩,
  ⟨17902637040159, 3, [1, 6, 7, 9], 35⟩, ⟨17902637040183, 3, [0, 7, 8, 9], 33⟩, ⟨17902637040279, 3, [0, 3, 9], 17⟩, ⟨17902637044239, 3, [4, 5, 6, 9], 35⟩, ⟨17902637048343, 3, [0, 3, 4, 9], 31⟩, ⟨17902637564439, 3, [0, 5, 7, 9], 25⟩,
  ⟨17910153232911, 2, [0, 1, 3, 8, 9], 21⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩, ⟨17902637826583, 3, [0, 5, 7, 9], 39⟩
]

private theorem localIndexSound329 : checkSeedIndex localPlan329 localIndex329 = true :=
  index_of_summary_map localPlan329 (by decide +kernel)

private def localTags329 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 2969248201462210278704968471553935023572125804413063229, 397784447919511237813952822524888049866888382216566538272,
  399412757954072216371061644194867080236118231327601397814, 3927078284404074068174510350563953649944489787382763542, 395773016830190340170277741606079906502335602421257666602, 4501768496800599000376152045404177440928872420400041984,
  400562040548909487413022142141377352337877402647759491133, 3065036388862362857052744223633632370134420636579074130, 393857366712082986240098692139231761431152581350940344353, 2394559359065967566777140790297240270102700270501433359,
  398161566402754649900274307379551921019209785637045469210, 3065036388863757355512283317928037425492699824799682619, 397209759168640051900414359059802292292601663356416426017, 394911036226282958273925533133482121424949087582351003695,
  3831295851486814617343983044943342565509482891376332874, 395964584618827441318812075636649928315874343048389984297, 4118643150060188369397556847851211903877053527529361442, 394432026233168136717060094677986722294538553301460189231,
  1819864762097626364784643439009141757218502141356413001, 397592915115145878705567010101791543911991580773035081752, 399604207453425457727160943243781371864342735462526160950, 4405930526062884749283119386291058571020698043070353473,
  398640469796903860503682344911560332262148883912816595019, 1819864762097626364784643439009141756063592405929496588, 4118643150060188369397556847851211903877053527262560280, 394623634943873369924487240207305713440950623583870976047,
  1724076483106929646393377962492308068011830475689627670, 4022860717232131899340382847367440085295850725666455571, 394910980780811299832726552226880163535495110331577860139, 478972085685111491454308078531863119964815200441733144,
  392803759951175074839073051245263445281453521664662962189, 383128269899792572177863230725230393602383310600736832, 4405930526062884770576728402024425730185632269279428654, 305211707400
]

private theorem localCoverage329 :
    indexedCliqueCoverage localPlan329 localIndex329 17902637040135 34977397765119 localTags329 = true := by decide +kernel

theorem localCovered329 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902637040135 x) (upper : packedSubset x 34977397765119)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan329 localIndex329 localIndexSound329
    localCoverage329 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows329 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys330 : List Nat := [17902637042199, 17902637042455, 17902637304343, 17902637304599, 17902670596631, 17902670596887, 17902670858775, 17902670859031]

private def localRows330 : List LiftReceipt := [liftRows137[21]'(by decide), liftRows137[25]'(by decide), liftRows137[23]'(by decide), liftRows137[27]'(by decide), liftRows137[22]'(by decide), liftRows137[26]'(by decide), liftRows137[24]'(by decide), liftRows137[28]'(by decide)]

private theorem alignedRows330 :
    localRows330.map (fun row => row.record.core) = localKeys330 := by rfl

private def localPlan330 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[56]'(by decide), batch3[25]'(by decide), batch3[51]'(by decide),
  batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[22]'(by decide), batch4[27]'(by decide), batch5[16]'(by decide),
  batch6[55]'(by decide), batch7[17]'(by decide), batch8[19]'(by decide), batch9[17]'(by decide), batch9[18]'(by decide), batch9[20]'(by decide),
  batch10[4]'(by decide), batch14[12]'(by decide), batch15[26]'(by decide), batch15[28]'(by decide), batch15[56]'(by decide), batch17[58]'(by decide),
  batch17[59]'(by decide), batch18[7]'(by decide), batch18[8]'(by decide), batch18[10]'(by decide), batch20[11]'(by decide), batch21[38]'(by decide),
  batch27[32]'(by decide), batch28[7]'(by decide), batch28[8]'(by decide), batch28[42]'(by decide), batch29[12]'(by decide), batch30[39]'(by decide),
  batch30[40]'(by decide), batch30[48]'(by decide), batch30[61]'(by decide), batch33[43]'(by decide), batch33[45]'(by decide), batch34[52]'(by decide),
  batch36[61]'(by decide), batch37[1]'(by decide), batch39[20]'(by decide), batch39[22]'(by decide), batch39[34]'(by decide), batch42[44]'(by decide),
  batch42[45]'(by decide), batch43[13]'(by decide), batch43[15]'(by decide), batch52[1]'(by decide), batch52[8]'(by decide), batch52[9]'(by decide),
  batch52[58]'(by decide), batch62[18]'(by decide), batch63[21]'(by decide), batch81[22]'(by decide), batch81[59]'(by decide), batch82[17]'(by decide),
  batch89[9]'(by decide), batch91[43]'(by decide), batch91[59]'(by decide)
]
  ears := #[]
  accepted := localKeys330.contains
  exactCore := true

private def localIndex330 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩,
  ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩,
  ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩,
  ⟨17901659767319, 3, [5, 6, 8, 9], 34⟩, ⟨17902632847887, 3, [1, 4, 7, 9], 42⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706589719, 3, [0, 4, 7, 9], 36⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩,
  ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩, ⟨17910153232919, 3, [0, 6, 7, 9], 32⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩,
  ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨18451318983191, 3, [3, 4, 8], 20⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18452388659735, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩,
  ⟨19001070733847, 3, [0, 3, 8], 19⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19001074926103, 3, [0, 3, 5], 23⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨20101655972375, 3, [0, 2, 6, 9], 26⟩,
  ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22299609809431, 3, [0, 5, 7, 8], 17⟩, ⟨26697656320535, 3, [0, 3, 8], 17⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨17901563169463, 3, [0, 3, 8, 9], 47⟩,
  ⟨17901563169495, 3, [0, 2, 3, 9], 33⟩, ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩, ⟨17901563300439, 3, [3, 5, 8, 9], 33⟩, ⟨17902632847927, 3, [0, 3, 4, 9], 36⟩, ⟨17902632854167, 3, [3, 4, 9], 33⟩, ⟨17902632856087, 3, [0, 3, 4, 9], 39⟩,
  ⟨17902637040279, 3, [0, 3, 9], 17⟩, ⟨17918738975383, 3, [0, 3, 7, 9], 23⟩, ⟨17919812717079, 3, [0, 3, 7, 9], 27⟩, ⟨22299605879319, 3, [0, 4, 5, 7], 20⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩, ⟨22300679227927, 3, [5, 7, 8, 9], 25⟩,
  ⟨17901563304599, 3, [0, 3, 4, 9], 43⟩, ⟨17902632852247, 3, [0, 4, 5, 9], 36⟩, ⟨17902637046295, 3, [0, 3, 4, 9], 32⟩
]

private theorem localIndexSound330 : checkSeedIndex localPlan330 localIndex330 = true :=
  index_of_summary_map localPlan330 (by decide +kernel)

private def localTags330 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 2969248201194596572291578459414139641870619013190193196, 396251949455262961625413618496961968040068581636916183072,
  2394559359067356960949252468044808228018496678341447718, 396533289890584642988268563663204717511614875319725391898, 3065036388863748167826067622618372844986088948561940537, 395868800724809957589086263967105128729584916842349199393,
  293357085632573017591382342633779033233435889949085729, 3160818821779622307883271846162057882137265992555692036, 395294106127618612359012855235631713090442887688364687394, 3831295851486814617343983044943417958504606839946874909,
  394719410068412709914912910618222023778309035747957145641, 3256601254607680139049144342970379948130233525761871893, 395102538338870022116622778149096015269014500119511826471, 3927078284404074068174510350563953651090391997141684252,
  394336278876267860552761118674670447743660114666865754154, 1245159935487556992208201855610699347645765755800915968, 3927078284404074068174510350563953649944489787382759442, 393665800384947538075461348953117174128343509915873443882,
  676463432783399571124247258160692649636478452341477389, 772242942608181039067256366813081103968267968018841608, 4405930526062884749282794308193412911739758703282487299, 398065783969079152181797964459449391299759901559375925310,
  4405930526064277886571004325583982515391743099912196103, 34730100552881095867913037969177167925257
]

private theorem localCoverage330 :
    indexedCliqueCoverage localPlan330 localIndex330 17902637042183 34977397767167 localTags330 = true := by decide +kernel

theorem localCovered330 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902637042183 x) (upper : packedSubset x 34977397767167)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan330 localIndex330 localIndexSound330
    localCoverage330 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows330 kept (equal rfl ▸ correct) noClique

private def localKeys331 : List Nat := []

private def localRows331 : List LiftReceipt := []

private theorem alignedRows331 :
    localRows331.map (fun row => row.record.core) = localKeys331 := by rfl

private def localPlan331 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch5[4]'(by decide), batch5[6]'(by decide), batch5[7]'(by decide),
  batch5[8]'(by decide), batch5[9]'(by decide)
]
  ears := #[]
  accepted := localKeys331.contains
  exactCore := true

private def localIndex331 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298447, 3, [5, 8, 9], 33⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩,
  ⟨17901563299343, 3, [4, 8, 9], 32⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩
]

private theorem localIndexSound331 : checkSeedIndex localPlan331 localIndex331 = true :=
  index_of_summary_map localPlan331 (by decide +kernel)

private def localTags331 : Array Nat :=
  #[
  383128361334243703346665341826056168059669983619973131, 4405930526064279247721241196771975679404312421929582638, 4405930526064278907438874275833512216029687380796182528, 766258001078234398053540217709953003794477977172512768,
  287354697426804154550436583145697350835643639625154563, 287354606082953884092011325696186875134655462965641220, 9679873272887626494341270415805728990042904428557500420, 4405930526064277206027039671141194899156650221686358028,
  392318925690832068984190657650214094614001774718896771072, 392318925690832068984185465353355559786373244222299377666, 373668646913
]

private theorem localCoverage331 :
    indexedCliqueCoverage localPlan331 localIndex331 17902637041159 34977397768191 localTags331 = true := by decide +kernel

theorem localCovered331 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902637041159 x) (upper : packedSubset x 34977397768191)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan331 localIndex331 localIndexSound331
    localCoverage331 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows331 kept (equal rfl ▸ correct) noClique

private def localKeys332 : List Nat := [17902636974615]

private def localRows332 : List LiftReceipt := [liftRows137[29]'(by decide)]

private theorem alignedRows332 :
    localRows332.map (fun row => row.record.core) = localKeys332 := by rfl

private def localPlan332 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch0[61]'(by decide), batch1[50]'(by decide), batch1[56]'(by decide), batch2[2]'(by decide),
  batch2[3]'(by decide), batch2[7]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide),
  batch2[26]'(by decide), batch2[34]'(by decide), batch2[60]'(by decide), batch3[2]'(by decide), batch3[25]'(by decide), batch3[30]'(by decide),
  batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[23]'(by decide), batch4[27]'(by decide), batch4[57]'(by decide),
  batch4[58]'(by decide), batch4[59]'(by decide), batch4[60]'(by decide), batch4[63]'(by decide), batch5[0]'(by decide), batch5[16]'(by decide),
  batch5[34]'(by decide), batch5[36]'(by decide), batch6[50]'(by decide), batch6[55]'(by decide), batch6[57]'(by decide), batch7[7]'(by decide),
  batch7[11]'(by decide), batch7[22]'(by decide), batch7[25]'(by decide), batch7[40]'(by decide), batch8[14]'(by decide), batch8[16]'(by decide),
  batch8[26]'(by decide), batch8[43]'(by decide), batch9[8]'(by decide), batch9[28]'(by decide), batch14[2]'(by decide), batch14[37]'(by decide),
  batch14[45]'(by decide), batch14[59]'(by decide), batch15[22]'(by decide), batch15[26]'(by decide), batch15[42]'(by decide), batch15[47]'(by decide),
  batch16[9]'(by decide), batch16[26]'(by decide), batch18[8]'(by decide), batch19[10]'(by decide), batch19[12]'(by decide), batch20[10]'(by decide),
  batch20[61]'(by decide), batch27[45]'(by decide), batch27[49]'(by decide), batch28[3]'(by decide), batch28[12]'(by decide), batch32[6]'(by decide),
  batch34[55]'(by decide), batch34[58]'(by decide), batch41[10]'(by decide), batch42[56]'(by decide), batch43[0]'(by decide), batch43[4]'(by decide),
  batch43[6]'(by decide), batch43[35]'(by decide), batch43[36]'(by decide), batch46[34]'(by decide), batch51[43]'(by decide), batch51[49]'(by decide),
  batch51[51]'(by decide), batch52[46]'(by decide), batch52[47]'(by decide), batch52[50]'(by decide), batch52[51]'(by decide), batch52[52]'(by decide),
  batch52[53]'(by decide), batch52[54]'(by decide), batch52[55]'(by decide), batch53[2]'(by decide), batch53[4]'(by decide), batch54[1]'(by decide),
  batch54[12]'(by decide), batch82[20]'(by decide), batch86[47]'(by decide), batch91[57]'(by decide), batch91[58]'(by decide), batch91[60]'(by decide),
  batch91[61]'(by decide)
]
  ears := #[]
  accepted := localKeys332.contains
  exactCore := true

private def localIndex332 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩,
  ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩,
  ⟨17901563232855, 3, [0, 3, 5], 31⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩,
  ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩,
  ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩,
  ⟨17901592855063, 3, [3, 5, 6, 7], 27⟩, ⟨17901596787223, 3, [0, 3, 5, 6], 28⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626671639, 2, [3, 5, 6, 7, 8], 23⟩, ⟨17902632780375, 3, [0, 1, 3, 5], 37⟩, ⟨17902636974607, 3, [1, 7, 9], 33⟩,
  ⟨17902649492119, 2, [3, 4, 5, 8, 9], 25⟩, ⟨17902699889175, 2, [3, 6, 7, 8, 9], 23⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩,
  ⟨17903707046423, 3, [0, 5, 7, 9], 25⟩, ⟨17903710716439, 3, [0, 5, 7, 9], 33⟩, ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17906927684119, 3, [0, 3, 7, 9], 35⟩, ⟨17906931876375, 3, [0, 3, 5, 9], 31⟩, ⟨17910153167383, 3, [0, 3, 6, 9], 21⟩,
  ⟨17911222714903, 3, [0, 3, 7, 9], 35⟩, ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314854423, 3, [0, 7, 8], 22⟩, ⟨18451315376663, 3, [0, 5, 7, 8], 30⟩, ⟨18451319046679, 2, [0, 2, 6, 7, 8], 18⟩, ⟨19002144408087, 3, [3, 7, 8, 9], 29⟩,
  ⟨20101656035863, 3, [0, 8, 9], 17⟩, ⟨20101660164631, 3, [3, 6, 9], 19⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901563179671, 3, [0, 3, 4], 33⟩, ⟨17901563233079, 3, [0, 3, 8, 9], 39⟩, ⟨17901563236919, 3, [0, 3, 8, 9], 35⟩,
  ⟨17901563245079, 3, [0, 3, 4], 37⟩, ⟨17901563495191, 3, [0, 5, 6, 7], 31⟩, ⟨17901563499031, 3, [0, 3, 8, 9], 35⟩, ⟨17901580534295, 3, [3, 5, 7, 8], 28⟩, ⟨17902632782391, 3, [0, 4, 5, 9], 45⟩, ⟨17902632786455, 3, [0, 3, 4, 9], 41⟩,
  ⟨17902632788631, 3, [3, 4, 6, 7], 30⟩, ⟨17902636917399, 3, [3, 4, 8, 9], 31⟩, ⟨17902636919319, 3, [0, 3, 4, 9], 30⟩, ⟨17902636974647, 2, [0, 3, 7, 8, 9], 30⟩, ⟨17902636974743, 3, [3, 7, 8, 9], 19⟩, ⟨17902636974871, 3, [3, 7, 8, 9], 25⟩,
  ⟨17902636976663, 3, [3, 7, 8, 9], 19⟩, ⟨17902636978711, 3, [3, 7, 8, 9], 25⟩, ⟨17902636982807, 2, [3, 4, 7, 8, 9], 29⟩, ⟨17902637236759, 3, [5, 7, 8, 9], 25⟩, ⟨17902637498903, 3, [3, 7, 8, 9], 17⟩, ⟨17902649819671, 2, [4, 5, 7, 8, 9], 26⟩,
  ⟨17902653751831, 3, [4, 5, 9], 25⟩, ⟨22300679291415, 3, [5, 7, 8, 9], 29⟩, ⟨26698729996823, 3, [0, 3, 9], 15⟩, ⟨17902636976791, 3, [3, 7, 8, 9], 23⟩, ⟨17902636978967, 3, [3, 7, 8, 9], 31⟩, ⟨17902637499031, 3, [3, 7, 8, 9], 25⟩,
  ⟨17902637761047, 2, [3, 5, 7, 8, 9], 28⟩
]

private theorem localIndexSound332 : checkSeedIndex localPlan332 localIndex332 = true :=
  index_of_summary_map localPlan332 (by decide +kernel)

private def localTags332 : Array Nat :=
  #[
  1819864762097626364784643439009141756063592405925625867, 4118643150060188369397556847851211903877053527262560280, 396443498244603167512797975227720609757841806186348544047, 3831295851486814617343983044943342565509500586646175769,
  399508480557102112430977193768581370011553508328807596073, 383128362114792945971859395095782591580485789704257555, 2394559450768034148400254632892792468408632195124887598, 383128269901192834434468727536708180326184206428471322,
  3256601254607680139049144342970379946981235082668605486, 2394559451057943835778979818956884790641356851119259687, 4405930526064284351915533694817567399475194670899724314, 2304776482361928422199777851549486511818877358679326725,
  394719376453897346264528508168541666616936249486470676505, 394527817343906067308578132105498628224174820214453043207, 383128269899792550894314210853443031582444828080930824, 399412682047577635276177102447870078705648378817666154542,
  287354697850542154605081149575714837018356668564967496, 396251928995154362399889351084882392802479297653354921988, 401322288763887449463332365291862890782362117113786732578, 383128361579551560248135275444485605684212185296080899,
  574703367429110165649645465463856562653861750998761518, 2490341791983227017628437837893518433516408450903965703, 397018189918456726583761336475437137370638066735105703967, 395198328079295453930336620752351306810701685635156480040,
  2394559359065967566777140790297240270102700051462361168, 287354697516030976160144996168822449598348538550616090, 401226535561694253266463912148454868327104752979746357252, 383128361289639512129988961167778871201292365568610361,
  383128361245039361423075165506059441470664458815930414, 670475569723403213016855279160759715922501204772847662, 772263404233223792068438043241546836467972968689106952, 393180954432569131445780408707723840698421833840904634371,
  394048915410388751702146659359900547179702997709375082514, 102
]

private theorem localCoverage332 :
    indexedCliqueCoverage localPlan332 localIndex332 17902636974599 34977397701631 localTags332 = true := by decide +kernel

theorem localCovered332 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902636974599 x) (upper : packedSubset x 34977397701631)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan332 localIndex332 localIndexSound332
    localCoverage332 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows332 kept (equal rfl ▸ correct) noClique

private def localKeys333 : List Nat := []

private def localRows333 : List LiftReceipt := []

private theorem alignedRows333 :
    localRows333.map (fun row => row.record.core) = localKeys333 := by rfl

private def localPlan333 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[15]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide),
  batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide),
  batch4[57]'(by decide), batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide), batch4[62]'(by decide), batch14[6]'(by decide)
]
  ears := #[]
  accepted := localKeys333.contains
  exactCore := true

private def localIndex333 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩,
  ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩,
  ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563233815, 3, [0, 2, 4, 9], 31⟩, ⟨17902632781335, 3, [3, 4, 9], 33⟩
]

private theorem localIndexSound333 : checkSeedIndex localPlan333 localIndex333 = true :=
  index_of_summary_map localPlan333 (by decide +kernel)

private def localTags333 : Array Nat :=
  #[
  383128361401146959789357974066053713001437363442548747, 4405930526064280268589111147021505380042256715436130350, 4405930526064279928223667476346484674611143720150306820, 766258001078234398069116157547607315508018343632965632,
  287354697493707751275496136324158414493095097274728451, 287354606082954904959881275945716575773444181402189828, 9679877657347936996652963780577155702347511081093431300, 4405930526064278567177276542329188063169201934076084236,
  392702049576048541198801013911348461277477931858935615492, 392318925690832068984206233590051748925715315085088854022, 373668646917
]

private theorem localCoverage333 :
    indexedCliqueCoverage localPlan333 localIndex333 17902636975623 34977397702655 localTags333 = true := by decide +kernel

theorem localCovered333 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902636975623 x) (upper : packedSubset x 34977397702655)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan333 localIndex333 localIndexSound333
    localCoverage333 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows333 kept (equal rfl ▸ correct) noClique

private def localKeys334 : List Nat := []

private def localRows334 : List LiftReceipt := []

private theorem alignedRows334 :
    localRows334.map (fun row => row.record.core) = localKeys334 := by rfl

private def localPlan334 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide),
  batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide),
  batch4[57]'(by decide), batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch5[0]'(by decide),
  batch5[9]'(by decide), batch14[2]'(by decide), batch14[37]'(by decide), batch41[10]'(by decide), batch41[61]'(by decide), batch43[13]'(by decide),
  batch52[62]'(by decide)
]
  ears := #[]
  accepted := localKeys334.contains
  exactCore := true

private def localIndex334 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩,
  ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩,
  ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩,
  ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902632780375, 3, [0, 1, 3, 5], 37⟩, ⟨17902636974607, 3, [1, 7, 9], 33⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901559173783, 3, [0, 3, 5, 9], 33⟩, ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩,
  ⟨17902637105687, 3, [0, 3, 7, 9], 33⟩
]

private theorem localIndexSound334 : checkSeedIndex localPlan334 localIndex334 = true :=
  index_of_summary_map localPlan334 (by decide +kernel)

private def localTags334 : Array Nat :=
  #[
  293358546530694028309331565786920180373557886447190026, 383128361356548191651232095290689984607909593517785092, 383128361334245745040866867456836948307332196749213742, 670475569723401171374576722115327211960161551685517358,
  772254634041460311128805794625111863543982820797120520, 766258092490366408776002253313067385492176410148864003, 287354697538307880543089698853376034431198440819261443, 4405930526062884749282794308122011929546174342185746436,
  394617669002130902250491683569088302867027659661455134744, 392510487633440305070248631888181283744778992911919550470, 392803752552923755688410074974531375789249435885835063301, 393761585649991133519330733120508224736844338899673546823,
  293348315885428240797720401143952544899823256855642115, 293346854004678241519781604052936930993397711621718020, 574789686053820013451731175480786841284732582055772164, 393282660332447620618453219504902675142544156814538702855,
  676466354783140698996205624163667946335156124256501768, 392606268604744423123896036024830289780839963090114248712, 293341008377241586283129382719713275341431846226694153, 383128361200440933567316207669159176449756061630332932,
  383128361178134743850914849512208043030467296081739822, 2767039494693056413742
]

private theorem localCoverage334 :
    indexedCliqueCoverage localPlan334 localIndex334 17902637105671 34977397833727 localTags334 = true := by decide +kernel

theorem localCovered334 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902637105671 x) (upper : packedSubset x 34977397833727)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan334 localIndex334 localIndexSound334
    localCoverage334 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows334 kept (equal rfl ▸ correct) noClique

private def localKeys335 : List Nat := []

private def localRows335 : List LiftReceipt := []

private theorem alignedRows335 :
    localRows335.map (fun row => row.record.core) = localKeys335 := by rfl

private def localPlan335 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[52]'(by decide), batch0[60]'(by decide), batch1[11]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide),
  batch4[27]'(by decide), batch4[39]'(by decide), batch4[40]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide), batch4[45]'(by decide),
  batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch4[53]'(by decide), batch5[23]'(by decide),
  batch5[38]'(by decide), batch8[41]'(by decide), batch9[40]'(by decide), batch14[30]'(by decide), batch14[32]'(by decide), batch14[35]'(by decide),
  batch14[36]'(by decide), batch16[24]'(by decide), batch30[58]'(by decide), batch42[58]'(by decide), batch52[49]'(by decide), batch54[11]'(by decide),
  batch61[26]'(by decide)
]
  ears := #[]
  accepted := localKeys335.contains
  exactCore := true

private def localIndex335 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨18451318981135, 3, [1, 4, 8], 24⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩,
  ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200031, 2, [1, 5, 8, 9], 30⟩, ⟨17901563200047, 2, [1, 3, 8, 9], 29⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563208207, 2, [1, 3, 4, 8], 28⟩, ⟨17901563462159, 3, [5, 8, 9], 40⟩,
  ⟨17901563724303, 2, [1, 3, 5, 8, 9], 26⟩, ⟨17901596754447, 3, [3, 8, 9], 30⟩, ⟨17901630308879, 3, [3, 8, 9], 32⟩, ⟨17902636910095, 3, [1, 4, 8, 9], 32⟩, ⟨17902636911119, 3, [6, 7, 8, 9], 44⟩, ⟨17902636941839, 3, [5, 6, 9], 17⟩,
  ⟨17902636941847, 3, [0, 3, 7, 9], 33⟩, ⟨17903710683663, 2, [3, 7, 8, 9], 22⟩, ⟨19001074827791, 2, [1, 2, 3, 5, 6], 17⟩, ⟨17901563201103, 3, [1, 4, 5, 8], 37⟩, ⟨17902636941903, 3, [1, 5, 8, 9], 42⟩, ⟨17901579977231, 3, [1, 5, 6, 8], 30⟩,
  ⟨17911226843663, 3, [3, 8, 9], 21⟩
]

private theorem localIndexSound335 : checkSeedIndex localPlan335 localIndex335 = true :=
  index_of_summary_map localPlan335 (by decide +kernel)

private def localTags335 : Array Nat :=
  #[
  478910794540029933995655130997793782184965251139305482, 3831295851486814617343983044943342565509482891107762189, 394527842280533847033817021999069588528922951580244774941, 4405930526062884770607883054685422352864528780533567510,
  4405930526062884749283119623915099822832979364967092241, 393755640260393839767665114237815161275773300771639136271, 383128361534956194933678606053756509881831577237262352, 4405930526064278907459643463267651526543827005544267822,
  4405930526064282990801315842802399638382324080368488465, 670475568406283484694408667536627701849489327420215304, 772242941916857937912807049452069836612809128985952264, 766258092401161386287678235116143658365554703793913859,
  287354697359907023190348527798042091298548135338704899, 395192354829955610572375739180742490024584860242317017092, 392803774475448315651953848029805075809802482754479394828, 393085173461265013413380215361365506289746517304659083366,
  670475568406263046967628774507076596067813981275295748, 772260479579693985571335523404281829359615849810558984, 766258092646464819518378196534548275034367446409805827, 287354697672113372581374200517981121575914152780890115,
  393372516375177367553075202086001497869040985234444517380, 393186889591654963881125925564488492216139602936776036362, 393282666178454169942064567637675501568487632880248553475, 766258001078214300603934948760330533758879566467170405,
  287354697404504430199006722819552022690195273144336387, 287354606082953543825221295333327894645358083863085060, 127152851616742196019726927252126784157660339896324
]

private theorem localCoverage335 :
    indexedCliqueCoverage localPlan335 localIndex335 17902636941831 34977397669887 localTags335 = true := by decide +kernel

theorem localCovered335 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902636941831 x) (upper : packedSubset x 34977397669887)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan335 localIndex335 localIndexSound335
    localCoverage335 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows335 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys336 : List Nat := []

private def localRows336 : List LiftReceipt := []

private theorem alignedRows336 :
    localRows336.map (fun row => row.record.core) = localKeys336 := by rfl

private def localPlan336 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[27]'(by decide), batch4[39]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide), batch4[45]'(by decide),
  batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[4]'(by decide), batch14[12]'(by decide),
  batch14[36]'(by decide), batch41[27]'(by decide), batch52[61]'(by decide), batch89[61]'(by decide)
]
  ears := #[]
  accepted := localKeys336.contains
  exactCore := true

private def localIndex336 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200031, 2, [1, 5, 8, 9], 30⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17902632847887, 3, [1, 4, 7, 9], 42⟩,
  ⟨17902636941847, 3, [0, 3, 7, 9], 33⟩, ⟨17901559007895, 2, [0, 2, 3, 5, 9], 31⟩, ⟨17902637072911, 3, [1, 3, 7, 9], 44⟩, ⟨17901563299343, 3, [4, 5, 8, 9], 48⟩
]

private theorem localIndexSound336 : checkSeedIndex localPlan336 localIndex336 = true :=
  index_of_summary_map localPlan336 (by decide +kernel)

private def localTags336 : Array Nat :=
  #[
  394234483825501739536061076941731931028952968119116824586, 393282670562959081934773322253687804576222444127357440008, 393857353467780515594851865976541700247076675580523184131, 6806449979859837189325165047204446925084489532248948739,
  393564078317785603681674314865075486156184584675402383366, 392899549600745884381989896264365942236129298563209891852, 393474223736557494056650931483114855523183519053415710727, 287354606081560066311764777151921316828792075216683016,
  383128269901185007643746715956015705018547164614098948, 383128269899792572141512874394710829928439754854694958, 4405930526062884770519613215808705140536134355957383214, 293339546875604255380211179034880559058412443959103497,
  670615963685688213386652868430601650680103708853665796, 772235634096460850618787307013764741082436957783654408, 287354606081560066311760018626467109864424679867154435, 383128269901188070117549145241234116220243480975114244,
  383128269899792572183050219296876765520295043776839726, 4405930526062884770576727768199125616070931538107760686, 393659859289089721714017392153592179751496095786884272137, 392516427177031049498302903351156267561077928913266741252,
  392420638898218744790140915638588285239857058839055826947, 11805115973858991541416553086979
]

private theorem localCoverage336 :
    indexedCliqueCoverage localPlan336 localIndex336 17902637072903 34977397800959 localTags336 = true := by decide +kernel

theorem localCovered336 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902637072903 x) (upper : packedSubset x 34977397800959)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan336 localIndex336 localIndexSound336
    localCoverage336 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows336 kept (equal rfl ▸ correct) noClique

private def localKeys337 : List Nat := []

private def localRows337 : List LiftReceipt := []

private theorem alignedRows337 :
    localRows337.map (fun row => row.record.core) = localKeys337 := by rfl

private def localPlan337 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide),
  batch4[15]'(by decide), batch4[16]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide),
  batch4[43]'(by decide), batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide),
  batch4[51]'(by decide), batch4[57]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch14[36]'(by decide), batch14[37]'(by decide),
  batch41[27]'(by decide)
]
  ears := #[]
  accepted := localKeys337.contains
  exactCore := true

private def localIndex337 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩,
  ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩,
  ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩,
  ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17902636941847, 3, [0, 3, 7, 9], 33⟩, ⟨17902636974607, 3, [1, 7, 9], 33⟩,
  ⟨17901559007895, 2, [0, 2, 3, 5, 9], 31⟩
]

private theorem localIndexSound337 : checkSeedIndex localPlan337 localIndex337 = true :=
  index_of_summary_map localPlan337 (by decide +kernel)

private def localTags337 : Array Nat :=
  #[
  394527839266430627272121579448822710193785787084486344721, 293348315796225260003597908577809690259351584261799939, 293357084761447755024045884403658845973667322664976388, 574789686076118716956060272991541779310580777882615812,
  393761582726987858857525222028943737655951710330684964871, 676464893549112310475654898176054978844534398349672456, 772256095007879757266989042914295879721430881860255752, 383128269899792550894309531518674011284500065781284867,
  4405930526062884770550767551557051706157680574640554030, 4405930526062884749283118831632265754369988800352227342, 392510487633440305070248956248271288491352467081171111938, 383128361311946020689437007130691620158488508031766533,
  766258003220477615411100891046554876566459479002972206, 287354697382202664153375336862625877395169919333826563, 383128269899792550894309531446064638238419682837004292, 4405930526062884770592304975687380156013873418451615790,
  4405930526062884749283119386214896244384976405063864334, 393468297346481485606722923932521856873757554967976284161, 383128361267340446903972709586058623117902603801268237, 4405930526064278567140930464319444269769506060815826990,
  287354608179224953616567554391539264620639077951606788, 9428329053157215866474571104260
]

private theorem localCoverage337 :
    indexedCliqueCoverage localPlan337 localIndex337 17902637007367 34977397866495 localTags337 = true := by decide +kernel

theorem localCovered337 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902637007367 x) (upper : packedSubset x 34977397866495)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan337 localIndex337 localIndexSound337
    localCoverage337 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows337 kept (equal rfl ▸ correct) noClique

private def localKeys338 : List Nat := [17902645297687, 17902645297719, 17902645297943, 17902662074903, 17904792781335, 17904792781367]

private def localRows338 : List LiftReceipt := [liftRows137[30]'(by decide), liftRows138[1]'(by decide), liftRows138[3]'(by decide), liftRows138[0]'(by decide), liftRows137[31]'(by decide), liftRows138[2]'(by decide)]

private theorem alignedRows338 :
    localRows338.map (fun row => row.record.core) = localKeys338 := by rfl

private def localPlan338 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[52]'(by decide), batch0[60]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[11]'(by decide), batch1[31]'(by decide),
  batch1[50]'(by decide), batch1[56]'(by decide), batch2[60]'(by decide), batch3[25]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide), batch4[27]'(by decide), batch4[34]'(by decide), batch5[16]'(by decide),
  batch5[34]'(by decide), batch5[36]'(by decide), batch6[37]'(by decide), batch6[41]'(by decide), batch6[43]'(by decide), batch6[45]'(by decide),
  batch6[46]'(by decide), batch6[50]'(by decide), batch6[55]'(by decide), batch7[40]'(by decide), batch8[49]'(by decide), batch8[51]'(by decide),
  batch9[32]'(by decide), batch9[55]'(by decide), batch14[25]'(by decide), batch14[29]'(by decide), batch14[44]'(by decide), batch14[62]'(by decide),
  batch15[20]'(by decide), batch15[28]'(by decide), batch16[18]'(by decide), batch16[41]'(by decide), batch18[7]'(by decide), batch18[21]'(by decide),
  batch20[31]'(by decide), batch20[62]'(by decide), batch28[5]'(by decide), batch28[7]'(by decide), batch28[26]'(by decide), batch28[35]'(by decide),
  batch28[44]'(by decide), batch29[16]'(by decide), batch31[8]'(by decide), batch31[20]'(by decide), batch31[63]'(by decide), batch32[2]'(by decide),
  batch32[12]'(by decide), batch33[57]'(by decide), batch34[5]'(by decide), batch34[13]'(by decide), batch36[61]'(by decide), batch37[16]'(by decide),
  batch39[14]'(by decide), batch39[25]'(by decide), batch42[45]'(by decide), batch42[55]'(by decide), batch43[30]'(by decide), batch43[50]'(by decide),
  batch45[36]'(by decide), batch45[38]'(by decide), batch46[21]'(by decide), batch46[23]'(by decide), batch46[52]'(by decide), batch47[35]'(by decide),
  batch47[53]'(by decide), batch48[2]'(by decide), batch48[7]'(by decide), batch48[19]'(by decide), batch48[23]'(by decide), batch52[17]'(by decide),
  batch52[39]'(by decide), batch52[40]'(by decide), batch52[41]'(by decide), batch52[42]'(by decide), batch52[45]'(by decide), batch52[47]'(by decide),
  batch52[63]'(by decide), batch53[0]'(by decide), batch53[3]'(by decide), batch53[30]'(by decide), batch53[34]'(by decide), batch53[35]'(by decide),
  batch53[36]'(by decide), batch53[37]'(by decide), batch53[38]'(by decide), batch53[39]'(by decide), batch53[40]'(by decide), batch53[41]'(by decide),
  batch53[45]'(by decide), batch53[46]'(by decide), batch54[8]'(by decide), batch54[19]'(by decide), batch54[29]'(by decide), batch54[37]'(by decide),
  batch54[39]'(by decide), batch54[48]'(by decide), batch55[6]'(by decide), batch58[7]'(by decide), batch58[9]'(by decide), batch58[11]'(by decide),
  batch60[26]'(by decide), batch62[36]'(by decide), batch63[50]'(by decide), batch82[22]'(by decide), batch82[26]'(by decide), batch91[54]'(by decide),
  batch91[55]'(by decide), batch91[56]'(by decide), batch92[28]'(by decide), batch92[29]'(by decide), batch92[30]'(by decide), batch92[52]'(by decide),
  batch92[61]'(by decide), batch98[39]'(by decide)
]
  ears := #[]
  accepted := localKeys338.contains
  exactCore := true

private def localIndex338 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨18451318981135, 3, [1, 4, 8], 24⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩,
  ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩,
  ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901571555983, 3, [1, 6, 8, 9], 35⟩, ⟨17901571557903, 3, [4, 6, 8, 9], 38⟩, ⟨17901571564047, 2, [0, 1, 3, 4, 8], 28⟩, ⟨17901571817999, 3, [4, 8, 9], 28⟩,
  ⟨17901572080143, 2, [1, 5, 6, 8, 9], 26⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17901605110287, 3, [1, 6, 8, 9], 31⟩, ⟨17901609304855, 3, [0, 6, 8, 9], 28⟩,
  ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17901642859287, 3, [0, 6, 8, 9], 30⟩, ⟨17902636909103, 2, [1, 3, 4, 8, 9], 29⟩, ⟨17902636909327, 3, [1, 5, 8, 9], 46⟩, ⟨17902645297679, 3, [0, 1, 3, 8], 17⟩, ⟨17902704017935, 2, [0, 1, 3, 8, 9], 23⟩,
  ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩, ⟨17903719039503, 3, [1, 8, 9], 30⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905866523159, 3, [0, 3, 8, 9], 35⟩,
  ⟨17910174073367, 3, [0, 4, 8, 9], 34⟩, ⟨17911226843671, 3, [0, 3, 6, 9], 24⟩, ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨18451327369751, 3, [0, 6, 9], 19⟩, ⟨18451335758359, 3, [0, 6, 8], 26⟩,
  ⟨18451352535575, 3, [5, 6, 8], 20⟩, ⟨18452396917271, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001083183631, 3, [6, 8, 9], 24⟩, ⟨19001091572247, 3, [0, 6, 8], 24⟩, ⟨19002144342583, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩,
  ⟨19002152731159, 3, [0, 5, 8, 9], 35⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨20100594811415, 3, [0, 6, 8, 9], 29⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22299626455575, 2, [0, 2, 3, 4, 8], 15⟩,
  ⟨26697656189495, 3, [6, 8, 9], 17⟩, ⟨26697664578071, 3, [0, 6, 8], 15⟩, ⟨17901563169495, 3, [0, 2, 3, 9], 33⟩, ⟨17901563179575, 3, [0, 4, 8, 9], 34⟩, ⟨17901563433751, 3, [0, 5, 8, 9], 32⟩, ⟨17901563953719, 3, [0, 5, 8, 9], 39⟩,
  ⟨17901571560015, 3, [1, 6, 8], 35⟩, ⟨17901571564183, 3, [0, 3, 4, 8], 39⟩, ⟨17901579944759, 3, [6, 8, 9], 28⟩, ⟨17901579948823, 3, [0, 6, 8, 9], 39⟩, ⟨17901588337175, 3, [0, 6, 8, 9], 30⟩, ⟨17901621887511, 3, [0, 6, 8, 9], 33⟩,
  ⟨17901630278423, 3, [0, 4, 5, 6], 29⟩, ⟨17901634474775, 3, [0, 6, 8, 9], 35⟩, ⟨17901638664983, 3, [0, 6, 8, 9], 35⟩, ⟨17901655441943, 3, [0, 6, 8, 9], 35⟩, ⟨17901672219159, 3, [0, 6, 8, 9], 30⟩, ⟨17902632977207, 3, [0, 1, 5, 9], 32⟩,
  ⟨17902636909239, 3, [0, 3, 8, 9], 31⟩, ⟨17902636909367, 3, [0, 3, 8, 9], 21⟩, ⟨17902636911159, 3, [0, 3, 8, 9], 36⟩, ⟨17902636913207, 3, [0, 3, 8, 9], 29⟩, ⟨17902636917303, 2, [0, 3, 4, 8, 9], 29⟩, ⟨17902636919319, 3, [0, 3, 4, 9], 30⟩,
  ⟨17902637171255, 3, [0, 5, 8, 9], 28⟩, ⟨17902637175319, 3, [0, 5, 8, 9], 40⟩, ⟨17902637433399, 3, [0, 5, 6, 9], 33⟩, ⟨17902641365783, 3, [0, 7, 8, 9], 29⟩, ⟨17902645297695, 3, [0, 1, 6, 9], 33⟩, ⟨17902645297743, 3, [1, 6, 8, 9], 42⟩,
  ⟨17902645297751, 2, [0, 3, 5, 8, 9], 31⟩, ⟨17902645297815, 3, [0, 3, 8, 9], 27⟩, ⟨17902645299735, 3, [0, 3, 8, 9], 24⟩, ⟨17902645301775, 3, [1, 6, 9], 37⟩, ⟨17902645301783, 3, [0, 3, 8, 9], 25⟩, ⟨17902645305879, 2, [0, 3, 4, 8, 9], 29⟩,
  ⟨17902645559831, 3, [0, 5, 8, 9], 28⟩, ⟨17902645821975, 3, [0, 5, 6, 9], 29⟩, ⟨17902653686551, 3, [0, 6, 9], 24⟩, ⟨17902662074895, 3, [0, 1, 6, 8], 30⟩, ⟨17902666273559, 3, [0, 5, 8, 9], 36⟩, ⟨17902670463543, 3, [0, 3, 8, 9], 21⟩,
  ⟨17902670467607, 3, [0, 3, 8, 9], 29⟩, ⟨17902678852119, 3, [0, 3, 8, 9], 17⟩, ⟨17902712406551, 3, [0, 6, 8, 9], 30⟩, ⟨17904805364247, 3, [0, 1, 3, 4], 24⟩, ⟨17904813752887, 3, [0, 5, 6, 9], 28⟩, ⟨17904817947159, 3, [0, 6, 7, 9], 33⟩,
  ⟨17910161490447, 3, [6, 8, 9], 30⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨17920894714391, 3, [0, 7, 8, 9], 31⟩, ⟨22300679225911, 3, [0, 1, 7, 9], 19⟩, ⟨22300687614487, 3, [0, 7, 8, 9], 19⟩, ⟨17902636913463, 3, [0, 3, 8, 9], 33⟩,
  ⟨17902636915351, 3, [0, 3, 4, 9], 35⟩, ⟨17902636915479, 3, [0, 3, 4, 9], 36⟩, ⟨17902645299863, 3, [0, 3, 8, 9], 35⟩, ⟨17902645301911, 3, [0, 3, 8, 9], 35⟩, ⟨17902645303831, 3, [0, 3, 8, 9], 32⟩, ⟨17902670463799, 3, [0, 5, 8, 9], 28⟩,
  ⟨17902678852375, 3, [0, 5, 8, 9], 24⟩, ⟨17902645562119, 3, [0, 7, 8, 9], 33⟩
]

private theorem localIndexSound338 : checkSeedIndex localPlan338 localIndex338 = true :=
  index_of_summary_map localPlan338 (by decide +kernel)

private def localTags338 : Array Nat :=
  #[
  1819864762097626364784643439009141756063592405925625867, 4118643150060188369397556847851211903877053527262560280, 3256601254609077359803961396739459927749028311493050415, 392516478421112026228049005392782388839349900435805175847,
  402184358428450880911568419838857144854239526839751610411, 3065036388862362878590723088447698618678211355136626745, 397209757707137322603395991564588205607203395156293320737, 1724076576459259879886682090294193165746049182567895087,
  4022860717232131899340382847367440085295850725666455571, 3160818913347881695573707498128934563172636159250464811, 396539283600412215593838868349086116230096747872242827298, 396443431016552282585641462458678405275897064573677277294,
  1245159934552346054059344553556056767462195604195250217, 395575469946942795432379572476664844388508506700429590546, 394432059847482808632988407311754132032612291772772782130, 2490341791983227017628437837893518433516408451177648160,
  397875540301906734203943100621588028114693667491516776479, 395964697062818352835189254571317783202791593532697415736, 1251162414971683361052458128693604072233902210977173578, 396443585935235223266983118340156887398744537604434362386,
  383128269901195216130658214363189289344332059329695784, 293358547736335232870078481856570395095534273040810030, 392899542385720289030010659876265377405357737361118461956, 4405930526064306130428034809017771013395130139603632206,
  766258001078234398110661583722349706062308139679682650, 399029661930269457514532326879647427326276825092691591171, 4405930526064307491417638091088028725913619766745305107, 394144784164340619481669608384109835884125371518243635205,
  383128361378880583109886365709327796724397516543496256, 383128362538483944067318991468984954782699131764015150, 574703367429107783678269315753147146660140267900567598, 2490341791983227017628437837893518433516408450903965703,
  394049042560430477952260854276084158764762857207564341340, 2394559359065967566777140790297240270102700025692819539, 399221128874068443467951814561323535503741401660454273050, 393378604991935119733227130329792135346989494209432064026,
  393282786021588431076103860339831784340620539486504484867, 6806449981041776684847288073705839956664164017760370691, 403333737390805645153708785085974958628187805933717880838, 383128269899792551393094474267182485430732102297980940,
  4405930526062884770566344204448168646250259235751133230, 438355759117
]

private theorem localCoverage338 :
    indexedCliqueCoverage localPlan338 localIndex338 17902645297671 34977406024703 localTags338 = true := by decide +kernel

theorem localCovered338 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902645297671 x) (upper : packedSubset x 34977406024703)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan338 localIndex338 localIndexSound338
    localCoverage338 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows338 kept (equal rfl ▸ correct) noClique

private def localKeys339 : List Nat := []

private def localRows339 : List LiftReceipt := []

private theorem alignedRows339 :
    localRows339.map (fun row => row.record.core) = localKeys339 := by rfl

private def localPlan339 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch6[37]'(by decide), batch6[40]'(by decide), batch14[29]'(by decide),
  batch14[30]'(by decide), batch45[33]'(by decide)
]
  ears := #[]
  accepted := localKeys339.contains
  exactCore := true

private def localIndex339 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901571555983, 3, [1, 6, 8, 9], 35⟩, ⟨17901571556887, 3, [4, 6, 8, 9], 36⟩, ⟨17902636909327, 3, [1, 5, 8, 9], 46⟩,
  ⟨17902636910095, 3, [1, 4, 8, 9], 32⟩, ⟨17901571556943, 3, [1, 6, 8, 9], 35⟩
]

private theorem localIndexSound339 : checkSeedIndex localPlan339 localIndex339 = true :=
  index_of_summary_map localPlan339 (by decide +kernel)

private def localTags339 : Array Nat :=
  #[
  383128361334242682499564579010665777935847688315338763, 4405930526064278907423297385257907733144113501173710894, 4405930526064280268552765069011761586642525618881236992, 766258001078234398053539980025465461001465196540792832,
  287354697426804154550436583145697350835643639625154563, 287354606082953884092011325696186875134655462965641220, 9679873272887626494341270415805728990042904428557500420, 4405930526064277206011462780565590416271058732698697740,
  392318925690832068984190657412529607071208761938264920064, 392318925690832068984185465115671072243580231441667526658, 373668646913
]

private theorem localCoverage339 :
    indexedCliqueCoverage localPlan339 localIndex339 17902645298695 34977406025727 localTags339 = true := by decide +kernel

theorem localCovered339 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902645298695 x) (upper : packedSubset x 34977406025727)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan339 localIndex339 localIndexSound339
    localCoverage339 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows339 kept (equal rfl ▸ correct) noClique

private def localKeys340 : List Nat := []

private def localRows340 : List LiftReceipt := []

private theorem alignedRows340 :
    localRows340.map (fun row => row.record.core) = localKeys340 := by rfl

private def localPlan340 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch5[4]'(by decide), batch5[6]'(by decide),
  batch5[7]'(by decide), batch5[9]'(by decide), batch6[23]'(by decide), batch6[37]'(by decide), batch43[11]'(by decide), batch43[13]'(by decide),
  batch43[15]'(by decide), batch44[43]'(by decide), batch45[50]'(by decide), batch45[51]'(by decide), batch45[52]'(by decide), batch52[57]'(by decide),
  batch52[59]'(by decide), batch53[43]'(by decide), batch53[44]'(by decide), batch91[43]'(by decide), batch92[9]'(by decide), batch92[13]'(by decide),
  batch92[36]'(by decide), batch92[37]'(by decide), batch92[38]'(by decide)
]
  ears := #[]
  accepted := localKeys340.contains
  exactCore := true

private def localIndex340 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298447, 3, [5, 8, 9], 33⟩,
  ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨17901571555983, 3, [1, 6, 8, 9], 35⟩, ⟨17901563298519, 3, [3, 5, 8, 9], 33⟩, ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩,
  ⟨17901563300439, 3, [3, 5, 8, 9], 33⟩, ⟨17901567492823, 3, [0, 3, 8, 9], 41⟩, ⟨17901571686999, 2, [0, 3, 5, 8, 9], 31⟩, ⟨17901571687063, 3, [0, 3, 8, 9], 41⟩, ⟨17901571695127, 2, [0, 3, 4, 8, 9], 29⟩, ⟨17902637040183, 3, [0, 7, 8, 9], 33⟩,
  ⟨17902637044239, 3, [4, 5, 6, 9], 35⟩, ⟨17902645428751, 3, [1, 6, 7, 9], 35⟩, ⟨17902645428759, 3, [0, 6, 7, 9], 29⟩, ⟨17902632852247, 3, [0, 4, 5, 9], 36⟩, ⟨17902641236759, 3, [0, 7, 8, 9], 36⟩, ⟨17902641238807, 3, [0, 5, 6, 9], 34⟩,
  ⟨17902645429015, 3, [0, 5, 6, 9], 36⟩, ⟨17902645430807, 3, [0, 7, 8, 9], 36⟩, ⟨17902645432855, 3, [0, 7, 8, 9], 33⟩
]

private theorem localIndexSound340 : checkSeedIndex localPlan340 localIndex340 = true :=
  index_of_summary_map localPlan340 (by decide +kernel)

private def localTags340 : Array Nat :=
  #[
  394809182715207421815309390421506525037045054765255032842, 4405930526062884770576730145044001044001059383081898006, 4405930526062884749283119307002449765775628990790963221, 393851421231697957821312510293192800114732844364295966740,
  383128361601859111094004317355290591448991525291626506, 4405930526064277886633311887886400446934126669787365422, 4405930526064279247679702821903697058376050841930305553, 670475568406283484678831539276535676170885057800179717,
  772238557612652651990828046654468209189724680005812232, 766258092334259150692086365691536448208503298054160387, 287354697293006489006591263065752198014252413463298051, 395288135801259728626023135869939384348560187029703229444,
  392516437407542510814623330776950097073121156494952435721, 392797830547352659252422448165514731292139399449630146662, 670475568406263046967628536818962275815957313119326211, 772251710502967764558234431868260396077115055381086216,
  766258092557260817877154941153014993372081731464855555, 287354697493706390146028452570304560995228320155303939, 393085173461265013392133012018410814897110782790584893444, 392899542293237697727474980885839684262562954274916208647,
  392995318880036903788413622959030320392368983680982712323, 766258001078214300603934711072216213507022898311200869, 287354697337601173756314090579554422406225347356131331, 287354606082952522962543641942333021635099857460789252,
  127152851615721333342073536257253773899442527535108
]

private theorem localCoverage340 :
    indexedCliqueCoverage localPlan340 localIndex340 17902645428743 34977406156799 localTags340 = true := by decide +kernel

theorem localCovered340 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902645428743 x) (upper : packedSubset x 34977406156799)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan340 localIndex340 localIndexSound340
    localCoverage340 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows340 kept (equal rfl ▸ correct) noClique

private def localKeys341 : List Nat := [17902645363223]

private def localRows341 : List LiftReceipt := [liftRows138[4]'(by decide)]

private theorem alignedRows341 :
    localRows341.map (fun row => row.record.core) = localKeys341 := by rfl

private def localPlan341 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide),
  batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide),
  batch4[26]'(by decide), batch4[27]'(by decide), batch4[57]'(by decide), batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide),
  batch4[63]'(by decide), batch5[0]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide), batch7[53]'(by decide), batch8[43]'(by decide),
  batch9[50]'(by decide), batch14[37]'(by decide), batch16[26]'(by decide), batch18[21]'(by decide), batch20[61]'(by decide), batch28[12]'(by decide),
  batch31[5]'(by decide), batch34[10]'(by decide), batch41[10]'(by decide), batch45[49]'(by decide), batch51[49]'(by decide), batch52[50]'(by decide),
  batch53[32]'(by decide), batch53[46]'(by decide), batch82[20]'(by decide), batch89[54]'(by decide), batch92[28]'(by decide), batch92[29]'(by decide),
  batch92[32]'(by decide), batch92[33]'(by decide), batch92[34]'(by decide), batch92[35]'(by decide)
]
  ears := #[]
  accepted := localKeys341.contains
  exactCore := true

private def localIndex341 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩,
  ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩,
  ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩, ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩, ⟨17901596787223, 3, [0, 3, 5, 6], 28⟩,
  ⟨17901634535959, 3, [3, 6, 8, 9], 25⟩, ⟨17902636974607, 3, [1, 7, 9], 33⟩, ⟨17903710716439, 3, [0, 5, 7, 9], 33⟩, ⟨17905866523159, 3, [0, 3, 8, 9], 35⟩, ⟨17911222714903, 3, [0, 3, 7, 9], 35⟩, ⟨18451319046679, 2, [0, 2, 6, 7, 8], 18⟩,
  ⟨19001079054871, 3, [0, 3, 8, 9], 36⟩, ⟨20100590682647, 2, [0, 3, 4, 6, 8], 16⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901571629591, 2, [0, 3, 4, 8, 9], 29⟩, ⟨17902632786455, 3, [0, 3, 4, 9], 41⟩, ⟨17902636974647, 2, [0, 3, 7, 8, 9], 30⟩,
  ⟨17902641431063, 3, [4, 5, 7, 9], 29⟩, ⟨17902645821975, 3, [0, 5, 6, 9], 29⟩, ⟨22300679291415, 3, [5, 7, 8, 9], 29⟩, ⟨17901571621783, 3, [0, 3, 8, 9], 37⟩, ⟨17902645299863, 3, [0, 3, 8, 9], 35⟩, ⟨17902645301911, 3, [0, 3, 8, 9], 35⟩,
  ⟨17902645363351, 3, [0, 3, 8, 9], 35⟩, ⟨17902645363479, 3, [0, 3, 8, 9], 43⟩, ⟨17902645365271, 3, [0, 3, 8, 9], 35⟩, ⟨17902645367319, 3, [0, 3, 8, 9], 43⟩
]

private theorem localIndexSound341 : checkSeedIndex localPlan341 localIndex341 = true :=
  index_of_summary_map localPlan341 (by decide +kernel)

private def localTags341 : Array Nat :=
  #[
  1245159935487556992208201850657653875567015003570176017, 3927078284404074068174510350563953649944489787382759442, 394815189578794999464034656103647351742463213255141294122, 396437507456909145291148139861382547165057341082790465560,
  393761616341525517468292340476034581104060442219995729936, 393665779833159180840334051967559284679033664664035131399, 383128269899792550894314210863113958524015945030238216, 4405930526062884770597500362444253039951570058701766702,
  4405930526062884749283119148572721105278475645546532905, 392702049576048541177543750339719748693503462442514911236, 293355623973434270474107621247969113260485804705648650, 383128361222749164977919091456891088964049564517400580,
  383128361200435829331812393592207224677723093652733998, 670475569723399129597298446747989189656028994038988846, 772245865254643777696602803926637229761330720658358280, 392606268604744423123896028572542474533191774361572605955,
  392899534985729511072960389867414311773774985439788339206, 293354161958879800004985085307814876706553834131619942, 383128361401148661201192578758371031029946889574154244, 383128361378841450637690457786029507484302588290334766,
  670475569723401851944502860850788966337906920141160494, 772250249112834159647969343874181291235988324823007240, 766258092512661028891928299562260781465820323769483267, 393282660332447620618452894823049809767293099021336576003,
  383128361267344190010008839909156720238584353247723621, 4405930526064278226915678808824863910308734084374134830, 4405930526064277886539850544432773549620560122199085061, 4537923530880994119681
]

private theorem localCoverage341 :
    indexedCliqueCoverage localPlan341 localIndex341 17902645363207 34977406222335 localTags341 = true := by decide +kernel

theorem localCovered341 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902645363207 x) (upper : packedSubset x 34977406222335)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan341 localIndex341 localIndexSound341
    localCoverage341 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows341 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys342 : List Nat := []

private def localRows342 : List LiftReceipt := []

private theorem alignedRows342 :
    localRows342.map (fun row => row.record.core) = localKeys342 := by rfl

private def localPlan342 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch4[39]'(by decide), batch4[43]'(by decide),
  batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide),
  batch6[41]'(by decide), batch14[36]'(by decide), batch41[27]'(by decide), batch42[58]'(by decide), batch45[41]'(by decide), batch53[42]'(by decide),
  batch92[31]'(by decide)
]
  ears := #[]
  accepted := localKeys342.contains
  exactCore := true

private def localIndex342 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200031, 2, [1, 5, 8, 9], 30⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩,
  ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩,
  ⟨17901571557903, 3, [4, 6, 8, 9], 38⟩, ⟨17902636941847, 3, [0, 3, 7, 9], 33⟩, ⟨17901559007895, 2, [0, 2, 3, 5, 9], 31⟩, ⟨17901563201103, 3, [1, 4, 5, 8], 37⟩, ⟨17901571588687, 3, [1, 6, 8, 9], 35⟩, ⟨17902645330447, 3, [1, 5, 6, 8], 31⟩,
  ⟨17902645298703, 3, [1, 6, 8, 9], 42⟩
]

private theorem localIndexSound342 : checkSeedIndex localPlan342 localIndex342 = true :=
  index_of_summary_map localPlan342 (by decide +kernel)

private def localTags342 : Array Nat :=
  #[
  394521826739436394442201797632464149719154130066032230410, 393474235428570592703873952039453676545273543235263991818, 394432042218608498578542082519092731660393793160579645443, 6806452902907713341528062700857183831089876664498520067,
  393755640260393839788979492916414506973658325651877724166, 392899552523749159043795732671738025520334567133424390158, 393665785679165730163945725019964969199664536630776561671, 287354606081560066311764777151921316828792075216683016,
  383128269901185007654131309673085360275889636544217092, 383128269899792572141513032851035858457114941942726702, 4405930526062884770519613374265030169064809543045414958, 293342469901179662384578209546081709897100117330169867,
  670615963685688553669019789369065114054711149211811844, 772235634096460850618787307013764741082436957783654408, 287354606081560066311760018626467109864424679867154435, 383128269901188750682282987118161042970302778031603716,
  383128269899792572193434813013946420777356045025345582, 4405930526062884770587112361916195271327992552241168430, 293339546652596803394904947619523376331928828900020235, 383128361200437530743646998284524542703681726768349188,
  766395473599667898170647576511853361340197376333185070, 383128269899792550894309531554941748980013743556788227, 4405930526062884770529997096472312167414157019605631022, 4405930526062884749283118514700272884198804359380865040,
  29605080284113374851195499360853287833611
]

private theorem localCoverage342 :
    indexedCliqueCoverage localPlan342 localIndex342 17902645330439 34977406058495 localTags342 = true := by decide +kernel

theorem localCovered342 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902645330439 x) (upper : packedSubset x 34977406058495)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan342 localIndex342 localIndexSound342
    localCoverage342 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows342 kept (equal rfl ▸ correct) noClique

private def localKeys343 : List Nat := []

private def localRows343 : List LiftReceipt := []

private theorem alignedRows343 :
    localRows343.map (fun row => row.record.core) = localKeys343 := by rfl

private def localPlan343 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide),
  batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[4]'(by decide), batch6[41]'(by decide), batch14[28]'(by decide),
  batch14[36]'(by decide), batch41[27]'(by decide), batch45[51]'(by decide), batch53[23]'(by decide), batch53[43]'(by decide)
]
  ears := #[]
  accepted := localKeys343.contains
  exactCore := true

private def localIndex343 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩,
  ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901571557903, 3, [4, 6, 8, 9], 38⟩, ⟨17902636909199, 2, [0, 1, 5, 8, 9], 31⟩,
  ⟨17902636941847, 3, [0, 3, 7, 9], 33⟩, ⟨17901559007895, 2, [0, 2, 3, 5, 9], 31⟩, ⟨17901571687063, 3, [0, 3, 8, 9], 41⟩, ⟨17902641136151, 2, [0, 1, 3, 7, 9], 31⟩, ⟨17902645428751, 3, [1, 6, 7, 9], 35⟩
]

private theorem localIndexSound343 : checkSeedIndex localPlan343 localIndex343 = true :=
  index_of_summary_map localPlan343 (by decide +kernel)

private def localTags343 : Array Nat :=
  #[
  293361469400164218923984234307371303303707029276393482, 383128361267340446903972709586058624271967626269163524, 383128361401144237530422606558346006004595514636238894, 670475569723400150470360693856053717922503792465018926,
  772250249268939376037683705868558207283835185146298376, 766258092423460430074374253565362078212754405098520579, 287354697516008836756393680404157669925638335526862851, 4405930526062884749282794308122011929545329925845549060,
  394138764145610311982254699806176674080254077761500483602, 393085173461265013392133012023357813819336864902653612034, 392420637436717107459237997439847959235338363113862008833, 4405930526064278226915678808824863910308716487624753223,
  287354606081592754635034545003448475268432490701983756, 383128269901185007602208341087737083985799538518392836, 4405930526062884749282794308122010821614785579515707438, 393564078317785603660370320304806101140676375788937154573,
  393085173461265013392133012023368693930352467680711348233, 393953132977582996317596344467010357529579295938116259855, 293335162259188536678803452272703818846111414969761863, 383128361111236251361359110410698986484999539678642180,
  383128361088933804750993882576845950187518423486955566, 2748592750602166992942
]

private theorem localCoverage343 :
    indexedCliqueCoverage localPlan343 localIndex343 17902645461511 34977406189567 localTags343 = true := by decide +kernel

theorem localCovered343 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902645461511 x) (upper : packedSubset x 34977406189567)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan343 localIndex343 localIndexSound343
    localCoverage343 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows343 kept (equal rfl ▸ correct) noClique

private def localKeys344 : List Nat := []

private def localRows344 : List LiftReceipt := []

private theorem alignedRows344 :
    localRows344.map (fun row => row.record.core) = localKeys344 := by rfl

private def localPlan344 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide),
  batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide),
  batch4[57]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch14[36]'(by decide), batch14[37]'(by decide), batch41[27]'(by decide),
  batch51[49]'(by decide), batch53[23]'(by decide)
]
  ears := #[]
  accepted := localKeys344.contains
  exactCore := true

private def localIndex344 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩,
  ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩,
  ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17902636941847, 3, [0, 3, 7, 9], 33⟩, ⟨17902636974607, 3, [1, 7, 9], 33⟩, ⟨17901559007895, 2, [0, 2, 3, 5, 9], 31⟩,
  ⟨17902632786455, 3, [0, 3, 4, 9], 41⟩, ⟨17902641136151, 2, [0, 1, 3, 7, 9], 31⟩
]

private theorem localIndexSound344 : checkSeedIndex localPlan344 localIndex344 = true :=
  index_of_summary_map localPlan344 (by decide +kernel)

private def localTags344 : Array Nat :=
  #[
  394432056833624871887571264555940983153526596233417326609, 293346854272287183902149081751441237256658018137014275, 293355623237509678922597057577290411417717834544709636, 574789686053817631475162728911542597663043509631713284,
  393665800294182103472974907056832639175608567256897290247, 676463432025174234374206071348477821383436562541510664, 772254633506242426364070839228254219172052523043454984, 383128269899792550894309531518673992837474517095022595,
  4405930526062884770545575175470354364264812480472350766, 4405930526062884749283118752402894314286036577633505303, 392414706662136187016601559479846231653111958292490620929, 383128361289645956055640225866082828635055010062209028,
  766258003220477275123541673249556585563321546610507822, 287354697359901918954844713721090140675496009141583875, 383128269899792550894309531446064638238138203565326340, 4405930526062884770587112599600682814121005324283412526,
  4405930526062884749283119465441849832829699369433042960, 393372516375177367553075527164096800035517046179295793163, 383128361245039361423075165506059441470646810527076370, 4405930526064278226853371246522445978766368128423362606,
  287354608179224613329008336594540973617501149854109699, 19490305692468786459375381118980
]

private theorem localCoverage344 :
    indexedCliqueCoverage localPlan344 localIndex344 17902645395975 34977406255103 localTags344 = true := by decide +kernel

theorem localCovered344 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902645395975 x) (upper : packedSubset x 34977406255103)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan344 localIndex344 localIndexSound344
    localCoverage344 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows344 kept (equal rfl ▸ correct) noClique

private def localKeys345 : List Nat := []

private def localRows345 : List LiftReceipt := []

private theorem alignedRows345 :
    localRows345.map (fun row => row.record.core) = localKeys345 := by rfl

private def localPlan345 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys345.contains
  exactCore := true

private def localIndex345 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound345 : checkSeedIndex localPlan345 localIndex345 = true :=
  index_of_summary_map localPlan345 (by decide +kernel)

private def localTags345 : Array Nat :=
  #[
  45
]

private theorem localCoverage345 :
    indexedCliqueCoverage localPlan345 localIndex345 17902634811911 34977404157951 localTags345 = true := by decide +kernel

theorem localCovered345 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902634811911 x) (upper : packedSubset x 34977404157951)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan345 localIndex345 localIndexSound345
    localCoverage345 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows345 kept (equal rfl ▸ correct) noClique

private def localKeys346 : List Nat := [17902639006231, 26698732028439]

private def localRows346 : List LiftReceipt := [liftRows138[5]'(by decide), liftRows138[6]'(by decide)]

private theorem alignedRows346 :
    localRows346.map (fun row => row.record.core) = localKeys346 := by rfl

private def localPlan346 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[52]'(by decide), batch0[60]'(by decide), batch0[61]'(by decide), batch1[11]'(by decide), batch1[20]'(by decide), batch4[11]'(by decide),
  batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide),
  batch4[27]'(by decide), batch4[28]'(by decide), batch5[4]'(by decide), batch5[6]'(by decide), batch5[7]'(by decide), batch5[9]'(by decide),
  batch5[13]'(by decide), batch5[26]'(by decide), batch5[44]'(by decide), batch5[47]'(by decide), batch5[48]'(by decide), batch5[49]'(by decide),
  batch5[51]'(by decide), batch5[52]'(by decide), batch5[53]'(by decide), batch5[56]'(by decide), batch7[46]'(by decide), batch8[32]'(by decide),
  batch9[30]'(by decide), batch14[24]'(by decide), batch14[28]'(by decide), batch14[31]'(by decide), batch14[60]'(by decide), batch16[11]'(by decide),
  batch16[28]'(by decide), batch16[31]'(by decide), batch18[10]'(by decide), batch18[13]'(by decide), batch20[11]'(by decide), batch20[57]'(by decide),
  batch20[62]'(by decide), batch28[16]'(by decide), batch30[51]'(by decide), batch30[63]'(by decide), batch34[0]'(by decide), batch37[3]'(by decide),
  batch42[45]'(by decide), batch43[11]'(by decide), batch43[15]'(by decide), batch43[56]'(by decide), batch43[60]'(by decide), batch43[61]'(by decide),
  batch43[62]'(by decide), batch47[17]'(by decide), batch48[15]'(by decide), batch52[56]'(by decide), batch53[7]'(by decide), batch53[8]'(by decide),
  batch53[10]'(by decide), batch54[15]'(by decide), batch55[4]'(by decide)
]
  ears := #[]
  accepted := localKeys346.contains
  exactCore := true

private def localIndex346 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨18451318981135, 3, [1, 4, 8], 24⟩, ⟨20100586422799, 3, [6, 8, 9], 21⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩,
  ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563175455, 3, [1, 3, 4, 8], 31⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298447, 3, [5, 8, 9], 33⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17901563429407, 3, [4, 8, 9], 32⟩, ⟨17901563691551, 2, [1, 5, 8, 9], 26⟩, ⟨17901565264439, 3, [1, 6, 8, 9], 32⟩, ⟨17901565264655, 3, [1, 6, 8, 9], 33⟩, ⟨17901565264663, 2, [0, 3, 6, 8, 9], 30⟩, ⟨17901565266447, 3, [4, 6, 8, 9], 44⟩,
  ⟨17901565268495, 3, [4, 6, 8, 9], 35⟩, ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩, ⟨17901565272599, 3, [0, 3, 4, 8], 31⟩, ⟨17901565526551, 3, [4, 8, 9], 30⟩, ⟨17901580075543, 2, [0, 3, 4, 8, 9], 25⟩, ⟨17901596721695, 3, [6, 8, 9], 32⟩,
  ⟨17901630276127, 3, [6, 8, 9], 30⟩, ⟨17902636909087, 3, [1, 6, 9], 17⟩, ⟨17902636909199, 2, [0, 1, 5, 8, 9], 31⟩, ⟨17902636910103, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902699954711, 2, [0, 6, 7, 8, 9], 23⟩, ⟨17903710650911, 3, [1, 4, 8], 26⟩,
  ⟨17903710781975, 3, [0, 5, 6, 9], 40⟩, ⟨17903712748055, 3, [1, 6, 8], 26⟩, ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩, ⟨17905856037399, 3, [3, 8, 9], 24⟩, ⟨17910153232919, 3, [0, 6, 7, 9], 32⟩, ⟨17911222649375, 3, [0, 1, 2, 9], 22⟩,
  ⟨17911226843671, 3, [0, 3, 6, 9], 24⟩, ⟨18451316883991, 3, [0, 4, 8], 24⟩, ⟨19001074795039, 2, [1, 2, 6, 8], 17⟩, ⟨19001076892183, 3, [6, 8, 9], 24⟩, ⟨20100584325655, 3, [6, 8, 9], 21⟩, ⟨22299607581207, 3, [2, 3, 8], 24⟩,
  ⟨17901563169495, 3, [0, 2, 3, 9], 33⟩, ⟨17901563298519, 3, [3, 5, 8, 9], 33⟩, ⟨17901563300439, 3, [3, 5, 8, 9], 33⟩, ⟨17901565266583, 3, [0, 6, 8, 9], 35⟩, ⟨17901561201303, 3, [3, 8, 9], 33⟩, ⟨17901561203223, 2, [0, 3, 4, 8, 9], 31⟩,
  ⟨17901565788695, 3, [5, 6, 8, 9], 42⟩, ⟨17901598818839, 3, [0, 6, 8, 9], 33⟩, ⟨17901644956183, 3, [6, 8, 9], 26⟩, ⟨17902637040159, 3, [1, 6, 7, 9], 35⟩, ⟨17902634812055, 2, [0, 1, 3, 8, 9], 31⟩, ⟨17902634813975, 2, [0, 3, 4, 8, 9], 31⟩,
  ⟨17902634942999, 3, [0, 7, 9], 19⟩, ⟨17902651589143, 3, [1, 6, 9], 16⟩, ⟨17902701920791, 2, [0, 1, 3, 8, 9], 24⟩
]

private theorem localIndexSound346 : checkSeedIndex localPlan346 localIndex346 = true :=
  index_of_summary_map localPlan346 (by decide +kernel)

private def localTags346 : Array Nat :=
  #[
  1245159935487556992208201850657653875567015003570176017, 3927078284404074068174510350563953649944489787382759442, 395868797801472157138407894039349668237989422196211777578, 4022860717232131899340382847367440085295850725936926782,
  397497097697980583687501830546310096818036205579762864189, 2490341791983227017628437837893518415069682042664521755, 392420630220509565465495720581039677319126017044656422943, 383128361512649686057499654676635145008619378563878953,
  4405930526064286734166966816052239116929548298596253742, 574789686499848528717020475850039740578346690673971222, 394336277323822391164827111861606701760551724885886894087, 676469278187828774375593248083394417702512233512370184,
  766258001078214300448166201463028585070869122027880493, 287354697449112385961039466933429558511915903196856323, 287354606082954224488608777522416546337215473636999172, 383128269901186028537578150498219543796047878231556100,
  393474252966590240674708970478711370778913587500390809646, 9775655706139396782862197771518244238075794277636767747, 392899545216240972389281141653310235161460624966237552647, 670475568406274616095288318092090049940024462468644872,
  772245864607922166939214732817265678129325646576549896, 4310154030698126778250013930422743558431888212683390979, 478972085685111491453983000340979829274495942611370083, 398065773739236723430028755779360380051430122072839421965,
  394240502289446371441291450556165799156721381302929068075, 4405930526062884770597498698652840240400480757219131396, 383128269899805481629769664397576864872559442129784884, 394623624622239657318477730749074102666627641876388315182,
  293345393038258795381598355765037177140877172532314115, 393378450072761562657517800734287924911420254523069693956, 383128361579565511825179033921487604043099230914216007, 4405930526064278227071447714580908739164648974251851822,
  4405930526064277886783888496783910448161493449672429590, 766258001078234398037966337804524062953715042854768662, 287354697449112385961039466933429355588160943183626243, 392899545216240972389280817288257515862833603754133946372,
  9775654244303248273981320220710375710806183351974887427, 293342469856578171987516963263010273351803140649582603, 383128361222741338483479909872231431348078470639779844, 6892969823227244690190905966638
]

private theorem localCoverage346 :
    indexedCliqueCoverage localPlan346 localIndex346 17902639006215 34977399865343 localTags346 = true := by decide +kernel

theorem localCovered346 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902639006215 x) (upper : packedSubset x 34977399865343)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan346 localIndex346 localIndexSound346
    localCoverage346 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows346 kept (equal rfl ▸ correct) noClique

private def localKeys347 : List Nat := []

private def localRows347 : List LiftReceipt := []

private theorem alignedRows347 :
    localRows347.map (fun row => row.record.core) = localKeys347 := by rfl

private def localPlan347 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide),
  batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide),
  batch4[26]'(by decide), batch4[27]'(by decide), batch4[57]'(by decide), batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide),
  batch4[63]'(by decide), batch5[0]'(by decide), batch5[44]'(by decide), batch5[48]'(by decide), batch5[52]'(by decide), batch5[53]'(by decide),
  batch5[56]'(by decide), batch8[43]'(by decide), batch14[2]'(by decide), batch14[6]'(by decide), batch14[31]'(by decide), batch14[37]'(by decide),
  batch14[59]'(by decide), batch16[26]'(by decide), batch18[13]'(by decide), batch20[61]'(by decide), batch28[12]'(by decide), batch30[63]'(by decide),
  batch34[0]'(by decide), batch43[56]'(by decide), batch43[58]'(by decide), batch43[59]'(by decide), batch43[62]'(by decide), batch46[37]'(by decide),
  batch53[9]'(by decide)
]
  ears := #[]
  accepted := localKeys347.contains
  exactCore := true

private def localIndex347 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩,
  ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩,
  ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901565264439, 3, [1, 6, 8, 9], 32⟩, ⟨17901565264663, 2, [0, 3, 6, 8, 9], 30⟩, ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩, ⟨17901565272599, 3, [0, 3, 4, 8], 31⟩,
  ⟨17901565526551, 3, [4, 8, 9], 30⟩, ⟨17901596787223, 3, [0, 3, 5, 6], 28⟩, ⟨17902632780375, 3, [0, 1, 3, 5], 37⟩, ⟨17902632781335, 3, [3, 4, 9], 33⟩, ⟨17902636910103, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17902636974607, 3, [1, 7, 9], 33⟩,
  ⟨17902699889175, 2, [3, 6, 7, 8, 9], 23⟩, ⟨17903710716439, 3, [0, 5, 7, 9], 33⟩, ⟨17905856037399, 3, [3, 8, 9], 24⟩, ⟨17911222714903, 3, [0, 3, 7, 9], 35⟩, ⟨18451319046679, 2, [0, 2, 6, 7, 8], 18⟩, ⟨19001076892183, 3, [6, 8, 9], 24⟩,
  ⟨20100584325655, 3, [6, 8, 9], 21⟩, ⟨17901565266583, 3, [0, 6, 8, 9], 35⟩, ⟨17901561135767, 3, [0, 3, 8, 9], 46⟩, ⟨17901561137687, 3, [0, 3, 8, 9], 33⟩, ⟨17901565788695, 3, [5, 6, 8, 9], 42⟩, ⟨17901577912855, 3, [0, 5, 6, 8], 30⟩,
  ⟨17902634877463, 3, [5, 6, 9], 17⟩
]

private theorem localIndexSound347 : checkSeedIndex localPlan347 localIndex347 = true :=
  index_of_summary_map localPlan347 (by decide +kernel)

private def localTags347 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 396341719178899679639077221797846591091693066004668612627, 394623646635997966853123062873545845504464603999579082788, 4405930526062884770597498619424677726136143043682897943,
  4405930526062884749283119544691773011847100288121901094, 394809230944739138357786477502051423820979228735517364250, 383128361490351982277681992262977366339675400079609870, 4405930526064279247767971868498789128061086910368776238,
  4405930526064280608803978208799016084245950072674193429, 670475568406283484699600647482512472420669449573371905, 772245864964734090115704703092717613548695535501901832, 766258092445764237814207165153068985308398800832036867,
  287354697404503749634272880942625077489451261294280707, 394426107059522666143196565667167335432776053579639029764, 392995343725564738413763232426625445927702640830183575565, 392414706662136187037858822734563503105848691963642445926,
  670475568406263046967628932957356995498416022489665542, 772257556621020814162560362305598704269935485177233416, 766258092624164754884581415269939465067004624497803267, 287354697582909711222517866074910971244309268041826307,
  393468297346481485606722598775198392193016593526872211460, 393282672024460719265676240457371428219111896564438863883, 393378441303751738672100291512133065045779032475317829635, 766258001078214300603935027983657344744758643312296037,
  287354697449106601160801810979550422880165331948797955, 287354606082954224400339730927324476652196937256009732, 127152851617422750368975087109398276874429631692804
]

private theorem localCoverage347 :
    indexedCliqueCoverage localPlan347 localIndex347 17902639071751 34977399799807 localTags347 = true := by decide +kernel

theorem localCovered347 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902639071751 x) (upper : packedSubset x 34977399799807)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan347 localIndex347 localIndexSound347
    localCoverage347 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows347 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys348 : List Nat := []

private def localRows348 : List LiftReceipt := []

private theorem alignedRows348 :
    localRows348.map (fun row => row.record.core) = localKeys348 := by rfl

private def localPlan348 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[57]'(by decide),
  batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch5[0]'(by decide), batch5[9]'(by decide),
  batch5[48]'(by decide), batch5[52]'(by decide), batch14[2]'(by decide), batch14[37]'(by decide), batch43[56]'(by decide), batch43[58]'(by decide),
  batch43[59]'(by decide), batch52[62]'(by decide)
]
  ears := #[]
  accepted := localKeys348.contains
  exactCore := true

private def localIndex348 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩,
  ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17901565264663, 2, [0, 3, 6, 8, 9], 30⟩, ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩, ⟨17902632780375, 3, [0, 1, 3, 5], 37⟩, ⟨17902636974607, 3, [1, 7, 9], 33⟩, ⟨17901565266583, 3, [0, 6, 8, 9], 35⟩, ⟨17901561135767, 3, [0, 3, 8, 9], 46⟩,
  ⟨17901561137687, 3, [0, 3, 8, 9], 33⟩, ⟨17902637105687, 3, [0, 3, 7, 9], 33⟩
]

private theorem localIndexSound348 : checkSeedIndex localPlan348 localIndex348 = true :=
  index_of_summary_map localPlan348 (by decide +kernel)

private def localTags348 : Array Nat :=
  #[
  293360008054632104410780392613288614929225903885713418, 383128361334247106170334551210690802960372299497078788, 383128361311945340124703165253764693409291262716149806, 670475569723400831097402098035398576214084611951558702,
  772253172406018509034703852089855819571737998106230792, 766258092468063962165637025479214331898902391162142723, 287354697516007135344559075711840297711524530627018755, 4405930526062884749282794308122011929545892862914068484,
  394426107059522666143196890111459098149893291902589931544, 392414706662136187016601235198983180439642974866479714309, 392707970120118000303859760081648439823170630405591339012, 393665803217185378134780418227626497696585148048604528711,
  293346854361490164696271574317584091897129690730856451, 293345392859852833793353370632675707072470360513183748, 574789686031518927970833631400787659637195313804869636, 393186877899641865233902904532791576662201013740751028231,
  676464893259202622894756797336090567513129403933720584, 392510487633440305070248639335632186512597433192093515784, 293339546853303510181680555893344840785763828788170760, 383128361178139848086418663589159994802218789084463108,
  383128361155833658370017305432208861383211498512515118, 2767039494688761446446
]

private theorem localCoverage348 :
    indexedCliqueCoverage localPlan348 localIndex348 17902639202823 34977399930879 localTags348 = true := by decide +kernel

theorem localCovered348 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902639202823 x) (upper : packedSubset x 34977399930879)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan348 localIndex348 localIndexSound348
    localCoverage348 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows348 kept (equal rfl ▸ correct) noClique

private def localKeys349 : List Nat := []

private def localRows349 : List LiftReceipt := []

private theorem alignedRows349 :
    localRows349.map (fun row => row.record.core) = localKeys349 := by rfl

private def localPlan349 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys349.contains
  exactCore := true

private def localIndex349 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound349 : checkSeedIndex localPlan349 localIndex349 = true :=
  index_of_summary_map localPlan349 (by decide +kernel)

private def localTags349 : Array Nat :=
  #[
  1043680002064
]

private theorem localCoverage349 :
    indexedCliqueCoverage localPlan349 localIndex349 17902639038983 34977399963647 localTags349 = true := by decide +kernel

theorem localCovered349 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902639038983 x) (upper : packedSubset x 34977399963647)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan349 localIndex349 localIndexSound349
    localCoverage349 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows349 kept (equal rfl ▸ correct) noClique

private def localKeys350 : List Nat := []

private def localRows350 : List LiftReceipt := []

private theorem alignedRows350 :
    localRows350.map (fun row => row.record.core) = localKeys350 := by rfl

private def localPlan350 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys350.contains
  exactCore := true

private def localIndex350 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound350 : checkSeedIndex localPlan350 localIndex350 = true :=
  index_of_summary_map localPlan350 (by decide +kernel)

private def localTags350 : Array Nat :=
  #[
  183
]

private theorem localCoverage350 :
    indexedCliqueCoverage localPlan350 localIndex350 17902647394823 34977408352255 localTags350 = true := by decide +kernel

theorem localCovered350 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902647394823 x) (upper : packedSubset x 34977408352255)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan350 localIndex350 localIndexSound350
    localCoverage350 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows350 kept (equal rfl ▸ correct) noClique

private def localKeys351 : List Nat := []

private def localRows351 : List LiftReceipt := []

private theorem alignedRows351 :
    localRows351.map (fun row => row.record.core) = localKeys351 := by rfl

private def localPlan351 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys351.contains
  exactCore := true

private def localIndex351 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound351 : checkSeedIndex localPlan351 localIndex351 = true :=
  index_of_summary_map localPlan351 (by decide +kernel)

private def localTags351 : Array Nat :=
  #[
  46
]

private theorem localCoverage351 :
    indexedCliqueCoverage localPlan351 localIndex351 17902095843847 34976856564263 localTags351 = true := by decide +kernel

theorem localCovered351 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095843847 x) (upper : packedSubset x 34976856564263)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan351 localIndex351 localIndexSound351
    localCoverage351 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows351 kept (equal rfl ▸ correct) noClique

private def localKeys352 : List Nat := [17902095843863, 17902112621079, 17902129398295, 17902162952727, 17904243327511, 17904260104727, 17904276881943, 17906390811159, 17906407588375, 17908538294807, 17908555072023, 17910685778455, 17910719332887, 17910752887319, 17912833262103, 17912866816535, 17919275713047, 17919342821911, 17921423196695, 17927865647639, 17930013131287, 18451851657751, 18451868434967, 18451885212183, 18453999141399, 18454015918615, 18456146625047, 18456163402263, 18458294108695, 18458310885911, 18469031526935, 19001607471639, 19001641026071, 19010197406231, 19010230960663, 20101119099415, 20650874913303, 22300142354967, 22300175909399, 22308732289559, 22308765843991, 22849898168855, 23399653982743, 23399687537175, 23408243917335, 23408277471767, 26698188866071]

private def localRows352 : List LiftReceipt := [liftRows138[7]'(by decide), liftRows139[14]'(by decide), liftRows139[3]'(by decide), liftRows139[0]'(by decide), liftRows138[25]'(by decide), liftRows139[18]'(by decide), liftRows139[12]'(by decide), liftRows138[23]'(by decide), liftRows139[16]'(by decide), liftRows138[30]'(by decide), liftRows139[20]'(by decide), liftRows138[18]'(by decide), liftRows139[8]'(by decide), liftRows139[2]'(by decide), liftRows138[28]'(by decide), liftRows139[13]'(by decide), liftRows138[16]'(by decide), liftRows139[1]'(by decide), liftRows138[27]'(by decide), liftRows138[22]'(by decide), liftRows138[29]'(by decide), liftRows138[13]'(by decide), liftRows139[15]'(by decide), liftRows139[7]'(by decide), liftRows138[26]'(by decide), liftRows139[19]'(by decide), liftRows138[24]'(by decide), liftRows139[17]'(by decide), liftRows138[31]'(by decide), liftRows139[21]'(by decide), liftRows138[17]'(by decide), liftRows138[11]'(by decide), liftRows139[5]'(by decide), liftRows138[20]'(by decide), liftRows139[10]'(by decide), liftRows138[10]'(by decide), liftRows138[15]'(by decide), liftRows138[9]'(by decide), liftRows139[4]'(by decide), liftRows138[19]'(by decide), liftRows139[9]'(by decide), liftRows138[14]'(by decide), liftRows138[12]'(by decide), liftRows139[6]'(by decide), liftRows138[21]'(by decide), liftRows139[11]'(by decide), liftRows138[8]'(by decide)]

private theorem alignedRows352 :
    localRows352.map (fun row => row.record.core) = localKeys352 := by rfl

private def localPlan352 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[0]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide), batch13[27]'(by decide),
  batch13[37]'(by decide), batch13[38]'(by decide), batch17[28]'(by decide), batch19[7]'(by decide), batch19[8]'(by decide), batch20[56]'(by decide),
  batch21[22]'(by decide), batch22[10]'(by decide), batch22[25]'(by decide), batch29[2]'(by decide), batch29[57]'(by decide), batch30[7]'(by decide),
  batch31[58]'(by decide), batch31[60]'(by decide), batch32[24]'(by decide), batch32[36]'(by decide), batch32[51]'(by decide), batch33[20]'(by decide),
  batch33[22]'(by decide), batch34[24]'(by decide), batch34[43]'(by decide), batch34[44]'(by decide), batch35[11]'(by decide), batch35[13]'(by decide),
  batch35[25]'(by decide), batch35[27]'(by decide), batch35[42]'(by decide), batch35[52]'(by decide), batch36[30]'(by decide), batch37[30]'(by decide),
  batch37[42]'(by decide), batch37[56]'(by decide), batch38[1]'(by decide), batch38[2]'(by decide), batch38[50]'(by decide), batch39[55]'(by decide),
  batch39[56]'(by decide), batch39[57]'(by decide), batch40[6]'(by decide), batch40[37]'(by decide), batch40[44]'(by decide), batch40[55]'(by decide),
  batch41[0]'(by decide), batch73[16]'(by decide), batch73[29]'(by decide), batch73[32]'(by decide), batch73[41]'(by decide), batch78[7]'(by decide),
  batch82[34]'(by decide), batch83[8]'(by decide), batch84[10]'(by decide), batch84[17]'(by decide), batch84[20]'(by decide)
]
  ears := #[]
  accepted := localKeys352.contains
  exactCore := true

private def localIndex352 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17902146175511, 3, [0, 3, 6, 9], 26⟩,
  ⟨17902179729943, 3, [0, 6, 9], 24⟩, ⟨17902196507159, 3, [0, 3, 6], 24⟩, ⟨17904310436375, 3, [4, 6, 9], 15⟩, ⟨17906424365591, 3, [0, 3, 5, 9], 27⟩, ⟨17906457920023, 3, [0, 6, 9], 24⟩, ⟨17910702555671, 3, [0, 4, 9], 26⟩,
  ⟨17914980745751, 3, [0, 3, 7, 9], 27⟩, ⟨17919292490263, 2, [0, 5, 6, 7, 9], 19⟩, ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩, ⟨18451918766615, 3, [0, 6, 8], 21⟩, ⟨18460441592343, 3, [2, 4, 7], 14⟩, ⟨18477084590615, 3, [0, 4, 7], 26⟩,
  ⟨19001624248855, 2, [0, 2, 6, 8, 9], 17⟩, ⟨19001674580503, 3, [0, 3, 6], 24⟩, ⟨19003754955287, 3, [0, 3, 7, 9], 33⟩, ⟨19005902438935, 3, [0, 3, 5, 9], 33⟩, ⟨19018787340823, 3, [3, 7, 8, 9], 19⟩, ⟨19551363285527, 3, [2, 3, 9], 17⟩,
  ⟨19559416349207, 3, [0, 3, 6], 18⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101135876631, 3, [2, 6, 9], 17⟩, ⟨20101186208279, 3, [0, 3, 4, 6], 30⟩, ⟨20102746489367, 3, [0, 1, 4], 24⟩, ⟨20103266583063, 2, [0, 1, 4, 6, 7], 16⟩,
  ⟨20104893973015, 3, [5, 6, 9], 21⟩, ⟨20105414066711, 3, [3, 6, 7], 18⟩, ⟨20109709034007, 3, [3, 4, 6], 19⟩, ⟨20118298968599, 3, [0, 3, 7, 9], 17⟩, ⟨21200630727191, 3, [0, 3, 9], 19⟩, ⟨22300159132183, 3, [4, 5, 8], 18⟩,
  ⟨22302289838615, 3, [5, 7, 8], 15⟩, ⟨22304437322263, 3, [0, 3, 5, 7], 37⟩, ⟨22317322224151, 3, [0, 3, 7, 9], 15⟩, ⟨22318932836887, 3, [0, 1, 5, 7], 21⟩, ⟨24499165610519, 3, [2, 3, 7], 19⟩, ⟨26698205643287, 3, [0, 8, 9], 17⟩,
  ⟨26698222420503, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698255974935, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26715368735255, 3, [0, 3, 8], 17⟩, ⟨27247944679959, 3, [2, 8, 9], 17⟩, ⟨27797700493847, 3, [0, 8, 9], 17⟩, ⟨28897212121623, 2, [0, 2, 3, 6, 8], 14⟩,
  ⟨31096235377175, 3, [0, 7, 8], 16⟩, ⟨18454032695831, 3, [2, 6], 22⟩, ⟨18460475146775, 3, [2, 6, 9], 22⟩, ⟨18462589075991, 3, [2, 7, 9], 19⟩, ⟨18471179010583, 3, [0, 3, 4, 9], 28⟩, ⟨19551396839943, 3, [0, 2, 3, 5], 21⟩,
  ⟨22302289838615, 3, [0, 5, 7], 21⟩, ⟨22325912158743, 3, [0, 3, 7, 9], 17⟩, ⟨22849394852375, 3, [0, 7, 8], 18⟩, ⟨22858488103447, 3, [3, 4, 7], 23⟩, ⟨22867078038039, 3, [0, 7, 9], 19⟩
]

private theorem localIndexSound352 : checkSeedIndex localPlan352 localIndex352 = true :=
  index_of_summary_map localPlan352 (by decide +kernel)

private def localTags352 : Array Nat :=
  #[
  4118643150060188369397556847851211903877053527262560280, 4022860808577380751423159418006538850927144329576120367, 4501768496800599000376476172783290821568395171683303467, 3831295942586754953228204248023100942840473649888825389,
  4118643150060188390577260178098150278584146333578952745, 4501768496800599000376152045404252797031634211921723439, 4501768587297025057723199407655533018561496790713700356, 3741479359665296805764447952136914662298199881422999556,
  3256601345618412049585351873113799973833878508998819880, 3927078375347905784798938263826650274822022596586373159, 3256601254609067491464745585943463058776356462948712490, 3927078375325604359030481422721490287907291281670799399,
  4118643150060188369397880262157595549603027312976789546, 4118643150060188369397556852826016989246425813928247343, 4501768496800599000376152050376564656211989942979657775, 4118643150060188369397556847851287186189461221146038274,
  395868743634677847421540111755676378811233108834358788143, 4022860717232131899340382847367440086444849125808934941, 4118643150060188369397879866004693222022839163381809195, 4118643150060188369397556852781286715473377347595075631,
  3735507572652208844854554576248480247942788755042336815, 4022860717232131920509700553919106087493447791103508520, 4022860717232131899340705944750292861973739861564719147, 3065036388863751552009390396798632796587244477741531179,
  396341727947977800677579832467596598261206791969046659105, 3927078375437112487483050578261143300535116104437665817, 3927078284404074089271138674080612245589357121602519082, 4501768496800599021566237270668495641704266512275800106,
  3735507572652208844849644965516108829831277167552172036, 3262539427484510673893913386001018130414992941377978408, 392324916477745553894667275902066047396892294370019508263, 4022860717232131899340382847367440085295850725933781001,
  396245946976672288827326373600540482666059251031292706859, 4118643150060188369397556847851287075507026406806261795, 395677238690633467219459128320991066061424200444515909679, 4118643150060188369397556847851211905024363068954644510,
  395677181692069611314245318377282590126386433863146668079, 4501768496800599000376152045404177442075900465640509468, 395006763212835137018892056680706689187564700927223074818, 75651252074277038264338
]

private theorem localCoverage352 :
    indexedCliqueCoverage localPlan352 localIndex352 17902095843863 34976855769623 localTags352 = true := by decide +kernel

theorem localCovered352 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095843863 x) (upper : packedSubset x 34976855769623)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan352 localIndex352 localIndexSound352
    localCoverage352 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows352 kept (equal rfl ▸ correct) noClique

private def localKeys353 : List Nat := [17902096368151, 17902129922583, 17904243851799, 17906391335447, 17919276237335]

private def localRows353 : List LiftReceipt := [liftRows139[22]'(by decide), liftRows139[26]'(by decide), liftRows139[25]'(by decide), liftRows139[24]'(by decide), liftRows139[23]'(by decide)]

private theorem alignedRows353 :
    localRows353.map (fun row => row.record.core) = localKeys353 := by rfl

private def localPlan353 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide), batch13[4]'(by decide), batch13[34]'(by decide),
  batch16[57]'(by decide), batch19[7]'(by decide), batch22[25]'(by decide), batch28[43]'(by decide), batch29[0]'(by decide), batch31[52]'(by decide),
  batch32[24]'(by decide), batch32[36]'(by decide), batch32[51]'(by decide), batch33[56]'(by decide), batch34[24]'(by decide), batch35[13]'(by decide),
  batch37[20]'(by decide), batch37[28]'(by decide), batch39[52]'(by decide), batch59[45]'(by decide), batch63[57]'(by decide), batch73[41]'(by decide)
]
  ears := #[]
  accepted := localKeys353.contains
  exactCore := true

private def localIndex353 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨17902113145367, 3, [0, 5, 9], 28⟩, ⟨17902163477015, 3, [0, 3, 6], 24⟩,
  ⟨17903740535319, 3, [0, 1, 5, 7], 23⟩, ⟨17906424365591, 3, [0, 3, 5, 9], 27⟩, ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩, ⟨18451348865559, 3, [0, 5, 8], 26⟩, ⟨18451852182039, 3, [2, 5, 7], 19⟩, ⟨19001607995927, 3, [0, 3, 5], 17⟩,
  ⟨19003754955287, 3, [0, 3, 7, 9], 33⟩, ⟨19005902438935, 3, [0, 3, 5, 9], 33⟩, ⟨19018787340823, 3, [3, 7, 8, 9], 19⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20103266583063, 2, [0, 1, 4, 6, 7], 16⟩,
  ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩, ⟨22300142879255, 3, [0, 3, 5, 7], 33⟩, ⟨26698189390359, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17908538819095, 3, [3, 5, 7, 9], 25⟩, ⟨17921423720983, 3, [3, 4, 5, 9], 17⟩, ⟨18471179010583, 3, [0, 3, 4, 9], 28⟩
]

private theorem localIndexSound353 : checkSeedIndex localPlan353 localIndex353 = true :=
  index_of_summary_map localPlan353 (by decide +kernel)

private def localTags353 : Array Nat :=
  #[
  4118643150060188369397556847851211903877053527262560280, 4501768496800599000376152050326998531583152683434115119, 4022860717232131899340382852280589787841365412485992468, 3256601254609063408045187881999143805025258830851670059,
  3741458898196344977371453301991659743602160538718044199, 3065036388863749869232708028970209551126895837628137512, 3933028148446573890661271151626424798735403396708302881, 1395178998310263434459649702614441919516683
]

private theorem localCoverage353 :
    indexedCliqueCoverage localPlan353 localIndex353 17902096368151 34976856293911 localTags353 = true := by decide +kernel

theorem localCovered353 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902096368151 x) (upper : packedSubset x 34976856293911)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan353 localIndex353 localIndexSound353
    localCoverage353 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows353 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys354 : List Nat := [17902096106007, 17902129660439, 17904243589655, 17904277144087, 17910686040599, 17910719595031, 17912833524247, 17912867078679, 22300142617111]

private def localRows354 : List LiftReceipt := [liftRows139[27]'(by decide), liftRows140[0]'(by decide), liftRows139[30]'(by decide), liftRows140[2]'(by decide), liftRows139[29]'(by decide), liftRows140[1]'(by decide), liftRows139[31]'(by decide), liftRows140[3]'(by decide), liftRows139[28]'(by decide)]

private theorem alignedRows354 :
    localRows354.map (fun row => row.record.core) = localKeys354 := by rfl

private def localPlan354 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch11[57]'(by decide),
  batch13[3]'(by decide), batch13[4]'(by decide), batch13[27]'(by decide), batch18[4]'(by decide), batch18[31]'(by decide), batch18[43]'(by decide),
  batch19[1]'(by decide), batch20[29]'(by decide), batch21[58]'(by decide), batch22[8]'(by decide), batch22[30]'(by decide), batch28[63]'(by decide),
  batch30[2]'(by decide), batch31[17]'(by decide), batch31[51]'(by decide), batch32[24]'(by decide), batch34[21]'(by decide), batch34[24]'(by decide),
  batch34[41]'(by decide), batch37[14]'(by decide), batch39[51]'(by decide), batch50[14]'(by decide), batch57[17]'(by decide), batch57[28]'(by decide),
  batch63[4]'(by decide), batch63[56]'(by decide), batch73[0]'(by decide), batch73[2]'(by decide), batch73[15]'(by decide), batch73[25]'(by decide),
  batch82[13]'(by decide), batch82[34]'(by decide), batch82[49]'(by decide), batch83[3]'(by decide), batch84[12]'(by decide), batch96[43]'(by decide)
]
  ears := #[]
  accepted := localKeys354.contains
  exactCore := true

private def localIndex354 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17902096630295, 3, [0, 3, 5, 9], 19⟩,
  ⟨17902112883223, 3, [4, 8, 9], 15⟩, ⟨17902113145367, 3, [0, 5, 9], 28⟩, ⟨17902146175511, 3, [0, 3, 6, 9], 26⟩, ⟨17905854726679, 3, [3, 4, 5, 7], 31⟩, ⟨17905870979607, 2, [0, 5, 6, 7, 9], 21⟩, ⟨17905887756823, 3, [5, 7, 8, 9], 39⟩,
  ⟨17906391073303, 3, [0, 5, 7, 9], 33⟩, ⟨17910165946903, 2, [0, 1, 4, 6, 7], 20⟩, ⟨17918755881495, 2, [0, 1, 5, 6, 7], 19⟩, ⟨17919275975191, 3, [0, 5, 7, 9], 15⟩, ⟨17927329038871, 3, [0, 1, 5, 7], 25⟩, ⟨18451851919895, 3, [2, 4, 7], 14⟩,
  ⟨18468494918167, 3, [0, 4, 5, 7], 21⟩, ⟨19001087640087, 2, [0, 2, 8, 9], 17⟩, ⟨19001607733783, 3, [3, 5, 7], 19⟩, ⟨19003754955287, 3, [0, 3, 7, 9], 33⟩, ⟨20100599267863, 3, [4, 7, 8], 19⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩,
  ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨22299622523415, 3, [0, 4, 8], 17⟩, ⟨26698189128215, 2, [0, 2, 5, 8, 9], 14⟩, ⟨17902130184727, 3, [0, 3, 5, 9], 37⟩, ⟨17904244113943, 3, [0, 5, 7, 9], 33⟩, ⟨17904260366871, 3, [4, 7, 8, 9], 31⟩,
  ⟨17919276499479, 3, [0, 5, 7, 9], 23⟩, ⟨17921423458839, 3, [0, 5, 7, 9], 25⟩, ⟨18451868697095, 3, [0, 4, 7], 20⟩, ⟨18451885474327, 3, [2, 5, 9], 22⟩, ⟨18453999403543, 3, [2, 4, 9], 19⟩, ⟨18459904983575, 3, [1, 4, 7], 19⟩,
  ⟨22300176171543, 3, [3, 5, 9], 23⟩, ⟨22302289838615, 3, [0, 5, 7], 21⟩, ⟨22308732551703, 3, [5, 7, 9], 19⟩, ⟨22317322486295, 3, [5, 7, 8, 9], 17⟩, ⟨22849898430983, 3, [0, 5, 7], 18⟩, ⟨18459904983575, 3, [0, 4, 7], 22⟩
]

private theorem localIndexSound354 : checkSeedIndex localPlan354 localIndex354 = true :=
  index_of_summary_map localPlan354 (by decide +kernel)

private def localTags354 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 4118643150060188390566874871313035382588069374998806571, 394623645173915122114072821482630352430969054214579949585, 394623643712168178287408285781256681475907343740973486100,
  4118643150060188369397556847851211905024644556817371156, 4022860717232131899340707212419026848376626354709528623, 2969248200815480501040966718027131649639612983123312683, 394527859818351401966322726393803907521363397186836037664,
  395772965586377004029698551473849074711295874157200347156, 4022860717232131899340382847367515275370878897778593815, 3927078284404074089281521683228386377717367218440699947, 2400510684900013748482110687323856953953709532153315370,
  394432062770083256667350397644375008989840886648677531674, 2969248110027757084594753172938376508040655923675402259, 5996633165334966203414576524542720297984542497636384
]

private theorem localCoverage354 :
    indexedCliqueCoverage localPlan354 localIndex354 17902096106007 34976856556055 localTags354 = true := by decide +kernel

theorem localCovered354 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902096106007 x) (upper : packedSubset x 34976856556055)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan354 localIndex354 localIndexSound354
    localCoverage354 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows354 kept (equal rfl ▸ correct) noClique

private def localKeys355 : List Nat := [17902095852055, 17902162960919, 17904243335703, 17910685786647, 17919275721239, 17927865655831, 18451851665943, 20101119107607]

private def localRows355 : List LiftReceipt := [liftRows140[4]'(by decide), liftRows140[11]'(by decide), liftRows140[10]'(by decide), liftRows140[8]'(by decide), liftRows140[7]'(by decide), liftRows140[9]'(by decide), liftRows140[6]'(by decide), liftRows140[5]'(by decide)]

private theorem alignedRows355 :
    localRows355.map (fun row => row.record.core) = localKeys355 := by rfl

private def localPlan355 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[51]'(by decide), batch1[15]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide),
  batch11[36]'(by decide), batch11[50]'(by decide), batch12[61]'(by decide), batch29[2]'(by decide), batch29[49]'(by decide), batch31[60]'(by decide),
  batch32[24]'(by decide), batch32[51]'(by decide), batch34[44]'(by decide), batch35[13]'(by decide), batch35[42]'(by decide), batch35[52]'(by decide),
  batch37[26]'(by decide), batch39[48]'(by decide), batch57[38]'(by decide), batch61[11]'(by decide), batch61[53]'(by decide), batch63[7]'(by decide),
  batch63[54]'(by decide), batch73[14]'(by decide), batch73[36]'(by decide), batch76[2]'(by decide), batch80[9]'(by decide)
]
  ears := #[]
  accepted := localKeys355.contains
  exactCore := true

private def localIndex355 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨19001070608919, 3, [0, 4, 8], 17⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17902096114199, 3, [0, 4, 7], 24⟩, ⟨17902096376343, 3, [0, 3, 5, 9], 26⟩, ⟨17902112629271, 3, [0, 4, 6, 9], 40⟩, ⟨18451918766615, 3, [0, 6, 8], 21⟩, ⟨18459904729623, 3, [0, 1, 4, 6], 21⟩, ⟨19001674580503, 3, [0, 3, 6], 24⟩,
  ⟨19003754955287, 3, [0, 3, 7, 9], 33⟩, ⟨19018787340823, 3, [3, 7, 8, 9], 19⟩, ⟨20101186208279, 3, [0, 3, 4, 6], 30⟩, ⟨20103266583063, 2, [0, 1, 4, 6, 7], 16⟩, ⟨20109709034007, 3, [3, 4, 6], 19⟩, ⟨20118298968599, 3, [0, 3, 7, 9], 17⟩,
  ⟨22300142363159, 3, [0, 4, 9], 17⟩, ⟨26698188874263, 2, [2, 3, 4, 8, 9], 14⟩, ⟨17904310444567, 3, [0, 6, 7, 9], 31⟩, ⟨17910752895511, 3, [0, 4, 6, 7], 21⟩, ⟨17912833270295, 3, [4, 6, 7, 9], 26⟩, ⟨17919342830103, 2, [0, 4, 6, 7, 9], 20⟩,
  ⟨17921423204887, 3, [0, 4, 7, 9], 22⟩, ⟨18453999149591, 3, [0, 7, 8, 9], 28⟩, ⟨18469031535127, 2, [0, 2, 4, 7, 9], 19⟩, ⟨19001607479831, 3, [2, 4, 9], 19⟩, ⟨20650874921495, 3, [0, 4, 9], 19⟩
]

private theorem localIndexSound355 : checkSeedIndex localPlan355 localIndex355 = true :=
  index_of_summary_map localPlan355 (by decide +kernel)

private def localTags355 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 3837228177621170194993570893588316834440992026140540970, 4022860717232131920572008829264106645937769776929177641, 4022860717232131899340706816252826779501110025757065259,
  4118643150060188369397879469873551854348668329649963051, 3831295851486814617344305191584618245987309596371648559, 392420657988594666994511928151163027326170447447899897897, 392612215455865668222878233785624052764327502097374248991,
  2298771171331296664365930732540998854710957624332587022, 3100208195280080076825
]

private theorem localCoverage355 :
    indexedCliqueCoverage localPlan355 localIndex355 17902095852055 34976856564247 localTags355 = true := by decide +kernel

theorem localCovered355 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095852055 x) (upper : packedSubset x 34976856564247)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan355 localIndex355 localIndexSound355
    localCoverage355 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows355 kept (equal rfl ▸ correct) noClique

private def localKeys356 : List Nat := [17902095843895, 17904243327543, 17906390811191, 17908538294839]

private def localRows356 : List LiftReceipt := [liftRows140[12]'(by decide), liftRows140[14]'(by decide), liftRows140[13]'(by decide), liftRows140[15]'(by decide)]

private theorem alignedRows356 :
    localRows356.map (fun row => row.record.core) = localKeys356 := by rfl

private def localPlan356 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[31]'(by decide), batch1[32]'(by decide), batch10[41]'(by decide), batch11[27]'(by decide), batch11[41]'(by decide), batch12[50]'(by decide),
  batch13[9]'(by decide), batch13[28]'(by decide), batch18[23]'(by decide), batch20[44]'(by decide), batch22[5]'(by decide), batch28[58]'(by decide),
  batch31[39]'(by decide), batch34[35]'(by decide), batch37[24]'(by decide), batch39[43]'(by decide), batch57[27]'(by decide)
]
  ears := #[]
  accepted := localKeys356.contains
  exactCore := true

private def localIndex356 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨17902095852087, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096368183, 3, [0, 1, 3, 9], 31⟩, ⟨17902112621111, 3, [1, 6, 9], 21⟩,
  ⟨17902129398327, 3, [0, 1, 3, 9], 39⟩, ⟨17902162952759, 3, [0, 6, 9], 24⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17910685778487, 3, [0, 1, 3, 9], 23⟩, ⟨17919275713079, 3, [0, 1, 3, 9], 23⟩, ⟨18451851657783, 3, [2, 7, 9], 21⟩,
  ⟨19001607471671, 2, [0, 3, 7, 8, 9], 17⟩, ⟨20101119099447, 2, [0, 1, 3, 6, 9], 16⟩, ⟨22300142354999, 2, [0, 1, 3, 7, 9], 15⟩, ⟨26698188866103, 3, [7, 8, 9], 28⟩, ⟨17904260104759, 3, [1, 6, 7, 9], 37⟩
]

private theorem localIndexSound356 : checkSeedIndex localPlan356 localIndex356 = true :=
  index_of_summary_map localPlan356 (by decide +kernel)

private def localTags356 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 3166771608825396473021280831500520303376924887321542697, 393378453086374162281609402767785699462260038145352859682, 392318927153203448627783109338541367256663342733987483658,
  4022860717232131899340382852291470120217052637242920974, 2400519453820637134962642243393520909976533062741065771, 5989325121931787939325597131417998947259014853885978
]

private theorem localCoverage356 :
    indexedCliqueCoverage localPlan356 localIndex356 17902095843895 34976856564279 localTags356 = true := by decide +kernel

theorem localCovered356 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095843895 x) (upper : packedSubset x 34976856564279)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan356 localIndex356 localIndexSound356
    localCoverage356 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows356 kept (equal rfl ▸ correct) noClique

private def localKeys357 : List Nat := [17902095843855, 17902095843887, 17902096105999, 17902112621071, 17902129398287, 17904243327503, 17904243327535, 17906390811151, 17906390811183, 17908538294799, 17908538294831, 17910685778447, 17910719332879, 19001607471631, 19001607471663, 19003754955279, 19003754955311, 19005902438927, 19005902438959, 19008049922575, 19008049922607]

private def localRows357 : List LiftReceipt := [liftRows140[16]'(by decide), liftRows140[29]'(by decide), liftRows140[28]'(by decide), liftRows140[27]'(by decide), liftRows140[25]'(by decide), liftRows140[21]'(by decide), liftRows141[1]'(by decide), liftRows140[19]'(by decide), liftRows140[31]'(by decide), liftRows140[23]'(by decide), liftRows141[3]'(by decide), liftRows140[18]'(by decide), liftRows140[26]'(by decide), liftRows140[17]'(by decide), liftRows140[30]'(by decide), liftRows140[22]'(by decide), liftRows141[2]'(by decide), liftRows140[20]'(by decide), liftRows141[0]'(by decide), liftRows140[24]'(by decide), liftRows141[4]'(by decide)]

private theorem alignedRows357 :
    localRows357.map (fun row => row.record.core) = localKeys357 := by rfl

private def localPlan357 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[35]'(by decide), batch0[40]'(by decide), batch0[43]'(by decide), batch0[45]'(by decide), batch1[1]'(by decide), batch1[13]'(by decide),
  batch1[22]'(by decide), batch1[25]'(by decide), batch1[30]'(by decide), batch11[25]'(by decide), batch11[26]'(by decide), batch11[40]'(by decide),
  batch11[56]'(by decide), batch12[49]'(by decide), batch13[2]'(by decide), batch13[8]'(by decide), batch13[22]'(by decide), batch13[26]'(by decide),
  batch17[23]'(by decide), batch17[26]'(by decide), batch17[27]'(by decide), batch19[0]'(by decide), batch19[5]'(by decide), batch19[6]'(by decide),
  batch20[43]'(by decide), batch20[52]'(by decide), batch20[55]'(by decide), batch21[8]'(by decide), batch21[21]'(by decide), batch27[19]'(by decide),
  batch31[50]'(by decide), batch31[57]'(by decide), batch31[59]'(by decide), batch32[43]'(by decide), batch37[23]'(by decide), batch57[26]'(by decide),
  batch59[6]'(by decide), batch63[28]'(by decide), batch63[58]'(by decide)
]
  ears := #[]
  accepted := localKeys357.contains
  exactCore := true

private def localIndex357 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095843871, 3, [1, 4, 9], 26⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902096368143, 3, [1, 2, 7, 9], 25⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨17919275713039, 3, [1, 2, 7, 9], 19⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩,
  ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨22300142354959, 3, [7, 8, 9], 14⟩, ⟨26698188866063, 3, [2, 9], 19⟩, ⟨17902096106015, 3, [1, 4, 9], 30⟩, ⟨17902096106031, 3, [1, 4, 7, 9], 39⟩, ⟨17902096368175, 2, [1, 3, 4, 5, 9], 26⟩,
  ⟨17902096630287, 3, [1, 5, 7, 9], 41⟩, ⟨17902112621103, 3, [0, 6, 9], 21⟩, ⟨17902112883215, 3, [4, 8, 9], 28⟩, ⟨17902129398319, 3, [1, 6, 7, 9], 39⟩, ⟨17902129660431, 3, [1, 2, 5, 9], 37⟩, ⟨17902146175503, 2, [1, 5, 6, 9], 24⟩,
  ⟨17904243589647, 3, [1, 2, 7, 9], 33⟩, ⟨17904260104719, 3, [6, 7, 9], 17⟩, ⟨17904276881935, 3, [1, 2, 7, 9], 33⟩, ⟨17906391073295, 3, [1, 7, 9], 21⟩, ⟨17906407588367, 3, [6, 7, 9], 21⟩, ⟨17906424365583, 3, [1, 3, 7, 9], 33⟩,
  ⟨17910685778479, 3, [1, 4, 7, 9], 39⟩, ⟨17910686040591, 3, [1, 7, 9], 21⟩, ⟨17910702555663, 2, [1, 4, 6, 7, 9], 20⟩, ⟨17912833262095, 3, [1, 2, 7, 9], 30⟩, ⟨17914980745743, 3, [1, 7, 9], 21⟩, ⟨17918772396559, 3, [5, 7, 8, 9], 25⟩,
  ⟨19001607733775, 2, [3, 5, 7, 9], 17⟩, ⟨19001624248847, 2, [2, 6, 7, 9], 17⟩, ⟨19001641026063, 2, [1, 2, 3, 5, 9], 17⟩, ⟨19010197406223, 2, [1, 2, 3, 7, 9], 17⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨17904260104751, 3, [0, 6, 7, 9], 37⟩,
  ⟨17906407588367, 3, [5, 6, 9], 25⟩, ⟨17919275713071, 3, [1, 2, 7, 9], 39⟩, ⟨17921423196687, 3, [1, 2, 7, 9], 31⟩
]

private theorem localIndexSound357 : checkSeedIndex localPlan357 localIndex357 = true :=
  index_of_summary_map localPlan357 (by decide +kernel)

private def localTags357 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 4118643150061570617473806591613697834126270083986096167, 4118643150060188369397556852767988273197288561960288303, 3927078284404074068174832655649465451239886610969919535,
  395581409489775317246015430915105349074525825400121786410, 4118643150060188369397556847851211905029148104903168006, 392803758490007943560753652376856895628453732276658241583, 395581409489775317246015430910194616928475592931615117316,
  392612227239023293383422250577364925126263044902153162758, 393085174923636393056962282852116521848472712294812287002, 4501768496800599000376152045404252464982359474130260002, 2969248110029143735302265381727145426959698608248721416,
  392899580382776706978937595053539395652294777050543226912, 395294082652224867147444620028689315057973229385150697503, 2969248110027757063384220664265423435066143515840221189, 392899580382776706978937595053539395652294777050543226912,
  1251140490774539264114931822339783903234878244349349918, 3927078284404074068174510350563953649944489787382759442, 395581409489775317246015430915105349074525825400121786410, 4501768496800599000376152045404177442079559601682190342,
  395868748109613671949415259395899385904642692652925587464, 395581409489775317246015430910194616928475592931347009560, 3166793531952074515200027068596569972029258147941650438, 4022860807819151012067496930983878409066512817056055330,
  2490341883127761017379260184972186261828432316794339371, 1245160025829271651034377272120704522613576963071148063, 1163298097254394494994
]

private theorem localCoverage357 :
    indexedCliqueCoverage localPlan357 localIndex357 17902095843855 34976856564287 localTags357 = true := by decide +kernel

theorem localCovered357 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095843855 x) (upper : packedSubset x 34976856564287)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan357 localIndex357 localIndexSound357
    localCoverage357 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows357 kept (equal rfl ▸ correct) noClique

private def localKeys358 : List Nat := [17902095844111, 17902095844119, 17902096106263, 17902096368407, 17902129398551, 17902129660695, 17904243327767, 17904243589911, 17904277144343, 17906390811407, 17906390811415, 17910685778711, 17910719333143, 17910719595287, 17912833262359, 17912833524503, 17912866816791, 17912867078935, 17919275713303, 17919276237591, 18451851658007, 18456146625303, 19001607471895, 19001641026327, 19010230960919, 22300142355223, 22308732289815, 22308765844247, 23399653982999, 23399687537431, 23408243917591, 23408277472023]

private def localRows358 : List LiftReceipt := [liftRows142[3]'(by decide), liftRows141[5]'(by decide), liftRows141[28]'(by decide), liftRows141[26]'(by decide), liftRows141[18]'(by decide), liftRows141[31]'(by decide), liftRows141[16]'(by decide), liftRows141[29]'(by decide), liftRows142[1]'(by decide), liftRows142[4]'(by decide), liftRows141[14]'(by decide), liftRows141[11]'(by decide), liftRows141[21]'(by decide), liftRows142[0]'(by decide), liftRows141[17]'(by decide), liftRows141[30]'(by decide), liftRows141[25]'(by decide), liftRows142[2]'(by decide), liftRows141[10]'(by decide), liftRows141[27]'(by decide), liftRows141[9]'(by decide), liftRows141[15]'(by decide), liftRows141[7]'(by decide), liftRows141[19]'(by decide), liftRows141[23]'(by decide), liftRows141[6]'(by decide), liftRows141[12]'(by decide), liftRows141[22]'(by decide), liftRows141[8]'(by decide), liftRows141[20]'(by decide), liftRows141[13]'(by decide), liftRows141[24]'(by decide)]

private theorem alignedRows358 :
    localRows358.map (fun row => row.record.core) = localKeys358 := by rfl

private def localPlan358 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[40]'(by decide), batch0[45]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[1]'(by decide),
  batch1[13]'(by decide), batch1[22]'(by decide), batch1[30]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide),
  batch7[21]'(by decide), batch7[26]'(by decide), batch10[13]'(by decide), batch10[14]'(by decide), batch10[15]'(by decide), batch10[43]'(by decide),
  batch11[30]'(by decide), batch11[45]'(by decide), batch12[53]'(by decide), batch12[54]'(by decide), batch13[13]'(by decide), batch13[29]'(by decide),
  batch13[34]'(by decide), batch13[38]'(by decide), batch16[4]'(by decide), batch17[13]'(by decide), batch17[58]'(by decide), batch18[2]'(by decide),
  batch18[38]'(by decide), batch19[6]'(by decide), batch19[16]'(by decide), batch20[48]'(by decide), batch21[12]'(by decide), batch21[21]'(by decide),
  batch21[44]'(by decide), batch22[15]'(by decide), batch22[25]'(by decide), batch27[19]'(by decide), batch28[43]'(by decide), batch29[0]'(by decide),
  batch29[22]'(by decide), batch29[61]'(by decide), batch30[46]'(by decide), batch31[42]'(by decide), batch31[52]'(by decide), batch32[19]'(by decide),
  batch32[36]'(by decide), batch32[51]'(by decide), batch33[51]'(by decide), batch33[56]'(by decide), batch34[24]'(by decide), batch34[37]'(by decide),
  batch34[41]'(by decide), batch35[3]'(by decide), batch35[27]'(by decide), batch35[34]'(by decide), batch35[48]'(by decide), batch36[30]'(by decide),
  batch37[20]'(by decide), batch37[23]'(by decide), batch37[28]'(by decide), batch37[46]'(by decide), batch37[63]'(by decide), batch39[8]'(by decide),
  batch39[45]'(by decide), batch49[7]'(by decide), batch50[12]'(by decide), batch57[31]'(by decide), batch60[59]'(by decide), batch61[5]'(by decide),
  batch64[7]'(by decide), batch64[27]'(by decide), batch64[28]'(by decide), batch72[53]'(by decide), batch72[59]'(by decide), batch73[1]'(by decide),
  batch73[16]'(by decide), batch73[28]'(by decide), batch76[38]'(by decide), batch78[5]'(by decide), batch81[60]'(by decide), batch82[5]'(by decide),
  batch82[11]'(by decide), batch82[29]'(by decide), batch82[45]'(by decide), batch84[11]'(by decide), batch91[20]'(by decide), batch96[38]'(by decide)
]
  ears := #[]
  accepted := localKeys358.contains
  exactCore := true

private def localIndex358 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17919275713039, 3, [1, 2, 7, 9], 19⟩,
  ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26698188866063, 3, [2, 9], 19⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17901576012567, 3, [1, 5, 6, 9], 26⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩, ⟨17902095844127, 3, [1, 4, 5, 9], 42⟩, ⟨17902095844143, 3, [0, 1, 7, 9], 39⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095852311, 2, [0, 1, 3, 4, 9], 28⟩,
  ⟨17902096106255, 3, [0, 1, 5, 9], 31⟩, ⟨17902096368399, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902112621327, 3, [5, 6, 9], 25⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩, ⟨17902129398543, 3, [3, 5, 9], 16⟩, ⟨17902162952983, 3, [0, 3, 9], 23⟩,
  ⟨17902163477015, 3, [0, 3, 6], 24⟩, ⟨17902196507159, 3, [0, 3, 6], 24⟩, ⟨17903706981143, 3, [0, 5, 7, 9], 25⟩, ⟨17904243327759, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩,
  ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17906424365583, 3, [1, 3, 7, 9], 33⟩, ⟨17908001424151, 3, [0, 3, 7, 9], 33⟩, ⟨17910685778703, 3, [3, 7, 9], 15⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17914980745743, 3, [1, 7, 9], 21⟩,
  ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩, ⟨17920886326039, 3, [0, 7, 9], 17⟩, ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩, ⟨17918772396559, 3, [5, 7, 8, 9], 25⟩, ⟨18451348865559, 3, [0, 5, 8], 26⟩, ⟨18451852182039, 3, [2, 5, 7], 19⟩,
  ⟨18453462270743, 3, [0, 7, 9], 19⟩, ⟨18468494656279, 3, [0, 7, 9], 21⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨19001607471887, 3, [1, 2, 5, 9], 29⟩, ⟨19001607995927, 3, [0, 3, 5], 17⟩, ⟨19003218084631, 3, [0, 3, 5, 9], 33⟩,
  ⟨19005902438935, 3, [0, 3, 5, 9], 33⟩, ⟨19018787340823, 3, [3, 7, 8, 9], 19⟩, ⟨20100582490903, 3, [4, 7, 8], 18⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119099671, 3, [0, 3, 6], 17⟩,
  ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨20102729712407, 2, [0, 1, 6, 7, 9], 16⟩, ⟨20105414066711, 3, [3, 6, 7], 18⟩, ⟨20109172163351, 3, [0, 3, 6, 9], 26⟩, ⟨20117762097943, 3, [0, 7, 9], 23⟩, ⟨21200630727191, 3, [0, 3, 9], 19⟩,
  ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨22300142879255, 3, [0, 3, 5, 7], 33⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22316785353495, 3, [0, 3, 7, 9], 19⟩, ⟨26697652257559, 3, [5, 8, 9], 16⟩,
  ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17902096630551, 3, [0, 3, 5, 9], 33⟩, ⟨17902129922839, 3, [0, 3, 5], 17⟩, ⟨17904276882199, 3, [0, 5, 9], 15⟩, ⟨17910686040855, 3, [0, 7, 9], 15⟩, ⟨17910719333135, 3, [3, 7, 9], 21⟩,
  ⟨17923570680335, 3, [1, 3, 7, 9], 41⟩, ⟨17919275713295, 3, [1, 5, 7, 9], 41⟩, ⟨17927865647895, 3, [0, 7, 9], 17⟩, ⟨18451348603671, 3, [5, 8, 9], 23⟩, ⟨18451851920135, 3, [5, 7, 9], 20⟩, ⟨18451885212423, 3, [0, 5, 9], 20⟩,
  ⟨18454032695831, 3, [2, 6], 22⟩, ⟨18460441592583, 3, [0, 7, 9], 20⟩, ⟨19010197406487, 3, [0, 3, 9], 15⟩, ⟨19551363285767, 3, [0, 1, 3], 19⟩, ⟨22299639300887, 3, [3, 5, 7], 19⟩, ⟨22300142617367, 3, [0, 5, 7], 15⟩,
  ⟨22300175909655, 3, [0, 3, 9], 15⟩, ⟨22301752967959, 3, [5, 7, 9], 19⟩, ⟨22308195681047, 3, [7, 8, 9], 19⟩, ⟨22849898169095, 3, [3, 5, 9], 21⟩, ⟨17902196507415, 3, [0, 5, 6], 28⟩, ⟨18178584625943, 3, [0, 5, 9], 23⟩
]

private theorem localIndexSound358 : checkSeedIndex localPlan358 localIndex358 = true :=
  index_of_summary_map localPlan358 (by decide +kernel)

private def localTags358 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 398640471259276642131894159110845185157625479014759137313, 3927078376061541519818714128776280752830599689235140661, 4118643150060188369397885095104523748158940450275393578,
  4118643150060188369397556852815137191832227795752321071, 4124584246429520906546859729910544968633124381801513007, 3166821300750810439773672522617693070696918854815907887, 3837295407477028491976057860043413522278968222724587554,
  3160818913191774778011005137689717846234506586948763689, 396347714350251182494311651949019181826958339238638583842, 4022860717232131899340708163172693700843351835767472167, 395862815783903027787250343751938729636962320691151962155,
  3735507572652208823695905105191147147352638043228409920, 4022860808844996180630261314840914663533683507464831016, 3831295851488198567231877980212158141820407518971494443, 4118643150061586270483132713557075353745581345226752041,
  3256601254609073616495431631058989512590988329494446127, 392708081285610000682683767814378992434705287417533300775, 399795829317244033916014994006390448926645798986563649570, 3735507572652208823695905100241729136406475154002939908,
  396251950916809198426328908836824916143912166666468393000, 392612250623294816910308996655092243726337387709304668199, 398832024432806749033909535716965843515073534666376613917, 400753608338170983225186157386978998002706002174330605620,
  3927078284404074068174510350563953649944489787382763533, 3262592042145582873665909939070664697337683259144470570, 395773070905773238152342410409009312786069406370505424935, 400466240487786975312935580262921060167543343539239784476,
  393180955894940511110609679541313416173602667200919638066, 3256601254607680139049466885776647250150857137326526549, 392708078362539823104702033236930932711316358965647376423, 399508482018804465996328802535505411352728816769204420642,
  393180955894940511110609679541313416172448883490217005060, 4501768496800599000376152045404252465002062774042759250, 393857365251607178764512027761225060569542241931486171147, 3256601254607680139049144342970379946981235082668605444,
  392803758490253251438995784144627481711662319441992482855, 3166865144840994239588441005353450104451147276971606050, 392899596459273815455285127666669019742089203413818998818, 3927078284404074068174510350563953651090954972865695816,
  394048930116170551106598241302897626512084109920068636694, 17652585009153
]

private theorem localCoverage358 :
    indexedCliqueCoverage localPlan358 localIndex358 17902095844103 34976856564543 localTags358 = true := by decide +kernel

theorem localCovered358 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095844103 x) (upper : packedSubset x 34976856564543)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan358 localIndex358 localIndexSound358
    localCoverage358 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows358 kept (equal rfl ▸ correct) noClique

private def localKeys359 : List Nat := [17902095843983, 17902095843991, 17902095844015, 17902095852183, 17902096368279, 17902129398423, 17902129922711, 17902162952855, 17904243327631, 17904243327663, 17906390811279, 17906390811287, 17906390811311, 17906391335575, 17908538294927, 17908538294959, 17910685778583, 17910719333015, 17919275713175, 17919276237463, 17927865647767, 19001607471759, 19001607471767, 19001607471791, 19001641026199, 19003754955407, 19003754955439, 19005902439055, 19005902439087, 19008049922703, 19008049922735, 19010197406359, 19010230960791, 20101119099543, 20101119107735, 22300142355095, 22300175909527, 22308732289687, 22308765844119, 23399653982871, 23399687537303, 23408243917463, 23408277471895]

private def localRows359 : List LiftReceipt := [liftRows143[0]'(by decide), liftRows142[5]'(by decide), liftRows143[8]'(by decide), liftRows142[30]'(by decide), liftRows142[26]'(by decide), liftRows142[18]'(by decide), liftRows142[29]'(by decide), liftRows142[17]'(by decide), liftRows143[4]'(by decide), liftRows143[12]'(by decide), liftRows143[2]'(by decide), liftRows142[16]'(by decide), liftRows143[10]'(by decide), liftRows142[28]'(by decide), liftRows143[6]'(by decide), liftRows143[14]'(by decide), liftRows142[11]'(by decide), liftRows142[22]'(by decide), liftRows142[10]'(by decide), liftRows142[27]'(by decide), liftRows142[15]'(by decide), liftRows143[1]'(by decide), liftRows142[8]'(by decide), liftRows143[9]'(by decide), liftRows142[20]'(by decide), liftRows143[5]'(by decide), liftRows143[13]'(by decide), liftRows143[3]'(by decide), liftRows143[11]'(by decide), liftRows143[7]'(by decide), liftRows143[15]'(by decide), liftRows142[13]'(by decide), liftRows142[24]'(by decide), liftRows142[7]'(by decide), liftRows142[31]'(by decide), liftRows142[6]'(by decide), liftRows142[19]'(by decide), liftRows142[12]'(by decide), liftRows142[23]'(by decide), liftRows142[9]'(by decide), liftRows142[21]'(by decide), liftRows142[14]'(by decide), liftRows142[25]'(by decide)]

private theorem alignedRows359 :
    localRows359.map (fun row => row.record.core) = localKeys359 := by rfl

private def localPlan359 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[9]'(by decide), batch0[26]'(by decide), batch0[30]'(by decide), batch0[32]'(by decide), batch0[40]'(by decide), batch0[51]'(by decide),
  batch0[54]'(by decide), batch0[57]'(by decide), batch1[0]'(by decide), batch1[7]'(by decide), batch1[22]'(by decide), batch1[24]'(by decide),
  batch1[27]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide), batch1[46]'(by decide), batch2[58]'(by decide), batch3[6]'(by decide),
  batch3[33]'(by decide), batch6[48]'(by decide), batch6[60]'(by decide), batch7[25]'(by decide), batch10[9]'(by decide), batch10[10]'(by decide),
  batch11[29]'(by decide), batch11[40]'(by decide), batch11[41]'(by decide), batch11[44]'(by decide), batch12[52]'(by decide), batch13[8]'(by decide),
  batch13[12]'(by decide), batch13[34]'(by decide), batch13[38]'(by decide), batch16[53]'(by decide), batch16[62]'(by decide), batch17[12]'(by decide),
  batch19[7]'(by decide), batch19[8]'(by decide), batch19[27]'(by decide), batch20[47]'(by decide), batch21[22]'(by decide), batch21[32]'(by decide),
  batch21[61]'(by decide), batch22[25]'(by decide), batch28[2]'(by decide), batch28[36]'(by decide), batch28[47]'(by decide), batch28[59]'(by decide),
  batch29[46]'(by decide), batch31[52]'(by decide), batch31[60]'(by decide), batch32[36]'(by decide), batch32[51]'(by decide), batch33[56]'(by decide),
  batch34[24]'(by decide), batch34[44]'(by decide), batch35[17]'(by decide), batch35[33]'(by decide), batch35[52]'(by decide), batch36[30]'(by decide),
  batch36[36]'(by decide), batch37[20]'(by decide), batch37[23]'(by decide), batch37[26]'(by decide), batch37[28]'(by decide), batch37[56]'(by decide),
  batch38[41]'(by decide), batch39[44]'(by decide), batch50[26]'(by decide), batch60[55]'(by decide), batch61[10]'(by decide), batch76[2]'(by decide),
  batch82[63]'(by decide), batch91[18]'(by decide), batch97[0]'(by decide)
]
  ears := #[]
  accepted := localKeys359.contains
  exactCore := true

private def localIndex359 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626081935, 2, [0, 1, 3, 5, 6], 22⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩,
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918738842255, 3, [1, 2, 3, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨18451314786959, 3, [2, 3, 8], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩,
  ⟨26697651995279, 2, [1, 2, 3, 8, 9], 13⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559243415, 2, [3, 4, 5, 6, 7], 27⟩,
  ⟨17901559505559, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901575758471, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17902095843999, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095844023, 3, [0, 3, 4, 5], 25⟩,
  ⟨17902096106135, 3, [3, 4, 5, 7], 29⟩, ⟨17902096368175, 2, [1, 3, 4, 5, 9], 26⟩, ⟨17902096368183, 3, [0, 1, 3, 9], 31⟩, ⟨17902096368271, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902112621207, 3, [0, 6, 9], 26⟩, ⟨17902129398319, 3, [1, 6, 7, 9], 39⟩,
  ⟨17902129398415, 3, [3, 5, 9], 26⟩, ⟨17902163477015, 3, [0, 3, 6], 24⟩, ⟨17902196507159, 3, [0, 3, 6], 24⟩, ⟨17903740011159, 3, [3, 5, 6, 9], 27⟩, ⟨17903773565591, 2, [3, 4, 5, 6, 9], 22⟩, ⟨17904243327639, 3, [0, 3, 7, 9], 25⟩,
  ⟨17906424365591, 3, [0, 3, 5, 9], 27⟩, ⟨17906457920023, 3, [0, 6, 9], 24⟩, ⟨17910148907695, 3, [0, 1, 3, 9], 35⟩, ⟨17910685778575, 3, [3, 7, 9], 26⟩, ⟨17914980745751, 3, [0, 3, 7, 9], 27⟩, ⟨17918738850455, 2, [3, 4, 5, 6, 7], 19⟩,
  ⟨17918805951127, 2, [3, 4, 5, 6, 7], 19⟩, ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩, ⟨18451315311255, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451348341399, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451381895831, 2, [2, 3, 4, 5, 6], 18⟩, ⟨18451851657879, 3, [0, 3, 9], 19⟩,
  ⟨18459904721559, 2, [0, 2, 3, 4, 7], 18⟩, ⟨19001607995927, 3, [0, 3, 5], 17⟩, ⟨19001674580503, 3, [0, 3, 6], 24⟩, ⟨19005902438935, 3, [0, 3, 5, 9], 33⟩, ⟨19018787340823, 3, [3, 7, 8, 9], 19⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩,
  ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101186208279, 3, [0, 3, 4, 6], 30⟩, ⟨20104877195927, 3, [0, 6, 7], 23⟩, ⟨20109172163223, 3, [3, 4, 6, 7], 21⟩, ⟨20118298968599, 3, [0, 3, 7, 9], 17⟩, ⟨21200630727191, 3, [0, 3, 9], 19⟩,
  ⟨22299605484207, 3, [0, 1, 3, 9], 29⟩, ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨22300142363159, 3, [0, 4, 9], 17⟩, ⟨22300142879255, 3, [0, 3, 5, 7], 33⟩, ⟨22304437322263, 3, [0, 3, 5, 7], 37⟩,
  ⟨24498628739735, 3, [0, 2, 7, 8], 21⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17902162961047, 3, [0, 3, 4, 6], 22⟩, ⟨17910685786775, 3, [3, 4, 6, 7], 21⟩, ⟨17910752887447, 3, [0, 3, 6, 7], 21⟩, ⟨19001607479831, 3, [2, 4, 9], 19⟩,
  ⟨22317322224279, 3, [0, 3, 7, 9], 17⟩, ⟨17902163477143, 3, [0, 5, 6], 33⟩, ⟨20117762621975, 2, [3, 4, 5, 7, 8], 18⟩
]

private theorem localIndexSound359 : checkSeedIndex localPlan359 localIndex359 = true :=
  index_of_summary_map localPlan359 (by decide +kernel)

private def localTags359 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 398736252230580760525823922720980542944976257641663823905, 4501768588701972005230628665572283896945374995247988778, 397880246428968808309626421397152151095896697100220174403,
  4501768587520032509708505639070814789855137145138647092, 396826633820917010260439484034384791357047233294854852622, 3166828608325899329873793196151127246623494315815993383, 396826625052845217516129330847832461509811192272521723938,
  4118643150060188369397556847851211903877071158372732971, 2969248201573714345130565037921408412410220323054747695, 4501768588701972005230628665572207858305500304686252064, 396635067494985801655958063270530510884706087554430406723,
  393659860751462485647546451383806580215384990415715438600, 393091158402997072808170058250960067179668820785084567606, 3735507572652208823695905100241729136408445508904882212, 396539293830788454822877075526014809880263976145316806696,
  392899594998775716082277952203753014152881983529658351655, 397209756245748283006295377293771086231646510442690510881, 3831295851486814617343983044943418235209708513660702764, 397976011323353500608346272905126478967082581477789663273,
  2394559359065967588102229779488513243686263356146585644, 398736252230579358222158687514733286963066812807864320026, 395677186168410385171807289724480023490640836674294779967, 1819864762099024265870544065891614016731527743306465311,
  2298771080231360411963249405660247431390681280865042456, 4501768496800599000376152045404177440928872420400037913, 392995324816585892172326197001009146208583358960593932300, 393282745190128227439603014006068431877214605643224256551,
  3160818913303267955047780482325485217368904740312317993, 4022860807908363520788662397261137567160236337906778146, 3831295851486814638648299677520782110287062569015246891, 393468298808852865271552191755592522746206006985307586601,
  1251144875011846738034206614160110372133318428856029246, 3927078284404074068174510350563953649944489787382759442, 398071720589688935964459417648968768545933285430454321194, 4501768496800599000376152045404177442083500264241303562,
  392995324816585891491761463159132219281834144097057378316, 398071720589688935964459417644053200216988122628625535014, 3166813992305976153035202157063210689975870147049099274, 4022860807908362840223928555384210640411021474370355234,
  394719370608470612573003746354054211640464644739460694059, 17686944026624
]

private theorem localCoverage359 :
    indexedCliqueCoverage localPlan359 localIndex359 17902095843975 34976856564415 localTags359 = true := by decide +kernel

theorem localCovered359 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095843975 x) (upper : packedSubset x 34976856564415)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan359 localIndex359 localIndexSound359
    localCoverage359 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows359 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys360 : List Nat := [17902095844239, 17902095844247, 17902096368535, 17902129398679, 17910685778839, 17910719333271, 17919275713431, 17919276237719, 19001607472023, 19001641026455, 19010197406615, 19010230961047, 22300142355351, 22300175909783, 22308732289943, 22308765844375, 23399653983127, 23399687537559, 23408243917719, 23408277472151]

private def localRows360 : List LiftReceipt := [liftRows144[3]'(by decide), liftRows143[16]'(by decide), liftRows144[1]'(by decide), liftRows143[25]'(by decide), liftRows143[21]'(by decide), liftRows143[29]'(by decide), liftRows143[20]'(by decide), liftRows144[2]'(by decide), liftRows143[18]'(by decide), liftRows143[27]'(by decide), liftRows143[23]'(by decide), liftRows143[31]'(by decide), liftRows143[17]'(by decide), liftRows143[26]'(by decide), liftRows143[22]'(by decide), liftRows143[30]'(by decide), liftRows143[19]'(by decide), liftRows143[28]'(by decide), liftRows143[24]'(by decide), liftRows144[0]'(by decide)]

private theorem alignedRows360 :
    localRows360.map (fun row => row.record.core) = localKeys360 := by rfl

private def localPlan360 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[9]'(by decide), batch0[26]'(by decide), batch0[32]'(by decide), batch0[40]'(by decide), batch0[54]'(by decide), batch0[57]'(by decide),
  batch1[0]'(by decide), batch1[7]'(by decide), batch1[22]'(by decide), batch1[27]'(by decide), batch1[33]'(by decide), batch1[50]'(by decide),
  batch2[60]'(by decide), batch6[50]'(by decide), batch10[9]'(by decide), batch10[14]'(by decide), batch10[15]'(by decide), batch11[44]'(by decide),
  batch13[12]'(by decide), batch15[21]'(by decide), batch15[22]'(by decide), batch18[2]'(by decide), batch18[38]'(by decide), batch20[47]'(by decide),
  batch27[30]'(by decide), batch31[42]'(by decide), batch31[52]'(by decide), batch32[51]'(by decide), batch34[24]'(by decide), batch34[37]'(by decide),
  batch35[33]'(by decide), batch35[48]'(by decide), batch36[30]'(by decide), batch37[20]'(by decide), batch37[23]'(by decide), batch37[28]'(by decide),
  batch37[63]'(by decide), batch38[56]'(by decide), batch39[44]'(by decide), batch50[12]'(by decide), batch50[21]'(by decide), batch58[62]'(by decide),
  batch58[63]'(by decide), batch64[15]'(by decide), batch76[42]'(by decide), batch96[62]'(by decide)
]
  ears := #[]
  accepted := localKeys360.contains
  exactCore := true

private def localIndex360 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901626081935, 2, [0, 1, 3, 5, 6], 22⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918738842255, 3, [1, 2, 3, 9], 25⟩,
  ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨18451314786959, 3, [2, 3, 8], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26697651995279, 2, [1, 2, 3, 8, 9], 13⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩,
  ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17902095843999, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095844143, 3, [0, 1, 7, 9], 39⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902096368271, 2, [1, 3, 5, 7, 9], 26⟩,
  ⟨17902129398415, 3, [3, 5, 9], 26⟩, ⟨17903706456975, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17910685778575, 3, [3, 7, 9], 26⟩,
  ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨19001607471887, 3, [1, 2, 5, 9], 29⟩, ⟨19001607995927, 3, [0, 3, 5], 17⟩, ⟨19018787340823, 3, [3, 7, 8, 9], 19⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119099671, 3, [0, 3, 6], 17⟩,
  ⟨20109172163223, 3, [3, 4, 6, 7], 21⟩, ⟨20117762097943, 3, [0, 7, 9], 23⟩, ⟨21200630727191, 3, [0, 3, 9], 19⟩, ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨22300142879255, 3, [0, 3, 5, 7], 33⟩,
  ⟨22316785353495, 3, [0, 3, 7, 9], 19⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17902129922839, 3, [0, 3, 5], 17⟩, ⟨17902162953111, 3, [0, 3, 9], 28⟩, ⟨17906390811535, 3, [0, 1, 5, 9], 29⟩,
  ⟨17906390811543, 3, [0, 3, 5, 9], 29⟩, ⟨17927328777111, 3, [0, 3, 7, 9], 35⟩, ⟨19018250470295, 3, [3, 7, 8, 9], 25⟩, ⟨20101119099671, 3, [0, 3, 6, 7], 33⟩
]

private theorem localIndexSound360 : checkSeedIndex localPlan360 localIndex360 = true :=
  index_of_summary_map localPlan360 (by decide +kernel)

private def localTags360 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395862823091457208707931014416919809324452898834523226145, 3741479359665289979072407991277225169240398144767332381, 3735507663796746566521608687312443608175667819097686056,
  4022860808354360708990277116781032477942442812863217704, 396156112946853415963673027166627335272621362656737951787, 395862823091455816612736786838826457243781676953770065946, 395958604062761326761578411106116703649578631418142982187,
  4124582692848106650910998569857180270429975196928053280, 395198288527562119714333175469234846465871974118938247215, 3160818821779622307883271851106640449208104347947634712, 4022860808688880415243134763339744886301790741104885794,
  395677232844626917895847455506251660025809458491526680602, 3256601254607680139049470054893476137442357281123209247, 395964559681932058095776188463355723671435230118624624679, 393857356481370814133665392427806706650453513934272794657,
  3256601254607680139049144342970379946981235082668605444, 392803759951308874206070264870467785694160993492228636711, 6006863409188360843191609221658224285255160977494039
]

private theorem localCoverage360 :
    indexedCliqueCoverage localPlan360 localIndex360 17902095844231 34976856564671 localTags360 = true := by decide +kernel

theorem localCovered360 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095844231 x) (upper : packedSubset x 34976856564671)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan360 localIndex360 localIndexSound360
    localCoverage360 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows360 kept (equal rfl ▸ correct) noClique

private def localKeys361 : List Nat := [17902095843927, 17902095844183, 17906390811223, 17906390811479]

private def localRows361 : List LiftReceipt := [liftRows144[4]'(by decide), liftRows144[6]'(by decide), liftRows144[5]'(by decide), liftRows144[7]'(by decide)]

private theorem alignedRows361 :
    localRows361.map (fun row => row.record.core) = localKeys361 := by rfl

private def localPlan361 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[36]'(by decide), batch0[40]'(by decide), batch0[45]'(by decide), batch1[0]'(by decide), batch1[1]'(by decide), batch1[13]'(by decide),
  batch1[22]'(by decide), batch1[32]'(by decide), batch2[59]'(by decide), batch6[49]'(by decide), batch8[61]'(by decide), batch10[6]'(by decide),
  batch10[7]'(by decide), batch10[8]'(by decide), batch10[11]'(by decide), batch10[12]'(by decide), batch10[16]'(by decide), batch10[42]'(by decide),
  batch11[28]'(by decide), batch11[42]'(by decide), batch11[43]'(by decide), batch12[51]'(by decide), batch13[10]'(by decide), batch13[11]'(by decide),
  batch17[10]'(by decide), batch17[11]'(by decide), batch18[57]'(by decide), batch19[7]'(by decide), batch20[45]'(by decide), batch20[46]'(by decide),
  batch21[12]'(by decide), batch21[22]'(by decide), batch21[24]'(by decide), batch27[29]'(by decide), batch31[40]'(by decide), batch31[41]'(by decide),
  batch34[24]'(by decide), batch34[36]'(by decide), batch37[25]'(by decide), batch38[55]'(by decide), batch50[7]'(by decide), batch60[52]'(by decide),
  batch61[4]'(by decide)
]
  ears := #[]
  accepted := localKeys361.contains
  exactCore := true

private def localIndex361 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095843919, 3, [1, 2, 7, 9], 15⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17919275713039, 3, [1, 2, 7, 9], 19⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩,
  ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901575750231, 3, [3, 5, 8], 26⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩, ⟨17902095843935, 2, [0, 1, 4, 5, 9], 30⟩,
  ⟨17902095843951, 2, [1, 3, 4, 5, 9], 29⟩, ⟨17902095843959, 3, [0, 3, 4, 5], 35⟩, ⟨17902095844047, 2, [0, 1, 3, 5, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844175, 3, [1, 3, 5, 9], 35⟩, ⟨17902095852103, 2, [0, 1, 3, 4, 9], 28⟩,
  ⟨17902096106063, 2, [1, 3, 5, 7, 9], 27⟩, ⟨17902096368207, 3, [0, 1, 3, 9], 29⟩, ⟨17902096368215, 3, [0, 3, 5, 9], 43⟩, ⟨17902112621135, 2, [1, 3, 6, 9], 25⟩, ⟨17902129398351, 3, [1, 2, 7, 9], 25⟩, ⟨17902129398359, 3, [3, 5, 9], 15⟩,
  ⟨17904243327567, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17904243327575, 3, [0, 2, 3, 7], 29⟩, ⟨17906390811215, 3, [1, 3, 7, 9], 33⟩, ⟨17906424365591, 3, [0, 3, 5, 9], 27⟩, ⟨17910685778511, 3, [1, 3, 7, 9], 23⟩, ⟨17910685778519, 3, [3, 7, 9], 16⟩,
  ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17914980745751, 3, [0, 3, 7, 9], 27⟩, ⟨17918738842199, 3, [0, 2, 3, 9], 25⟩, ⟨18451314786903, 3, [2, 3, 8], 28⟩, ⟨19001607471695, 2, [1, 2, 3, 7, 9], 17⟩, ⟨19001607471703, 2, [0, 2, 3, 5, 9], 17⟩,
  ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119099479, 3, [3, 7, 8], 21⟩, ⟨22300142355031, 3, [3, 5, 9], 21⟩, ⟨26697651995223, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17902129398615, 3, [0, 3, 5, 9], 47⟩, ⟨17910685778775, 3, [3, 7, 9], 23⟩,
  ⟨17910719332951, 3, [3, 7, 9], 21⟩
]

private theorem localIndexSound361 : checkSeedIndex localPlan361 localIndex361 = true :=
  index_of_summary_map localPlan361 (by decide +kernel)

private def localTags361 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 395964578681542546718595481981212008429153887045801738271, 395485668070137641040559530771523101942535867097176805413, 395868796339188615220420034610240914842415514361998151712,
  3735507572652208823695905105175430982567061583843889187, 394719408607803092864034558484828344376254381644977864744, 2298771080231360411963249405657829598193129550938443786, 395581406657067759212484969008845499505729103138064564249,
  393474217981271775122833355416771991363556596147462344709, 2969248110027757063383897408405693854028420031537418251, 395868796339902239066773014550770057827140261930189520928, 4501768496800599000376152045404177442084344796547190819,
  394240477444208431531083015801789129682497411608975118375, 389132119473375196763775982765409620609093575308808200, 305211838478
]

private theorem localCoverage361 :
    indexedCliqueCoverage localPlan361 localIndex361 17902095843911 34976856564735 localTags361 = true := by decide +kernel

theorem localCovered361 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095843911 x) (upper : packedSubset x 34976856564735)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan361 localIndex361 localIndexSound361
    localCoverage361 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows361 kept (equal rfl ▸ correct) noClique

private def localKeys362 : List Nat := [17902095847951, 17902095847959, 17902095848087, 17902095848215, 17902095848343, 17902162956823, 17904243331607, 17910685782551, 17910685782679, 17910685782807, 17910685782935, 17910752891415, 17912833266199, 17919275717143, 17919275717271, 17919342826007, 17921423200791, 17927865651735, 20101119103511, 22300142359063, 22300142359191, 22300142359319, 22300142359447, 22308732293655, 22308732293783, 22308732293911, 22308732294039]

private def localRows362 : List LiftReceipt := [liftRows144[21]'(by decide), liftRows144[8]'(by decide), liftRows144[26]'(by decide), liftRows144[22]'(by decide), liftRows144[31]'(by decide), liftRows144[18]'(by decide), liftRows144[15]'(by decide), liftRows144[12]'(by decide), liftRows144[29]'(by decide), liftRows144[24]'(by decide), liftRows145[1]'(by decide), liftRows144[20]'(by decide), liftRows144[17]'(by decide), liftRows144[11]'(by decide), liftRows144[28]'(by decide), liftRows144[19]'(by decide), liftRows144[16]'(by decide), liftRows144[14]'(by decide), liftRows144[10]'(by decide), liftRows144[9]'(by decide), liftRows144[27]'(by decide), liftRows144[23]'(by decide), liftRows145[0]'(by decide), liftRows144[13]'(by decide), liftRows144[30]'(by decide), liftRows144[25]'(by decide), liftRows145[2]'(by decide)]

private theorem alignedRows362 :
    localRows362.map (fun row => row.record.core) = localKeys362 := by rfl

private def localPlan362 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[40]'(by decide), batch0[45]'(by decide), batch0[51]'(by decide), batch1[1]'(by decide), batch1[13]'(by decide),
  batch1[22]'(by decide), batch1[24]'(by decide), batch1[30]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch1[50]'(by decide),
  batch2[60]'(by decide), batch3[2]'(by decide), batch3[9]'(by decide), batch3[30]'(by decide), batch6[50]'(by decide), batch6[57]'(by decide),
  batch10[2]'(by decide), batch10[6]'(by decide), batch10[7]'(by decide), batch10[12]'(by decide), batch10[13]'(by decide), batch10[15]'(by decide),
  batch10[32]'(by decide), batch10[33]'(by decide), batch10[34]'(by decide), batch10[35]'(by decide), batch10[36]'(by decide), batch10[37]'(by decide),
  batch10[38]'(by decide), batch10[41]'(by decide), batch10[43]'(by decide), batch10[45]'(by decide), batch11[27]'(by decide), batch11[28]'(by decide),
  batch11[34]'(by decide), batch11[35]'(by decide), batch11[42]'(by decide), batch11[48]'(by decide), batch11[49]'(by decide), batch12[51]'(by decide),
  batch12[54]'(by decide), batch12[59]'(by decide), batch12[60]'(by decide), batch13[17]'(by decide), batch13[18]'(by decide), batch15[22]'(by decide),
  batch15[32]'(by decide), batch17[12]'(by decide), batch17[18]'(by decide), batch17[42]'(by decide), batch17[43]'(by decide), batch18[40]'(by decide),
  batch18[51]'(by decide), batch18[59]'(by decide), batch18[60]'(by decide), batch20[49]'(by decide), batch21[32]'(by decide), batch27[30]'(by decide),
  batch27[35]'(by decide), batch27[36]'(by decide), batch28[50]'(by decide), batch28[60]'(by decide), batch29[2]'(by decide), batch29[24]'(by decide),
  batch29[46]'(by decide), batch29[48]'(by decide), batch29[60]'(by decide), batch31[31]'(by decide), batch31[45]'(by decide), batch31[46]'(by decide),
  batch34[37]'(by decide), batch34[44]'(by decide), batch35[3]'(by decide), batch35[5]'(by decide), batch35[33]'(by decide), batch35[34]'(by decide),
  batch35[42]'(by decide), batch35[52]'(by decide), batch36[48]'(by decide), batch37[23]'(by decide), batch38[2]'(by decide), batch38[50]'(by decide),
  batch38[56]'(by decide), batch38[62]'(by decide), batch39[44]'(by decide), batch39[45]'(by decide), batch39[47]'(by decide), batch47[0]'(by decide),
  batch47[41]'(by decide), batch48[31]'(by decide), batch48[32]'(by decide), batch48[33]'(by decide), batch50[9]'(by decide), batch50[10]'(by decide),
  batch50[23]'(by decide), batch50[24]'(by decide), batch50[27]'(by decide), batch57[12]'(by decide), batch57[33]'(by decide), batch57[37]'(by decide),
  batch59[59]'(by decide), batch60[56]'(by decide), batch61[7]'(by decide), batch61[45]'(by decide), batch62[6]'(by decide), batch62[53]'(by decide),
  batch62[56]'(by decide), batch63[30]'(by decide), batch64[18]'(by decide), batch64[32]'(by decide), batch76[31]'(by decide), batch78[61]'(by decide),
  batch78[62]'(by decide), batch82[34]'(by decide), batch82[52]'(by decide), batch83[1]'(by decide), batch91[16]'(by decide), batch96[35]'(by decide)
]
  ears := #[]
  accepted := localKeys362.contains
  exactCore := true

private def localIndex362 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17919275713039, 3, [1, 2, 7, 9], 19⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩,
  ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26698188866063, 3, [2, 9], 19⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩,
  ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩,
  ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17902095843935, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095843951, 2, [1, 3, 4, 5, 9], 29⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844127, 3, [1, 4, 5, 9], 42⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩,
  ⟨17902095847967, 3, [6, 7, 9], 30⟩, ⟨17902095847983, 3, [1, 6, 7, 9], 35⟩, ⟨17902095847991, 3, [0, 3, 4, 9], 27⟩, ⟨17902095848015, 3, [1, 3, 7, 9], 25⟩, ⟨17902095848023, 3, [0, 3, 9], 30⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩,
  ⟨17902095848207, 3, [1, 3, 7, 9], 48⟩, ⟨17902095852087, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902095852311, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902095856151, 3, [0, 4, 6], 15⟩, ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096106063, 2, [1, 3, 5, 7, 9], 27⟩,
  ⟨17902096110095, 3, [1, 7, 9], 27⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902096368207, 3, [0, 1, 3, 9], 29⟩, ⟨17902096372239, 2, [1, 5, 6, 7, 9], 26⟩, ⟨17902096372247, 3, [3, 4, 5, 9], 29⟩, ⟨17902112621135, 2, [1, 3, 6, 9], 25⟩,
  ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩, ⟨17902112625167, 2, [1, 4, 6, 7, 9], 25⟩, ⟨17902112625175, 3, [0, 3, 4, 9], 33⟩, ⟨17902129402383, 3, [1, 3, 9], 31⟩, ⟨17902129402391, 3, [0, 3, 6, 9], 20⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩,
  ⟨17903706460823, 3, [0, 7, 9], 23⟩, ⟨17904243327639, 3, [0, 3, 7, 9], 25⟩, ⟨17904243331599, 3, [1, 6, 7, 9], 30⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905887498775, 2, [0, 3, 6, 7, 9], 21⟩,
  ⟨17905921053207, 3, [0, 6, 9], 35⟩, ⟨17906390815247, 3, [1, 7, 9], 23⟩, ⟨17906390815255, 3, [0, 3, 7, 9], 41⟩, ⟨17910685782543, 3, [1, 6, 7, 9], 15⟩, ⟨17918738850455, 2, [3, 4, 5, 6, 7], 19⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩,
  ⟨18451314791063, 3, [0, 4, 9], 19⟩, ⟨18451314791191, 3, [0, 4, 6], 19⟩, ⟨18451381899799, 3, [0, 6, 8], 19⟩, ⟨18451851661847, 3, [0, 4, 9], 19⟩, ⟨18451918766615, 3, [0, 6, 8], 21⟩, ⟨18453462274583, 3, [0, 4, 9], 28⟩,
  ⟨18459904721559, 2, [0, 2, 3, 4, 7], 18⟩, ⟨18459904725527, 3, [4, 6, 7], 20⟩, ⟨18468494656151, 2, [0, 1, 3, 7, 8], 18⟩, ⟨19001137713687, 3, [0, 6, 8], 24⟩, ⟨19001607475727, 2, [1, 3, 7, 9], 17⟩, ⟨19001607475735, 3, [0, 3, 8], 19⟩,
  ⟨20101119099671, 3, [0, 3, 6], 17⟩, ⟨20101186208279, 3, [0, 3, 4, 6], 30⟩, ⟨20102729712407, 2, [0, 1, 6, 7, 9], 16⟩, ⟨20102729716247, 3, [0, 4, 6], 24⟩, ⟨20109172163223, 3, [3, 4, 6, 7], 21⟩, ⟨20109172163351, 3, [0, 3, 6, 9], 26⟩,
  ⟨20109709034007, 3, [3, 4, 6], 19⟩, ⟨20118298968599, 3, [0, 3, 7, 9], 17⟩, ⟨22299605496343, 3, [0, 4, 7, 8], 20⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨22318932836887, 3, [0, 1, 5, 7], 21⟩, ⟨24499165610519, 3, [2, 3, 7], 19⟩,
  ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨26697651999511, 3, [0, 6, 8], 15⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩, ⟨17901592531863, 3, [0, 3, 6, 9], 29⟩,
  ⟨17901626086295, 3, [0, 3, 5, 6], 26⟩, ⟨17902095848119, 3, [0, 3, 4, 9], 45⟩, ⟨17902095848271, 3, [1, 6, 7, 9], 47⟩, ⟨17902095848023, 3, [0, 3, 7, 9], 56⟩, ⟨17902129402519, 3, [0, 3, 6, 9], 36⟩, ⟨17902129402647, 3, [0, 3, 6, 9], 27⟩,
  ⟨17902162956951, 3, [3, 4, 6], 24⟩, ⟨17902162957079, 3, [0, 6, 7], 24⟩, ⟨17902162965015, 3, [0, 4, 6], 24⟩, ⟨17904243331863, 3, [0, 7, 9], 17⟩, ⟨17904276886039, 3, [0, 7, 9], 23⟩, ⟨17904310440471, 3, [0, 6, 7, 9], 31⟩,
  ⟨17910148919959, 2, [0, 3, 4, 6, 9], 21⟩, ⟨17910685790743, 3, [0, 4, 6, 9], 26⟩, ⟨17910719336983, 3, [0, 3, 6, 9], 22⟩, ⟨17912296395543, 3, [0, 6, 7, 9], 32⟩, ⟨17918738846615, 3, [0, 5, 6, 7], 25⟩, ⟨17919275717399, 3, [0, 5, 6, 7], 25⟩,
  ⟨17919275725335, 3, [4, 6, 7], 24⟩, ⟨17919275717135, 3, [1, 2, 7, 9], 31⟩, ⟨17927328780951, 3, [0, 3, 7, 9], 23⟩, ⟨17929476264471, 3, [0, 6, 7, 9], 27⟩, ⟨19009660539671, 3, [0, 3, 8, 9], 23⟩, ⟨20101119103639, 3, [0, 4, 6], 19⟩,
  ⟨20101119111703, 3, [0, 4, 6], 24⟩, ⟨22302289838615, 3, [0, 5, 7], 21⟩, ⟨22316785357463, 3, [0, 7, 8, 9], 21⟩, ⟨22317322228247, 3, [0, 3, 7], 25⟩, ⟨17902162956951, 3, [3, 4, 5, 6], 27⟩, ⟨18451851670023, 3, [0, 4, 6, 7], 30⟩
]

private theorem localIndexSound362 : checkSeedIndex localPlan362 localIndex362 = true :=
  index_of_summary_map localPlan362 (by decide +kernel)

private def localTags362 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 400747652627965837348754017987868067766566407905730297882, 3831295943478795310120438770314377720379476275926859819, 3831295851488218643860374673652412931269865274268581929,
  3741536359098888919681489256743679789644478268570206249, 3071059329369395865412000323253396824846702542729052200, 399125403441499071635146537313508235076725143202387066913, 398550711766775809043392385635282131881077190126985482303,
  398550711766775820272710494026251426172439235375336456226, 4501768496800599000376152045404177440928872420670443631, 400747652627965837348754017987868143842102040256236163160, 393276736866244629164257076230510310497586719665341140999,
  396724831371924644522555074108694309674197525648181366791, 2490341791983227017628764262917225285542444902944936040, 399125460439282409625162619907034666938005061543351287839, 4118643150060188369397556847851211905022111655693914175,
  396539207603285987715402932349531777907102417975127904289, 1819864762097626364566893633654038054986999841990512680, 4118643150060188369397556847851211903877053527262560280, 4022860717232131899340705073223581036802824407832068143,
  396060365590153844804946298972274925394966761092116713529, 2298771080231360411963252728277938891663616392460046372, 4501768496800599000376152045404177440928872420400037913, 3927078284404074089826715071824749798819665472521965653,
  397305611753702808554140400666417949012829567908368285738, 402382003232776463907039794108293882422259120081719066656, 772266326188349159050552872602888286198095217413918772, 3065036388862362857052744223633632370134420816694345731,
  400556090685359010010489431313552340904641051552852869153, 403148264157191057978733722104803157078219296618207187057, 4501768587430829528914383146504671916764543699116101703, 393570019413576540585490019729181344144922882555937296394,
  3927078284404074068174510350563953649944489787382759442, 397018186996479285521130674336238360676898376579457679402, 1245159935487556992208528038056110715978755552336416886, 3927078284404074068174510350563953649944489787382759442,
  3262694346881092556446186671368861562605973507310026794, 403052424724126590053881591892715951094727790620974776359, 395102526646321695716305862549210514070287432479471702075, 2298771080231360411963249405675888461425136141829931015,
  401136830053031023467899468860062539147456421767252873243, 5630186433463936613815616208904
]

private theorem localCoverage362 :
    indexedCliqueCoverage localPlan362 localIndex362 17902095847943 34976856568831 localTags362 = true := by decide +kernel

theorem localCovered362 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095847943 x) (upper : packedSubset x 34976856568831)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan362 localIndex362 localIndexSound362
    localCoverage362 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows362 kept (equal rfl ▸ correct) noClique

private def localKeys363 : List Nat := [17902095845911, 17902095846167, 17902095854103, 17902096108055, 17902096108311, 17902129400343, 17902129400599, 17902129662487, 17902129662743, 17906390813207, 17906390813463, 17910685780503, 17910685780759, 17910685788695, 17912833264151, 17919275715095, 18451851659799, 20101119101463, 20101119109655, 20650874915351, 22300142357015, 22300142357271]

private def localRows363 : List LiftReceipt := [liftRows145[3]'(by decide), liftRows145[18]'(by decide), liftRows145[15]'(by decide), liftRows145[13]'(by decide), liftRows145[23]'(by decide), liftRows145[12]'(by decide), liftRows145[22]'(by decide), liftRows145[14]'(by decide), liftRows145[24]'(by decide), liftRows145[10]'(by decide), liftRows145[21]'(by decide), liftRows145[9]'(by decide), liftRows145[20]'(by decide), liftRows145[17]'(by decide), liftRows145[11]'(by decide), liftRows145[8]'(by decide), liftRows145[6]'(by decide), liftRows145[5]'(by decide), liftRows145[16]'(by decide), liftRows145[7]'(by decide), liftRows145[4]'(by decide), liftRows145[19]'(by decide)]

private theorem alignedRows363 :
    localRows363.map (fun row => row.record.core) = localKeys363 := by rfl

private def localPlan363 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[30]'(by decide), batch0[34]'(by decide), batch0[39]'(by decide), batch0[40]'(by decide), batch0[45]'(by decide),
  batch0[50]'(by decide), batch0[51]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide),
  batch1[52]'(by decide), batch1[56]'(by decide), batch3[23]'(by decide), batch3[25]'(by decide), batch3[35]'(by decide), batch6[55]'(by decide),
  batch6[63]'(by decide), batch7[22]'(by decide), batch10[1]'(by decide), batch10[15]'(by decide), batch10[25]'(by decide), batch10[26]'(by decide),
  batch10[29]'(by decide), batch11[27]'(by decide), batch11[33]'(by decide), batch11[36]'(by decide), batch11[47]'(by decide), batch12[57]'(by decide),
  batch12[58]'(by decide), batch13[16]'(by decide), batch13[31]'(by decide), batch15[28]'(by decide), batch17[1]'(by decide), batch17[16]'(by decide),
  batch17[17]'(by decide), batch17[58]'(by decide), batch17[59]'(by decide), batch18[38]'(by decide), batch18[39]'(by decide), batch18[50]'(by decide),
  batch19[17]'(by decide), batch21[12]'(by decide), batch21[13]'(by decide), batch21[44]'(by decide), batch22[17]'(by decide), batch22[22]'(by decide),
  batch27[40]'(by decide), batch28[38]'(by decide), batch29[23]'(by decide), batch29[47]'(by decide), batch29[62]'(by decide), batch30[46]'(by decide),
  batch31[44]'(by decide), batch33[51]'(by decide), batch34[24]'(by decide), batch34[37]'(by decide), batch34[41]'(by decide), batch35[4]'(by decide),
  batch35[18]'(by decide), batch35[34]'(by decide), batch35[42]'(by decide), batch35[49]'(by decide), batch37[26]'(by decide), batch37[46]'(by decide),
  batch37[47]'(by decide), batch38[23]'(by decide), batch38[50]'(by decide), batch39[8]'(by decide), batch39[34]'(by decide), batch39[45]'(by decide),
  batch39[46]'(by decide), batch39[48]'(by decide), batch40[37]'(by decide), batch50[22]'(by decide), batch57[13]'(by decide), batch57[15]'(by decide),
  batch57[32]'(by decide), batch60[7]'(by decide), batch60[32]'(by decide), batch60[60]'(by decide), batch61[6]'(by decide), batch62[52]'(by decide),
  batch62[55]'(by decide), batch63[0]'(by decide), batch64[29]'(by decide), batch72[34]'(by decide), batch72[58]'(by decide), batch72[60]'(by decide),
  batch73[17]'(by decide), batch81[15]'(by decide), batch81[56]'(by decide), batch82[6]'(by decide), batch82[12]'(by decide), batch82[33]'(by decide),
  batch82[42]'(by decide), batch82[48]'(by decide), batch83[0]'(by decide)
]
  ears := #[]
  accepted := localKeys363.contains
  exactCore := true

private def localIndex363 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17902095845903, 3, [6, 7, 9], 20⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩,
  ⟨17905853942287, 3, [3, 7, 9], 24⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559507479, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩,
  ⟨17901575760407, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095845919, 2, [1, 4, 6, 7, 9], 30⟩, ⟨17902095845943, 3, [0, 3, 4, 9], 27⟩,
  ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096108047, 2, [1, 2, 4, 7, 9], 27⟩, ⟨17902096114199, 3, [0, 4, 7], 24⟩, ⟨17902096370199, 3, [0, 3, 5, 7], 41⟩, ⟨17902112623119, 2, [4, 6, 7, 9], 25⟩,
  ⟨17902112623127, 3, [0, 6, 9], 26⟩, ⟨17902129400335, 2, [1, 7, 8, 9], 24⟩, ⟨17902162954775, 3, [0, 3, 4, 6], 22⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903773567511, 3, [0, 4, 6, 9], 33⟩, ⟨17904243329551, 3, [6, 7, 9], 35⟩,
  ⟨17904243329559, 3, [0, 4, 7, 9], 14⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17905887496727, 3, [0, 3, 9], 23⟩, ⟨17905921051159, 3, [0, 6, 9], 24⟩,
  ⟨17908001425943, 2, [0, 3, 4, 7, 9], 21⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17914443876887, 3, [3, 6, 7, 9], 21⟩, ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩, ⟨17920886327831, 3, [0, 4, 7, 9], 31⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩,
  ⟨18451314797079, 3, [0, 2, 4], 19⟩, ⟨18451348343319, 3, [6, 7, 8], 20⟩, ⟨18453462272535, 2, [0, 2, 4, 6, 9], 18⟩, ⟨18459904723479, 3, [4, 6, 7], 21⟩, ⟨18468494658071, 3, [0, 7, 8], 28⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩,
  ⟨19001607473687, 3, [0, 3, 8], 19⟩, ⟨20100582490903, 3, [4, 7, 8], 18⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119099671, 3, [0, 3, 6], 17⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨20102729714199, 2, [0, 1, 4, 6, 7], 16⟩,
  ⟨20104877197847, 3, [3, 6, 7], 18⟩, ⟨20109172163351, 3, [0, 3, 6, 9], 26⟩, ⟨20109709034007, 3, [3, 4, 6], 19⟩, ⟨20117762099735, 3, [0, 3, 4, 7], 21⟩, ⟨22300142363159, 3, [0, 4, 9], 17⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩,
  ⟨22303900453399, 3, [3, 5, 9], 19⟩, ⟨22849361299991, 3, [2, 7, 8], 28⟩, ⟨24499165610519, 3, [2, 3, 7], 19⟩, ⟨26697652257559, 3, [5, 8, 9], 16⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩,
  ⟨26698188868119, 3, [2, 3, 8], 15⟩, ⟨26698188874263, 2, [2, 3, 4, 8, 9], 14⟩, ⟨27247944679959, 3, [2, 8, 9], 17⟩, ⟨17902162955031, 3, [0, 3, 9], 25⟩, ⟨17904243337751, 3, [4, 6, 7, 9], 30⟩, ⟨17904243591703, 3, [0, 4, 7, 9], 25⟩,
  ⟨17904276883991, 3, [0, 6, 7, 9], 25⟩, ⟨17910149171991, 3, [0, 4, 7, 9], 36⟩, ⟨17910182464279, 3, [0, 3, 6, 9], 22⟩, ⟨17910686042647, 3, [0, 4, 7, 9], 25⟩, ⟨17910719334935, 3, [0, 3, 6, 9], 22⟩, ⟨17919275715351, 3, [0, 3, 7, 9], 33⟩,
  ⟨17919275723287, 2, [0, 3, 4, 7, 9], 20⟩, ⟨17919275977239, 3, [0, 5, 7, 9], 21⟩, ⟨17927865649687, 3, [0, 3, 4, 7], 19⟩, ⟨18451315051271, 3, [0, 4, 7, 8], 37⟩, ⟨18451851660039, 3, [0, 3, 6, 7], 37⟩, ⟨18451851921927, 3, [4, 7, 8], 23⟩,
  ⟨18455609756183, 3, [0, 3, 6, 7], 37⟩, ⟨22299605748503, 3, [0, 4, 5, 7], 27⟩, ⟨22299639040791, 3, [0, 3, 9], 25⟩, ⟨22300142619159, 3, [0, 4, 5, 7], 27⟩, ⟨22300175911447, 3, [0, 3, 9], 20⟩, ⟨22302289840647, 3, [0, 3, 7], 21⟩,
  ⟨22308195420951, 3, [0, 3, 4, 7], 17⟩, ⟨22308732291607, 3, [0, 3, 4, 7], 20⟩, ⟨22317322226199, 3, [3, 7, 8, 9], 17⟩
]

private theorem localIndexSound363 : checkSeedIndex localPlan363 localIndex363 = true :=
  index_of_summary_map localPlan363 (by decide +kernel)

private def localTags363 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501768588813475731223281781279886449668742112216154144, 4501768496800599000376477757373213493920104936303628360, 4022860717232131920712203934410509852759660805428023368,
  4022860717232131899340708876234618957550832870472220715, 3256601346376659143175573828586637947674005660104589355, 396826682051364470229809758261184375676414517542061080615, 401424050291926699985407142688063412551073612242534535212,
  393180955894940511110609679541313416173605481839018250299, 3065036388863759737478141939171882826143294334753771615, 397497099160329660544040586818423231141878297168583983137, 2490341791983227038948334609439912039241497970720903217,
  401232580332823071588998600608640675885182951424081788959, 3160818821779622329031825673595488964774660423422447674, 397018191379958375144335113544494210455927840010867769378, 2490341791983227017628763549838374440204855009919176712,
  398454932165003648033224096621930740489873986765124010015, 3927078284404074089707291214091784191415733405558177834, 2975307586759984141441703284969300024640577806011138090, 394904982686478832588531473967152481234184963920138076192,
  1245159934552322234085963380603022026782149203887984642, 395294062282435675710356030872815959559107941647242166290, 1724076483106929646393377962420979987343489438797664285, 4022860717232131899340382847367440085295850725666455571,
  3735507665112511290578722121488139564987180474486947883, 3166879760860904145373190175337028175317211051043913768, 400753649260908172689476625426320789817228632474033520674, 3927078284404074068174510350563953651111502671935901743,
  395485673917103115283087826981787990700302266101121351722, 3735507572652208823695905100241729135252990656492146708, 399891607366258490265412966423784593420749065509772263464, 4022860717232131899340382847367440085295868219337281573,
  392516455036706723750899373429445948006527265736366161963, 76001744433810760470545
]

private theorem localCoverage363 :
    indexedCliqueCoverage localPlan363 localIndex363 17902095845895 34976856566591 localTags363 = true := by decide +kernel

theorem localCovered363 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095845895 x) (upper : packedSubset x 34976856566591)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan363 localIndex363 localIndexSound363
    localCoverage363 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows363 kept (equal rfl ▸ correct) noClique

private def localKeys364 : List Nat := [17902095846039, 17906390813335, 17919275715223, 20101119101591]

private def localRows364 : List LiftReceipt := [liftRows145[25]'(by decide), liftRows145[28]'(by decide), liftRows145[27]'(by decide), liftRows145[26]'(by decide)]

private theorem alignedRows364 :
    localRows364.map (fun row => row.record.core) = localKeys364 := by rfl

private def localPlan364 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[50]'(by decide), batch2[60]'(by decide), batch3[25]'(by decide), batch6[50]'(by decide), batch6[53]'(by decide), batch10[15]'(by decide),
  batch10[28]'(by decide), batch11[29]'(by decide), batch11[47]'(by decide), batch13[31]'(by decide), batch15[22]'(by decide), batch15[26]'(by decide),
  batch18[50]'(by decide), batch21[22]'(by decide), batch22[22]'(by decide), batch27[30]'(by decide), batch27[32]'(by decide), batch31[44]'(by decide),
  batch32[47]'(by decide), batch35[17]'(by decide), batch35[33]'(by decide), batch35[49]'(by decide), batch37[47]'(by decide), batch38[41]'(by decide),
  batch38[56]'(by decide), batch39[44]'(by decide), batch46[59]'(by decide), batch47[36]'(by decide), batch48[28]'(by decide), batch48[30]'(by decide),
  batch50[8]'(by decide), batch58[28]'(by decide), batch59[53]'(by decide), batch60[54]'(by decide), batch62[3]'(by decide), batch64[29]'(by decide),
  batch80[56]'(by decide), batch82[1]'(by decide), batch82[48]'(by decide), batch82[63]'(by decide), batch96[62]'(by decide)
]
  ears := #[]
  accepted := localKeys364.contains
  exactCore := true

private def localIndex364 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575752343, 3, [3, 6, 8], 26⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩,
  ⟨17902095846031, 3, [7, 8, 9], 33⟩, ⟨17902096106135, 3, [3, 4, 5, 7], 29⟩, ⟨17902096370199, 3, [0, 3, 5, 7], 41⟩, ⟨17902162954775, 3, [0, 3, 4, 6], 22⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩,
  ⟨17905921051159, 3, [0, 6, 9], 24⟩, ⟨17914980745751, 3, [0, 3, 7, 9], 27⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨19001607473687, 3, [0, 3, 8], 19⟩,
  ⟨19018250471959, 3, [0, 7, 8, 9], 21⟩, ⟨20104877195927, 3, [0, 6, 7], 23⟩, ⟨20109172163223, 3, [3, 4, 6, 7], 21⟩, ⟨20117762099735, 3, [0, 3, 4, 7], 21⟩, ⟨22303900453399, 3, [3, 5, 9], 19⟩, ⟨24498628739735, 3, [0, 2, 7, 8], 21⟩,
  ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17901592529815, 3, [0, 3, 5, 6], 27⟩, ⟨17901626084247, 2, [0, 3, 4, 5, 6], 24⟩, ⟨17902095846071, 3, [0, 3, 9], 31⟩, ⟨17902095846295, 3, [0, 3, 9], 15⟩,
  ⟨17902129400471, 3, [0, 3, 5, 6], 36⟩, ⟨17905853942679, 3, [0, 3, 5, 9], 41⟩, ⟨17910148909975, 3, [0, 3, 4, 7], 35⟩, ⟨17910685780631, 3, [0, 3, 4, 7], 16⟩, ⟨17918738844567, 3, [3, 5, 6, 7], 23⟩, ⟨17927865649687, 3, [0, 3, 4, 7], 19⟩,
  ⟨22299605486487, 3, [0, 3, 9], 19⟩, ⟨22300142357143, 3, [0, 3, 7], 16⟩, ⟨22308732291607, 3, [0, 3, 4, 7], 20⟩, ⟨22317322224279, 3, [0, 3, 7, 9], 17⟩, ⟨20101119099671, 3, [0, 3, 6, 7], 33⟩
]

private theorem localIndexSound364 : checkSeedIndex localPlan364 localIndex364 = true :=
  index_of_summary_map localPlan364 (by decide +kernel)

private def localTags364 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4028841272941433831590812118609045668523805909853470752, 4501768496800599000376152050334252197183556726056484907, 395964569912421218326610201049337833509376654674267410457,
  3831295851486814638528877721315625797427755926307278868, 393378454547898101038358984491317108052147118915319365673, 392899571524609883896161124893310360029279800380685811743, 3065036388862362857052744223633632370134420816694345731,
  393953179836757636411310750142907453788333465655488675873, 392803749720262192963129941112838158338418187169662373903, 4102
]

private theorem localCoverage364 :
    indexedCliqueCoverage localPlan364 localIndex364 17902095846023 34976856566719 localTags364 = true := by decide +kernel

theorem localCovered364 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095846023 x) (upper : packedSubset x 34976856566719)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan364 localIndex364 localIndexSound364
    localCoverage364 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows364 kept (equal rfl ▸ correct) noClique

private def localKeys365 : List Nat := [17902095845975]

private def localRows365 : List LiftReceipt := [liftRows145[29]'(by decide)]

private theorem alignedRows365 :
    localRows365.map (fun row => row.record.core) = localKeys365 := by rfl

private def localPlan365 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[53]'(by decide), batch2[59]'(by decide), batch3[24]'(by decide), batch3[25]'(by decide), batch6[49]'(by decide), batch6[55]'(by decide),
  batch7[61]'(by decide), batch8[61]'(by decide), batch10[8]'(by decide), batch10[12]'(by decide), batch10[27]'(by decide), batch15[24]'(by decide),
  batch17[38]'(by decide), batch21[12]'(by decide), batch21[22]'(by decide), batch21[24]'(by decide), batch27[29]'(by decide), batch31[41]'(by decide),
  batch34[36]'(by decide), batch37[25]'(by decide), batch38[55]'(by decide), batch48[29]'(by decide), batch60[52]'(by decide), batch60[53]'(by decide)
]
  ears := #[]
  accepted := localKeys365.contains
  exactCore := true

private def localIndex365 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558983255, 2, [0, 1, 2, 4, 9], 28⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901559499351, 3, [0, 3, 5], 27⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901575750231, 3, [3, 5, 8], 26⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩,
  ⟨17901592529495, 3, [0, 3, 5, 6], 26⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩, ⟨17902095843959, 3, [0, 3, 4, 5], 35⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17903706458711, 2, [0, 3, 7, 9], 22⟩,
  ⟨17905853942359, 3, [0, 3, 7], 20⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17914980745751, 3, [0, 3, 7, 9], 27⟩, ⟨17918738842199, 3, [0, 2, 3, 9], 25⟩, ⟨18451314786903, 3, [2, 3, 8], 28⟩, ⟨19001607471703, 2, [0, 2, 3, 5, 9], 17⟩,
  ⟨20101119099479, 3, [3, 7, 8], 21⟩, ⟨22300142355031, 3, [3, 5, 9], 21⟩, ⟨26697651995223, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17902095846231, 3, [0, 3, 7], 20⟩, ⟨17910685778775, 3, [3, 7, 9], 23⟩, ⟨17910685780567, 3, [3, 6, 7, 9], 40⟩
]

private theorem localIndexSound365 : checkSeedIndex localPlan365 localIndex365 = true :=
  index_of_summary_map localPlan365 (by decide +kernel)

private def localTags365 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 394144712458233194412139499016459194664229260875490394143, 392995327739678353821654909586859045000522099112379748370, 1245159935487556992208526532620681862116713381178380294,
  394432048155401391813998700578438759604827489881562480658, 392612195085273648937795763818156188116548800585199124513, 103858184507138628987505570178290510378886982799361
]

private theorem localCoverage365 :
    indexedCliqueCoverage localPlan365 localIndex365 17902095845959 34976856566783 localTags365 = true := by decide +kernel

theorem localCovered365 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095845959 x) (upper : packedSubset x 34976856566783)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan365 localIndex365 localIndexSound365
    localCoverage365 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows365 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys366 : List Nat := [17902095850007, 17902095850135, 17904243333655, 17910685784599, 17912833268247, 20101119105559]

private def localRows366 : List LiftReceipt := [liftRows145[30]'(by decide), liftRows146[3]'(by decide), liftRows146[1]'(by decide), liftRows146[0]'(by decide), liftRows146[2]'(by decide), liftRows145[31]'(by decide)]

private theorem alignedRows366 :
    localRows366.map (fun row => row.record.core) = localKeys366 := by rfl

private def localPlan366 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide), batch1[60]'(by decide),
  batch3[2]'(by decide), batch3[9]'(by decide), batch3[22]'(by decide), batch3[25]'(by decide), batch3[30]'(by decide), batch3[31]'(by decide),
  batch6[57]'(by decide), batch6[59]'(by decide), batch10[1]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch10[26]'(by decide),
  batch10[27]'(by decide), batch10[28]'(by decide), batch10[29]'(by decide), batch10[40]'(by decide), batch11[27]'(by decide), batch11[35]'(by decide),
  batch15[26]'(by decide), batch17[42]'(by decide), batch17[44]'(by decide), batch22[17]'(by decide), batch27[32]'(by decide), batch27[37]'(by decide),
  batch31[44]'(by decide), batch32[24]'(by decide), batch35[4]'(by decide), batch35[42]'(by decide), batch36[48]'(by decide), batch38[50]'(by decide),
  batch39[44]'(by decide), batch39[46]'(by decide), batch39[47]'(by decide), batch47[1]'(by decide), batch47[42]'(by decide), batch47[47]'(by decide),
  batch48[28]'(by decide), batch48[33]'(by decide), batch48[36]'(by decide), batch50[11]'(by decide), batch50[25]'(by decide), batch56[24]'(by decide),
  batch57[32]'(by decide), batch59[60]'(by decide), batch62[7]'(by decide), batch62[11]'(by decide), batch62[54]'(by decide), batch78[61]'(by decide),
  batch78[62]'(by decide), batch80[61]'(by decide), batch82[2]'(by decide), batch93[61]'(by decide)
]
  ears := #[]
  accepted := localKeys366.contains
  exactCore := true

private def localIndex366 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901558987287, 3, [0, 4, 6], 15⟩,
  ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095845943, 3, [0, 3, 4, 9], 27⟩,
  ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846031, 3, [7, 8, 9], 33⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095849999, 3, [4, 6, 7], 31⟩, ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩,
  ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17920886327831, 3, [0, 4, 7, 9], 31⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩,
  ⟨19001607473687, 3, [0, 3, 8], 19⟩, ⟨19003754955287, 3, [0, 3, 7, 9], 33⟩, ⟨20102729714199, 2, [0, 1, 4, 6, 7], 16⟩, ⟨20109709034007, 3, [3, 4, 6], 19⟩, ⟨22299605496343, 3, [0, 4, 7, 8], 20⟩, ⟨24499165610519, 3, [2, 3, 7], 19⟩,
  ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188868119, 3, [2, 3, 8], 15⟩, ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩, ⟨17901592533655, 3, [0, 3, 8, 9], 32⟩, ⟨17901626088087, 3, [0, 3, 4, 6], 30⟩, ⟨17901626096151, 3, [0, 3, 4, 6], 26⟩,
  ⟨17902095846071, 3, [0, 3, 9], 31⟩, ⟨17902095848023, 3, [0, 3, 7, 9], 56⟩, ⟨17902095850263, 3, [0, 3, 4, 9], 27⟩, ⟨17902129404439, 3, [0, 3, 8, 9], 22⟩, ⟨17902162958871, 3, [0, 3, 4, 6], 35⟩, ⟨17903706470935, 3, [0, 4, 6, 9], 35⟩,
  ⟨17904276883991, 3, [0, 6, 7, 9], 25⟩, ⟨17910148921879, 3, [0, 4, 6, 9], 26⟩, ⟨17918738848407, 3, [0, 3, 7, 9], 23⟩, ⟨17918738856471, 2, [0, 3, 4, 6, 7], 20⟩, ⟨17919275719191, 3, [0, 3, 6, 7], 21⟩, ⟨20101119103639, 3, [0, 4, 6], 19⟩,
  ⟨20101119111703, 3, [0, 4, 6], 24⟩, ⟨22299605490327, 3, [0, 3, 8, 9], 21⟩, ⟨22300142361111, 3, [0, 3, 7, 8], 20⟩, ⟨17910685784727, 3, [0, 3, 6, 7], 24⟩
]

private theorem localIndexSound366 : checkSeedIndex localPlan366 localIndex366 = true :=
  index_of_summary_map localPlan366 (by decide +kernel)

private def localTags366 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 395862823091455816612736786838826457243781676953770065946, 3831295851488214900536258192991756035252757317533962296, 3071015483985750468237847281850276491622695070035738665,
  395198320772144079517805548165129445908449166213693702177, 395389917789563692437244395091734217805993122024333709341, 393665848614635380570284232820347541278194619783510298655, 3256601254607680139049144342970379946981252718073155597,
  397209716784445845332696246835985940448269981454923464743, 393947162742770081797446669131185239671466906269091762225, 396533248967981269224648025462694976377583411054773669896, 1724076483106929646393377957452295237665622610178150409,
  4022860717232131899340382847367440085295850725666455571, 396156118792480857382997815840988882090268823153164615723, 383128269899792551393095108005441048491326049723617319, 4405930526062884770607884956161322695208631047065108526,
  438356283407
]

private theorem localCoverage366 :
    indexedCliqueCoverage localPlan366 localIndex366 17902095849991 34976856570879 localTags366 = true := by decide +kernel

theorem localCovered366 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095849991 x) (upper : packedSubset x 34976856570879)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan366 localIndex366 localIndexSound366
    localCoverage366 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows366 kept (equal rfl ▸ correct) noClique

private def localKeys367 : List Nat := []

private def localRows367 : List LiftReceipt := []

private theorem alignedRows367 :
    localRows367.map (fun row => row.record.core) = localKeys367 := by rfl

private def localPlan367 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[37]'(by decide), batch0[38]'(by decide), batch0[40]'(by decide), batch0[45]'(by decide), batch1[1]'(by decide), batch1[13]'(by decide),
  batch1[22]'(by decide), batch1[30]'(by decide), batch1[40]'(by decide), batch3[26]'(by decide), batch10[6]'(by decide), batch10[7]'(by decide),
  batch10[9]'(by decide), batch10[12]'(by decide), batch10[13]'(by decide), batch10[14]'(by decide), batch10[17]'(by decide), batch10[18]'(by decide),
  batch10[19]'(by decide), batch10[20]'(by decide), batch10[21]'(by decide), batch10[22]'(by decide), batch10[23]'(by decide), batch10[24]'(by decide),
  batch10[27]'(by decide), batch10[28]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide), batch10[31]'(by decide), batch10[37]'(by decide),
  batch10[39]'(by decide), batch10[44]'(by decide), batch11[28]'(by decide), batch11[31]'(by decide), batch11[32]'(by decide), batch11[42]'(by decide),
  batch11[46]'(by decide), batch12[51]'(by decide), batch12[55]'(by decide), batch12[56]'(by decide), batch13[10]'(by decide), batch13[14]'(by decide),
  batch13[15]'(by decide), batch13[30]'(by decide), batch17[10]'(by decide), batch17[14]'(by decide), batch17[15]'(by decide), batch17[39]'(by decide),
  batch18[57]'(by decide), batch18[58]'(by decide), batch20[45]'(by decide), batch22[6]'(by decide), batch27[33]'(by decide), batch30[25]'(by decide),
  batch31[43]'(by decide), batch34[38]'(by decide), batch37[23]'(by decide), batch48[25]'(by decide), batch48[26]'(by decide), batch48[27]'(by decide),
  batch48[34]'(by decide), batch48[35]'(by decide), batch62[51]'(by decide), batch82[47]'(by decide)
]
  ears := #[]
  accepted := localKeys367.contains
  exactCore := true

private def localIndex367 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095844879, 3, [1, 3, 4, 9], 15⟩, ⟨17902095844887, 3, [0, 3, 4, 9], 15⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨17919275713039, 3, [1, 2, 7, 9], 19⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩,
  ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26698188866063, 3, [2, 9], 19⟩, ⟨17901558974007, 3, [0, 3, 4, 6], 32⟩, ⟨17901559498263, 3, [3, 5, 9], 33⟩, ⟨17902095843935, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095843951, 2, [1, 3, 4, 5, 9], 29⟩,
  ⟨17902095843999, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844127, 3, [1, 4, 5, 9], 42⟩, ⟨17902095844143, 3, [0, 1, 7, 9], 39⟩, ⟨17902095844895, 2, [1, 4, 6, 7, 9], 30⟩, ⟨17902095844911, 3, [1, 6, 7, 9], 35⟩,
  ⟨17902095844943, 3, [1, 3, 4, 9], 19⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845007, 3, [3, 7, 9], 30⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845135, 3, [1, 3, 4, 9], 29⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩,
  ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846031, 3, [7, 8, 9], 33⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095846935, 3, [0, 4, 6, 7], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩,
  ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095853079, 2, [0, 3, 4, 6, 9], 28⟩, ⟨17902096106063, 2, [1, 3, 5, 7, 9], 27⟩, ⟨17902096107023, 3, [1, 4, 5, 9], 28⟩, ⟨17902096107031, 2, [1, 2, 4, 7, 9], 27⟩, ⟨17902096368207, 3, [0, 1, 3, 9], 29⟩,
  ⟨17902096369167, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902112621135, 2, [1, 3, 6, 9], 25⟩, ⟨17902112622095, 2, [1, 2, 6, 7, 9], 25⟩, ⟨17902112622103, 2, [0, 3, 4, 6, 9], 25⟩, ⟨17902129398351, 3, [1, 2, 7, 9], 25⟩, ⟨17902129399311, 3, [1, 5, 6, 9], 35⟩,
  ⟨17902129399319, 3, [3, 8, 9], 28⟩, ⟨17902162953751, 2, [0, 3, 4, 6, 9], 23⟩, ⟨17904243327567, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17904243328527, 3, [1, 4, 7, 9], 30⟩, ⟨17904243328535, 3, [6, 7, 9], 28⟩, ⟨17905853941271, 3, [3, 7, 9], 24⟩,
  ⟨17906390811215, 3, [1, 3, 7, 9], 33⟩, ⟨17906390812175, 3, [1, 3, 7, 9], 40⟩, ⟨17910685778511, 3, [1, 3, 7, 9], 23⟩, ⟨17919275714071, 2, [0, 3, 6, 7, 9], 19⟩, ⟨18451314787863, 3, [0, 4, 8], 24⟩, ⟨19001070601751, 3, [2, 3, 8], 21⟩,
  ⟨19001607472655, 2, [1, 3, 7, 9], 17⟩, ⟨20101119100439, 3, [4, 6, 7], 24⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨17902095845071, 3, [1, 2, 7, 9], 47⟩, ⟨17902095845199, 3, [1, 2, 7, 9], 47⟩, ⟨17902095845007, 3, [1, 3, 4, 9], 47⟩,
  ⟨17902095849039, 2, [1, 3, 6, 7, 9], 31⟩, ⟨17902095849231, 3, [1, 6, 7, 9], 46⟩, ⟨17919275714063, 3, [1, 3, 7, 9], 23⟩, ⟨22300142355991, 3, [3, 4, 9], 17⟩
]

private theorem localIndexSound367 : checkSeedIndex localPlan367 localIndex367 = true :=
  index_of_summary_map localPlan367 (by decide +kernel)

private def localTags367 : Array Nat :=
  #[
  1819864762097626364784643439009141756063592405925625867, 397592799656516529564236472010689759325633027954364186648, 397401316726832558578826543420648500807113378038455472181, 389121979972659061991866078053133261724414357905018932,
  3735507572652208823695905100241729135252973076922302469, 4022860717232131899340705073223580741654918880320618536, 395773015368644101348951800354913930694652093999038861312, 393761591495083352311174147266840490382229175061474054177,
  4405930526064279928322317794048133489734883269281320974, 478910794294721736811818276440900882340461423089684501, 398263291301017082966715229173447487552687562388224999437, 293343931225789877263374374191965470822319665441673266,
  574789687057351845973774612157576846693819621516902404, 2298771080231360411963249405678306313064365400179343367, 397688579166341311372467040733282376458190293950227152921, 392995311572461827829230692882807295755604229725965651974,
  395485669531661583221120048221203758941914677158904991800, 4405930526062884770831152136515069997948690509750931458, 4405930526062884749283120653886048211547826597738123285, 9679906887603691066696634085689167210734388068204417043,
  4405930526064285032599363305603876971200578597293522956, 394330326088218548110905411584920476567072271980687921175, 394138764145610312003605425751211828062962723906728169497, 373668646936
]

private theorem localCoverage367 :
    indexedCliqueCoverage localPlan367 localIndex367 17902095844871 34976856571903 localTags367 = true := by decide +kernel

theorem localCovered367 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095844871 x) (upper : packedSubset x 34976856571903)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan367 localIndex367 localIndexSound367
    localCoverage367 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows367 kept (equal rfl ▸ correct) noClique

private def localKeys368 : List Nat := [17902095974935, 17902096237079, 17902096499223, 17902129529367, 17902129791511, 17904243458583, 17904243720727, 17904277275159, 17906390942231, 17906391466519, 17910685909527, 17910719463959, 17910719726103, 17912833655319, 17912866947607, 17912867209751, 17919275844119, 17919276368407, 22300142486039]

private def localRows368 : List LiftReceipt := [liftRows146[4]'(by decide), liftRows146[16]'(by decide), liftRows146[13]'(by decide), liftRows146[10]'(by decide), liftRows146[19]'(by decide), liftRows146[9]'(by decide), liftRows146[17]'(by decide), liftRows146[21]'(by decide), liftRows146[8]'(by decide), liftRows146[15]'(by decide), liftRows146[7]'(by decide), liftRows146[11]'(by decide), liftRows146[20]'(by decide), liftRows146[18]'(by decide), liftRows146[12]'(by decide), liftRows146[22]'(by decide), liftRows146[6]'(by decide), liftRows146[14]'(by decide), liftRows146[5]'(by decide)]

private theorem alignedRows368 :
    localRows368.map (fun row => row.record.core) = localKeys368 := by rfl

private def localPlan368 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[40]'(by decide), batch0[42]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide),
  batch1[32]'(by decide), batch1[33]'(by decide), batch9[16]'(by decide), batch9[29]'(by decide), batch10[4]'(by decide), batch10[41]'(by decide),
  batch11[10]'(by decide), batch11[11]'(by decide), batch11[12]'(by decide), batch11[21]'(by decide), batch11[27]'(by decide), batch11[39]'(by decide),
  batch11[41]'(by decide), batch11[55]'(by decide), batch11[57]'(by decide), batch13[1]'(by decide), batch13[9]'(by decide), batch13[33]'(by decide),
  batch17[62]'(by decide), batch18[42]'(by decide), batch20[44]'(by decide), batch21[22]'(by decide), batch22[5]'(by decide), batch22[25]'(by decide),
  batch22[29]'(by decide), batch28[42]'(by decide), batch28[58]'(by decide), batch28[62]'(by decide), batch29[37]'(by decide), batch29[52]'(by decide),
  batch30[1]'(by decide), batch30[36]'(by decide), batch30[48]'(by decide), batch31[25]'(by decide), batch31[49]'(by decide), batch32[22]'(by decide),
  batch32[30]'(by decide), batch32[41]'(by decide), batch32[48]'(by decide), batch33[41]'(by decide), batch33[55]'(by decide), batch33[56]'(by decide),
  batch34[24]'(by decide), batch34[40]'(by decide), batch34[41]'(by decide), batch35[7]'(by decide), batch37[24]'(by decide), batch37[28]'(by decide),
  batch37[56]'(by decide), batch37[60]'(by decide), batch39[37]'(by decide), batch39[50]'(by decide), batch49[3]'(by decide), batch49[6]'(by decide),
  batch50[13]'(by decide), batch57[14]'(by decide), batch57[16]'(by decide), batch57[34]'(by decide), batch59[2]'(by decide), batch59[44]'(by decide),
  batch60[61]'(by decide), batch61[54]'(by decide), batch63[3]'(by decide), batch63[55]'(by decide), batch76[3]'(by decide), batch81[59]'(by decide),
  batch82[7]'(by decide), batch82[34]'(by decide), batch83[2]'(by decide), batch96[36]'(by decide), batch96[42]'(by decide)
]
  ears := #[]
  accepted := localKeys368.contains
  exactCore := true

private def localIndex368 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902095974927, 3, [0, 1, 3, 9], 25⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩,
  ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17901626737175, 3, [0, 8, 9], 30⟩, ⟨17901659767319, 3, [5, 6, 8, 9], 34⟩, ⟨17902095852087, 2, [0, 1, 3, 4, 9], 28⟩,
  ⟨17902095974943, 3, [5, 7, 9], 32⟩, ⟨17902095974959, 3, [1, 7, 9], 31⟩, ⟨17902095974967, 3, [0, 7, 9], 15⟩, ⟨17902095983127, 3, [0, 3, 4, 9], 26⟩, ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096237071, 3, [0, 1, 5, 9], 31⟩,
  ⟨17902096368183, 3, [0, 1, 3, 9], 31⟩, ⟨17902096499215, 3, [1, 2, 7, 9], 37⟩, ⟨17902096630295, 3, [0, 3, 5, 9], 19⟩, ⟨17902112752151, 3, [0, 7, 9], 32⟩, ⟨17902129398327, 3, [0, 1, 3, 9], 39⟩, ⟨17902163083799, 3, [0, 6, 9], 26⟩,
  ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17905887625751, 3, [0, 3, 5, 9], 29⟩, ⟨17910685778487, 3, [0, 1, 3, 9], 23⟩, ⟨17914980745751, 3, [0, 3, 7, 9], 27⟩, ⟨17919275713079, 3, [0, 1, 3, 9], 23⟩, ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩,
  ⟨17927328907799, 3, [5, 6, 7, 9], 23⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18451851657783, 3, [2, 7, 9], 21⟩, ⟨18451851788823, 3, [0, 7, 9], 19⟩, ⟨18455609885207, 3, [7, 8, 9], 21⟩, ⟨18459904852503, 2, [0, 1, 7, 8, 9], 18⟩,
  ⟨18468494787095, 3, [0, 4, 5, 7], 30⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19001104286231, 3, [3, 5, 8, 9], 33⟩, ⟨19001607602711, 3, [0, 3, 5], 17⟩, ⟨19003218215447, 3, [2, 5, 7], 19⟩,
  ⟨19005365699095, 3, [0, 3, 5, 7], 23⟩, ⟨19009660666391, 2, [3, 5, 6, 7, 9], 17⟩, ⟨19018250600983, 3, [0, 5, 7, 9], 25⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20100582621719, 3, [4, 7, 8], 18⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩,
  ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119230487, 3, [4, 7, 8], 18⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨20102729843223, 2, [0, 1, 4, 6, 7], 16⟩, ⟨22300142354999, 2, [0, 1, 3, 7, 9], 15⟩, ⟨22300142879255, 3, [0, 3, 5, 7], 33⟩,
  ⟨22304437322263, 3, [0, 3, 5, 7], 37⟩, ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩, ⟨26697685680663, 3, [5, 8, 9], 18⟩, ⟨26698188997143, 3, [0, 8, 9], 17⟩, ⟨17902096245271, 3, [0, 4, 7], 28⟩, ⟨17902096507415, 2, [0, 3, 4, 5, 9], 27⟩,
  ⟨17902130053655, 3, [0, 3, 5, 9], 43⟩, ⟨17904243458615, 3, [0, 1, 7, 9], 41⟩, ⟨17904243982871, 3, [3, 4, 5, 9], 25⟩, ⟨17904277013015, 3, [0, 7, 9], 15⟩, ⟨17906390942263, 3, [0, 3, 7, 9], 39⟩, ⟨17908538425879, 3, [0, 3, 7, 9], 41⟩,
  ⟨17910686171671, 3, [0, 7, 9], 15⟩, ⟨17912833393175, 3, [0, 7, 9], 15⟩, ⟨17919276106263, 3, [0, 5, 7, 9], 25⟩, ⟨17921423327767, 3, [0, 7, 9], 17⟩, ⟨19001607602711, 3, [0, 3, 5, 9], 31⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩,
  ⟨22300142748183, 3, [0, 5, 7], 15⟩, ⟨22302289838615, 3, [0, 5, 7], 21⟩, ⟨22317322355223, 3, [0, 5, 7, 9], 23⟩, ⟨18451852444167, 3, [0, 5, 7], 24⟩, ⟨18453999272455, 3, [0, 7, 9], 28⟩
]

private theorem localIndexSound368 : checkSeedIndex localPlan368 localIndex368 = true :=
  index_of_summary_map localPlan368 (by decide +kernel)

private def localTags368 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 397778442517539576586526286619626965071468471372616957985, 397018220610012013036620381370334410429950711980666392625, 397018192840365866489538404343245802906940902854757519404,
  392893612981028156949667489473722733200520387488404017195, 3927078284404074068174510355510953718166701479918899254, 398927805404110867108819713199214203748572512076159451178, 397592805594446751617054051622835915993346802625370722353,
  3735507572652208823695905105191147756091533249405849649, 3262545273089653049416430656713857642966072742849871912, 392708014056356276138276048706799821503449133607111098407, 399125301135223437494618276157420082303874930696190431257,
  392797832009724038896020092784525838877688975027845140528, 2969248110027757084662253824376118595901072009394851895, 396826627975869392980364305714559134740054939227650064416, 396539279215862683714435666979657469415086968191227859014,
  397401319558133789479558959985492412181890808779901177892, 2394559359067362405711160442406254502237119582585884721, 397778442517538177685684720622764343723305100856499568666, 4022860717232131899340710143859831282385088548824416299,
  3256601254609071574936226496144319707801513082105233451, 398838061987371210036670952701197369694422985134605598759, 395677234397540707696566242606464776746007673946409205794, 4022860717232131899340382847367440085295868210746757150,
  3927078284404074089291906118510892093483781896293777451, 3160818912968755756336953121648869344900762703024029738, 395294110512324240926494526584692614864096708074154688546, 395964594849584197199732920247520834455327885810674569220,
  3256601254607680139049144342970455542886321739136241695, 1819864853621297192688541023263925230768334236261023783, 3160818821779622307883271846162057882137283812644294671, 394815191040385852366262351367356980809303720182359195682,
  1724076483106915375838286842088848081742009118890987584, 325474259160368163539798718545939
]

private theorem localCoverage368 :
    indexedCliqueCoverage localPlan368 localIndex368 17902095974919 34976856695359 localTags368 = true := by decide +kernel

theorem localCovered368 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095974919 x) (upper : packedSubset x 34976856695359)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan368 localIndex368 localIndexSound368
    localCoverage368 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows368 kept (equal rfl ▸ correct) noClique

private def localKeys369 : List Nat := [17902095975191, 17902096237335, 17902129529623, 17902129791767, 17904243458839, 17904243720983, 17904277013271, 17904277275415, 17906390942487, 17910685909783, 17910686171927, 17910719464215, 17910719726359, 17912833393431, 17912833655575, 17912866947863, 17912867210007, 22300142486295, 22300142748439]

private def localRows369 : List LiftReceipt := [liftRows146[23]'(by decide), liftRows147[1]'(by decide), liftRows146[29]'(by decide), liftRows147[6]'(by decide), liftRows146[27]'(by decide), liftRows147[4]'(by decide), liftRows146[31]'(by decide), liftRows147[8]'(by decide), liftRows146[26]'(by decide), liftRows146[25]'(by decide), liftRows147[3]'(by decide), liftRows146[30]'(by decide), liftRows147[7]'(by decide), liftRows146[28]'(by decide), liftRows147[5]'(by decide), liftRows147[0]'(by decide), liftRows147[9]'(by decide), liftRows146[24]'(by decide), liftRows147[2]'(by decide)]

private theorem alignedRows369 :
    localRows369.map (fun row => row.record.core) = localKeys369 := by rfl

private def localPlan369 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch7[26]'(by decide), batch9[18]'(by decide),
  batch10[13]'(by decide), batch10[15]'(by decide), batch10[43]'(by decide), batch11[16]'(by decide), batch12[54]'(by decide), batch17[58]'(by decide),
  batch18[38]'(by decide), batch19[16]'(by decide), batch21[12]'(by decide), batch21[38]'(by decide), batch28[42]'(by decide), batch28[62]'(by decide),
  batch29[37]'(by decide), batch29[52]'(by decide), batch30[39]'(by decide), batch33[51]'(by decide), batch34[24]'(by decide), batch34[37]'(by decide),
  batch34[40]'(by decide), batch34[41]'(by decide), batch35[3]'(by decide), batch35[34]'(by decide), batch37[46]'(by decide), batch37[60]'(by decide),
  batch39[8]'(by decide), batch39[37]'(by decide), batch39[45]'(by decide), batch49[5]'(by decide), batch49[7]'(by decide), batch50[13]'(by decide),
  batch72[59]'(by decide), batch81[59]'(by decide), batch82[29]'(by decide), batch96[38]'(by decide), batch96[42]'(by decide)
]
  ears := #[]
  accepted := localKeys369.contains
  exactCore := true

private def localIndex369 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩,
  ⟨17902095844127, 3, [1, 4, 5, 9], 42⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095852311, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902095975183, 3, [0, 1, 3, 9], 31⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩,
  ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17908001424151, 3, [0, 3, 7, 9], 33⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18451851788823, 3, [0, 7, 9], 19⟩,
  ⟨18455609885207, 3, [7, 8, 9], 21⟩, ⟨18459904852503, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨20100582490903, 3, [4, 7, 8], 18⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119099671, 3, [0, 3, 6], 17⟩,
  ⟨20101119230487, 3, [4, 7, 8], 18⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨20102729712407, 2, [0, 1, 6, 7, 9], 16⟩, ⟨20109172163351, 3, [0, 3, 6, 9], 26⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩,
  ⟨26697652257559, 3, [5, 8, 9], 16⟩, ⟨26697685680663, 3, [5, 8, 9], 18⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17902096499479, 3, [0, 3, 5, 9], 25⟩, ⟨17902096630551, 3, [0, 3, 5, 9], 33⟩, ⟨17902130053655, 3, [0, 3, 5, 9], 43⟩,
  ⟨18451851920135, 3, [5, 7, 9], 20⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩, ⟨22301752967959, 3, [5, 7, 9], 19⟩, ⟨18178584625943, 3, [0, 5, 9], 23⟩, ⟨18453999272455, 3, [0, 7, 9], 28⟩
]

private theorem localIndexSound369 : checkSeedIndex localPlan369 localIndex369 = true :=
  index_of_summary_map localPlan369 (by decide +kernel)

private def localTags369 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395383918234936616738282196366243020387699005699999793185, 392606270067115802788725299406132050229739728802185220119, 4118643150060188369397556847851287149295691560094535709,
  3735507572652208844875607638192534963483252060602761263, 3262561349808363930645717268490552354348520533779873832, 393761587202258205112443239628949573540705617642628055079, 4118643150060188369397556847851211903877053527529689101,
  4022860717232131899340704835552390755692872273294721071, 3256601254609067491397245330628399359807906137534038059, 392420649219495640368712469744006833477218405913553535015, 393857369635197765988896518351882818755825652537254936610,
  2394559359067356620781117261468339693544922184753614849, 395192356292326990237205010014448196975948478587814739994, 4022860717232131899340705944770844471785609669685215275, 3256601254609067151187570803393910989132250287587655723,
  393761616432290951390265967453434577851648177796473684007, 394144712549087819404640177796331966009481517761158381602, 4022860717232131899340382847367440085295868210745905167, 3927078284404074089276328039491088844488867374519222315,
  3160818912678845047831068378978343320939640033689403434, 393857369635175467966102307408287965918148717527112810530, 394240500827989318225215560864422136188094025773676105729, 5995171260891786172466362882075234861216974837452816
]

private theorem localCoverage369 :
    indexedCliqueCoverage localPlan369 localIndex369 17902095975175 34976856695615 localTags369 = true := by decide +kernel

theorem localCovered369 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095975175 x) (upper : packedSubset x 34976856695615)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan369 localIndex369 localIndexSound369
    localCoverage369 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows369 kept (equal rfl ▸ correct) noClique

private def localKeys370 : List Nat := [17902095975063, 17902096499351, 17906390942359, 17906391466647, 17919275844247, 17919276368535]

private def localRows370 : List LiftReceipt := [liftRows147[10]'(by decide), liftRows147[13]'(by decide), liftRows147[12]'(by decide), liftRows147[15]'(by decide), liftRows147[11]'(by decide), liftRows147[14]'(by decide)]

private theorem alignedRows370 :
    localRows370.map (fun row => row.record.core) = localKeys370 := by rfl

private def localPlan370 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide), batch3[18]'(by decide), batch6[50]'(by decide), batch7[14]'(by decide),
  batch7[25]'(by decide), batch8[19]'(by decide), batch9[17]'(by decide), batch10[15]'(by decide), batch11[15]'(by decide), batch15[54]'(by decide),
  batch21[22]'(by decide), batch22[25]'(by decide), batch27[56]'(by decide), batch32[30]'(by decide), batch32[48]'(by decide), batch33[43]'(by decide),
  batch37[28]'(by decide), batch37[56]'(by decide), batch39[44]'(by decide), batch42[29]'(by decide), batch48[49]'(by decide), batch48[50]'(by decide),
  batch48[57]'(by decide), batch60[57]'(by decide), batch75[24]'(by decide), batch82[3]'(by decide)
]
  ears := #[]
  accepted := localKeys370.contains
  exactCore := true

private def localIndex370 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575881367, 3, [0, 5, 9], 26⟩,
  ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17903706587799, 3, [3, 4, 5, 9], 29⟩,
  ⟨17914980745751, 3, [0, 3, 7, 9], 27⟩, ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩, ⟨18451314918039, 2, [0, 2, 3, 4, 5], 18⟩, ⟨19005365699095, 3, [0, 3, 5, 7], 23⟩, ⟨19018250600983, 3, [0, 5, 7, 9], 25⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩,
  ⟨22300142879255, 3, [0, 3, 5, 7], 33⟩, ⟨22304437322263, 3, [0, 3, 5, 7], 37⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17901559628695, 3, [0, 3, 5, 9], 27⟩, ⟨17902095975095, 3, [0, 3, 5, 9], 41⟩, ⟨17902095975319, 3, [0, 3, 5, 9], 27⟩,
  ⟨17902095983255, 3, [0, 3, 4], 33⟩, ⟨17910685909655, 3, [0, 3, 7, 9], 35⟩, ⟨19001070731927, 3, [0, 3, 5, 7], 31⟩, ⟨22300142486167, 3, [0, 3, 5, 9], 17⟩
]

private theorem localIndexSound370 : checkSeedIndex localPlan370 localIndex370 = true :=
  index_of_summary_map localPlan370 (by decide +kernel)

private def localTags370 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 393953160836878153195120898686609832821323302943588417568, 393857365250715151657805804887826704602748213362984620058, 394144712458233194412139499016459194664229260875758374926,
  2490341791984616071461065903188081290505226323848269841, 394048931486929076358492102327262300340253089680353919007, 393953147683363417216994634853446338374776143546750210065, 394234546579285809700731043122479253736186784091464405008,
  394623592559656853402569680834871240033434218475702784018, 394330294026950098746208276903292131430244788465549578262, 75743486639027565760516
]

private theorem localCoverage370 :
    indexedCliqueCoverage localPlan370 localIndex370 17902095975047 34976856695743 localTags370 = true := by decide +kernel

theorem localCovered370 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095975047 x) (upper : packedSubset x 34976856695743)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan370 localIndex370 localIndexSound370
    localCoverage370 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows370 kept (equal rfl ▸ correct) noClique

private def localKeys371 : List Nat := []

private def localRows371 : List LiftReceipt := []

private theorem alignedRows371 :
    localRows371.map (fun row => row.record.core) = localKeys371 := by rfl

private def localPlan371 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch10[12]'(by decide), batch11[13]'(by decide), batch11[14]'(by decide)
]
  ears := #[]
  accepted := localKeys371.contains
  exactCore := true

private def localIndex371 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩
]

private theorem localIndexSound371 : checkSeedIndex localPlan371 localIndex371 = true :=
  index_of_summary_map localPlan371 (by decide +kernel)

private def localTags371 : Array Nat :=
  #[
  392420628667707283473820812181696617833437006741977432071, 5630152583153605778650823852040
]

private theorem localCoverage371 :
    indexedCliqueCoverage localPlan371 localIndex371 17902095974983 34976856695807 localTags371 = true := by decide +kernel

theorem localCovered371 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095974983 x) (upper : packedSubset x 34976856695807)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan371 localIndex371 localIndexSound371
    localCoverage371 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows371 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys372 : List Nat := [17902095979031, 17902095979287, 17904243462679]

private def localRows372 : List LiftReceipt := [liftRows147[16]'(by decide), liftRows147[18]'(by decide), liftRows147[17]'(by decide)]

private theorem alignedRows372 :
    localRows372.map (fun row => row.record.core) = localKeys372 := by rfl

private def localPlan372 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[31]'(by decide), batch3[2]'(by decide), batch3[30]'(by decide), batch6[57]'(by decide), batch8[19]'(by decide), batch8[21]'(by decide),
  batch9[18]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch10[37]'(by decide), batch10[43]'(by decide), batch11[13]'(by decide),
  batch11[14]'(by decide), batch11[20]'(by decide), batch11[35]'(by decide), batch11[49]'(by decide), batch12[54]'(by decide), batch12[60]'(by decide),
  batch13[33]'(by decide), batch17[43]'(by decide), batch18[60]'(by decide), batch19[58]'(by decide), batch21[38]'(by decide), batch27[58]'(by decide),
  batch30[39]'(by decide), batch30[41]'(by decide), batch34[40]'(by decide), batch35[3]'(by decide), batch39[45]'(by decide), batch39[47]'(by decide),
  batch48[31]'(by decide), batch48[53]'(by decide), batch48[54]'(by decide), batch48[55]'(by decide), batch48[57]'(by decide), batch48[59]'(by decide),
  batch57[12]'(by decide), batch62[62]'(by decide), batch82[4]'(by decide), batch90[28]'(by decide), batch94[5]'(by decide)
]
  ears := #[]
  accepted := localKeys372.contains
  exactCore := true

private def localIndex372 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩,
  ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095852311, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩,
  ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902095979023, 3, [1, 7, 9], 31⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902096372247, 3, [3, 4, 5, 9], 29⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩, ⟨17902112625175, 3, [0, 3, 4, 9], 33⟩,
  ⟨17902163083799, 3, [0, 6, 9], 26⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17906390815255, 3, [0, 3, 7, 9], 41⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩,
  ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070735895, 3, [0, 5, 9], 19⟩, ⟨20101119230487, 3, [4, 7, 8], 18⟩, ⟨20102729712407, 2, [0, 1, 6, 7, 9], 16⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩,
  ⟨17902095848119, 3, [0, 3, 4, 9], 45⟩, ⟨17902095979063, 3, [0, 3, 4, 9], 39⟩, ⟨17902095979159, 3, [3, 4, 5, 9], 25⟩, ⟨17902095979023, 3, [5, 6, 7, 9], 43⟩, ⟨17902095983255, 3, [0, 3, 4], 33⟩, ⟨17902095987223, 3, [0, 4, 9], 33⟩,
  ⟨17904243331863, 3, [0, 7, 9], 17⟩, ⟨17919275848215, 3, [0, 7, 9], 17⟩, ⟨22300142490135, 3, [0, 5, 8, 9], 31⟩, ⟨17902095979415, 3, [0, 3, 5, 9], 41⟩, ⟨17921423331863, 3, [0, 7, 9], 23⟩
]

private theorem localIndexSound372 : checkSeedIndex localPlan372 localIndex372 = true :=
  index_of_summary_map localPlan372 (by decide +kernel)

private def localTags372 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 395096575321022872183557613325251302651972307392678264858, 394336278876200966483973162640782444638291904512256512038, 395964521682978690813381672037503532494116120464432566292,
  395677199320720872742218013138274405355423562631443189786, 2490341791983227017628437837893518433516408451172732959, 395964562605024536078663381740678848550040670830543765535, 3927078284404074068174510355501282164032735550495002650,
  393857347712227187718652247510625858347533767944263958570, 1724076483106929646393377957452295477471043794357850127, 293342470147877594007315663042095460557931776329646099, 293345392748349107800700254924997115708384282671972356,
  103858162205712865723040551715645488797153831550980
]

private theorem localCoverage372 :
    indexedCliqueCoverage localPlan372 localIndex372 17902095979015 34976856699903 localTags372 = true := by decide +kernel

theorem localCovered372 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095979015 x) (upper : packedSubset x 34976856699903)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan372 localIndex372 localIndexSound372
    localCoverage372 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows372 kept (equal rfl ▸ correct) noClique

private def localKeys373 : List Nat := [17902095976983, 17902095977111, 17902095977239, 17902096239127, 17902096239383, 17902129531415, 17902129531671, 17902129793559, 17902129793815, 17906390944279, 17906390944535, 22300142488087, 22300142488343]

private def localRows373 : List LiftReceipt := [liftRows147[19]'(by decide), liftRows147[31]'(by decide), liftRows147[25]'(by decide), liftRows147[23]'(by decide), liftRows147[29]'(by decide), liftRows147[22]'(by decide), liftRows147[28]'(by decide), liftRows147[24]'(by decide), liftRows147[30]'(by decide), liftRows147[21]'(by decide), liftRows147[27]'(by decide), liftRows147[20]'(by decide), liftRows147[26]'(by decide)]

private theorem alignedRows373 :
    localRows373.map (fun row => row.record.core) = localKeys373 := by rfl

private def localPlan373 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[56]'(by decide), batch3[18]'(by decide), batch3[25]'(by decide), batch3[51]'(by decide),
  batch6[55]'(by decide), batch7[17]'(by decide), batch8[19]'(by decide), batch9[17]'(by decide), batch9[18]'(by decide), batch9[20]'(by decide),
  batch10[12]'(by decide), batch10[15]'(by decide), batch10[27]'(by decide), batch10[28]'(by decide), batch10[29]'(by decide), batch11[14]'(by decide),
  batch11[19]'(by decide), batch15[26]'(by decide), batch15[28]'(by decide), batch15[56]'(by decide), batch17[58]'(by decide), batch17[59]'(by decide),
  batch18[38]'(by decide), batch18[39]'(by decide), batch21[12]'(by decide), batch21[22]'(by decide), batch21[38]'(by decide), batch22[22]'(by decide),
  batch22[29]'(by decide), batch27[32]'(by decide), batch28[38]'(by decide), batch28[42]'(by decide), batch28[62]'(by decide), batch29[37]'(by decide),
  batch29[47]'(by decide), batch30[39]'(by decide), batch30[40]'(by decide), batch30[48]'(by decide), batch32[26]'(by decide), batch33[43]'(by decide),
  batch33[45]'(by decide), batch34[41]'(by decide), batch35[34]'(by decide), batch37[46]'(by decide), batch37[47]'(by decide), batch37[60]'(by decide),
  batch39[34]'(by decide), batch39[44]'(by decide), batch39[45]'(by decide), batch39[46]'(by decide), batch39[50]'(by decide), batch41[37]'(by decide),
  batch48[52]'(by decide), batch48[56]'(by decide), batch48[57]'(by decide), batch48[58]'(by decide), batch58[37]'(by decide), batch60[3]'(by decide),
  batch60[7]'(by decide), batch60[11]'(by decide), batch60[36]'(by decide), batch60[58]'(by decide), batch62[18]'(by decide), batch62[31]'(by decide),
  batch62[61]'(by decide), batch72[29]'(by decide), batch81[8]'(by decide), batch81[15]'(by decide), batch81[22]'(by decide), batch81[56]'(by decide),
  batch81[59]'(by decide), batch90[27]'(by decide), batch90[29]'(by decide), batch90[30]'(by decide), batch96[62]'(by decide)
]
  ears := #[]
  accepted := localKeys373.contains
  exactCore := true

private def localIndex373 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩,
  ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩,
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846031, 3, [7, 8, 9], 33⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩,
  ⟨17902095976975, 3, [7, 8, 9], 32⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706589719, 3, [0, 4, 7, 9], 36⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩,
  ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17905887496727, 3, [0, 3, 9], 23⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17914980745751, 3, [0, 3, 7, 9], 27⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩,
  ⟨17927328907799, 3, [5, 6, 7, 9], 23⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451348343319, 3, [6, 7, 8], 20⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18451851788823, 3, [0, 7, 9], 19⟩, ⟨18455609885207, 3, [7, 8, 9], 21⟩,
  ⟨18459904723479, 3, [4, 6, 7], 21⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19005365570071, 3, [0, 3, 9], 23⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩,
  ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩, ⟨20109172163351, 3, [0, 3, 6, 9], 26⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900453399, 3, [3, 5, 9], 19⟩, ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩,
  ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188868119, 3, [2, 3, 8], 15⟩, ⟨26698188997143, 3, [0, 8, 9], 17⟩, ⟨17901559106231, 3, [0, 4, 5, 9], 31⟩,
  ⟨17902095977015, 3, [0, 3, 4, 9], 41⟩, ⟨17902095981079, 3, [0, 3, 4, 9], 29⟩, ⟨17902095983255, 3, [0, 3, 4], 33⟩, ⟨17902095985175, 3, [0, 3, 4, 9], 35⟩, ⟨17905854073495, 3, [0, 3, 7], 17⟩, ⟨17910149040791, 3, [3, 6, 7, 9], 35⟩,
  ⟨17910149171991, 3, [0, 4, 7, 9], 36⟩, ⟨17910149302807, 3, [0, 4, 7, 9], 36⟩, ⟨17910182595095, 3, [0, 6, 7, 9], 36⟩, ⟨17910685911575, 3, [0, 7, 9], 17⟩, ⟨17918738975383, 3, [0, 3, 7, 9], 23⟩, ⟨17918739237399, 3, [0, 5, 7, 9], 21⟩,
  ⟨17919275846167, 3, [0, 3, 7, 9], 25⟩, ⟨18451314919959, 3, [0, 4, 7, 8], 37⟩, ⟨22299605617303, 3, [3, 5, 8, 9], 17⟩, ⟨22299605748503, 3, [0, 4, 5, 7], 27⟩, ⟨22299605879319, 3, [0, 4, 5, 7], 20⟩, ⟨22299639040791, 3, [0, 3, 9], 25⟩,
  ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩, ⟨17902095977367, 3, [0, 3, 5, 9], 39⟩, ⟨17902095981207, 3, [0, 3, 4, 9], 43⟩, ⟨17902095981335, 3, [0, 3, 4, 9], 33⟩, ⟨20101119099671, 3, [0, 3, 6, 7], 33⟩
]

private theorem localIndexSound373 : checkSeedIndex localPlan373 localIndex373 = true :=
  index_of_summary_map localPlan373 (by decide +kernel)

private def localTags373 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 3927078284404074089613828761424538875453343499100557363, 4118643150060188369397556847851287426001637817652482111,
  2969248201060791760823220175754262799302040212087242799, 396347750887679205292495992530312663265097621461132181536, 2394559359067356960918098132295252699693417913877794854, 397299537661017587417447737176779872103424244880817192986,
  3065036388863748167820875246571570221170488963366522950, 396060365590711379066614892616523937537771549539369615393, 293355624197839283413523216758432221233740077391220769, 3160818821779622307883271846162057882137265992555692036,
  396347718643277029594426355761332280110048017001543565346, 395868805109091868254866355280885194981244709587764056101, 396635061557189383734059359046123428576100301627283214372, 3256601254607680139049467678048600801752705290037694540,
  392420674065402604676731987584663929828924699976634204199, 3065036388862362857052744228568542995692200866478559294, 395868803648080842894686302456865540098295773651127107617, 3735507572652208823695905105163341632134661769017430083,
  398071704604203959001083194676905236860462517284946640936, 4405930526062884770597497990498020592117411430547066902, 3735507572652208823695905100241729135252973076922302469, 397976015707458391644194565821564172445444111165288939560,
  395102538338981525842636201482197901190336128376593580065, 383128361401159571556829394212953562421528612603891739, 383128361378846554873194271862981458103414064817963054, 670475569723401851902964485982510345309662949508448302,
  383128361468062147439984596356845403504105292141101064, 766258003220480678212018022419467428364451220036452398, 287354697582915155740388601090326385242250300983869443, 1882724775316383727620
]

private theorem localCoverage373 :
    indexedCliqueCoverage localPlan373 localIndex373 17902095976967 34976856701951 localTags373 = true := by decide +kernel

theorem localCovered373 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095976967 x) (upper : packedSubset x 34976856701951)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan373 localIndex373 localIndexSound373
    localCoverage373 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows373 kept (equal rfl ▸ correct) noClique

private def localKeys374 : List Nat := []

private def localRows374 : List LiftReceipt := []

private theorem alignedRows374 :
    localRows374.map (fun row => row.record.core) = localKeys374 := by rfl

private def localPlan374 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch10[12]'(by decide), batch10[17]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide),
  batch10[28]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide), batch10[31]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide),
  batch11[13]'(by decide), batch11[15]'(by decide), batch11[17]'(by decide), batch11[18]'(by decide), batch48[35]'(by decide), batch48[51]'(by decide),
  batch48[55]'(by decide)
]
  ears := #[]
  accepted := localKeys374.contains
  exactCore := true

private def localIndex374 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844895, 2, [1, 4, 6, 7, 9], 30⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩,
  ⟨17902095846031, 3, [7, 8, 9], 33⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095846935, 3, [0, 4, 6, 7], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩,
  ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902095975951, 3, [1, 3, 4, 9], 41⟩, ⟨17902095975959, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095849231, 3, [1, 6, 7, 9], 46⟩, ⟨17902095976207, 3, [1, 4, 5, 9], 41⟩,
  ⟨17902095979023, 3, [5, 6, 7, 9], 43⟩
]

private theorem localIndexSound374 : checkSeedIndex localPlan374 localIndex374 = true :=
  index_of_summary_map localPlan374 (by decide +kernel)

private def localTags374 : Array Nat :=
  #[
  392420646204791697686221433227336829112690437835159502859, 293348315550917062819761054020916826150330055394590723, 293346854026978986718312227194472649266046068832731140, 574789686053813888369126598588444500541798818817900548,
  393857346160272328940337600273909341200515884733709156359, 676467816262477284700593204708173722591189458181357576, 392318925690832068962953845957242024642103934689344684040, 293341008176534879496353774445891810887596592672870410,
  383128361200435829331812393592207225830644585107161092, 383128361178134743850914849512208043030467300376641582, 1604894618049354793006
]

private theorem localCoverage374 :
    indexedCliqueCoverage localPlan374 localIndex374 17902095975943 34976856702975 localTags374 = true := by decide +kernel

theorem localCovered374 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095975943 x) (upper : packedSubset x 34976856702975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan374 localIndex374 localIndexSound374
    localCoverage374 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows374 kept (equal rfl ▸ correct) noClique

private def localKeys375 : List Nat := [17902095909399, 17902095909655, 17902096171543, 17902096171799, 17902112686615, 17902129463831, 17902129464087, 17906390876695, 17906390876951, 17910685843991, 17910685844247, 17910719398423, 17910719398679, 18451851723287, 19001607537175, 19001607537431, 19001641091607, 19001641091863, 19010197471767, 19010197472023, 19010231026199, 19010231026455, 22300142420503, 22300142420759, 22300142682647, 22300142682903, 22300175974935, 22300175975191, 22308732355095, 22308732355351, 22308765909527, 22308765909783, 22849898234391, 23399654048279, 23399654048535, 23399687602711, 23399687602967, 23408243982871, 23408243983127, 23408277537303, 23408277537559]

private def localRows375 : List LiftReceipt := [liftRows148[0]'(by decide), liftRows148[22]'(by decide), liftRows148[20]'(by decide), liftRows149[7]'(by decide), liftRows148[19]'(by decide), liftRows148[11]'(by decide), liftRows148[31]'(by decide), liftRows148[10]'(by decide), liftRows148[30]'(by decide), liftRows148[6]'(by decide), liftRows148[26]'(by decide), liftRows148[15]'(by decide), liftRows149[3]'(by decide), liftRows148[4]'(by decide), liftRows148[2]'(by decide), liftRows148[24]'(by decide), liftRows148[13]'(by decide), liftRows149[1]'(by decide), liftRows148[8]'(by decide), liftRows148[28]'(by decide), liftRows148[17]'(by decide), liftRows149[5]'(by decide), liftRows148[1]'(by decide), liftRows148[23]'(by decide), liftRows148[21]'(by decide), liftRows149[8]'(by decide), liftRows148[12]'(by decide), liftRows149[0]'(by decide), liftRows148[7]'(by decide), liftRows148[27]'(by decide), liftRows148[16]'(by decide), liftRows149[4]'(by decide), liftRows148[5]'(by decide), liftRows148[3]'(by decide), liftRows148[25]'(by decide), liftRows148[14]'(by decide), liftRows149[2]'(by decide), liftRows148[9]'(by decide), liftRows148[29]'(by decide), liftRows148[18]'(by decide), liftRows149[6]'(by decide)]

private theorem alignedRows375 :
    localRows375.map (fun row => row.record.core) = localKeys375 := by rfl

private def localPlan375 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[33]'(by decide), batch0[34]'(by decide), batch0[40]'(by decide), batch0[41]'(by decide), batch0[59]'(by decide),
  batch1[0]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide), batch2[34]'(by decide), batch7[7]'(by decide), batch8[8]'(by decide),
  batch8[26]'(by decide), batch8[56]'(by decide), batch9[7]'(by decide), batch9[13]'(by decide), batch9[59]'(by decide), batch10[3]'(by decide),
  batch10[13]'(by decide), batch10[15]'(by decide), batch10[41]'(by decide), batch10[62]'(by decide), batch10[63]'(by decide), batch11[0]'(by decide),
  batch11[4]'(by decide), batch11[9]'(by decide), batch11[27]'(by decide), batch11[36]'(by decide), batch11[38]'(by decide), batch11[41]'(by decide),
  batch11[53]'(by decide), batch11[54]'(by decide), batch12[61]'(by decide), batch13[0]'(by decide), batch13[3]'(by decide), batch13[21]'(by decide),
  batch13[32]'(by decide), batch15[39]'(by decide), batch15[44]'(by decide), batch15[63]'(by decide), batch16[48]'(by decide), batch16[56]'(by decide),
  batch17[21]'(by decide), batch17[22]'(by decide), batch17[58]'(by decide), batch18[31]'(by decide), batch18[38]'(by decide), batch18[63]'(by decide),
  batch19[1]'(by decide), batch19[7]'(by decide), batch19[45]'(by decide), batch20[2]'(by decide), batch20[27]'(by decide), batch20[51]'(by decide),
  batch21[12]'(by decide), batch21[16]'(by decide), batch21[44]'(by decide), batch21[56]'(by decide), batch22[5]'(by decide), batch22[7]'(by decide),
  batch22[25]'(by decide), batch22[28]'(by decide), batch27[43]'(by decide), batch27[47]'(by decide), batch28[1]'(by decide), batch28[41]'(by decide),
  batch29[36]'(by decide), batch29[51]'(by decide), batch30[2]'(by decide), batch30[28]'(by decide), batch30[46]'(by decide), batch31[15]'(by decide),
  batch31[51]'(by decide), batch32[36]'(by decide), batch32[51]'(by decide), batch33[51]'(by decide), batch33[54]'(by decide), batch34[19]'(by decide),
  batch34[24]'(by decide), batch34[37]'(by decide), batch34[39]'(by decide), batch35[20]'(by decide), batch35[34]'(by decide), batch35[37]'(by decide),
  batch35[52]'(by decide), batch36[15]'(by decide), batch36[30]'(by decide), batch37[12]'(by decide), batch37[46]'(by decide), batch37[50]'(by decide),
  batch39[2]'(by decide), batch39[10]'(by decide), batch39[36]'(by decide), batch39[49]'(by decide), batch49[7]'(by decide), batch49[61]'(by decide),
  batch59[0]'(by decide), batch59[7]'(by decide), batch62[58]'(by decide), batch63[2]'(by decide), batch72[63]'(by decide), batch73[37]'(by decide),
  batch78[6]'(by decide)
]
  ears := #[]
  accepted := localKeys375.contains
  exactCore := true

private def localIndex375 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626147343, 3, [9], 29⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902095909391, 3, [5, 7, 9], 18⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩,
  ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩,
  ⟨17901592855063, 3, [3, 5, 6, 7], 27⟩, ⟨17901609370135, 3, [3, 4, 5], 25⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901626155543, 2, [3, 4, 6, 7, 8], 23⟩, ⟨17901642924567, 3, [4, 5, 6], 25⟩, ⟨17901659701783, 3, [3, 6, 8], 26⟩,
  ⟨17902095844127, 3, [1, 4, 5, 9], 42⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095852087, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902095909407, 3, [7, 8, 9], 32⟩, ⟨17902095909423, 2, [1, 4, 5, 7, 9], 29⟩, ⟨17902095909431, 3, [0, 7, 9], 17⟩,
  ⟨17902095909647, 3, [3, 5, 7, 9], 53⟩, ⟨17902095917591, 3, [0, 4, 7], 23⟩, ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096114199, 3, [0, 4, 7], 24⟩, ⟨17902096171535, 3, [2, 5, 7, 9], 46⟩, ⟨17902096368183, 3, [0, 1, 3, 9], 31⟩,
  ⟨17902096433679, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902096433687, 3, [0, 3, 5, 7], 27⟩, ⟨17902112629271, 3, [0, 4, 6, 9], 40⟩, ⟨17902112686607, 2, [5, 7, 8, 9], 25⟩, ⟨17902112883223, 3, [4, 8, 9], 15⟩, ⟨17902129463823, 2, [3, 5, 7, 9], 24⟩,
  ⟨17902163018263, 3, [0, 3, 4], 26⟩, ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903706784279, 3, [4, 5, 7, 9], 23⟩, ⟨17903723299351, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17903740076567, 2, [3, 5, 6, 7, 9], 22⟩,
  ⟨17904243393039, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17904243393047, 3, [0, 5, 7, 9], 23⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905870979607, 2, [0, 5, 6, 7, 9], 21⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17906390876687, 2, [1, 2, 5, 7, 9], 21⟩,
  ⟨17906391073303, 3, [0, 5, 7, 9], 33⟩, ⟨17906424365591, 3, [0, 3, 5, 9], 27⟩, ⟨17910148973111, 3, [0, 7, 9], 21⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨17910165750295, 3, [4, 6, 9], 21⟩, ⟨17910685843983, 3, [5, 7, 9], 23⟩,
  ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17914443940375, 3, [0, 3, 7, 9], 29⟩, ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩, ⟨17918755684887, 2, [0, 4, 5, 7, 9], 19⟩, ⟨17919275713079, 3, [0, 1, 3, 9], 23⟩, ⟨17919275778583, 3, [0, 3, 7, 9], 15⟩,
  ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩, ⟨17927328842263, 3, [0, 3, 7, 9], 17⟩, ⟨18451314852407, 3, [0, 5, 8, 9], 19⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451315114519, 3, [5, 7, 8], 19⟩, ⟨18451348406807, 2, [0, 2, 3, 6, 7], 18⟩,
  ⟨18455609819671, 3, [0, 5, 9], 23⟩, ⟨18459904786967, 3, [3, 4, 7], 23⟩, ⟨18468494918167, 3, [0, 4, 5, 7], 21⟩, ⟨19001070666295, 3, [0, 5, 7], 25⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨19001087443479, 2, [0, 2, 5, 6, 8], 17⟩,
  ⟨19001607733783, 3, [3, 5, 7], 19⟩, ⟨19005902438935, 3, [0, 3, 5, 9], 33⟩, ⟨19018787340823, 3, [3, 7, 8, 9], 19⟩, ⟨20100582490903, 3, [4, 7, 8], 18⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100599071255, 2, [0, 2, 3, 4, 8], 16⟩,
  ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119099671, 3, [0, 3, 6], 17⟩, ⟨20101119164951, 3, [0, 3, 4], 16⟩, ⟨20104877261335, 2, [0, 2, 3, 6, 7], 16⟩, ⟨20109172163351, 3, [0, 3, 6, 9], 26⟩, ⟨20109172228631, 2, [0, 3, 4, 7, 8], 16⟩,
  ⟨20118298968599, 3, [0, 3, 7, 9], 17⟩, ⟨20650338107927, 3, [0, 7, 8], 24⟩, ⟨21200630727191, 3, [0, 3, 9], 19⟩, ⟨22299622326807, 3, [4, 5, 8], 18⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩,
  ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩, ⟨26697685615127, 3, [3, 6, 7, 8], 16⟩, ⟨26698188931607, 3, [0, 3, 8], 17⟩, ⟨17902096630551, 3, [0, 3, 5, 9], 33⟩, ⟨17902112686631, 3, [0, 7, 9], 32⟩,
  ⟨17906390876727, 3, [0, 3, 7, 9], 43⟩, ⟨17906407653895, 3, [0, 5, 9], 26⟩, ⟨17919275778839, 3, [0, 3, 7, 9], 25⟩, ⟨17919276040727, 3, [0, 5, 7, 9], 17⟩, ⟨18451868500487, 3, [0, 4, 5, 8], 37⟩, ⟨18469031592455, 3, [0, 2, 7], 19⟩,
  ⟨19551363351047, 3, [2, 3, 7], 18⟩
]

private theorem localIndexSound375 : checkSeedIndex localPlan375 localIndex375 = true :=
  index_of_summary_map localPlan375 (by decide +kernel)

private def localTags375 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501768589281791380392424867252136533394357703841742880, 3837350945429877612039421653593689225446280120887152733, 3831295944348529136867865167645026761901807563910545449,
  3831295851488231574605894956001426839084789661396762665, 4118643150061596819220930372073838180132588019924992041, 400274754543130074920538998667388066334665548893644128303, 400849361450000172865719330612338972030881989008191328330,
  3256601254607680139049469738008632001441204663176728657, 3933120224698596273264942010942223586621308113242292263, 3735507663395346083922042929843141527545618575913582634, 4022860809424795797955013185695402176641120043264442408,
  393953181298549177304899212250037978083301315038688509995, 4501768496800599000376152045404177440928872420400037913, 395294073974025071768896171987315652058564010388651184221, 4022860717232131899340382847367440085295850725666455571,
  3927078284405478094690901662322820925611101683813646379, 2969248110029146797750107594393260367380056784530837603, 399604325835504100496492208005111917868778760389125013536, 2298771080232760354925080517194890593037370887585927239,
  394904982686478832588531475155591843891172540464487858201, 3065036388862362857052744223633632370180318770222862338, 393665832539678423817064085434925198390724618520382013473, 2394559359065967566777140790246541239849912157463318539,
  395677180321801717769560640162571089246752314519621402650, 1724076483106929646393377962419771467351962964847366177, 4022860717232131899340382847367440085295850725666455571, 400939214570574073456049138979727268511307072337030873131,
  4118643150060188369397556852881628370174738217925804075, 4124579769844831989105162167490124865447572780748374063, 4118643150060188369397556847851288680387834843249508399, 2969248201618316175726917881533863490247594291756662831,
  4501768589214889144796832997827529378576412619323801632, 398359171747025238350070792348492314985684475022878314586, 393085174923637775283967869722994433491280318654287319046, 392899622767975825245396856591793626046461708873589395538,
  3160818821779622307883271846162133680960759588773564462, 399508549156378418601114866526564494557723672531517767714, 394144696474108553718088770684692914744508279130737807430, 17669765464068
]

private theorem localCoverage375 :
    indexedCliqueCoverage localPlan375 localIndex375 17902095909383 34976856630079 localTags375 = true := by decide +kernel

theorem localCovered375 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095909383 x) (upper : packedSubset x 34976856630079)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan375 localIndex375 localIndexSound375
    localCoverage375 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows375 kept (equal rfl ▸ correct) noClique

private def localKeys376 : List Nat := [17902095909527, 17902095909783, 17902129463959, 17902129464215, 17910685844119, 17910685844375, 17910719398551, 17910719398807, 19001607537303, 19001607537559, 19001641091735, 19001641091991, 19010197471895, 19010197472151, 19010231026327, 19010231026583, 22300142420631, 22300142420887, 22300175975063, 22300175975319, 22308732355223, 22308732355479, 22308765909655, 22308765909911, 23399654048407, 23399654048663, 23399687602839, 23399687603095, 23408243982999, 23408243983255, 23408277537431, 23408277537687]

private def localRows376 : List LiftReceipt := [liftRows149[9]'(by decide), liftRows149[25]'(by decide), liftRows149[17]'(by decide), liftRows150[1]'(by decide), liftRows149[13]'(by decide), liftRows149[29]'(by decide), liftRows149[21]'(by decide), liftRows150[5]'(by decide), liftRows149[11]'(by decide), liftRows149[27]'(by decide), liftRows149[19]'(by decide), liftRows150[3]'(by decide), liftRows149[15]'(by decide), liftRows149[31]'(by decide), liftRows149[23]'(by decide), liftRows150[7]'(by decide), liftRows149[10]'(by decide), liftRows149[26]'(by decide), liftRows149[18]'(by decide), liftRows150[2]'(by decide), liftRows149[14]'(by decide), liftRows149[30]'(by decide), liftRows149[22]'(by decide), liftRows150[6]'(by decide), liftRows149[12]'(by decide), liftRows149[28]'(by decide), liftRows149[20]'(by decide), liftRows150[4]'(by decide), liftRows149[16]'(by decide), liftRows150[0]'(by decide), liftRows149[24]'(by decide), liftRows150[8]'(by decide)]

private theorem alignedRows376 :
    localRows376.map (fun row => row.record.core) = localKeys376 := by rfl

private def localPlan376 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch1[50]'(by decide), batch2[2]'(by decide), batch2[60]'(by decide),
  batch3[6]'(by decide), batch3[33]'(by decide), batch6[50]'(by decide), batch6[60]'(by decide), batch9[8]'(by decide), batch11[3]'(by decide),
  batch11[9]'(by decide), batch11[29]'(by decide), batch11[54]'(by decide), batch12[52]'(by decide), batch15[22]'(by decide), batch15[42]'(by decide),
  batch18[38]'(by decide), batch19[7]'(by decide), batch21[16]'(by decide), batch22[25]'(by decide), batch22[28]'(by decide), batch27[30]'(by decide),
  batch27[45]'(by decide), batch32[36]'(by decide), batch32[51]'(by decide), batch32[53]'(by decide), batch34[24]'(by decide), batch35[17]'(by decide),
  batch35[33]'(by decide), batch36[30]'(by decide), batch38[56]'(by decide), batch39[2]'(by decide), batch39[36]'(by decide), batch39[44]'(by decide),
  batch48[44]'(by decide), batch58[29]'(by decide), batch59[1]'(by decide), batch62[57]'(by decide), batch62[58]'(by decide), batch78[40]'(by decide),
  batch78[63]'(by decide), batch90[34]'(by decide)
]
  ears := #[]
  accepted := localKeys376.contains
  exactCore := true

private def localIndex376 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901559243415, 2, [3, 4, 5, 6, 7], 27⟩, ⟨17901559505559, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575758471, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17902095909519, 3, [5, 7, 9], 31⟩,
  ⟨17902095917591, 3, [0, 4, 7], 23⟩, ⟨17902096106135, 3, [3, 4, 5, 7], 29⟩, ⟨17902096433687, 3, [0, 3, 5, 7], 27⟩, ⟨17902112621207, 3, [0, 6, 9], 26⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩,
  ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17906424365591, 3, [0, 3, 5, 9], 27⟩, ⟨17914443940375, 3, [0, 3, 7, 9], 29⟩, ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩, ⟨17927328842263, 3, [0, 3, 7, 9], 17⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩,
  ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨19005902438935, 3, [0, 3, 5, 9], 33⟩, ⟨19018787340823, 3, [3, 7, 8, 9], 19⟩, ⟨19026840404503, 3, [0, 2, 7, 9], 23⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20104877195927, 3, [0, 6, 7], 23⟩,
  ⟨20109172163223, 3, [3, 4, 6, 7], 21⟩, ⟨21200630727191, 3, [0, 3, 9], 19⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26697685615127, 3, [3, 6, 7, 8], 16⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩,
  ⟨17902095909519, 3, [2, 5, 7, 9], 51⟩, ⟨17905854006167, 3, [0, 3, 5, 9], 27⟩, ⟨17906390876823, 3, [0, 3, 5, 9], 17⟩, ⟨17919275778711, 3, [0, 3, 7, 9], 17⟩, ⟨17919275778839, 3, [0, 3, 7, 9], 25⟩, ⟨20100582294295, 3, [0, 3, 9], 23⟩,
  ⟨20101119164951, 3, [0, 3, 7, 8], 18⟩, ⟨17902096433815, 3, [0, 3, 5, 7], 29⟩
]

private theorem localIndexSound376 : checkSeedIndex localPlan376 localIndex376 = true :=
  index_of_summary_map localPlan376 (by decide +kernel)

private def localTags376 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501768587988348158877648725043064873580752736494878752, 394623633482348040072242631636814234165513489808517369891, 4022860717232131899340706657812218247801920337492836391,
  392510489095811684735078226448114219330325377336036229163, 394426102766763033168426452987891838854597483260105654315, 394719411530715783657969681170202960359964339485580070914, 3831295851486814617343983044943417847823016476307427352,
  4118643150061578103830941735638788520114848590010646569, 3927078284404074089276328673329687325936645485669580847, 4501768496800599021592198596504844751317680856880578602, 393665800384724527220605638562262339390437874881937477634,
  393186873605679376988788213836337432277368887943762153485, 2298771080231360411963252728277938891659957127568822279, 4501768496800599000376152045404177440928872420400037913, 4501768587921445923282056855618533296224228875615014944,
  392510489095811684735077902716935155905770594507237036065, 392510489095813064920389288062182286768325771080972042283, 3735507572652208823695905105175430816548053804677271582, 4022860808599676732668553152949181404589067561941401640,
  3831295851488197546104392315486204850800941988406296619, 4118643150061578784224329781184065544826746715977154601, 393091107249525437055586758547245851606211061313456701487, 76223100577577720680491
]

private theorem localCoverage376 :
    indexedCliqueCoverage localPlan376 localIndex376 17902095909511 34976856630207 localTags376 = true := by decide +kernel

theorem localCovered376 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095909511 x) (upper : packedSubset x 34976856630207)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan376 localIndex376 localIndexSound376
    localCoverage376 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows376 kept (equal rfl ▸ correct) noClique

private def localKeys377 : List Nat := []

private def localRows377 : List LiftReceipt := []

private theorem alignedRows377 :
    localRows377.map (fun row => row.record.core) = localKeys377 := by rfl

private def localPlan377 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[3]'(by decide), batch2[7]'(by decide), batch10[12]'(by decide), batch11[1]'(by decide), batch11[2]'(by decide)
]
  ears := #[]
  accepted := localKeys377.contains
  exactCore := true

private def localIndex377 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095909463, 3, [0, 2, 3, 9], 31⟩
]

private theorem localIndexSound377 : checkSeedIndex localPlan377 localIndex377 = true :=
  index_of_summary_map localPlan377 (by decide +kernel)

private def localTags377 : Array Nat :=
  #[
  392612189148813882250212687514864316645274233921755152391, 5630151374264679652169068249096
]

private theorem localCoverage377 :
    indexedCliqueCoverage localPlan377 localIndex377 17902095909447 34976856630271 localTags377 = true := by decide +kernel

theorem localCovered377 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095909447 x) (upper : packedSubset x 34976856630271)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan377 localIndex377 localIndexSound377
    localCoverage377 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows377 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys378 : List Nat := [17902095913495, 17902095913623, 17902095913751, 17902095913879, 17910685848087, 17910685848215, 17910685848343, 17910685848471, 22300142424599, 22300142424727, 22300142424855, 22300142424983, 22308732359191, 22308732359319, 22308732359447, 22308732359575]

private def localRows378 : List LiftReceipt := [liftRows150[9]'(by decide), liftRows150[17]'(by decide), liftRows150[13]'(by decide), liftRows150[21]'(by decide), liftRows150[11]'(by decide), liftRows150[19]'(by decide), liftRows150[15]'(by decide), liftRows150[23]'(by decide), liftRows150[10]'(by decide), liftRows150[18]'(by decide), liftRows150[14]'(by decide), liftRows150[22]'(by decide), liftRows150[12]'(by decide), liftRows150[20]'(by decide), liftRows150[16]'(by decide), liftRows150[24]'(by decide)]

private theorem alignedRows378 :
    localRows378.map (fun row => row.record.core) = localKeys378 := by rfl

private def localPlan378 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[33]'(by decide), batch1[50]'(by decide), batch2[2]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch2[26]'(by decide),
  batch2[34]'(by decide), batch2[60]'(by decide), batch3[2]'(by decide), batch3[30]'(by decide), batch6[50]'(by decide), batch6[57]'(by decide),
  batch7[7]'(by decide), batch7[11]'(by decide), batch8[16]'(by decide), batch9[8]'(by decide), batch9[12]'(by decide), batch10[15]'(by decide),
  batch10[37]'(by decide), batch11[1]'(by decide), batch11[8]'(by decide), batch11[35]'(by decide), batch11[49]'(by decide), batch13[32]'(by decide),
  batch15[22]'(by decide), batch15[42]'(by decide), batch15[44]'(by decide), batch15[49]'(by decide), batch17[42]'(by decide), batch17[43]'(by decide),
  batch17[53]'(by decide), batch27[30]'(by decide), batch27[45]'(by decide), batch27[47]'(by decide), batch27[51]'(by decide), batch29[48]'(by decide),
  batch30[33]'(by decide), batch33[37]'(by decide), batch38[56]'(by decide), batch39[2]'(by decide), batch39[44]'(by decide), batch39[47]'(by decide),
  batch48[46]'(by decide), batch48[47]'(by decide), batch62[6]'(by decide), batch62[14]'(by decide), batch62[15]'(by decide), batch62[60]'(by decide),
  batch76[31]'(by decide), batch99[2]'(by decide)
]
  ears := #[]
  accepted := localKeys378.contains
  exactCore := true

private def localIndex378 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩,
  ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626151447, 3, [0, 3, 4, 9], 24⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902096372247, 3, [3, 4, 5, 9], 29⟩, ⟨17902163018263, 3, [0, 3, 4], 26⟩,
  ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903706526231, 3, [0, 7, 9], 23⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩,
  ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451314856471, 3, [0, 4, 9], 19⟩, ⟨18459904725527, 3, [4, 6, 7], 20⟩,
  ⟨19001070670359, 3, [0, 3, 8], 19⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩,
  ⟨17902095913527, 3, [0, 3, 7, 9], 51⟩, ⟨17902095921687, 3, [0, 4, 6, 7], 41⟩, ⟨17918738846615, 3, [0, 5, 6, 7], 25⟩, ⟨17918738911895, 3, [0, 3, 7, 9], 25⟩, ⟨17918738912023, 3, [0, 3, 7, 9], 23⟩, ⟨17919275782679, 3, [0, 3, 7, 9], 25⟩,
  ⟨19009660539671, 3, [0, 3, 8, 9], 23⟩, ⟨19001607475735, 3, [0, 3, 7], 20⟩
]

private theorem localIndexSound378 : checkSeedIndex localPlan378 localIndex378 = true :=
  index_of_summary_map localPlan378 (by decide +kernel)

private def localTags378 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 396245946976672288827326373595614034539686361734315966490, 4022860717232131899340708480069627371757592222377115691, 394910974935027755579082078109003473381324298808734973995,
  478972085685111512784265791737964290764094084561637392, 3831295851486814617343983044943342565509482891107762189, 396730817774065603074487519961522867973665667411469795369, 395868740711674572780783847288179431294589653412773036066,
  393953130145367455301980891207893898026129082429644804144, 2490341791983227017628437837893518433516408450903969812, 4124626537897226577998544680402161758920547398414499871, 4118643150060188369397556852817554729872022610469453871,
  393761595971446441524829545953260649705612434995821936687, 1245159935487556992208527166438729214525691878894669838, 3927078284404074068174510350563953649944489787382759442, 3262603733155149688299710207784076805506779938997076010,
  396922385561876171263249086816709256099845208000371884071, 394048905270219004023794921597944660093666030505675198496, 394144689074184683101279790420720933131791048137614295047, 5630155001097478728277721022472
]

private theorem localCoverage378 :
    indexedCliqueCoverage localPlan378 localIndex378 17902095913479 34976856634367 localTags378 = true := by decide +kernel

theorem localCovered378 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095913479 x) (upper : packedSubset x 34976856634367)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan378 localIndex378 localIndexSound378
    localCoverage378 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows378 kept (equal rfl ▸ correct) noClique

private def localKeys379 : List Nat := [17902095911447, 17902095911575, 17902095911703, 17902095915543, 17902096173591, 17906390878743, 17906390878999, 17910685846039, 17910685850135, 22300142422551, 22300142422807]

private def localRows379 : List LiftReceipt := [liftRows150[25]'(by decide), liftRows151[1]'(by decide), liftRows150[30]'(by decide), liftRows151[2]'(by decide), liftRows150[29]'(by decide), liftRows150[28]'(by decide), liftRows151[0]'(by decide), liftRows150[27]'(by decide), liftRows151[3]'(by decide), liftRows150[26]'(by decide), liftRows150[31]'(by decide)]

private theorem alignedRows379 :
    localRows379.map (fun row => row.record.core) = localKeys379 := by rfl

private def localPlan379 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch1[33]'(by decide), batch1[56]'(by decide), batch2[2]'(by decide), batch2[3]'(by decide),
  batch2[7]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide), batch3[25]'(by decide),
  batch3[31]'(by decide), batch3[35]'(by decide), batch6[55]'(by decide), batch6[59]'(by decide), batch6[63]'(by decide), batch7[22]'(by decide),
  batch8[14]'(by decide), batch9[8]'(by decide), batch9[13]'(by decide), batch10[15]'(by decide), batch10[27]'(by decide), batch11[7]'(by decide),
  batch11[9]'(by decide), batch11[29]'(by decide), batch11[35]'(by decide), batch11[47]'(by decide), batch12[58]'(by decide), batch13[32]'(by decide),
  batch15[26]'(by decide), batch15[28]'(by decide), batch15[47]'(by decide), batch17[44]'(by decide), batch17[59]'(by decide), batch20[2]'(by decide),
  batch21[12]'(by decide), batch21[16]'(by decide), batch22[22]'(by decide), batch27[32]'(by decide), batch27[37]'(by decide), batch27[47]'(by decide),
  batch27[49]'(by decide), batch30[33]'(by decide), batch31[44]'(by decide), batch32[26]'(by decide), batch33[37]'(by decide), batch33[54]'(by decide),
  batch35[18]'(by decide), batch35[20]'(by decide), batch35[37]'(by decide), batch37[46]'(by decide), batch37[47]'(by decide), batch39[2]'(by decide),
  batch39[10]'(by decide), batch39[44]'(by decide), batch39[46]'(by decide), batch39[47]'(by decide), batch39[49]'(by decide), batch41[10]'(by decide),
  batch48[36]'(by decide), batch48[45]'(by decide), batch48[47]'(by decide), batch58[30]'(by decide), batch59[61]'(by decide), batch59[62]'(by decide),
  batch62[16]'(by decide), batch62[52]'(by decide), batch62[59]'(by decide), batch78[40]'(by decide), batch78[41]'(by decide), batch78[63]'(by decide),
  batch81[1]'(by decide), batch82[6]'(by decide), batch82[44]'(by decide), batch90[26]'(by decide), batch90[32]'(by decide), batch91[5]'(by decide),
  batch97[31]'(by decide), batch99[2]'(by decide)
]
  ears := #[]
  accepted := localKeys379.contains
  exactCore := true

private def localIndex379 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩,
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩,
  ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559507479, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901575760407, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩,
  ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626155543, 2, [3, 4, 6, 7, 8], 23⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095911439, 2, [5, 6, 7, 9], 31⟩,
  ⟨17902095917591, 3, [0, 4, 7], 23⟩, ⟨17902096106135, 3, [3, 4, 5, 7], 29⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902096370199, 3, [0, 3, 5, 7], 41⟩, ⟨17902112623127, 3, [0, 6, 9], 26⟩, ⟨17902163018263, 3, [0, 3, 4], 26⟩,
  ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩,
  ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17914443940375, 3, [0, 3, 7, 9], 29⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩,
  ⟨18451314854423, 3, [0, 7, 8], 22⟩, ⟨19001070670359, 3, [0, 3, 8], 19⟩, ⟨19001607473687, 3, [0, 3, 8], 19⟩, ⟨19005365570071, 3, [0, 3, 9], 23⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩,
  ⟨20104877197847, 3, [3, 6, 7], 18⟩, ⟨20104877261335, 2, [0, 2, 3, 6, 7], 16⟩, ⟨20109172228631, 2, [0, 3, 4, 7, 8], 16⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900453399, 3, [3, 5, 9], 19⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩,
  ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188868119, 3, [2, 3, 8], 15⟩, ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩, ⟨26698188931607, 3, [0, 3, 8], 17⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩,
  ⟨17902095850263, 3, [0, 3, 4, 9], 27⟩, ⟨17902095911479, 3, [0, 3, 7, 9], 51⟩, ⟨17902095921687, 3, [0, 4, 6, 7], 41⟩, ⟨17905854007959, 3, [0, 3, 5, 9], 29⟩, ⟨17910148975255, 3, [0, 3, 4, 7], 32⟩, ⟨17910148975383, 3, [0, 3, 4, 7], 25⟩,
  ⟨17918738913815, 3, [0, 3, 7, 9], 29⟩, ⟨17919275715351, 3, [0, 3, 7, 9], 33⟩, ⟨17919275780631, 3, [0, 3, 7, 9], 23⟩, ⟨20100582294295, 3, [0, 3, 9], 23⟩, ⟨20100582296215, 3, [0, 2, 3], 21⟩, ⟨20101119164951, 3, [0, 3, 7, 8], 18⟩,
  ⟨22299605555735, 3, [0, 3, 7, 8], 20⟩, ⟨22300142619159, 3, [0, 4, 5, 7], 27⟩, ⟨22308195486231, 3, [0, 3, 4, 7], 20⟩, ⟨17902095915671, 3, [0, 3, 6, 7], 36⟩, ⟨17902096173847, 3, [0, 4, 5, 7], 29⟩, ⟨17902112688647, 3, [0, 3, 4], 30⟩,
  ⟨22300142357143, 3, [0, 3, 4, 5], 29⟩, ⟨19001607475735, 3, [0, 3, 7], 20⟩
]

private theorem localIndexSound379 : checkSeedIndex localPlan379 localIndex379 = true :=
  index_of_summary_map localPlan379 (by decide +kernel)

private def localTags379 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 3927078284404074089624213988974162734700060002596098104, 3735507572653614891761111565617940336971442390414589994,
  395868796339970534099390348553984544273403454025389113384, 3160818821779622307883271846162133607178849847810527264, 396347709965612461947256963906487975051261973255401439266, 2394559359065967588117806353084976159138763727997964356,
  293362931860770365174050852179697026465328600948080666, 3160818821779622307883271846162057882137265992555692036, 398933809252993129035630397871278529489139289727013683234, 4501768496800599000376152045404177442091100346312626220,
  393378456009488945773799488662685702104097910088145244213, 1819864762097626364784643439009141757217375992341008460, 4118643150060188369397556847851211903877053527262560280, 394048930116393579316000047626728371076721832973500350511,
  676466356009681684915389896948132322220513672371572813, 772244403128585581234827152271550367311123251061784584, 4405930526062884749282794308193412893281755630504509443, 3735507572652208823695905100241729135252973076922302469,
  3262635886391875633303218062713463155292447621354422312, 398646447431618360570005667004409545339038974675545227303, 383128361579568255435165350260356437764592417850265633, 394336249646190515506758728572273476059374982231899832366,
  383128269899792551393094315763709349937086377396539402, 4405930526062884770628651212153448977942262024008892462, 438356545544
]

private theorem localCoverage379 :
    indexedCliqueCoverage localPlan379 localIndex379 17902095911431 34976856636415 localTags379 = true := by decide +kernel

theorem localCovered379 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095911431 x) (upper : packedSubset x 34976856636415)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan379 localIndex379 localIndexSound379
    localCoverage379 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows379 kept (equal rfl ▸ correct) noClique

private def localKeys380 : List Nat := []

private def localRows380 : List LiftReceipt := []

private theorem alignedRows380 :
    localRows380.map (fun row => row.record.core) = localKeys380 := by rfl

private def localPlan380 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[3]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[15]'(by decide), batch2[18]'(by decide), batch2[20]'(by decide),
  batch2[21]'(by decide), batch10[22]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide), batch10[31]'(by decide),
  batch10[37]'(by decide), batch10[39]'(by decide), batch11[1]'(by decide), batch11[5]'(by decide), batch11[6]'(by decide)
]
  ears := #[]
  accepted := localKeys380.contains
  exactCore := true

private def localIndex380 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩,
  ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095846935, 3, [0, 4, 6, 7], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095910423, 3, [2, 3, 4, 9], 34⟩
]

private theorem localIndexSound380 : checkSeedIndex localPlan380 localIndex380 = true :=
  index_of_summary_map localPlan380 (by decide +kernel)

private def localTags380 : Array Nat :=
  #[
  383128361401146959789357974066053713001437363442548747, 4405930526064280949101922020313084030506166619975385134, 4405930526064280608793593615081946428988889080016080899, 766258001078234398006808674473351898229989981226405889,
  287354697605211136985782331093373634716012791537598467, 287354606082955925822558929336711448783702373444747268, 9679882041830548244163187768490118132925047591586889732, 4405930526064279247710856603054906024147233819637186572,
  392989392489960895359738010889798984279134539012576251907, 392414706662136187037848438061618270936327293377440059401, 373668646920
]

private theorem localCoverage380 :
    indexedCliqueCoverage localPlan380 localIndex380 17902095910407 34976856637439 localTags380 = true := by decide +kernel

theorem localCovered380 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095910407 x) (upper : packedSubset x 34976856637439)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan380 localIndex380 localIndexSound380
    localCoverage380 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows380 kept (equal rfl ▸ correct) noClique

private def localKeys381 : List Nat := [17902096040471, 17902096040727, 17902096042519, 17902096042775, 17902096044567, 17902096044823, 17902096302615, 17902096302871, 17906391007767, 17906391008023, 17906391009815, 17906391010071, 22300142551575, 22300142551831, 22300142553623, 22300142553879, 22300142813719, 22300142813975]

private def localRows381 : List LiftReceipt := [liftRows151[4]'(by decide), liftRows151[9]'(by decide), liftRows151[16]'(by decide), liftRows151[19]'(by decide), liftRows151[14]'(by decide), liftRows151[15]'(by decide), liftRows151[7]'(by decide), liftRows151[12]'(by decide), liftRows151[6]'(by decide), liftRows151[11]'(by decide), liftRows151[18]'(by decide), liftRows151[21]'(by decide), liftRows151[5]'(by decide), liftRows151[10]'(by decide), liftRows151[17]'(by decide), liftRows151[20]'(by decide), liftRows151[8]'(by decide), liftRows151[13]'(by decide)]

private theorem alignedRows381 :
    localRows381.map (fun row => row.record.core) = localKeys381 := by rfl

private def localPlan381 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[50]'(by decide), batch1[56]'(by decide), batch2[2]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide),
  batch2[18]'(by decide), batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide), batch2[26]'(by decide), batch2[34]'(by decide),
  batch2[60]'(by decide), batch3[18]'(by decide), batch3[25]'(by decide), batch3[51]'(by decide), batch6[55]'(by decide), batch7[7]'(by decide),
  batch7[11]'(by decide), batch7[17]'(by decide), batch8[14]'(by decide), batch8[16]'(by decide), batch8[19]'(by decide), batch8[23]'(by decide),
  batch9[8]'(by decide), batch9[18]'(by decide), batch9[20]'(by decide), batch9[23]'(by decide), batch10[12]'(by decide), batch10[13]'(by decide),
  batch10[15]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide), batch10[37]'(by decide), batch10[62]'(by decide), batch11[1]'(by decide),
  batch11[2]'(by decide), batch11[4]'(by decide), batch11[7]'(by decide), batch11[8]'(by decide), batch11[15]'(by decide), batch11[24]'(by decide),
  batch11[35]'(by decide), batch11[49]'(by decide), batch11[54]'(by decide), batch13[1]'(by decide), batch15[28]'(by decide), batch15[42]'(by decide),
  batch15[44]'(by decide), batch15[47]'(by decide), batch15[59]'(by decide), batch17[43]'(by decide), batch17[53]'(by decide), batch17[58]'(by decide),
  batch17[62]'(by decide), batch19[58]'(by decide), batch19[61]'(by decide), batch21[38]'(by decide), batch22[22]'(by decide), batch22[25]'(by decide),
  batch27[45]'(by decide), batch27[47]'(by decide), batch27[49]'(by decide), batch27[58]'(by decide), batch27[61]'(by decide), batch30[33]'(by decide),
  batch30[39]'(by decide), batch30[40]'(by decide), batch30[43]'(by decide), batch33[37]'(by decide), batch33[43]'(by decide), batch33[45]'(by decide),
  batch33[47]'(by decide), batch33[54]'(by decide), batch35[20]'(by decide), batch37[46]'(by decide), batch37[47]'(by decide), batch37[50]'(by decide),
  batch39[2]'(by decide), batch39[6]'(by decide), batch39[10]'(by decide), batch39[47]'(by decide), batch39[49]'(by decide), batch41[10]'(by decide),
  batch41[57]'(by decide), batch41[61]'(by decide), batch48[45]'(by decide), batch48[46]'(by decide), batch48[47]'(by decide), batch48[57]'(by decide),
  batch48[58]'(by decide), batch48[63]'(by decide), batch49[0]'(by decide), batch49[1]'(by decide), batch49[7]'(by decide), batch62[24]'(by decide),
  batch62[26]'(by decide), batch62[33]'(by decide), batch62[59]'(by decide), batch62[63]'(by decide), batch78[40]'(by decide), batch82[4]'(by decide),
  batch90[31]'(by decide), batch90[32]'(by decide), batch90[33]'(by decide), batch90[34]'(by decide), batch90[35]'(by decide), batch93[54]'(by decide)
]
  ears := #[]
  accepted := localKeys381.contains
  exactCore := true

private def localIndex381 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩,
  ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩,
  ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩,
  ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901592723991, 3, [0, 3, 5, 9], 37⟩,
  ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩, ⟨17901626278423, 3, [4, 5, 6, 9], 35⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844127, 3, [1, 4, 5, 9], 42⟩,
  ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095909407, 3, [7, 8, 9], 32⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩,
  ⟨17902095909463, 3, [0, 2, 3, 9], 31⟩, ⟨17902095909647, 3, [3, 5, 7, 9], 53⟩, ⟨17902095911439, 2, [5, 6, 7, 9], 31⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902096040463, 3, [0, 3, 7, 9], 39⟩,
  ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902096372247, 3, [3, 4, 5, 9], 29⟩, ⟨17902096433687, 3, [0, 3, 5, 7], 27⟩, ⟨17902112752151, 3, [0, 7, 9], 32⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩,
  ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17903706653207, 3, [0, 5, 7, 9], 25⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩,
  ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨17910149104151, 3, [0, 3, 7, 9], 37⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩, ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩,
  ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451314854423, 3, [0, 7, 8], 22⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨18451314983447, 3, [0, 5, 8, 9], 21⟩, ⟨19001070670359, 3, [0, 3, 8], 19⟩,
  ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩, ⟨19001070797335, 3, [0, 3, 5, 7], 25⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨20100582361623, 3, [4, 7, 8], 18⟩,
  ⟨20100582425111, 3, [4, 7, 8], 18⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20104877261335, 2, [0, 2, 3, 6, 7], 16⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900453399, 3, [3, 5, 9], 19⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩,
  ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26697652191767, 3, [0, 5, 8], 15⟩, ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩, ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩, ⟨26698188931607, 3, [0, 3, 8], 17⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩,
  ⟨17901559169943, 3, [0, 3, 5, 9], 29⟩, ⟨17901559173783, 3, [0, 3, 5, 9], 33⟩, ⟨17902095911479, 3, [0, 3, 7, 9], 51⟩, ⟨17902095913527, 3, [0, 3, 7, 9], 51⟩, ⟨17902095921687, 3, [0, 4, 6, 7], 41⟩, ⟨17902095983255, 3, [0, 3, 4], 33⟩,
  ⟨17902095985175, 3, [0, 3, 4, 9], 35⟩, ⟨17902096040503, 3, [0, 3, 7, 9], 41⟩, ⟨17902096040599, 3, [0, 3, 5, 9], 17⟩, ⟨17902096048663, 3, [0, 4, 5, 9], 31⟩, ⟨17902096630551, 3, [0, 3, 5, 9], 33⟩, ⟨17918739038871, 3, [0, 3, 5, 7], 27⟩,
  ⟨17918739042839, 3, [0, 5, 7, 9], 33⟩, ⟨17918739300887, 3, [0, 5, 7, 9], 23⟩, ⟨17919275780631, 3, [0, 3, 7, 9], 23⟩, ⟨17919275909655, 3, [0, 5, 7, 9], 17⟩, ⟨20100582294295, 3, [0, 3, 9], 23⟩, ⟨22300142490135, 3, [0, 5, 8, 9], 31⟩,
  ⟨17902096042647, 3, [0, 3, 4, 5], 35⟩, ⟨17902096173847, 3, [0, 4, 5, 7], 29⟩, ⟨17902096304663, 3, [0, 4, 5, 7], 29⟩, ⟨17902096433815, 3, [0, 3, 5, 7], 29⟩, ⟨17902096564759, 3, [0, 3, 5, 7], 29⟩, ⟨17906391007895, 3, [0, 3, 5, 9], 27⟩
]

private theorem localIndexSound381 : checkSeedIndex localPlan381 localIndex381 = true :=
  index_of_summary_map localPlan381 (by decide +kernel)

private def localTags381 : Array Nat :=
  #[
  1819864762097626364784643439009141756063592405925625867, 4118643150060188369397556847851211903877053527262560280, 401801234543234408718402577216923806468209941904056320047, 4501768496800599000376152045404177442088567058639097928,
  396539273369187101847680618219144580541421522037924237394, 4022860717232131899340382847367440085295850725666455571, 397497099160396560759318990149975431504108657320739668011, 383128361824869625402867785622794199587933057147998258,
  3256601254607680139049144342970379946981235082668605486, 398646494199647060935989759136058961139206881964362039335, 399789842914924656812280051095899124526804713649900949565, 1825979776382674119386412985622501254333920085606535243,
  4118643150060188369397556847851211903877053527262560280, 396922408947152607509573184854977835636953365988256907311, 383128269901193855109898462361343950651746904960339968, 3256601254607680139049144342970379946981235082668605486,
  394623656867981287901637387569238398010635171822500839463, 1245159935487556992208528909459514302712368743878299670, 395767040657780318894260119320916793906934590369202176018, 392708009580662208238238551581176399955453934988733648931,
  2298771080231360411963252728277938890506173618462261319, 4501768496800599000376152045404177440928872420400037913, 394048933039329947318477213600273782835826039765743243345, 1819864762097626364784643439009217886951842052632612907,
  4118643150060188369397556847851211903877053527262560280, 394336281799717166792498163538504127383055967911710425135, 395485741054074959655479393177926636344485168031371825169, 395677193384060395945055321274967525543202890787645030403,
  6806483594419796545290814355097135542140577775616262147, 2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 3735507572653610808663478564561806064047672160401690706,
  397688664025227546807631669907602848321411291693997162536, 4405930526064288776006880663387532644617340599339192369, 3735507572652208823695905100241729135252973076922302469, 398167580574608667422051664791002022186503398347005034536,
  399508531618358770608762969425205574351309987847490506809, 402184326366180278580999604192439170621551664463354138698, 383128361245071007683198812783161536462640115060183054, 383128361200437190461280077346061078176152928103104558,
  219226830356911165685163881365961456968969266462766
]

private theorem localCoverage381 :
    indexedCliqueCoverage localPlan381 localIndex381 17902096040455 34976856767487 localTags381 = true := by decide +kernel

theorem localCovered381 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902096040455 x) (upper : packedSubset x 34976856767487)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan381 localIndex381 localIndexSound381
    localCoverage381 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows381 kept (equal rfl ▸ correct) noClique

private def localKeys382 : List Nat := []

private def localRows382 : List LiftReceipt := []

private theorem alignedRows382 :
    localRows382.map (fun row => row.record.core) = localKeys382 := by rfl

private def localPlan382 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[15]'(by decide), batch2[26]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide),
  batch10[27]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch11[1]'(by decide),
  batch11[5]'(by decide), batch11[6]'(by decide)
]
  ears := #[]
  accepted := localKeys382.contains
  exactCore := true

private def localIndex382 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩,
  ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩,
  ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095910423, 3, [2, 3, 4, 9], 34⟩
]

private theorem localIndexSound382 : checkSeedIndex localPlan382 localIndex382 = true :=
  index_of_summary_map localPlan382 (by decide +kernel)

private def localTags382 : Array Nat :=
  #[
  383128361334243703346665341826056168059669983619973131, 4405930526064279928239244366922089157496752822798123054, 4405930526064279587941300555408021211236536288382029828, 766258001078234398063923860689072487879487847303680000,
  287354697538309581954924303545693351306205924497293315, 287354606082954904959881275945716575773444151337418756, 9679877657347936996652963780577155702347792556070141956, 4405930526064278567156507354895048752655079948759203852,
  392702049576048541198811397475099418247298604135522701317, 392318925690832068984211425886910283753343845581418074119, 644251586566
]

private theorem localCoverage382 :
    indexedCliqueCoverage localPlan382 localIndex382 17902096041479 34976856768511 localTags382 = true := by decide +kernel

theorem localCovered382 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902096041479 x) (upper : packedSubset x 34976856768511)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan382 localIndex382 localIndexSound382
    localCoverage382 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows382 kept (equal rfl ▸ correct) noClique

private def localKeys383 : List Nat := [17902095876623, 17902095876631, 17902096138767, 17910685811215]

private def localRows383 : List LiftReceipt := [liftRows151[23]'(by decide), liftRows151[22]'(by decide), liftRows151[25]'(by decide), liftRows151[24]'(by decide)]

private theorem alignedRows383 :
    localRows383.map (fun row => row.record.core) = localKeys383 := by rfl

private def localPlan383 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[40]'(by decide), batch0[45]'(by decide), batch1[1]'(by decide), batch1[13]'(by decide), batch1[22]'(by decide),
  batch1[30]'(by decide), batch7[22]'(by decide), batch9[14]'(by decide), batch10[6]'(by decide), batch10[12]'(by decide), batch10[13]'(by decide),
  batch10[17]'(by decide), batch10[18]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[25]'(by decide),
  batch10[27]'(by decide), batch10[28]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide), batch10[31]'(by decide), batch10[33]'(by decide),
  batch10[37]'(by decide), batch10[39]'(by decide), batch10[46]'(by decide), batch10[47]'(by decide), batch10[48]'(by decide), batch10[49]'(by decide),
  batch10[50]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch10[54]'(by decide), batch10[55]'(by decide),
  batch10[56]'(by decide), batch10[57]'(by decide), batch10[58]'(by decide), batch10[59]'(by decide), batch10[60]'(by decide), batch10[61]'(by decide),
  batch11[31]'(by decide), batch11[37]'(by decide), batch11[46]'(by decide), batch11[47]'(by decide), batch11[51]'(by decide), batch11[52]'(by decide),
  batch12[55]'(by decide), batch12[58]'(by decide), batch12[62]'(by decide), batch12[63]'(by decide), batch13[14]'(by decide), batch13[19]'(by decide),
  batch13[20]'(by decide), batch17[14]'(by decide), batch17[19]'(by decide), batch17[20]'(by decide), batch18[58]'(by decide), batch18[61]'(by decide),
  batch18[62]'(by decide), batch20[50]'(by decide), batch20[52]'(by decide), batch21[37]'(by decide), batch28[61]'(by decide), batch31[47]'(by decide),
  batch31[48]'(by decide), batch33[39]'(by decide), batch37[23]'(by decide), batch37[27]'(by decide), batch39[3]'(by decide), batch48[26]'(by decide),
  batch48[32]'(by decide), batch48[35]'(by decide), batch48[37]'(by decide), batch48[38]'(by decide), batch48[39]'(by decide), batch48[40]'(by decide),
  batch48[41]'(by decide), batch48[42]'(by decide), batch48[43]'(by decide), batch49[2]'(by decide), batch63[1]'(by decide), batch63[32]'(by decide),
  batch91[7]'(by decide)
]
  ears := #[]
  accepted := localKeys383.contains
  exactCore := true

private def localIndex383 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨17919275713039, 3, [1, 2, 7, 9], 19⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩,
  ⟨26698188866063, 3, [2, 9], 19⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901626114583, 3, [9], 29⟩, ⟨17902095843935, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844127, 3, [1, 4, 5, 9], 42⟩,
  ⟨17902095844895, 2, [1, 4, 6, 7, 9], 30⟩, ⟨17902095844911, 3, [1, 6, 7, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845919, 2, [1, 4, 6, 7, 9], 30⟩,
  ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846031, 3, [7, 8, 9], 33⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095846935, 3, [0, 4, 6, 7], 31⟩, ⟨17902095847983, 3, [1, 6, 7, 9], 35⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095876639, 3, [7, 8, 9], 32⟩, ⟨17902095876655, 2, [0, 1, 3, 7, 9], 29⟩, ⟨17902095876663, 2, [0, 1, 5, 7, 9], 29⟩, ⟨17902095876687, 3, [1, 3, 7, 9], 35⟩,
  ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876879, 3, [1, 3, 7, 9], 42⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095877647, 3, [1, 3, 4, 9], 21⟩,
  ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩, ⟨17902095878671, 3, [3, 6, 7], 31⟩, ⟨17902095878679, 3, [0, 2, 3, 9], 21⟩, ⟨17902095880719, 3, [1, 3, 7, 9], 29⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095884823, 3, [0, 4, 7], 37⟩,
  ⟨17902096107023, 3, [1, 4, 5, 9], 28⟩, ⟨17902096138775, 3, [0, 2, 5, 9], 19⟩, ⟨17902096369167, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902096370199, 3, [0, 3, 5, 7], 41⟩, ⟨17902096400911, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902096400919, 2, [0, 3, 5, 7, 9], 26⟩,
  ⟨17902112622095, 2, [1, 2, 6, 7, 9], 25⟩, ⟨17902112623127, 3, [0, 6, 9], 26⟩, ⟨17902112653839, 3, [5, 6, 9], 26⟩, ⟨17902112653847, 2, [5, 7, 8, 9], 25⟩, ⟨17902129399311, 3, [1, 5, 6, 9], 35⟩, ⟨17902129431055, 3, [1, 3, 7, 9], 41⟩,
  ⟨17902129431063, 3, [3, 5, 9], 25⟩, ⟨17904243328527, 3, [1, 4, 7, 9], 30⟩, ⟨17904243360271, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17904243360279, 3, [5, 7, 9], 23⟩, ⟨17906390812175, 3, [1, 3, 7, 9], 40⟩, ⟨17906390843919, 3, [1, 3, 7, 9], 41⟩,
  ⟨17906390843927, 3, [0, 5, 7, 9], 43⟩, ⟨17910685811223, 3, [5, 7, 9], 23⟩, ⟨17910686040591, 3, [1, 7, 9], 21⟩, ⟨17918738874903, 3, [0, 5, 7, 9], 21⟩, ⟨18451851690503, 3, [0, 3, 7], 24⟩, ⟨19001607504399, 2, [2, 3, 5, 7, 9], 17⟩,
  ⟨19001607504407, 2, [0, 3, 5, 7, 9], 17⟩, ⟨20100582261271, 3, [2, 3, 8], 19⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨22300142387735, 3, [2, 5, 7, 9], 21⟩, ⟨26697652027927, 3, [0, 5, 8], 17⟩, ⟨17902095845199, 3, [1, 2, 7, 9], 47⟩,
  ⟨17902095848271, 3, [1, 6, 7, 9], 47⟩, ⟨17902095849231, 3, [1, 6, 7, 9], 46⟩, ⟨17902095876943, 3, [1, 2, 7, 9], 37⟩, ⟨17902095877711, 3, [1, 2, 7, 9], 39⟩, ⟨17902095877903, 3, [1, 4, 5, 9], 33⟩, ⟨17902095880783, 3, [1, 6, 7, 9], 39⟩,
  ⟨17902095880975, 3, [1, 6, 7, 9], 47⟩, ⟨17902095881743, 2, [1, 3, 6, 7, 9], 31⟩, ⟨17902095849999, 3, [4, 6, 7, 9], 47⟩, ⟨17902096140823, 3, [0, 2, 5, 9], 24⟩, ⟨17919275975183, 3, [1, 5, 7, 9], 33⟩, ⟨17919275745807, 3, [1, 5, 7, 9], 23⟩,
  ⟨17901592824327, 3, [0, 3, 5, 9], 51⟩
]

private theorem localIndexSound383 : checkSeedIndex localPlan383 localIndex383 = true :=
  index_of_summary_map localPlan383 (by decide +kernel)

private def localTags383 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 393091175941083639029222964713413672213863650232141545515, 396437489919536228778022330807508457437554890853481386038,
  478910794496820560252912467957307851808989811677401151, 3831295851486814617343983044943342565509482891107762189, 3735507663328423091034562056910231565966051072983826473, 397976043475387389998426669045133805567703852602723205160,
  3160818821779622307883271846162133957673179848101728312, 392708063746653726857617820968540988571617148448903987234, 293367315608798754676882026936664373255368868481601618, 395294101651879945010329935004202863864768914616839176196,
  389154041997935160307549033081304782296355256878235651, 393276735403873249499428135228625924341989569472036933661, 396054323650126948875402454314042099666354441441465798687, 395383916772563846679670862707875085229801144655915126807,
  395192354829955610572375739185716085683779034511690633240, 394623602699715097354933957698832028258377348206880297037, 1819864762097626364784643439009141756063592405925625927, 396635060187189085860765511937534537451786596353891172376,
  389151210228416875131191484987712169263995242424041491, 395383916772563846679670858112641659402469564230365417509, 395192354829955610572375739185710041054680961365817102355, 394048916871890389033049577563585380320261131060627312658,
  4405930526064303067627117677644858461597138436959371335, 287354606081592754723304621564653230389839644371193890, 383128269901190111967519576628059725322958605250330628, 4405930526062884749282794308122010821614785652530479150,
  395671239226055406154914904175034997536486823661828050980, 383128361334243724380987449975879272653137536282464314, 4405930526064286393661331130196778065528129760894386222, 4405930526064301366080283354630635626382308373828669455,
  766258001078234398167770510913231668829136115787567118, 399316879062626705969074229527063541359097229518295007235, 676488277553008859723815534011185552660778672269230088, 393276735403873249499427812849287130429862297163230543880,
  293360007987729868815188523188681460111280819373674520, 383128361490349600301113545693733123874021692140290052, 383128361468048514820216001613733941070185237008285742, 1604894618105190154286
]

private theorem localCoverage383 :
    indexedCliqueCoverage localPlan383 localIndex383 17902095876615 34976856604671 localTags383 = true := by decide +kernel

theorem localCovered383 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095876615 x) (upper : packedSubset x 34976856604671)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan383 localIndex383 localIndexSound383
    localCoverage383 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows383 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys384 : List Nat := []

private def localRows384 : List LiftReceipt := []

private theorem alignedRows384 :
    localRows384.map (fun row => row.record.core) = localKeys384 := by rfl

private def localPlan384 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch9[14]'(by decide), batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide),
  batch10[28]'(by decide), batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[46]'(by decide), batch10[47]'(by decide),
  batch10[48]'(by decide), batch10[50]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide), batch10[54]'(by decide), batch10[56]'(by decide),
  batch10[60]'(by decide), batch10[61]'(by decide), batch11[13]'(by decide), batch11[19]'(by decide), batch11[22]'(by decide), batch11[23]'(by decide),
  batch11[52]'(by decide), batch12[63]'(by decide), batch13[20]'(by decide), batch48[39]'(by decide), batch48[41]'(by decide), batch48[43]'(by decide),
  batch48[55]'(by decide), batch48[60]'(by decide), batch48[61]'(by decide), batch48[62]'(by decide), batch49[4]'(by decide)
]
  ears := #[]
  accepted := localKeys384.contains
  exactCore := true

private def localIndex384 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626114583, 3, [9], 29⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩,
  ⟨17902095846031, 3, [7, 8, 9], 33⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095876639, 3, [7, 8, 9], 32⟩, ⟨17902095876655, 2, [0, 1, 3, 7, 9], 29⟩,
  ⟨17902095876663, 2, [0, 1, 5, 7, 9], 29⟩, ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩,
  ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095884823, 3, [0, 4, 7], 37⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902095976975, 3, [7, 8, 9], 32⟩, ⟨17902096007695, 3, [0, 1, 3, 9], 29⟩, ⟨17902096007703, 3, [0, 5, 7, 9], 23⟩,
  ⟨17902096400919, 2, [0, 3, 5, 7, 9], 26⟩, ⟨17902112653847, 2, [5, 7, 8, 9], 25⟩, ⟨17902129431063, 3, [3, 5, 9], 25⟩, ⟨17902095877903, 3, [1, 4, 5, 9], 33⟩, ⟨17902095880975, 3, [1, 6, 7, 9], 47⟩, ⟨17902095849999, 3, [4, 6, 7, 9], 47⟩,
  ⟨17902095979023, 3, [5, 6, 7, 9], 43⟩, ⟨17902096007951, 3, [1, 5, 7, 9], 43⟩, ⟨17902096008719, 3, [1, 4, 5, 9], 39⟩, ⟨17902096009751, 3, [0, 5, 7, 9], 32⟩, ⟨17902096269847, 3, [0, 5, 7, 9], 35⟩
]

private theorem localIndexSound384 : checkSeedIndex localPlan384 localIndex384 = true :=
  index_of_summary_map localPlan384 (by decide +kernel)

private def localTags384 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 393474244288658060703694977162400240562218920814673657875, 287354697962027483833042273557970058714017359225749508, 287354606082956606428831146081916996561724191928090628,
  383128269901190792443984371909894582387717908128989188, 395198300219552904324041683458461639596503531455676219438, 293342469811976681590455716980014783207594280261779459, 293358546285385831125494711230027280528209444491624452,
  1149475513811620314940281785283666752957740183945347076, 393851421231697957842647659902239815807849345141946384390, 392995333495053277097443129360937337695949967586910277639, 392803768629441766328342499495943303249528019032878874631,
  383128269899792550894314210852233275659346881976401928, 4405930526062884770550767551557051706157680609000030254, 383128361178138486956950979835306140151131865663213583, 1149387734443498813210570713888698538772414027348639790,
  392702049576048541198936013629670366795819724763226898438, 393665782756162455502139888374908398372666255279930216475, 394240467122485526493121350781772697760006673726905516039, 766258001078214300852845591569748000280243359732400136,
  287354697426805515679904266899551222783350715197947907, 287354606082954224389955137210254821395417312200097796, 217765953131598454122979466809172077734682738688004
]

private theorem localCoverage384 :
    indexedCliqueCoverage localPlan384 localIndex384 17902096007687 34976856735743 localTags384 = true := by decide +kernel

theorem localCovered384 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902096007687 x) (upper : packedSubset x 34976856735743)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan384 localIndex384 localIndexSound384
    localCoverage384 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows384 kept (equal rfl ▸ correct) noClique

private def localKeys385 : List Nat := [17902095942167]

private def localRows385 : List LiftReceipt := [liftRows151[26]'(by decide)]

private theorem alignedRows385 :
    localRows385.map (fun row => row.record.core) = localKeys385 := by rfl

private def localPlan385 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[33]'(by decide), batch0[34]'(by decide), batch0[40]'(by decide), batch0[41]'(by decide), batch0[59]'(by decide), batch1[13]'(by decide),
  batch2[3]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[15]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide),
  batch2[20]'(by decide), batch2[21]'(by decide), batch2[26]'(by decide), batch7[13]'(by decide), batch7[22]'(by decide), batch8[14]'(by decide),
  batch8[17]'(by decide), batch9[14]'(by decide), batch10[12]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide),
  batch10[29]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch10[46]'(by decide), batch10[47]'(by decide), batch10[48]'(by decide),
  batch10[50]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide), batch10[54]'(by decide), batch10[56]'(by decide), batch10[58]'(by decide),
  batch10[60]'(by decide), batch10[61]'(by decide), batch11[1]'(by decide), batch11[5]'(by decide), batch11[7]'(by decide), batch11[8]'(by decide),
  batch11[37]'(by decide), batch11[38]'(by decide), batch11[47]'(by decide), batch11[51]'(by decide), batch11[52]'(by decide), batch12[62]'(by decide),
  batch12[63]'(by decide), batch13[19]'(by decide), batch15[47]'(by decide), batch15[52]'(by decide), batch17[19]'(by decide), batch18[61]'(by decide),
  batch18[62]'(by decide), batch19[54]'(by decide), batch20[51]'(by decide), batch21[37]'(by decide), batch27[54]'(by decide), batch31[48]'(by decide),
  batch33[39]'(by decide), batch37[27]'(by decide), batch39[3]'(by decide), batch48[48]'(by decide), batch49[2]'(by decide)
]
  ears := #[]
  accepted := localKeys385.contains
  exactCore := true

private def localIndex385 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626147343, 3, [9], 29⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902095909391, 3, [5, 7, 9], 18⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩,
  ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901575848471, 3, [0, 2, 5, 9], 26⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩,
  ⟨17901592625687, 2, [0, 2, 3, 5, 9], 24⟩, ⟨17901626114583, 3, [9], 29⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩,
  ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095876639, 3, [7, 8, 9], 32⟩, ⟨17902095876655, 2, [0, 1, 3, 7, 9], 29⟩, ⟨17902095876663, 2, [0, 1, 5, 7, 9], 29⟩,
  ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩, ⟨17902095878679, 3, [0, 2, 3, 9], 21⟩,
  ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095884823, 3, [0, 4, 7], 37⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095911439, 2, [5, 6, 7, 9], 31⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩,
  ⟨17902096138775, 3, [0, 2, 5, 9], 19⟩, ⟨17902096171535, 3, [2, 5, 7, 9], 46⟩, ⟨17902096370199, 3, [0, 3, 5, 7], 41⟩, ⟨17902096400911, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902096400919, 2, [0, 3, 5, 7, 9], 26⟩, ⟨17902112653839, 3, [5, 6, 9], 26⟩,
  ⟨17902112653847, 2, [5, 7, 8, 9], 25⟩, ⟨17902129431055, 3, [1, 3, 7, 9], 41⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17903706554903, 3, [0, 5, 7, 9], 31⟩, ⟨17904243360271, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17906390843919, 3, [1, 3, 7, 9], 41⟩,
  ⟨17906390843927, 3, [0, 5, 7, 9], 43⟩, ⟨17910149005847, 3, [5, 7, 9], 23⟩, ⟨17910685843983, 3, [5, 7, 9], 23⟩, ⟨17918738874903, 3, [0, 5, 7, 9], 21⟩, ⟨18451314885143, 3, [5, 7, 8], 32⟩, ⟨19001607504407, 2, [0, 3, 5, 7, 9], 17⟩,
  ⟨20100582261271, 3, [2, 3, 8], 19⟩, ⟨22300142387735, 3, [2, 5, 7, 9], 21⟩, ⟨26697652027927, 3, [0, 5, 8], 17⟩, ⟨17902095942415, 2, [1, 2, 5, 7, 9], 32⟩, ⟨17902096140823, 3, [0, 2, 5, 9], 24⟩
]

private theorem localIndexSound385 : checkSeedIndex localPlan385 localIndex385 = true :=
  index_of_summary_map localPlan385 (by decide +kernel)

private def localTags385 : Array Nat :=
  #[
  1245159935487556992208201850657653875567015003570176017, 3927078284404074068174510350563953649944489787382759442, 397209753322544298256204185057923357176063800438130671658, 3256601254607680139049144342970379948142055487668621331,
  395868808032117428370219299946328310856074537097650372647, 3160818821779622307883271846162057882137265992552943645, 396635057264074304750682125008081509690121015968112508962, 383128269901205424689607909434520060068417790273523755,
  383128269899792572292090988627308602178238550292561966, 4405930526062884770711728041118168734263087691965792302, 293389238332686919652981320866835841588751252773539860, 383128361624159856292534940496826310884149248761135108,
  383128361914063418790828464444448306523152488603844654, 574703367429111526789497742934780071409352535154556974, 2490341791983227017628437837893518433516408450903965703, 1825889163972480662834578526222397505208594753623425055,
  395102547108080544301638079053470188008299771150466613272, 393474263197101701991029397909464289560872695395579531304, 393282670562959081934773322248729999994046015728014065667, 6806468979425723981460162941390343876222663643235614723,
  395479697743867964754752057496583668583179347670153494534, 383128269899792551393095583362325767923058819587379224, 4405930526062884770633843588240146319835130182601736238, 395575478715172082786965325937530066230980676275972542475,
  395294085575361934370397834763703553465894854477427707943, 395964533374969475444191674935188543045653862515260784643, 6806480671371920393087916701444398728370036911821291523, 394426107059522666164625500826277671049169558091883544582,
  394719399747537226048513780493932773151159269087345381415, 4405930526062884749771197271626068601353741415039369223, 2195203922027074883598
]

private theorem localCoverage385 :
    indexedCliqueCoverage localPlan385 localIndex385 17902095942151 34976856801279 localTags385 = true := by decide +kernel

theorem localCovered385 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902095942151 x) (upper : packedSubset x 34976856801279)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan385 localIndex385 localIndexSound385
    localCoverage385 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows385 kept (equal rfl ▸ correct) noClique

private def localKeys386 : List Nat := [17902104232463, 17902104232471, 17902104232495, 17902104232503, 17902104494615, 17902104756759, 17902121009679, 17902121009687, 17902137786895, 17902137786903, 17904251716111, 17904251716119, 17904251716143, 17904251716151, 17906399199767, 17910694167063, 18451860046359, 18451876823575, 22300150743575, 22308740678167]

private def localRows386 : List LiftReceipt := [liftRows152[9]'(by decide), liftRows151[27]'(by decide), liftRows152[13]'(by decide), liftRows152[7]'(by decide), liftRows152[6]'(by decide), liftRows152[5]'(by decide), liftRows152[12]'(by decide), liftRows152[3]'(by decide), liftRows152[11]'(by decide), liftRows152[2]'(by decide), liftRows152[10]'(by decide), liftRows152[1]'(by decide), liftRows152[14]'(by decide), liftRows152[8]'(by decide), liftRows152[0]'(by decide), liftRows151[30]'(by decide), liftRows151[29]'(by decide), liftRows152[4]'(by decide), liftRows151[28]'(by decide), liftRows151[31]'(by decide)]

private theorem alignedRows386 :
    localRows386.map (fun row => row.record.core) = localKeys386 := by rfl

private def localPlan386 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[40]'(by decide), batch0[45]'(by decide), batch0[54]'(by decide), batch0[62]'(by decide), batch1[0]'(by decide),
  batch1[1]'(by decide), batch1[13]'(by decide), batch1[22]'(by decide), batch1[30]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide),
  batch1[33]'(by decide), batch10[41]'(by decide), batch11[26]'(by decide), batch11[27]'(by decide), batch11[40]'(by decide), batch11[41]'(by decide),
  batch11[56]'(by decide), batch12[34]'(by decide), batch12[42]'(by decide), batch12[46]'(by decide), batch12[47]'(by decide), batch12[50]'(by decide),
  batch13[2]'(by decide), batch13[4]'(by decide), batch13[8]'(by decide), batch13[9]'(by decide), batch13[22]'(by decide), batch13[26]'(by decide),
  batch13[27]'(by decide), batch13[28]'(by decide), batch13[34]'(by decide), batch13[36]'(by decide), batch13[37]'(by decide), batch13[38]'(by decide),
  batch16[40]'(by decide), batch17[7]'(by decide), batch17[23]'(by decide), batch17[27]'(by decide), batch18[20]'(by decide), batch18[23]'(by decide),
  batch18[34]'(by decide), batch18[43]'(by decide), batch18[45]'(by decide), batch18[55]'(by decide), batch19[1]'(by decide), batch19[4]'(by decide),
  batch19[6]'(by decide), batch19[24]'(by decide), batch20[20]'(by decide), batch20[31]'(by decide), batch20[41]'(by decide), batch20[43]'(by decide),
  batch20[44]'(by decide), batch20[52]'(by decide), batch20[54]'(by decide), batch21[19]'(by decide), batch22[5]'(by decide), batch22[10]'(by decide),
  batch22[25]'(by decide), batch27[19]'(by decide), batch28[24]'(by decide), batch28[25]'(by decide), batch28[45]'(by decide), batch28[58]'(by decide),
  batch29[29]'(by decide), batch29[55]'(by decide), batch31[7]'(by decide), batch31[21]'(by decide), batch31[39]'(by decide), batch31[50]'(by decide),
  batch31[51]'(by decide), batch31[55]'(by decide), batch31[56]'(by decide), batch33[56]'(by decide), batch34[12]'(by decide), batch34[23]'(by decide),
  batch34[24]'(by decide), batch34[35]'(by decide), batch34[42]'(by decide), batch37[23]'(by decide), batch37[24]'(by decide), batch37[28]'(by decide),
  batch37[30]'(by decide), batch37[56]'(by decide), batch39[23]'(by decide), batch39[51]'(by decide), batch39[52]'(by decide), batch39[54]'(by decide),
  batch39[55]'(by decide), batch39[56]'(by decide), batch40[34]'(by decide), batch41[0]'(by decide), batch49[52]'(by decide), batch50[1]'(by decide),
  batch50[3]'(by decide), batch50[19]'(by decide), batch50[20]'(by decide), batch57[25]'(by decide), batch57[27]'(by decide), batch57[29]'(by decide),
  batch57[30]'(by decide), batch57[36]'(by decide), batch59[3]'(by decide), batch59[4]'(by decide), batch59[5]'(by decide), batch59[6]'(by decide),
  batch59[46]'(by decide), batch61[2]'(by decide), batch61[9]'(by decide), batch61[56]'(by decide), batch62[43]'(by decide), batch63[1]'(by decide),
  batch63[5]'(by decide), batch63[6]'(by decide), batch73[18]'(by decide), batch82[10]'(by decide), batch82[14]'(by decide), batch82[34]'(by decide),
  batch84[13]'(by decide), batch91[19]'(by decide), batch93[47]'(by decide)
]
  ears := #[]
  accepted := localKeys386.contains
  exactCore := true

private def localIndex386 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918747230743, 3, [0, 7, 8, 9], 19⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩,
  ⟨17919275713039, 3, [1, 2, 7, 9], 19⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26698188866063, 3, [2, 9], 19⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩,
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17902095852087, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902096106031, 3, [1, 4, 7, 9], 39⟩, ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096368175, 2, [1, 3, 4, 5, 9], 26⟩, ⟨17902096368183, 3, [0, 1, 3, 9], 31⟩,
  ⟨17902096630287, 3, [1, 5, 7, 9], 41⟩, ⟨17902104232479, 3, [1, 4, 9], 28⟩, ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17902104494607, 3, [1, 5, 9], 17⟩, ⟨17902104756751, 3, [1, 7, 8, 9], 35⟩, ⟨17902112621111, 3, [1, 6, 9], 21⟩,
  ⟨17902112883215, 3, [4, 8, 9], 28⟩, ⟨17902113145367, 3, [0, 5, 9], 28⟩, ⟨17902129398319, 3, [1, 6, 7, 9], 39⟩, ⟨17902129398327, 3, [0, 1, 3, 9], 39⟩, ⟨17902129660431, 3, [1, 2, 5, 9], 37⟩, ⟨17902146175503, 2, [1, 5, 6, 9], 24⟩,
  ⟨17902146175511, 3, [0, 3, 6, 9], 26⟩, ⟨17902162952759, 3, [0, 6, 9], 24⟩, ⟨17902163477015, 3, [0, 3, 6], 24⟩, ⟨17902171341335, 3, [0, 6, 8, 9], 20⟩, ⟨17902179729943, 3, [0, 6, 9], 24⟩, ⟨17902196507159, 3, [0, 3, 6], 24⟩,
  ⟨17903715369495, 3, [0, 4, 5, 9], 33⟩, ⟨17903781954071, 3, [0, 6, 8, 9], 28⟩, ⟨17904243589647, 3, [1, 2, 7, 9], 33⟩, ⟨17904276881935, 3, [1, 2, 7, 9], 33⟩, ⟨17905862853143, 3, [0, 3, 5, 9], 33⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩,
  ⟨17905879106071, 3, [0, 5, 6, 9], 37⟩, ⟨17905887756823, 3, [5, 7, 8, 9], 39⟩, ⟨17905895883287, 3, [0, 5, 8, 9], 23⟩, ⟨17905929437719, 3, [0, 6, 9], 24⟩, ⟨17906391073303, 3, [0, 5, 7, 9], 33⟩, ⟨17906399199759, 3, [1, 5, 9], 20⟩,
  ⟨17906424365583, 3, [1, 3, 7, 9], 33⟩, ⟨17908009812503, 3, [0, 7, 9], 23⟩, ⟨17910165684791, 3, [0, 1, 6, 9], 29⟩, ⟨17910174073367, 3, [0, 4, 8, 9], 34⟩, ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩, ⟨17910685778479, 3, [1, 4, 7, 9], 39⟩,
  ⟨17910685778487, 3, [0, 1, 3, 9], 23⟩, ⟨17910686040591, 3, [1, 7, 9], 21⟩, ⟨17910694167055, 3, [1, 7, 8, 9], 26⟩, ⟨17914452263447, 3, [0, 5, 9], 25⟩, ⟨17919275713079, 3, [0, 1, 3, 9], 23⟩, ⟨17919292490263, 2, [0, 5, 6, 7, 9], 19⟩,
  ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩, ⟨17918772396559, 3, [5, 7, 8, 9], 25⟩, ⟨18451323437591, 3, [0, 4, 9], 20⟩, ⟨18451323699735, 3, [0, 5, 9], 28⟩, ⟨18451356729879, 3, [0, 6, 9], 20⟩, ⟨18451851657783, 3, [2, 7, 9], 21⟩,
  ⟨18453470659095, 3, [1, 4, 8, 9], 28⟩, ⟨18459913110039, 3, [4, 8, 9], 20⟩, ⟨19001079513623, 3, [0, 5, 8, 9], 27⟩, ⟨19001095766551, 2, [0, 2, 6, 8, 9], 17⟩, ⟨19001607471671, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19001607733775, 2, [3, 5, 7, 9], 17⟩,
  ⟨19001607733783, 3, [3, 5, 7], 19⟩, ⟨19001615860239, 2, [1, 3, 5, 9], 17⟩, ⟨19001615860247, 3, [0, 3, 8, 9], 32⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩, ⟨20100607394327, 3, [6, 8, 9], 21⟩,
  ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119099447, 2, [0, 1, 3, 6, 9], 16⟩, ⟨20101127488023, 3, [0, 6, 8, 9], 20⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨22300142354999, 2, [0, 1, 3, 7, 9], 15⟩, ⟨22300142879255, 3, [0, 3, 5, 7], 33⟩,
  ⟨22300159132183, 3, [4, 5, 8], 18⟩, ⟨22304437322263, 3, [0, 3, 5, 7], 37⟩, ⟨26697660383799, 3, [0, 1, 8, 9], 17⟩, ⟨26698189128215, 2, [0, 2, 5, 8, 9], 14⟩, ⟨26698189390359, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698197254679, 3, [6, 8, 9], 14⟩,
  ⟨26698205643287, 3, [0, 8, 9], 17⟩, ⟨26698222420503, 2, [0, 2, 3, 8, 9], 14⟩, ⟨27247416197655, 3, [0, 4, 8], 15⟩, ⟨31096235377175, 3, [0, 7, 8], 16⟩, ⟨17902105018903, 3, [3, 4, 5, 9], 27⟩, ⟨17902121009711, 3, [0, 1, 3, 4], 37⟩,
  ⟨17902121271831, 3, [0, 4, 8, 9], 30⟩, ⟨17902138049047, 3, [0, 5, 8, 9], 17⟩, ⟨17902138311191, 3, [0, 5, 8, 9], 35⟩, ⟨17904251978263, 3, [0, 7, 9], 23⟩, ⟨17904260104759, 3, [1, 6, 7, 9], 37⟩, ⟨17904268493327, 3, [0, 6, 7, 9], 37⟩,
  ⟨17904268493335, 3, [0, 1, 3, 4], 37⟩, ⟨17904285270551, 3, [0, 7, 9], 23⟩, ⟨17906399199791, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17906399199799, 3, [0, 7, 9], 23⟩, ⟨17906391073295, 3, [1, 5, 7, 9], 45⟩, ⟨17906407588367, 3, [5, 6, 9], 25⟩,
  ⟨17908009812495, 3, [1, 7, 9], 23⟩, ⟨17910694429207, 3, [0, 7, 9], 25⟩, ⟨17910727721495, 3, [0, 3, 6, 9], 22⟩, ⟨17912841650711, 3, [0, 7, 9], 25⟩, ⟨17918747492887, 3, [0, 5, 7, 9], 23⟩, ⟨17919275975183, 3, [1, 5, 7, 9], 33⟩,
  ⟨17919284101647, 3, [1, 7, 9], 27⟩, ⟨17919284101655, 3, [0, 7, 8, 9], 37⟩, ⟨18455618142743, 3, [0, 5, 6, 9], 37⟩, ⟨22300151005719, 3, [0, 5, 8, 9], 27⟩, ⟨22300184298007, 3, [0, 3, 9], 16⟩, ⟨22302289838615, 3, [0, 5, 7], 21⟩,
  ⟨22575028650519, 3, [4, 5, 8], 18⟩, ⟨17902188118551, 3, [0, 6, 9], 26⟩, ⟨17904285270551, 3, [0, 5, 9], 25⟩
]

private theorem localIndexSound386 : checkSeedIndex localPlan386 localIndex386 = true :=
  index_of_summary_map localPlan386 (by decide +kernel)

private def localTags386 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 401226557484487837406868308900745991562598072214112829473, 392708076901841036420763498955953757160146161601776062544, 399987340015771297058519230930166297752503616630782623778,
  393372517837548747217904472919707204820401243829160841290, 3927078284404074068174510355547222064627569200664154197, 2975268128535064256541357178753933129005722297279643690, 3735507572652208823695905105208072348637449024289439776,
  402860759016107746698848461615880705311910268357298421800, 3927078284404074068174510350563953649944507427087388716, 4501768496800599000376478945806531762787654332335194154, 2394559450656527359965278739468003052008424723979702362,
  400747652627965837348754017987868067766566407905730297882, 1825861396556413739929435881616126577136590721676677203, 4118643150060188369397556847851211903877053527262560280, 2496291658166612352418968505325662417477410399725223983,
  392803840334947085569589448703428052973817763492429561887, 2394559359065967566777466502283202263393828593923199085, 400556090685357601241459224609474279118614065515457347610, 3831295851486814617344313431366713295658738822761353298,
  397018191380002967106826228063354147032845810849569964073, 403914488542595666418118136527137231546857397687345156127, 2490341791983227017628437837893517659908629778494722075, 400083116602570503098345993506133482871638658758693879839,
  3735507572652208845093686636618572574570754251631955976, 397688745868092698053345048449250595608144576982469378088, 4118643150060188369397556847851211903877053527529492588, 2400513608527724928955108902678092363013057129501753391,
  393180955894940511110609679541313416172448883489948762138, 1825857010512740120388565249797485267778741581088559185, 392995415429931313581576525112076709593902908001467564056, 1819864762099018821352673647820280140809610847483007089,
  4118643150060188369397556847851211903877053527262560280, 3256601254609098797645009257955060237749786408766734383, 403243885824528177823410011856074118383191708441864831015, 392420653512499193869158542370431257191653714959597572149,
  63
]

private theorem localCoverage386 :
    indexedCliqueCoverage localPlan386 localIndex386 17902104232455 34976864952895 localTags386 = true := by decide +kernel

theorem localCovered386 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104232455 x) (upper : packedSubset x 34976864952895)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan386 localIndex386 localIndexSound386
    localCoverage386 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows386 kept (equal rfl ▸ correct) noClique

private def localKeys387 : List Nat := [17902104232719, 17902104232727, 17902104494871, 17902137787159, 17906399200023, 17910694167319, 22300150743831, 22308740678423]

private def localRows387 : List LiftReceipt := [liftRows152[22]'(by decide), liftRows152[15]'(by decide), liftRows152[21]'(by decide), liftRows152[20]'(by decide), liftRows152[19]'(by decide), liftRows152[17]'(by decide), liftRows152[16]'(by decide), liftRows152[18]'(by decide)]

private theorem alignedRows387 :
    localRows387.map (fun row => row.record.core) = localKeys387 := by rfl

private def localPlan387 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[40]'(by decide), batch0[45]'(by decide), batch1[0]'(by decide), batch1[13]'(by decide), batch1[22]'(by decide),
  batch1[30]'(by decide), batch1[33]'(by decide), batch6[9]'(by decide), batch10[13]'(by decide), batch10[14]'(by decide), batch10[15]'(by decide),
  batch11[30]'(by decide), batch11[45]'(by decide), batch12[54]'(by decide), batch16[35]'(by decide), batch17[13]'(by decide), batch17[58]'(by decide),
  batch18[38]'(by decide), batch19[4]'(by decide), batch20[54]'(by decide), batch21[12]'(by decide), batch21[44]'(by decide), batch22[25]'(by decide),
  batch28[24]'(by decide), batch28[45]'(by decide), batch29[55]'(by decide), batch30[46]'(by decide), batch31[42]'(by decide), batch31[56]'(by decide),
  batch33[51]'(by decide), batch34[5]'(by decide), batch37[23]'(by decide), batch37[46]'(by decide), batch39[8]'(by decide), batch39[45]'(by decide),
  batch45[29]'(by decide), batch49[51]'(by decide), batch50[2]'(by decide), batch50[17]'(by decide), batch50[33]'(by decide), batch60[25]'(by decide),
  batch60[42]'(by decide), batch62[36]'(by decide), batch63[5]'(by decide), batch72[61]'(by decide), batch81[45]'(by decide), batch81[63]'(by decide),
  batch91[13]'(by decide)
]
  ears := #[]
  accepted := localKeys387.contains
  exactCore := true

private def localIndex387 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩,
  ⟨26698188866063, 3, [2, 9], 19⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901567370007, 3, [0, 4, 6, 9], 33⟩, ⟨17902095844127, 3, [1, 4, 5, 9], 42⟩, ⟨17902095844143, 3, [0, 1, 7, 9], 39⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩,
  ⟨17902096106255, 3, [0, 1, 5, 9], 31⟩, ⟨17902096368399, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩, ⟨17903714845463, 3, [0, 7, 8, 9], 33⟩, ⟨17904243327759, 2, [0, 1, 3, 7, 9], 22⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩,
  ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17906399199759, 3, [1, 5, 9], 20⟩, ⟨17910694167055, 3, [1, 7, 8, 9], 26⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩, ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩,
  ⟨18451323437591, 3, [0, 4, 9], 20⟩, ⟨18451356729879, 3, [0, 6, 9], 20⟩, ⟨18459913110039, 3, [4, 8, 9], 20⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨19001607471887, 3, [1, 2, 5, 9], 29⟩, ⟨19001615860247, 3, [0, 3, 8, 9], 32⟩,
  ⟨20100582490903, 3, [4, 7, 8], 18⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨26697652257559, 3, [5, 8, 9], 16⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩,
  ⟨17901568148247, 3, [0, 3, 5, 9], 29⟩, ⟨17902104757015, 3, [0, 3, 5, 9], 33⟩, ⟨17902112621327, 3, [0, 6, 9], 28⟩, ⟨17902137787151, 3, [3, 5, 6, 9], 40⟩, ⟨17902171341591, 3, [0, 6, 9], 30⟩, ⟨17910157558551, 3, [0, 7, 8, 9], 40⟩,
  ⟨17910190850839, 3, [0, 3, 6, 9], 22⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨17919284101647, 3, [1, 7, 9], 27⟩, ⟨18176982139671, 3, [0, 5, 6, 9], 37⟩, ⟨22299614135063, 3, [0, 5, 8, 9], 27⟩, ⟨22299647427351, 3, [0, 3, 8, 9], 23⟩,
  ⟨17902138049303, 3, [0, 5, 8, 9], 31⟩
]

private theorem localIndexSound387 : checkSeedIndex localPlan387 localIndex387 = true :=
  index_of_summary_map localPlan387 (by decide +kernel)

private def localTags387 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395671261148848971920071487196649093749751341580713852961, 392989393952332275003314886162919627525652295002338693151, 3927078284404074068174835745573190875981020435202375723,
  396156105638876906854450992798288183948895171346034262058, 395671261148847580505441993460432668595829334563497115674, 1825878932702801836237777372451165891531594265352146991, 4118643150060188369397556847851211903877053527262560280,
  396922331486651484807180238250071113204792069535163351087, 2490341791983227017628437837893517659908066798477774862, 395389844624163806476914801124431162847957211229208969247, 392516430190799764547348687683373135447623491082635710469,
  325236571046047910275729911582759
]

private theorem localCoverage387 :
    indexedCliqueCoverage localPlan387 localIndex387 17902104232711 34976864953151 localTags387 = true := by decide +kernel

theorem localCovered387 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104232711 x) (upper : packedSubset x 34976864953151)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan387 localIndex387 localIndexSound387
    localCoverage387 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows387 kept (equal rfl ▸ correct) noClique

private def localKeys388 : List Nat := [17902104232599, 17902104232855, 17902104756887, 17902137787031, 17910694167191, 17910694167447, 22300150743703, 22300150743959, 22308740678295, 22308740678551]

private def localRows388 : List LiftReceipt := [liftRows152[23]'(by decide), liftRows152[29]'(by decide), liftRows152[28]'(by decide), liftRows152[27]'(by decide), liftRows152[25]'(by decide), liftRows152[31]'(by decide), liftRows152[24]'(by decide), liftRows152[30]'(by decide), liftRows152[26]'(by decide), liftRows153[0]'(by decide)]

private theorem alignedRows388 :
    localRows388.map (fun row => row.record.core) = localKeys388 := by rfl

private def localPlan388 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide), batch6[24]'(by decide),
  batch6[50]'(by decide), batch7[25]'(by decide), batch7[49]'(by decide), batch10[9]'(by decide), batch10[15]'(by decide), batch12[37]'(by decide),
  batch12[42]'(by decide), batch15[22]'(by decide), batch16[34]'(by decide), batch18[16]'(by decide), batch20[41]'(by decide), batch27[30]'(by decide),
  batch28[2]'(by decide), batch28[17]'(by decide), batch31[2]'(by decide), batch34[4]'(by decide), batch37[28]'(by decide), batch38[56]'(by decide),
  batch39[44]'(by decide), batch49[30]'(by decide), batch49[34]'(by decide), batch49[51]'(by decide), batch50[20]'(by decide), batch50[21]'(by decide),
  batch50[32]'(by decide), batch60[41]'(by decide), batch62[36]'(by decide), batch62[42]'(by decide), batch81[62]'(by decide), batch91[10]'(by decide),
  batch91[18]'(by decide), batch91[21]'(by decide)
]
  ears := #[]
  accepted := localKeys388.contains
  exactCore := true

private def localIndex388 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901567623831, 3, [3, 4, 5, 9], 29⟩,
  ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901584138903, 3, [0, 1, 3, 6], 26⟩, ⟨17902095843999, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902104232591, 3, [3, 5, 9], 30⟩,
  ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903714845335, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩, ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩,
  ⟨18451315311255, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451323175575, 3, [0, 8, 9], 26⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨20100590617239, 3, [0, 6, 8, 9], 20⟩, ⟨22300142879255, 3, [0, 3, 5, 7], 33⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩,
  ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17902104232631, 3, [0, 7, 8, 9], 43⟩, ⟨17902104232591, 3, [1, 3, 8, 9], 47⟩, ⟨17902104757015, 3, [0, 3, 5, 9], 33⟩, ⟨17902138311191, 3, [0, 5, 8, 9], 35⟩, ⟨17902162953111, 3, [0, 3, 9], 28⟩,
  ⟨17902171341463, 3, [0, 3, 6, 9], 21⟩, ⟨17910190850711, 3, [0, 3, 6, 9], 32⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨17918747230871, 3, [0, 7, 8, 9], 29⟩, ⟨22299647427223, 3, [0, 3, 5, 8], 32⟩, ⟨17902137787287, 3, [0, 3, 9], 17⟩,
  ⟨17902163477143, 3, [0, 5, 6], 33⟩, ⟨17902204895767, 3, [0, 6, 9], 25⟩
]

private theorem localIndexSound388 : checkSeedIndex localPlan388 localIndex388 = true :=
  index_of_summary_map localPlan388 (by decide +kernel)

private def localTags388 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501768587743039961693811870486171972581620759929094176, 4501768496800599000376152045404252999941878209842581528, 3065036479939996662917751216020596701491271945419427842,
  3831295851486814617343983044943417921609429804012929057, 393761604739854136542482878625453536896528449250840412201, 3831295851486814617343983044943342565509500436318851086, 393761559434017002790563027330799895103269604503258267689,
  383128361267340786968589349773846545566587457097699342, 3256601254607680139049144342970379946981235082668605486, 394240494981847585606241494414741950916334777007778299943, 4501768587252423567326138161372386170583356807065899025,
  3160818821779622329172012618145722200066641159941066754, 395294056436027717737217729760087680760454092302190051362, 5999556144916447271818061741205044917100914496311311
]

private theorem localCoverage388 :
    indexedCliqueCoverage localPlan388 localIndex388 17902104232583 34976864953279 localTags388 = true := by decide +kernel

theorem localCovered388 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104232583 x) (upper : packedSubset x 34976864953279)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan388 localIndex388 localIndexSound388
    localCoverage388 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows388 kept (equal rfl ▸ correct) noClique

private def localKeys389 : List Nat := []

private def localRows389 : List LiftReceipt := []

private theorem alignedRows389 :
    localRows389.map (fun row => row.record.core) = localKeys389 := by rfl

private def localPlan389 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch10[6]'(by decide), batch10[8]'(by decide), batch10[12]'(by decide), batch12[35]'(by decide), batch12[36]'(by decide), batch49[31]'(by decide),
  batch49[32]'(by decide), batch49[33]'(by decide)
]
  ears := #[]
  accepted := localKeys389.contains
  exactCore := true

private def localIndex389 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095843935, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095843959, 3, [0, 3, 4, 5], 35⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902104232527, 3, [0, 1, 3, 9], 31⟩, ⟨17902104232535, 3, [0, 3, 8, 9], 29⟩, ⟨17902104232655, 3, [1, 7, 8, 9], 39⟩,
  ⟨17902104232783, 3, [1, 7, 8, 9], 39⟩, ⟨17902104232791, 3, [0, 3, 8, 9], 35⟩
]

private theorem localIndexSound389 : checkSeedIndex localPlan389 localIndex389 = true :=
  index_of_summary_map localPlan389 (by decide +kernel)

private def localTags389 : Array Nat :=
  #[
  293329316029617490474809366463794675784091265508311047, 103858073001030659765943293255455523759152608182276
]

private theorem localCoverage389 :
    indexedCliqueCoverage localPlan389 localIndex389 17902104232519 34976864953343 localTags389 = true := by decide +kernel

theorem localCovered389 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104232519 x) (upper : packedSubset x 34976864953343)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan389 localIndex389 localIndexSound389
    localCoverage389 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows389 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys390 : List Nat := [17902104236567, 17902104236695, 17902104236823, 17902104236951, 17910694171159, 17910694171287, 17910694171415, 17910694171543, 22300150747671, 22300150747799, 22300150747927, 22300150748055, 22308740682263, 22308740682391, 22308740682519, 22308740682647]

private def localRows390 : List LiftReceipt := [liftRows153[1]'(by decide), liftRows153[9]'(by decide), liftRows153[5]'(by decide), liftRows153[13]'(by decide), liftRows153[3]'(by decide), liftRows153[11]'(by decide), liftRows153[7]'(by decide), liftRows153[15]'(by decide), liftRows153[2]'(by decide), liftRows153[10]'(by decide), liftRows153[6]'(by decide), liftRows153[14]'(by decide), liftRows153[4]'(by decide), liftRows153[12]'(by decide), liftRows153[8]'(by decide), liftRows153[16]'(by decide)]

private theorem alignedRows390 :
    localRows390.map (fun row => row.record.core) = localKeys390 := by rfl

private def localPlan390 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[45]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide),
  batch3[2]'(by decide), batch3[30]'(by decide), batch6[9]'(by decide), batch6[30]'(by decide), batch6[50]'(by decide), batch6[57]'(by decide),
  batch10[2]'(by decide), batch10[6]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch10[33]'(by decide), batch10[37]'(by decide),
  batch11[35]'(by decide), batch11[48]'(by decide), batch12[35]'(by decide), batch12[41]'(by decide), batch12[42]'(by decide), batch12[54]'(by decide),
  batch12[59]'(by decide), batch12[60]'(by decide), batch13[17]'(by decide), batch13[18]'(by decide), batch15[22]'(by decide), batch16[34]'(by decide),
  batch16[35]'(by decide), batch17[18]'(by decide), batch17[42]'(by decide), batch17[43]'(by decide), batch18[17]'(by decide), batch27[30]'(by decide),
  batch28[17]'(by decide), batch28[19]'(by decide), batch31[2]'(by decide), batch31[46]'(by decide), batch31[56]'(by decide), batch34[4]'(by decide),
  batch34[5]'(by decide), batch34[42]'(by decide), batch38[56]'(by decide), batch39[44]'(by decide), batch39[45]'(by decide), batch39[47]'(by decide),
  batch44[10]'(by decide), batch44[11]'(by decide), batch47[0]'(by decide), batch47[41]'(by decide), batch48[2]'(by decide), batch48[32]'(by decide),
  batch49[38]'(by decide), batch49[39]'(by decide), batch49[40]'(by decide), batch49[49]'(by decide), batch50[9]'(by decide), batch50[10]'(by decide),
  batch50[35]'(by decide), batch57[23]'(by decide), batch61[7]'(by decide), batch62[6]'(by decide), batch62[36]'(by decide), batch62[38]'(by decide),
  batch72[61]'(by decide), batch93[47]'(by decide)
]
  ears := #[]
  accepted := localKeys390.contains
  exactCore := true

private def localIndex390 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901567370007, 3, [0, 4, 6, 9], 33⟩, ⟨17901567889943, 3, [0, 3, 5, 9], 33⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩,
  ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17902095843935, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095847983, 3, [1, 6, 7, 9], 35⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩,
  ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902096372239, 2, [1, 5, 6, 7, 9], 26⟩, ⟨17902104232527, 3, [0, 1, 3, 9], 31⟩, ⟨17902104236559, 3, [1, 7, 8, 9], 22⟩, ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩,
  ⟨17902112625167, 2, [1, 4, 6, 7, 9], 25⟩, ⟨17902112625175, 3, [0, 3, 4, 9], 33⟩, ⟨17902129402383, 3, [1, 3, 9], 31⟩, ⟨17902129402391, 3, [0, 3, 6, 9], 20⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903714845335, 2, [0, 3, 4, 5, 9], 22⟩,
  ⟨17903714845463, 3, [0, 7, 8, 9], 33⟩, ⟨17904243331599, 3, [1, 6, 7, 9], 30⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905862332951, 3, [0, 5, 9], 25⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩,
  ⟨18451323175575, 3, [0, 8, 9], 26⟩, ⟨18451323179543, 3, [4, 8, 9], 20⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨19001607475735, 3, [0, 3, 8], 19⟩, ⟨19001615860247, 3, [0, 3, 8, 9], 32⟩, ⟨20100590617239, 3, [0, 6, 8, 9], 20⟩,
  ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨20101127488023, 3, [0, 6, 8, 9], 20⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩,
  ⟨17901567365815, 3, [0, 3, 4, 9], 33⟩, ⟨17901567365719, 3, [0, 3, 8, 9], 36⟩, ⟨17901592531863, 3, [0, 3, 6, 9], 29⟩, ⟨17901626086295, 3, [0, 3, 5, 6], 26⟩, ⟨17901634474775, 3, [0, 6, 8, 9], 35⟩, ⟨17902095848271, 3, [1, 6, 7, 9], 47⟩,
  ⟨17902095847967, 3, [1, 7, 9], 35⟩, ⟨17902104236599, 3, [0, 7, 8, 9], 43⟩, ⟨17902104236815, 3, [1, 7, 8, 9], 47⟩, ⟨17902096110095, 3, [1, 6, 7, 9], 47⟩, ⟨17902129402519, 3, [0, 3, 6, 9], 36⟩, ⟨17902129402647, 3, [0, 3, 6, 9], 27⟩,
  ⟨17902171345431, 3, [0, 6, 8, 9], 29⟩, ⟨17904251720215, 3, [0, 7, 9], 23⟩, ⟨17910719336983, 3, [0, 3, 6, 9], 22⟩, ⟨17918738846615, 3, [0, 5, 6, 7], 25⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩,
  ⟨18176982139671, 3, [0, 5, 6, 9], 37⟩, ⟨17904285270551, 3, [0, 5, 9], 25⟩
]

private theorem localIndexSound390 : checkSeedIndex localPlan390 localIndex390 = true :=
  index_of_summary_map localPlan390 (by decide +kernel)

private def localTags390 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 396820632804496997149210753730795400483543388905134817306, 4022860717232131899340709906180179461316433890451062827, 398167533805775732820859100780809987463233544388409753643,
  393474314440736665517645571181504951978177862875345457212, 2394559359065967566777140790246541885484828790140506137, 397497040698167892856713796762196281562797152026121666586, 3065036388862362857052744223633632370134420816694345731,
  396724851833194274253298886908138029410609906476665405473, 392606270067115802788725299406132050229753521161944633386, 394527893433470267985242363018756054068352635202022866987, 1724076483106929646393377957452295901748127805924839433,
  4022860717232131899340382847367440085295850725666455571, 3735507664711080182239012998721806999004053607250067499, 395773015368644101327694212022078311463521660202910285864, 293354162562385571441771338249997671387806721741164609,
  3160818821779622307883271846162057882137265992555692036, 396251930364464724886233214272560013238885564548769054754, 4124572462336645334590571144063351256448837850214109222, 392995326278979555568147704084876101635338990889417769007,
  394234483826193062637215526259119538296561102660491808773, 393953141746592820303013853689170129615591687910817206285, 71
]

private theorem localCoverage390 :
    indexedCliqueCoverage localPlan390 localIndex390 17902104236551 34976864957439 localTags390 = true := by decide +kernel

theorem localCovered390 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104236551 x) (upper : packedSubset x 34976864957439)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan390 localIndex390 localIndexSound390
    localCoverage390 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows390 kept (equal rfl ▸ correct) noClique

private def localKeys391 : List Nat := [17902104234519, 17902104234647, 17902104234775, 17902104238615, 17902137788951, 17906399201815, 17906399202071, 17910694169111, 17910694173207]

private def localRows391 : List LiftReceipt := [liftRows153[17]'(by decide), liftRows153[23]'(by decide), liftRows153[21]'(by decide), liftRows153[24]'(by decide), liftRows153[20]'(by decide), liftRows153[19]'(by decide), liftRows153[22]'(by decide), liftRows153[18]'(by decide), liftRows153[25]'(by decide)]

private theorem alignedRows391 :
    localRows391.map (fun row => row.record.core) = localKeys391 := by rfl

private def localPlan391 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch1[56]'(by decide), batch3[2]'(by decide), batch3[25]'(by decide),
  batch3[30]'(by decide), batch3[31]'(by decide), batch6[1]'(by decide), batch6[24]'(by decide), batch6[29]'(by decide), batch6[55]'(by decide),
  batch6[57]'(by decide), batch6[59]'(by decide), batch7[22]'(by decide), batch7[51]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide),
  batch10[12]'(by decide), batch10[15]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide), batch11[35]'(by decide), batch12[40]'(by decide),
  batch12[42]'(by decide), batch15[26]'(by decide), batch15[28]'(by decide), batch17[44]'(by decide), batch17[59]'(by decide), batch18[16]'(by decide),
  batch18[39]'(by decide), batch21[12]'(by decide), batch21[19]'(by decide), batch22[22]'(by decide), batch27[32]'(by decide), batch27[37]'(by decide),
  batch28[18]'(by decide), batch31[2]'(by decide), batch31[44]'(by decide), batch31[56]'(by decide), batch34[4]'(by decide), batch34[5]'(by decide),
  batch34[7]'(by decide), batch37[46]'(by decide), batch37[47]'(by decide), batch39[34]'(by decide), batch39[44]'(by decide), batch39[45]'(by decide),
  batch39[46]'(by decide), batch39[47]'(by decide), batch44[0]'(by decide), batch44[11]'(by decide), batch44[14]'(by decide), batch44[19]'(by decide),
  batch47[1]'(by decide), batch47[42]'(by decide), batch47[62]'(by decide), batch48[36]'(by decide), batch49[33]'(by decide), batch49[36]'(by decide),
  batch49[37]'(by decide), batch49[48]'(by decide), batch50[8]'(by decide), batch50[11]'(by decide), batch50[25]'(by decide), batch50[34]'(by decide),
  batch57[15]'(by decide), batch57[22]'(by decide), batch60[21]'(by decide), batch60[60]'(by decide), batch61[6]'(by decide), batch62[36]'(by decide),
  batch62[37]'(by decide), batch81[41]'(by decide), batch82[2]'(by decide), batch82[6]'(by decide), batch82[8]'(by decide), batch90[47]'(by decide),
  batch90[52]'(by decide), batch91[6]'(by decide), batch91[11]'(by decide), batch93[62]'(by decide), batch98[0]'(by decide)
]
  ears := #[]
  accepted := localKeys391.contains
  exactCore := true

private def localIndex391 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩,
  ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨17901567623831, 3, [3, 4, 5, 9], 29⟩, ⟨17901567887895, 3, [3, 5, 6, 9], 29⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩,
  ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901584140823, 3, [0, 6, 8, 9], 26⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩,
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902104234511, 3, [6, 7, 9], 33⟩,
  ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩,
  ⟨17905887496727, 3, [0, 3, 9], 23⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17914452263447, 3, [0, 5, 9], 25⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩,
  ⟨18451323177495, 3, [6, 8, 9], 25⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨19001607473687, 3, [0, 3, 8], 19⟩, ⟨19001615860247, 3, [0, 3, 8, 9], 32⟩, ⟨20100590617239, 3, [0, 6, 8, 9], 20⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩,
  ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900453399, 3, [3, 5, 9], 19⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩,
  ⟨26698188868119, 3, [2, 3, 8], 15⟩, ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩, ⟨17901567363767, 3, [0, 3, 6, 9], 47⟩, ⟨17901567365719, 3, [0, 3, 8, 9], 36⟩, ⟨17901567367831, 3, [0, 3, 6, 9], 24⟩, ⟨17901567373975, 2, [0, 3, 4, 6, 9], 29⟩,
  ⟨17901592533655, 3, [0, 3, 8, 9], 32⟩, ⟨17901626088087, 3, [0, 3, 4, 6], 30⟩, ⟨17901634472727, 3, [0, 6, 8, 9], 26⟩, ⟨17902095850263, 3, [0, 3, 4, 9], 27⟩, ⟨17902104232791, 3, [0, 3, 8, 9], 35⟩, ⟨17902104234551, 3, [0, 7, 8, 9], 45⟩,
  ⟨17902104234583, 3, [3, 5, 6, 9], 35⟩, ⟨17902104496663, 3, [0, 4, 5, 9], 17⟩, ⟨17902129400471, 3, [0, 3, 5, 6], 36⟩, ⟨17902129404439, 3, [0, 3, 8, 9], 22⟩, ⟨17902162958871, 3, [0, 3, 4, 6], 35⟩, ⟨17902171343383, 3, [0, 3, 6, 9], 25⟩,
  ⟨17904243591703, 3, [0, 4, 7, 9], 25⟩, ⟨17904251718167, 3, [0, 7, 9], 25⟩, ⟨17910157298327, 3, [0, 3, 6, 9], 24⟩, ⟨17910686042647, 3, [0, 4, 7, 9], 25⟩, ⟨17910719334935, 3, [0, 3, 6, 9], 22⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩,
  ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨22299613874967, 3, [0, 3, 8, 9], 17⟩, ⟨22300142361111, 3, [0, 3, 7, 8], 20⟩, ⟨22300142619159, 3, [0, 4, 5, 7], 27⟩, ⟨22300150745623, 3, [0, 3, 8, 9], 20⟩, ⟨17902104234903, 3, [0, 3, 4, 5], 35⟩,
  ⟨17902104496919, 3, [0, 4, 5, 9], 29⟩, ⟨17902112623127, 3, [0, 3, 6], 30⟩, ⟨17902137789207, 3, [0, 3, 8, 9], 27⟩, ⟨17910694169367, 3, [0, 3, 6, 9], 27⟩, ⟨26701946962455, 3, [0, 2, 5, 8], 22⟩
]

private theorem localIndexSound391 : checkSeedIndex localPlan391 localIndex391 = true :=
  index_of_summary_map localPlan391 (by decide +kernel)

private def localTags391 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 4118643150060188369397556852850195800789156864455348272, 3927078284404074068174838043201993213866750124472008751,
  398550705919810311002548432725103318396427118557751083050, 396629070861888761041915960352401611835591046514861867034, 1825839472180886480550710780994706243086588218761154636, 396347734719661234720995407272220096090923981773542588440,
  3256601254607680139049466885822586283716631077012639782, 395006812903869895599108820285143826369967240087731699751, 1245159935487556992208527562648450207077839280518729794, 3927078284404074068174510350563953649944489787382759442,
  3256601347045676416148058720756978510618381233318199338, 395485669531683883966526270872188758875582082309161484327, 287354697739021073739546358991522154080139091419729951, 3160818821779622307883271846162057882137265992555692036,
  395581451964511952006173210993075353186658505896910848034, 393091165709769333190797164420639713356056201033245003848, 394240551889580491685490281121255746036540452014672576515, 6806447057057269234306104248108603104560030337472921603,
  2394559359065967566777140790297240270102682377398976518, 397012194747105233256505547109189189131495731295407767578, 4501768496800599000376152045404253719369400761453252682, 3065036388863769946131204159051781635720675229321269250,
  394623620328210265476664593962191933164574005462443163681, 393378518762847905919900671261408707396576195492665823291, 1724076483106929646393377957452295256113211104522801157, 392707977518213224787036969746553049804892019415143940115,
  293358547132814148669658390608384573762102820150054965, 149164958274911146060339661520848384753656050614276
]

private theorem localCoverage391 :
    indexedCliqueCoverage localPlan391 localIndex391 17902104234503 34976864959487 localTags391 = true := by decide +kernel

theorem localCovered391 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104234503 x) (upper : packedSubset x 34976864959487)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan391 localIndex391 localIndexSound391
    localCoverage391 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows391 kept (equal rfl ▸ correct) noClique

private def localKeys392 : List Nat := []

private def localRows392 : List LiftReceipt := []

private theorem alignedRows392 :
    localRows392.map (fun row => row.record.core) = localKeys392 := by rfl

private def localPlan392 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch6[1]'(by decide), batch10[6]'(by decide), batch10[9]'(by decide), batch10[12]'(by decide), batch10[13]'(by decide),
  batch10[17]'(by decide), batch10[18]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide),
  batch10[29]'(by decide), batch10[30]'(by decide), batch10[31]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch11[31]'(by decide),
  batch11[46]'(by decide), batch12[35]'(by decide), batch12[38]'(by decide), batch12[39]'(by decide), batch12[55]'(by decide), batch13[14]'(by decide),
  batch48[25]'(by decide), batch48[26]'(by decide), batch48[27]'(by decide), batch48[34]'(by decide), batch48[35]'(by decide), batch49[35]'(by decide),
  batch49[41]'(by decide), batch49[49]'(by decide)
]
  ears := #[]
  accepted := localKeys392.contains
  exactCore := true

private def localIndex392 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨17902095843935, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095843999, 2, [0, 1, 4, 5, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844127, 3, [1, 4, 5, 9], 42⟩,
  ⟨17902095844895, 2, [1, 4, 6, 7, 9], 30⟩, ⟨17902095844911, 3, [1, 6, 7, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩,
  ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095846935, 3, [0, 4, 6, 7], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902096107023, 3, [1, 4, 5, 9], 28⟩,
  ⟨17902096369167, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902104232527, 3, [0, 1, 3, 9], 31⟩, ⟨17902104233487, 3, [1, 3, 4, 9], 24⟩, ⟨17902104233495, 3, [0, 3, 6, 9], 32⟩, ⟨17902112622095, 2, [1, 2, 6, 7, 9], 25⟩, ⟨17902129399311, 3, [1, 5, 6, 9], 35⟩,
  ⟨17902095845071, 3, [1, 2, 7, 9], 47⟩, ⟨17902095845199, 3, [1, 2, 7, 9], 47⟩, ⟨17902095845007, 3, [1, 3, 4, 9], 47⟩, ⟨17902095849039, 2, [1, 3, 6, 7, 9], 31⟩, ⟨17902095849231, 3, [1, 6, 7, 9], 46⟩, ⟨17902104233743, 3, [3, 6, 7, 9], 35⟩,
  ⟨17902104237583, 3, [1, 3, 6, 9], 28⟩, ⟨17902096110095, 3, [1, 6, 7, 9], 47⟩
]

private theorem localIndexSound392 : checkSeedIndex localPlan392 localIndex392 = true :=
  index_of_summary_map localPlan392 (by decide +kernel)

private def localTags392 : Array Nat :=
  #[
  1245159934552325275468329946612890432459233885315399691, 392899540922055476692212622554724834746126920381220716562, 393180954432569131445780733072684606834345849136273948675, 766258092356562958214167723967159862618029464579866628,
  394719380748015940746775842023779791386151816143757901827, 383128269899792550894314210875202921572257057424474120, 293338085130036892287652527035411602107822991064694830, 383128361401144577812789527496809470538035429550981124,
  392516446175617098659630198117867304504723630166150545454, 766258001078214300603935424124469916066446611032047717, 287354697538311283366758908238010686627113056954744835, 287354606082955925832943523053781104037667149949304836,
  127152851619124198549657789170508551032459135680516
]

private theorem localCoverage392 :
    indexedCliqueCoverage localPlan392 localIndex392 17902104233479 34976864960511 localTags392 = true := by decide +kernel

theorem localCovered392 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104233479 x) (upper : packedSubset x 34976864960511)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan392 localIndex392 localIndexSound392
    localCoverage392 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows392 kept (equal rfl ▸ correct) noClique

private def localKeys393 : List Nat := [17902104363543, 17902104363671, 17902104363799, 17902104367639, 17902104625687, 17902104625943, 17902104887831, 17902104887959, 17906399330839, 17906399331095]

private def localRows393 : List LiftReceipt := [liftRows153[26]'(by decide), liftRows154[1]'(by decide), liftRows153[30]'(by decide), liftRows154[3]'(by decide), liftRows153[29]'(by decide), liftRows154[0]'(by decide), liftRows153[28]'(by decide), liftRows154[2]'(by decide), liftRows153[27]'(by decide), liftRows153[31]'(by decide)]

private theorem alignedRows393 :
    localRows393.map (fun row => row.record.core) = localKeys393 := by rfl

private def localPlan393 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch3[2]'(by decide), batch3[18]'(by decide), batch3[30]'(by decide), batch6[9]'(by decide),
  batch6[30]'(by decide), batch6[57]'(by decide), batch7[25]'(by decide), batch8[19]'(by decide), batch8[21]'(by decide), batch9[17]'(by decide),
  batch9[18]'(by decide), batch9[29]'(by decide), batch10[12]'(by decide), batch10[15]'(by decide), batch10[37]'(by decide), batch11[13]'(by decide),
  batch11[14]'(by decide), batch11[15]'(by decide), batch11[35]'(by decide), batch12[42]'(by decide), batch12[45]'(by decide), batch12[54]'(by decide),
  batch12[60]'(by decide), batch13[1]'(by decide), batch13[33]'(by decide), batch15[54]'(by decide), batch16[35]'(by decide), batch16[40]'(by decide),
  batch17[58]'(by decide), batch17[62]'(by decide), batch18[16]'(by decide), batch18[17]'(by decide), batch18[20]'(by decide), batch19[58]'(by decide),
  batch20[18]'(by decide), batch21[38]'(by decide), batch22[25]'(by decide), batch27[56]'(by decide), batch27[58]'(by decide), batch28[23]'(by decide),
  batch30[39]'(by decide), batch30[41]'(by decide), batch30[48]'(by decide), batch31[2]'(by decide), batch31[6]'(by decide), batch33[43]'(by decide),
  batch33[55]'(by decide), batch34[5]'(by decide), batch34[11]'(by decide), batch37[28]'(by decide), batch37[46]'(by decide), batch37[56]'(by decide),
  batch39[44]'(by decide), batch39[45]'(by decide), batch39[47]'(by decide), batch39[50]'(by decide), batch44[10]'(by decide), batch44[19]'(by decide),
  batch44[42]'(by decide), batch44[45]'(by decide), batch45[29]'(by decide), batch47[27]'(by decide), batch48[53]'(by decide), batch48[54]'(by decide),
  batch49[47]'(by decide), batch49[51]'(by decide), batch50[18]'(by decide), batch57[24]'(by decide), batch62[38]'(by decide), batch62[42]'(by decide),
  batch62[43]'(by decide), batch63[6]'(by decide), batch81[45]'(by decide), batch82[3]'(by decide), batch82[4]'(by decide), batch82[9]'(by decide),
  batch90[49]'(by decide), batch90[54]'(by decide), batch91[13]'(by decide), batch91[14]'(by decide)
]
  ears := #[]
  accepted := localKeys393.contains
  exactCore := true

private def localIndex393 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901567370007, 3, [0, 4, 6, 9], 33⟩,
  ⟨17901567889943, 3, [0, 3, 5, 9], 33⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩,
  ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626737175, 3, [0, 8, 9], 30⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩,
  ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17902104363535, 3, [5, 6, 7, 9], 39⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩,
  ⟨17902112625175, 3, [0, 3, 4, 9], 33⟩, ⟨17902112752151, 3, [0, 7, 9], 32⟩, ⟨17902163083799, 3, [0, 6, 9], 26⟩, ⟨17903706587799, 3, [3, 4, 5, 9], 29⟩, ⟨17903714845463, 3, [0, 7, 8, 9], 33⟩, ⟨17903715369495, 3, [0, 4, 5, 9], 33⟩,
  ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩, ⟨17905862332951, 3, [0, 5, 9], 25⟩, ⟨17905862853143, 3, [0, 3, 5, 9], 33⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩,
  ⟨17910157427223, 3, [0, 7, 8, 9], 28⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩, ⟨18451314918039, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨18451323306519, 3, [0, 4, 5], 22⟩,
  ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070735895, 3, [0, 5, 9], 19⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨19001079120407, 2, [0, 3, 5, 7, 8], 17⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩,
  ⟨20100582621719, 3, [4, 7, 8], 18⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨20100590748183, 3, [6, 8, 9], 21⟩, ⟨22300142879255, 3, [0, 3, 5, 7], 33⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22304437322263, 3, [0, 3, 5, 7], 37⟩,
  ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩, ⟨26698188997143, 3, [0, 8, 9], 17⟩, ⟨17901567365815, 3, [0, 3, 4, 9], 33⟩, ⟨17901567373975, 2, [0, 3, 4, 6, 9], 29⟩,
  ⟨17901567492791, 3, [0, 3, 5, 9], 45⟩, ⟨17901567493015, 3, [0, 3, 5, 9], 35⟩, ⟨17901568148247, 3, [0, 3, 5, 9], 29⟩, ⟨17901601571351, 3, [0, 5, 8, 9], 29⟩, ⟨17902095979063, 3, [0, 3, 4, 9], 39⟩, ⟨17902095979159, 3, [3, 4, 5, 9], 25⟩,
  ⟨17902104363575, 3, [0, 7, 8, 9], 43⟩, ⟨17902104757015, 3, [0, 3, 5, 9], 33⟩, ⟨17902137917975, 3, [0, 5, 8, 9], 25⟩, ⟨17904251847191, 3, [0, 7, 9], 25⟩, ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩, ⟨17918747230871, 3, [0, 7, 8, 9], 29⟩,
  ⟨17918747492887, 3, [0, 5, 7, 9], 23⟩, ⟨17919284101655, 3, [0, 7, 8, 9], 37⟩, ⟨22299614135063, 3, [0, 5, 8, 9], 27⟩, ⟨22300142486167, 3, [0, 3, 5, 9], 17⟩, ⟨22300142490135, 3, [0, 5, 8, 9], 31⟩, ⟨22300150874647, 3, [0, 5, 8, 9], 21⟩,
  ⟨17902104367895, 3, [0, 5, 6, 9], 31⟩, ⟨17902105018903, 3, [0, 3, 5, 9], 39⟩, ⟨17902138049303, 3, [0, 5, 8, 9], 31⟩, ⟨17902138180119, 3, [0, 5, 8, 9], 31⟩
]

private theorem localIndexSound393 : checkSeedIndex localPlan393 localIndex393 = true :=
  index_of_summary_map localPlan393 (by decide +kernel)

private def localTags393 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 3927078284404074068174835191032873011017696045725192249, 394815250962042186254337717469180211208714041916522168362,
  3927078284404074068174510350563953649944489787651592260, 395102542722616719661612040830694220152411946856051572778, 3735507572652208823695905100241729135252990699444834317, 395773065059699784551243642147633280515566127979877171240,
  4405930526064283331385158524427984232808244180318228511, 3735507572652208823695905100241729135252973076922302469, 395773013907142477289081963473643325494900526396681551912, 396347717273232146181377609136245218122112762575644131361,
  2298771172669346480575583295442775340249096694509408297, 4501768496800599000376152045404177440928872420400037913, 394527924123845012503299739941901543120759994232022372407, 1819864762097626364784643439009141757220753666291863614,
  4118643150060188369397556847851211903877053527262560280, 393186889682576505401455781301606198298875788520253161519, 4022860717232131899340382847367440085295850725666459673, 393378475009322431980618272360327393736458922938189414443,
  676480971070656484341633180091621213938817411286831113, 772259018412567832646376666830395592076687177301557256, 4405930526062884749282794308193413114644373364879392771, 3735507572652208823695905100241729135252973076922302469,
  395677281165370090750319896021474419792549770449541201960, 383128361557268530870850843358054702360747516528758817, 1724076483106929646393377957452295274558829600178503726, 397880227427999353755498171963233185183198409817247449107,
  394042983174306193928606978915343682924463641274232279056, 393857360775288702249366456999929713390260323780395208721, 71
]

private theorem localCoverage393 :
    indexedCliqueCoverage localPlan393 localIndex393 17902104363527 34976865088511 localTags393 = true := by decide +kernel

theorem localCovered393 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104363527 x) (upper : packedSubset x 34976865088511)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan393 localIndex393 localIndexSound393
    localCoverage393 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows393 kept (equal rfl ▸ correct) noClique

private def localKeys394 : List Nat := [17902104365591, 17902104365847, 17906399332887, 17906399333143]

private def localRows394 : List LiftReceipt := [liftRows154[4]'(by decide), liftRows154[6]'(by decide), liftRows154[5]'(by decide), liftRows154[7]'(by decide)]

private theorem alignedRows394 :
    localRows394.map (fun row => row.record.core) = localKeys394 := by rfl

private def localPlan394 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[56]'(by decide), batch3[25]'(by decide), batch3[51]'(by decide), batch6[1]'(by decide), batch6[23]'(by decide), batch6[55]'(by decide),
  batch7[17]'(by decide), batch8[19]'(by decide), batch9[17]'(by decide), batch9[18]'(by decide), batch9[20]'(by decide), batch10[12]'(by decide),
  batch10[15]'(by decide), batch10[27]'(by decide), batch10[29]'(by decide), batch10[37]'(by decide), batch11[14]'(by decide), batch11[35]'(by decide),
  batch12[42]'(by decide), batch15[28]'(by decide), batch15[56]'(by decide), batch20[18]'(by decide), batch21[38]'(by decide), batch22[22]'(by decide),
  batch28[18]'(by decide), batch30[39]'(by decide), batch30[40]'(by decide), batch31[6]'(by decide), batch33[45]'(by decide), batch34[5]'(by decide),
  batch34[7]'(by decide), batch37[46]'(by decide), batch37[47]'(by decide), batch39[45]'(by decide), batch39[50]'(by decide), batch44[0]'(by decide),
  batch44[45]'(by decide), batch44[48]'(by decide), batch44[55]'(by decide), batch48[52]'(by decide), batch48[56]'(by decide), batch48[58]'(by decide),
  batch62[37]'(by decide), batch82[8]'(by decide), batch89[32]'(by decide), batch90[30]'(by decide), batch90[52]'(by decide), batch90[53]'(by decide),
  batch91[11]'(by decide), batch91[12]'(by decide), batch98[33]'(by decide)
]
  ears := #[]
  accepted := localKeys394.contains
  exactCore := true

private def localIndex394 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩,
  ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩,
  ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩, ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095974999, 3, [0, 3, 5, 9], 42⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩,
  ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706589719, 3, [0, 4, 7, 9], 36⟩, ⟨17910157427223, 3, [0, 7, 8, 9], 28⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩,
  ⟨18451323177495, 3, [6, 8, 9], 25⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩, ⟨19001079120407, 2, [0, 3, 5, 7, 8], 17⟩, ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩,
  ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900453399, 3, [3, 5, 9], 19⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188997143, 3, [0, 8, 9], 17⟩, ⟨17901567363767, 3, [0, 3, 6, 9], 47⟩,
  ⟨17901567493015, 3, [0, 3, 5, 9], 35⟩, ⟨17901567494807, 3, [3, 5, 6, 9], 25⟩, ⟨17901567500951, 2, [3, 4, 5, 6, 9], 29⟩, ⟨17902095977015, 3, [0, 3, 4, 9], 41⟩, ⟨17902095981079, 3, [0, 3, 4, 9], 29⟩, ⟨17902095985175, 3, [0, 3, 4, 9], 35⟩,
  ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨22300150745623, 3, [0, 3, 8, 9], 20⟩, ⟨17901567498903, 3, [0, 3, 6, 9], 35⟩, ⟨17902095981335, 3, [0, 3, 4, 9], 33⟩, ⟨17902104496919, 3, [0, 4, 5, 9], 29⟩, ⟨17902104627735, 3, [0, 4, 5, 9], 29⟩,
  ⟨17902137789207, 3, [0, 3, 8, 9], 27⟩, ⟨17902137920023, 3, [0, 5, 8, 9], 27⟩, ⟨17902096108167, 3, [0, 3, 5, 7], 35⟩
]

private theorem localIndexSound394 : checkSeedIndex localPlan394 localIndex394 = true :=
  index_of_summary_map localPlan394 (by decide +kernel)

private def localTags394 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 3927078284404074068174834002572958283044299791061946402, 393282683807261551899434644748318752458030677983740231722,
  1245159935487556992208526057289183808993082500031320113, 3927078284404074068174510350563953649944489787382759442, 3256601345707615030337933613997087428683322303238045738, 394432061309006722889339748400065173968892504783601532967,
  392707986286955421795059609015514026826101745332499189781, 395862792399520013125005116494066210804282662481358422024, 395767040657780318915502132506122565576739110282494152712, 393851421231697957842559389508765960995670587614102491150,
  287354606081560066618430215131678573846326389437370381, 383128361155846610341972302876062007036100634200637444, 766258003220480678056249116663422599508536321567948846, 287354697560614070259491057010327185147968959023415299,
  1882724493837112049668
]

private theorem localCoverage394 :
    indexedCliqueCoverage localPlan394 localIndex394 17902104365575 34976865090559 localTags394 = true := by decide +kernel

theorem localCovered394 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104365575 x) (upper : packedSubset x 34976865090559)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan394 localIndex394 localIndexSound394
    localCoverage394 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows394 kept (equal rfl ▸ correct) noClique

private def localKeys395 : List Nat := []

private def localRows395 : List LiftReceipt := []

private theorem alignedRows395 :
    localRows395.map (fun row => row.record.core) = localKeys395 := by rfl

private def localPlan395 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[23]'(by decide), batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide),
  batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch11[13]'(by decide), batch11[15]'(by decide),
  batch11[18]'(by decide), batch12[45]'(by decide)
]
  ears := #[]
  accepted := localKeys395.contains
  exactCore := true

private def localIndex395 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩,
  ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩,
  ⟨17902095975959, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902104363535, 3, [5, 6, 7, 9], 39⟩
]

private theorem localIndexSound395 : checkSeedIndex localPlan395 localIndex395 = true :=
  index_of_summary_map localPlan395 (by decide +kernel)

private def localTags395 : Array Nat :=
  #[
  383128361356544108262829044029128422957710913357742091, 4405930526064279587951685149125090866493614898995789870, 4405930526064279247664125931328092575490459352942972931, 766258001078234398058731563830537660250957350974394370,
  287354697560609986871088005748765624650709452967903235, 287354606082954564672322058148718284770024743968309252, 9679876195801698175352984330609251549519194706443894788, 4405930526064275844892379690528806218029689998284292108,
  392606268604744423145158808409815826581429564850512990212, 392510487633440305091501027047673700087931995068905754630, 373668646917
]

private theorem localCoverage395 :
    indexedCliqueCoverage localPlan395 localIndex395 17902104364551 34976865091583 localTags395 = true := by decide +kernel

theorem localCovered395 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104364551 x) (upper : packedSubset x 34976865091583)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan395 localIndex395 localIndexSound395
    localCoverage395 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows395 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys396 : List Nat := [17902104298007, 17902104298135, 17902104298263, 17902104298391, 17902104560151, 17902104560407, 17902137852439, 17902137852567, 17906399265303, 17906399265559, 17910694232599, 17910694232727, 17910694232855, 17910694232983, 22300150809111, 22300150809239, 22300150809367, 22300150809495, 22308740743703, 22308740743831, 22308740743959, 22308740744087]

private def localRows396 : List LiftReceipt := [liftRows154[8]'(by decide), liftRows154[21]'(by decide), liftRows154[15]'(by decide), liftRows154[26]'(by decide), liftRows154[14]'(by decide), liftRows154[20]'(by decide), liftRows154[13]'(by decide), liftRows154[25]'(by decide), liftRows154[12]'(by decide), liftRows154[19]'(by decide), liftRows154[10]'(by decide), liftRows154[23]'(by decide), liftRows154[17]'(by decide), liftRows154[28]'(by decide), liftRows154[9]'(by decide), liftRows154[22]'(by decide), liftRows154[16]'(by decide), liftRows154[27]'(by decide), liftRows154[11]'(by decide), liftRows154[24]'(by decide), liftRows154[18]'(by decide), liftRows154[29]'(by decide)]

private theorem alignedRows396 :
    localRows396.map (fun row => row.record.core) = localKeys396 := by rfl

private def localPlan396 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch1[50]'(by decide), batch2[2]'(by decide), batch2[3]'(by decide),
  batch2[7]'(by decide), batch2[34]'(by decide), batch2[60]'(by decide), batch6[14]'(by decide), batch6[24]'(by decide), batch6[50]'(by decide),
  batch7[7]'(by decide), batch7[53]'(by decide), batch8[26]'(by decide), batch9[8]'(by decide), batch9[50]'(by decide), batch10[3]'(by decide),
  batch10[15]'(by decide), batch11[1]'(by decide), batch11[54]'(by decide), batch12[42]'(by decide), batch12[44]'(by decide), batch15[22]'(by decide),
  batch15[42]'(by decide), batch15[44]'(by decide), batch16[39]'(by decide), batch17[58]'(by decide), batch18[16]'(by decide), batch18[38]'(by decide),
  batch18[45]'(by decide), batch19[1]'(by decide), batch20[2]'(by decide), batch21[12]'(by decide), batch21[16]'(by decide), batch21[44]'(by decide),
  batch22[25]'(by decide), batch27[30]'(by decide), batch27[45]'(by decide), batch27[47]'(by decide), batch28[24]'(by decide), batch28[41]'(by decide),
  batch29[36]'(by decide), batch29[51]'(by decide), batch30[46]'(by decide), batch31[2]'(by decide), batch31[5]'(by decide), batch33[54]'(by decide),
  batch34[4]'(by decide), batch34[5]'(by decide), batch34[10]'(by decide), batch37[46]'(by decide), batch37[50]'(by decide), batch38[56]'(by decide),
  batch39[2]'(by decide), batch39[10]'(by decide), batch39[36]'(by decide), batch39[44]'(by decide), batch39[49]'(by decide), batch45[29]'(by decide),
  batch47[18]'(by decide), batch49[46]'(by decide), batch49[51]'(by decide), batch60[41]'(by decide), batch60[43]'(by decide), batch62[36]'(by decide),
  batch62[40]'(by decide), batch72[62]'(by decide), batch81[45]'(by decide), batch81[47]'(by decide), batch81[62]'(by decide), batch81[63]'(by decide),
  batch90[34]'(by decide), batch90[54]'(by decide), batch97[32]'(by decide)
]
  ears := #[]
  accepted := localKeys396.contains
  exactCore := true

private def localIndex396 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩,
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567623831, 3, [3, 4, 5, 9], 29⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩,
  ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩, ⟨17901592855063, 3, [3, 5, 6, 7], 27⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901634535959, 3, [3, 6, 8, 9], 25⟩, ⟨17901659701783, 3, [3, 6, 8], 26⟩,
  ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902096433687, 3, [0, 3, 5, 7], 27⟩, ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17902104297999, 3, [5, 6, 7, 9], 43⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩,
  ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903714910743, 3, [0, 7, 9], 31⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩,
  ⟨17905895883287, 3, [0, 5, 8, 9], 23⟩, ⟨17906391073303, 3, [0, 5, 7, 9], 33⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17914443940375, 3, [0, 3, 7, 9], 29⟩, ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩,
  ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451323437591, 3, [0, 4, 9], 20⟩, ⟨18451348406807, 2, [0, 2, 3, 6, 7], 18⟩,
  ⟨18455609819671, 3, [0, 5, 9], 23⟩, ⟨18459904786967, 3, [3, 4, 7], 23⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨19001079054871, 3, [0, 3, 8, 9], 36⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩,
  ⟨20100590617239, 3, [0, 6, 8, 9], 20⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨20100590682647, 2, [0, 3, 4, 6, 8], 16⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩,
  ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩, ⟨26697685615127, 3, [3, 6, 7, 8], 16⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188931607, 3, [0, 3, 8], 17⟩, ⟨17901568148247, 3, [0, 3, 5, 9], 29⟩,
  ⟨17901600981783, 3, [0, 3, 9], 17⟩, ⟨17902104298039, 3, [0, 7, 8, 9], 45⟩, ⟨17902104757015, 3, [0, 3, 5, 9], 33⟩, ⟨17910190850711, 3, [0, 3, 6, 9], 32⟩, ⟨17910190916119, 3, [0, 3, 6, 9], 36⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩,
  ⟨17918747296279, 3, [0, 7, 8, 9], 29⟩, ⟨18451323240983, 3, [0, 4, 5, 8], 37⟩, ⟨22299614135063, 3, [0, 5, 8, 9], 27⟩, ⟨22299614200343, 3, [0, 5, 8, 9], 20⟩, ⟨22299647427223, 3, [0, 3, 5, 8], 32⟩, ⟨22299647427351, 3, [0, 3, 8, 9], 23⟩,
  ⟨17902096433815, 3, [0, 3, 5, 7], 29⟩, ⟨17902105018903, 3, [0, 3, 5, 9], 39⟩, ⟨22300184298007, 3, [0, 3, 8, 9], 36⟩
]

private theorem localIndexSound396 : checkSeedIndex localPlan396 localIndex396 = true :=
  index_of_summary_map localPlan396 (by decide +kernel)

private def localTags396 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 397874223488842295739332117311961238047281272051636043802, 4022860717232131899340709985444609879298389247284674603, 3256601346711155710315749506633040063898931432851963947,
  395773021214762170391863718355561960449053207242568368167, 4022860717232131899340382847367440085295868279466364962, 393857378404296804864980931753827255471809591963724742699, 3831295851486814617343983044943342565509482891376332813,
  395294101743671218315713341478492677079769256236790972457, 478972085685111512794651890763526308240206075111936026, 3831295851486814617343983044943342565509482891107762189, 398550664998076681614657160013927797861261929401517998121,
  397018115290327264086368828559628898270126808058934263842, 397491099603625823524742530555173660751376605005279072302, 3160818821779622329104513709744480350614028011330146355, 398454828489554238749436421400610240648275509508510777378,
  3160818821779622307883271846162134252810388823722233885, 396060367051700106084902939234204974762460422511150956578, 772266325922135034277115423982393517056838908147404835, 3065036388862362857052744223633632370134420816694345731,
  397778442517539576586526286619626965071468471372616957985, 392510489095811684735077902716935155905777912921056940080, 2969248201149995762469638659439970824513218474975100971, 396922433792701345659361311866398185240842444573639770144,
  392707999440693189385048208872060949131030932166105501741, 2969248110027757063383897408405693854028420031537418262, 4501768588389761572451199941590707802488423243602526240, 4501768496800599000376152045404253590242755225504976950,
  2496313578996309555563342700268985579366018725312139266, 399029591777432646419618279579355383922948777557230616607, 392612199471027404022772470988622021697970978452197412912, 4405930526064282310241774297784007539261639713162137604,
  24181341986035144965720796608296025001990
]

private theorem localCoverage396 :
    indexedCliqueCoverage localPlan396 localIndex396 17902104297991 34976865018879 localTags396 = true := by decide +kernel

theorem localCovered396 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104297991 x) (upper : packedSubset x 34976865018879)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan396 localIndex396 localIndexSound396
    localCoverage396 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows396 kept (equal rfl ▸ correct) noClique

private def localKeys397 : List Nat := [17902104302103, 17902104302231, 17902104302359, 17902104302487, 17910694236695, 17910694236823, 17910694236951, 17910694237079, 22300150813207, 22300150813335, 22300150813463, 22300150813591, 22308740747799, 22308740747927, 22308740748055, 22308740748183]

private def localRows397 : List LiftReceipt := [liftRows154[30]'(by decide), liftRows155[6]'(by decide), liftRows155[2]'(by decide), liftRows155[10]'(by decide), liftRows155[0]'(by decide), liftRows155[8]'(by decide), liftRows155[4]'(by decide), liftRows155[12]'(by decide), liftRows154[31]'(by decide), liftRows155[7]'(by decide), liftRows155[3]'(by decide), liftRows155[11]'(by decide), liftRows155[1]'(by decide), liftRows155[9]'(by decide), liftRows155[5]'(by decide), liftRows155[13]'(by decide)]

private theorem alignedRows397 :
    localRows397.map (fun row => row.record.core) = localKeys397 := by rfl

private def localPlan397 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[33]'(by decide), batch1[50]'(by decide), batch2[2]'(by decide), batch2[7]'(by decide), batch2[26]'(by decide), batch2[34]'(by decide),
  batch2[60]'(by decide), batch3[2]'(by decide), batch3[30]'(by decide), batch6[30]'(by decide), batch6[50]'(by decide), batch6[57]'(by decide),
  batch7[7]'(by decide), batch7[11]'(by decide), batch8[16]'(by decide), batch9[8]'(by decide), batch9[50]'(by decide), batch10[15]'(by decide),
  batch10[37]'(by decide), batch11[1]'(by decide), batch11[8]'(by decide), batch11[35]'(by decide), batch12[42]'(by decide), batch13[32]'(by decide),
  batch15[22]'(by decide), batch15[42]'(by decide), batch15[44]'(by decide), batch16[39]'(by decide), batch17[42]'(by decide), batch17[43]'(by decide),
  batch17[53]'(by decide), batch27[45]'(by decide), batch27[47]'(by decide), batch28[19]'(by decide), batch29[51]'(by decide), batch30[33]'(by decide),
  batch31[2]'(by decide), batch31[5]'(by decide), batch33[37]'(by decide), batch39[2]'(by decide), batch39[44]'(by decide), batch39[47]'(by decide),
  batch44[19]'(by decide), batch48[46]'(by decide), batch62[6]'(by decide), batch62[14]'(by decide), batch62[15]'(by decide), batch62[38]'(by decide)
]
  ears := #[]
  accepted := localKeys397.contains
  exactCore := true

private def localIndex397 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩,
  ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901567889943, 3, [0, 3, 5, 9], 33⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩,
  ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901634535959, 3, [3, 6, 8, 9], 25⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17902163018263, 3, [0, 3, 4], 26⟩,
  ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903714910743, 3, [0, 7, 9], 31⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩,
  ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩, ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451323179543, 3, [4, 8, 9], 20⟩, ⟨18459904786967, 3, [3, 4, 7], 23⟩, ⟨19001070670359, 3, [0, 3, 8], 19⟩,
  ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨19001079054871, 3, [0, 3, 8, 9], 36⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩,
  ⟨17901567373975, 2, [0, 3, 4, 6, 9], 29⟩, ⟨17902095913527, 3, [0, 3, 7, 9], 51⟩, ⟨17918738846615, 3, [0, 5, 6, 7], 25⟩, ⟨17918738911895, 3, [0, 3, 7, 9], 25⟩, ⟨17918738912023, 3, [0, 3, 7, 9], 23⟩, ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩
]

private theorem localIndexSound397 : checkSeedIndex localPlan397 localIndex397 = true :=
  index_of_summary_map localPlan397 (by decide +kernel)

private def localTags397 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 396245946976672288827326373595614034539686361734315966490, 4022860717232131899340708480068418427491514994469568555, 394910974935027755238804903564151707259842559466839932971,
  478972085685111512784265870940739362812865290739519504, 3831295851486814617343983044943342565509482891107762189, 396730816312586266829065499301918034439029903548811444265, 395964521682978690834431243977376325618565824607909511202,
  393953128683865813547407203032009040285976166160725446693, 2490341791983227017628437837893518433516408450903969812, 4124626537897226577998544680402161758920547398414499871, 4118643150060188369397556852817554711425278541054869551,
  393761595971446441524824352626437211118367130412596068399, 1245159935487556992208527166438729196078666325913440270, 3927078284404074068174510350563953649944489787382759442, 3262603733155145264634132532442586609265695297316257834,
  395773015367728391950383244750031356928414173314666725415, 394048905270219003683507362380147661802662892577577766943, 394144687612683045770376872217034891489688413852507045895, 5630173134966326203641632063496
]

private theorem localCoverage397 :
    indexedCliqueCoverage localPlan397 localIndex397 17902104302087 34976865022975 localTags397 = true := by decide +kernel

theorem localCovered397 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104302087 x) (upper : packedSubset x 34976865022975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan397 localIndex397 localIndexSound397
    localCoverage397 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows397 kept (equal rfl ▸ correct) noClique

private def localKeys398 : List Nat := [17902104300055, 17902104300311, 17902104304151, 17906399267351, 17906399267607, 17910694234647, 17910694238743]

private def localRows398 : List LiftReceipt := [liftRows155[14]'(by decide), liftRows155[17]'(by decide), liftRows155[19]'(by decide), liftRows155[16]'(by decide), liftRows155[18]'(by decide), liftRows155[15]'(by decide), liftRows155[20]'(by decide)]

private theorem alignedRows398 :
    localRows398.map (fun row => row.record.core) = localKeys398 := by rfl

private def localPlan398 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[33]'(by decide), batch1[56]'(by decide), batch2[7]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide),
  batch2[20]'(by decide), batch2[21]'(by decide), batch3[25]'(by decide), batch3[31]'(by decide), batch6[19]'(by decide), batch6[29]'(by decide),
  batch6[55]'(by decide), batch6[59]'(by decide), batch7[22]'(by decide), batch7[53]'(by decide), batch8[14]'(by decide), batch9[50]'(by decide),
  batch10[15]'(by decide), batch11[35]'(by decide), batch12[42]'(by decide), batch13[32]'(by decide), batch15[28]'(by decide), batch15[47]'(by decide),
  batch17[44]'(by decide), batch17[59]'(by decide), batch20[2]'(by decide), batch21[12]'(by decide), batch21[16]'(by decide), batch22[22]'(by decide),
  batch27[37]'(by decide), batch27[47]'(by decide), batch27[49]'(by decide), batch31[5]'(by decide), batch33[37]'(by decide), batch33[54]'(by decide),
  batch34[5]'(by decide), batch34[7]'(by decide), batch37[46]'(by decide), batch37[47]'(by decide), batch39[2]'(by decide), batch39[47]'(by decide),
  batch39[49]'(by decide), batch41[10]'(by decide), batch44[33]'(by decide), batch48[36]'(by decide), batch48[45]'(by decide), batch49[48]'(by decide),
  batch59[62]'(by decide), batch62[16]'(by decide), batch62[36]'(by decide), batch62[37]'(by decide), batch81[1]'(by decide), batch81[44]'(by decide),
  batch81[47]'(by decide), batch82[8]'(by decide), batch89[25]'(by decide), batch89[40]'(by decide), batch90[48]'(by decide)
]
  ears := #[]
  accepted := localKeys398.contains
  exactCore := true

private def localIndex398 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17901567887895, 3, [3, 5, 6, 9], 29⟩,
  ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901634535959, 3, [3, 6, 8, 9], 25⟩,
  ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17902163018263, 3, [0, 3, 4], 26⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩,
  ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17914443940375, 3, [0, 3, 7, 9], 29⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩,
  ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451314854423, 3, [0, 7, 8], 22⟩, ⟨19001079054871, 3, [0, 3, 8, 9], 36⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩,
  ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900453399, 3, [3, 5, 9], 19⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩,
  ⟨26698188931607, 3, [0, 3, 8], 17⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901567439383, 3, [0, 4, 6, 9], 32⟩, ⟨17902095850263, 3, [0, 3, 4, 9], 27⟩, ⟨17902095911479, 3, [0, 3, 7, 9], 51⟩, ⟨17902104496663, 3, [0, 4, 5, 9], 17⟩,
  ⟨17910148975383, 3, [0, 3, 4, 7], 25⟩, ⟨17918738913815, 3, [0, 3, 7, 9], 29⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨22299605555735, 3, [0, 3, 7, 8], 20⟩, ⟨22299613940247, 3, [0, 3, 8, 9], 17⟩,
  ⟨22299614200343, 3, [0, 5, 8, 9], 20⟩, ⟨22300150745623, 3, [0, 3, 8, 9], 20⟩, ⟨17901567433367, 3, [0, 3, 6, 9], 36⟩, ⟨17901567691543, 3, [0, 4, 5, 9], 29⟩, ⟨17902104300183, 3, [0, 3, 4, 5], 36⟩
]

private theorem localIndexSound398 : checkSeedIndex localPlan398 localIndex398 = true :=
  index_of_summary_map localPlan398 (by decide +kernel)

private def localTags398 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 4118643150060188369397556852824808284788865960588415018, 3927078284404074068174836379405744618802074309724536879,
  393953154991051397525800630921618757999350150690545270826, 3735507572652208823695905100241729135252990639312146448, 394527843741834786505305858478530496558532623149820346408, 1245159935487556992208526532666621412199765565315747840,
  3927078284404074068174510350563953649944489787382759442, 3256601346309744678640880936939035406148451989640118314, 395102538338825418924793112714545674633760356284622176295, 392995337969922203813850053263518367489665264830989602843,
  676467817154507092641818130364767764789589455747088392, 772248787566595338347989893897814528543161025688698888, 4405930526062884749282794308193412985514631574122135555, 3735507572652208823695905100241729135252973076922302469,
  3262611040641030153082324012386304132065603644134326312, 397018156303406141986346083519042951000741806468277731367, 383128361289653463525301537289048838084245133758763032, 394144695010778257322771566004089901484399544675193913390,
  766258003220478976706722074273523214177865101495898114, 287354697493707410993129215385694951116798815646253059, 1882723649386412113924
]

private theorem localCoverage398 :
    indexedCliqueCoverage localPlan398 localIndex398 17902104300039 34976865025023 localTags398 = true := by decide +kernel

theorem localCovered398 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104300039 x) (upper : packedSubset x 34976865025023)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan398 localIndex398 localIndexSound398
    localCoverage398 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows398 kept (equal rfl ▸ correct) noClique

private def localKeys399 : List Nat := []

private def localRows399 : List LiftReceipt := []

private theorem alignedRows399 :
    localRows399.map (fun row => row.record.core) = localKeys399 := by rfl

private def localPlan399 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[15]'(by decide), batch2[26]'(by decide), batch6[18]'(by decide), batch6[19]'(by decide),
  batch10[37]'(by decide), batch11[1]'(by decide), batch11[5]'(by decide)
]
  ears := #[]
  accepted := localKeys399.contains
  exactCore := true

private def localIndex399 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩,
  ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩
]

private theorem localIndexSound399 : checkSeedIndex localPlan399 localIndex399 = true :=
  index_of_summary_map localPlan399 (by decide +kernel)

private def localTags399 : Array Nat :=
  #[
  383128361245037660011240560813742124597609651682148363, 4405930526064278567109776683168235303998323078545408046, 4405930526064278226811832871654167357738106561308921860, 766258001078234398043154673254933177365365861986537472,
  287354697449106260878434890041086941052339902006689795, 287354606082953884112780513130326185648777431102652420, 9679873272843025003944209169522657553497607688365670404, 4405930526064277546262675920352844913874483186491588620,
  392702049576048541198795820584523813764413012646534909956, 392318925690832068984206233590051748925715315085088854021, 373668646917
]

private theorem localCoverage399 :
    indexedCliqueCoverage localPlan399 localIndex399 17902104299015 34976865026047 localTags399 = true := by decide +kernel

theorem localCovered399 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104299015 x) (upper : packedSubset x 34976865026047)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan399 localIndex399 localIndexSound399
    localCoverage399 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows399 kept (equal rfl ▸ correct) noClique

private def localKeys400 : List Nat := [17902104429079, 17902104429335, 17902104431127, 17902104431383, 17902104691223, 17902104691479, 17906399396375, 17906399396631, 17906399398423, 17906399398679]

private def localRows400 : List LiftReceipt := [liftRows155[21]'(by decide), liftRows155[24]'(by decide), liftRows155[27]'(by decide), liftRows155[29]'(by decide), liftRows155[23]'(by decide), liftRows155[26]'(by decide), liftRows155[22]'(by decide), liftRows155[25]'(by decide), liftRows155[28]'(by decide), liftRows155[30]'(by decide)]

private theorem alignedRows400 :
    localRows400.map (fun row => row.record.core) = localKeys400 := by rfl

private def localPlan400 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[56]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide),
  batch2[34]'(by decide), batch3[25]'(by decide), batch3[51]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide), batch6[19]'(by decide),
  batch6[55]'(by decide), batch7[7]'(by decide), batch7[17]'(by decide), batch7[53]'(by decide), batch8[14]'(by decide), batch8[23]'(by decide),
  batch9[18]'(by decide), batch9[23]'(by decide), batch10[15]'(by decide), batch10[37]'(by decide), batch11[1]'(by decide), batch11[5]'(by decide),
  batch11[8]'(by decide), batch11[15]'(by decide), batch12[42]'(by decide), batch12[44]'(by decide), batch13[1]'(by decide), batch15[28]'(by decide),
  batch15[44]'(by decide), batch15[47]'(by decide), batch15[59]'(by decide), batch17[58]'(by decide), batch17[62]'(by decide), batch19[61]'(by decide),
  batch21[38]'(by decide), batch22[22]'(by decide), batch22[25]'(by decide), batch27[47]'(by decide), batch27[49]'(by decide), batch27[61]'(by decide),
  batch30[39]'(by decide), batch30[43]'(by decide), batch33[47]'(by decide), batch33[54]'(by decide), batch34[5]'(by decide), batch34[7]'(by decide),
  batch34[10]'(by decide), batch37[46]'(by decide), batch37[47]'(by decide), batch37[50]'(by decide), batch39[2]'(by decide), batch39[49]'(by decide),
  batch41[10]'(by decide), batch41[61]'(by decide), batch44[45]'(by decide), batch44[61]'(by decide), batch48[45]'(by decide), batch48[46]'(by decide),
  batch48[63]'(by decide), batch49[7]'(by decide), batch49[51]'(by decide), batch62[33]'(by decide), batch62[37]'(by decide), batch62[40]'(by decide),
  batch81[45]'(by decide), batch81[47]'(by decide), batch82[8]'(by decide), batch82[9]'(by decide), batch85[25]'(by decide), batch89[34]'(by decide),
  batch89[40]'(by decide), batch89[49]'(by decide), batch90[33]'(by decide), batch90[35]'(by decide), batch90[50]'(by decide), batch90[51]'(by decide),
  batch98[32]'(by decide)
]
  ears := #[]
  accepted := localKeys400.contains
  exactCore := true

private def localIndex400 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩, ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩,
  ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901592723991, 3, [0, 3, 5, 9], 37⟩,
  ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626278423, 3, [4, 5, 6, 9], 35⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩,
  ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902095975055, 3, [0, 1, 5, 9], 37⟩, ⟨17902104240663, 3, [0, 3, 4, 9], 30⟩, ⟨17902104297999, 3, [5, 6, 7, 9], 43⟩, ⟨17902112752151, 3, [0, 7, 9], 32⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩,
  ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17903706653207, 3, [0, 5, 7, 9], 25⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17910149104151, 3, [0, 3, 7, 9], 37⟩,
  ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩, ⟨17923570680343, 3, [0, 3, 7, 9], 27⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451314854423, 3, [0, 7, 8], 22⟩, ⟨18451314983447, 3, [0, 5, 8, 9], 21⟩,
  ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070797335, 3, [0, 3, 5, 7], 25⟩, ⟨20100582425111, 3, [4, 7, 8], 18⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩,
  ⟨20100590682647, 2, [0, 3, 4, 6, 8], 16⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900453399, 3, [3, 5, 9], 19⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26698188931607, 3, [0, 3, 8], 17⟩,
  ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901559173783, 3, [0, 3, 5, 9], 33⟩, ⟨17901567493015, 3, [0, 3, 5, 9], 35⟩, ⟨17901567566359, 3, [4, 5, 6, 9], 31⟩, ⟨17902095911479, 3, [0, 3, 7, 9], 51⟩, ⟨17902095913527, 3, [0, 3, 7, 9], 51⟩,
  ⟨17902096040503, 3, [0, 3, 7, 9], 41⟩, ⟨17902096630551, 3, [0, 3, 5, 9], 33⟩, ⟨17902104757015, 3, [0, 3, 5, 9], 33⟩, ⟨17918739300887, 3, [0, 5, 7, 9], 23⟩, ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨17918747296279, 3, [0, 7, 8, 9], 29⟩,
  ⟨22299614135063, 3, [0, 5, 8, 9], 27⟩, ⟨22299614200343, 3, [0, 5, 8, 9], 20⟩, ⟨22300150745623, 3, [0, 3, 8, 9], 20⟩, ⟨22300150874647, 3, [0, 5, 8, 9], 21⟩, ⟨26697652128279, 3, [0, 3, 8, 9], 21⟩, ⟨17901567560343, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901567691543, 3, [0, 4, 5, 9], 29⟩, ⟨17901568344599, 3, [0, 3, 5, 9], 29⟩, ⟨17902096304663, 3, [0, 4, 5, 7], 29⟩, ⟨17902096564759, 3, [0, 3, 5, 7], 29⟩, ⟨17902104429207, 3, [0, 3, 5, 9], 35⟩, ⟨17902104433175, 3, [0, 5, 6, 9], 31⟩,
  ⟨17902104433431, 3, [0, 5, 6, 9], 33⟩
]

private theorem localIndexSound400 : checkSeedIndex localPlan400 localIndex400 = true :=
  index_of_summary_map localPlan400 (by decide +kernel)

private def localTags400 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 3735507572653603662562425764701996504151837602890055723, 395677234397339996906614657552276549300441445102424490024,
  3160818821779622307883271846162134492618906206876143648, 396251927532762103030610193944833860966581310594381971490, 293368777846369184330674089871106042649496286713286719, 3160818821779622307883271846162057882137265992555692036,
  396060364128674531018170554530915167419739281276889661474, 397018188365409130610454782210280671304571025719694659620, 2298771172557839351785218498191606824762898498059898926, 4501768496800599000376152045404177440928872420400037913,
  393570022336200680800522236871011298687825409922113343540, 383128361624174828716679461789218699362935541319733309, 383128361557249794202503889487559497287741545668673582, 670475569723404574146322962914613569420930949025234990,
  399789841452553277168801833587944330624138750246078578696, 394336327014878060415526330549242794345969819282202693656, 394432029065093762600416144318626438213946535191790485511, 287354606081560066311764777170055204123011512837275656,
  3160818821779622307883271846162057882137265992555692036, 396156146561502586807642225422858501542525043554025668642, 397113995643742720620354706565804554521641550721616908352, 399406678198227049873448412962181845319075972649992261679,
  2298771080231360411963252728277938891659957359500398600, 4501768496800599000376152045404177440928872420400037913, 3927078284404074068174835111759980204533003108210708532, 394144725702825565216915563121755624155156940534967894058,
  772250249448723842777875467527755838798858922643689488, 766258092534978447926438048688506223557583939253305347, 287354697516007815909292917588767224461302344116862979, 287354606081560066311760018684421282615992387258679300,
  383128269901191813275508244149680489626793126491193348, 383128269899792572250550870739454667334567487330713646, 4405930526062884770628650895240798920884911714257272878, 293362930723395588238657452859918273405540046833324041,
  383128361534949389286340187284487243547125655471521796, 766395473934179076148606923634889135429922863348056110, 383128269899792550894309531554942025681174849200062467, 4405930526062884770571536263622215931085776955743273006,
  4405930526062884749283119227765824770773988993024069642, 51042869400924782092382382234248474726404
]

private theorem localCoverage400 :
    indexedCliqueCoverage localPlan400 localIndex400 17902104429063 34976865157119 localTags400 = true := by decide +kernel

theorem localCovered400 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104429063 x) (upper : packedSubset x 34976865157119)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan400 localIndex400 localIndexSound400
    localCoverage400 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows400 kept (equal rfl ▸ correct) noClique

private def localKeys401 : List Nat := [17902104265231]

private def localRows401 : List LiftReceipt := [liftRows155[31]'(by decide)]

private theorem alignedRows401 :
    localRows401.map (fun row => row.record.core) = localKeys401 := by rfl

private def localPlan401 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[40]'(by decide), batch0[45]'(by decide), batch1[13]'(by decide), batch1[22]'(by decide), batch1[30]'(by decide), batch6[1]'(by decide),
  batch10[12]'(by decide), batch10[17]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide),
  batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[39]'(by decide), batch10[46]'(by decide), batch10[47]'(by decide),
  batch10[50]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide), batch10[54]'(by decide), batch10[56]'(by decide), batch10[60]'(by decide),
  batch11[51]'(by decide), batch12[40]'(by decide), batch12[43]'(by decide), batch12[62]'(by decide), batch13[19]'(by decide), batch17[19]'(by decide),
  batch18[61]'(by decide), batch20[54]'(by decide), batch31[47]'(by decide), batch37[23]'(by decide), batch48[26]'(by decide), batch48[32]'(by decide),
  batch48[35]'(by decide), batch48[37]'(by decide), batch48[38]'(by decide), batch48[39]'(by decide), batch48[40]'(by decide), batch48[41]'(by decide),
  batch49[42]'(by decide), batch49[43]'(by decide), batch49[44]'(by decide), batch49[45]'(by decide), batch49[50]'(by decide), batch63[5]'(by decide)
]
  ears := #[]
  accepted := localKeys401.contains
  exactCore := true

private def localIndex401 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨18451851657743, 3, [1, 7, 9], 28⟩, ⟨20101119099407, 3, [6, 7, 9], 22⟩, ⟨26698188866063, 3, [2, 9], 19⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩,
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844895, 2, [1, 4, 6, 7, 9], 30⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩,
  ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095848983, 2, [0, 3, 4, 6, 9], 30⟩, ⟨17902095876639, 3, [7, 8, 9], 32⟩, ⟨17902095876655, 2, [0, 1, 3, 7, 9], 29⟩,
  ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩,
  ⟨17902096400911, 2, [1, 3, 5, 7, 9], 26⟩, ⟨17902104234511, 3, [6, 7, 9], 33⟩, ⟨17902104265239, 3, [5, 6, 7, 9], 39⟩, ⟨17902112653839, 3, [5, 6, 9], 26⟩, ⟨17902129431055, 3, [1, 3, 7, 9], 41⟩, ⟨17904243360271, 2, [0, 1, 3, 7, 9], 22⟩,
  ⟨17906390843919, 3, [1, 3, 7, 9], 41⟩, ⟨17910694167055, 3, [1, 7, 8, 9], 26⟩, ⟨19001607504399, 2, [2, 3, 5, 7, 9], 17⟩, ⟨22300142354959, 3, [5, 7, 9], 18⟩, ⟨17902095845199, 3, [1, 2, 7, 9], 47⟩, ⟨17902095848271, 3, [1, 6, 7, 9], 47⟩,
  ⟨17902095849231, 3, [1, 6, 7, 9], 46⟩, ⟨17902095876943, 3, [1, 2, 7, 9], 37⟩, ⟨17902095877711, 3, [1, 2, 7, 9], 39⟩, ⟨17902095877903, 3, [1, 4, 5, 9], 33⟩, ⟨17902095880783, 3, [1, 6, 7, 9], 39⟩, ⟨17902095880975, 3, [1, 6, 7, 9], 47⟩,
  ⟨17902104265295, 3, [1, 7, 8, 9], 39⟩, ⟨17902104265487, 3, [1, 7, 8, 9], 45⟩, ⟨17902104266255, 3, [3, 6, 7, 9], 33⟩, ⟨17902104269327, 3, [1, 7, 8, 9], 35⟩, ⟨17902104527375, 3, [5, 6, 7, 9], 33⟩, ⟨17919284101647, 3, [1, 7, 9], 27⟩
]

private theorem localIndexSound401 : checkSeedIndex localPlan401 localIndex401 = true :=
  index_of_summary_map localPlan401 (by decide +kernel)

private def localTags401 : Array Nat :=
  #[
  478910794450826953201532638431650909094371805115383818, 3831295851486814617343983044943342565509482891107762189, 395198319310441735841588306108157999299374308635896840233, 4405930526064281289436532788897689528702289440191615005,
  394234545116914430057226861035344210763060580214033289237, 394042983174306193950051490326240398122035764051973705747, 287354606081560066618430690494609030334278804827541541, 383128269901197938415228086485905934289754863262629892,
  383128269899792572203820991294266361321168917153185838, 4405930526062884770696152022052351908285209740550733870, 394719407055045412703028045641955829706870208356456206342, 293336623916931083971436017948362214292259659592237059,
  293345392882153578991883993774211425345118795033608196, 574789686031515184864797501077689562516513641663954948, 393474247120583691351097623534375564791108272808920612871, 4405930526062884749282801918979865923640587317124726792,
  392893611518656777284838543480449601537596240748125818898, 389142349984836513084203403602567031841319097897193483, 393180954432569131445780735766419163502369289919367942188, 393085173461265013392133012023378365502930081377494962195,
  394144691997187957763085301438062286186390688077218779174, 4405930526064291157614468023335266552772615916841467975, 393180954432569131467079535098375911404272331056902049802, 383128269899824558870925733376717610446930674513809422,
  394426107059522666143196565667167334343291971896466604078, 393570010553868161433909675913908822060244686179773124621, 393378447149758287995711964326872395947805725146373947395, 6892969898159072303153737367555
]

private theorem localCoverage401 :
    indexedCliqueCoverage localPlan401 localIndex401 17902104265223 34976864993279 localTags401 = true := by decide +kernel

theorem localCovered401 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104265223 x) (upper : packedSubset x 34976864993279)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan401 localIndex401 localIndexSound401
    localCoverage401 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows401 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys402 : List Nat := []

private def localRows402 : List LiftReceipt := []

private theorem alignedRows402 :
    localRows402.map (fun row => row.record.core) = localKeys402 := by rfl

private def localPlan402 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[23]'(by decide), batch10[12]'(by decide), batch10[20]'(by decide), batch10[22]'(by decide), batch10[24]'(by decide), batch10[27]'(by decide),
  batch10[29]'(by decide), batch10[30]'(by decide), batch10[37]'(by decide), batch10[50]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide),
  batch10[54]'(by decide), batch10[56]'(by decide), batch10[60]'(by decide), batch11[13]'(by decide), batch12[43]'(by decide), batch12[45]'(by decide)
]
  ears := #[]
  accepted := localKeys402.contains
  exactCore := true

private def localIndex402 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902095844951, 3, [3, 6, 9], 40⟩, ⟨17902095845015, 2, [0, 2, 3, 4, 9], 30⟩, ⟨17902095845143, 2, [0, 3, 6, 7, 9], 30⟩, ⟨17902095845967, 2, [1, 2, 4, 7, 9], 31⟩,
  ⟨17902095846159, 2, [1, 6, 7, 9], 31⟩, ⟨17902095846927, 2, [1, 4, 6, 7, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095876695, 3, [3, 5, 7, 9], 53⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩,
  ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095877655, 2, [0, 4, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902104265239, 3, [5, 6, 7, 9], 39⟩, ⟨17902104363535, 3, [5, 6, 7, 9], 39⟩
]

private theorem localIndexSound402 : checkSeedIndex localPlan402 localIndex402 = true :=
  index_of_summary_map localPlan402 (by decide +kernel)

private def localTags402 : Array Nat :=
  #[
  293354161847376074012331969600136285343312026601717770, 383128361289641532384870253666057805920912269403619332, 383128361401144577812789527496809469379202950699352110, 670475569723400490716381536784773387897397767108624430,
  772259018278763361455192927981181208653820713427468296, 766258092468061580189068578909970088274398568970977283, 287354697605213178679983856724154414962531482240024579, 4405930526062884749282794308122011929545892858619101188,
  393372516375177367553075526530286007031237720981039484944, 393180954432569131445780408712559543828144750540779360266, 392803751091422118357507156770846543238987112893288484869, 4405930526064281629703001940199754750655077331002327111,
  287354606081592754666187692329357326924914720325898252, 383128269901185688187711370398803321250262304458407940, 4405930526062884749282794308122010821614785596695314478, 392606268604744423123896353888210968689779147915534602253,
  392510487633440305070248631888186119116016058101846446090, 393282655947942708625744140216843103987936906644751061007, 293339546764100529387558063327201967695170382767390791, 383128361222736574530343016733742944103011471636430852,
  383128361178134743850914849512208043030467296081674286, 2748592750619346993198
]

private theorem localCoverage402 :
    indexedCliqueCoverage localPlan402 localIndex402 17902104396295 34976865124351 localTags402 = true := by decide +kernel

theorem localCovered402 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104396295 x) (upper : packedSubset x 34976865124351)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan402 localIndex402 localIndexSound402
    localCoverage402 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows402 kept (equal rfl ▸ correct) noClique

private def localKeys403 : List Nat := []

private def localRows403 : List LiftReceipt := []

private theorem alignedRows403 :
    localRows403.map (fun row => row.record.core) = localKeys403 := by rfl

private def localPlan403 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide),
  batch6[19]'(by decide), batch10[37]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide), batch10[54]'(by decide), batch10[60]'(by decide),
  batch11[1]'(by decide), batch11[5]'(by decide), batch11[8]'(by decide), batch12[43]'(by decide), batch12[44]'(by decide)
]
  ears := #[]
  accepted := localKeys403.contains
  exactCore := true

private def localIndex403 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩,
  ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17902095848079, 3, [1, 6, 7, 9], 42⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095876887, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩,
  ⟨17902095909455, 2, [1, 2, 5, 7, 9], 31⟩, ⟨17902095910415, 3, [4, 5, 7, 9], 38⟩, ⟨17902095913487, 3, [5, 6, 7, 9], 43⟩, ⟨17902104265239, 3, [5, 6, 7, 9], 39⟩, ⟨17902104297999, 3, [5, 6, 7, 9], 43⟩
]

private theorem localIndexSound403 : checkSeedIndex localPlan403 localIndex403 = true :=
  index_of_summary_map localPlan403 (by decide +kernel)

private def localTags403 : Array Nat :=
  #[
  393857362236790339580269375198650620911971451127003217937, 293341008176534879496353774445967535926066720918470659, 293346854071580477115373473477544085809935442730942468, 574789685964612268704471789776155480949635091276890116,
  393665792986673916818460315800711898793204309904855662599, 676463431891369763183022332499263216599641214152802312, 772251710502967764558234431852544175954684139014389768, 383128269899792550894309531518673992837755992071733251,
  4405930526062884770545574779329541792943124452622663726, 4405930526062884749283118831623803273632686396129284105, 392510487633440305070248956327499451005616804674715127810, 383128361200438551590747761099914931674564951051538438,
  766258003220477615333216438168532462138502029769310254, 287354697404503409351905960004161614114562354549358595, 383128269899792550894309531446064638238701157813714948, 4405930526062884770581920461198473015021149989271568430,
  4405930526062884749283118990075292598882903066518491141, 392702049576048541177543750181262214739155172626252173313, 383128361356541726286260597459884179335458890984132616, 4405930526064278226832602059088306668252246164581449774,
  287354608179225974463668317206929654744461373256175621, 9428329053157215584999594393604
]

private theorem localCoverage403 :
    indexedCliqueCoverage localPlan403 localIndex403 17902104330759 34976865189887 localTags403 = true := by decide +kernel

theorem localCovered403 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902104330759 x) (upper : packedSubset x 34976865189887)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan403 localIndex403 localIndexSound403
    localCoverage403 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows403 kept (equal rfl ▸ correct) noClique

private def localKeys404 : List Nat := [17902100038167, 17902100038199, 17902100038423, 17902100300311, 17902100300567, 17902100562455, 17902116815383, 17902133592599, 17902133592855, 17902133854743, 17902133854999, 17902167147031, 17904247521815, 17904247521847, 17910689972759, 19001611665943, 20101123293719, 26698193060375]

private def localRows404 : List LiftReceipt := [liftRows156[0]'(by decide), liftRows156[12]'(by decide), liftRows156[14]'(by decide), liftRows156[10]'(by decide), liftRows156[16]'(by decide), liftRows156[9]'(by decide), liftRows156[8]'(by decide), liftRows156[7]'(by decide), liftRows156[15]'(by decide), liftRows156[11]'(by decide), liftRows156[17]'(by decide), liftRows156[6]'(by decide), liftRows156[5]'(by decide), liftRows156[13]'(by decide), liftRows156[4]'(by decide), liftRows156[3]'(by decide), liftRows156[2]'(by decide), liftRows156[1]'(by decide)]

private theorem alignedRows404 :
    localRows404.map (fun row => row.record.core) = localKeys404 := by rfl

private def localPlan404 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[40]'(by decide), batch0[44]'(by decide), batch0[45]'(by decide), batch0[51]'(by decide),
  batch0[52]'(by decide), batch0[54]'(by decide), batch0[55]'(by decide), batch0[60]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide),
  batch1[11]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch4[34]'(by decide), batch7[26]'(by decide),
  batch9[32]'(by decide), batch10[15]'(by decide), batch10[41]'(by decide), batch11[27]'(by decide), batch11[41]'(by decide), batch12[17]'(by decide),
  batch12[18]'(by decide), batch12[22]'(by decide), batch12[27]'(by decide), batch12[31]'(by decide), batch12[32]'(by decide), batch12[54]'(by decide),
  batch12[61]'(by decide), batch13[3]'(by decide), batch13[4]'(by decide), batch13[7]'(by decide), batch13[9]'(by decide), batch13[25]'(by decide),
  batch13[27]'(by decide), batch13[34]'(by decide), batch13[37]'(by decide), batch13[38]'(by decide), batch16[18]'(by decide), batch16[23]'(by decide),
  batch17[6]'(by decide), batch17[25]'(by decide), batch17[58]'(by decide), batch18[7]'(by decide), batch18[11]'(by decide), batch18[33]'(by decide),
  batch18[54]'(by decide), batch19[3]'(by decide), batch20[8]'(by decide), batch20[29]'(by decide), batch20[30]'(by decide), batch20[40]'(by decide),
  batch20[44]'(by decide), batch28[5]'(by decide), batch28[7]'(by decide), batch28[10]'(by decide), batch28[14]'(by decide), batch28[15]'(by decide),
  batch28[35]'(by decide), batch28[44]'(by decide), batch28[54]'(by decide), batch29[1]'(by decide), batch30[46]'(by decide), batch31[17]'(by decide),
  batch31[20]'(by decide), batch31[39]'(by decide), batch31[51]'(by decide), batch31[60]'(by decide), batch32[24]'(by decide), batch33[51]'(by decide),
  batch33[56]'(by decide), batch33[57]'(by decide), batch33[59]'(by decide), batch34[21]'(by decide), batch34[24]'(by decide), batch34[41]'(by decide),
  batch34[43]'(by decide), batch34[44]'(by decide), batch35[9]'(by decide), batch35[40]'(by decide), batch36[30]'(by decide), batch36[61]'(by decide),
  batch36[63]'(by decide), batch37[2]'(by decide), batch37[14]'(by decide), batch37[16]'(by decide), batch37[24]'(by decide), batch37[26]'(by decide),
  batch37[29]'(by decide), batch39[8]'(by decide), batch39[14]'(by decide), batch39[16]'(by decide), batch39[22]'(by decide), batch39[45]'(by decide),
  batch39[48]'(by decide), batch39[52]'(by decide), batch39[55]'(by decide), batch39[56]'(by decide), batch39[57]'(by decide), batch40[44]'(by decide),
  batch40[51]'(by decide), batch43[51]'(by decide), batch49[20]'(by decide), batch49[23]'(by decide), batch49[24]'(by decide), batch49[26]'(by decide),
  batch49[63]'(by decide), batch50[16]'(by decide), batch50[29]'(by decide), batch50[31]'(by decide), batch57[20]'(by decide), batch57[21]'(by decide),
  batch57[28]'(by decide), batch57[35]'(by decide), batch60[16]'(by decide), batch60[39]'(by decide), batch61[0]'(by decide), batch61[1]'(by decide),
  batch61[8]'(by decide), batch61[55]'(by decide), batch75[40]'(by decide), batch75[55]'(by decide), batch76[4]'(by decide), batch76[5]'(by decide),
  batch76[6]'(by decide), batch76[39]'(by decide), batch91[9]'(by decide), batch91[20]'(by decide)
]
  ears := #[]
  accepted := localKeys404.contains
  exactCore := true

private def localIndex404 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17902095852047, 2, [0, 1, 3, 4, 9], 27⟩, ⟨17902100038159, 3, [6, 7, 9], 17⟩, ⟨17902162952719, 2, [1, 2, 6, 7, 9], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩,
  ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17910153101839, 3, [2, 6, 9], 20⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩,
  ⟨18451318981135, 3, [1, 4, 8], 24⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩,
  ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902095852087, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902096106039, 3, [0, 1, 5, 9], 35⟩, ⟨17902096368183, 3, [0, 1, 3, 9], 31⟩, ⟨17902100038175, 3, [1, 6, 9], 33⟩,
  ⟨17902100038191, 2, [0, 1, 6, 9], 29⟩, ⟨17902100038415, 3, [7, 8, 9], 33⟩, ⟨17902100046359, 3, [0, 4, 9], 15⟩, ⟨17902100300303, 2, [1, 5, 8, 9], 27⟩, ⟨17902100562447, 2, [1, 3, 5, 9], 26⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩,
  ⟨17902112629271, 3, [0, 4, 6, 9], 40⟩, ⟨17902112883223, 3, [4, 8, 9], 15⟩, ⟨17902113145367, 3, [0, 5, 9], 28⟩, ⟨17902116815375, 3, [1, 6, 8], 25⟩, ⟨17902129398327, 3, [0, 1, 3, 9], 39⟩, ⟨17902133592591, 2, [1, 2, 5, 6, 9], 24⟩,
  ⟨17902146175511, 3, [0, 3, 6, 9], 26⟩, ⟨17902163477015, 3, [0, 3, 6], 24⟩, ⟨17902179729943, 3, [0, 6, 9], 24⟩, ⟨17902196507159, 3, [0, 3, 6], 24⟩, ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩, ⟨17903710659095, 3, [0, 4, 9], 24⟩,
  ⟨17903777759767, 3, [0, 6, 9], 24⟩, ⟨17904247521807, 3, [1, 9], 25⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858396695, 2, [3, 5, 7, 8, 9], 21⟩, ⟨17905874911767, 3, [5, 6, 9], 24⟩,
  ⟨17905925243415, 3, [0, 3, 6], 35⟩, ⟨17906395005463, 3, [0, 3, 5, 9], 29⟩, ⟨17910153110039, 3, [0, 4, 6], 26⟩, ⟨17910165946903, 2, [0, 1, 4, 6, 7], 20⟩, ⟨17910169879063, 3, [0, 6, 9], 21⟩, ⟨17910220210711, 3, [0, 3, 4, 6], 30⟩,
  ⟨17910685778487, 3, [0, 1, 3, 9], 23⟩, ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨18451318989335, 2, [0, 2, 4, 6, 8], 18⟩, ⟨18451319243287, 3, [0, 6, 8], 19⟩, ⟨18451319505431, 2, [0, 2, 5, 6, 8], 18⟩,
  ⟨18451335758359, 3, [0, 6, 8], 26⟩, ⟨18451352535575, 3, [5, 6, 8], 20⟩, ⟨18451386090007, 3, [0, 6, 8], 35⟩, ⟨18451855852055, 3, [0, 8, 9], 19⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨19001087640087, 2, [0, 2, 8, 9], 17⟩,
  ⟨19001091572247, 3, [0, 6, 8], 24⟩, ⟨19001607471671, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19001607733783, 3, [3, 5, 7], 19⟩, ⟨19001674580503, 3, [0, 3, 6], 24⟩, ⟨19003754955287, 3, [0, 3, 7, 9], 33⟩, ⟨20100582490903, 3, [4, 7, 8], 18⟩,
  ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100586423063, 3, [0, 3, 8], 17⟩, ⟨20100599267863, 3, [4, 7, 8], 19⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101119361559, 3, [4, 7, 8], 23⟩,
  ⟨20101135876631, 3, [2, 6, 9], 17⟩, ⟨20101186208279, 3, [0, 3, 4, 6], 30⟩, ⟨20102733906455, 3, [4, 6, 9], 28⟩, ⟨20109176357399, 3, [0, 3, 4, 6], 26⟩, ⟨21200630727191, 3, [0, 3, 9], 19⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩,
  ⟨22299609686551, 3, [0, 7, 8], 16⟩, ⟨22299610202647, 3, [0, 5, 7, 8], 27⟩, ⟨22299622523415, 3, [0, 4, 8], 17⟩, ⟨22299626455575, 2, [0, 2, 3, 4, 8], 15⟩, ⟨22300142354999, 2, [0, 1, 3, 7, 9], 15⟩, ⟨22300142363159, 3, [0, 4, 9], 17⟩,
  ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26697652257559, 3, [5, 8, 9], 16⟩, ⟨26697656189495, 3, [6, 8, 9], 17⟩, ⟨26697656189719, 3, [0, 6, 8], 15⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩,
  ⟨26698188874263, 2, [2, 3, 4, 8, 9], 14⟩, ⟨26698189390359, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698205643287, 3, [0, 8, 9], 17⟩, ⟨26698222420503, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698255974935, 2, [0, 2, 3, 8, 9], 14⟩, ⟨27797700493847, 3, [0, 8, 9], 17⟩,
  ⟨28896679445015, 3, [0, 3, 8], 15⟩, ⟨17901563953943, 3, [0, 3, 5, 9], 39⟩, ⟨17902100308503, 3, [0, 4, 7], 28⟩, ⟨17902100562711, 3, [0, 5, 6, 7], 25⟩, ⟨17902100570647, 3, [0, 5, 7], 28⟩, ⟨17902100824599, 3, [0, 3, 5, 9], 37⟩,
  ⟨17902116815415, 3, [6, 7, 8, 9], 37⟩, ⟨17902134116887, 3, [0, 3, 5], 15⟩, ⟨17902167147287, 3, [0, 5, 6], 24⟩, ⟨17902167155223, 3, [0, 4, 6], 24⟩, ⟨17904247783959, 3, [0, 6, 7, 9], 23⟩, ⟨17904248046103, 3, [0, 6, 7, 9], 31⟩,
  ⟨17904260366871, 3, [4, 7, 8, 9], 31⟩, ⟨17904281076247, 3, [0, 3, 6, 9], 23⟩, ⟨17910153364247, 3, [0, 6, 7, 9], 40⟩, ⟨17910186656535, 3, [0, 3, 6, 9], 22⟩, ⟨17910689973015, 3, [0, 3, 6, 9], 27⟩, ⟨17910690234903, 3, [0, 6, 7, 9], 25⟩,
  ⟨17910723527191, 3, [0, 3, 6, 9], 22⟩, ⟨17912837456407, 3, [0, 6, 7, 9], 21⟩, ⟨19001074803223, 2, [0, 2, 4, 6, 8], 18⟩, ⟨19001108873751, 3, [0, 3, 5, 6], 27⟩, ⟨19001611666199, 3, [0, 3, 9], 17⟩, ⟨19001612190231, 3, [0, 3, 5], 23⟩,
  ⟨19001645220375, 3, [0, 3, 5, 6], 32⟩, ⟨19010201600535, 3, [0, 3, 8], 19⟩, ⟨17902134117143, 3, [0, 5, 6, 7], 31⟩, ⟨17902196507415, 3, [0, 5, 6], 28⟩
]

private theorem localIndexSound404 : checkSeedIndex localPlan404 localIndex404 = true :=
  index_of_summary_map localPlan404 (by decide +kernel)

private def localTags404 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4028918641674976430631718235288663388754422898914033696, 398359165901020101198302282373527155173711599034061226027, 404489146602981990036549197077735701340520283618584694794,
  4501768496800599000376152045404177440928890090162884671, 3256601254607680160436547232667506311356499131278954510, 393282745191400774622642117299710091631057166695592886311, 4022860717232131899340382847367440085295868391136956469,
  396060470818360975763862137401935847547741160250071253035, 4501768496800599000376152045404177440928872420400037913, 2304782328255715655439327816655583722221877124857794658, 4501768496800599000376152045404177440928872420400037913,
  2969248201640642442077001891610798240781647548465352801, 399604322912634655827055074406976226498944168628911669280, 2490341791983227038968799719298751169487229326561316987, 400945269571946738707920611022116312671480870269188309023,
  3160818821779622329026636149732314243910026779095732301, 398167583497076728303992855491064760210018046382277328930, 3160818821779622307883594547452456926918435220510674954, 398071798141245396151309029134821036363919119790081769506,
  2490341791983227017628769808883764787584644130647773194, 4118643242364361778753154746656612022117468297335144479, 395198274005318239547175923300101939645113777126482382874, 3256601254607680139049144342970379946981235082943533162,
  393282734960844709774619848732567222358308174266783760423, 393659860751461101378846662987297887792329739465900757046, 394336277416550293726708893042388341203068243854018285656, 3160818821779622307883271846162057882137265992552943636,
  395006760290569166134338831004410521986058730263196139554, 2298771080231360411963252728277938891663334913188433947, 4501768496800599000376152045404177440928872420400037913, 402860810168241354093749580327915816605875302601342521437,
  401418119427094663724285794812246328034399606271685623834, 2394559450634258941269683438015612784348051338192228435, 3735507572652208823695905100241729135252990665089355881, 403435452151262232310799169723973882664603603349707227176,
  4022860717232131899340382847367440085295868215042773036, 392420684296070184820425269037272645944494018352517152811, 76020190614947407269917
]

private theorem localCoverage404 :
    indexedCliqueCoverage localPlan404 localIndex404 17902100038151 34976860758847 localTags404 = true := by decide +kernel

theorem localCovered404 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902100038151 x) (upper : packedSubset x 34976860758847)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan404 localIndex404 localIndexSound404
    localCoverage404 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows404 kept (equal rfl ▸ correct) noClique

private def localKeys405 : List Nat := [17902100038295, 19001611666071, 20101123302039]

private def localRows405 : List LiftReceipt := [liftRows156[18]'(by decide), liftRows156[19]'(by decide), liftRows156[20]'(by decide)]

private theorem alignedRows405 :
    localRows405.map (fun row => row.record.core) = localKeys405 := by rfl

private def localPlan405 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[54]'(by decide), batch0[61]'(by decide), batch1[24]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide),
  batch3[6]'(by decide), batch3[33]'(by decide), batch5[16]'(by decide), batch6[50]'(by decide), batch6[60]'(by decide), batch7[25]'(by decide),
  batch10[15]'(by decide), batch12[21]'(by decide), batch12[27]'(by decide), batch12[52]'(by decide), batch15[22]'(by decide), batch16[16]'(by decide),
  batch18[7]'(by decide), batch18[54]'(by decide), batch19[3]'(by decide), batch20[8]'(by decide), batch20[40]'(by decide), batch27[30]'(by decide),
  batch28[2]'(by decide), batch28[6]'(by decide), batch28[10]'(by decide), batch28[47]'(by decide), batch31[60]'(by decide), batch34[44]'(by decide),
  batch36[30]'(by decide), batch36[61]'(by decide), batch37[26]'(by decide), batch37[29]'(by decide), batch39[44]'(by decide), batch47[14]'(by decide),
  batch47[51]'(by decide), batch48[21]'(by decide), batch49[9]'(by decide), batch49[10]'(by decide), batch49[22]'(by decide), batch49[23]'(by decide),
  batch50[15]'(by decide), batch50[28]'(by decide), batch60[13]'(by decide), batch60[63]'(by decide), batch75[39]'(by decide), batch79[0]'(by decide),
  batch91[8]'(by decide), batch91[17]'(by decide), batch91[18]'(by decide), batch96[62]'(by decide)
]
  ears := #[]
  accepted := localKeys405.contains
  exactCore := true

private def localIndex405 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901559243415, 2, [3, 4, 5, 6, 7], 27⟩, ⟨17901559505559, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575758471, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩,
  ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902100038287, 3, [7, 8, 9], 33⟩, ⟨17902100046359, 3, [0, 4, 9], 15⟩, ⟨17902112621207, 3, [0, 6, 9], 26⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903710651031, 3, [0, 3, 5, 9], 33⟩,
  ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905925243415, 3, [0, 3, 6], 35⟩, ⟨17906395005463, 3, [0, 3, 5, 9], 29⟩, ⟨17910153110039, 3, [0, 4, 6], 26⟩, ⟨17910220210711, 3, [0, 3, 4, 6], 30⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩,
  ⟨18451315311255, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451318981271, 3, [0, 6, 8], 19⟩, ⟨18451318989335, 2, [0, 2, 4, 6, 8], 18⟩, ⟨18451381895831, 2, [2, 3, 4, 5, 6], 18⟩, ⟨19001674580503, 3, [0, 3, 6], 24⟩, ⟨20101186208279, 3, [0, 3, 4, 6], 30⟩,
  ⟨21200630727191, 3, [0, 3, 9], 19⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22300142363159, 3, [0, 4, 9], 17⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17901597246103, 3, [0, 3, 5, 6], 27⟩,
  ⟨17901630276503, 3, [0, 3, 5, 6], 31⟩, ⟨17901663830679, 3, [3, 5, 6, 8], 26⟩, ⟨17902100038327, 3, [0, 3, 9], 31⟩, ⟨17902100038551, 3, [0, 3, 9], 17⟩, ⟨17902100562583, 3, [0, 5, 6, 7], 19⟩, ⟨17902100562711, 3, [0, 5, 6, 7], 25⟩,
  ⟨17902133592727, 3, [0, 3, 5, 6], 24⟩, ⟨17902167147159, 3, [0, 3, 6], 15⟩, ⟨17910153102231, 3, [0, 3, 9], 23⟩, ⟨17910689972887, 3, [0, 3, 6, 9], 29⟩, ⟨19001074803335, 2, [0, 2, 3, 6, 8], 18⟩, ⟨20101123293847, 3, [0, 3, 9], 15⟩,
  ⟨17902133592983, 3, [0, 3, 5, 6], 37⟩, ⟨17902167155335, 3, [0, 3, 4, 9], 31⟩, ⟨17902163477143, 3, [0, 5, 6], 33⟩, ⟨20101119099671, 3, [0, 3, 6, 7], 33⟩
]

private theorem localIndexSound405 : checkSeedIndex localPlan405 localIndex405 = true :=
  index_of_summary_map localPlan405 (by decide +kernel)

private def localTags405 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4028835427135591214765914912143536267845562539677122592, 394719412992107308677514632370489281628244372610610036779, 4022860717232131899340382847367440086446256526463930370,
  2496316501910379194553739515823693471667398117964841003, 396150154313154362357080821995422493571906715745385779242, 2298771080232752528425451653293147820194596310615199768, 393659854905432250969748900252385815756112438259898515481,
  394240494981380656629000779773360241871398114955230187554, 478972085685111512747919396770839926723494169130635281, 3831295851486814617343983044943342565509482891107762189, 394048966653310078111542927408715377574110046685959225385,
  392803762874535165847803704201838036675733185127763939344, 17648289845252
]

private theorem localCoverage405 :
    indexedCliqueCoverage localPlan405 localIndex405 17902100038279 34976860758975 localTags405 = true := by decide +kernel

theorem localCovered405 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902100038279 x) (upper : packedSubset x 34976860758975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan405 localIndex405 localIndexSound405
    localCoverage405 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows405 kept (equal rfl ▸ correct) noClique

private def localKeys406 : List Nat := []

private def localRows406 : List LiftReceipt := []

private theorem alignedRows406 :
    localRows406.map (fun row => row.record.core) = localKeys406 := by rfl

private def localPlan406 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch10[12]'(by decide), batch12[19]'(by decide), batch12[20]'(by decide)
]
  ears := #[]
  accepted := localKeys406.contains
  exactCore := true

private def localIndex406 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902095844055, 3, [0, 3, 5, 9], 35⟩, ⟨17902100038223, 2, [1, 2, 6, 7, 9], 31⟩, ⟨17902100038231, 3, [0, 3, 5, 9], 48⟩
]

private theorem localIndexSound406 : checkSeedIndex localPlan406 localIndex406 = true :=
  index_of_summary_map localPlan406 (by decide +kernel)

private def localTags406 : Array Nat :=
  #[
  392420628667707283473820812181696617833437006741977432071, 5630152583153605778650823852040
]

private theorem localCoverage406 :
    indexedCliqueCoverage localPlan406 localIndex406 17902100038215 34976860759039 localTags406 = true := by decide +kernel

theorem localCovered406 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902100038215 x) (upper : packedSubset x 34976860759039)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan406 localIndex406 localIndexSound406
    localCoverage406 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows406 kept (equal rfl ▸ correct) noClique

private def localKeys407 : List Nat := [17902100042263, 17902100042391, 17902100042519, 17902167151127, 17910689976855]

private def localRows407 : List LiftReceipt := [liftRows156[21]'(by decide), liftRows156[25]'(by decide), liftRows156[24]'(by decide), liftRows156[23]'(by decide), liftRows156[22]'(by decide)]

private theorem alignedRows407 :
    localRows407.map (fun row => row.record.core) = localKeys407 := by rfl

private def localPlan407 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch1[24]'(by decide), batch1[33]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide), batch3[2]'(by decide),
  batch3[30]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide), batch4[24]'(by decide), batch4[34]'(by decide), batch5[36]'(by decide),
  batch6[50]'(by decide), batch6[57]'(by decide), batch10[2]'(by decide), batch10[15]'(by decide), batch11[35]'(by decide), batch12[19]'(by decide),
  batch12[26]'(by decide), batch12[54]'(by decide), batch12[60]'(by decide), batch13[18]'(by decide), batch15[22]'(by decide), batch16[16]'(by decide),
  batch16[18]'(by decide), batch17[6]'(by decide), batch17[42]'(by decide), batch17[43]'(by decide), batch18[40]'(by decide), batch18[51]'(by decide),
  batch18[60]'(by decide), batch20[40]'(by decide), batch27[30]'(by decide), batch28[7]'(by decide), batch28[9]'(by decide), batch31[31]'(by decide),
  batch31[46]'(by decide), batch34[44]'(by decide), batch35[40]'(by decide), batch36[61]'(by decide), batch37[29]'(by decide), batch39[44]'(by decide),
  batch39[45]'(by decide), batch39[47]'(by decide), batch42[50]'(by decide), batch42[56]'(by decide), batch47[0]'(by decide), batch47[41]'(by decide),
  batch49[10]'(by decide), batch49[12]'(by decide), batch49[13]'(by decide), batch50[9]'(by decide), batch50[10]'(by decide), batch50[24]'(by decide),
  batch57[19]'(by decide), batch60[13]'(by decide), batch60[14]'(by decide), batch61[0]'(by decide), batch61[7]'(by decide), batch61[55]'(by decide),
  batch62[6]'(by decide), batch64[32]'(by decide), batch75[36]'(by decide), batch78[45]'(by decide), batch79[1]'(by decide), batch91[16]'(by decide),
  batch93[46]'(by decide)
]
  ears := #[]
  accepted := localKeys407.contains
  exactCore := true

private def localIndex407 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩,
  ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563171599, 3, [6, 8, 9], 32⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩,
  ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17902095844151, 3, [0, 1, 3, 9], 35⟩, ⟨17902096110103, 3, [0, 4, 7, 9], 43⟩, ⟨17902100038223, 2, [1, 2, 6, 7, 9], 31⟩,
  ⟨17902100042255, 3, [6, 8, 9], 33⟩, ⟨17902112621335, 3, [0, 5, 6, 9], 33⟩, ⟨17902112625175, 3, [0, 3, 4, 9], 33⟩, ⟨17902129402391, 3, [0, 3, 6, 9], 20⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903710651031, 3, [0, 3, 5, 9], 33⟩,
  ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩, ⟨17903777759767, 3, [0, 6, 9], 24⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905887498775, 2, [0, 3, 6, 7, 9], 21⟩, ⟨17905921053207, 3, [0, 6, 9], 35⟩,
  ⟨17906390815255, 3, [0, 3, 7, 9], 41⟩, ⟨17910220210711, 3, [0, 3, 4, 6], 30⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨18451318985239, 3, [0, 6, 8], 35⟩, ⟨19001137713687, 3, [0, 6, 8], 24⟩,
  ⟨19001607475735, 3, [0, 3, 8], 19⟩, ⟨20101186208279, 3, [0, 3, 4, 6], 30⟩, ⟨20109176357399, 3, [0, 3, 4, 6], 26⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22300146549271, 3, [0, 3, 7, 8], 20⟩, ⟨26698188866199, 2, [0, 2, 3, 8, 9], 14⟩,
  ⟨26698188866327, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26698188870167, 2, [0, 3, 4, 8, 9], 14⟩, ⟨17901563171511, 3, [0, 3, 8, 9], 39⟩, ⟨17901563179671, 3, [0, 3, 4], 33⟩, ⟨17901592531863, 3, [0, 3, 6, 9], 29⟩, ⟨17901626086295, 3, [0, 3, 5, 6], 26⟩,
  ⟨17902100038551, 3, [0, 3, 9], 17⟩, ⟨17902100042295, 3, [0, 7, 8, 9], 43⟩, ⟨17902100050455, 3, [0, 3, 4, 9], 31⟩, ⟨17902129402519, 3, [0, 3, 6, 9], 36⟩, ⟨17902129402647, 3, [0, 3, 6, 9], 27⟩, ⟨17902162957079, 3, [0, 6, 7], 24⟩,
  ⟨17904247525911, 3, [0, 6, 7, 9], 19⟩, ⟨17910153102231, 3, [0, 3, 9], 23⟩, ⟨17910153106071, 3, [0, 3, 6, 9], 29⟩, ⟨17910689973015, 3, [0, 3, 6, 9], 27⟩, ⟨17910719336983, 3, [0, 3, 6, 9], 22⟩, ⟨17912837456407, 3, [0, 6, 7, 9], 21⟩,
  ⟨17918738846615, 3, [0, 5, 6, 7], 25⟩, ⟨17929476264471, 3, [0, 6, 7, 9], 27⟩, ⟨19001074799255, 3, [0, 3, 8, 9], 25⟩, ⟨20100586427031, 3, [0, 3, 6], 24⟩, ⟨20101123297815, 3, [3, 4, 6], 23⟩, ⟨17902162956951, 3, [3, 4, 5, 6], 27⟩,
  ⟨17904281080327, 3, [0, 6, 7, 9], 43⟩
]

private theorem localIndexSound407 : checkSeedIndex localPlan407 localIndex407 = true :=
  index_of_summary_map localPlan407 (by decide +kernel)

private def localTags407 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 396437508919280524934621166974007823187638704124588916762, 4501768496800599000376152045404252391203545970800332840, 397491087911412015108144700088424913830907820661648396290,
  3831295851486814617343983049900014649038748268753850402, 395102538338089493652661291185634202105639522677125939241, 393665874921709458461706409864524795005869779159654993945, 1724076483106929646393377962416145187968438339845689364,
  4022860717232131899340382847367440085295850725666455571, 2975231589120848650571853487242078552353896004200628267, 383128269901187049348654506610017026149020786262282293, 3256601254607680139049144342970379946981235082668605486,
  392324894555577818784957246746598590222754194921924067367, 293341008958454439010631818020740389986567304615956536, 3160818821779622307883271846162057882137265992555692036, 397592885976257679018082871208971767399778557235158253602,
  766258092468062962363239953814525755330923577287774234, 287354697649813988512311261130298961651538539181244419, 1310874020160052527108
]

private theorem localCoverage407 :
    indexedCliqueCoverage localPlan407 localIndex407 17902100042247 34976860763135 localTags407 = true := by decide +kernel

theorem localCovered407 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902100042247 x) (upper : packedSubset x 34976860763135)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan407 localIndex407 localIndexSound407
    localCoverage407 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows407 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8
end
