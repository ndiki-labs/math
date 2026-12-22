module
import all RamseyC11.SevenEdgeEars.Part07
import all RamseyC11.SevenEdgeEars.Part01
import all RamseyC11.SevenEdgeEars.Part02
import all RamseyC11.SevenEdgeEars.Part03

import all RamseyC11.SevenEdgeEars.Part08Segment003


section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def group9_sharedEarTable : Array Nat := #[
  15446009154, 15443060034, 15476483394, 15441831234, 15439587234, 15443056194, 15446009153, 15443060033, 15476483393,
  15441831233, 15443056193, 15693355074, 15693355073, 9757566817, 9757555297, 15389468513, 15389456993, 15695701314,
  15439587233, 15194350914, 15194350913, 10899383617, 14049323154, 14049507474, 14049376914, 14049388434, 14051604114,
  14051419794, 15693334674, 14103831954, 14100882834, 11151041857, 11148092737, 11181516097, 11146863937, 11144619937,
  11148088897, 14300981394, 14301165714, 14623982994, 14671168914, 14584096914, 14052534114, 14052522594, 15389468514,
  15389456994, 14052534113, 14052522593, 11094501217, 11094489697, 14938359954, 14049323393, 9754356097
]

private def localKeys672 : List Nat := [4434160534055, 4434161058343, 4434177311271, 4434227642919, 4442750468647, 4451340403239, 4709038440999]

private def localRows672 : List SemanticReceipt := [(ofOriginal (liftPart32_3[2]'(by decide))), (ofCompact SevenBitmap.row633 SevenBitmap.bank633 SevenBitmap.checked633), (ofCompact SevenBitmap.row706 SevenBitmap.bank706 SevenBitmap.checked706), (ofCompact SevenBitmap.row751 SevenBitmap.bank751 SevenBitmap.checked751), (ofCompact SevenBitmap.row1098 SevenBitmap.bank1098 SevenBitmap.checked1098), (ofCompact SevenBitmap.row1221 SevenBitmap.bank1221 SevenBitmap.checked1221), (ofOriginal (liftPart32_3[2]'(by decide)))]

private theorem alignedRows672 :
    localRows672.map SemanticReceipt.core = localKeys672.map (fun c => c % 2^36) := by rfl

private def localPlan672 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[20]'(by decide), batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide), batch9[58]'(by decide),
  batch9[61]'(by decide), batch10[11]'(by decide), batch10[28]'(by decide), batch10[34]'(by decide), batch10[46]'(by decide), batch12[22]'(by decide),
  batch12[29]'(by decide), batch13[54]'(by decide), batch13[59]'(by decide), batch14[0]'(by decide), batch15[21]'(by decide), batch17[12]'(by decide),
  batch17[13]'(by decide), batch18[20]'(by decide), batch18[21]'(by decide), batch18[23]'(by decide), batch18[24]'(by decide), batch18[25]'(by decide),
  batch18[27]'(by decide), batch18[28]'(by decide), batch19[6]'(by decide), batch19[8]'(by decide), batch19[10]'(by decide), batch19[18]'(by decide),
  batch29[28]'(by decide), batch31[8]'(by decide), batch31[33]'(by decide), batch32[22]'(by decide), batch32[28]'(by decide), batch32[39]'(by decide),
  batch33[23]'(by decide), batch34[3]'(by decide), batch34[8]'(by decide), batch34[18]'(by decide), batch35[7]'(by decide), batch35[9]'(by decide),
  batch35[27]'(by decide), batch35[28]'(by decide), batch36[38]'(by decide), batch36[44]'(by decide), batch36[57]'(by decide), batch36[59]'(by decide),
  batch37[0]'(by decide), batch37[10]'(by decide), batch39[15]'(by decide), batch39[25]'(by decide), batch39[36]'(by decide), batch39[43]'(by decide),
  batch39[52]'(by decide), batch40[3]'(by decide), batch40[7]'(by decide), batch40[22]'(by decide), batch42[42]'(by decide), batch42[47]'(by decide),
  batch42[49]'(by decide), batch43[1]'(by decide), batch43[11]'(by decide), batch43[24]'(by decide), batch43[26]'(by decide), batch43[55]'(by decide),
  batch44[16]'(by decide), batch51[24]'(by decide), batch51[34]'(by decide), batch51[36]'(by decide), batch51[48]'(by decide), batch52[35]'(by decide),
  batch52[37]'(by decide), batch53[49]'(by decide), batch53[55]'(by decide), batch55[52]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys672.contains
  exactCore := true

private def localIndex672 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4436299629095, 3, [0, 7, 8, 9], 17⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4434160542247, 3, [0, 3, 4, 8], 21⟩,
  ⟨4434160796199, 3, [0, 5, 8, 9], 17⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4434185962023, 3, [1, 5, 8, 9], 27⟩, ⟨4433120346663, 3, [0, 3, 8, 9], 19⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435226411559, 3, [0, 3, 4, 5], 26⟩,
  ⟨4436333183527, 3, [0, 5, 6], 24⟩, ⟨4437373379111, 3, [0, 7], 25⟩, ⟨4438447637031, 3, [3, 5, 7, 9], 27⟩, ⟨4438455501351, 3, [3, 7, 8, 9], 21⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩,
  ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4707956572711, 3, [5, 7, 8, 9], 21⟩, ⟨4707956834855, 3, [3, 5, 7, 9], 21⟩, ⟨4707989864999, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4710103794183, 3, [0, 3, 4, 7], 21⟩,
  ⟨4716546245159, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4725136179751, 2, [0, 3, 7, 8, 9], 19⟩, ⟨22025264972327, 3, [0, 7, 8, 9], 15⟩, ⟨22025272836647, 3, [0, 4, 9], 14⟩, ⟨22025281225255, 2, [1, 4, 7, 8, 9], 14⟩, ⟨22034928124455, 3, [0, 6, 7, 9], 21⟩,
  ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩, ⟨4433087062567, 3, [0, 4, 5, 8], 41⟩, ⟨4434161320487, 3, [0, 3, 5, 8], 31⟩, ⟨4434177319463, 3, [1, 3, 4, 8], 31⟩, ⟨4433104093735, 3, [3, 4, 5, 8], 31⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩,
  ⟨4434194612775, 3, [3, 5, 8, 9], 25⟩, ⟨4433153909287, 2, [0, 3, 4, 8, 9], 22⟩, ⟨4433154425383, 3, [3, 5, 6, 8], 25⟩, ⟨4433170678311, 3, [3, 4, 8, 9], 19⟩, ⟨4435234284039, 3, [0, 3, 4, 8], 26⟩, ⟨4436308279815, 3, [0, 4, 5], 28⟩,
  ⟨4435276218919, 3, [0, 6, 7, 8], 31⟩, ⟨4436366737959, 3, [1, 3, 4, 9], 22⟩, ⟨4437382021671, 2, [1, 3, 5, 7, 8], 25⟩, ⟨4437398536743, 3, [3, 6, 7, 8], 31⟩, ⟨4437407449639, 3, [3, 5, 6, 7], 27⟩, ⟨4437415313959, 3, [0, 3, 5, 8], 39⟩,
  ⟨4437441004071, 3, [5, 6, 7, 8], 27⟩, ⟨4439529243175, 3, [0, 3, 7], 26⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4442750476839, 3, [0, 3, 4, 8], 29⟩, ⟨4441693504039, 2, [0, 3, 4, 6, 8], 24⟩, ⟨4442784023079, 3, [1, 3, 8, 9], 27⟩,
  ⟨4442817577511, 3, [0, 3, 8, 9], 17⟩, ⟨4444897952295, 3, [0, 4, 7], 23⟩, ⟨4443882930727, 3, [0, 4, 6, 7], 30⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4450266669607, 2, [1, 3, 4, 7, 8], 23⟩, ⟨4450266923559, 3, [1, 5, 7, 8], 25⟩,
  ⟨4450267185703, 3, [0, 3, 7, 8], 19⟩, ⟨4450333770279, 2, [1, 3, 6, 7, 8], 23⟩, ⟨4452414145063, 3, [0, 3, 7], 26⟩, ⟨4454553764391, 3, [0, 3, 5, 7], 35⟩, ⟨4454561628711, 3, [1, 3, 7, 8], 29⟩, ⟨4458856596007, 3, [0, 3, 7, 8], 28⟩,
  ⟨22025272836647, 3, [0, 3, 8, 9], 17⟩, ⟨4436300153383, 3, [0, 3, 4, 5], 30⟩, ⟨4436308025863, 3, [0, 3, 4, 8], 28⟩, ⟨4435326550567, 3, [0, 5, 6, 8], 30⟩, ⟨4437373379111, 3, [0, 6, 7], 33⟩, ⟨4442851131943, 3, [1, 3, 6, 8], 27⟩,
  ⟨4444931506727, 3, [0, 4, 7], 28⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound672 : checkSeedIndex localPlan672 localIndex672 = true :=
  index_of_summary_map localPlan672 (by decide +kernel)

private def localTags672 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671292421, 104881762552746497198733358467101912809773504839628947492, 392703582715575328795669526843325835080344844499373199364, 4501769958324537076477600872235381652551118612886327299,
  3639730985919905700029790382233069592453025254938644546, 394623592559611228327184109282712149230171980357970690087, 3160818913704700764674708208654812128431862141708996610, 392420628758539612145001421625462686051662518702246723618,
  3639730985919905678927973802494241357651165563377029182, 394432030617002992219889318835760373610000128928823902247, 104886228810718536155646854937194325051577544735140679682, 399316877600924372820580915532966366873440522776311631876,
  397018194303073122226015653454531807348115456542436560897, 392420628758495012675207130478325444373814112004052287514, 396826655743396963969575946304237978136941221873063170066, 399316886462104561320502453373102956682532427022152499231,
  3448164658739854662753715032651122552452489346808942593, 392703582715575315864939583847664223472109762091915018277, 3256601254607680141219850537940532209929640033590710275, 396635064570868867899235138784892948497436386242121236516,
  399412649803263269059788175211489879165688180716634505660, 3448164658739854662754040823831319567339393879615541269, 397305480217083600270048711500828709643452800905978970149, 3639730985919905678927973802494165374348972149927710765,
  394240468674394756112594522288240084391474282796792938535, 393857341867714788663899688106547912831613561562512560130, 396922386932747574683907177543884831807169776335060074529, 396730792928136342785383572366452036045742545996537794627,
  3448164658739854662753715032651046163324477152436424771, 397113979657544107900618041071564547223232255382518104101, 394048903808872087959757287087188393230111818176818384940, 2969248110027757063383897413380499197642639304012075058,
  3065036480519815357608278009152593516589695018272358432, 395198322233177424019845302903374171921265261690025541665, 4127
]

private theorem localCoverage672 :
    indexedCliqueCoverage localPlan672 localIndex672 4434160534023 35184097124903 localTags672 = true := by decide +kernel

theorem localCovered672 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160534023 x) (upper : packedSubset x 35184097124903)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan672 localIndex672 localIndexSound672
    localCoverage672 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows672 kept (equal rfl ▸ correct) noClique absent

private def localKeys673 : List Nat := [4434160534039, 4434160534071, 4434161058327, 4434177311255, 4434177311287]

private def localRows673 : List SemanticReceipt := [(ofCompact SevenBitmap.row584 SevenBitmap.bank584 SevenBitmap.checked584), (ofCompact SevenBitmap.row587 SevenBitmap.bank587 SevenBitmap.checked587), (ofCompact SevenBitmap.row632 SevenBitmap.bank632 SevenBitmap.checked632), (ofCompact SevenBitmap.row704 SevenBitmap.bank704 SevenBitmap.checked704), (ofCompact SevenBitmap.row708 SevenBitmap.bank708 SevenBitmap.checked708)]

private theorem alignedRows673 :
    localRows673.map SemanticReceipt.core = localKeys673.map (fun c => c % 2^36) := by rfl

private def localPlan673 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[62]'(by decide), batch1[14]'(by decide), batch1[36]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch1[60]'(by decide), batch1[61]'(by decide), batch1[62]'(by decide),
  batch2[10]'(by decide), batch2[21]'(by decide), batch2[27]'(by decide), batch2[35]'(by decide), batch2[37]'(by decide), batch9[57]'(by decide),
  batch9[60]'(by decide), batch10[11]'(by decide), batch10[28]'(by decide), batch10[33]'(by decide), batch10[51]'(by decide), batch11[39]'(by decide),
  batch11[55]'(by decide), batch11[63]'(by decide), batch12[25]'(by decide), batch13[21]'(by decide), batch13[22]'(by decide), batch13[29]'(by decide),
  batch13[43]'(by decide), batch13[63]'(by decide), batch14[51]'(by decide), batch15[0]'(by decide), batch15[24]'(by decide), batch16[54]'(by decide),
  batch17[0]'(by decide), batch17[11]'(by decide), batch30[32]'(by decide), batch31[7]'(by decide), batch31[16]'(by decide), batch31[32]'(by decide),
  batch32[25]'(by decide), batch32[27]'(by decide), batch33[7]'(by decide), batch33[20]'(by decide), batch33[22]'(by decide), batch33[58]'(by decide),
  batch34[7]'(by decide), batch42[35]'(by decide), batch42[46]'(by decide), batch42[48]'(by decide), batch49[61]'(by decide), batch50[1]'(by decide),
  batch50[41]'(by decide), batch53[51]'(by decide), batch55[41]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys673.contains
  exactCore := true

private def localIndex673 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054490135, 3, [5, 7, 8, 9], 21⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩,
  ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801843223, 3, [0, 7, 8, 9], 15⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4434160542231, 3, [0, 3, 4, 8], 31⟩,
  ⟨4434160796183, 3, [4, 5, 8, 9], 17⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4434185962023, 3, [1, 5, 8, 9], 27⟩, ⟨4434194088471, 3, [2, 3, 8, 9], 19⟩, ⟨4434227642903, 3, [0, 3, 8, 9], 19⟩, ⟨4435771408919, 3, [0, 4, 8], 26⟩,
  ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩, ⟨4435838255639, 3, [0, 6, 7, 8], 26⟩, ⟨4436308017687, 3, [1, 6, 7, 8], 28⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437919154711, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩,
  ⟨4437952184855, 3, [3, 5, 6, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442230374935, 3, [4, 6, 7, 8], 39⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩,
  ⟨4450870641175, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4451340403223, 3, [0, 3, 7, 8], 19⟩, ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩, ⟨4433087054391, 3, [4, 7, 8, 9], 28⟩, ⟨4433087316535, 3, [5, 7, 8, 9], 28⟩, ⟨4434161320471, 3, [4, 5, 7, 8], 31⟩,
  ⟨4434169184791, 3, [0, 4, 5], 30⟩, ⟨4434177835543, 3, [3, 4, 5, 8], 31⟩, ⟨4433120346679, 3, [2, 3, 8, 9], 31⟩, ⟨4434185962007, 3, [2, 5, 8, 9], 27⟩, ⟨4434194612759, 3, [3, 5, 8, 9], 25⟩, ⟨4433153901111, 3, [2, 3, 8, 9], 25⟩,
  ⟨4434228167191, 3, [3, 5, 6, 8], 25⟩, ⟨4450266661431, 3, [3, 7, 8], 23⟩, ⟨4450266923543, 3, [2, 5, 7, 8], 25⟩, ⟨4451340927511, 3, [3, 5, 7, 8], 25⟩, ⟨4433120870967, 3, [5, 6, 7, 8], 29⟩, ⟨4433137123895, 3, [2, 3, 6, 8], 31⟩,
  ⟨4433154425399, 3, [5, 6, 7, 8], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound673 : checkSeedIndex localPlan673 localIndex673 = true :=
  index_of_summary_map localPlan673 (by decide +kernel)

private def localTags673 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 393565579303784708597115408653896482412486265911510433829, 395581397888304623630783598930459717359691852233413038082, 393378437010055472697585249956931069859057904758738784287,
  3543948553069548463693038366298237003750545738548121600, 3160818821781015445187380900855416886034670456182997030, 395581408118570780152557261894538872879239032862127947810, 3735513418747962489246745536482261419576510792905265182,
  393378437009610843088509674265333560843289385922990768168, 3639730985919905678927973802494240933366763099603210240, 2969248201395305661091266849246164516319900968622096423, 392324860940259631369883642567052954278448967970501754912,
  3735513418747962489246745536482261420728886956925194246, 2304764790036615598691482973215389302063643546141130792, 3927078284404075429324747538668223777602414632341471257, 397209674400452329797409404172718728012085711010035138603,
  3160818821779622329156436916032374424180689498902630405, 2298771172132824974125478622894679897241339390253596706, 394042974406076907935171462637618805332547692423204700185, 2969248200882386479799709428657849737500411920444952589,
  396347650043532398587578710277141506111838625453752516640, 3256601254607680139049144342970379946981235082937831465, 102774549030729969051045532722863953586526877416532803620, 3160818821781016125757306881185328496306710629367025676,
  3160818821779622329156437153697594768208022312935751714, 3256601254607680160306732601467942157582666021397069858, 3160818821779622307883596369680850467290724341077770276, 102683208010792133517981423785997768798046459984785702946,
  3065036480207610369248062260008687538742407725962757169, 2394559451169441776893509241206546555509606537234612257, 394815191039783737009621507121376823552044591327507054618, 3448164658739854662753715032651046163324477191344099382,
  3256601254607680139049467123458716775267899948316758055, 6041940028309122208472879557161916462062538354589732
]

private theorem localCoverage673 :
    indexedCliqueCoverage localPlan673 localIndex673 4434160534039 35184097124919 localTags673 = true := by decide +kernel

theorem localCovered673 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160534039 x) (upper : packedSubset x 35184097124919)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan673 localIndex673 localIndexSound673
    localCoverage673 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows673 kept (equal rfl ▸ correct) noClique absent

private def localKeys674 : List Nat := [4434160534031, 4434160534047, 4434160534063, 4434177311247, 4434177311263, 4434177311279]

private def localRows674 : List SemanticReceipt := [(ofCompact SevenBitmap.row583 SevenBitmap.bank583 SevenBitmap.checked583), (ofCompact SevenBitmap.row585 SevenBitmap.bank585 SevenBitmap.checked585), (ofCompact SevenBitmap.row586 SevenBitmap.bank586 SevenBitmap.checked586), (ofCompact SevenBitmap.row703 SevenBitmap.bank703 SevenBitmap.checked703), (ofCompact SevenBitmap.row705 SevenBitmap.bank705 SevenBitmap.checked705), (ofCompact SevenBitmap.row707 SevenBitmap.bank707 SevenBitmap.checked707)]

private theorem alignedRows674 :
    localRows674.map SemanticReceipt.core = localKeys674.map (fun c => c % 2^36) := by rfl

private def localPlan674 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[62]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide),
  batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[21]'(by decide), batch2[22]'(by decide),
  batch2[37]'(by decide), batch8[7]'(by decide), batch9[56]'(by decide), batch9[59]'(by decide), batch9[62]'(by decide), batch10[10]'(by decide),
  batch10[28]'(by decide), batch10[32]'(by decide), batch10[50]'(by decide), batch11[55]'(by decide), batch12[21]'(by decide), batch12[24]'(by decide),
  batch13[21]'(by decide), batch13[29]'(by decide), batch13[43]'(by decide), batch13[62]'(by decide), batch14[41]'(by decide), batch14[50]'(by decide),
  batch15[23]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide), batch17[0]'(by decide), batch17[10]'(by decide), batch17[53]'(by decide),
  batch17[55]'(by decide), batch17[61]'(by decide), batch18[38]'(by decide), batch18[52]'(by decide), batch19[9]'(by decide), batch31[6]'(by decide),
  batch31[14]'(by decide), batch31[15]'(by decide), batch31[31]'(by decide), batch32[26]'(by decide), batch33[21]'(by decide), batch33[36]'(by decide),
  batch34[6]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys674.contains
  exactCore := true

private def localIndex674 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩,
  ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433087054351, 3, [4, 7, 8, 9], 21⟩, ⟨4433087316495, 3, [5, 7, 8, 9], 19⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩,
  ⟨4434185962023, 3, [1, 5, 8, 9], 27⟩, ⟨4433120346639, 3, [2, 3, 8, 9], 27⟩, ⟨4433153901071, 3, [2, 3, 8, 9], 27⟩, ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩, ⟨4435763282447, 3, [1, 3, 4, 5], 26⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩, ⟨4437952184855, 3, [3, 5, 6, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩,
  ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450870641175, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨5533135290895, 2, [5, 6, 7, 8, 9], 17⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨22025818096143, 2, [2, 4, 7, 8, 9], 14⟩, ⟨4433087054351, 3, [4, 5, 8, 9], 23⟩,
  ⟨4433087316511, 3, [5, 6, 7, 8], 29⟩, ⟨4433087316527, 3, [5, 6, 7, 8], 29⟩, ⟨4433087578639, 3, [5, 6, 7, 8], 37⟩, ⟨4433104093711, 3, [5, 6, 7, 8], 39⟩, ⟨4433120870927, 3, [3, 5, 6, 8], 29⟩, ⟨4433137123855, 3, [2, 3, 6, 8], 31⟩,
  ⟨4433154425359, 3, [5, 6, 7, 8], 29⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound674 : checkSeedIndex localPlan674 localIndex674 = true :=
  index_of_summary_map localPlan674 (by decide +kernel)

private def localTags674 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 105743804380404736962939873761042694087709038774623469604, 3160818821781015104889436772461340562375121006378946598, 3160818821779622329140859946206922358189521575887503394,
  3256601254607680160301540066922502396700628320612778018, 3160818821779622307883596290449061138681091741625548836, 105652456120262363784526594446907143464666278088262549538, 3065036480140707453077353935738876895407593956873471056,
  2394559451035636284844839987398770999976454525397631009, 395677189090053305848128879275173294876496854241154891802, 2969248110027757063384224071111471227301026955846750242, 2496310655993034553293408664989815642926631358933565472,
  393570031105812624906294880700290759712228242935745871903, 3160818821779622307883271846162057882137283623664750609, 105652454658760726453623676243222310748383258432330006562, 3065036480140707453077354173385887737792553233087661136,
  3065036388863755994346468763871934358907263765287403553, 3160818821781015104889436772458922138890185690560200737, 3065036388862362878315525016679053226290267609528270882, 396054385034086353805512477761300245147169377349242322977,
  2975230127619202132205987481637864214520409768913273935, 2304798404440467696697833974158375197629611353867092000, 396245930899953568418019464073564889747033810397718974507, 3448164658739854662753715037588374751202777830042767366,
  1245160026119192908246904307587488920953817359484063762, 3639730985919905678927973802494165374348972149657763858, 392420628758248683296170043627504040227365233517010616359, 394234530502567089291424133605378317919128453109765902343,
  394138749531262971237776736911233290141682065436292747264, 392324872541708002802164173190239224538589065045671743488, 3543948553069548463693038366298161445884005040097398789, 397018127005912611107799902013068642612215824758696509478,
  3448164658739854662754039318472052855645914144470142977, 2298771172178736530367539055060280127389368979847909396, 394623630559323842489798866385641968397076454064631971865, 395102500339046917923687133678900184131613454378037612567,
  4996342999887947583643406635032
]

private theorem localCoverage674 :
    indexedCliqueCoverage localPlan674 localIndex674 4434160534031 35184097124927 localTags674 = true := by decide +kernel

theorem localCovered674 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160534031 x) (upper : packedSubset x 35184097124927)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan674 localIndex674 localIndexSound674
    localCoverage674 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows674 kept (equal rfl ▸ correct) noClique absent

private def localKeys675 : List Nat := [4434160534311, 4434161058599, 4434227643175]

private def localRows675 : List SemanticReceipt := [(ofCompact SevenBitmap.row589 SevenBitmap.bank589 SevenBitmap.checked589), (ofCompact SevenBitmap.row634 SevenBitmap.bank634 SevenBitmap.checked634), (ofCompact SevenBitmap.row752 SevenBitmap.bank752 SevenBitmap.checked752)]

private theorem alignedRows675 :
    localRows675.map SemanticReceipt.core = localKeys675.map (fun c => c % 2^36) := by rfl

private def localPlan675 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[36]'(by decide), batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide),
  batch6[34]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide),
  batch9[22]'(by decide), batch9[46]'(by decide), batch9[47]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch10[3]'(by decide),
  batch10[34]'(by decide), batch10[37]'(by decide), batch11[33]'(by decide), batch11[58]'(by decide), batch12[5]'(by decide), batch12[6]'(by decide),
  batch13[14]'(by decide), batch13[59]'(by decide), batch13[62]'(by decide), batch14[0]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide),
  batch14[54]'(by decide), batch15[21]'(by decide), batch15[23]'(by decide), batch16[54]'(by decide), batch16[56]'(by decide), batch17[2]'(by decide),
  batch17[3]'(by decide), batch17[12]'(by decide), batch17[13]'(by decide), batch17[57]'(by decide), batch18[15]'(by decide), batch18[21]'(by decide),
  batch18[23]'(by decide), batch18[24]'(by decide), batch18[54]'(by decide), batch30[34]'(by decide), batch31[14]'(by decide), batch31[15]'(by decide),
  batch31[20]'(by decide), batch31[63]'(by decide), batch33[11]'(by decide), batch33[12]'(by decide), batch33[23]'(by decide), batch33[46]'(by decide),
  batch34[6]'(by decide), batch34[8]'(by decide), batch34[10]'(by decide), batch35[5]'(by decide), batch35[11]'(by decide), batch35[30]'(by decide),
  batch36[40]'(by decide), batch36[57]'(by decide), batch36[59]'(by decide), batch37[0]'(by decide), batch39[22]'(by decide), batch39[29]'(by decide),
  batch40[22]'(by decide), batch42[37]'(by decide), batch42[52]'(by decide), batch43[24]'(by decide), batch43[26]'(by decide), batch43[55]'(by decide),
  batch48[55]'(by decide), batch51[24]'(by decide), batch51[32]'(by decide), batch52[31]'(by decide), batch53[20]'(by decide), batch53[49]'(by decide),
  batch53[54]'(by decide), batch55[52]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys675.contains
  exactCore := true

private def localIndex675 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩,
  ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4434152669975, 3, [3, 4, 5, 9], 23⟩, ⟨4433086792463, 3, [2, 3, 8, 9], 35⟩, ⟨4434160534295, 3, [0, 3, 8, 9], 29⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4433095181095, 2, [3, 4, 5, 8, 9], 21⟩,
  ⟨4433120346663, 3, [0, 3, 8, 9], 19⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4435771147031, 3, [0, 7, 8], 26⟩, ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4436299629335, 3, [2, 3, 7, 8], 33⟩,
  ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4438447637031, 3, [3, 5, 7, 9], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501351, 3, [3, 7, 8, 9], 21⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4709030052647, 3, [3, 4, 7, 9], 18⟩, ⟨4707956834855, 3, [3, 5, 7, 9], 21⟩,
  ⟨4707989864999, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨22025264448295, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4434160542503, 3, [0, 3, 4, 8], 33⟩, ⟨4433087316511, 3, [5, 6, 7, 8], 29⟩, ⟨4433087316527, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433087316751, 3, [5, 6, 7, 8], 25⟩, ⟨4433095705383, 3, [3, 4, 5, 8], 31⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4434194088727, 3, [3, 5, 6, 8], 35⟩, ⟨4434194612775, 3, [3, 5, 8, 9], 25⟩, ⟨4434219778839, 3, [3, 5, 6, 8], 37⟩,
  ⟨4433154425359, 3, [5, 6, 7, 8], 29⟩, ⟨4433154425383, 3, [3, 5, 6, 8], 25⟩, ⟨4433162289959, 2, [3, 4, 5, 6, 8], 27⟩, ⟨4435234276135, 3, [0, 3, 7], 26⟩, ⟨4435242664711, 3, [0, 5, 8], 33⟩, ⟨4435292996391, 2, [1, 3, 4, 5, 6], 26⟩,
  ⟨4437390148391, 3, [3, 4, 5, 8], 43⟩, ⟨4437407449639, 3, [3, 5, 6, 7], 27⟩, ⟨4437415313959, 3, [0, 3, 5, 8], 39⟩, ⟨4437441004071, 3, [5, 6, 7, 8], 27⟩, ⟨4442750468903, 3, [3, 4, 7, 9], 23⟩, ⟨4441685115687, 3, [3, 4, 7, 8], 43⟩,
  ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4450266661671, 2, [0, 3, 7, 8, 9], 22⟩, ⟨4450325381927, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4454553764391, 3, [0, 3, 5, 7], 35⟩, ⟨4454561628711, 3, [1, 3, 7, 8], 29⟩, ⟨4458856596007, 3, [0, 3, 7, 8], 28⟩,
  ⟨4434161058615, 3, [3, 5, 8], 25⟩, ⟨4436300153383, 3, [0, 3, 4, 5], 30⟩, ⟨4435267830535, 3, [0, 3, 5], 30⟩, ⟨4441743835943, 3, [3, 4, 6, 7], 27⟩, ⟨4450267185959, 3, [1, 3, 7, 8], 25⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩,
  ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound675 : checkSeedIndex localPlan675 localIndex675 = true :=
  index_of_summary_map localPlan675 (by decide +kernel)

private def localTags675 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 396533289890606944073749461207284716767050233324924698657, 3454104292070206900135568870413917171419288453819860038, 394904998763242154828543776785176252867260047423170547779,
  3639730985919905678927973802494241505226244117651132493, 396443540627034571909402043465379568539183419525169676327, 399700042499307535862228649114396747917900313674146517069, 3639730985919905678927973802494165375511481576319094786,
  395964524697704928094726178890347152437359502029164249127, 394042974406076907935171462637618805332547692423476285502, 2969248110029162791332893542214893155130516467398611023, 19545386393476990642803912929098750684758243477844721696,
  3831295851576018959288342646390428755272122105245270040, 392516519342867968951123708412371549763193602990848802857, 3065036481255746074335850056421079892496196932147810380, 397299521584298867008140827654730803496988634637093240865,
  1724076483108323123990241374416209806612193164277452802, 395772959830978380065698693027896872655035752674347188243, 395198323693898516872107323670264909910924176002794393630, 3448164658739854662753715032651046164476554305378521112,
  1251150721241396367961096985805723138320856812439474188, 392324865234199816147649582171814985490390740626721406994, 395485616917066025904756502960306189684259333756774322212, 399215136625831713917387057482931590768158677275705348125,
  1724076483106915375822709476129761956846064518529814529, 395677235858215817172066575659266918547824699699073908755, 396916391853008940852331061139541624351354276074466447392, 2394559359065967566777465472214329389117999884304519194,
  394432064232166104809078922501582311573061600054437937178, 392995324816697391815112175712461512363018864701241229343, 3448164658739854662753715032651046163324459491512877061, 2304751636990191186413136971456213247097722581609877517,
  4996334536761571142636470665241
]

private theorem localCoverage675 :
    indexedCliqueCoverage localPlan675 localIndex675 4434160534279 35184097125183 localTags675 = true := by decide +kernel

theorem localCovered675 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160534279 x) (upper : packedSubset x 35184097125183)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan675 localIndex675 localIndexSound675
    localCoverage675 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows675 kept (equal rfl ▸ correct) noClique absent

private def localKeys676 : List Nat := [4434160534167]

private def localRows676 : List SemanticReceipt := [(ofCompact SevenBitmap.row588 SevenBitmap.bank588 SevenBitmap.checked588)]

private theorem alignedRows676 :
    localRows676.map SemanticReceipt.core = localKeys676.map (fun c => c % 2^36) := by rfl

private def localPlan676 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide),
  batch0[42]'(by decide), batch1[4]'(by decide), batch1[36]'(by decide), batch1[42]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch1[62]'(by decide), batch2[12]'(by decide), batch2[21]'(by decide), batch2[28]'(by decide),
  batch3[55]'(by decide), batch5[47]'(by decide), batch5[59]'(by decide), batch6[33]'(by decide), batch8[10]'(by decide), batch8[28]'(by decide),
  batch9[44]'(by decide), batch9[45]'(by decide), batch10[33]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide), batch11[55]'(by decide),
  batch11[57]'(by decide), batch12[25]'(by decide), batch13[12]'(by decide), batch13[22]'(by decide), batch13[24]'(by decide), batch13[43]'(by decide),
  batch13[59]'(by decide), batch13[63]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[52]'(by decide), batch14[53]'(by decide),
  batch15[21]'(by decide), batch15[59]'(by decide), batch16[55]'(by decide), batch17[13]'(by decide), batch26[39]'(by decide), batch28[0]'(by decide),
  batch29[15]'(by decide), batch29[26]'(by decide), batch30[29]'(by decide), batch30[33]'(by decide), batch31[14]'(by decide), batch31[15]'(by decide),
  batch31[18]'(by decide), batch31[19]'(by decide), batch31[36]'(by decide), batch32[29]'(by decide), batch33[10]'(by decide), batch33[22]'(by decide),
  batch33[38]'(by decide), batch33[59]'(by decide), batch34[7]'(by decide), batch34[43]'(by decide), batch36[14]'(by decide), batch36[57]'(by decide),
  batch36[59]'(by decide), batch38[50]'(by decide), batch40[22]'(by decide), batch41[50]'(by decide), batch42[36]'(by decide), batch48[54]'(by decide),
  batch49[54]'(by decide), batch50[23]'(by decide), batch50[54]'(by decide), batch51[63]'(by decide), batch52[29]'(by decide), batch53[51]'(by decide),
  batch55[41]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys676.contains
  exactCore := true

private def localIndex676 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433632051863, 2, [3, 4, 5, 8, 9], 20⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩,
  ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4433699160727, 2, [3, 4, 5, 6, 8], 26⟩,
  ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4434160534183, 3, [0, 3, 8, 9], 21⟩, ⟨4434194088471, 3, [2, 3, 8, 9], 19⟩, ⟨4434227642903, 3, [0, 3, 8, 9], 19⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩,
  ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩, ⟨4436308017687, 3, [1, 6, 7, 8], 28⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437919154711, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437927019159, 3, [3, 4, 5, 8], 43⟩, ⟨4437952184855, 3, [3, 5, 6, 8], 27⟩,
  ⟨4438447637031, 3, [3, 5, 7, 9], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4433657741967, 3, [3, 5, 6, 8], 29⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152669863, 3, [3, 4, 5, 9], 23⟩, ⟨4434160534199, 3, [0, 3, 8, 9], 40⟩, ⟨4434160542359, 3, [3, 4, 6, 8], 33⟩, ⟨4433087316511, 3, [5, 6, 7, 8], 29⟩, ⟨4433087316527, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433087316623, 3, [5, 6, 7, 8], 25⟩, ⟨4434161058455, 3, [3, 5, 8, 9], 15⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434185700007, 3, [3, 5, 8, 9], 31⟩, ⟨4434194088591, 3, [3, 5, 6, 8], 35⟩, ⟨4434194612759, 3, [3, 5, 8, 9], 25⟩,
  ⟨4434219254439, 3, [1, 3, 8, 9], 25⟩, ⟨4434219254415, 3, [3, 4, 5, 6], 27⟩, ⟨4434228167191, 3, [3, 5, 6, 8], 25⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4438447112871, 3, [3, 7, 8, 9], 31⟩, ⟨4437407449639, 3, [3, 5, 6, 7], 27⟩,
  ⟨4437415313959, 3, [0, 3, 5, 8], 39⟩, ⟨4442742080167, 3, [3, 7, 8, 9], 31⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4451340403351, 3, [3, 5, 7, 8], 25⟩, ⟨4434161058487, 3, [3, 5, 8], 25⟩,
  ⟨4434194088631, 3, [3, 5, 6, 8], 39⟩, ⟨4434219778727, 3, [3, 5, 6, 8], 37⟩, ⟨4434252808871, 3, [3, 5, 6, 8], 31⟩, ⟨4438514221735, 3, [3, 6, 7, 8], 31⟩, ⟨4442809189031, 3, [3, 6, 7, 8], 31⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound676 : checkSeedIndex localPlan676 localIndex676 = true :=
  index_of_summary_map localPlan676 (by decide +kernel)

private def localTags676 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3166859298990557597461156831919471537934236244873707553, 3448164658739854662754042487650537974335143438524350498, 3448164658739854662753715037648822001427993563035930684,
  397688687409276044166561576347522808825175320690445586489, 396347746502395161694941961403282972424199589546851631128, 3065036388863773008651738448482624026255008480786251809, 396922413332036634212371928870993609624021021448739094561,
  3256601254607680139049144342970379946981235082668609583, 102774549030796871286641124592288560741344822501050744868, 3160818821781017827200295980107704849543565170608050191, 396251928993260188792344114761098162908400895625907142690,
  394809220714985913947961627948113059226002940652605542437, 3256601254607680160332694481912309273210514299590611021, 393378435548376836834439334515431380006725983043676602404, 392324853542186717500426236542336323760126600993191432233,
  392893596904309436540360579951673663929992965820900773898, 3160818821779622307883271851118729504494006560168218624, 102683212486819303805459855769914854737844394573126959138, 3065036480319115456245573005467785144117417872223831089,
  397969988383427693383672604479109063229857810517386461217, 1819864762099035835476211749280061648394464831782719488, 396060365589150327583225366859985137954742743639386554392, 395868797801494457203077711662050556684707485881516953637,
  395485628610350266007438608593856348615404096870911840284, 2298771080231360411963249405698933094510148939651026972, 395389894405717283012247008565878359401993101546954031129, 392995358432103379545613751355827954366737484438698790919,
  2969248110027757063383897408405769376139774950778998806, 398161543109270868526875962732891259251053541008259219488, 1245160025873871099706086618493144873999828208787787783, 392324879849216189456678764208663312653220937186046836754,
  397299505507559233206295025833403969498677064567989080073, 1163298660182873411642
]

private theorem localCoverage676 :
    indexedCliqueCoverage localPlan676 localIndex676 4434160534151 35184097125055 localTags676 = true := by decide +kernel

theorem localCovered676 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160534151 x) (upper : packedSubset x 35184097125055)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan676 localIndex676 localIndexSound676
    localCoverage676 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows676 kept (equal rfl ▸ correct) noClique absent

private def localKeys677 : List Nat := []

private def localRows677 : List SemanticReceipt := []

private theorem alignedRows677 :
    localRows677.map SemanticReceipt.core = localKeys677.map (fun c => c % 2^36) := by rfl

private def localPlan677 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[36]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch5[47]'(by decide), batch5[61]'(by decide), batch8[10]'(by decide),
  batch8[50]'(by decide), batch9[13]'(by decide), batch9[22]'(by decide), batch9[44]'(by decide), batch9[45]'(by decide), batch9[47]'(by decide),
  batch10[37]'(by decide), batch10[55]'(by decide), batch13[12]'(by decide), batch13[14]'(by decide), batch13[45]'(by decide), batch14[41]'(by decide),
  batch14[50]'(by decide), batch14[52]'(by decide), batch14[53]'(by decide), batch15[21]'(by decide), batch16[55]'(by decide), batch17[3]'(by decide),
  batch17[13]'(by decide), batch28[0]'(by decide), batch29[26]'(by decide), batch31[14]'(by decide), batch31[15]'(by decide), batch31[18]'(by decide),
  batch31[36]'(by decide), batch32[29]'(by decide), batch33[10]'(by decide), batch33[12]'(by decide), batch33[38]'(by decide), batch33[46]'(by decide),
  batch34[43]'(by decide), batch36[59]'(by decide), batch38[50]'(by decide), batch41[50]'(by decide), batch50[23]'(by decide), batch50[54]'(by decide),
  batch51[63]'(by decide), batch52[29]'(by decide), batch53[49]'(by decide), batch56[54]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys677.contains
  exactCore := true

private def localIndex677 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152669975, 3, [3, 4, 5, 9], 23⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4434160534183, 3, [0, 3, 8, 9], 21⟩, ⟨4434160534295, 3, [0, 3, 8, 9], 29⟩,
  ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437977350799, 3, [3, 6, 7, 8], 31⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩,
  ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩,
  ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152669863, 3, [3, 4, 5, 9], 23⟩, ⟨4433087316511, 3, [5, 6, 7, 8], 29⟩, ⟨4433087316527, 3, [5, 6, 7, 8], 29⟩, ⟨4433087316623, 3, [5, 6, 7, 8], 25⟩,
  ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434185700007, 3, [3, 5, 8, 9], 31⟩, ⟨4434194088591, 3, [3, 5, 6, 8], 35⟩, ⟨4434194088727, 3, [3, 5, 6, 8], 35⟩, ⟨4434219254439, 3, [1, 3, 8, 9], 25⟩, ⟨4434219778839, 3, [3, 5, 6, 8], 37⟩,
  ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4437415313959, 3, [0, 3, 5, 8], 39⟩, ⟨4442742080167, 3, [3, 7, 8, 9], 31⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4434219778727, 3, [3, 5, 6, 8], 37⟩, ⟨4434252808871, 3, [3, 5, 6, 8], 31⟩,
  ⟨4438514221735, 3, [3, 6, 7, 8], 31⟩, ⟨4442809189031, 3, [3, 6, 7, 8], 31⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4441668862503, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound677 : checkSeedIndex localPlan677 localIndex677 = true :=
  index_of_summary_map localPlan677 (by decide +kernel)

private def localTags677 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 393091156849681880525246579912848756674190521679596355617, 397018178225373185340269745935071397739505625137907372077, 3262583271619305811431082828550950739096707136909611056,
  2969248110027757084740141208716706496465706377980215332, 2496358885969488579699016403831828132910127496413904928, 396730830927736449032910225811688538846142945402451656735, 3065036388862362857052744223633632370134438344724910116,
  3160818821781013743728814990637582374423351331601383457, 2394559450210514156975538578249578793350519947226513442, 394144714010143441831557228550626312705116114438980567066, 2298771080231360411963249400784649527093120411179094057,
  394240500827476402467880318094399398849685995656006205465, 3160818821779622307883271851094551154113966291707432964, 1819864762099018821269595234304399523409305878348107811, 394719377915488186895260711804034335726401898056626274328,
  2490341791984615391057292947026382256731740836299280404, 2394559359065967566777140795194674287484722156948623394, 392707997979503740028221002746320746633019212387489611802, 393378483686853213510353374657301546165878539653876809759,
  1439999258329973198886
]

private theorem localCoverage677 :
    indexedCliqueCoverage localPlan677 localIndex677 4434160534407 35184097125311 localTags677 = true := by decide +kernel

theorem localCovered677 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160534407 x) (upper : packedSubset x 35184097125311)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan677 localIndex677 localIndexSound677
    localCoverage677 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows677 kept (equal rfl ▸ correct) noClique absent

private def localKeys678 : List Nat := []

private def localRows678 : List SemanticReceipt := []

private theorem alignedRows678 :
    localRows678.map SemanticReceipt.core = localKeys678.map (fun c => c % 2^36) := by rfl

private def localPlan678 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[36]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide),
  batch2[55]'(by decide), batch3[56]'(by decide), batch5[60]'(by decide), batch8[48]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide),
  batch9[20]'(by decide), batch9[41]'(by decide), batch9[42]'(by decide), batch9[43]'(by decide), batch9[56]'(by decide), batch10[0]'(by decide),
  batch10[36]'(by decide), batch10[50]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[24]'(by decide), batch13[22]'(by decide),
  batch13[62]'(by decide), batch13[63]'(by decide), batch14[41]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch15[21]'(by decide),
  batch15[23]'(by decide), batch15[24]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide), batch17[1]'(by decide), batch17[10]'(by decide),
  batch17[53]'(by decide), batch17[61]'(by decide), batch18[33]'(by decide), batch27[13]'(by decide), batch31[14]'(by decide), batch31[15]'(by decide),
  batch31[17]'(by decide), batch31[62]'(by decide), batch32[12]'(by decide), batch33[8]'(by decide), batch33[9]'(by decide), batch33[21]'(by decide),
  batch33[37]'(by decide), batch34[6]'(by decide), batch36[46]'(by decide), batch40[11]'(by decide), batch48[53]'(by decide), batch49[53]'(by decide),
  batch50[21]'(by decide), batch50[52]'(by decide), batch50[62]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys678.contains
  exactCore := true

private def localIndex678 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩,
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩,
  ⟨4434152669799, 3, [3, 4, 5, 9], 25⟩, ⟨4433086792271, 3, [2, 3, 8, 9], 17⟩, ⟨4434160534103, 3, [0, 3, 8, 9], 36⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩,
  ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩, ⟨4433153901071, 3, [2, 3, 8, 9], 27⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437919154711, 2, [3, 5, 6, 7, 8], 24⟩,
  ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩,
  ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩,
  ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨5533126902351, 3, [5, 8, 9], 19⟩, ⟨4433682907735, 3, [3, 5, 6, 8], 33⟩, ⟨4433087316511, 3, [5, 6, 7, 8], 29⟩, ⟨4433087316527, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433087316559, 3, [3, 5, 8, 9], 23⟩, ⟨4433632576079, 3, [3, 4, 5, 8], 31⟩, ⟨4433103569487, 3, [3, 5, 6, 8], 31⟩, ⟨4433120346703, 3, [3, 5, 6, 8], 23⟩, ⟨4434194088535, 3, [3, 5, 6, 8], 35⟩, ⟨4433120870927, 3, [3, 5, 6, 8], 29⟩,
  ⟨4434219254359, 3, [3, 4, 5, 6], 27⟩, ⟨4433154425359, 3, [5, 6, 7, 8], 29⟩, ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4445963305575, 3, [3, 7, 8], 26⟩, ⟨4434161058423, 3, [3, 5, 8], 25⟩, ⟨4433120346735, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433146036839, 3, [3, 5, 6, 8], 33⟩, ⟨4434252808807, 3, [3, 5, 6, 8], 31⟩, ⟨4433187455567, 3, [3, 5, 6, 8], 27⟩
]

private theorem localIndexSound678 : checkSeedIndex localPlan678 localIndex678 = true :=
  index_of_summary_map localPlan678 (by decide +kernel)

private def localTags678 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3166808146187925123992102959551020864946318277035032609, 3160818821779622329114897986570660576662899099986821154, 394336318336945872958247692718987869452953739979588370466,
  392516424253804777593138539142839108705777043705397579831, 2496370577515564310501494263764453038816645334832058402, 397497048006791107243326527861261701309113807915286790175, 3065036388862362857052744223633632370134438250235498513,
  393091159864298005495134143341510290582698200336439574561, 392420672603075818654526983276185309083049154465286914072, 2394559359065967566777465392983748894086098552112812055, 394240500827967027369229603149633249804619098867789398042,
  397299517199749352844439123698993704141059893404120514591, 1724076483106915375812324644730622518197558972482260993, 3735513418747962489246745536482261419576510792636825619, 2975228666050662565728249052030765819049931344314171432,
  2969248201306100978869735159073543158893075393614512160, 396539239755383975392874182770496379590333815983834202144, 394815201270986518343474031336534428163606842415221637144, 2394559359065967566777466185269001459824642472837255192,
  394336280337814110262946261396250541945128160579744104474, 393186888220851867764522895522487386625046495355842199583, 3448164658739854662753715032651046163324459491512877061, 2304741406389526549166796741052870046239257759626301454,
  4996333327798858602792650014745
]

private theorem localCoverage678 :
    indexedCliqueCoverage localPlan678 localIndex678 4434160534087 35184097124991 localTags678 = true := by decide +kernel

theorem localCovered678 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160534087 x) (upper : packedSubset x 35184097124991)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan678 localIndex678 localIndexSound678
    localCoverage678 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows678 kept (equal rfl ▸ correct) noClique absent

private def localKeys679 : List Nat := []

private def localRows679 : List SemanticReceipt := []

private theorem alignedRows679 :
    localRows679.map SemanticReceipt.core = localKeys679.map (fun c => c % 2^36) := by rfl

private def localPlan679 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[36]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[60]'(by decide),
  batch8[48]'(by decide), batch8[49]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[20]'(by decide), batch9[22]'(by decide),
  batch9[42]'(by decide), batch9[43]'(by decide), batch9[46]'(by decide), batch10[0]'(by decide), batch10[1]'(by decide), batch10[36]'(by decide),
  batch10[37]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide), batch13[14]'(by decide), batch13[22]'(by decide),
  batch13[62]'(by decide), batch13[63]'(by decide), batch14[41]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide),
  batch15[21]'(by decide), batch15[23]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[57]'(by decide),
  batch27[13]'(by decide), batch31[14]'(by decide), batch31[20]'(by decide), batch33[9]'(by decide), batch33[11]'(by decide), batch33[37]'(by decide),
  batch34[6]'(by decide), batch36[46]'(by decide), batch40[11]'(by decide), batch40[22]'(by decide), batch48[53]'(by decide), batch50[21]'(by decide),
  batch50[52]'(by decide), batch56[54]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys679.contains
  exactCore := true

private def localIndex679 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669799, 3, [3, 4, 5, 9], 25⟩, ⟨4434152669975, 3, [3, 4, 5, 9], 23⟩,
  ⟨4434160534103, 3, [0, 3, 8, 9], 36⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433086792463, 3, [2, 3, 8, 9], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩,
  ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437919154711, 2, [3, 5, 6, 7, 8], 24⟩,
  ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩,
  ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩,
  ⟨4433682907735, 3, [3, 5, 6, 8], 33⟩, ⟨4433087316511, 3, [5, 6, 7, 8], 29⟩, ⟨4433087316751, 3, [5, 6, 7, 8], 25⟩, ⟨4434194088535, 3, [3, 5, 6, 8], 35⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4434219254359, 3, [3, 4, 5, 6], 27⟩,
  ⟨4433154425359, 3, [5, 6, 7, 8], 29⟩, ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4445963305575, 3, [3, 7, 8], 26⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4434161058423, 3, [3, 5, 8], 25⟩, ⟨4433146036839, 3, [3, 5, 6, 8], 33⟩,
  ⟨4434252808807, 3, [3, 5, 6, 8], 31⟩, ⟨4441668862503, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound679 : checkSeedIndex localPlan679 localIndex679 = true :=
  index_of_summary_map localPlan679 (by decide +kernel)

private def localTags679 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3166806684686287112524450913988052296093906178437939233, 2969248201261497085233648642107133366063168570456801314, 395485619840046999821364133268003545432505642795646648352,
  3448164658739854662753715032651046164476272817516843051, 394240530058111267504861212903932526114844581050527649802, 396443498244112532062363009570200426430276221006700482607, 2490341791983227017628437837893593254664717940332367892,
  2975224281501148742324486451747920623278725534366826527, 3448164658739854662753715032651046164473458029094965289, 1251143413599404901910646398407865369687209204477071371, 392324862311196541485843745764445320057824701314856321042,
  2304737021728508999666861423744912121631993469733703712, 395772987599711587155214476189984927316163572584385478681, 2490341791983227017628437837893517659905814981482188839, 2975227204549025575102505313982759925287382457826410527,
  394815205564079278567981222198975390691492646909197488146, 1819864762097626364945929402819747874907334404165931032, 394910977856982887368794563353427634579680390675298844696, 2490341791984616071627220274187908502533393986849280022,
  6105523976165759408538617384997
]

private theorem localCoverage679 :
    indexedCliqueCoverage localPlan679 localIndex679 4434160534343 35184097125247 localTags679 = true := by decide +kernel

theorem localCovered679 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160534343 x) (upper : packedSubset x 35184097125247)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan679 localIndex679 localIndexSound679
    localCoverage679 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows679 kept (equal rfl ▸ correct) noClique absent

private def localKeys680 : List Nat := []

private def localRows680 : List SemanticReceipt := []

private theorem alignedRows680 :
    localRows680.map SemanticReceipt.core = localKeys680.map (fun c => c % 2^36) := by rfl

private def localPlan680 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[36]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[55]'(by decide), batch3[56]'(by decide),
  batch5[59]'(by decide), batch5[60]'(by decide), batch8[10]'(by decide), batch8[48]'(by decide), batch9[10]'(by decide), batch9[20]'(by decide),
  batch9[42]'(by decide), batch9[43]'(by decide), batch9[44]'(by decide), batch10[0]'(by decide), batch10[36]'(by decide), batch10[52]'(by decide),
  batch10[53]'(by decide), batch12[4]'(by decide), batch13[12]'(by decide), batch13[22]'(by decide), batch13[45]'(by decide), batch13[63]'(by decide),
  batch14[41]'(by decide), batch14[51]'(by decide), batch14[52]'(by decide), batch14[53]'(by decide), batch15[21]'(by decide), batch15[59]'(by decide),
  batch15[60]'(by decide), batch17[1]'(by decide), batch27[13]'(by decide), batch31[15]'(by decide), batch31[18]'(by decide), batch33[9]'(by decide),
  batch33[10]'(by decide), batch33[37]'(by decide), batch33[59]'(by decide), batch36[46]'(by decide), batch40[11]'(by decide), batch40[22]'(by decide),
  batch48[53]'(by decide), batch50[21]'(by decide), batch50[52]'(by decide), batch56[54]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys680.contains
  exactCore := true

private def localIndex680 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669799, 3, [3, 4, 5, 9], 25⟩,
  ⟨4434160534103, 3, [0, 3, 8, 9], 36⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437919154711, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437977350799, 3, [3, 6, 7, 8], 31⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4433682907735, 3, [3, 5, 6, 8], 33⟩, ⟨4433087316527, 3, [5, 6, 7, 8], 29⟩, ⟨4433087316623, 3, [5, 6, 7, 8], 25⟩, ⟨4434194088535, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434194088591, 3, [3, 5, 6, 8], 35⟩, ⟨4434219254359, 3, [3, 4, 5, 6], 27⟩, ⟨4434219254415, 3, [3, 4, 5, 6], 27⟩, ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4445963305575, 3, [3, 7, 8], 26⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩,
  ⟨4434161058423, 3, [3, 5, 8], 25⟩, ⟨4433146036839, 3, [3, 5, 6, 8], 33⟩, ⟨4434252808807, 3, [3, 5, 6, 8], 31⟩, ⟨4441668862503, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound680 : checkSeedIndex localPlan680 localIndex680 = true :=
  index_of_summary_map localPlan680 (by decide +kernel)

private def localTags680 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 395868752494407100492562413302669237058399838272305037344, 2496328193988989343458495472319056296206934636604031009, 393091120312140947252632086445822108256749043928285577247,
  3256601254607680139049144342970455542900395492269428773, 396826604590751842759257167745614363299584978839934140452, 397209728475968314973846754502401864999577821689395875865, 2394559359065967566777140795211599507218810594154582061,
  394623630559301553994552983837534340467574884180844019738, 3256601254607680139049144342970455395323909623507517471, 393186889682264298031228035736049793050555137395828850724, 394042968559958853184129340222036320295581872909309837325,
  393474276441448775487771274454927413456713225296301723648, 394527846664949559788951596492987695987806564104648851480, 2394559359065967566777140790246541036931223674012897318, 392708006748691969975263103427712585041619918657157005338,
  396150145544099936200670363428630972161110992725310439455, 2298771080231360433210452510867588855312172831173382174, 394815196885812572106105894842808733118038282403669737497, 396054354342128249253484807480252610753760310568018710532,
  5625290283526703038377658814478
]

private theorem localCoverage680 :
    indexedCliqueCoverage localPlan680 localIndex680 4434160534215 35184097125375 localTags680 = true := by decide +kernel

theorem localCovered680 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160534215 x) (upper : packedSubset x 35184097125375)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan680 localIndex680 localIndexSound680
    localCoverage680 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows680 kept (equal rfl ▸ correct) noClique absent

private def localKeys681 : List Nat := [4434160538151, 4442750472743]

private def localRows681 : List SemanticReceipt := [(ofCompact SevenBitmap.row590 SevenBitmap.bank590 SevenBitmap.checked590), (ofCompact SevenBitmap.row1099 SevenBitmap.bank1099 SevenBitmap.checked1099)]

private theorem alignedRows681 :
    localRows681.map SemanticReceipt.core = localKeys681.map (fun c => c % 2^36) := by rfl

private def localPlan681 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch2[1]'(by decide),
  batch2[9]'(by decide), batch2[22]'(by decide), batch4[35]'(by decide), batch7[1]'(by decide), batch9[26]'(by decide), batch9[27]'(by decide),
  batch9[55]'(by decide), batch9[61]'(by decide), batch10[11]'(by decide), batch10[28]'(by decide), batch10[46]'(by decide), batch11[35]'(by decide),
  batch11[51]'(by decide), batch11[60]'(by decide), batch12[25]'(by decide), batch13[17]'(by decide), batch13[21]'(by decide), batch14[0]'(by decide),
  batch14[51]'(by decide), batch15[21]'(by decide), batch15[24]'(by decide), batch17[0]'(by decide), batch17[13]'(by decide), batch18[17]'(by decide),
  batch18[20]'(by decide), batch18[24]'(by decide), batch18[27]'(by decide), batch18[59]'(by decide), batch29[28]'(by decide), batch29[51]'(by decide),
  batch30[32]'(by decide), batch30[39]'(by decide), batch30[40]'(by decide), batch31[8]'(by decide), batch31[47]'(by decide), batch31[61]'(by decide),
  batch32[1]'(by decide), batch32[20]'(by decide), batch32[21]'(by decide), batch32[38]'(by decide), batch32[58]'(by decide), batch33[48]'(by decide),
  batch34[1]'(by decide), batch34[2]'(by decide), batch34[22]'(by decide), batch34[61]'(by decide), batch35[6]'(by decide), batch35[13]'(by decide),
  batch35[21]'(by decide), batch35[32]'(by decide), batch36[29]'(by decide), batch36[38]'(by decide), batch36[44]'(by decide), batch36[51]'(by decide),
  batch37[4]'(by decide), batch39[15]'(by decide), batch40[16]'(by decide), batch42[40]'(by decide), batch42[41]'(by decide), batch42[46]'(by decide),
  batch42[47]'(by decide), batch43[1]'(by decide), batch43[5]'(by decide), batch43[26]'(by decide), batch43[55]'(by decide), batch50[34]'(by decide),
  batch51[24]'(by decide), batch52[33]'(by decide), batch52[62]'(by decide), batch53[21]'(by decide), batch53[49]'(by decide), batch53[55]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys681.contains
  exactCore := true

private def localIndex681 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩,
  ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673831, 3, [3, 5, 7, 9], 23⟩,
  ⟨4434160538135, 3, [3, 4, 8, 9], 24⟩, ⟨4434160796199, 3, [0, 5, 8, 9], 17⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4434185962023, 3, [1, 5, 8, 9], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435771150871, 3, [1, 4, 8], 26⟩,
  ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩, ⟨4436308017687, 3, [1, 6, 7, 8], 28⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4438455501351, 3, [3, 7, 8, 9], 21⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450870641175, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4709030056487, 3, [3, 4, 7, 9], 18⟩,
  ⟨4707956572711, 3, [5, 7, 8, 9], 21⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4716546245159, 2, [0, 3, 7, 8, 9], 19⟩, ⟨22025264452135, 3, [3, 4, 7, 9], 19⟩, ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩, ⟨4434152935975, 3, [3, 4, 5, 7], 43⟩,
  ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩, ⟨4434160546327, 3, [2, 3, 4, 8], 33⟩, ⟨4434160546343, 3, [0, 3, 4, 8], 29⟩, ⟨4433087062567, 3, [0, 4, 5, 8], 41⟩, ⟨4434168934951, 3, [1, 4, 6, 8], 31⟩, ⟨4433095447047, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433095709191, 3, [3, 4, 6, 8], 31⟩, ⟨4434177315351, 3, [3, 4, 6, 8], 35⟩, ⟨4434177315367, 3, [3, 4, 6, 8], 27⟩, ⟨4434185703975, 3, [1, 3, 8, 9], 27⟩, ⟨4433112486439, 3, [3, 5, 7, 8], 33⟩, ⟨4433146040871, 2, [3, 5, 6, 7, 8], 27⟩,
  ⟨4434227646999, 3, [3, 4, 6, 8], 23⟩, ⟨4434227647015, 3, [0, 3, 8, 9], 17⟩, ⟨4434252812823, 3, [3, 4, 6, 8], 27⟩, ⟨4436299895303, 3, [0, 4, 7], 28⟩, ⟨4436308021767, 3, [0, 3, 4], 23⟩, ⟨4435242668583, 2, [0, 4, 6, 7, 8], 26⟩,
  ⟨4436333187623, 3, [0, 4, 7], 28⟩, ⟨4435293000231, 3, [0, 4, 6, 7], 30⟩, ⟨4437373899303, 3, [3, 5, 6, 7], 35⟩, ⟨4437382021671, 2, [1, 3, 5, 7, 8], 25⟩, ⟨4437398536743, 3, [3, 6, 7, 8], 31⟩, ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩,
  ⟨4439520858663, 3, [0, 6, 7], 26⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4445963309607, 3, [1, 3, 6, 7], 26⟩, ⟨4451340407319, 3, [3, 6, 7, 8], 23⟩, ⟨4450266665511, 2, [0, 3, 7, 8, 9], 22⟩, ⟨4450266923543, 3, [2, 5, 7, 8], 25⟩,
  ⟨4450266923559, 3, [1, 5, 7, 8], 25⟩, ⟨4450333770279, 2, [1, 3, 6, 7, 8], 23⟩, ⟨4452405760551, 3, [0, 3, 6, 7], 37⟩, ⟨4454561628711, 3, [1, 3, 7, 8], 29⟩, ⟨4458856596007, 3, [0, 3, 7, 8], 28⟩, ⟨4433153905207, 3, [3, 4, 6, 8], 33⟩,
  ⟨4436300153383, 3, [0, 3, 4, 5], 30⟩, ⟨4442842747431, 3, [1, 3, 6, 8], 27⟩, ⟨4450803536439, 3, [4, 5, 7, 8], 31⟩, ⟨4450267189799, 3, [1, 3, 7, 8], 25⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound681 : checkSeedIndex localPlan681 localIndex681 = true :=
  index_of_summary_map localPlan681 (by decide +kernel)

private def localTags681 : Array Nat :=
  #[
  3160818821779622307883271846162057882137266168646664196, 104790417148013839985379596818341265534899599740506472482, 398448893330624497919305359909472925208410250166288188487, 395479699206261645483628097626118879203312350178423476228,
  3543948553069548485158315963886691538947694500942120006, 3448164750865633680121543258231994420999300579752415255, 3735513418747962489246745536482261420739020223588601908, 3161456128641564073779759527391539284293941734865961000,
  2496372039931545125118347969064887947848254079314952226, 392708034425967045641471641996232150149798725719389372447, 399316896691054982723075369125280879781904843434937225244, 397401300558255686491169383665601014858094060275510939707,
  3256601254607680139049144342970456133198457732123852831, 2298771172111835677288487610438439236655638452753858596, 3927078284404075429324747538668223777602414632341471257, 393857414942439857237404609272353165555851159743263870989,
  397209757707183004851635095179230747443214460688346841114, 1245160026676708135505925480240984198172709167758708752, 392324862311196541485843745764445320057824701314856321042, 394336283260750487432007825301796980300333860010027782207,
  394336283260215253234842895780711670008619397911192145939, 3065036388862362857052744228575797233141671297174933522, 2969248200860084713722923627742548436510007732985790497, 396251867610592836690101471427998854491953566255008514080,
  3256601254607680139049144342970379946981235082939142152, 3160818821779622329390089640808575967675064333720354852, 1825839472805326061385325621395917107328200407551049762, 394623683172624561384542637877113333147970843986213011480,
  392612187777652574607753704183559395626277692028935737365, 327375729016819275109717337575448
]

private theorem localCoverage681 :
    indexedCliqueCoverage localPlan681 localIndex681 4434160538119 35184097129015 localTags681 = true := by decide +kernel

theorem localCovered681 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160538119 x) (upper : packedSubset x 35184097129015)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan681 localIndex681 localIndexSound681
    localCoverage681 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows681 kept (equal rfl ▸ correct) noClique absent

private def localKeys682 : List Nat := []

private def localRows682 : List SemanticReceipt := []

private theorem alignedRows682 :
    localRows682.map SemanticReceipt.core = localKeys682.map (fun c => c % 2^36) := by rfl

private def localPlan682 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch4[35]'(by decide),
  batch7[0]'(by decide), batch8[7]'(by decide), batch9[15]'(by decide), batch9[25]'(by decide), batch9[54]'(by decide), batch9[56]'(by decide),
  batch10[10]'(by decide), batch11[51]'(by decide), batch12[24]'(by decide), batch13[17]'(by decide), batch13[21]'(by decide), batch13[62]'(by decide),
  batch14[50]'(by decide), batch15[23]'(by decide), batch16[52]'(by decide), batch17[10]'(by decide), batch17[51]'(by decide), batch31[61]'(by decide),
  batch32[19]'(by decide), batch32[20]'(by decide), batch34[0]'(by decide), batch36[38]'(by decide), batch49[34]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys682.contains
  exactCore := true

private def localIndex682 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433648833055, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433615540751, 3, [4, 7, 8, 9], 24⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4433086796303, 3, [3, 4, 8, 9], 29⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩,
  ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433095447047, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433103573519, 3, [3, 4, 6, 8], 29⟩, ⟨4434177315351, 3, [3, 4, 6, 8], 35⟩, ⟨4433153905167, 3, [3, 4, 6, 8], 29⟩, ⟨4437382021671, 2, [1, 3, 5, 7, 8], 25⟩, ⟨4434177315343, 3, [3, 4, 6, 8], 35⟩
]

private theorem localIndexSound682 : checkSeedIndex localPlan682 localIndex682 = true :=
  index_of_summary_map localPlan682 (by decide +kernel)

private def localTags682 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 3160818821779622329156435806800697843278069473118650404, 1825838010879959258983044631438216208938823654914129954, 394144714010522547332921495624679252057257639125007794200,
  394240496443014708016013362742963668920007573328788066321, 2394559359065967566777465789126979390823014441554087955, 393665803307928509950249834516897791822380169057647132698, 393953149144866433733426985281573155107609966419134517274,
  3256601254607680139049144342970379948131640969365426190, 3160818821779622329057782166488536118335989965553926180, 393378448702092255358977208739651496243774789184991264802, 3448164658739854662753715032651046163324459491512877061,
  3256601254607680139049468945691947272147419390988521482, 2298771171375903939698228798519641993244753486284193828, 393761585740778859679251605967155402159492048540399173657, 394048906731698338546677329113472338794566598147843428366,
  4996339372391067409726774775824
]

private theorem localCoverage682 :
    indexedCliqueCoverage localPlan682 localIndex682 4434160538127 35184097129023 localTags682 = true := by decide +kernel

theorem localCovered682 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160538127 x) (upper : packedSubset x 35184097129023)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan682 localIndex682 localIndexSound682
    localCoverage682 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows682 kept (equal rfl ▸ correct) noClique absent

private def localKeys683 : List Nat := [4434160538407]

private def localRows683 : List SemanticReceipt := [(ofCompact SevenBitmap.row591 SevenBitmap.bank591 SevenBitmap.checked591)]

private theorem alignedRows683 :
    localRows683.map SemanticReceipt.core = localKeys683.map (fun c => c % 2^36) := by rfl

private def localPlan683 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch2[22]'(by decide), batch8[46]'(by decide), batch8[47]'(by decide), batch8[49]'(by decide),
  batch8[50]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[25]'(by decide), batch9[26]'(by decide),
  batch9[27]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch12[5]'(by decide), batch12[6]'(by decide), batch13[14]'(by decide),
  batch13[62]'(by decide), batch14[0]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch15[21]'(by decide),
  batch15[23]'(by decide), batch17[2]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide), batch17[51]'(by decide), batch18[15]'(by decide),
  batch18[24]'(by decide), batch18[26]'(by decide), batch18[54]'(by decide), batch30[34]'(by decide), batch31[40]'(by decide), batch32[36]'(by decide),
  batch32[37]'(by decide), batch32[38]'(by decide), batch32[58]'(by decide), batch33[48]'(by decide), batch34[0]'(by decide), batch35[21]'(by decide),
  batch35[30]'(by decide), batch36[29]'(by decide), batch36[51]'(by decide), batch39[22]'(by decide), batch40[16]'(by decide), batch40[22]'(by decide),
  batch42[37]'(by decide), batch42[52]'(by decide), batch43[26]'(by decide), batch43[55]'(by decide), batch50[11]'(by decide), batch50[36]'(by decide),
  batch50[37]'(by decide), batch50[59]'(by decide), batch51[24]'(by decide), batch51[27]'(by decide), batch52[31]'(by decide), batch53[20]'(by decide),
  batch53[49]'(by decide), batch53[54]'(by decide), batch55[52]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys683.contains
  exactCore := true

private def localIndex683 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4434152149783, 3, [3, 4, 8, 9], 28⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434152673831, 3, [3, 5, 7, 9], 23⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4436299629335, 3, [2, 3, 7, 8], 33⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩,
  ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501351, 3, [3, 7, 8, 9], 21⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩,
  ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4709030052647, 3, [3, 4, 7, 9], 18⟩,
  ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨22025264448295, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4434160542503, 3, [0, 3, 4, 8], 33⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩, ⟨4434185703975, 3, [1, 3, 8, 9], 27⟩, ⟨4433112486439, 3, [3, 5, 7, 8], 33⟩, ⟨4433146040871, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433153905167, 3, [3, 4, 6, 8], 29⟩, ⟨4436333187623, 3, [0, 4, 7], 28⟩,
  ⟨4435292996391, 2, [1, 3, 4, 5, 6], 26⟩, ⟨4437373899303, 3, [3, 5, 6, 7], 35⟩, ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩, ⟨4442750468903, 3, [3, 4, 7, 9], 23⟩, ⟨4445963309607, 3, [1, 3, 6, 7], 26⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩,
  ⟨4450266661671, 2, [0, 3, 7, 8, 9], 22⟩, ⟨4450325381927, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4454561628711, 3, [1, 3, 7, 8], 29⟩, ⟨4458856596007, 3, [0, 3, 7, 8], 28⟩, ⟨4434219258679, 3, [3, 4, 6, 8], 31⟩, ⟨4434227647255, 3, [3, 4, 6, 8], 35⟩,
  ⟨4434227647271, 3, [0, 3, 8, 9], 21⟩, ⟨4434252813095, 3, [3, 5, 6, 8], 31⟩, ⟨4436300153383, 3, [0, 3, 4, 5], 30⟩, ⟨4435234280199, 3, [3, 4, 7], 30⟩, ⟨4441743835943, 3, [3, 4, 6, 7], 27⟩, ⟨4450267185959, 3, [1, 3, 7, 8], 25⟩,
  ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound683 : checkSeedIndex localPlan683 localIndex683 = true :=
  index_of_summary_map localPlan683 (by decide +kernel)

private def localTags683 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395383918234957527429980700936921984879336178983286997025, 398071792294947886688111950260124605812251073440859489350, 3448164658741254945805799745132851654819311059747475457,
  3160818821781026674588567309204616199575191366605864997, 3256601346532751790188053480813018607263611962473578530, 396347714350161950930063838414055875879171454587849998372, 395862807014738487979417595678971674899782174130210537498,
  3160818821779622307883271851132028168127083735261319169, 393186923297359474591487149006246291516303416758355886114, 3256601254607680139049144342970379946981235082668609569, 393091108710982479021445218884342750483687522311491289124,
  3448164658739854662753715032651046163324459491512881158, 392899542383802421199545740570441209763603205039050461188, 3256601254607680139049144342970379946981235082668605444, 392995326278154422551346506508993117951058663043200385060,
  3448164658739854662753715032651046163324459491512881157, 392803759950974364729509334885881789635524150641020702723, 3448164658739854662753715032651046163324459491512877061, 392803759950974364729509334885881789617076280667404242947,
  63
]

private theorem localCoverage683 :
    indexedCliqueCoverage localPlan683 localIndex683 4434160538375 35184097129279 localTags683 = true := by decide +kernel

theorem localCovered683 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160538375 x) (upper : packedSubset x 35184097129279)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan683 localIndex683 localIndexSound683
    localCoverage683 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows683 kept (equal rfl ▸ correct) noClique absent

private def localKeys684 : List Nat := []

private def localRows684 : List SemanticReceipt := []

private theorem alignedRows684 :
    localRows684.map SemanticReceipt.core = localKeys684.map (fun c => c % 2^36) := by rfl

private def localPlan684 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch3[55]'(by decide), batch3[61]'(by decide), batch4[15]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide), batch7[2]'(by decide), batch8[47]'(by decide), batch8[50]'(by decide),
  batch9[13]'(by decide), batch9[26]'(by decide), batch9[27]'(by decide), batch9[45]'(by decide), batch9[55]'(by decide), batch10[52]'(by decide),
  batch10[55]'(by decide), batch11[51]'(by decide), batch11[57]'(by decide), batch12[25]'(by decide), batch13[12]'(by decide), batch13[14]'(by decide),
  batch13[17]'(by decide), batch13[63]'(by decide), batch14[24]'(by decide), batch14[51]'(by decide), batch14[53]'(by decide), batch15[21]'(by decide),
  batch15[59]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide), batch27[51]'(by decide), batch28[0]'(by decide), batch28[3]'(by decide),
  batch29[5]'(by decide), batch31[36]'(by decide), batch32[29]'(by decide), batch32[35]'(by decide), batch32[37]'(by decide), batch32[58]'(by decide),
  batch33[38]'(by decide), batch33[48]'(by decide), batch34[0]'(by decide), batch34[43]'(by decide), batch36[14]'(by decide), batch36[29]'(by decide),
  batch36[51]'(by decide), batch38[50]'(by decide), batch40[16]'(by decide), batch41[30]'(by decide), batch41[50]'(by decide), batch44[7]'(by decide),
  batch47[1]'(by decide), batch47[2]'(by decide), batch49[42]'(by decide), batch50[35]'(by decide), batch50[36]'(by decide), batch50[54]'(by decide),
  batch51[63]'(by decide), batch52[29]'(by decide), batch53[49]'(by decide), batch56[46]'(by decide), batch56[54]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys684.contains
  exactCore := true

private def localIndex684 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4434152149783, 3, [3, 4, 8, 9], 28⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673831, 3, [3, 5, 7, 9], 23⟩, ⟨4434160534183, 3, [0, 3, 8, 9], 21⟩, ⟨4434160538135, 3, [3, 4, 8, 9], 24⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩, ⟨4436308017687, 3, [1, 6, 7, 8], 28⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩,
  ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4433715942039, 3, [3, 4, 5, 6, 8], 39⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152157847, 3, [0, 3, 4, 8], 33⟩,
  ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434185700007, 3, [3, 5, 8, 9], 31⟩, ⟨4434185704087, 3, [3, 5, 6, 8], 27⟩, ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩, ⟨4433112486439, 3, [3, 5, 7, 8], 33⟩,
  ⟨4434219254439, 3, [1, 3, 8, 9], 25⟩, ⟨4433146040871, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433153905167, 3, [3, 4, 6, 8], 29⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4438447112871, 3, [3, 7, 8, 9], 31⟩, ⟨4437373899303, 3, [3, 5, 6, 7], 35⟩,
  ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩, ⟨4442742080167, 3, [3, 7, 8, 9], 31⟩, ⟨4445963309607, 3, [1, 3, 6, 7], 26⟩, ⟨4450803536535, 2, [3, 4, 5, 7, 8], 23⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4709030052519, 3, [3, 7, 8, 9], 24⟩,
  ⟨4433690776207, 3, [3, 4, 6, 8], 35⟩, ⟨4433690776247, 3, [3, 4, 6, 8], 31⟩, ⟨4434185704119, 3, [3, 5, 6, 8], 39⟩, ⟨4434227647127, 3, [3, 4, 6, 8], 27⟩, ⟨4434227647255, 3, [3, 4, 6, 8], 35⟩, ⟨4434252808871, 3, [3, 5, 6, 8], 31⟩,
  ⟨4438514221735, 3, [3, 6, 7, 8], 31⟩, ⟨4442809189031, 3, [3, 6, 7, 8], 31⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩, ⟨4441668862503, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound684 : checkSeedIndex localPlan684 localIndex684 = true :=
  index_of_summary_map localPlan684 (by decide +kernel)

private def localTags684 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 397586864498212623493860459172624548156748643218273402912, 3065036480765138186970234580726613653664903862582644744, 3065036388863765522455245059102796895261572719723020321,
  397497072851382315653315769643973774101441798701228097569, 394234530502567089291424133600430108943534232995119566899, 1245160026699011602978969079501354186661043045081419784, 392324876926212914794872927801293647220654897874181750802,
  396060339283122988898915238494381142548169790934019608633, 3065036388862362857052744223633632371297492858299420686, 393474307133830585712624381863664380936751488592035053601, 2969248110027757063383897408405693854016615829589266451,
  393761632508474451873036055650325011345537380151852072992, 3065036388862362857052744223633632371286515304142409732, 392707990672575372408731226672471353622909589533732503585, 3065036388862362857052744223633632370134438220170203147,
  392707990672575372408731226672471353493782381017765642273, 2298771080231360412176133651123203738453581327356858379, 398838037141462866202657586431732808151842154563830939673, 3160818821781024613080561605238695690321923910504419336,
  3160818821779622329286247348188966286136978015747571746, 397209753322165168913920166836728463765725242156845891618, 394234531964113328453011672347429218549175105916473380929, 484949719039265079690357545687710448962515371519643716,
  393851406617350617076834546843642531647629530519036887053, 7476927009523810256641607753795478576066617084295319552, 3256601254607680139049144342970379946981235082668605444, 392612203854238874155277646105163095178897693824193200164,
  3448164658739854662753715032651046163324459491512881154, 392516411191077758927508855985627605761670935037417558017, 3448164658739854662753715032651046163324459491512877061, 392516411191077758927508855985627605060694660236454137857,
  78
]

private theorem localCoverage684 :
    indexedCliqueCoverage localPlan684 localIndex684 4434160538247 35184097129407 localTags684 = true := by decide +kernel

theorem localCovered684 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160538247 x) (upper : packedSubset x 35184097129407)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan684 localIndex684 localIndexSound684
    localCoverage684 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows684 kept (equal rfl ▸ correct) noClique absent

private def localKeys685 : List Nat := []

private def localRows685 : List SemanticReceipt := []

private theorem alignedRows685 :
    localRows685.map SemanticReceipt.core = localKeys685.map (fun c => c % 2^36) := by rfl

private def localPlan685 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch2[51]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[60]'(by decide),
  batch8[46]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[20]'(by decide),
  batch9[25]'(by decide), batch9[26]'(by decide), batch9[43]'(by decide), batch9[54]'(by decide), batch9[56]'(by decide), batch10[0]'(by decide),
  batch10[1]'(by decide), batch10[36]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide), batch12[24]'(by decide),
  batch13[14]'(by decide), batch13[17]'(by decide), batch13[62]'(by decide), batch13[63]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide),
  batch14[54]'(by decide), batch15[21]'(by decide), batch15[23]'(by decide), batch15[24]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide),
  batch17[2]'(by decide), batch17[10]'(by decide), batch17[51]'(by decide), batch25[26]'(by decide), batch31[39]'(by decide), batch32[34]'(by decide),
  batch32[58]'(by decide), batch33[48]'(by decide), batch34[0]'(by decide), batch36[29]'(by decide), batch36[46]'(by decide), batch40[11]'(by decide),
  batch40[22]'(by decide), batch47[3]'(by decide), batch50[52]'(by decide), batch56[48]'(by decide), batch56[54]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys685.contains
  exactCore := true

private def localIndex685 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669799, 3, [3, 4, 5, 9], 25⟩,
  ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433086796303, 3, [3, 4, 8, 9], 29⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩,
  ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055887, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433112486439, 3, [3, 5, 7, 8], 33⟩, ⟨4433146040871, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433153905167, 3, [3, 4, 6, 8], 29⟩, ⟨4437373899303, 3, [3, 5, 6, 7], 35⟩, ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4445963305575, 3, [3, 7, 8], 26⟩,
  ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4433690776151, 3, [3, 4, 6, 8], 35⟩, ⟨4434252808807, 3, [3, 5, 6, 8], 31⟩, ⟨4437440479847, 3, [3, 6, 7, 8], 31⟩, ⟨4441668862503, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound685 : checkSeedIndex localPlan685 localIndex685 = true :=
  index_of_summary_map localPlan685 (by decide +kernel)

private def localTags685 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 395677180321175899342954539224309153203603418523115782176, 2496322347915537784230461679946723499239281387383160865, 392420646205503934222575333454699432523295249989327912991,
  3256601254607680139049144342970455469113419180251418659, 392995326278243627914132774814105725762502743699340591140, 3448164658739854662753715032651046163324459491512877061, 392612193623928116142863213298844048983664810215820234754,
  392510473019092964325770993194886011111963133787126235149, 389114671862345141166473707674095302023209922213318656, 3448164658739854662753715032651046163324459491512877061, 393857353558367548659488657084112408156449425306721587215,
  393659844674742380969539753465248742999677188128763936781, 484901489284515904198137127132233968540087675577896961, 392510473019092964325770993194886011111963133787126235149, 6040191978805309966080511449346352324144629853328642048,
  3065036388862362857052744223633632370145961114645823491, 3166809607667261369414123619157063306954671220181827617, 394336319798111615501884503192035033439413099375507013666, 393659844674743775467786405372703075327247331444706443290,
  3160818821779622307883271851111476336954285179799801857, 393282679423224962361526796177563690857634351264043368482, 3256601254607680139049144342970379946981235082668609543, 392707987748568575782701024818953380920875599067133116452,
  3448164658739854662753715032651046163324459491512881155, 392612193623928116142863213298844049020557172463332495362, 3256601254607680139049144342970379946981235082668605444, 393186891143877439088154760678135979867686382174369873956,
  3160818821779622307883271846162057882137265992557727752, 393474223827746650304079987044951186213115773421562888226, 330981117956
]

private theorem localCoverage685 :
    indexedCliqueCoverage localPlan685 localIndex685 4434160538183 35184097129343 localTags685 = true := by decide +kernel

theorem localCovered685 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160538183 x) (upper : packedSubset x 35184097129343)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan685 localIndex685 localIndexSound685
    localCoverage685 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows685 kept (equal rfl ▸ correct) noClique absent

private def localKeys686 : List Nat := []

private def localRows686 : List SemanticReceipt := []

private theorem alignedRows686 :
    localRows686.map SemanticReceipt.core = localKeys686.map (fun c => c % 2^36) := by rfl

private def localPlan686 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[51]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide),
  batch4[15]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch7[2]'(by decide), batch8[48]'(by decide), batch9[10]'(by decide),
  batch9[20]'(by decide), batch9[26]'(by decide), batch9[43]'(by decide), batch10[0]'(by decide), batch10[36]'(by decide), batch10[52]'(by decide),
  batch10[53]'(by decide), batch12[4]'(by decide), batch13[12]'(by decide), batch13[17]'(by decide), batch13[63]'(by decide), batch14[24]'(by decide),
  batch14[51]'(by decide), batch14[53]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide), batch25[26]'(by decide), batch32[58]'(by decide),
  batch33[48]'(by decide), batch34[0]'(by decide), batch36[29]'(by decide), batch36[46]'(by decide), batch40[22]'(by decide), batch47[1]'(by decide),
  batch47[2]'(by decide), batch47[3]'(by decide), batch50[52]'(by decide), batch51[63]'(by decide), batch56[46]'(by decide), batch56[54]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys686.contains
  exactCore := true

private def localIndex686 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩,
  ⟨4434152669799, 3, [3, 4, 5, 9], 25⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4433112486439, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433146040871, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433153905167, 3, [3, 4, 6, 8], 29⟩, ⟨4437373899303, 3, [3, 5, 6, 7], 35⟩, ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4433690776207, 3, [3, 4, 6, 8], 35⟩,
  ⟨4433690776247, 3, [3, 4, 6, 8], 31⟩, ⟨4433690776151, 3, [3, 4, 6, 8], 35⟩, ⟨4434252808807, 3, [3, 5, 6, 8], 31⟩, ⟨4438514221735, 3, [3, 6, 7, 8], 31⟩, ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩, ⟨4441668862503, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound686 : checkSeedIndex localPlan686 localIndex686 = true :=
  index_of_summary_map localPlan686 (by decide +kernel)

private def localTags686 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 395485628609212929023171356852110545442157195552798867488, 396635020634809023228590990274795945658396935938979790881, 3448164750085092646943782941211847573084951376960294937,
  3065036388862362857053068905626883834228544607214899220, 394336296414465922311715168314343407673671457546466099233, 3160818821779622307883271846162057882137265992822165521, 394144703780278706890071942248592247606964740048258596898,
  3256601254607680139049144342970379946981235082937372683, 393378463316885630403790375405560185368386259974963658788, 3160818821779622307883271846162057882137265992552943626, 393474222365709791004946046302502958178414359755635294242,
  3256601254607680139049144342970379946981235082936848387, 392612205315740511486133833637142875055936770117178818596, 304947597314
]

private theorem localCoverage686 :
    indexedCliqueCoverage localPlan686 localIndex686 4434160538311 35184097129471 localTags686 = true := by decide +kernel

theorem localCovered686 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160538311 x) (upper : packedSubset x 35184097129471)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan686 localIndex686 localIndexSound686
    localCoverage686 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows686 kept (equal rfl ▸ correct) noClique absent

private def localKeys687 : List Nat := []

private def localRows687 : List SemanticReceipt := []

private theorem alignedRows687 :
    localRows687.map SemanticReceipt.core = localKeys687.map (fun c => c % 2^36) := by rfl

private def localPlan687 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide),
  batch1[62]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[15]'(by decide), batch2[22]'(by decide), batch3[58]'(by decide),
  batch4[12]'(by decide), batch6[26]'(by decide), batch9[52]'(by decide), batch9[53]'(by decide), batch10[46]'(by decide), batch11[34]'(by decide),
  batch13[16]'(by decide), batch13[21]'(by decide), batch13[29]'(by decide), batch14[0]'(by decide), batch14[51]'(by decide), batch15[24]'(by decide),
  batch17[0]'(by decide), batch17[13]'(by decide), batch18[24]'(by decide), batch24[14]'(by decide), batch26[25]'(by decide), batch29[27]'(by decide),
  batch30[30]'(by decide), batch30[32]'(by decide), batch30[37]'(by decide), batch30[38]'(by decide), batch31[8]'(by decide), batch31[22]'(by decide),
  batch32[17]'(by decide), batch32[18]'(by decide), batch33[13]'(by decide), batch33[14]'(by decide), batch33[62]'(by decide), batch33[63]'(by decide),
  batch34[36]'(by decide), batch34[38]'(by decide), batch34[48]'(by decide), batch36[38]'(by decide), batch36[59]'(by decide), batch37[54]'(by decide),
  batch39[24]'(by decide), batch40[22]'(by decide), batch41[55]'(by decide), batch42[39]'(by decide), batch42[47]'(by decide), batch43[1]'(by decide),
  batch43[26]'(by decide), batch43[55]'(by decide), batch44[8]'(by decide), batch44[16]'(by decide), batch47[14]'(by decide), batch50[32]'(by decide),
  batch50[60]'(by decide), batch51[28]'(by decide), batch52[28]'(by decide), batch53[49]'(by decide), batch53[51]'(by decide), batch53[55]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys687.contains
  exactCore := true

private def localIndex687 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩,
  ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩,
  ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4434160536087, 3, [0, 3, 8, 9], 17⟩, ⟨4434160536103, 3, [3, 4, 8, 9], 14⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩,
  ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩, ⟨4438455501351, 3, [3, 7, 8, 9], 21⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩,
  ⟨4450870641175, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4433624451607, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4433648831031, 3, [4, 5, 8, 9], 27⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433086794295, 3, [3, 4, 8, 9], 28⟩, ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩, ⟨4434160544279, 3, [2, 3, 4, 8], 33⟩, ⟨4434160544295, 3, [0, 3, 4, 8], 29⟩, ⟨4433087062567, 3, [0, 4, 5, 8], 41⟩, ⟨4434161060375, 2, [3, 5, 6, 7, 8], 30⟩,
  ⟨4434177313303, 3, [3, 4, 6, 8], 27⟩, ⟨4434177313319, 3, [3, 4, 6, 8], 35⟩, ⟨4434185701911, 3, [2, 3, 8, 9], 27⟩, ⟨4434185701927, 3, [3, 4, 8, 9], 27⟩, ⟨4434227644951, 3, [0, 3, 8, 9], 27⟩, ⟨4434227644967, 3, [3, 4, 8, 9], 17⟩,
  ⟨4435763022375, 3, [4, 7, 8], 30⟩, ⟨4435796314663, 2, [1, 3, 4, 6, 8], 26⟩, ⟨4436299631143, 3, [4, 6, 7], 26⟩, ⟨4437382021671, 2, [1, 3, 5, 7, 8], 25⟩, ⟨4437415313959, 3, [0, 3, 5, 8], 39⟩, ⟨4442205473319, 3, [4, 7, 8], 26⟩,
  ⟨4442750470695, 3, [3, 4, 8, 9], 23⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4451332016679, 3, [3, 4, 7, 9], 24⟩, ⟨4451340405271, 3, [2, 3, 7, 8], 25⟩, ⟨4450266923559, 3, [1, 5, 7, 8], 25⟩, ⟨4450333770279, 2, [1, 3, 6, 7, 8], 23⟩,
  ⟨4454561628711, 3, [1, 3, 7, 8], 29⟩, ⟨4458856596007, 3, [0, 3, 7, 8], 28⟩, ⟨4707956312615, 3, [3, 7, 8, 9], 30⟩, ⟨22025272836647, 3, [0, 3, 8, 9], 17⟩, ⟨4433715939895, 3, [3, 4, 6, 8], 33⟩, ⟨4434227644983, 3, [3, 4, 6, 8], 39⟩,
  ⟨4434252810791, 3, [3, 4, 6, 8], 27⟩, ⟨4436308019719, 3, [0, 4, 7], 30⟩, ⟨4442775636519, 3, [3, 4, 6, 8], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound687 : checkSeedIndex localPlan687 localIndex687 = true :=
  index_of_summary_map localPlan687 (by decide +kernel)

private def localTags687 : Array Nat :=
  #[
  3160818821779622307883271846162057882137266168646664196, 104790452314683364413878086153978409785735012643191914530, 396916397699083779083580984952692060399780083786169582663, 396539279215884966786302165171822154637975304714543632389,
  104886209811197250853908918289291499739898271495306084383, 3166835914785947876061249089979713566430120596459294730, 2496380808651454659007013464081808896958019757542735906, 2975259358075673798041021004713767119028372682374643743,
  3256601254607680139049144342970379948137270507555459132, 3160818821779622329104515056637750405860986461079928868, 1730086269363276223531892482457824264056290715759804450, 2394559359065967566777140795234569337603665037337559059,
  393186893976026083312708071352285026082278530006904668186, 3256601254607680160270385572709368672291108842270429186, 3256601254607680139049468232643320494622480915136774180, 3448164658739854662754038843094615178642121736728215588,
  393953173899295735090630168631672132287849086001050816550, 2298771171955720592569937668857108087385148549129764890, 3927078284404075429324747538668223777602414632341471257, 392612212623560911295738711319452424555852328233828683790,
  393953147683431698638068060655739982595201300038867157018, 3065036388862362857052744223633632371294959656523075587, 2969248202131226169176491176489514486517758146237300769, 395868825569445753240008903583399006901313817148259368992,
  392324860849694904154940827560760487341541681658923782156, 393372501760830026808597563397658135180934999603997446195, 1404366736448214253041578816306515489853440
]

private theorem localCoverage687 :
    indexedCliqueCoverage localPlan687 localIndex687 4434160536071 35184097126967 localTags687 = true := by decide +kernel

theorem localCovered687 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160536071 x) (upper : packedSubset x 35184097126967)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan687 localIndex687 localIndexSound687
    localCoverage687 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows687 kept (equal rfl ▸ correct) noClique absent

private def localKeys688 : List Nat := []

private def localRows688 : List SemanticReceipt := []

private theorem alignedRows688 :
    localRows688.map SemanticReceipt.core = localKeys688.map (fun c => c % 2^36) := by rfl

private def localPlan688 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide),
  batch1[53]'(by decide), batch6[26]'(by decide), batch8[7]'(by decide), batch9[51]'(by decide), batch9[56]'(by decide), batch11[34]'(by decide),
  batch12[24]'(by decide), batch13[15]'(by decide), batch14[50]'(by decide), batch15[2]'(by decide), batch15[23]'(by decide), batch16[44]'(by decide),
  batch16[52]'(by decide), batch17[10]'(by decide), batch17[55]'(by decide), batch17[61]'(by decide), batch32[16]'(by decide), batch33[61]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys688.contains
  exactCore := true

private def localIndex688 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433086794255, 3, [3, 4, 8, 9], 27⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩,
  ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450803534351, 3, [3, 7, 8], 23⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4434177313295, 3, [3, 4, 6, 8], 35⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩
]

private theorem localIndexSound688 : checkSeedIndex localPlan688 localIndex688 = true :=
  index_of_summary_map localPlan688 (by decide +kernel)

private def localTags688 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 3160818821779622329140858757763932573243986155013734436, 1825827780323895431408070285911369915801646034099372066, 393857368173584615382998370080008123690868185843849822232,
  394048931577247092030523018595209464811580653100403003405, 2394559359065967566777465709890354303587935541625950223, 393474235519246821603193427126952045368721311494704136218, 393570019413598811385357052227630358643377407681078366231,
  3256601254607680139049144342970379948129670618758451212, 3160818821779622329062974304885910158816591595603820580, 393282657499919864406104875872418484281700542999496491042, 3448164658739854662753715032651046163324459491512877061,
  3256601254607680139049468708003832915000948666916671497, 2298771171219797702445836624679154138372483381127741476, 393570017952119472757948078527739211209862330803384090649, 393665785769485140993893578764054426931227952679162744843,
  4996338163409903059285433847821
]

private theorem localCoverage688 :
    indexedCliqueCoverage localPlan688 localIndex688 4434160536079 35184097126975 localTags688 = true := by decide +kernel

theorem localCovered688 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160536079 x) (upper : packedSubset x 35184097126975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan688 localIndex688 localIndexSound688
    localCoverage688 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows688 kept (equal rfl ▸ correct) noClique absent

private def localKeys689 : List Nat := []

private def localRows689 : List SemanticReceipt := []

private theorem alignedRows689 :
    localRows689.map SemanticReceipt.core = localKeys689.map (fun c => c % 2^36) := by rfl

private def localPlan689 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch1[53]'(by decide), batch2[22]'(by decide), batch5[36]'(by decide), batch8[49]'(by decide),
  batch8[50]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[47]'(by decide), batch10[1]'(by decide),
  batch10[2]'(by decide), batch11[34]'(by decide), batch12[5]'(by decide), batch13[14]'(by decide), batch13[15]'(by decide), batch14[0]'(by decide),
  batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch15[23]'(by decide), batch16[2]'(by decide), batch16[56]'(by decide),
  batch17[3]'(by decide), batch17[57]'(by decide), batch18[24]'(by decide), batch18[26]'(by decide), batch24[0]'(by decide), batch27[63]'(by decide),
  batch29[27]'(by decide), batch30[34]'(by decide), batch32[18]'(by decide), batch33[11]'(by decide), batch33[12]'(by decide), batch33[61]'(by decide),
  batch34[38]'(by decide), batch35[30]'(by decide), batch40[22]'(by decide), batch41[55]'(by decide), batch42[52]'(by decide), batch43[26]'(by decide),
  batch44[8]'(by decide), batch46[61]'(by decide), batch49[45]'(by decide), batch50[13]'(by decide), batch51[20]'(by decide), batch52[25]'(by decide),
  batch53[49]'(by decide), batch53[54]'(by decide), batch55[28]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys689.contains
  exactCore := true

private def localIndex689 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433623665423, 3, [3, 4, 8, 9], 27⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434160534295, 3, [0, 3, 8, 9], 29⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩,
  ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4438455501351, 3, [3, 7, 8, 9], 21⟩,
  ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩,
  ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4433624189719, 3, [3, 5, 6, 7, 8], 31⟩, ⟨4434152147751, 3, [3, 4, 8, 9], 18⟩,
  ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434160542503, 3, [0, 3, 4, 8], 33⟩, ⟨4434177313319, 3, [3, 4, 6, 8], 35⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4434194088727, 3, [3, 5, 6, 8], 35⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩,
  ⟨4435796314663, 2, [1, 3, 4, 6, 8], 26⟩, ⟨4435292996391, 2, [1, 3, 4, 5, 6], 26⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4451332016679, 3, [3, 4, 7, 9], 24⟩, ⟨4450325381927, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4454561628711, 3, [1, 3, 7, 8], 29⟩,
  ⟨4707956312615, 3, [3, 7, 8, 9], 30⟩, ⟨4433690774327, 3, [3, 4, 6, 8], 31⟩, ⟨4434185702183, 3, [3, 5, 6, 8], 27⟩, ⟨4434219256615, 3, [3, 4, 8, 9], 21⟩, ⟨4436299631367, 3, [3, 6, 7], 28⟩, ⟨4442742082343, 3, [3, 4, 6, 7], 29⟩,
  ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4433179069223, 3, [3, 4, 5, 6, 8], 39⟩
]

private theorem localIndexSound689 : checkSeedIndex localPlan689 localIndex689 = true :=
  index_of_summary_map localPlan689 (by decide +kernel)

private def localTags689 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 396922392870478473277837076438824960495245551321930137633, 394910955843960518100097786449318515522710853514923610114, 3639730985919905678927973802494241302304177882944114736,
  3735513418747962489246745541452231189042857703967952941, 395773024046085679579080562729110918738770569672602488849, 2490341791983227017628437837893593715833319847494684722, 2975215512335216477934422204331306654633128953332629535,
  393474266210714301955502343121277148131626609744042590240, 3160818821779622307883271846162057882137283589302652956, 395198291541620730818330353206192079205641369165267992610, 3065036388862362857052744223633632370134420636574289928,
  393378483778399162625016565670706875736824875503361064993, 3160818821779622307883271846162057882137283585007620097, 392420641912277366464200657401237182825419049159713095714, 3160818821779622307883271846162057882137265992821444615,
  392420641912277366464195465025146858706066774232362385442, 270851706887
]

private theorem localCoverage689 :
    indexedCliqueCoverage localPlan689 localIndex689 4434160536327 35184097127231 localTags689 = true := by decide +kernel

theorem localCovered689 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160536327 x) (upper : packedSubset x 35184097127231)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan689 localIndex689 localIndexSound689
    localCoverage689 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows689 kept (equal rfl ▸ correct) noClique absent

private def localKeys690 : List Nat := []

private def localRows690 : List SemanticReceipt := []

private theorem alignedRows690 :
    localRows690.map SemanticReceipt.core = localKeys690.map (fun c => c % 2^36) := by rfl

private def localPlan690 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide),
  batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[62]'(by decide), batch3[55]'(by decide),
  batch5[47]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[63]'(by decide), batch8[50]'(by decide),
  batch9[13]'(by decide), batch9[47]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[34]'(by decide), batch13[12]'(by decide),
  batch13[14]'(by decide), batch13[15]'(by decide), batch13[16]'(by decide), batch13[63]'(by decide), batch14[21]'(by decide), batch14[51]'(by decide),
  batch14[53]'(by decide), batch15[59]'(by decide), batch16[55]'(by decide), batch17[3]'(by decide), batch22[63]'(by decide), batch25[22]'(by decide),
  batch28[0]'(by decide), batch28[36]'(by decide), batch29[15]'(by decide), batch29[27]'(by decide), batch30[31]'(by decide), batch30[33]'(by decide),
  batch31[22]'(by decide), batch31[36]'(by decide), batch33[12]'(by decide), batch33[61]'(by decide), batch33[62]'(by decide), batch34[43]'(by decide),
  batch40[22]'(by decide), batch41[26]'(by decide), batch41[50]'(by decide), batch46[58]'(by decide), batch49[48]'(by decide), batch49[56]'(by decide),
  batch50[33]'(by decide), batch51[45]'(by decide), batch52[24]'(by decide), batch55[27]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys690.contains
  exactCore := true

private def localIndex690 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434160534295, 3, [0, 3, 8, 9], 29⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩,
  ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4433623665335, 3, [3, 4, 8, 9], 28⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152147623, 3, [3, 4, 8, 9], 28⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434160536215, 3, [0, 3, 8, 9], 21⟩, ⟨4434160542359, 3, [3, 4, 6, 8], 33⟩,
  ⟨4434161060375, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434194088727, 3, [3, 5, 6, 8], 35⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4434227644951, 3, [0, 3, 8, 9], 27⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩,
  ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4450803534487, 2, [3, 5, 6, 7, 8], 23⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4433690774199, 3, [3, 4, 6, 8], 31⟩, ⟨4434185702055, 3, [3, 5, 6, 8], 39⟩, ⟨4434194090647, 3, [3, 5, 6, 8], 27⟩,
  ⟨4434219256487, 3, [3, 4, 6, 8], 27⟩, ⟨4437977352871, 3, [3, 6, 7, 8], 31⟩, ⟨4442742082215, 3, [3, 4, 7, 8], 33⟩, ⟨4434252810903, 3, [3, 5, 6, 8], 31⟩
]

private theorem localIndexSound690 : checkSeedIndex localPlan690 localIndex690 = true :=
  index_of_summary_map localPlan690 (by decide +kernel)

private def localTags690 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 395862807014737096224822466402760832675860072893255843872, 395773015368599513469885761865713070073154865658250530825, 3448164658739854662753715032651046163324459491512877061,
  3256601254607680160296347690835805368392276346254393381, 397784392382270607833447868957045723204108297803735629860, 3065036388862362857052744223633632371297492866890862607, 393570048644367487359039810554787210351569655360982745121,
  2969248110027757063383897408405693854016615812409528359, 393857406172292682315934788231342192619067894507392532512, 3065036388862362857052744223633632371286515304141950981, 392803773105269624407545293569379750284246501856102187041,
  3065036388862362857052744223633632370134438220170203140, 392803773105269624407545293569379750136672549266425774113, 2298771080231360412176133651123203738453581327356858372, 31230664892400969871651642143391989923344189111716675609,
  484943873032714394928448097440038296221406143002382383, 394138749531262971237776736911233214619558044104446312461, 392324872541708002802164173190239224538588502100015124480, 478910704267997320039474031630130783167555917959794720,
  392414692047788846272123596505689116787986962591989760013, 1251141952075466485350290972921030823268412620695605256, 393091094005111475275090819037487314770520854660690149394, 1245160025851570014219992578417343281334870611328765959,
  392324846234678530845911645523912160178711485099598348306, 114088517560472716864487850505358305079957630226439
]

private theorem localCoverage690 :
    indexedCliqueCoverage localPlan690 localIndex690 4434160536199 35184097127359 localTags690 = true := by decide +kernel

theorem localCovered690 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160536199 x) (upper : packedSubset x 35184097127359)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan690 localIndex690 localIndexSound690
    localCoverage690 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows690 kept (equal rfl ▸ correct) noClique absent

private def localKeys691 : List Nat := []

private def localRows691 : List SemanticReceipt := []

private theorem alignedRows691 :
    localRows691.map SemanticReceipt.core = localKeys691.map (fun c => c % 2^36) := by rfl

private def localPlan691 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide),
  batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[42]'(by decide), batch2[43]'(by decide),
  batch2[44]'(by decide), batch2[47]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch5[35]'(by decide),
  batch5[59]'(by decide), batch5[60]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide),
  batch9[42]'(by decide), batch9[43]'(by decide), batch9[56]'(by decide), batch10[0]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide),
  batch12[4]'(by decide), batch12[5]'(by decide), batch12[24]'(by decide), batch13[12]'(by decide), batch13[14]'(by decide), batch13[15]'(by decide),
  batch13[16]'(by decide), batch13[63]'(by decide), batch14[21]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[53]'(by decide),
  batch14[54]'(by decide), batch15[23]'(by decide), batch15[24]'(by decide), batch15[60]'(by decide), batch16[1]'(by decide), batch17[1]'(by decide),
  batch17[57]'(by decide), batch17[61]'(by decide), batch23[63]'(by decide), batch25[21]'(by decide), batch26[26]'(by decide), batch29[27]'(by decide),
  batch33[37]'(by decide), batch33[61]'(by decide), batch40[11]'(by decide), batch40[22]'(by decide), batch46[56]'(by decide), batch49[44]'(by decide),
  batch50[12]'(by decide), batch52[23]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys691.contains
  exactCore := true

private def localIndex691 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276639, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276655, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615276663, 3, [3, 4, 8, 9], 24⟩, ⟨4433615276879, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433623665231, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434160534103, 3, [0, 3, 8, 9], 36⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩,
  ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450795145807, 3, [3, 4, 7, 8], 33⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩,
  ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4433624189527, 3, [3, 5, 7, 8], 39⟩, ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩, ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434219254359, 3, [3, 4, 5, 6], 27⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4445963305575, 3, [3, 7, 8], 26⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4433690774135, 3, [3, 4, 6, 8], 39⟩, ⟨4433111960167, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434219256423, 3, [3, 4, 6, 8], 31⟩, ⟨4441668340327, 3, [3, 4, 7, 8], 31⟩
]

private theorem localIndexSound691 : checkSeedIndex localPlan691 localIndex691 = true :=
  index_of_summary_map localPlan691 (by decide +kernel)

private def localTags691 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 3448164658741258348868311762734699854837232680099119135, 484923411965195035760592697584093251239182438593269785, 394617654387783561506013720357217686239438900080128688141,
  393761632508786670472576717384283085304338651780970516480, 3448164658739854662753715032651046163324459491512881166, 393665800385616557709277755345285117585062494141360902156, 3256601254607680139049144342970379946981235082668605444,
  393857346251037761501270030758285769356159314045963403300, 3448164658739854662753715032651046163324459491512881178, 394432049616525305530354036175533601851712453475060748299, 3448164658739854662753715032651046163324459491512877061,
  393665800384590723429989577537333942154424716292891086858, 2969248110027757063383897408405694610333386579583893567, 394713435359087679581079667379006287162134729368117772320, 1245160026297589342115799302587848625222501529570709513,
  392324879849216189456678764208663312653220937186046836754, 397113921198615961857343746948900003509988109740984111149, 3256601254607680139049144342970379946981235082937634831, 393761632508786670132444925096497082900558915675410399268,
  3160818821779622307883271846162057882137265992552943630, 392707997979436854466622352795018977543588868159195840546, 3065036388862362857052744223633632370134420950108016656, 394144714011258479091665492083418595863694467492091133985,
  1819864762097640316148803026286215821672467634108436484, 398167552804048172286807369421868378827439238015467716632, 397401275804697530430616025721697178550565402141696065569, 3160818821779622307883271846162057882137265992822558736,
  395868819632428473388325968149666599330181802780633858082, 2490341791983227017628437842856233910215007857112518685, 397880182122229134829818795180313799453961043609766592543, 2394559359065967566777140790246541129166351580651458611,
  392899578921945472210357065683211327533170012458756014106, 2490341791983227017628437842841726579005755513441161271, 397592807055236157217853302896684476840726366974212309023, 5625290283545150063930637619221
]

private theorem localCoverage691 :
    indexedCliqueCoverage localPlan691 localIndex691 4434160536135 35184097127423 localTags691 = true := by decide +kernel

theorem localCovered691 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160536135 x) (upper : packedSubset x 35184097127423)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan691 localIndex691 localIndexSound691
    localCoverage691 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows691 kept (equal rfl ▸ correct) noClique absent

private def localKeys692 : List Nat := [4434160540199]

private def localRows692 : List SemanticReceipt := [(ofCompact SevenBitmap.row592 SevenBitmap.bank592 SevenBitmap.checked592)]

private theorem alignedRows692 :
    localRows692.map SemanticReceipt.core = localKeys692.map (fun c => c % 2^36) := by rfl

private def localPlan692 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[23]'(by decide), batch0[24]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch0[62]'(by decide),
  batch1[48]'(by decide), batch1[53]'(by decide), batch2[22]'(by decide), batch3[58]'(by decide), batch4[35]'(by decide), batch6[26]'(by decide),
  batch7[1]'(by decide), batch8[7]'(by decide), batch9[26]'(by decide), batch9[51]'(by decide), batch9[55]'(by decide), batch9[56]'(by decide),
  batch10[46]'(by decide), batch11[34]'(by decide), batch12[24]'(by decide), batch13[15]'(by decide), batch13[16]'(by decide), batch13[21]'(by decide),
  batch13[35]'(by decide), batch14[0]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch15[2]'(by decide), batch15[23]'(by decide),
  batch15[24]'(by decide), batch16[52]'(by decide), batch17[0]'(by decide), batch17[10]'(by decide), batch17[13]'(by decide), batch17[51]'(by decide),
  batch17[55]'(by decide), batch18[24]'(by decide), batch18[26]'(by decide), batch18[59]'(by decide), batch29[27]'(by decide), batch30[32]'(by decide),
  batch30[37]'(by decide), batch30[38]'(by decide), batch31[8]'(by decide), batch31[47]'(by decide), batch32[16]'(by decide), batch32[18]'(by decide),
  batch32[20]'(by decide), batch32[38]'(by decide), batch32[39]'(by decide), batch33[61]'(by decide), batch33[63]'(by decide), batch34[22]'(by decide),
  batch34[36]'(by decide), batch34[38]'(by decide), batch35[32]'(by decide), batch36[38]'(by decide), batch36[51]'(by decide), batch37[54]'(by decide),
  batch39[15]'(by decide), batch40[16]'(by decide), batch40[22]'(by decide), batch41[55]'(by decide), batch42[39]'(by decide), batch42[47]'(by decide),
  batch43[1]'(by decide), batch43[26]'(by decide), batch44[8]'(by decide), batch47[14]'(by decide), batch50[32]'(by decide), batch50[60]'(by decide),
  batch51[28]'(by decide), batch52[28]'(by decide), batch52[62]'(by decide), batch53[49]'(by decide), batch53[55]'(by decide), batch55[52]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys692.contains
  exactCore := true

private def localIndex692 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433086794255, 3, [3, 4, 8, 9], 27⟩, ⟨4434160538135, 3, [3, 4, 8, 9], 24⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩,
  ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4438455501351, 3, [3, 7, 8, 9], 21⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩,
  ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450870641175, 2, [4, 5, 6, 7, 8], 22⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨22025264452135, 3, [3, 4, 7, 9], 19⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩,
  ⟨4434160544279, 3, [2, 3, 4, 8], 33⟩, ⟨4434160544295, 3, [0, 3, 4, 8], 29⟩, ⟨4433087062567, 3, [0, 4, 5, 8], 41⟩, ⟨4434168934951, 3, [1, 4, 6, 8], 31⟩, ⟨4434177313295, 3, [3, 4, 6, 8], 35⟩, ⟨4434177313319, 3, [3, 4, 6, 8], 35⟩,
  ⟨4434177315351, 3, [3, 4, 6, 8], 35⟩, ⟨4434185703975, 3, [1, 3, 8, 9], 27⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4434227644967, 3, [3, 4, 8, 9], 17⟩, ⟨4434252812823, 3, [3, 4, 6, 8], 27⟩,
  ⟨4435763022375, 3, [4, 7, 8], 30⟩, ⟨4435796314663, 2, [1, 3, 4, 6, 8], 26⟩, ⟨4435293000231, 3, [0, 4, 6, 7], 30⟩, ⟨4437382021671, 2, [1, 3, 5, 7, 8], 25⟩, ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩, ⟨4442205473319, 3, [4, 7, 8], 26⟩,
  ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4445963309607, 3, [1, 3, 6, 7], 26⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4451332016679, 3, [3, 4, 7, 9], 24⟩, ⟨4451340405271, 3, [2, 3, 7, 8], 25⟩, ⟨4450266923559, 3, [1, 5, 7, 8], 25⟩,
  ⟨4450333770279, 2, [1, 3, 6, 7, 8], 23⟩, ⟨4454561628711, 3, [1, 3, 7, 8], 29⟩, ⟨4707956312615, 3, [3, 7, 8, 9], 30⟩, ⟨4433715939895, 3, [3, 4, 6, 8], 33⟩, ⟨4434227644983, 3, [3, 4, 6, 8], 39⟩, ⟨4434252810791, 3, [3, 4, 6, 8], 27⟩,
  ⟨4436308019719, 3, [0, 4, 7], 30⟩, ⟨4442775636519, 3, [3, 4, 6, 8], 33⟩, ⟨4450803536439, 3, [4, 5, 7, 8], 31⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound692 : checkSeedIndex localPlan692 localIndex692 = true :=
  index_of_summary_map localPlan692 (by decide +kernel)

private def localTags692 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 396054385034086353805512477761300245147169377349242322977, 3161271978097235723284535101601454135908424373869413446, 2975301741957669273521987065905884512519840291430334498,
  104790444916455745270878242383937206481115010417213636640, 3543948553069548465957207093087559764676176929153156167, 2969248202064339246536639810112012097974794633248964646, 3065036480854341848406977427925605374594750562888122400,
  3160818821779622307883271846162133846991870989507891271, 3065036388863754293074828313550669506986289412777967650, 396156099792803465844059412681595695465130988952849874977, 1724076483108322783858450750126641544915464670321770514,
  398454827027538287058222861571692985162913842861180452883, 395198320770895242890866221104772171405107351550170632222, 395198282771852672287390347808966520781748822933803044886, 2394559359067360023672285225770279209755630631786844182,
  394144715472202609702306253614957809425154552121922617370, 394527851048896940901293030874684048400236459046421008389, 2969248110027757063383897408405770095564482701078892563, 2496393961497157732538214663991360989260660253799809056,
  398933759652769783330359727277793294932224735183470854175, 392510473019092964325770993194886011111963133787394412591, 3448164658739854662753715037578703270857758589017788416, 478910794786719698893509688259863394534962573468504076,
  393755625646046499023187150154445637323653359323900411917, 3448164658739854662753715037634313877006212663397650467, 2394559359067356280555867037026475621414235204567109636, 394240494981982779131280557239056524402696454692784767002,
  394336286183842961012315683524385137130391623429258874893, 2969248110027757063383897408405769634393910533503651860, 2496366192988348850309314633835105810134481644128632864, 397209703630730393800426088103498723009500044203837620255,
  392414692047788846272123596505689116787986962592257216558, 3448164658739854662753715037588374695860856754758815751, 1245160026186081192234298637380258223501803479500263425, 392324866695701453478552500375499818206673760282653949970,
  392702034961701200433065786573279875798546079738939183137, 2490341791983227038818528455664617188802441949670150144, 392803777489239325321188572393996129741511788658417467423, 394144714010656351144628992671330861882334667106877898778,
  1163302600828252786693
]

private theorem localCoverage692 :
    indexedCliqueCoverage localPlan692 localIndex692 4434160540167 35184097131071 localTags692 = true := by decide +kernel

theorem localCovered692 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160540167 x) (upper : packedSubset x 35184097131071)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan692 localIndex692 localIndexSound692
    localCoverage692 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows692 kept (equal rfl ▸ correct) noClique absent

private def localKeys693 : List Nat := []

private def localRows693 : List SemanticReceipt := []

private theorem alignedRows693 :
    localRows693.map SemanticReceipt.core = localKeys693.map (fun c => c % 2^36) := by rfl

private def localPlan693 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch1[53]'(by decide), batch5[36]'(by decide), batch8[47]'(by decide), batch8[49]'(by decide),
  batch8[50]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[26]'(by decide), batch10[1]'(by decide),
  batch10[2]'(by decide), batch11[34]'(by decide), batch12[5]'(by decide), batch13[14]'(by decide), batch13[15]'(by decide), batch13[63]'(by decide),
  batch14[0]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch15[23]'(by decide), batch16[2]'(by decide),
  batch17[3]'(by decide), batch17[51]'(by decide), batch18[24]'(by decide), batch18[26]'(by decide), batch27[63]'(by decide), batch29[27]'(by decide),
  batch31[40]'(by decide), batch32[36]'(by decide), batch32[37]'(by decide), batch33[61]'(by decide), batch34[38]'(by decide), batch35[30]'(by decide),
  batch36[51]'(by decide), batch40[22]'(by decide), batch41[55]'(by decide), batch42[52]'(by decide), batch43[26]'(by decide), batch44[8]'(by decide),
  batch46[61]'(by decide), batch49[45]'(by decide), batch50[13]'(by decide), batch50[36]'(by decide), batch50[59]'(by decide), batch51[20]'(by decide),
  batch52[25]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide), batch55[52]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys693.contains
  exactCore := true

private def localIndex693 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433623665423, 3, [3, 4, 8, 9], 27⟩, ⟨4434152149783, 3, [3, 4, 8, 9], 28⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩,
  ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩,
  ⟨4438455501351, 3, [3, 7, 8, 9], 21⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩,
  ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4434152147751, 3, [3, 4, 8, 9], 18⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩, ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4435796314663, 2, [1, 3, 4, 6, 8], 26⟩, ⟨4435292996391, 2, [1, 3, 4, 5, 6], 26⟩,
  ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4451332016679, 3, [3, 4, 7, 9], 24⟩, ⟨4450325381927, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4454561628711, 3, [1, 3, 7, 8], 29⟩, ⟨4707956312615, 3, [3, 7, 8, 9], 30⟩,
  ⟨4433690774327, 3, [3, 4, 6, 8], 31⟩, ⟨4434185702183, 3, [3, 5, 6, 8], 27⟩, ⟨4434219256615, 3, [3, 4, 8, 9], 21⟩, ⟨4434227647255, 3, [3, 4, 6, 8], 35⟩, ⟨4434252813095, 3, [3, 5, 6, 8], 31⟩, ⟨4436299631367, 3, [3, 6, 7], 28⟩,
  ⟨4442742082343, 3, [3, 4, 6, 7], 29⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound693 : checkSeedIndex localPlan693 localIndex693 = true :=
  index_of_summary_map localPlan693 (by decide +kernel)

private def localTags693 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 397113967898584180993593565721903653407614206808026120225, 3639730985919905678928299593615201116905622177460588585, 3160818821781023271718166635812751697433270698395172903,
  396922388484925441913771009328505086793985148625612963874, 397018150457778711115732809431808430215033377648904634401, 395198341232676397687208449414050967891998124692713443330, 3065036388862362857052744223633632370134421083251085341,
  393474263288424650459458791169839713626712000145137991713, 3160818821779622307883271846162057882137283589302652938, 393282672115493767914702991413490191780546330898251120674, 3065036388862362857052744223633632370134420636574289928,
  393378480855351286472813668096283510307797210216225964065, 3160818821779622307883271846162057882137283585007620097, 392420641912232764293238862313078393406390896271754002466, 3160818821779622307883271846162057882137265992821444615,
  392420641912232764293233670016216231801302958937947242530, 270851706887
]

private theorem localCoverage693 :
    indexedCliqueCoverage localPlan693 localIndex693 4434160540423 35184097131327 localTags693 = true := by decide +kernel

theorem localCovered693 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160540423 x) (upper : packedSubset x 35184097131327)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan693 localIndex693 localIndexSound693
    localCoverage693 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows693 kept (equal rfl ▸ correct) noClique absent

private def localKeys694 : List Nat := []

private def localRows694 : List SemanticReceipt := []

private theorem alignedRows694 :
    localRows694.map SemanticReceipt.core = localKeys694.map (fun c => c % 2^36) := by rfl

private def localPlan694 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide),
  batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch3[61]'(by decide), batch5[59]'(by decide),
  batch5[63]'(by decide), batch6[63]'(by decide), batch9[26]'(by decide), batch9[55]'(by decide), batch10[52]'(by decide), batch11[34]'(by decide),
  batch13[12]'(by decide), batch13[15]'(by decide), batch13[16]'(by decide), batch13[35]'(by decide), batch13[63]'(by decide), batch14[21]'(by decide),
  batch14[51]'(by decide), batch14[53]'(by decide), batch25[22]'(by decide), batch27[51]'(by decide), batch28[0]'(by decide), batch28[36]'(by decide),
  batch29[5]'(by decide), batch29[27]'(by decide), batch31[36]'(by decide), batch32[35]'(by decide), batch33[61]'(by decide), batch34[43]'(by decide),
  batch40[22]'(by decide), batch41[26]'(by decide), batch41[50]'(by decide), batch46[58]'(by decide), batch49[48]'(by decide), batch50[33]'(by decide),
  batch50[35]'(by decide), batch51[45]'(by decide), batch52[24]'(by decide), batch55[8]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys694.contains
  exactCore := true

private def localIndex694 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434160538135, 3, [3, 4, 8, 9], 24⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩,
  ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433715942039, 3, [3, 4, 5, 6, 8], 39⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152147623, 3, [3, 4, 8, 9], 28⟩,
  ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434185704087, 3, [3, 5, 6, 8], 27⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩,
  ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4450803534487, 2, [3, 5, 6, 7, 8], 23⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4433690774199, 3, [3, 4, 6, 8], 31⟩, ⟨4434185702055, 3, [3, 5, 6, 8], 39⟩, ⟨4434219256487, 3, [3, 4, 6, 8], 27⟩,
  ⟨4434227647127, 3, [3, 4, 6, 8], 27⟩, ⟨4437977352871, 3, [3, 6, 7, 8], 31⟩, ⟨4442742082215, 3, [3, 4, 7, 8], 33⟩, ⟨4434160546327, 3, [0, 3, 4, 8], 39⟩
]

private theorem localIndexSound694 : checkSeedIndex localPlan694 localIndex694 = true :=
  index_of_summary_map localPlan694 (by decide +kernel)

private def localTags694 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 395096559244304151795580984376145309833762333664009584672, 395294101743091397239124133301179285107432459933405548553, 3160818821779622307883271846162057882137265992822951966,
  394432087524847054612717690537522830754683444834615951394, 396635003187733201508584172439330977534496196415603740689, 393755625646046499023187150154445637323653359323900411917, 389151209537083225244132210755597930460026150244913152,
  3448164658739854662753715032651046163324459491512877061, 392516411190921654051391121890927232156040299113334968321, 392414692047788846272123596505689116787986962591989760013, 484894181642522056171117221648090504649143436668506120,
  392414692047788846272123596505689116787986962591989760013, 6040190517281369167720125195067961295267072754584064000, 102
]

private theorem localCoverage694 :
    indexedCliqueCoverage localPlan694 localIndex694 4434160540295 35184097131455 localTags694 = true := by decide +kernel

theorem localCovered694 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160540295 x) (upper : packedSubset x 35184097131455)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan694 localIndex694 localIndexSound694
    localCoverage694 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows694 kept (equal rfl ▸ correct) noClique absent

private def localKeys695 : List Nat := []

private def localRows695 : List SemanticReceipt := []

private theorem alignedRows695 :
    localRows695.map SemanticReceipt.core = localKeys695.map (fun c => c % 2^36) := by rfl

private def localPlan695 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide),
  batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[42]'(by decide), batch2[43]'(by decide),
  batch2[44]'(by decide), batch2[47]'(by decide), batch2[51]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide),
  batch5[35]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch8[47]'(by decide),
  batch8[48]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch9[26]'(by decide), batch9[42]'(by decide), batch9[43]'(by decide),
  batch9[56]'(by decide), batch10[0]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide),
  batch12[24]'(by decide), batch13[15]'(by decide), batch13[16]'(by decide), batch13[63]'(by decide), batch14[21]'(by decide), batch14[50]'(by decide),
  batch14[51]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch15[23]'(by decide), batch15[24]'(by decide), batch15[60]'(by decide),
  batch16[1]'(by decide), batch17[1]'(by decide), batch17[51]'(by decide), batch17[57]'(by decide), batch25[21]'(by decide), batch25[26]'(by decide),
  batch28[0]'(by decide), batch29[27]'(by decide), batch33[61]'(by decide), batch40[22]'(by decide), batch46[56]'(by decide), batch47[3]'(by decide),
  batch49[44]'(by decide), batch50[12]'(by decide), batch52[23]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys695.contains
  exactCore := true

private def localIndex695 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276639, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276655, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615276663, 3, [3, 4, 8, 9], 24⟩, ⟨4433615276879, 3, [3, 4, 8, 9], 27⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433623665231, 3, [3, 4, 8, 9], 27⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4434152149783, 3, [3, 4, 8, 9], 28⟩,
  ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434160534103, 3, [0, 3, 8, 9], 36⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩,
  ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩,
  ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4450795145807, 3, [3, 4, 7, 8], 33⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4433690774135, 3, [3, 4, 6, 8], 39⟩, ⟨4433690776151, 3, [3, 4, 6, 8], 35⟩,
  ⟨4433111960167, 3, [3, 5, 6, 8], 35⟩, ⟨4434219256423, 3, [3, 4, 6, 8], 31⟩, ⟨4441668340327, 3, [3, 4, 7, 8], 31⟩
]

private theorem localIndexSound695 : checkSeedIndex localPlan695 localIndex695 = true :=
  index_of_summary_map localPlan695 (by decide +kernel)

private def localTags695 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 3448164658741258689161063277395068676747359621224595487, 484926334990771123350462836635732153212416961941147677, 393659844674742380969539753465248742999677188128763936781,
  1251160951886669301241452287585441031857433184696209408, 392324862311196541485843745764445320057824701314856321042, 478910794206902365508992950409605653399471518615474223, 394042968559958853184129340222036320295581872909309837325,
  1251182874433522183494506625196678000074577405321154610, 393186889591431966637767397763532536257327222415152054290, 1245160026342191172540804448327471556646794042660425776, 392324859388193266824037909357075654625258662002991235090,
  287435080195268781366950761638378419207160381540208687, 3160818821779622307883271846162057882137266168646664196, 397018125611781161919219073172731132910146113792406454306, 1819864762097626385938386394214500909928185256636190777,
  396539276291677454924908813966924255758269810695143489560, 2298771080231360433283145776110365455665685328295956519, 396060369974703357607346862943623876873761235908184113177, 1819864762097626364566893237491464838512494837088522273,
  396635058725620547974301823719085840967059460551249297432, 1724076483106940216523764305827406047677511577834295333, 396826550515234475675025934116496567345683042374824493075, 287354607644012853719891310051525370014573909864943661,
  3160818821779622307883271846162057882137266168646664196, 397018125611781161919219073172731132910146113792406454306, 1819864762097626385938386394214500909928185256636190777, 396443495320373336871261417277727361434293639500007014424,
  2298771080231360433283145776110365455665685328295956519, 396060365590198445614664069816862052863054829422032584729, 1819864762097626364566895455880015237913665981342421024, 396156093946573891012119974075675630533355629956356964376,
  2298771080231360433215644886955494440497376846118522917, 395868799262193270428838040254079604696374029656979537945, 34709191177001943282100756172235163045894
]

private theorem localCoverage695 :
    indexedCliqueCoverage localPlan695 localIndex695 4434160540231 35184097131519 localTags695 = true := by decide +kernel

theorem localCovered695 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160540231 x) (upper : packedSubset x 35184097131519)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan695 localIndex695 localIndexSound695
    localCoverage695 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows695 kept (equal rfl ▸ correct) noClique absent

private def localKeys696 : List Nat := []

private def localRows696 : List SemanticReceipt := []

private theorem alignedRows696 :
    localRows696.map SemanticReceipt.core = localKeys696.map (fun c => c % 2^36) := by rfl

private def localPlan696 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide),
  batch2[22]'(by decide), batch3[60]'(by decide), batch4[14]'(by decide), batch7[27]'(by decide), batch8[7]'(by decide), batch9[14]'(by decide),
  batch9[24]'(by decide), batch9[48]'(by decide), batch9[49]'(by decide), batch9[50]'(by decide), batch9[56]'(by decide), batch10[10]'(by decide),
  batch10[11]'(by decide), batch10[19]'(by decide), batch10[46]'(by decide), batch11[55]'(by decide), batch12[24]'(by decide), batch12[25]'(by decide),
  batch13[21]'(by decide), batch13[43]'(by decide), batch13[62]'(by decide), batch13[63]'(by decide), batch14[0]'(by decide), batch14[50]'(by decide),
  batch14[51]'(by decide), batch15[23]'(by decide), batch15[24]'(by decide), batch16[52]'(by decide), batch17[10]'(by decide), batch17[13]'(by decide),
  batch17[55]'(by decide), batch17[61]'(by decide), batch18[16]'(by decide), batch29[50]'(by decide), batch30[32]'(by decide), batch30[35]'(by decide),
  batch30[36]'(by decide), batch31[8]'(by decide), batch31[21]'(by decide), batch31[44]'(by decide), batch32[13]'(by decide), batch32[14]'(by decide),
  batch32[15]'(by decide), batch33[60]'(by decide), batch34[44]'(by decide), batch36[38]'(by decide), batch36[49]'(by decide), batch39[15]'(by decide),
  batch39[23]'(by decide), batch39[39]'(by decide), batch40[14]'(by decide), batch41[27]'(by decide), batch42[38]'(by decide), batch42[46]'(by decide),
  batch47[16]'(by decide), batch49[33]'(by decide), batch50[27]'(by decide), batch50[28]'(by decide), batch50[29]'(by decide), batch50[55]'(by decide),
  batch53[49]'(by decide), batch53[55]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys696.contains
  exactCore := true

private def localIndex696 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩,
  ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433615537687, 3, [4, 7, 8, 9], 29⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433648829975, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433615537703, 3, [4, 7, 8, 9], 24⟩,
  ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4434160535055, 3, [2, 3, 8, 9], 25⟩, ⟨4434160535063, 3, [3, 4, 8, 9], 27⟩, ⟨4434160535079, 3, [3, 4, 8, 9], 17⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩,
  ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4433111959079, 3, [4, 5, 8, 9], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4436308017687, 3, [1, 6, 7, 8], 28⟩,
  ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437952184855, 3, [3, 5, 6, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4438455501351, 3, [3, 7, 8, 9], 21⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4434152932879, 3, [3, 4, 5, 7], 43⟩, ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩, ⟨4434160543255, 3, [3, 4, 6, 8], 43⟩,
  ⟨4434160543271, 3, [0, 3, 4, 8], 29⟩, ⟨4433087062567, 3, [0, 4, 5, 8], 41⟩, ⟨4433087317519, 3, [3, 5, 7, 8], 41⟩, ⟨4433095190055, 3, [0, 4, 6, 8], 35⟩, ⟨4433103570447, 3, [3, 4, 6, 8], 29⟩, ⟨4434177312279, 3, [3, 4, 6, 8], 35⟩,
  ⟨4433103570471, 3, [3, 4, 6, 8], 29⟩, ⟨4434227643927, 3, [3, 4, 6, 8], 27⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4437382021671, 2, [1, 3, 5, 7, 8], 25⟩, ⟨4437943797287, 3, [3, 6, 7, 8], 35⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩,
  ⟨4442750469671, 3, [3, 4, 8, 9], 23⟩, ⟨4441701893671, 3, [4, 6, 7, 8], 33⟩, ⟨4446500177447, 3, [1, 3, 6, 7], 26⟩, ⟨4450803533335, 3, [3, 7, 8], 23⟩, ⟨4450266662439, 3, [3, 4, 7, 8], 33⟩, ⟨4450266923543, 3, [2, 5, 7, 8], 25⟩,
  ⟨4433715938839, 3, [3, 4, 6, 8], 33⟩, ⟨4434177312295, 3, [3, 4, 6, 8], 35⟩, ⟨4433153902111, 3, [3, 4, 6, 8], 33⟩, ⟨4433153902127, 3, [3, 4, 6, 8], 33⟩, ⟨4433153902135, 3, [3, 4, 6, 8], 33⟩, ⟨4433179067943, 3, [3, 4, 6, 8], 33⟩,
  ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound696 : checkSeedIndex localPlan696 localIndex696 = true :=
  index_of_summary_map localPlan696 (by decide +kernel)

private def localTags696 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 392708024286109497825779010487990610574489807552627474465, 395000779734546272882191172444408243247152003794318528515, 3639730985919905678927973802494241376096220800377622594,
  3262624193553657240187139787511912430738823351152148519, 398646444507476351362791225137948282491015195255715004452, 392612215455620356963106363257829832044894328600714153987, 2969248110027757063384221456584526421819646287032029219,
  2496320887106624156870393747309329997406283047408566304, 394240537366020884927480197437177590321468037487331901471, 1724076483108322443430699517139455593031534117770760210, 397784360228364859192294023501031653458535347772213166099,
  392324857926691629493134991153390821910135336839266635808, 2969248110027757063384221139670667346700798024843530242, 2496293117973385561621676032332834766372380154555072544, 392420656527093032045533654237026279711671975253706276895,
  3160818821779622307883271846162057882137283739626508335, 3065036388863769945902743097225474759905655016195883042, 393091161326067252108701795864567585092773423918543405089, 397880141199512872029551705828237797754602980436807778323,
  392324855003688354831329154746021156477555786728519241758, 1724076483106915375988862817196116448688354129702948866, 395581451963908424456613342562700358791282489192072347667, 395294104666027762157817986494760162347613729150473998367,
  395294103204503824081716537667933793913058043558029037594, 394815195424913064763720790390009596267209201051969654810, 3448164658739854662753715032651046163324477195638673430, 3256601254607680139049467678051018653392778969022271501,
  1251162413901220368834980189442679827243342146409660452, 392612206686610532977688854035720835746036234556198289426, 393564063703438262915892356776051924935693393826087374882, 2490341791983227038865260315828375516601295487377674243,
  393282686730376333009543990705990207047095672136976564255, 394432100769684736655893805267086876634215083536950427674, 2969248110027757063383897408405693855172914913660964874, 2496382269550962682050310804563354439299578783141527584,
  398071733834058296935081488759971608006054131091309068319, 392989377875613554594007976640870482731843989763076395055, 3448164658739854662753715037573867622919813777011642368, 92166305212643587623209262223759442281730198736903
]

private theorem localCoverage696 :
    indexedCliqueCoverage localPlan696 localIndex696 4434160535047 35184097125951 localTags696 = true := by decide +kernel

theorem localCovered696 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160535047 x) (upper : packedSubset x 35184097125951)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan696 localIndex696 localIndexSound696
    localCoverage696 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows696 kept (equal rfl ▸ correct) noClique absent

private def localKeys697 : List Nat := []

private def localRows697 : List SemanticReceipt := []

private theorem alignedRows697 :
    localRows697.map SemanticReceipt.core = localKeys697.map (fun c => c % 2^36) := by rfl

private def localPlan697 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch4[14]'(by decide), batch8[42]'(by decide), batch8[43]'(by decide), batch8[49]'(by decide),
  batch8[50]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch9[46]'(by decide),
  batch10[1]'(by decide), batch10[2]'(by decide), batch10[37]'(by decide), batch12[5]'(by decide), batch12[6]'(by decide), batch13[14]'(by decide),
  batch13[62]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch15[23]'(by decide), batch17[2]'(by decide),
  batch17[3]'(by decide), batch17[57]'(by decide), batch18[16]'(by decide), batch28[1]'(by decide), batch31[21]'(by decide), batch31[38]'(by decide),
  batch32[32]'(by decide), batch32[33]'(by decide), batch33[11]'(by decide), batch33[39]'(by decide), batch34[44]'(by decide), batch38[54]'(by decide),
  batch41[52]'(by decide), batch50[4]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys697.contains
  exactCore := true

private def localIndex697 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4434152146711, 3, [3, 4, 8, 9], 31⟩, ⟨4434152146727, 3, [3, 4, 8, 9], 21⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433086792463, 3, [2, 3, 8, 9], 35⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4436299629335, 3, [2, 3, 7, 8], 33⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩,
  ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4434152154919, 3, [0, 3, 4, 8], 33⟩, ⟨4433087317519, 3, [3, 5, 7, 8], 41⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩,
  ⟨4434185701143, 3, [3, 5, 6, 8], 39⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩,
  ⟨4450258274087, 3, [3, 4, 7, 8], 33⟩, ⟨4434219255599, 3, [3, 4, 6, 8], 31⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩
]

private theorem localIndexSound697 : checkSeedIndex localPlan697 localIndex697 = true :=
  index_of_summary_map localPlan697 (by decide +kernel)

private def localTags697 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3448164658741249501469655919081257592292653418856710177, 3160818821781018848037011752981797832514881605782077477, 3256601346019830226951077433333260123691713774705967138,
  395581449041419448842354517507595751444803716215084482596, 2490341791983227017628437837893593642046343466756935711, 395485640301160514148354237311471816877014347340962594847, 2969248110027757063383897408405769431481133058927431710,
  395198322232753692506412891113666109713618960626198052896, 2490341791983227017628437837893517659906659423591993357, 2975218435405394055895394006849243123565852184696324127, 2394559359065967566777465313755586748747072253486632974,
  393761585740801168250944898309733610975585265961326805018, 2394559359065967566777140795199510082998871255364341797, 393761584279232628684441195305940336162741069976195498010, 4996332118873037299167585505313
]

private theorem localCoverage697 :
    indexedCliqueCoverage localPlan697 localIndex697 4434160535303 35184097126207 localTags697 = true := by decide +kernel

theorem localCovered697 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160535303 x) (upper : packedSubset x 35184097126207)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan697 localIndex697 localIndexSound697
    localCoverage697 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows697 kept (equal rfl ▸ correct) noClique absent

private def localKeys698 : List Nat := []

private def localRows698 : List SemanticReceipt := []

private theorem alignedRows698 :
    localRows698.map SemanticReceipt.core = localKeys698.map (fun c => c % 2^36) := by rfl

private def localPlan698 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch3[55]'(by decide), batch4[14]'(by decide), batch5[47]'(by decide), batch5[59]'(by decide),
  batch5[61]'(by decide), batch8[42]'(by decide), batch8[50]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch9[44]'(by decide),
  batch9[49]'(by decide), batch10[37]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch12[25]'(by decide), batch13[12]'(by decide),
  batch13[14]'(by decide), batch13[45]'(by decide), batch13[63]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[52]'(by decide),
  batch14[53]'(by decide), batch15[59]'(by decide), batch17[3]'(by decide), batch20[43]'(by decide), batch25[24]'(by decide), batch27[58]'(by decide),
  batch28[0]'(by decide), batch30[33]'(by decide), batch31[21]'(by decide), batch31[36]'(by decide), batch32[14]'(by decide), batch32[33]'(by decide),
  batch33[10]'(by decide), batch33[39]'(by decide), batch33[59]'(by decide), batch34[43]'(by decide), batch38[54]'(by decide), batch40[14]'(by decide),
  batch40[32]'(by decide), batch41[50]'(by decide), batch49[43]'(by decide), batch50[4]'(by decide), batch50[5]'(by decide), batch50[27]'(by decide),
  batch50[31]'(by decide), batch52[15]'(by decide), batch56[46]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys698.contains
  exactCore := true

private def localIndex698 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4434152146711, 3, [3, 4, 8, 9], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩,
  ⟨4434160535063, 3, [3, 4, 8, 9], 27⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4436308017687, 3, [1, 6, 7, 8], 28⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩,
  ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437977350799, 3, [3, 6, 7, 8], 31⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4434152146599, 3, [3, 4, 8, 9], 31⟩,
  ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434160542359, 3, [3, 4, 6, 8], 33⟩, ⟨4433087317519, 3, [3, 5, 7, 8], 41⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434177312279, 3, [3, 4, 6, 8], 35⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434194088591, 3, [3, 5, 6, 8], 35⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4434219254415, 3, [3, 4, 5, 6], 27⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩, ⟨4446500177447, 3, [1, 3, 6, 7], 26⟩,
  ⟨4450795144855, 3, [3, 4, 7, 8], 33⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4434185701031, 3, [3, 5, 6, 8], 39⟩, ⟨4434219255599, 3, [3, 4, 6, 8], 31⟩, ⟨4434219255463, 3, [3, 4, 6, 8], 31⟩, ⟨4433153902111, 3, [3, 4, 6, 8], 33⟩,
  ⟨4434227644055, 3, [3, 4, 6, 8], 31⟩, ⟨4442742081191, 3, [3, 4, 7, 8], 33⟩, ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound698 : checkSeedIndex localPlan698 localIndex698 = true :=
  index_of_summary_map localPlan698 (by decide +kernel)

private def localTags698 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 395671245072128860117522480648277928797482145007341207584, 1245160026609805559503351649484508627378065518512640007, 392324871080206365471261254986554316355522819250451578898,
  1724076575165787393631426167703593982817560357695787056, 395294054974546992778255832074478543908245490144688734227, 1245159934552330400774499332280151500046686084463726620, 392899555446529436462242716918050849583096826765337886738,
  392420628758874123323176688575079291046683149273864671237, 393947187588654735130481943532839425971605701714173362189, 484892720118588063447689150004687516858194923966763014, 393947187588654735130481943532839425971605701714173362189,
  6040189055757432793020128043031222875558786091738009600, 3065036388862362857052744223633632370145961114645823491, 396060362667306689971837379814520899233758586866453577761, 3065036388862362857052744223633632370134438366199877648,
  393474266211383326353173233083223962813324865305183387681, 2490341791983227017628437837893517658774004143078641673, 2975202358998889523839052479811544966019854363132952607, 1819864762099018821269598007247775690823675937742323744,
  395102500339180721714313583575872471514500129683270074392, 1819864762097626385818962377998613537027767268714745912, 394910938396438679774698138774875614703413467396888395800, 26563297784744590038496448801810417979418
]

private theorem localCoverage698 :
    indexedCliqueCoverage localPlan698 localIndex698 4434160535175 35184097126335 localTags698 = true := by decide +kernel

theorem localCovered698 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160535175 x) (upper : packedSubset x 35184097126335)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan698 localIndex698 localIndexSound698
    localCoverage698 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows698 kept (equal rfl ▸ correct) noClique absent

private def localKeys699 : List Nat := []

private def localRows699 : List SemanticReceipt := []

private theorem alignedRows699 :
    localRows699.map SemanticReceipt.core = localKeys699.map (fun c => c % 2^36) := by rfl

private def localPlan699 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[10]'(by decide), batch3[56]'(by decide), batch4[14]'(by decide),
  batch5[59]'(by decide), batch5[60]'(by decide), batch8[41]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide), batch9[9]'(by decide),
  batch9[10]'(by decide), batch9[24]'(by decide), batch9[44]'(by decide), batch9[46]'(by decide), batch9[48]'(by decide), batch9[56]'(by decide),
  batch10[0]'(by decide), batch10[1]'(by decide), batch10[37]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide),
  batch12[5]'(by decide), batch12[24]'(by decide), batch13[12]'(by decide), batch13[14]'(by decide), batch13[45]'(by decide), batch13[62]'(by decide),
  batch13[63]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[52]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide),
  batch15[23]'(by decide), batch15[24]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[10]'(by decide),
  batch17[57]'(by decide), batch17[61]'(by decide), batch25[24]'(by decide), batch26[6]'(by decide), batch31[21]'(by decide), batch31[37]'(by decide),
  batch32[31]'(by decide), batch33[10]'(by decide), batch33[11]'(by decide), batch33[39]'(by decide), batch33[59]'(by decide), batch38[52]'(by decide),
  batch49[55]'(by decide), batch50[3]'(by decide), batch50[27]'(by decide), batch50[30]'(by decide), batch56[46]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys699.contains
  exactCore := true

private def localIndex699 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615275607, 3, [3, 4, 8, 9], 27⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433078404711, 3, [3, 4, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4433086792463, 3, [2, 3, 8, 9], 35⟩, ⟨4434160535055, 3, [2, 3, 8, 9], 25⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437977350799, 3, [3, 6, 7, 8], 31⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩,
  ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩,
  ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩,
  ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4433648830039, 3, [3, 5, 6, 8], 35⟩, ⟨4433087317519, 3, [3, 5, 7, 8], 41⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩,
  ⟨4433111959143, 3, [3, 5, 6, 8], 35⟩, ⟨4434194088591, 3, [3, 5, 6, 8], 35⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4434219254415, 3, [3, 4, 5, 6], 27⟩, ⟨4441668339303, 3, [3, 4, 7, 8], 33⟩,
  ⟨4433120347727, 3, [3, 5, 6, 8], 31⟩, ⟨4434219255399, 3, [3, 4, 6, 8], 31⟩, ⟨4433153902111, 3, [3, 4, 6, 8], 33⟩, ⟨4434219255383, 3, [3, 4, 6, 8], 31⟩, ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound699 : checkSeedIndex localPlan699 localIndex699 = true :=
  index_of_summary_map localPlan699 (by decide +kernel)

private def localTags699 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 3448164658741257668293193168671080060286520715894587423, 484913181498323640221173919450369772233124405056049166, 393180939818221790701302770019264271379796332153081561101,
  1251150721241398069175624151465749083362473039761248256, 392324857926691629493134991153390821908975642347058692114, 478910794050795107341999758453171132855647505574400044, 394426092445175325398718926978823897591486557689855737869,
  397018144520114699423595365571941544746740486642879893553, 1819864762099026307559555830026716122223447844026191919, 396347711426222049372197898543151551705659967523547316248, 1819864762097626385891655722444166002636386773556334627,
  395868805108043714855256447926799180024714516202549477400, 478910702594063286542875772498958129286439392136400931, 3448164658739854662753715032651046163324459491512877102, 395102579261138863264143609228117118305259499297905774606,
  2394559359065967566777140795211599544111735684247982141, 395006760290702984216601423048647779453410655589418074138, 2490341791983227017628437842848980263052622163654938681, 397784401150902715350402941729236280879875634805734375455,
  2394559359065967566777140790246541018484479596006543411, 395198325156336796411714548499377318076292415462928482330, 479017483848728607032727181091411572520462691921297439, 393180939818221790701302770019264271379796332153081561101,
  7381132884704953502609012260059732262919741727677616128, 2969248110027757063383897408405694610333386579583893512, 393659844674742380990947919045664636860057695972715724832, 1245160026141484806114280451593309231248517668189048839,
  392324857926691629493134991153390821908975642347058692114, 1724076574519065782884420551175082902166923463985991724, 396539207601299820768885213425764348655481880427909087251, 1245159934552320872878610298177778430313467288083501094,
  392899559831034348454951471529105347731945885733135515666, 397305459757264894398712691340636534842029618928829272069, 3256601254607680139049144342970379946981235082936782850, 392516434574925567274724489525162643986805272907034263588,
  304947597313
]

private theorem localCoverage699 :
    indexedCliqueCoverage localPlan699 localIndex699 4434160535111 35184097126399 localTags699 = true := by decide +kernel

theorem localCovered699 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160535111 x) (upper : packedSubset x 35184097126399)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan699 localIndex699 localIndexSound699
    localCoverage699 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows699 kept (equal rfl ▸ correct) noClique absent

private def localKeys700 : List Nat := []

private def localRows700 : List SemanticReceipt := []

private theorem alignedRows700 :
    localRows700.map SemanticReceipt.core = localKeys700.map (fun c => c % 2^36) := by rfl

private def localPlan700 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch2[22]'(by decide),
  batch3[60]'(by decide), batch4[14]'(by decide), batch7[0]'(by decide), batch7[1]'(by decide), batch7[27]'(by decide), batch8[7]'(by decide),
  batch9[14]'(by decide), batch9[15]'(by decide), batch9[24]'(by decide), batch9[25]'(by decide), batch9[48]'(by decide), batch9[49]'(by decide),
  batch9[50]'(by decide), batch9[56]'(by decide), batch10[19]'(by decide), batch10[46]'(by decide), batch11[51]'(by decide), batch11[60]'(by decide),
  batch12[24]'(by decide), batch12[25]'(by decide), batch13[17]'(by decide), batch13[21]'(by decide), batch13[62]'(by decide), batch13[63]'(by decide),
  batch14[0]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch15[23]'(by decide), batch15[24]'(by decide), batch16[52]'(by decide),
  batch17[10]'(by decide), batch17[13]'(by decide), batch17[51]'(by decide), batch17[55]'(by decide), batch18[16]'(by decide), batch30[32]'(by decide),
  batch30[35]'(by decide), batch30[36]'(by decide), batch31[8]'(by decide), batch31[44]'(by decide), batch31[61]'(by decide), batch32[14]'(by decide),
  batch32[39]'(by decide), batch33[60]'(by decide), batch34[0]'(by decide), batch34[29]'(by decide), batch34[44]'(by decide), batch36[38]'(by decide),
  batch36[48]'(by decide), batch36[49]'(by decide), batch39[15]'(by decide), batch39[23]'(by decide), batch39[39]'(by decide), batch40[14]'(by decide),
  batch40[22]'(by decide), batch42[38]'(by decide), batch42[46]'(by decide), batch47[16]'(by decide), batch49[33]'(by decide), batch49[34]'(by decide),
  batch50[28]'(by decide), batch50[29]'(by decide), batch50[55]'(by decide), batch52[60]'(by decide), batch53[49]'(by decide), batch53[55]'(by decide),
  batch55[52]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys700.contains
  exactCore := true

private def localIndex700 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩,
  ⟨4433615537687, 3, [4, 7, 8, 9], 29⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433648833055, 3, [4, 5, 8, 9], 27⟩, ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩, ⟨4433648829975, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433615537703, 3, [4, 7, 8, 9], 24⟩, ⟨4433615540751, 3, [4, 7, 8, 9], 24⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434160535055, 3, [2, 3, 8, 9], 25⟩, ⟨4434160535063, 3, [3, 4, 8, 9], 27⟩,
  ⟨4434160535079, 3, [3, 4, 8, 9], 17⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433111959079, 3, [4, 5, 8, 9], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩,
  ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4436308017687, 3, [1, 6, 7, 8], 28⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩,
  ⟨4438455501351, 3, [3, 7, 8, 9], 21⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩,
  ⟨4434160543255, 3, [3, 4, 6, 8], 43⟩, ⟨4434160543271, 3, [0, 3, 4, 8], 29⟩, ⟨4433087062567, 3, [0, 4, 5, 8], 41⟩, ⟨4433095190055, 3, [0, 4, 6, 8], 35⟩, ⟨4433095447047, 3, [4, 6, 7, 8], 33⟩, ⟨4434177312279, 3, [3, 4, 6, 8], 35⟩,
  ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩, ⟨4434227643927, 3, [3, 4, 6, 8], 27⟩, ⟨4433153905167, 3, [3, 4, 6, 8], 29⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4437382021671, 2, [1, 3, 5, 7, 8], 25⟩,
  ⟨4437943797263, 3, [2, 3, 5, 8], 39⟩, ⟨4437943797287, 3, [3, 6, 7, 8], 35⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4442750469671, 3, [3, 4, 8, 9], 23⟩, ⟨4441701893671, 3, [4, 6, 7, 8], 33⟩, ⟨4446500177447, 3, [1, 3, 6, 7], 26⟩,
  ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4450266662439, 3, [3, 4, 7, 8], 33⟩, ⟨4450266923543, 3, [2, 5, 7, 8], 25⟩, ⟨4433715938839, 3, [3, 4, 6, 8], 33⟩, ⟨4434177312295, 3, [3, 4, 6, 8], 35⟩, ⟨4434177315343, 3, [3, 4, 6, 8], 35⟩,
  ⟨4433153902127, 3, [3, 4, 6, 8], 33⟩, ⟨4433153902135, 3, [3, 4, 6, 8], 33⟩, ⟨4433179067943, 3, [3, 4, 6, 8], 33⟩, ⟨4450803533335, 3, [5, 6, 7, 8], 31⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩,
  ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound700 : checkSeedIndex localPlan700 localIndex700 = true :=
  index_of_summary_map localPlan700 (by decide +kernel)

private def localTags700 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 399125301066895339495830989616151494628348823415313006625, 3448164658741258348645046795831040942639916298839396392, 3160818821781024973244233435186666260709582135682793509,
  399216688764255340110118120078546149201083299284077772834, 3735513418747962489246745537009429189341284079266959431, 3160818821779622329291439169671271477155066609916121118, 1825845319280190013495581546280921395476909228506218530,
  397688668408438996501547817739563861620287518802324291608, 395868746648244445952560701285550026407598723345478324277, 396922394240099653718829051835902055838367661572400418872, 3065036388862362857052744223633632370134438400559550509,
  394527878726641724992414422448661864278408282497383268385, 394432064232210695410429857446432994983569385187576840218, 3448164658739854662753715032651046163324477036724949055, 3256601254607680139049467044229345316737766653381578753,
  1251200412230176994104975877067558263863879629491208228, 392324869618704728140358336782869483639239799594519035922, 393180939818221790701302770019264347713576529765309878333, 2490341791983227038839297722341426178758761125339402240,
  392516481343513172262170534420839063954122292719712731167, 394432065693712332741332775333205177642795054469333581850, 2490341791983227017628437837893517659916511043484782594, 397113928505588931988217877136104446085610020753419272223,
  394623629097799916323565005835079042709272740766565728282, 3448164658739854662753715032651046163324477071085867058, 3256601254607680139049467757281599056190396926878158861, 1251166797870924344972833007664470991412922369908211748,
  392707992042419563024045005335972228218861464719132393490, 393851406617350617076834546843642607667814797411816116260, 2490341791983227038875645147233559529011582603549151236, 393378470625285846525932669142201599219089616483553116191,
  394623665635340849595961422834009676476978195289685819418, 2969248110027757063383897408405693855173759347180048395, 2496364731575916201622738358801828019574608035837968416, 398359078209561492088290645662547519395914388509365895199,
  392414692047788846272123596505689116787986962592257478703, 3448164658739854662753715037575076585633760987125649408, 92166372114538895655940119204118682399234668367878
]

private theorem localCoverage700 :
    indexedCliqueCoverage localPlan700 localIndex700 4434160539143 35184097130047 localTags700 = true := by decide +kernel

theorem localCovered700 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160539143 x) (upper : packedSubset x 35184097130047)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan700 localIndex700 localIndexSound700
    localCoverage700 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows700 kept (equal rfl ▸ correct) noClique absent

private def localKeys701 : List Nat := []

private def localRows701 : List SemanticReceipt := []

private theorem alignedRows701 :
    localRows701.map SemanticReceipt.core = localKeys701.map (fun c => c % 2^36) := by rfl

private def localPlan701 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch4[14]'(by decide), batch8[42]'(by decide), batch8[43]'(by decide), batch8[46]'(by decide),
  batch8[49]'(by decide), batch8[50]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide),
  batch9[25]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch12[5]'(by decide), batch12[6]'(by decide), batch13[14]'(by decide),
  batch13[62]'(by decide), batch13[63]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch15[23]'(by decide),
  batch17[2]'(by decide), batch17[3]'(by decide), batch17[51]'(by decide), batch18[16]'(by decide), batch31[38]'(by decide), batch32[32]'(by decide),
  batch32[33]'(by decide), batch32[36]'(by decide), batch33[39]'(by decide), batch34[0]'(by decide), batch34[44]'(by decide), batch38[54]'(by decide),
  batch41[52]'(by decide), batch50[4]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide), batch54[61]'(by decide), batch55[52]'(by decide),
  batch56[46]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys701.contains
  exactCore := true

private def localIndex701 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4434152146711, 3, [3, 4, 8, 9], 31⟩, ⟨4434152146727, 3, [3, 4, 8, 9], 21⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4436299629335, 3, [2, 3, 7, 8], 33⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩,
  ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4434185701143, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4433153905167, 3, [3, 4, 6, 8], 29⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩,
  ⟨4450258274087, 3, [3, 4, 7, 8], 33⟩, ⟨4434219255599, 3, [3, 4, 6, 8], 31⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4434152154919, 3, [3, 4, 5, 6], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩,
  ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound701 : checkSeedIndex localPlan701 localIndex701 = true :=
  index_of_summary_map localPlan701 (by decide +kernel)

private def localTags701 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3166809608447783048970281947105481294333164946632867873, 395677231473444690735346722429726718755988765810442371106, 394910988087582167056968496804584958007877450631955288098,
  392702040807819255184107908988862284798035079234758709286, 393282670653902923519726587326133153656484062241424347177, 3256601254607680139049144342970379946981235082668609576, 393186876528771858714880745059777674737294842682966999076,
  3448164658739854662753715032651046163324459491512881159, 392995324816407469877272932192476121297615583434506244099, 3256601254607680139049144342970379946981235082668605444, 393091110172461813905633925843796080042255704791548493860,
  3448164658739854662753715032651046163324459491512881158, 392899542383802420859232218679927891155841900881075310597, 3448164658739854662753715032651046163324459491512877061, 392899542383601714152440250378654721868161889043222630403,
  63
]

private theorem localCoverage701 :
    indexedCliqueCoverage localPlan701 localIndex701 4434160539399 35184097130303 localTags701 = true := by decide +kernel

theorem localCovered701 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160539399 x) (upper : packedSubset x 35184097130303)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan701 localIndex701 localIndexSound701
    localCoverage701 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows701 kept (equal rfl ▸ correct) noClique absent

private def localKeys702 : List Nat := []

private def localRows702 : List SemanticReceipt := []

private theorem alignedRows702 :
    localRows702.map SemanticReceipt.core = localKeys702.map (fun c => c % 2^36) := by rfl

private def localPlan702 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch3[61]'(by decide), batch4[14]'(by decide), batch4[15]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide), batch7[2]'(by decide), batch8[42]'(by decide), batch8[46]'(by decide),
  batch8[50]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch9[49]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide),
  batch12[25]'(by decide), batch13[12]'(by decide), batch13[17]'(by decide), batch13[63]'(by decide), batch14[24]'(by decide), batch14[51]'(by decide),
  batch14[53]'(by decide), batch17[3]'(by decide), batch20[43]'(by decide), batch25[24]'(by decide), batch27[58]'(by decide), batch28[0]'(by decide),
  batch30[35]'(by decide), batch31[36]'(by decide), batch32[33]'(by decide), batch33[39]'(by decide), batch34[0]'(by decide), batch34[43]'(by decide),
  batch38[54]'(by decide), batch40[22]'(by decide), batch40[32]'(by decide), batch41[50]'(by decide), batch47[1]'(by decide), batch47[2]'(by decide),
  batch49[43]'(by decide), batch50[5]'(by decide), batch50[31]'(by decide), batch52[15]'(by decide), batch56[46]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys702.contains
  exactCore := true

private def localIndex702 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4434152146711, 3, [3, 4, 8, 9], 31⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4434160535063, 3, [3, 4, 8, 9], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4436308017687, 3, [1, 6, 7, 8], 28⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4434152146599, 3, [3, 4, 8, 9], 31⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434160543255, 3, [3, 4, 6, 8], 43⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4433153905167, 3, [3, 4, 6, 8], 29⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩,
  ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4450795144855, 3, [3, 4, 7, 8], 33⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4433690776207, 3, [3, 4, 6, 8], 35⟩, ⟨4433690776247, 3, [3, 4, 6, 8], 31⟩,
  ⟨4434185701031, 3, [3, 5, 6, 8], 39⟩, ⟨4434219255463, 3, [3, 4, 6, 8], 31⟩, ⟨4434227644055, 3, [3, 4, 6, 8], 31⟩, ⟨4442742081191, 3, [3, 4, 7, 8], 33⟩, ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound702 : checkSeedIndex localPlan702 localIndex702 = true :=
  index_of_summary_map localPlan702 (by decide +kernel)

private def localTags702 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 395575464100824742063854314454735454013307372008177205280, 1245160026587504474043223134379905820735669126902386696, 392324875464711277463970009597608814504371878218249207826,
  1724076575143486308155718860548695258320029654548615212, 396539207601567429711267580903462777274753660765980852243, 1245159934552330060497324787429594285936409931740287005, 392995313033807357221443422348290420446544683465553674258,
  1724076574385258929716667652660848892561643242532900870, 392899540922076390085016321676943907612187325712202989587, 1724076483108308491806922393132250872886588975447543836, 392899530691564928768695894251150078598206188120675188755,
  383128271127725653228962770508312319939263058012737564, 3256601254607680139049144342970379946981235082671292421, 394144712549355431409803017261496052777146656241339203620, 3256601254607680139049144342970379946981235082668609571,
  393186888220762657978071374382487625401806645656390991908, 3065036388862362857052744223633632370134420636310573074, 392707990672486169428061718987597396555846377625434062881, 3160818821779622307883271846162057882137283572122456075,
  393378441394405676013839953961683251469862818318100201506, 3160818821779622307883271846162057882137265992823410691, 393282660423101555578215986845213050045653984932855545890, 335277068291
]

private theorem localCoverage702 :
    indexedCliqueCoverage localPlan702 localIndex702 4434160539271 35184097130431 localTags702 = true := by decide +kernel

theorem localCovered702 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160539271 x) (upper : packedSubset x 35184097130431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan702 localIndex702 localIndexSound702
    localCoverage702 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows702 kept (equal rfl ▸ correct) noClique absent

private def localKeys703 : List Nat := []

private def localRows703 : List SemanticReceipt := []

private theorem alignedRows703 :
    localRows703.map SemanticReceipt.core = localKeys703.map (fun c => c % 2^36) := by rfl

private def localPlan703 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[51]'(by decide), batch2[55]'(by decide), batch3[10]'(by decide),
  batch3[56]'(by decide), batch4[14]'(by decide), batch4[15]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch7[2]'(by decide),
  batch8[41]'(by decide), batch8[48]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[24]'(by decide), batch9[25]'(by decide),
  batch9[48]'(by decide), batch9[56]'(by decide), batch10[0]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide),
  batch12[24]'(by decide), batch13[17]'(by decide), batch13[62]'(by decide), batch13[63]'(by decide), batch14[24]'(by decide), batch14[50]'(by decide),
  batch14[51]'(by decide), batch14[53]'(by decide), batch15[23]'(by decide), batch15[24]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide),
  batch17[10]'(by decide), batch17[51]'(by decide), batch25[24]'(by decide), batch25[26]'(by decide), batch28[0]'(by decide), batch31[37]'(by decide),
  batch32[31]'(by decide), batch32[34]'(by decide), batch34[0]'(by decide), batch38[52]'(by decide), batch47[1]'(by decide), batch47[2]'(by decide),
  batch47[3]'(by decide), batch50[3]'(by decide), batch56[46]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys703.contains
  exactCore := true

private def localIndex703 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615275607, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433078404711, 3, [3, 4, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434160535055, 3, [2, 3, 8, 9], 25⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩,
  ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩,
  ⟨4433111959143, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩, ⟨4433153905167, 3, [3, 4, 6, 8], 29⟩, ⟨4441668339303, 3, [3, 4, 7, 8], 33⟩, ⟨4433690776207, 3, [3, 4, 6, 8], 35⟩, ⟨4433690776247, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433690776151, 3, [3, 4, 6, 8], 35⟩, ⟨4434219255399, 3, [3, 4, 6, 8], 31⟩, ⟨4437381759503, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound703 : checkSeedIndex localPlan703 localIndex703 = true :=
  index_of_summary_map localPlan703 (by decide +kernel)

private def localTags703 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 3448164658741254946013488692962231260318335386674790431, 484919027571776220285923484770539197058066247961808914, 393180939818221790701302770019264271379796332153081561101,
  1251153644289274901958832062191161944144650811262636032, 392324857926691629493134991153390821908975642347058692114, 478910794095397278314179678007473010155336561512943656, 394617654387783561506013720357217686239438900080128688141,
  1251175566992244230075480831502967115474313721764515883, 393091118850639309900440428500129470947332188811543379986, 1245160026230688467488713835061054876904440423634047017, 392324857926691629493134991153390821908975642347058692114,
  9673970267887332951736435858314458372565930994634526760, 2969248110027757063383897408405694610333386579583893512, 394042968559958853205495967110672494477483377332464975904, 1245160026230688807771080755999518340279047833927618568,
  392324857926691629493134991153390821908975642347058692114, 1724076574563667953856600470729384742573124372505366568, 396156083716127950044692687915259842796122492370375147539, 1245159934552333803618938046016411389110413520474804261,
  392995313033807357221443422348290420446544683465553674258, 1724076574385258929732244543238871448447393007528972294, 392899540922455502753391342270350014822822347857804656659, 147613339335781931872290737812321477539266186186786
]

private theorem localCoverage703 :
    indexedCliqueCoverage localPlan703 localIndex703 4434160539207 35184097130495 localTags703 = true := by decide +kernel

theorem localCovered703 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160539207 x) (upper : packedSubset x 35184097130495)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan703 localIndex703 localIndexSound703
    localCoverage703 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows703 kept (equal rfl ▸ correct) noClique absent

private def localKeys704 : List Nat := []

private def localRows704 : List SemanticReceipt := []

private theorem alignedRows704 :
    localRows704.map SemanticReceipt.core = localKeys704.map (fun c => c % 2^36) := by rfl

private def localPlan704 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide),
  batch1[53]'(by decide), batch2[22]'(by decide), batch3[58]'(by decide), batch3[60]'(by decide), batch4[14]'(by decide), batch6[26]'(by decide),
  batch7[27]'(by decide), batch8[7]'(by decide), batch9[24]'(by decide), batch9[48]'(by decide), batch9[49]'(by decide), batch9[50]'(by decide),
  batch9[56]'(by decide), batch10[19]'(by decide), batch10[46]'(by decide), batch11[34]'(by decide), batch12[24]'(by decide), batch13[15]'(by decide),
  batch13[16]'(by decide), batch13[21]'(by decide), batch13[35]'(by decide), batch14[0]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide),
  batch15[2]'(by decide), batch15[23]'(by decide), batch15[24]'(by decide), batch16[52]'(by decide), batch17[10]'(by decide), batch17[13]'(by decide),
  batch17[55]'(by decide), batch17[61]'(by decide), batch18[16]'(by decide), batch30[32]'(by decide), batch30[35]'(by decide), batch30[36]'(by decide),
  batch31[8]'(by decide), batch31[44]'(by decide), batch32[14]'(by decide), batch32[16]'(by decide), batch32[18]'(by decide), batch32[39]'(by decide),
  batch33[60]'(by decide), batch33[61]'(by decide), batch34[36]'(by decide), batch34[38]'(by decide), batch34[44]'(by decide), batch36[38]'(by decide),
  batch36[49]'(by decide), batch37[54]'(by decide), batch39[15]'(by decide), batch39[23]'(by decide), batch39[39]'(by decide), batch40[14]'(by decide),
  batch40[22]'(by decide), batch42[38]'(by decide), batch42[39]'(by decide), batch47[14]'(by decide), batch47[16]'(by decide), batch50[29]'(by decide),
  batch50[55]'(by decide), batch53[49]'(by decide), batch53[55]'(by decide), batch55[52]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys704.contains
  exactCore := true

private def localIndex704 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩, ⟨4433615537687, 3, [4, 7, 8, 9], 29⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433648829975, 3, [4, 5, 8, 9], 27⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4434160535055, 3, [2, 3, 8, 9], 25⟩, ⟨4434160535063, 3, [3, 4, 8, 9], 27⟩, ⟨4434160535079, 3, [3, 4, 8, 9], 17⟩,
  ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433111959079, 3, [4, 5, 8, 9], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩,
  ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4437918892567, 3, [5, 7, 8], 35⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4438455501351, 3, [3, 7, 8, 9], 21⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩, ⟨4434160543255, 3, [3, 4, 6, 8], 43⟩, ⟨4434160543271, 3, [0, 3, 4, 8], 29⟩,
  ⟨4433087062567, 3, [0, 4, 5, 8], 41⟩, ⟨4433095190055, 3, [0, 4, 6, 8], 35⟩, ⟨4434177312279, 3, [3, 4, 6, 8], 35⟩, ⟨4434177313295, 3, [3, 4, 6, 8], 35⟩, ⟨4434177313319, 3, [3, 4, 6, 8], 35⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩,
  ⟨4434227643927, 3, [3, 4, 6, 8], 27⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4435763022375, 3, [4, 7, 8], 30⟩, ⟨4435796314663, 2, [1, 3, 4, 6, 8], 26⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4437382021671, 2, [1, 3, 5, 7, 8], 25⟩,
  ⟨4437943797287, 3, [3, 6, 7, 8], 35⟩, ⟨4442205473319, 3, [4, 7, 8], 26⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4442750469671, 3, [3, 4, 8, 9], 23⟩, ⟨4441701893671, 3, [4, 6, 7, 8], 33⟩, ⟨4446500177447, 3, [1, 3, 6, 7], 26⟩,
  ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4450266662439, 3, [3, 4, 7, 8], 33⟩, ⟨4451340405271, 3, [2, 3, 7, 8], 25⟩, ⟨4433715939895, 3, [3, 4, 6, 8], 33⟩, ⟨4433715938839, 3, [3, 4, 6, 8], 33⟩, ⟨4433153902135, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433179067943, 3, [3, 4, 6, 8], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound704 : checkSeedIndex localPlan704 localIndex704 = true :=
  index_of_summary_map localPlan704 (by decide +kernel)

private def localTags704 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 398837961075986259656412269034992013625611741710000455713, 3448164658741258348655431389548110597896977300087574566, 3160818821781024973244233435189084057008016210065227813,
  398929345850342985608893563090017002765780178266900135970, 398167492883774495830343433138346284823578501669393403972, 398167492883774489386407394581194877086569083660916621345, 397880192352049265877740367515004315325048898884010774588,
  3160818821779622307883271846162133367376243645327020086, 3065036388863754973618792651075971289098315626012999714, 393665794538940996578473922820660080164598521596236398625, 1724076483108322103158717031467857256943449680194502674,
  398263265084930050950928068193299196514961500470907502611, 3448164658739854662753715037598046617776501062823841824, 2394559359067358662522051919845971876376787588896264204, 394336280337858721281239211359724545615319378838343843866,
  394719415914486150925231476115315710555881905861357604868, 2969248110027757063383897408405770058670994553659723797, 2496386654033573248995803089759777883604121772712067104, 398359076747992951841237786341283057956599728414736252959,
  393085158846917672647655373330067377055820160958213001260, 3448164658739854662753715037577494381932195065804689408, 478910794742118208496448362751047332258608608339562505, 393755625646046499023187150154445637323653359323900411917,
  3448164658739854662753715037631896062261034511010762789, 2394559359067355940268307660775570190415702453693714435, 394432059847638891731070999785758583038391801542361415706, 394527851049499073271813374556431662647455301854408871949,
  2969248110027757063383897408405769652840373132236492822, 2496363270029676359475657987569461984564737875839615008, 397018144611170034525909310735122296372581361481917923359, 392414692047788846272123596505689116787986962592257151021,
  3448164658739854662753715037588374732754907860721340422, 1245160026208381597150462339585748366933124773549838337, 392324866695701453478552500375499818206673760282653949970, 392606253990397082379418389884082981437676983354927091746,
  2490341791983227038813336000347339517900058113866010624, 392707999440983084100313999497187434041024698858023682079, 394336278876312463063844316782438923936023738100259684378, 1163302882298934530052
]

private theorem localCoverage704 :
    indexedCliqueCoverage localPlan704 localIndex704 4434160537095 35184097127999 localTags704 = true := by decide +kernel

theorem localCovered704 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160537095 x) (upper : packedSubset x 35184097127999)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan704 localIndex704 localIndexSound704
    localCoverage704 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows704 kept (equal rfl ▸ correct) noClique absent

private def localKeys705 : List Nat := []

private def localRows705 : List SemanticReceipt := []

private theorem alignedRows705 :
    localRows705.map SemanticReceipt.core = localKeys705.map (fun c => c % 2^36) := by rfl

private def localPlan705 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch1[53]'(by decide), batch4[14]'(by decide), batch5[36]'(by decide), batch8[42]'(by decide),
  batch8[43]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide),
  batch9[24]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch11[34]'(by decide), batch12[5]'(by decide), batch13[14]'(by decide),
  batch13[15]'(by decide), batch13[63]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch15[23]'(by decide),
  batch16[2]'(by decide), batch17[3]'(by decide), batch17[57]'(by decide), batch18[16]'(by decide), batch31[38]'(by decide), batch32[32]'(by decide),
  batch32[33]'(by decide), batch33[11]'(by decide), batch33[39]'(by decide), batch33[61]'(by decide), batch34[44]'(by decide), batch38[54]'(by decide),
  batch41[52]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide), batch54[61]'(by decide), batch55[52]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys705.contains
  exactCore := true

private def localIndex705 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433623665423, 3, [3, 4, 8, 9], 27⟩, ⟨4434152146711, 3, [3, 4, 8, 9], 31⟩,
  ⟨4434152146727, 3, [3, 4, 8, 9], 21⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩,
  ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4434185701143, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩,
  ⟨4450258274087, 3, [3, 4, 7, 8], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4434152154919, 3, [3, 4, 5, 6], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound705 : checkSeedIndex localPlan705 localIndex705 = true :=
  index_of_summary_map localPlan705 (by decide +kernel)

private def localTags705 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3166809608447783389247456571187827781718471140421271585, 395677231473466991140262886052704046348261698404985602082, 394910986626125131216462639847183196728139727699034705954,
  392893602750427491291402702367256073445987421625031725093, 393378453086708678904276902219014880715189715691226140712, 3256601254607680139049144342970379946981235082668609575, 393282658961577614099431059873431239263289695940492197924,
  3448164658739854662753715032651046163324459491512881160, 393091107249235526007021777708498175130327808017906536453, 3256601254607680139049144342970379946981235082668605444, 393186875067247921319349222371687977001382997364970881060,
  3448164658739854662753715032651046163324459491512881159, 392995324816385168791797227024482819439415014603054256132, 3448164658739854662753715032651046163324459491512877061, 392995324816385168791792034648394913171701687459076116484,
  63
]

private theorem localCoverage705 :
    indexedCliqueCoverage localPlan705 localIndex705 4434160537351 35184097128255 localTags705 = true := by decide +kernel

theorem localCovered705 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160537351 x) (upper : packedSubset x 35184097128255)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan705 localIndex705 localIndexSound705
    localCoverage705 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows705 kept (equal rfl ▸ correct) noClique absent

private def localKeys706 : List Nat := []

private def localRows706 : List SemanticReceipt := []

private theorem alignedRows706 :
    localRows706.map SemanticReceipt.core = localKeys706.map (fun c => c % 2^36) := by rfl

private def localPlan706 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide),
  batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch4[14]'(by decide), batch5[47]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[63]'(by decide), batch8[42]'(by decide), batch8[50]'(by decide),
  batch9[13]'(by decide), batch9[24]'(by decide), batch9[49]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[34]'(by decide),
  batch13[12]'(by decide), batch13[15]'(by decide), batch13[16]'(by decide), batch13[63]'(by decide), batch14[21]'(by decide), batch14[51]'(by decide),
  batch14[53]'(by decide), batch17[3]'(by decide), batch20[43]'(by decide), batch23[10]'(by decide), batch25[22]'(by decide), batch25[24]'(by decide),
  batch27[58]'(by decide), batch28[0]'(by decide), batch30[35]'(by decide), batch31[36]'(by decide), batch32[33]'(by decide), batch33[39]'(by decide),
  batch33[61]'(by decide), batch34[43]'(by decide), batch38[54]'(by decide), batch40[22]'(by decide), batch40[32]'(by decide), batch41[50]'(by decide),
  batch46[58]'(by decide), batch49[43]'(by decide), batch50[5]'(by decide), batch50[31]'(by decide), batch52[15]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys706.contains
  exactCore := true

private def localIndex706 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩, ⟨4434152146711, 3, [3, 4, 8, 9], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4434160535063, 3, [3, 4, 8, 9], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩,
  ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442205211279, 3, [3, 4, 7, 8], 33⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434152146599, 3, [3, 4, 8, 9], 31⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434160543255, 3, [3, 4, 6, 8], 43⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩,
  ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4450795144855, 3, [3, 4, 7, 8], 33⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩,
  ⟨4433690774199, 3, [3, 4, 6, 8], 31⟩, ⟨4434185701031, 3, [3, 5, 6, 8], 39⟩, ⟨4434219255463, 3, [3, 4, 6, 8], 31⟩, ⟨4434227644055, 3, [3, 4, 6, 8], 31⟩, ⟨4442742081191, 3, [3, 4, 7, 8], 33⟩
]

private theorem localIndexSound706 : checkSeedIndex localPlan706 localIndex706 = true :=
  index_of_summary_map localPlan706 (by decide +kernel)

private def localTags706 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 395767026043432978171154300288445311480130022858461085728, 1245160026632105964435092242261976402448032202100772873, 392324874003209640133067091393923981788088858562316664850,
  1724076575188088479117513948711111491700233098179252270, 396730769544153365073363843658715030204433354794747822099, 1245159934552330741072443223023590886389711332326445085, 393091094005111475275090819037487314770520854660690149394,
  1724076574385258929680321653879267650320036979873157127, 392995323354882145469566636569825634652446516563272007699, 1724076483108308491806921838536322198854714554200952860, 392995311662869046822343290940346972922182359315811663891,
  383128271127725653228962295140546160171726230311735324, 3256601254607680139049144342970379946981235082671292421, 394048930116594278196219689912089183993233233761903312932, 3256601254607680139049144342970379946981235082668609573,
  393378450163370894765941286117247248117500926309314854948, 3065036388862362857052744223633632370134420636310573073, 392803771643701084841057168089987380068402598108310143009, 3160818821779622307883271846162057882137283572122456068,
  392707976056778485608086817814934117025752650831613919266, 3160818821779622307883271846162057882137265992823279619, 392707976056778485267804450893995653562375791600032022562, 335277002755
]

private theorem localCoverage706 :
    indexedCliqueCoverage localPlan706 localIndex706 4434160537223 35184097128383 localTags706 = true := by decide +kernel

theorem localCovered706 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160537223 x) (upper : packedSubset x 35184097128383)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan706 localIndex706 localIndexSound706
    localCoverage706 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows706 kept (equal rfl ▸ correct) noClique absent

private def localKeys707 : List Nat := []

private def localRows707 : List SemanticReceipt := []

private theorem alignedRows707 :
    localRows707.map SemanticReceipt.core = localKeys707.map (fun c => c % 2^36) := by rfl

private def localPlan707 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch1[53]'(by decide), batch2[42]'(by decide), batch2[43]'(by decide), batch2[44]'(by decide),
  batch2[47]'(by decide), batch2[55]'(by decide), batch3[10]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch4[14]'(by decide),
  batch5[35]'(by decide), batch5[60]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch8[41]'(by decide), batch8[48]'(by decide),
  batch8[49]'(by decide), batch8[50]'(by decide), batch9[24]'(by decide), batch9[56]'(by decide), batch10[0]'(by decide), batch10[53]'(by decide),
  batch12[4]'(by decide), batch12[5]'(by decide), batch12[24]'(by decide), batch13[15]'(by decide), batch13[16]'(by decide), batch13[63]'(by decide),
  batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch15[23]'(by decide), batch15[24]'(by decide), batch15[60]'(by decide),
  batch16[1]'(by decide), batch17[1]'(by decide), batch17[57]'(by decide), batch17[61]'(by decide), batch25[21]'(by decide), batch26[6]'(by decide),
  batch32[31]'(by decide), batch33[39]'(by decide), batch33[61]'(by decide), batch38[52]'(by decide), batch46[56]'(by decide), batch50[3]'(by decide),
  batch50[30]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys707.contains
  exactCore := true

private def localIndex707 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276639, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276655, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276663, 3, [3, 4, 8, 9], 24⟩,
  ⟨4433615276879, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615275607, 3, [3, 4, 8, 9], 27⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433623665231, 3, [3, 4, 8, 9], 27⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433078404711, 3, [3, 4, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4450795145807, 3, [3, 4, 7, 8], 33⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩, ⟨4433648830039, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433111959143, 3, [3, 5, 6, 8], 35⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4434227644943, 3, [3, 4, 6, 8], 35⟩, ⟨4441668339303, 3, [3, 4, 7, 8], 33⟩, ⟨4433690774135, 3, [3, 4, 6, 8], 39⟩, ⟨4434219255399, 3, [3, 4, 6, 8], 31⟩,
  ⟨4434219255383, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound707 : checkSeedIndex localPlan707 localIndex707 = true :=
  index_of_summary_map localPlan707 (by decide +kernel)

private def localTags707 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 3448164658741252904298517504525918232331313991135526943, 484916104323192680710746718154268041851206280427999248, 393085158846917672647655373330067377055820160957945085965,
  1251149259717459993074174532339621526633237442245890048, 392324852080685080169523318338651491043843563723328520210, 478910794028494021861102214359873490490062280786382883, 393468282732134144862244960086854954351724845738490986509,
  1251169720762679968095081034605654447939331958470086695, 392516412561791678945915193513360446975512886457668927506, 1245160026186083574158944194586272500279002764490641444, 392324849157681805507717481931281825611277524411463434258,
  287435080016860437786559884755643644566720741864509475, 3160818821779622307883271846162057882137266168646664196, 395868743725330374271548987375714055710610145198507032610, 1819864762097626385902039761565306946965833333312327725,
  395389887098008388268610833726712750494911875891706003480, 2298771080231360433241606846625606292542657851651723293, 395102542723374920157577625676860490004903550302618779673, 1819864762097626364566892682885864462774953722327535639,
  395485669531661571290140578457095907902782489616465854488, 1724076483106940216487417673216897747839412168853884955, 395677178859428953814867459484143085430060449502644928531, 144690380653422930343015508681390157700599165685793
]

private theorem localCoverage707 :
    indexedCliqueCoverage localPlan707 localIndex707 4434160537159 35184097128447 localTags707 = true := by decide +kernel

theorem localCovered707 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160537159 x) (upper : packedSubset x 35184097128447)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan707 localIndex707 localIndexSound707
    localCoverage707 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows707 kept (equal rfl ▸ correct) noClique absent

private def localKeys708 : List Nat := []

private def localRows708 : List SemanticReceipt := []

private theorem alignedRows708 :
    localRows708.map SemanticReceipt.core = localKeys708.map (fun c => c % 2^36) := by rfl

private def localPlan708 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group9_sharedEarTable
  accepted := localKeys708.contains
  exactCore := true

private def localIndex708 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound708 : checkSeedIndex localPlan708 localIndex708 = true :=
  index_of_summary_map localPlan708 (by decide +kernel)

private def localTags708 : Array Nat :=
  #[
  87
]

private theorem localCoverage708 :
    indexedCliqueCoverage localPlan708 localIndex708 4434160541191 35184097132543 localTags708 = true := by decide +kernel

theorem localCovered708 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160541191 x) (upper : packedSubset x 35184097132543)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan708 localIndex708 localIndexSound708
    localCoverage708 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows708 kept (equal rfl ▸ correct) noClique absent

private def localKeys709 : List Nat := [4434160665103, 4434160665111, 4434160665119, 4434160665127, 4434160665135, 4434160665143, 4434161189415, 4709038572071]

private def localRows709 : List SemanticReceipt := [(ofCompact SevenBitmap.row611 SevenBitmap.bank611 SevenBitmap.checked611), (ofCompact SevenBitmap.row612 SevenBitmap.bank612 SevenBitmap.checked612), (ofCompact SevenBitmap.row613 SevenBitmap.bank613 SevenBitmap.checked613), (ofCompact SevenBitmap.row614 SevenBitmap.bank614 SevenBitmap.checked614), (ofCompact SevenBitmap.row615 SevenBitmap.bank615 SevenBitmap.checked615), (ofCompact SevenBitmap.row616 SevenBitmap.bank616 SevenBitmap.checked616), (ofCompact SevenBitmap.row635 SevenBitmap.bank635 SevenBitmap.checked635), (ofCompact SevenBitmap.row614 SevenBitmap.bank614 SevenBitmap.checked614)]

private theorem alignedRows709 :
    localRows709.map SemanticReceipt.core = localKeys709.map (fun c => c % 2^36) := by rfl

private def localPlan709 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide), batch1[53]'(by decide),
  batch1[54]'(by decide), batch1[55]'(by decide), batch1[62]'(by decide), batch2[1]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide),
  batch2[9]'(by decide), batch2[10]'(by decide), batch2[18]'(by decide), batch2[22]'(by decide), batch2[27]'(by decide), batch7[44]'(by decide),
  batch8[16]'(by decide), batch9[56]'(by decide), batch9[57]'(by decide), batch9[58]'(by decide), batch10[7]'(by decide), batch10[8]'(by decide),
  batch10[9]'(by decide), batch10[11]'(by decide), batch10[27]'(by decide), batch10[43]'(by decide), batch10[44]'(by decide), batch10[45]'(by decide),
  batch10[46]'(by decide), batch11[38]'(by decide), batch12[16]'(by decide), batch12[17]'(by decide), batch13[20]'(by decide), batch13[59]'(by decide),
  batch13[62]'(by decide), batch14[0]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch15[0]'(by decide), batch15[21]'(by decide),
  batch15[23]'(by decide), batch15[24]'(by decide), batch16[51]'(by decide), batch17[10]'(by decide), batch17[12]'(by decide), batch17[13]'(by decide),
  batch17[61]'(by decide), batch18[21]'(by decide), batch18[24]'(by decide), batch18[36]'(by decide), batch18[52]'(by decide), batch19[0]'(by decide),
  batch19[1]'(by decide), batch19[2]'(by decide), batch26[42]'(by decide), batch29[23]'(by decide), batch29[28]'(by decide), batch29[56]'(by decide),
  batch30[32]'(by decide), batch31[8]'(by decide), batch31[11]'(by decide), batch31[12]'(by decide), batch31[13]'(by decide), batch31[29]'(by decide),
  batch31[30]'(by decide), batch32[22]'(by decide), batch32[26]'(by decide), batch32[27]'(by decide), batch32[28]'(by decide), batch32[39]'(by decide),
  batch32[55]'(by decide), batch32[63]'(by decide), batch33[18]'(by decide), batch33[19]'(by decide), batch33[32]'(by decide), batch33[44]'(by decide),
  batch33[50]'(by decide), batch34[24]'(by decide), batch34[58]'(by decide), batch34[63]'(by decide), batch35[8]'(by decide), batch35[23]'(by decide),
  batch35[35]'(by decide), batch36[38]'(by decide), batch36[44]'(by decide), batch36[59]'(by decide), batch39[15]'(by decide), batch39[25]'(by decide),
  batch39[27]'(by decide), batch39[36]'(by decide), batch39[50]'(by decide), batch40[22]'(by decide), batch42[17]'(by decide), batch42[47]'(by decide),
  batch42[48]'(by decide), batch42[61]'(by decide), batch43[24]'(by decide), batch43[26]'(by decide), batch43[55]'(by decide), batch48[52]'(by decide),
  batch49[9]'(by decide), batch49[10]'(by decide), batch49[11]'(by decide), batch50[18]'(by decide), batch50[48]'(by decide), batch50[49]'(by decide),
  batch51[24]'(by decide), batch51[48]'(by decide), batch53[49]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide), batch53[55]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys709.contains
  exactCore := true

private def localIndex709 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩,
  ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩,
  ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4434160542231, 3, [0, 3, 4, 8], 31⟩, ⟨4434160542247, 3, [0, 3, 4, 8], 21⟩, ⟨4434169053711, 3, [4, 5, 8, 9], 23⟩, ⟨4434169053719, 3, [4, 5, 8, 9], 23⟩,
  ⟨4434169053735, 3, [4, 5, 8, 9], 15⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4434219385367, 3, [3, 6, 7, 8], 27⟩, ⟨4434219385383, 3, [3, 7, 8, 9], 21⟩,
  ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435771277847, 3, [0, 4, 8], 26⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4436299760151, 3, [5, 7, 8], 32⟩, ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4438447637031, 3, [3, 5, 7, 9], 27⟩,
  ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501351, 3, [3, 7, 8, 9], 21⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442230374935, 3, [4, 6, 7, 8], 39⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩,
  ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩,
  ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4707956834855, 3, [3, 5, 7, 9], 21⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨5533127033359, 3, [5, 8, 9], 23⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨22025264579087, 3, [7, 8, 9], 23⟩,
  ⟨22026338320919, 3, [0, 7, 8, 9], 19⟩, ⟨22026338320935, 3, [3, 4, 7, 9], 19⟩, ⟨4433657872919, 3, [3, 5, 6, 8], 29⟩, ⟨4434152546839, 3, [4, 5, 7, 8], 47⟩, ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩, ⟨4434153062951, 3, [3, 4, 5, 7], 31⟩,
  ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩, ⟨4433087062567, 3, [0, 4, 5, 8], 41⟩, ⟨4433087185423, 3, [5, 6, 7, 8], 35⟩, ⟨4434160927255, 3, [4, 5, 7, 8], 31⟩, ⟨4434160927271, 3, [5, 7, 8, 9], 25⟩, ⟨4433087447567, 3, [3, 5, 7, 8], 29⟩,
  ⟨4434161189399, 3, [3, 5, 7, 8], 21⟩, ⟨4434177319463, 3, [1, 3, 4, 8], 31⟩, ⟨4433104093711, 3, [5, 6, 7, 8], 39⟩, ⟨4434177835543, 3, [3, 4, 5, 8], 31⟩, ⟨4433104093735, 3, [3, 4, 5, 8], 31⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩,
  ⟨4433112351271, 3, [3, 5, 6, 7], 31⟩, ⟨4434186355239, 3, [3, 5, 6, 7], 29⟩, ⟨4433120477711, 3, [3, 6, 7, 8], 35⟩, ⟨4434194219543, 3, [3, 6, 7, 8], 35⟩, ⟨4433128866343, 3, [3, 6, 7, 8], 31⟩, ⟨4433145651751, 2, [3, 4, 6, 7, 8], 27⟩,
  ⟨4433146167847, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4435226026535, 3, [0, 4, 7], 32⟩, ⟨4435226280487, 3, [4, 5, 7], 30⟩, ⟨4435234406951, 3, [0, 3, 7], 26⟩, ⟨4435259572775, 2, [1, 3, 5, 7], 26⟩,
  ⟨4435293127175, 3, [3, 4, 7], 33⟩, ⟨4437382021671, 2, [1, 3, 5, 7, 8], 25⟩, ⟨4437398536743, 3, [3, 6, 7, 8], 31⟩, ⟨4437415313959, 3, [0, 3, 5, 8], 39⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4442750476839, 3, [0, 3, 4, 8], 29⟩,
  ⟨4441676857895, 3, [3, 4, 7, 9], 23⟩, ⟨4441693504039, 2, [0, 3, 4, 6, 8], 24⟩, ⟨4441735578151, 3, [3, 4, 6, 7], 29⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4451332153895, 3, [1, 3, 4, 7], 25⟩, ⟨4450266923559, 3, [1, 5, 7, 8], 25⟩,
  ⟨4451340927511, 3, [3, 5, 7, 8], 25⟩, ⟨4450325512743, 2, [1, 3, 6, 7, 8], 23⟩, ⟨4454553764391, 3, [0, 3, 5, 7], 35⟩, ⟨4454561628711, 3, [1, 3, 7, 8], 29⟩, ⟨4458856596007, 3, [0, 3, 7, 8], 28⟩, ⟨4433087185463, 3, [5, 6, 7, 8], 33⟩,
  ⟨4433087447583, 3, [3, 5, 7, 8], 33⟩, ⟨4433087447599, 3, [3, 5, 7, 8], 33⟩, ⟨4434161189431, 3, [3, 5, 7, 8], 33⟩, ⟨4433145643575, 3, [3, 6, 7, 8], 39⟩, ⟨4433162420759, 3, [2, 3, 6, 8], 29⟩, ⟨4434236162599, 3, [3, 6, 7, 8], 31⟩,
  ⟨4436300153383, 3, [0, 3, 4, 5], 30⟩, ⟨4437373379111, 3, [0, 6, 7], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound709 : checkSeedIndex localPlan709 localIndex709 = true :=
  index_of_summary_map localPlan709 (by decide +kernel)

private def localTags709 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 397586880574952242663870824788450554330788116471425925153, 72416481000257959132423716350857303790325788867872359494, 3166904605362916720357815338170946377676575425967359047,
  3160818821781035181891782167202139507051186109097967650, 3543948553069548485272553862907739278998632435424690210, 3160818821779622329457595204489107765690975251871891494, 400274792633651684236279375114633366113338685232456663074,
  3831295851576018959288342646390428755272122105245274191, 392803910418607003773859464061309693562023003820183453737, 3160818821779622307883271851182804010742103084896030766, 104790449301049861265243797299407585293126032171022417954,
  395671245072128860117449499705603660250195364471959913543, 2969248110027757063384226051848175634465590901580369925, 399221118644471310344353320388482462914822045246423105568, 3448164658739854662753715032651046163324459491784331289,
  397880239121551228662411961411569234893970679814954483749, 3256601254607680139049144342970379946981235082668609597, 102774549031621998858986757648525382317432811876772020260, 2400620297901936102769831299809656334036459452056604686,
  395485666608702897459248118346831284736018311898413858842, 398640456644102758920791920050486357452078980892749533290, 394234504287529597347243130261380322522738574622342516744, 3448164658739854662753715032651046163324459491512881209,
  393565579303785736590145876808994605267175317283277242405, 2490341884465840438139253943270965560946227470739247215, 402381895080963967429670187629442295895309646115981230111, 2490341791983227017628437837893517659921859471773011985,
  4214425582865943753947872057650424778259874019039772703, 395773021214739868965861604437007409581802740636370403375, 396922363548810581369947968882744574771511133047935930400, 1251166798919066855795904067794246615393606208770936876,
  3639730985919905678927973802494165374348972149657763858, 393282818265277355904310511472580010117461864103660748839, 3065036388862362878580332156466747360781661686603255814, 402190393059766754291194914620648056856021584537171656737,
  3160818821779622307883271846162057882137265992822362174, 105652475119783649086264531094809968776345533615385608226, 399412676201481880589551026849683953793951033823828247632, 395581453425210736648344524776216172810263812643955015705,
  4996349044849110975549202436128
]

private theorem localCoverage709 :
    indexedCliqueCoverage localPlan709 localIndex709 4434160665095 35184097255999 localTags709 = true := by decide +kernel

theorem localCovered709 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160665095 x) (upper : packedSubset x 35184097255999)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan709 localIndex709 localIndexSound709
    localCoverage709 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows709 kept (equal rfl ▸ correct) noClique absent

private def localKeys710 : List Nat := [4434160665383]

private def localRows710 : List SemanticReceipt := [(ofCompact SevenBitmap.row617 SevenBitmap.bank617 SevenBitmap.checked617)]

private theorem alignedRows710 :
    localRows710.map SemanticReceipt.core = localKeys710.map (fun c => c % 2^36) := by rfl

private def localPlan710 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch2[22]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch9[1]'(by decide),
  batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[46]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide),
  batch10[27]'(by decide), batch10[43]'(by decide), batch10[45]'(by decide), batch12[5]'(by decide), batch12[6]'(by decide), batch12[50]'(by decide),
  batch13[59]'(by decide), batch13[62]'(by decide), batch14[0]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide),
  batch15[21]'(by decide), batch15[23]'(by decide), batch17[2]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide), batch17[57]'(by decide),
  batch18[15]'(by decide), batch18[24]'(by decide), batch18[26]'(by decide), batch18[54]'(by decide), batch29[42]'(by decide), batch29[43]'(by decide),
  batch30[34]'(by decide), batch31[63]'(by decide), batch33[11]'(by decide), batch33[12]'(by decide), batch33[50]'(by decide), batch34[24]'(by decide),
  batch35[23]'(by decide), batch35[30]'(by decide), batch36[59]'(by decide), batch39[22]'(by decide), batch39[50]'(by decide), batch40[22]'(by decide),
  batch42[52]'(by decide), batch43[24]'(by decide), batch43[26]'(by decide), batch43[55]'(by decide), batch49[10]'(by decide), batch49[14]'(by decide),
  batch49[38]'(by decide), batch50[15]'(by decide), batch51[24]'(by decide), batch51[29]'(by decide), batch53[20]'(by decide), batch53[49]'(by decide),
  batch53[54]'(by decide), batch55[52]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys710.contains
  exactCore := true

private def localIndex710 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276759, 3, [3, 7, 8, 9], 23⟩,
  ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433086792463, 3, [2, 3, 8, 9], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩,
  ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4434219385383, 3, [3, 7, 8, 9], 21⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4436299629335, 3, [2, 3, 7, 8], 33⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩,
  ⟨4438447637031, 3, [3, 5, 7, 9], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501351, 3, [3, 7, 8, 9], 21⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩,
  ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩,
  ⟨4709030052647, 3, [3, 4, 7, 9], 18⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨22025264448295, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4433079059215, 3, [3, 5, 7, 8], 31⟩, ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434160542503, 3, [0, 3, 4, 8], 33⟩, ⟨4433095705383, 3, [3, 4, 5, 8], 31⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4434194088727, 3, [3, 5, 6, 8], 35⟩, ⟨4433146167847, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩,
  ⟨4435259572775, 2, [1, 3, 5, 7], 26⟩, ⟨4435292996391, 2, [1, 3, 4, 5, 6], 26⟩, ⟨4437415313959, 3, [0, 3, 5, 8], 39⟩, ⟨4442750468903, 3, [3, 4, 7, 9], 23⟩, ⟨4441735578151, 3, [3, 4, 6, 7], 29⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩,
  ⟨4450325381927, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4454553764391, 3, [0, 3, 5, 7], 35⟩, ⟨4454561628711, 3, [1, 3, 7, 8], 29⟩, ⟨4458856596007, 3, [0, 3, 7, 8], 28⟩, ⟨4433087447599, 3, [3, 5, 7, 8], 33⟩, ⟨4434161189671, 3, [3, 5, 7, 9], 23⟩,
  ⟨4433103700743, 3, [3, 5, 6, 8], 31⟩, ⟨4434219385623, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4436300153383, 3, [0, 3, 4, 5], 30⟩, ⟨4435234407175, 3, [0, 3, 7], 30⟩, ⟨4450267185959, 3, [1, 3, 7, 8], 25⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩,
  ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound710 : checkSeedIndex localPlan710 localIndex710 = true :=
  index_of_summary_map localPlan710 (by decide +kernel)

private def localTags710 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395479699206261645483628097626118879203312350178423472161, 397976009862119830558368297040959877881347483249637000262, 3639730985919905678928299831298479863006211389898625025,
  3448164658739854662754042012256175096045695543183151124, 3543948553069548485033704325230337365071861688096391205, 2969248201774424114344409155414687439738270374265552934, 395006713522002471477025700599050683862481072131921739808,
  3448164658739854662753715032651046164487250311545229356, 397688647948419603680908991546584773860567104967780929589, 2490341791983227017628437837893593808066758770877009960, 397592821669851112009177275206258441265764149244838543391,
  2969248110027757063383897408405769394587363578265407527, 396060383127526776269114046628906035622574495733651669024, 2490341791983227017628437837893517659906096469345767435, 393570019413621118596040301145227059095092169212866592799,
  2969248110027757063383897408405769376140338025284112422, 395964540773131590252925865415030209391415910310835453984, 2969248110027757063383897408405693855169255713193332746, 395964540773131589572340362385717934154545982537969238048,
  1163298660191465312266
]

private theorem localCoverage710 :
    indexedCliqueCoverage localPlan710 localIndex710 4434160665351 35184097256255 localTags710 = true := by decide +kernel

theorem localCovered710 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160665351 x) (upper : packedSubset x 35184097256255)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan710 localIndex710 localIndexSound710
    localCoverage710 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows710 kept (equal rfl ▸ correct) noClique absent

private def localKeys711 : List Nat := []

private def localRows711 : List SemanticReceipt := []

private theorem alignedRows711 :
    localRows711.map SemanticReceipt.core = localKeys711.map (fun c => c % 2^36) := by rfl

private def localPlan711 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch1[62]'(by decide), batch3[55]'(by decide), batch5[47]'(by decide), batch5[59]'(by decide),
  batch5[61]'(by decide), batch8[50]'(by decide), batch9[1]'(by decide), batch9[13]'(by decide), batch9[44]'(by decide), batch10[27]'(by decide),
  batch10[43]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide), batch12[49]'(by decide), batch12[50]'(by decide),
  batch13[20]'(by decide), batch13[59]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[52]'(by decide), batch14[53]'(by decide),
  batch15[21]'(by decide), batch15[59]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide), batch23[49]'(by decide), batch26[34]'(by decide),
  batch28[0]'(by decide), batch28[27]'(by decide), batch29[15]'(by decide), batch29[26]'(by decide), batch29[40]'(by decide), batch29[43]'(by decide),
  batch31[0]'(by decide), batch31[1]'(by decide), batch31[36]'(by decide), batch31[54]'(by decide), batch33[12]'(by decide), batch33[19]'(by decide),
  batch33[43]'(by decide), batch34[43]'(by decide), batch36[59]'(by decide), batch38[50]'(by decide), batch40[22]'(by decide), batch41[50]'(by decide),
  batch42[36]'(by decide), batch46[38]'(by decide), batch47[55]'(by decide), batch49[13]'(by decide), batch50[17]'(by decide), batch53[49]'(by decide),
  batch55[21]'(by decide), batch56[54]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys711.contains
  exactCore := true

private def localIndex711 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276759, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩,
  ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩,
  ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4438447637031, 3, [3, 5, 7, 9], 27⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4433623802519, 2, [3, 4, 5, 6, 8], 32⟩, ⟨4433657348751, 3, [3, 5, 6, 8], 31⟩,
  ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276663, 3, [3, 7, 8, 9], 31⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152669863, 3, [3, 4, 5, 9], 23⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434160665239, 3, [3, 7, 8, 9], 21⟩, ⟨4434160665255, 3, [3, 7, 8, 9], 23⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434169053847, 3, [3, 4, 5, 8], 39⟩, ⟨4434194088727, 3, [3, 5, 6, 8], 35⟩, ⟨4434194219543, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4437415313959, 3, [0, 3, 5, 8], 39⟩, ⟨4442742080167, 3, [3, 7, 8, 9], 31⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩,
  ⟨4451340403351, 3, [3, 5, 7, 8], 25⟩, ⟨4433682514839, 3, [3, 4, 5, 6, 8], 41⟩, ⟨4434152800951, 3, [3, 5, 7, 8], 41⟩, ⟨4434161189527, 3, [3, 5, 7, 8], 33⟩, ⟨4434219385495, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩,
  ⟨4434186355367, 3, [3, 5, 7, 8], 33⟩, ⟨4441668862503, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound711 : checkSeedIndex localPlan711 localIndex711 = true :=
  index_of_summary_map localPlan711 (by decide +kernel)

private def localTags711 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 397401246574306569904782578349180962509410763051257364512, 3065036388863764501519874061263832073941443489195753505, 397113941658635346851389154380275939347182549577817522209,
  396054368957345332310724670695171101099081485707006447665, 396922403101056853843757534580206397486462125404421689351, 2969248110027757063383897408405693855178544524863213628, 394336280337791816323384684048523082006640522235429847072,
  2490341791983227017628437842880412334375550508564680762, 396922359255383304203894204226152107964928768223203033119, 2394559359065967566777140790246541498099544230751572015, 392708000902596217330569748585697462955336758285129678874,
  2490341791983227017628437842840517634749529901129469970, 394048908193690601480678836926649861653259973682912034847, 2490341791983227017628437837893593162429027354318934051, 394048908193690600800114102609403959640924733258111909919,
  1724076484021246247956089747844748258072027438497599523, 397401246574306569904782252241142441006518603066868498451, 3160818821779622329270669106095950598662313462525591586, 397018185533438879416598488591768761759698646543167127586,
  396054370418891571472312209442170210704722358624066474032, 484943872965813860832959562392537763749301607545114683, 393659844674742380969539753465248742999677188128763936781, 7476921163517268419236814902832928671382174634390589440,
  3256601254607680139049144342970379946981235082668605444, 392516465266459944758097531539745552549266333899722588196, 3448164658739854662753715032651046163324459491512881153, 392420628758918724813537404852498612248594658238266740752,
  3448164658739854662753715032651046163324459491512877061, 392420628758918724813537404852498612248594095288312926224, 78
]

private theorem localCoverage711 :
    indexedCliqueCoverage localPlan711 localIndex711 4434160665223 35184097256383 localTags711 = true := by decide +kernel

theorem localCovered711 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160665223 x) (upper : packedSubset x 35184097256383)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan711 localIndex711 localIndexSound711
    localCoverage711 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows711 kept (equal rfl ▸ correct) noClique absent

private def localKeys712 : List Nat := []

private def localRows712 : List SemanticReceipt := []

private theorem alignedRows712 :
    localRows712.map SemanticReceipt.core = localKeys712.map (fun c => c % 2^36) := by rfl

private def localPlan712 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[60]'(by decide), batch8[48]'(by decide),
  batch8[49]'(by decide), batch8[62]'(by decide), batch9[1]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[20]'(by decide),
  batch9[42]'(by decide), batch9[43]'(by decide), batch9[46]'(by decide), batch9[56]'(by decide), batch10[0]'(by decide), batch10[1]'(by decide),
  batch10[43]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide), batch12[16]'(by decide), batch12[50]'(by decide),
  batch13[20]'(by decide), batch13[62]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch15[21]'(by decide),
  batch15[23]'(by decide), batch15[24]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[10]'(by decide),
  batch17[57]'(by decide), batch17[61]'(by decide), batch29[39]'(by decide), batch30[63]'(by decide), batch31[53]'(by decide), batch33[9]'(by decide),
  batch33[11]'(by decide), batch33[18]'(by decide), batch33[50]'(by decide), batch34[24]'(by decide), batch36[46]'(by decide), batch40[11]'(by decide),
  batch40[22]'(by decide), batch46[37]'(by decide), batch47[54]'(by decide), batch49[12]'(by decide), batch50[16]'(by decide), batch55[22]'(by decide),
  batch56[54]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys712.contains
  exactCore := true

private def localIndex712 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4434152276759, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669799, 3, [3, 4, 5, 9], 25⟩,
  ⟨4434160534103, 3, [0, 3, 8, 9], 36⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433086792463, 3, [2, 3, 8, 9], 35⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩,
  ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩,
  ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩,
  ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4434152800855, 3, [3, 5, 7, 8], 35⟩, ⟨4433086923343, 3, [3, 7, 8, 9], 25⟩, ⟨4433095311951, 3, [3, 4, 5, 8], 39⟩, ⟨4434194088535, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4433120477711, 3, [3, 6, 7, 8], 35⟩, ⟨4433146167847, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4445963305575, 3, [3, 7, 8], 26⟩,
  ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4433682514519, 3, [3, 5, 6, 8], 39⟩, ⟨4433079059055, 3, [3, 5, 7, 8], 37⟩, ⟨4433087447631, 3, [3, 5, 7, 8], 37⟩, ⟨4433145643623, 3, [3, 6, 7, 8], 39⟩, ⟨4433112613479, 3, [3, 5, 7, 8], 33⟩,
  ⟨4441668862503, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound712 : checkSeedIndex localPlan712 localIndex712 = true :=
  index_of_summary_map localPlan712 (by decide +kernel)

private def localTags712 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 395485618378411558019270031325468289370086653899246207008, 3065036388863765862498764739955184727807910730088448033, 396730817773285068804478916200885293777460265709138477089,
  392989377875613554594007976640870482731844007342379962388, 396539236832203689246510704114877775112295219228556988417, 2969248110027757063383897408405693855169818680324263989, 396251936301192093008610222169052305520374588245874376736,
  3065036388862362857052744223633632371286515304144179204, 392708028671595647030940936654730437075588607010626732065, 2969248110027757063383897408405693854016615666380116006, 396443452937316474433787317964450034050298187372449300512,
  3065036388862362857052744223633632371290174504612073512, 393857403249557015575648643470557921907479110869057667105, 3065036388862362857052744223633632370134438233055498290, 392708028670904323929786487258114667294873577585280942113,
  2298771080231360412176133651123203738453581327356858406, 3448164750085090264899714635481650570291802902302949401, 397305484602636633675689877786909254732633263993914462221, 393564063703439656733574274762401091562257607792489594906,
  3160818821779622307883271851110267318900668707100495873, 395485618378500761000063829299544847365648472825781288994, 2298771080231360411963574003436023743291328816301215792, 394527848126473485614680144450145520608530460111686729753,
  2394559359065967566777465076066263687140789932094722067, 394144716933637333908577839271468829301275564812193955866, 2298771080231360411963249405644531155931395778666893361, 394719412992129610124374198417127939772851189058467659801,
  1819864762097626364945929323592794932092180095166451733, 394815196885678769315147166664230740255704219480162369560, 26223020610199773331242184601005762744343
]

private theorem localCoverage712 :
    indexedCliqueCoverage localPlan712 localIndex712 4434160665159 35184097256319 localTags712 = true := by decide +kernel

theorem localCovered712 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160665159 x) (upper : packedSubset x 35184097256319)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan712 localIndex712 localIndexSound712
    localCoverage712 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows712 kept (equal rfl ▸ correct) noClique absent

private def localKeys713 : List Nat := []

private def localRows713 : List SemanticReceipt := []

private theorem alignedRows713 :
    localRows713.map SemanticReceipt.core = localKeys713.map (fun c => c % 2^36) := by rfl

private def localPlan713 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide),
  batch8[48]'(by decide), batch8[62]'(by decide), batch9[10]'(by decide), batch9[20]'(by decide), batch9[42]'(by decide), batch9[43]'(by decide),
  batch9[44]'(by decide), batch10[0]'(by decide), batch10[43]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide),
  batch12[49]'(by decide), batch13[20]'(by decide), batch14[51]'(by decide), batch14[52]'(by decide), batch14[53]'(by decide), batch15[60]'(by decide),
  batch17[1]'(by decide), batch26[34]'(by decide), batch29[39]'(by decide), batch29[40]'(by decide), batch33[9]'(by decide), batch33[43]'(by decide),
  batch36[46]'(by decide), batch40[22]'(by decide), batch46[37]'(by decide), batch55[21]'(by decide), batch56[54]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys713.contains
  exactCore := true

private def localIndex713 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669799, 3, [3, 4, 5, 9], 25⟩, ⟨4434160534103, 3, [0, 3, 8, 9], 36⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩,
  ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩,
  ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4433657348751, 3, [3, 5, 6, 8], 31⟩, ⟨4434152800855, 3, [3, 5, 7, 8], 35⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4434194088535, 3, [3, 5, 6, 8], 35⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩,
  ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4433682514519, 3, [3, 5, 6, 8], 39⟩, ⟨4434186355367, 3, [3, 5, 7, 8], 33⟩, ⟨4441668862503, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound713 : checkSeedIndex localPlan713 localIndex713 = true :=
  index_of_summary_map localPlan713 (by decide +kernel)

private def localTags713 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 395198284233732035295730656473724726001387881301165539360, 3065036388863760077714103182291658523906235248077307937, 395773003675872782107616846120461293885208249990585122849,
  393755625646046499023187150154445637323653376916356010007, 395677212474726229538393105003851800077064316567651487751, 2969248110027757063383897408405693855171789022341304359, 395581453425612158569008726766243864039729098206165925920,
  3065036388862362857052744223633632371288204179773853707, 393282704268596684284295386699640146412304516682422026273, 2969248110027757063383897408405693854016615692150312992, 395294084204268918697952896696512904204262496056178180128,
  3065036388862362857052744223633632371286233824872173571, 392612233084628428953271466043471086921810009500275572769, 1309739957453381046305
]

private theorem localCoverage713 :
    indexedCliqueCoverage localPlan713 localIndex713 4434160665287 35184097256447 localTags713 = true := by decide +kernel

theorem localCovered713 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160665287 x) (upper : packedSubset x 35184097256447)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan713 localIndex713 localIndexSound713
    localCoverage713 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows713 kept (equal rfl ▸ correct) noClique absent

private def localKeys714 : List Nat := [4434160669223, 4434160669479]

private def localRows714 : List SemanticReceipt := [(ofCompact SevenBitmap.row618 SevenBitmap.bank618 SevenBitmap.checked618), (ofCompact SevenBitmap.row619 SevenBitmap.bank619 SevenBitmap.checked619)]

private theorem alignedRows714 :
    localRows714.map SemanticReceipt.core = localKeys714.map (fun c => c % 2^36) := by rfl

private def localPlan714 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch2[22]'(by decide), batch3[47]'(by decide), batch3[61]'(by decide), batch6[2]'(by decide),
  batch8[50]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[26]'(by decide), batch9[27]'(by decide), batch9[55]'(by decide),
  batch10[27]'(by decide), batch10[46]'(by decide), batch11[13]'(by decide), batch12[17]'(by decide), batch12[53]'(by decide), batch14[0]'(by decide),
  batch14[53]'(by decide), batch15[21]'(by decide), batch15[24]'(by decide), batch17[13]'(by decide), batch18[15]'(by decide), batch18[17]'(by decide),
  batch18[26]'(by decide), batch18[54]'(by decide), batch18[59]'(by decide), batch20[24]'(by decide), batch23[47]'(by decide), batch23[49]'(by decide),
  batch28[0]'(by decide), batch28[44]'(by decide), batch28[45]'(by decide), batch29[5]'(by decide), batch29[21]'(by decide), batch29[51]'(by decide),
  batch30[32]'(by decide), batch30[39]'(by decide), batch31[5]'(by decide), batch31[13]'(by decide), batch31[36]'(by decide), batch31[40]'(by decide),
  batch31[61]'(by decide), batch32[1]'(by decide), batch32[20]'(by decide), batch32[50]'(by decide), batch32[55]'(by decide), batch32[58]'(by decide),
  batch33[43]'(by decide), batch33[48]'(by decide), batch34[24]'(by decide), batch34[43]'(by decide), batch34[61]'(by decide), batch35[21]'(by decide),
  batch35[23]'(by decide), batch36[14]'(by decide), batch36[29]'(by decide), batch36[38]'(by decide), batch36[51]'(by decide), batch38[50]'(by decide),
  batch39[15]'(by decide), batch39[22]'(by decide), batch39[27]'(by decide), batch40[16]'(by decide), batch40[22]'(by decide), batch40[61]'(by decide),
  batch41[50]'(by decide), batch42[47]'(by decide), batch43[26]'(by decide), batch43[55]'(by decide), batch47[40]'(by decide), batch47[41]'(by decide),
  batch48[48]'(by decide), batch48[49]'(by decide), batch48[50]'(by decide), batch49[39]'(by decide), batch50[17]'(by decide), batch51[22]'(by decide),
  batch53[18]'(by decide), batch53[21]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide), batch53[55]'(by decide), batch55[6]'(by decide),
  batch55[52]'(by decide), batch56[54]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys714.contains
  exactCore := true

private def localIndex714 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433615409815, 3, [3, 4, 5, 8, 9], 28⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673831, 3, [3, 5, 7, 9], 23⟩, ⟨4434160538135, 3, [3, 4, 8, 9], 24⟩,
  ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4436299760151, 3, [5, 7, 8], 32⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4438455501351, 3, [3, 7, 8, 9], 21⟩,
  ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4709030052647, 3, [3, 4, 7, 9], 18⟩, ⟨4709030056487, 3, [3, 4, 7, 9], 18⟩,
  ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨22025264448295, 2, [3, 4, 5, 7, 9], 14⟩, ⟨22025264452135, 3, [3, 4, 7, 9], 19⟩, ⟨4433615409823, 3, [3, 4, 5, 8], 35⟩, ⟨4433623798415, 3, [3, 4, 5, 8], 35⟩, ⟨4433623802519, 2, [3, 4, 5, 6, 8], 32⟩,
  ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152280743, 3, [3, 7, 8, 9], 23⟩, ⟨4433078539023, 3, [3, 4, 5, 8], 35⟩, ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4434152542743, 3, [4, 5, 7, 8], 45⟩, ⟨4434152935975, 3, [3, 4, 5, 7], 43⟩,
  ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩, ⟨4434160546327, 3, [2, 3, 4, 8], 33⟩, ⟨4433086927375, 3, [3, 6, 7, 8], 35⟩, ⟨4434160927271, 3, [5, 7, 8, 9], 25⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩,
  ⟨4433095447047, 3, [4, 6, 7, 8], 33⟩, ⟨4433095709191, 3, [3, 4, 6, 8], 31⟩, ⟨4434177315351, 3, [3, 4, 6, 8], 35⟩, ⟨4434185835031, 3, [3, 6, 7, 8], 39⟩, ⟨4433112351271, 3, [3, 5, 6, 7], 31⟩, ⟨4433112486439, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4433146040871, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4436299895303, 3, [0, 4, 7], 28⟩, ⟨4436333187623, 3, [0, 4, 7], 28⟩,
  ⟨4435259572775, 2, [1, 3, 5, 7], 26⟩, ⟨4438447112871, 3, [3, 7, 8, 9], 31⟩, ⟨4437373899303, 3, [3, 5, 6, 7], 35⟩, ⟨4437382021671, 2, [1, 3, 5, 7, 8], 25⟩, ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩, ⟨4442742080167, 3, [3, 7, 8, 9], 31⟩,
  ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4442750468903, 3, [3, 4, 7, 9], 23⟩, ⟨4441676857895, 3, [3, 4, 7, 9], 23⟩, ⟨4445963309607, 3, [1, 3, 6, 7], 26⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩, ⟨4450795278999, 2, [3, 4, 5, 7, 8], 23⟩,
  ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4450266923559, 3, [1, 5, 7, 8], 25⟩, ⟨4454561628711, 3, [1, 3, 7, 8], 29⟩, ⟨4458856596007, 3, [0, 3, 7, 8], 28⟩, ⟨4434152280759, 3, [3, 4, 5, 8], 33⟩, ⟨4434152280887, 3, [3, 4, 5, 8], 33⟩,
  ⟨4434160669239, 3, [3, 6, 7, 8], 31⟩, ⟨4434160669463, 3, [3, 4, 5, 8], 33⟩, ⟨4434160677415, 3, [3, 4, 7, 8], 33⟩, ⟨4434177446439, 3, [3, 6, 7, 8], 31⟩, ⟨4434219385495, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4435226022439, 3, [0, 3, 7], 35⟩,
  ⟨4451340407319, 3, [3, 4, 7, 8], 31⟩, ⟨4450267189799, 3, [1, 3, 7, 8], 25⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨4434160669199, 3, [3, 6, 7, 8], 39⟩,
  ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩, ⟨4441668862503, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound714 : checkSeedIndex localPlan714 localIndex714 = true :=
  index_of_summary_map localPlan714 (by decide +kernel)

private def localTags714 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 4214425582865943753947872057650424778259874019039772703, 400365424734150886066576550722761191361451814885084758063, 3448164658741261070888405668903956737043518229002063954,
  2969248115626655961251876269849369193591734507219058725, 394336246722873645101493923220075285994797510611158761504, 3448164658739854662753715032651046164493161324711579706, 2394559359067369891855736013036133372849931158695251978,
  397305538678464835431080696172786476979986184117004730394, 2490341791983227017628437837893594509050633417940406285, 26441556404869715028831362118443706797394020866092695583, 395773009521923951637067490513881183031906769117094088749,
  1819864762097640316148803026286216837385318037809659908, 3831295851576018959288342646390428755272122105245270040, 3927078284405483879553203091783928935123435006292852777, 3543948553069707396665405580256622499950347009849163819,
  400083128294405194082543297665346801164948889872404320317, 3256601254607680139049164234255080642045289533671477272, 397113972351307070187691206434725411547419990413093371940, 392995415338520549846272223734238109006525537935008469033,
  1245219856140357006088092653000606677367776497157541924, 392420671051031768826646588323654035991178245972711112722, 398646390432517889559163267461284438180414523426776158274, 394336246722873645101493599647345219075130925371461144640,
  2490341791984627981556795714102038234291959833643188258, 397688703485860934923917148743868743490428722189095141407, 2394559359065967566777140795229733708113027300806627379, 393665801846404586846551760469332538865942742897885380634,
  389152670904935119536786845064399521300066021325738060, 2298771080231360412176133651123203738453581434462736412, 398646390433076800284305183722346431076330713958539984921, 3160818821779622329270669264552275866996972792337137698,
  397209759167792603187014097112019328378890451014723567650, 7476910932872013499524123918717969394936191837698265136, 1440022321698767568900
]

private theorem localCoverage714 :
    indexedCliqueCoverage localPlan714 localIndex714 4434160669191 35184097260479 localTags714 = true := by decide +kernel

theorem localCovered714 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160669191 x) (upper : packedSubset x 35184097260479)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan714 localIndex714 localIndexSound714
    localCoverage714 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows714 kept (equal rfl ▸ correct) noClique absent

private def localKeys715 : List Nat := []

private def localRows715 : List SemanticReceipt := []

private theorem alignedRows715 :
    localRows715.map SemanticReceipt.core = localKeys715.map (fun c => c % 2^36) := by rfl

private def localPlan715 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch8[48]'(by decide), batch8[62]'(by decide), batch9[10]'(by decide), batch9[20]'(by decide), batch9[43]'(by decide),
  batch10[0]'(by decide), batch12[4]'(by decide), batch17[1]'(by decide), batch28[42]'(by decide), batch31[5]'(by decide), batch32[58]'(by decide),
  batch33[43]'(by decide), batch33[48]'(by decide), batch34[24]'(by decide), batch36[29]'(by decide), batch36[46]'(by decide), batch40[22]'(by decide),
  batch50[16]'(by decide), batch55[6]'(by decide), batch55[7]'(by decide), batch56[54]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys715.contains
  exactCore := true

private def localIndex715 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669799, 3, [3, 4, 5, 9], 25⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩,
  ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4434152280663, 3, [3, 4, 5, 8], 35⟩, ⟨4433086927375, 3, [3, 6, 7, 8], 35⟩, ⟨4433112486439, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4433146040871, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4437373899303, 3, [3, 5, 6, 7], 35⟩, ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4445971694119, 3, [3, 4, 7], 30⟩,
  ⟨4433145643623, 3, [3, 6, 7, 8], 39⟩, ⟨4434160669199, 3, [3, 6, 7, 8], 39⟩, ⟨4434160669271, 3, [3, 4, 5, 8], 39⟩, ⟨4441668862503, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound715 : checkSeedIndex localPlan715 localIndex715 = true :=
  index_of_summary_map localPlan715 (by decide +kernel)

private def localTags715 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 392324852080685080190661480837915933782701865346269184031, 2969248201216892213207873012187450250545985818166628360, 393091092634262367856785132664872755298532515026697256992,
  3448164658739854662753715032651046164473739396696707088, 393186875067024905360190512348225481152080086242993115140, 1819864762097640316148803026286216837377155263483215876, 3262551118404867680942895892321514406701649997493501976,
  392995336508554368231609385336489589825515536173588873252, 3448164749527571294643697542287724494843925440226791442, 389139428365601510716091033297737512931787644094910469, 1819864762097640316148803026286215821672467655314182163,
  3262551118404867680942895892321514406701649997493501976, 392995336508554368231609385336489589825515536173588873252, 3448164749527571294643697542287724494843925440226791436, 3065036388862362857053067717165760161987945211854065669,
  392899546768329631555367416667956058344552685612633817121, 5625290283857592073222789074947
]

private theorem localCoverage715 :
    indexedCliqueCoverage localPlan715 localIndex715 4434160669255 35184097260543 localTags715 = true := by decide +kernel

theorem localCovered715 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160669255 x) (upper : packedSubset x 35184097260543)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan715 localIndex715 localIndexSound715
    localCoverage715 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows715 kept (equal rfl ▸ correct) noClique absent

private def localKeys716 : List Nat := []

private def localRows716 : List SemanticReceipt := []

private theorem alignedRows716 :
    localRows716.map SemanticReceipt.core = localKeys716.map (fun c => c % 2^36) := by rfl

private def localPlan716 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch1[62]'(by decide), batch2[22]'(by decide), batch5[47]'(by decide), batch5[61]'(by decide),
  batch5[63]'(by decide), batch6[21]'(by decide), batch8[50]'(by decide), batch9[4]'(by decide), batch9[5]'(by decide), batch9[12]'(by decide),
  batch9[13]'(by decide), batch10[44]'(by decide), batch10[45]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide), batch11[34]'(by decide),
  batch12[50]'(by decide), batch12[52]'(by decide), batch14[0]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch15[24]'(by decide),
  batch17[3]'(by decide), batch18[24]'(by decide), batch18[26]'(by decide), batch20[20]'(by decide), batch23[44]'(by decide), batch23[49]'(by decide),
  batch24[14]'(by decide), batch28[0]'(by decide), batch28[36]'(by decide), batch28[37]'(by decide), batch28[57]'(by decide), batch28[58]'(by decide),
  batch29[15]'(by decide), batch29[19]'(by decide), batch29[27]'(by decide), batch29[43]'(by decide), batch29[46]'(by decide), batch31[4]'(by decide),
  batch31[12]'(by decide), batch31[36]'(by decide), batch31[57]'(by decide), batch32[48]'(by decide), batch33[12]'(by decide), batch33[19]'(by decide),
  batch33[43]'(by decide), batch34[24]'(by decide), batch34[38]'(by decide), batch34[43]'(by decide), batch35[30]'(by decide), batch35[35]'(by decide),
  batch36[59]'(by decide), batch39[9]'(by decide), batch41[26]'(by decide), batch41[50]'(by decide), batch42[13]'(by decide), batch42[52]'(by decide),
  batch42[61]'(by decide), batch43[26]'(by decide), batch44[8]'(by decide), batch46[38]'(by decide), batch47[37]'(by decide), batch47[38]'(by decide),
  batch48[45]'(by decide), batch48[47]'(by decide), batch49[48]'(by decide), batch50[15]'(by decide), batch50[17]'(by decide), batch51[1]'(by decide),
  batch53[49]'(by decide), batch53[54]'(by decide), batch53[55]'(by decide), batch55[41]'(by decide), batch55[51]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys716.contains
  exactCore := true

private def localIndex716 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152278551, 3, [3, 7, 8, 9], 21⟩, ⟨4434152278567, 3, [3, 7, 8, 9], 18⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434219385367, 3, [3, 6, 7, 8], 27⟩, ⟨4434219385383, 3, [3, 7, 8, 9], 21⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4438455501351, 3, [3, 7, 8, 9], 21⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩,
  ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4433615407775, 3, [3, 4, 5, 8], 35⟩, ⟨4433623796367, 3, [3, 5, 6, 8], 35⟩, ⟨4433623802519, 2, [3, 4, 5, 6, 8], 32⟩,
  ⟨4433624451607, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152147623, 3, [3, 4, 8, 9], 28⟩, ⟨4434152278799, 3, [3, 4, 5, 8], 35⟩, ⟨4434152286743, 3, [3, 4, 7, 8], 43⟩, ⟨4434152286759, 3, [3, 4, 7, 8], 33⟩,
  ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152540711, 3, [3, 4, 7, 8], 45⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩, ⟨4434152802839, 3, [3, 5, 7, 8], 33⟩, ⟨4434160667151, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434160927255, 3, [4, 5, 7, 8], 31⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434169055751, 3, [3, 4, 6, 8], 43⟩, ⟨4434185832999, 3, [3, 6, 7, 8], 27⟩, ⟨4434194088727, 3, [3, 5, 6, 8], 35⟩, ⟨4434194219543, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4435796314663, 2, [1, 3, 4, 6, 8], 26⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4435292996391, 2, [1, 3, 4, 5, 6], 26⟩, ⟨4435293127175, 3, [3, 4, 7], 33⟩,
  ⟨4437415313959, 3, [0, 3, 5, 8], 39⟩, ⟨4442742213159, 3, [3, 4, 6, 7], 29⟩, ⟨4450803534487, 2, [3, 5, 6, 7, 8], 23⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4451332147735, 3, [2, 3, 7, 8], 25⟩, ⟨4450325381927, 2, [3, 4, 5, 6, 7], 23⟩,
  ⟨4450325512743, 2, [1, 3, 6, 7, 8], 23⟩, ⟨4454561628711, 3, [1, 3, 7, 8], 29⟩, ⟨4707956312615, 3, [3, 7, 8, 9], 30⟩, ⟨4433682514839, 3, [3, 4, 5, 6, 8], 41⟩, ⟨4434152278711, 3, [3, 4, 5, 8], 33⟩, ⟨4434152278839, 3, [3, 4, 5, 8], 33⟩,
  ⟨4434160667191, 3, [3, 6, 7, 8], 31⟩, ⟨4434160667415, 3, [3, 6, 7, 8], 25⟩, ⟨4434185702055, 3, [3, 5, 6, 8], 39⟩, ⟨4434219385623, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4434219385495, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4435762891303, 3, [0, 3, 4], 30⟩,
  ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩, ⟨5533663906311, 3, [3, 7, 8, 9], 35⟩
]

private theorem localIndexSound716 : checkSeedIndex localPlan716 localIndex716 = true :=
  index_of_summary_map localPlan716 (by decide +kernel)

private def localTags716 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 399412641124950576477369828900060597526185539136340885535, 394815179257161312039159144371176119494144946748118274110, 3639730985919905678927973802494241763477564886186266696,
  3735513418747962489246745541461902964534374839659073550, 397113959105844969661130112678191770473222516996892659726, 2490341791983227017628437837893593789628177476041314353, 394144716934328646120706931474859396814917658670188724255,
  1251188720729994104138989436209549283773708206470008849, 287435080773690617039591866624899741431384868891328530, 3160818821779622307883271846162057882137266168646664196, 398263371775887981198922537166405725385315236462148714530,
  399316884908477161646072878762826144721984623180433657928, 3543948553069548463693038371304399376185491469862703130, 3448164658741256307236417165637931761652598511099117606, 397592884514064721988651868310451089050196651998282383397,
  1730061424392969756088168858790057231798419825981263924, 3160818821779622307883271846162057882137265992821903395, 1724076574519066123312171308778710860953268855212740675, 478910702594044550030625332832953680580581169121923137,
  3448164658739854662753715032651046163324459491512877102, 397209754784090518021556290871230737303939745800198885408, 2394559359065967566777140795230942689272311183978008624, 392324847788395134862280387438771478836560952330238754842,
  1724076574987379390509938165813297958686902559448567864, 4405931987586821124263503336670696903466485188697264192, 395383902158216505935192893870792840831248269641220489229, 484936565390722928940307686880006020981507473874161665,
  394623686005040826142357146964522306339461020113733550093, 396245884132883791928499752892187659823042988967023742997, 335278571525
]

private theorem localCoverage716 :
    indexedCliqueCoverage localPlan716 localIndex716 4434160667143 35184097258431 localTags716 = true := by decide +kernel

theorem localCovered716 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160667143 x) (upper : packedSubset x 35184097258431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan716 localIndex716 localIndexSound716
    localCoverage716 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows716 kept (equal rfl ▸ correct) noClique absent

private def localKeys717 : List Nat := []

private def localRows717 : List SemanticReceipt := []

private theorem alignedRows717 :
    localRows717.map SemanticReceipt.core = localKeys717.map (fun c => c % 2^36) := by rfl

private def localPlan717 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch5[60]'(by decide), batch8[48]'(by decide),
  batch8[62]'(by decide), batch9[43]'(by decide), batch10[0]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[50]'(by decide),
  batch12[52]'(by decide), batch17[1]'(by decide), batch20[17]'(by decide), batch20[19]'(by decide), batch21[16]'(by decide), batch26[26]'(by decide),
  batch28[34]'(by decide), batch29[27]'(by decide), batch31[4]'(by decide), batch33[43]'(by decide), batch39[9]'(by decide), batch46[37]'(by decide),
  batch48[46]'(by decide), batch49[44]'(by decide), batch50[12]'(by decide), batch56[25]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys717.contains
  exactCore := true

private def localIndex717 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩,
  ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4433615407711, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407735, 3, [3, 4, 5, 8], 35⟩, ⟨4433615931991, 3, [3, 5, 7, 8], 33⟩, ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩,
  ⟨4434152278607, 3, [3, 4, 5, 8], 35⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434160667151, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4442742213159, 3, [3, 4, 6, 7], 29⟩, ⟨4433682514519, 3, [3, 5, 6, 8], 39⟩,
  ⟨4434160667223, 3, [3, 6, 7, 8], 27⟩, ⟨4433111960167, 3, [3, 5, 6, 8], 35⟩, ⟨4434219256423, 3, [3, 4, 6, 8], 31⟩, ⟨4434152278647, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound717 : checkSeedIndex localPlan717 localIndex717 = true :=
  index_of_summary_map localPlan717 (by decide +kernel)

private def localTags717 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 3448164658741245077679463039868008424905789669730418719, 484898566147439153130953488083423925405860135924928519, 392707993594976528311285110148629791396389301320315699213,
  478910702594063286573704638964082853851897711728660496, 3448164658739854662753715032651046163324459491512877102, 393282686730086412773069204131929184625483391544357556231, 2394559359065967566777140795199510009214428218136268826,
  392420628758383507268961575870733448573616588986358104090, 1245219856140357006088092653017531417481452369549201435, 392324855003688354831329154746021156476409603035193606162, 394719399838079651497525192109829491901450768018105045005,
  2969248110027757063383897408405693855169818650259689480, 389149747834735104191995088781884774647134931104825376, 304947597332
]

private theorem localCoverage717 :
    indexedCliqueCoverage localPlan717 localIndex717 4434160667207 35184097258495 localTags717 = true := by decide +kernel

theorem localCovered717 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160667207 x) (upper : packedSubset x 35184097258495)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan717 localIndex717 localIndexSound717
    localCoverage717 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows717 kept (equal rfl ▸ correct) noClique absent

private def localKeys718 : List Nat := []

private def localRows718 : List SemanticReceipt := []

private theorem alignedRows718 :
    localRows718.map SemanticReceipt.core = localKeys718.map (fun c => c % 2^36) := by rfl

private def localPlan718 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch3[47]'(by decide), batch3[59]'(by decide), batch3[61]'(by decide), batch5[63]'(by decide),
  batch6[21]'(by decide), batch8[48]'(by decide), batch8[50]'(by decide), batch9[5]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide),
  batch9[26]'(by decide), batch9[43]'(by decide), batch9[55]'(by decide), batch10[0]'(by decide), batch11[13]'(by decide), batch11[34]'(by decide),
  batch12[4]'(by decide), batch12[52]'(by decide), batch14[0]'(by decide), batch14[53]'(by decide), batch15[24]'(by decide), batch17[1]'(by decide),
  batch18[26]'(by decide), batch23[49]'(by decide), batch28[0]'(by decide), batch28[36]'(by decide), batch28[57]'(by decide), batch28[58]'(by decide),
  batch29[5]'(by decide), batch29[19]'(by decide), batch29[21]'(by decide), batch29[27]'(by decide), batch31[4]'(by decide), batch31[36]'(by decide),
  batch31[40]'(by decide), batch31[57]'(by decide), batch32[48]'(by decide), batch32[50]'(by decide), batch33[43]'(by decide), batch34[24]'(by decide),
  batch34[38]'(by decide), batch34[43]'(by decide), batch36[51]'(by decide), batch39[9]'(by decide), batch40[61]'(by decide), batch41[50]'(by decide),
  batch42[13]'(by decide), batch43[26]'(by decide), batch44[8]'(by decide), batch47[37]'(by decide), batch47[38]'(by decide), batch48[45]'(by decide),
  batch48[49]'(by decide), batch49[44]'(by decide), batch49[48]'(by decide), batch50[12]'(by decide), batch50[17]'(by decide), batch51[1]'(by decide),
  batch53[49]'(by decide), batch53[54]'(by decide), batch53[55]'(by decide), batch55[7]'(by decide), batch55[51]'(by decide), batch56[63]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys718.contains
  exactCore := true

private def localIndex718 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615409815, 3, [3, 4, 5, 8, 9], 28⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152278567, 3, [3, 7, 8, 9], 18⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4434160538135, 3, [3, 4, 8, 9], 24⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩,
  ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4438455501351, 3, [3, 7, 8, 9], 21⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩,
  ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4433623802519, 2, [3, 4, 5, 6, 8], 32⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152147623, 3, [3, 4, 8, 9], 28⟩, ⟨4434152286743, 3, [3, 4, 7, 8], 43⟩, ⟨4434152286759, 3, [3, 4, 7, 8], 33⟩,
  ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4434152540711, 3, [3, 4, 7, 8], 45⟩, ⟨4434152542743, 3, [4, 5, 7, 8], 45⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434160667151, 3, [3, 6, 7, 8], 39⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩,
  ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4434169055751, 3, [3, 4, 6, 8], 43⟩, ⟨4434185832999, 3, [3, 6, 7, 8], 27⟩, ⟨4434185835031, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩,
  ⟨4435796314663, 2, [1, 3, 4, 6, 8], 26⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩, ⟨4442742213159, 3, [3, 4, 6, 7], 29⟩, ⟨4450795278999, 2, [3, 4, 5, 7, 8], 23⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩,
  ⟨4451332147735, 3, [2, 3, 7, 8], 25⟩, ⟨4454561628711, 3, [1, 3, 7, 8], 29⟩, ⟨4707956312615, 3, [3, 7, 8, 9], 30⟩, ⟨4434152278711, 3, [3, 4, 5, 8], 33⟩, ⟨4434152278839, 3, [3, 4, 5, 8], 33⟩, ⟨4434160667191, 3, [3, 6, 7, 8], 31⟩,
  ⟨4434160669463, 3, [3, 4, 5, 8], 33⟩, ⟨4433111960167, 3, [3, 5, 6, 8], 35⟩, ⟨4434185702055, 3, [3, 5, 6, 8], 39⟩, ⟨4434219256423, 3, [3, 4, 6, 8], 31⟩, ⟨4434219385495, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4435762891303, 3, [0, 3, 4], 30⟩,
  ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨4434160669271, 3, [3, 4, 5, 8], 39⟩, ⟨5533663906311, 3, [3, 7, 8, 9], 35⟩, ⟨4433623804487, 3, [3, 4, 6, 8], 39⟩
]

private theorem localIndexSound718 : checkSeedIndex localPlan718 localIndex718 = true :=
  index_of_summary_map localPlan718 (by decide +kernel)

private def localTags718 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 393180947125863783868733900558700703526671550017387298842, 3543948553069548485028223320947600576649232622307771463, 2490708721019978154736291976824246543921594319306686502,
  395294097266752015157684881628991563175274859989848555551, 3448164658739854662753715032651046163324459491512877061, 395006758828554612344413369995974256307231045614665994254, 484940858373373223993403716594464867583049345489043469,
  2490341791983227017628437837943083635804101224978911266, 393180950048889359616025826886238274445491097468265299999, 3448164658741252885434902938293995496957408917856912454, 396635060186007164059755123082761265089153961579677876261,
  395773019753171328038436128471090284836353598296415277115, 1819864762099021203287706091402196419884310448246034465, 383128269899811628119888798980073770644051874921844788, 3256601254607680139049144342970379946981235082671292421,
  396635057263003878147425511251462786623217368326634930212, 2298771080231360411963575667251615372824293619240800299, 394144714011057762516518405210394405388690531822721433625, 393474290965030695921829902681800023991022135914821980176,
  383128269899792551392774075481259979725192212967395332, 3256601254607680139049144342970379946981235082671292421, 396635022186964577441802337469888312945173637140056965156, 395575418885617827270918946372646699158537584275929763858,
  2969248110027757063383897408405694610333386579583893567, 393564063703438262937227828457421426062102238922245472288, 389202363320927049773647141583431528589864910695370753, 1819864762097640316148803026286215821672467719738691618,
  396635022186964577441802337469888237146351551077636702232, 395485638840506311600329304069136504865100501818319962145, 8081363322076487699912980041731
]

private theorem localCoverage718 :
    indexedCliqueCoverage localPlan718 localIndex718 4434160671239 35184097262591 localTags718 = true := by decide +kernel

theorem localCovered718 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160671239 x) (upper : packedSubset x 35184097262591)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan718 localIndex718 localIndexSound718
    localCoverage718 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows718 kept (equal rfl ▸ correct) noClique absent

private def localKeys719 : List Nat := []

private def localRows719 : List SemanticReceipt := []

private theorem alignedRows719 :
    localRows719.map SemanticReceipt.core = localKeys719.map (fun c => c % 2^36) := by rfl

private def localPlan719 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch8[41]'(by decide), batch8[43]'(by decide), batch8[48]'(by decide), batch9[3]'(by decide), batch9[9]'(by decide),
  batch9[10]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch9[56]'(by decide), batch10[0]'(by decide), batch12[4]'(by decide),
  batch17[1]'(by decide), batch18[16]'(by decide), batch20[43]'(by decide), batch27[58]'(by decide), batch28[0]'(by decide), batch28[31]'(by decide),
  batch28[56]'(by decide), batch29[17]'(by decide), batch29[45]'(by decide), batch31[2]'(by decide), batch31[3]'(by decide), batch31[11]'(by decide),
  batch31[36]'(by decide), batch31[37]'(by decide), batch31[38]'(by decide), batch31[56]'(by decide), batch32[31]'(by decide), batch32[33]'(by decide),
  batch32[46]'(by decide), batch33[18]'(by decide), batch33[43]'(by decide), batch34[43]'(by decide), batch34[44]'(by decide), batch38[52]'(by decide),
  batch38[54]'(by decide), batch39[6]'(by decide), batch41[50]'(by decide), batch41[52]'(by decide), batch42[12]'(by decide), batch47[32]'(by decide),
  batch47[35]'(by decide), batch48[42]'(by decide), batch48[43]'(by decide), batch48[44]'(by decide), batch50[3]'(by decide), batch53[49]'(by decide),
  batch53[54]'(by decide), batch53[55]'(by decide), batch55[52]'(by decide)
]
  ears := group9_sharedEarTable
  accepted := localKeys719.contains
  exactCore := true

private def localIndex719 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433078404711, 3, [3, 4, 8, 9], 27⟩, ⟨4434152146727, 3, [3, 4, 8, 9], 21⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152277543, 3, [3, 7, 8, 9], 21⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩,
  ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩, ⟨4434152146599, 3, [3, 4, 8, 9], 31⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152277591, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433078543911, 3, [3, 4, 6, 7], 35⟩, ⟨4433078797863, 3, [3, 4, 7, 8], 41⟩, ⟨4433079059983, 3, [3, 5, 7, 8], 33⟩, ⟨4434160666127, 3, [3, 6, 7, 8], 29⟩, ⟨4434160666135, 3, [3, 6, 7, 8], 39⟩, ⟨4433087185423, 3, [5, 6, 7, 8], 35⟩,
  ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095312903, 3, [3, 4, 6, 8], 39⟩, ⟨4433111959143, 3, [3, 5, 6, 8], 35⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433112090151, 3, [3, 6, 7, 8], 39⟩, ⟨4433120477711, 3, [3, 6, 7, 8], 35⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4441668339303, 3, [3, 4, 7, 8], 33⟩,
  ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩, ⟨4441668470311, 3, [3, 4, 6, 7], 33⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4450258274087, 3, [3, 4, 7, 8], 33⟩, ⟨4450258404903, 3, [3, 4, 7, 8], 29⟩, ⟨4433078535791, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433078535983, 3, [3, 4, 5, 8], 39⟩, ⟨4433086924335, 3, [3, 6, 7, 8], 35⟩, ⟨4434160666255, 3, [3, 6, 7, 8], 35⟩, ⟨4433086924559, 3, [3, 6, 7, 8], 35⟩, ⟨4434219255399, 3, [3, 4, 6, 8], 31⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩,
  ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound719 : checkSeedIndex localPlan719 localIndex719 = true :=
  index_of_summary_map localPlan719 (by decide +kernel)

private def localTags719 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 395868799262037178483476212778495114607311364859260502042, 395581451964511926144718839128311409715944624904239972385, 396156083716932162863032138753666281408974634367439601695,
  392324913554586182182988594805179487833976792893939060773, 1245159934552325636873286200005009525138618145592119336, 6040219656014878214027198023616299963379827728717119506, 3065036388862362857052744223633632370145961114645823491,
  3166811070016322275233154661806578099376341154313404449, 395773016829231423098972953952314303870853196632721457186, 393570067642794648793634145742708860482212934080425562146, 392510478865211019076813115610468496150083018332347306031,
  392995323355441055535396214559498226909065556155457081394, 4405931987586821123977605348083709385787252567168126994, 393755625646046499023187150154445637323653359323900411917, 395389884175830251408702686262607408181563145508524265472,
  287435080349976458283086917496818079912900742987911198, 3160818821779622307883271846162057882137266168646664196, 393091127710838274139927501300643752044318599298586771490, 766258002685265153798259304435422957101526676776423431,
  3065036388862362857052744223633632370145961114645823491, 392324846234678530845911970285079171794194670336109314081, 478910794251499432126245039674695076881202501013147660, 396251877840814387978553443753569583603855251141320376333,
  2394559359065967566777144038602337396336324153030279173, 3256601346019822060169076097569843243883928047568486426, 392612196546819888780031115692059102347118794592726614052, 478910702594044550103316617342653759210691551736107030,
  3448164658739854662753715032651046163324459491512877102, 393378486700889515383224853064736159577098646097538060289, 7189619172407578792277070198533048182058488504598138912, 71
]

private theorem localCoverage719 :
    indexedCliqueCoverage localPlan719 localIndex719 4434160666119 35184097257471 localTags719 = true := by decide +kernel

theorem localCovered719 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160666119 x) (upper : packedSubset x 35184097257471)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan719 localIndex719 localIndexSound719
    localCoverage719 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows719 kept (equal rfl ▸ correct) noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def group10_sharedEarTable : Array Nat := #[
  15446009154, 15443060034, 15476483394, 15441831234, 15439587234, 15443056194, 15446009153, 15443060033, 15476483393,
  15441831233, 15443056193, 15693355074, 15693355073, 9757566817, 9757555297, 15389468513, 15389456993, 15695701314,
  15439587233, 15194350914, 15194350913, 10899383617, 14049323154, 14049507474, 14049376914, 14049388434, 14051604114,
  14051419794, 15693334674, 14103831954, 14100882834, 11151041857, 11148092737, 11181516097, 11146863937, 11144619937,
  11148088897, 14300981394, 14301165714, 14623982994, 14671168914, 14584096914, 14052534114, 14052522594, 15389468514,
  15389456994, 14052534113, 14052522593, 11094501217, 11094489697, 14938359954, 14049323393, 9754356097
]

private def localKeys720 : List Nat := []

private def localRows720 : List SemanticReceipt := []

private theorem alignedRows720 :
    localRows720.map SemanticReceipt.core = localKeys720.map (fun c => c % 2^36) := by rfl

private def localPlan720 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch8[41]'(by decide), batch8[43]'(by decide), batch8[48]'(by decide), batch9[3]'(by decide), batch9[10]'(by decide),
  batch9[13]'(by decide), batch9[24]'(by decide), batch10[0]'(by decide), batch12[4]'(by decide), batch17[1]'(by decide), batch18[16]'(by decide),
  batch20[43]'(by decide), batch27[58]'(by decide), batch28[0]'(by decide), batch28[56]'(by decide), batch29[17]'(by decide), batch31[3]'(by decide),
  batch31[5]'(by decide), batch31[36]'(by decide), batch31[38]'(by decide), batch31[56]'(by decide), batch32[31]'(by decide), batch32[33]'(by decide),
  batch32[46]'(by decide), batch33[43]'(by decide), batch34[43]'(by decide), batch34[44]'(by decide), batch38[52]'(by decide), batch38[54]'(by decide),
  batch39[6]'(by decide), batch41[50]'(by decide), batch41[52]'(by decide), batch42[12]'(by decide), batch50[3]'(by decide), batch53[49]'(by decide),
  batch53[54]'(by decide), batch53[55]'(by decide), batch55[6]'(by decide), batch55[52]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys720.contains
  exactCore := true

private def localIndex720 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433078404711, 3, [3, 4, 8, 9], 27⟩, ⟨4434152146727, 3, [3, 4, 8, 9], 21⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152277543, 3, [3, 7, 8, 9], 21⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩,
  ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩, ⟨4434152146599, 3, [3, 4, 8, 9], 31⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433078543911, 3, [3, 4, 6, 7], 35⟩, ⟨4433078797863, 3, [3, 4, 7, 8], 41⟩, ⟨4434160666135, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433086927375, 3, [3, 6, 7, 8], 35⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095312903, 3, [3, 4, 6, 8], 39⟩, ⟨4433111959143, 3, [3, 5, 6, 8], 35⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433112090151, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4441668339303, 3, [3, 4, 7, 8], 33⟩, ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩,
  ⟨4441668470311, 3, [3, 4, 6, 7], 33⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4450258274087, 3, [3, 4, 7, 8], 33⟩, ⟨4450258404903, 3, [3, 4, 7, 8], 29⟩, ⟨4434219255399, 3, [3, 4, 6, 8], 31⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩,
  ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨4434160669199, 3, [3, 6, 7, 8], 39⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound720 : checkSeedIndex localPlan720 localIndex720 = true :=
  index_of_summary_map localPlan720 (by decide +kernel)

private def localTags720 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 392324896016521917387958893674620355187578068680788869146, 395677194936706572699114729485843506315646698513346990113, 389135133130576991848649344213887038620377866209136640,
  2298771080231360412176133651123203738453581391513063442, 395772962663195321704866673596214065840612537709920649241, 3831295851576018959288342646390504258948836258809581579, 394240497819150483482216672328854572805107199501503238146,
  383128269899811628031619752389817404234395750754553863, 3256601254607680139049144342970379946981235082671292421, 395198319309393604539116202138272023820823668788839645220, 393947142373537023339468480047981053905733539241181909018,
  2969248110027757063383897408405694610333386579583893567, 394527843741833486286366276523587360331584322880491552800, 766258002685263452386424377830414172498961004870701075, 3065036388862362857052744223633632370145961114645823491,
  392324846234678530845911969730479616342705077922952249377, 395958541308954942942221982357562243470276127720728170506, 1819864762097640316148803026286215821679205651816972293, 395006726675250980399471723431235111048309447690469048344,
  392995323355351851193342816327854500528866780237111885857, 8002135159636010338416705015813
]

private theorem localCoverage720 :
    indexedCliqueCoverage localPlan720 localIndex720 4434160670215 35184097261567 localTags720 = true := by decide +kernel

theorem localCovered720 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160670215 x) (upper : packedSubset x 35184097261567)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan720 localIndex720 localIndexSound720
    localCoverage720 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows720 kept (equal rfl ▸ correct) noClique absent

private def localKeys721 : List Nat := []

private def localRows721 : List SemanticReceipt := []

private theorem alignedRows721 :
    localRows721.map SemanticReceipt.core = localKeys721.map (fun c => c % 2^36) := by rfl

private def localPlan721 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch3[59]'(by decide), batch8[41]'(by decide), batch8[43]'(by decide), batch8[48]'(by decide), batch9[3]'(by decide),
  batch9[13]'(by decide), batch9[24]'(by decide), batch10[0]'(by decide), batch12[4]'(by decide), batch17[1]'(by decide), batch18[16]'(by decide),
  batch20[43]'(by decide), batch27[58]'(by decide), batch28[0]'(by decide), batch28[56]'(by decide), batch29[17]'(by decide), batch31[3]'(by decide),
  batch31[4]'(by decide), batch31[36]'(by decide), batch31[38]'(by decide), batch31[56]'(by decide), batch32[31]'(by decide), batch32[33]'(by decide),
  batch32[46]'(by decide), batch33[43]'(by decide), batch34[43]'(by decide), batch34[44]'(by decide), batch38[52]'(by decide), batch38[54]'(by decide),
  batch39[6]'(by decide), batch41[50]'(by decide), batch41[52]'(by decide), batch42[12]'(by decide), batch50[3]'(by decide), batch53[49]'(by decide),
  batch53[54]'(by decide), batch53[55]'(by decide), batch55[51]'(by decide), batch56[63]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys721.contains
  exactCore := true

private def localIndex721 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433078404711, 3, [3, 4, 8, 9], 27⟩, ⟨4434152146727, 3, [3, 4, 8, 9], 21⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152277543, 3, [3, 7, 8, 9], 21⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩,
  ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩, ⟨4434152146599, 3, [3, 4, 8, 9], 31⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433078543911, 3, [3, 4, 6, 7], 35⟩, ⟨4433078797863, 3, [3, 4, 7, 8], 41⟩, ⟨4434160666135, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434160667151, 3, [3, 6, 7, 8], 39⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095312903, 3, [3, 4, 6, 8], 39⟩, ⟨4433111959143, 3, [3, 5, 6, 8], 35⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433112090151, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4441668339303, 3, [3, 4, 7, 8], 33⟩, ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩,
  ⟨4441668470311, 3, [3, 4, 6, 7], 33⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4450258274087, 3, [3, 4, 7, 8], 33⟩, ⟨4450258404903, 3, [3, 4, 7, 8], 29⟩, ⟨4434219255399, 3, [3, 4, 6, 8], 31⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩,
  ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨5533663906311, 3, [3, 7, 8, 9], 35⟩, ⟨4433623804487, 3, [3, 4, 6, 8], 39⟩
]

private theorem localIndexSound721 : checkSeedIndex localPlan721 localIndex721 = true :=
  index_of_summary_map localPlan721 (by decide +kernel)

private def localTags721 : Array Nat :=
  #[
  2298771080231360412176133651123203738438082632658321420, 395677194935991566625776931941098753586681187855469510681, 393378489623735304282002843993206519109965338143277256704, 3639730985919905678927973802494240951813788648289079331,
  3543948553069548484950626387070133040503208044981977127, 394910974934715533236414612795429797557205632272797466662, 287435080238472732155434083461189322663611756973461528, 3160818821779622307883271846162057882137266168646664196,
  395102539799591131323721961106426842127934074008008654882, 395677194936684283544597399578719871441006754958997061665, 3735513418747962489246745536482261420729731381855260672, 3448164658741247459754685126784548340087571508501872680,
  392324896016521928298262368806993546150263112884111671333, 484917474347172186357599102172242600113203947375497248, 2394559359065967566777144038602337396336323916541661201, 3256601345908324799541395430430920627810278566162006042,
  393665796000152713672891989309431153345654249843122307108, 1724076484021246247956089747844748552067855443416059921, 395294054974435489052263178958770865316882248337158832147, 394042921882872585612385277000819288117961887856384675869,
  1819864762097640316148803026286215821652747068430680069, 395006726675250980739754090352173574511684055122237259800, 392995323355351854255884118616300671699238528598002499617, 4405931987586821124263502544389071576355668464622637057,
  392510473019092964325770993194886011111963133787126235149, 395581411042198475339634392328048300514343784058624544768, 9482428786456728514946371097950702895055957317508403222, 87
]

private theorem localCoverage721 :
    indexedCliqueCoverage localPlan721 localIndex721 4434160668167 35184097263615 localTags721 = true := by decide +kernel

theorem localCovered721 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160668167 x) (upper : packedSubset x 35184097263615)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan721 localIndex721 localIndexSound721
    localCoverage721 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows721 kept (equal rfl ▸ correct) noClique absent

private def localKeys722 : List Nat := [4434160599567, 4434160599575, 4434160599583, 4434160599591, 4434160599599, 4434160599607, 4709038506535]

private def localRows722 : List SemanticReceipt := [(ofCompact SevenBitmap.row599 SevenBitmap.bank599 SevenBitmap.checked599), (ofCompact SevenBitmap.row600 SevenBitmap.bank600 SevenBitmap.checked600), (ofCompact SevenBitmap.row601 SevenBitmap.bank601 SevenBitmap.checked601), (ofCompact SevenBitmap.row602 SevenBitmap.bank602 SevenBitmap.checked602), (ofCompact SevenBitmap.row603 SevenBitmap.bank603 SevenBitmap.checked603), (ofCompact SevenBitmap.row604 SevenBitmap.bank604 SevenBitmap.checked604), (ofCompact SevenBitmap.row602 SevenBitmap.bank602 SevenBitmap.checked602)]

private theorem alignedRows722 :
    localRows722.map SemanticReceipt.core = localKeys722.map (fun c => c % 2^36) := by rfl

private def localPlan722 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[36]'(by decide),
  batch1[47]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch1[62]'(by decide), batch2[1]'(by decide),
  batch2[6]'(by decide), batch2[8]'(by decide), batch2[9]'(by decide), batch2[10]'(by decide), batch2[17]'(by decide), batch2[21]'(by decide),
  batch2[22]'(by decide), batch2[27]'(by decide), batch2[33]'(by decide), batch2[37]'(by decide), batch5[46]'(by decide), batch5[49]'(by decide),
  batch6[58]'(by decide), batch7[34]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch8[15]'(by decide), batch8[37]'(by decide),
  batch9[57]'(by decide), batch10[11]'(by decide), batch10[46]'(by decide), batch11[4]'(by decide), batch11[37]'(by decide), batch13[18]'(by decide),
  batch13[19]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[56]'(by decide), batch14[57]'(by decide), batch15[21]'(by decide),
  batch16[51]'(by decide), batch17[10]'(by decide), batch17[11]'(by decide), batch17[12]'(by decide), batch17[13]'(by decide), batch17[54]'(by decide),
  batch18[28]'(by decide), batch23[56]'(by decide), batch23[59]'(by decide), batch25[13]'(by decide), batch25[19]'(by decide), batch26[41]'(by decide),
  batch29[25]'(by decide), batch30[32]'(by decide), batch30[62]'(by decide), batch31[8]'(by decide), batch31[10]'(by decide), batch31[26]'(by decide),
  batch31[27]'(by decide), batch31[28]'(by decide), batch31[33]'(by decide), batch31[60]'(by decide), batch32[24]'(by decide), batch32[27]'(by decide),
  batch32[28]'(by decide), batch33[16]'(by decide), batch33[17]'(by decide), batch33[45]'(by decide), batch34[5]'(by decide), batch34[59]'(by decide),
  batch36[37]'(by decide), batch37[60]'(by decide), batch39[26]'(by decide), batch39[36]'(by decide), batch41[34]'(by decide), batch42[45]'(by decide),
  batch42[47]'(by decide), batch42[48]'(by decide), batch43[55]'(by decide), batch44[16]'(by decide), batch49[0]'(by decide), batch49[1]'(by decide),
  batch49[2]'(by decide), batch49[57]'(by decide), batch49[60]'(by decide), batch49[62]'(by decide), batch50[2]'(by decide), batch50[42]'(by decide),
  batch50[50]'(by decide), batch50[51]'(by decide), batch50[63]'(by decide), batch53[22]'(by decide), batch53[49]'(by decide), batch53[51]'(by decide),
  batch53[53]'(by decide), batch53[55]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys722.contains
  exactCore := true

private def localIndex722 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩,
  ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩,
  ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4433623736847, 3, [3, 4, 7, 8], 33⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩,
  ⟨4433640505871, 3, [4, 5, 8, 9], 24⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682973207, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩,
  ⟨4434160542231, 3, [0, 3, 4, 8], 31⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435771212311, 3, [1, 7, 8], 28⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩,
  ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩,
  ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4451340403223, 3, [0, 3, 7, 8], 19⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4502343205391, 3, [5, 6, 7, 8], 23⟩,
  ⟨4725136179751, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4433623990839, 3, [4, 5, 7, 8], 33⟩, ⟨4433623998999, 2, [4, 5, 6, 7, 8], 31⟩, ⟨4433640505911, 3, [4, 5, 8, 9], 24⟩, ⟨4433641030159, 3, [5, 6, 7, 8], 31⟩, ⟨4433657807383, 3, [3, 5, 6, 7, 8], 41⟩,
  ⟨4434152473127, 3, [5, 7, 8, 9], 25⟩, ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩, ⟨4434160607783, 3, [3, 4, 7, 8], 31⟩, ⟨4433087062567, 3, [0, 4, 5, 8], 41⟩, ⟨4434160861719, 3, [4, 5, 7, 8], 31⟩, ⟨4434161123855, 3, [3, 5, 7, 8], 29⟩,
  ⟨4434161123863, 3, [3, 5, 7, 8], 21⟩, ⟨4434161123879, 3, [3, 5, 7, 8], 21⟩, ⟨4434161320487, 3, [0, 3, 5, 8], 31⟩, ⟨4434168988199, 3, [4, 5, 8, 9], 23⟩, ⟨4434168988183, 3, [4, 5, 8, 9], 15⟩, ⟨4434177835543, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433104093735, 3, [3, 4, 5, 8], 31⟩, ⟨4434194154007, 3, [3, 6, 7, 8], 27⟩, ⟨4434185765415, 3, [3, 7, 8, 9], 33⟩, ⟨4434219319847, 3, [3, 6, 7, 8], 27⟩, ⟨4434227708439, 3, [3, 6, 7, 8], 27⟩, ⟨4436299694631, 3, [5, 7, 8], 32⟩,
  ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩, ⟨4442205536807, 3, [0, 7, 8], 30⟩, ⟨4442213663271, 3, [3, 4, 7, 9], 23⟩, ⟨4441693504039, 2, [0, 3, 4, 6, 8], 24⟩, ⟨4450803597879, 3, [1, 3, 7, 8], 27⟩, ⟨4450266726951, 3, [0, 3, 7, 8], 19⟩,
  ⟨4450266923559, 3, [1, 5, 7, 8], 25⟩, ⟨4451340927511, 3, [3, 5, 7, 8], 25⟩, ⟨4458856596007, 3, [0, 3, 7, 8], 28⟩, ⟨22025272836647, 3, [0, 3, 8, 9], 17⟩, ⟨4434161123871, 3, [3, 5, 7, 8], 33⟩, ⟨4434161123887, 3, [3, 5, 7, 8], 33⟩,
  ⟨4434161123895, 3, [3, 5, 7, 8], 33⟩, ⟨4434194154039, 3, [3, 6, 7, 8], 39⟩, ⟨4434186027559, 3, [3, 5, 7, 8], 49⟩, ⟨4434186289703, 3, [3, 5, 7, 8], 35⟩, ⟨4433665671719, 3, [3, 4, 5, 8], 35⟩, ⟨4433146102311, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4434236097047, 3, [3, 6, 7, 8], 31⟩, ⟨4433699226151, 3, [1, 3, 6, 8], 29⟩, ⟨4433179132455, 3, [3, 4, 6, 8], 31⟩, ⟨4450267251239, 3, [3, 5, 7, 8], 25⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound722 : checkSeedIndex localPlan722 localIndex722 = true :=
  index_of_summary_map localPlan722 (by decide +kernel)

private def localTags722 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 400077185828859312058703138707569806754168567544974278689, 104790487300092431868719670595213235917630726841085396038, 396922473253691565775425818580772218850643899014756566087,
  2969248202354251996689999764123013838590055411857428574, 396730779775735262159214066548743958059712012410882687008, 392995403646908871737424350976750048856091920017887006792, 3160818821779622307883271851197310826477504733802860589,
  400657919442406671796436330429420582307698293992428142626, 392995390493394135759298087143586554409544725229978456130, 484974565413125719027932527113700527352309712272560206, 3543948553069548463693038366298161444731910337900707853,
  392516431584439190237119701557928888812975479162053001254, 392324859478758007650394824028652961132606464447293820929, 3160818821779622307883596765866317625411696301242060840, 102683218333026559835858304192928007067430308450410954786,
  394815281653531968032332009192356217404954437438139335729, 392324859480072338062846754512052551772429382938068058136, 1251212104754789456704115919498588978720366691493417039, 3639730985919905678927973802494165374348972149657763858,
  392420764678012448247219993440929495033044572838608502823, 3065036388862362878637447421911839390513986008636198921, 400370484452909919728836670353014968451835731899546992673, 3065036388862362857052744223633632370134420636577501233,
  394234546579308110786211940666559252991622124641649295393, 392612193624418744106852131348828899472736495561939616847, 396060364128696816429311847999552433949534403748261597209, 1819864762099025967308342690246638957589509610112552995,
  3831295851576018959288342646390428755272122105245270040, 392995323355128867901441668288398596092329781690400178217, 3256601254607680139049144347923424293807190088289292331, 394432059848798527418676752050117199504195850377966911524,
  3448164658739854662753715032651046163324459491512877061, 393852967524940172471362448191956563563827969136353738789, 2490341883350768469260720320799208172203259530083111007, 392612193624418743426095278799481813450132723309819723807,
  1163304008289040338969
]

private theorem localCoverage722 :
    indexedCliqueCoverage localPlan722 localIndex722 4434160599559 35184097190463 localTags722 = true := by decide +kernel

theorem localCovered722 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160599559 x) (upper : packedSubset x 35184097190463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan722 localIndex722 localIndexSound722
    localCoverage722 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows722 kept (equal rfl ▸ correct) noClique absent

private def localKeys723 : List Nat := []

private def localRows723 : List SemanticReceipt := []

private theorem alignedRows723 :
    localRows723.map SemanticReceipt.core = localKeys723.map (fun c => c % 2^36) := by rfl

private def localPlan723 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[53]'(by decide), batch3[31]'(by decide), batch5[49]'(by decide),
  batch7[34]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch9[12]'(by decide),
  batch9[13]'(by decide), batch9[46]'(by decide), batch9[47]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch11[4]'(by decide),
  batch11[6]'(by decide), batch12[41]'(by decide), batch13[14]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide),
  batch14[56]'(by decide), batch17[2]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide), batch17[54]'(by decide), batch30[34]'(by decide),
  batch30[55]'(by decide), batch33[12]'(by decide), batch33[17]'(by decide), batch34[59]'(by decide), batch36[37]'(by decide), batch39[22]'(by decide),
  batch43[55]'(by decide), batch49[0]'(by decide), batch49[1]'(by decide), batch49[2]'(by decide), batch49[6]'(by decide), batch49[7]'(by decide),
  batch49[8]'(by decide), batch49[25]'(by decide), batch50[19]'(by decide), batch53[16]'(by decide), batch53[49]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys723.contains
  exactCore := true

private def localIndex723 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩,
  ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433086792463, 3, [2, 3, 8, 9], 35⟩, ⟨4434160534295, 3, [0, 3, 8, 9], 29⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩,
  ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4502343205391, 3, [5, 6, 7, 8], 23⟩, ⟨4434160542503, 3, [0, 3, 4, 8], 33⟩,
  ⟨4434160599847, 3, [3, 7, 8, 9], 21⟩, ⟨4434194088727, 3, [3, 5, 6, 8], 35⟩, ⟨4434185765415, 3, [3, 7, 8, 9], 33⟩, ⟨4436299694631, 3, [5, 7, 8], 32⟩, ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩, ⟨4442750468903, 3, [3, 4, 7, 9], 23⟩,
  ⟨4458856596007, 3, [0, 3, 7, 8], 28⟩, ⟨4434161123871, 3, [3, 5, 7, 8], 33⟩, ⟨4434161123887, 3, [3, 5, 7, 8], 33⟩, ⟨4434161123895, 3, [3, 5, 7, 8], 33⟩, ⟨4434152735503, 3, [3, 5, 7, 8], 35⟩, ⟨4434161124119, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434161124135, 3, [3, 5, 7, 8], 33⟩, ⟨4434168988455, 3, [3, 4, 5, 8], 39⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4450266727207, 3, [3, 5, 7, 8], 25⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound723 : checkSeedIndex localPlan723 localIndex723 = true :=
  index_of_summary_map localPlan723 (by decide +kernel)

private def localTags723 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 392612238839646554278883332237555142591416759348036239393, 392612234455141642264844299905732657356571895179191128100, 393474277903396432826937748882920703133166625424264007707,
  3256601254607680139049144342970379946981235082668609565, 393378495469988552898226528503895053644929275952555229220, 3448164658739854662753715032651046163324459491512881162, 393282670654148226952941708178564433947862601907254071310,
  3256601254607680139049144342970379946981235082668605444, 392803808180639897993145179172764179753149128088901976100, 3448164658739854662753715032651046163324459491512881156, 393186880913811983828266096826328064462501368448082448397,
  3448164658739854662753715032651046163324459491512877061, 393186880913789683083067566203186528744227875661646139405, 63
]

private theorem localCoverage723 :
    indexedCliqueCoverage localPlan723 localIndex723 4434160599815 35184097190719 localTags723 = true := by decide +kernel

theorem localCovered723 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160599815 x) (upper : packedSubset x 35184097190719)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan723 localIndex723 localIndexSound723
    localCoverage723 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows723 kept (equal rfl ▸ correct) noClique absent

private def localKeys724 : List Nat := []

private def localRows724 : List SemanticReceipt := []

private theorem alignedRows724 :
    localRows724.map SemanticReceipt.core = localKeys724.map (fun c => c % 2^36) := by rfl

private def localPlan724 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[62]'(by decide), batch3[55]'(by decide), batch4[27]'(by decide),
  batch5[47]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch7[34]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide),
  batch8[37]'(by decide), batch8[50]'(by decide), batch9[13]'(by decide), batch9[44]'(by decide), batch9[47]'(by decide), batch10[52]'(by decide),
  batch10[55]'(by decide), batch11[37]'(by decide), batch12[39]'(by decide), batch13[14]'(by decide), batch13[19]'(by decide), batch14[50]'(by decide),
  batch14[51]'(by decide), batch14[52]'(by decide), batch14[53]'(by decide), batch15[59]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide),
  batch23[15]'(by decide), batch23[33]'(by decide), batch27[39]'(by decide), batch28[0]'(by decide), batch29[15]'(by decide), batch30[53]'(by decide),
  batch30[54]'(by decide), batch31[36]'(by decide), batch32[29]'(by decide), batch33[12]'(by decide), batch33[16]'(by decide), batch34[43]'(by decide),
  batch36[37]'(by decide), batch38[50]'(by decide), batch41[50]'(by decide), batch42[36]'(by decide), batch49[0]'(by decide), batch49[1]'(by decide),
  batch49[2]'(by decide), batch49[4]'(by decide), batch49[5]'(by decide), batch49[6]'(by decide), batch49[36]'(by decide), batch49[54]'(by decide),
  batch50[19]'(by decide), batch50[39]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys724.contains
  exactCore := true

private def localIndex724 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩,
  ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4434160534295, 3, [0, 3, 8, 9], 29⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435771212311, 3, [1, 7, 8], 28⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩,
  ⟨4433623728823, 3, [3, 7, 8, 9], 23⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433690837655, 3, [3, 6, 7, 8], 27⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434160599703, 3, [3, 7, 8, 9], 21⟩,
  ⟨4434152211111, 3, [3, 7, 8, 9], 23⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434185700007, 3, [3, 5, 8, 9], 31⟩, ⟨4434194088727, 3, [3, 5, 6, 8], 35⟩, ⟨4434194154007, 3, [3, 6, 7, 8], 27⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩,
  ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩, ⟨4442742080167, 3, [3, 7, 8, 9], 31⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4451340403351, 3, [3, 5, 7, 8], 25⟩, ⟨4434161123871, 3, [3, 5, 7, 8], 33⟩, ⟨4434161123887, 3, [3, 5, 7, 8], 33⟩,
  ⟨4434161123895, 3, [3, 5, 7, 8], 33⟩, ⟨4434161123991, 3, [3, 5, 7, 8], 33⟩, ⟨4434152735399, 3, [3, 5, 7, 8], 35⟩, ⟨4434152735503, 3, [3, 5, 7, 8], 35⟩, ⟨4434177376903, 3, [3, 5, 6, 8], 31⟩, ⟨4434194088631, 3, [3, 5, 6, 8], 39⟩,
  ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4434219319975, 2, [3, 4, 5, 6, 8], 28⟩
]

private theorem localIndexSound724 : checkSeedIndex localPlan724 localIndex724 = true :=
  index_of_summary_map localPlan724 (by decide +kernel)

private def localTags724 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 397113905121873552329544775624450297900072478535107805216, 395677190552311781524833499416141640172957910595913322544, 396060361205894254961055539605799161213663252060662136866,
  3448164658739854662753715032651046163324459491512877061, 2496328194345801266634984016470658695917823212479119397, 2298771080231360433397375990119332230351638521004818463, 395006755906019651290066879238680168552848857657958334489,
  1819864762097626364566894108993999438562640286406676503, 395294063743312897258839293464846482450506569818054393880, 2298771080231360433210452510877259542446352464873852954, 394815195424310934775213361232840970057012323740395634713,
  2298771080231360411963573686513702962192518262590541829, 394815192501307657731430956378902060380824032406153068569, 4405931987586821124263501281686605356150882707156766725, 396341711871257686471666860762761784071009981592585240589,
  2969248202153537123001800551877566426781794864085471240, 395677190552356383015230885344357516799903631575332487200, 2298771080231360411963576697205639224341901555878793264, 394910977857741108643351157423974987792911947187583844377,
  1724076483106915354918523036729262181455011279268810776, 392899540922522404988986934139774621977640292942322597907, 1819864762099018821269599512582862963784000139020603423, 395294063743312897258839293464846482450506569818054393880,
  1819864762097626385818962378043343792346189996920999962, 395102501800548555935154785724461943774645688897239580696, 26563297784744642022306686882672869183514
]

private theorem localCoverage724 :
    indexedCliqueCoverage localPlan724 localIndex724 4434160599687 35184097190847 localTags724 = true := by decide +kernel

theorem localCovered724 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160599687 x) (upper : packedSubset x 35184097190847)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan724 localIndex724 localIndexSound724
    localCoverage724 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows724 kept (equal rfl ▸ correct) noClique absent

private def localKeys725 : List Nat := []

private def localRows725 : List SemanticReceipt := []

private theorem alignedRows725 :
    localRows725.map SemanticReceipt.core = localKeys725.map (fun c => c % 2^36) := by rfl

private def localPlan725 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide),
  batch1[10]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[2]'(by decide),
  batch3[4]'(by decide), batch3[30]'(by decide), batch3[56]'(by decide), batch4[2]'(by decide), batch5[41]'(by decide), batch5[59]'(by decide),
  batch5[60]'(by decide), batch6[8]'(by decide), batch7[34]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide), batch8[48]'(by decide),
  batch9[10]'(by decide), batch9[43]'(by decide), batch9[44]'(by decide), batch9[46]'(by decide), batch10[0]'(by decide), batch10[52]'(by decide),
  batch10[53]'(by decide), batch12[4]'(by decide), batch12[39]'(by decide), batch12[41]'(by decide), batch13[14]'(by decide), batch13[18]'(by decide),
  batch13[19]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[52]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide),
  batch14[56]'(by decide), batch14[57]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[10]'(by decide),
  batch17[48]'(by decide), batch20[62]'(by decide), batch21[0]'(by decide), batch24[7]'(by decide), batch26[30]'(by decide), batch30[52]'(by decide),
  batch36[37]'(by decide), batch45[36]'(by decide), batch47[56]'(by decide), batch49[3]'(by decide), batch50[19]'(by decide), batch50[38]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys725.contains
  exactCore := true

private def localIndex725 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340127, 3, [3, 7, 8, 9], 27⟩,
  ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433623728727, 3, [3, 7, 8, 9], 27⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4433086792463, 3, [2, 3, 8, 9], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩,
  ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩,
  ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩,
  ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433624253015, 3, [3, 5, 7, 8], 35⟩, ⟨4433657283159, 3, [3, 6, 7, 8], 35⟩, ⟨4433086857807, 3, [2, 3, 8, 9], 25⟩,
  ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩, ⟨4433624253039, 3, [3, 5, 7, 8], 33⟩, ⟨4434152735335, 3, [3, 5, 7, 8], 35⟩, ⟨4434161123919, 3, [3, 5, 7, 8], 41⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433145578087, 3, [3, 5, 6, 8], 39⟩
]

private theorem localIndexSound725 : checkSeedIndex localPlan725 localIndex725 = true :=
  index_of_summary_map localPlan725 (by decide +kernel)

private def localTags725 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 393186910052454889291738530811231693568633602398243258399, 393186910052454889270408252615120194286452006874544214061, 394623670019734266029594525462692950630833589323676389421,
  3256601254607680139049144342970379946981235082668609559, 393665852998961889004597360301101648887125299049138225188, 3448164658739854662753715032651046163324459491512881162, 393282675038898447823508072829291974835167273483243622412,
  3256601254607680139049144342970379946981235082668605444, 393761642739298120899731592120587508215161633474019131428, 3448164658739854662753715032651046163324459491512881165, 393570019414423943381462046290832741113393571721401405465,
  3448164658739854662753715032651046163324459491512877061, 393282675038876147078143387359769547652170133500076232715, 2969248110027757063383897408405694610333386579583893567, 396635001726475486723835689392604947826742897478148882464,
  396635001726475486723835363918389308918367620044722999350, 394527842281002163703999419347395625647167503886859894818, 3448164658739854662753715032651046163324459491512877061, 393282675038920748568706603531661673030811615715804581904,
  393468282732134144862244960086854954351724845738490986509, 389124902596826499987284328699645349719918656178884608, 3448164658739854662753715032651046163324459491512877061, 393570019414468544871859107537115812513045380301291786267,
  3256601254607680139049144342970379946981235082668605517, 393665850075958603453662319178767998498774862411927846948, 2394559359065967566777144038602337396336323916542578698, 394713435359089077460772977409631613802667246408506998810,
  394713435359087679559661117046414656749623005267937267721, 397688620180111512054397107459578200605678724633663967241, 3160818821779622307883271846162057882137265992822624280, 397209700708418440198075309488687659185262893253353799714,
  3256601254607680139049144342970379946981235082937372686, 393665851537437950928490719098188583018443042573278511140, 3160818821779622307883271846162057882137265992552943626, 397784364613004958584850524312797818703289437949094264866,
  3256601254607680139049144342970379946981235082936782850, 392516487188984499617333108704161855731468321968218505252, 304947597313
]

private theorem localCoverage725 :
    indexedCliqueCoverage localPlan725 localIndex725 4434160599623 35184097190911 localTags725 = true := by decide +kernel

theorem localCovered725 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160599623 x) (upper : packedSubset x 35184097190911)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan725 localIndex725 localIndexSound725
    localCoverage725 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows725 kept (equal rfl ▸ correct) noClique absent

private def localKeys726 : List Nat := []

private def localRows726 : List SemanticReceipt := []

private theorem alignedRows726 :
    localRows726.map SemanticReceipt.core = localKeys726.map (fun c => c % 2^36) := by rfl

private def localPlan726 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch3[61]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide), batch7[59]'(by decide),
  batch8[37]'(by decide), batch8[50]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[26]'(by decide), batch9[55]'(by decide),
  batch10[2]'(by decide), batch10[46]'(by decide), batch10[55]'(by decide), batch11[6]'(by decide), batch11[37]'(by decide), batch11[51]'(by decide),
  batch11[57]'(by decide), batch13[17]'(by decide), batch13[19]'(by decide), batch14[53]'(by decide), batch14[57]'(by decide), batch17[13]'(by decide),
  batch19[46]'(by decide), batch20[48]'(by decide), batch23[29]'(by decide), batch23[33]'(by decide), batch23[58]'(by decide), batch27[39]'(by decide),
  batch28[0]'(by decide), batch29[3]'(by decide), batch29[5]'(by decide), batch29[25]'(by decide), batch29[51]'(by decide), batch30[32]'(by decide),
  batch30[39]'(by decide), batch30[54]'(by decide), batch30[61]'(by decide), batch31[36]'(by decide), batch31[40]'(by decide), batch31[61]'(by decide),
  batch32[20]'(by decide), batch32[29]'(by decide), batch32[35]'(by decide), batch32[37]'(by decide), batch32[38]'(by decide), batch33[16]'(by decide),
  batch33[45]'(by decide), batch34[5]'(by decide), batch34[43]'(by decide), batch34[59]'(by decide), batch36[37]'(by decide), batch37[60]'(by decide),
  batch38[50]'(by decide), batch39[22]'(by decide), batch39[26]'(by decide), batch41[30]'(by decide), batch41[50]'(by decide), batch42[47]'(by decide),
  batch43[55]'(by decide), batch47[46]'(by decide), batch47[48]'(by decide), batch47[57]'(by decide), batch48[37]'(by decide), batch48[39]'(by decide),
  batch49[26]'(by decide), batch49[60]'(by decide), batch50[19]'(by decide), batch50[39]'(by decide), batch50[63]'(by decide), batch53[16]'(by decide),
  batch53[18]'(by decide), batch53[19]'(by decide), batch53[49]'(by decide), batch53[50]'(by decide), batch55[2]'(by decide), batch55[3]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys726.contains
  exactCore := true

private def localIndex726 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434160538135, 3, [3, 4, 8, 9], 24⟩,
  ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435771212311, 3, [1, 7, 8], 28⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩,
  ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩,
  ⟨4433615344287, 3, [3, 4, 5, 8], 35⟩, ⟨4433615606327, 3, [4, 5, 7, 8], 33⟩, ⟨4433623732879, 3, [3, 4, 5, 8], 35⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433623994903, 3, [4, 5, 7, 8], 33⟩, ⟨4433690837655, 3, [3, 6, 7, 8], 27⟩,
  ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152215079, 3, [3, 7, 8, 9], 21⟩, ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4434152473127, 3, [5, 7, 8, 9], 25⟩, ⟨4434152935975, 3, [3, 4, 5, 7], 43⟩, ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩,
  ⟨4434160546327, 3, [2, 3, 4, 8], 33⟩, ⟨4434152211111, 3, [3, 7, 8, 9], 23⟩, ⟨4434160603663, 3, [3, 6, 7, 8], 39⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095447047, 3, [4, 6, 7, 8], 33⟩,
  ⟨4434177315351, 3, [3, 4, 6, 8], 35⟩, ⟨4434185700007, 3, [3, 5, 8, 9], 31⟩, ⟨4434185704087, 3, [3, 5, 6, 8], 27⟩, ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩, ⟨4434185703975, 3, [1, 3, 8, 9], 27⟩, ⟨4434194154007, 3, [3, 6, 7, 8], 27⟩,
  ⟨4434219319847, 3, [3, 6, 7, 8], 27⟩, ⟨4434227708439, 3, [3, 6, 7, 8], 27⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4436299694631, 3, [5, 7, 8], 32⟩, ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩, ⟨4442205536807, 3, [0, 7, 8], 30⟩,
  ⟨4442742080167, 3, [3, 7, 8, 9], 31⟩, ⟨4442750468903, 3, [3, 4, 7, 9], 23⟩, ⟨4442213663271, 3, [3, 4, 7, 9], 23⟩, ⟨4450803536535, 2, [3, 4, 5, 7, 8], 23⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4450266923559, 3, [1, 5, 7, 8], 25⟩,
  ⟨4458856596007, 3, [0, 3, 7, 8], 28⟩, ⟨4434152219431, 3, [3, 4, 7, 8], 43⟩, ⟨4434152223271, 3, [3, 4, 7, 8], 43⟩, ⟨4434152739367, 3, [3, 5, 7, 8], 33⟩, ⟨4434160603703, 3, [3, 6, 7, 8], 31⟩, ⟨4434160603927, 3, [3, 6, 7, 8], 27⟩,
  ⟨4434168992263, 3, [3, 4, 6, 8], 43⟩, ⟨4434186027559, 3, [3, 5, 7, 8], 49⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4434219319975, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433179132455, 3, [3, 4, 6, 8], 31⟩, ⟨4450266727207, 3, [3, 5, 7, 8], 25⟩,
  ⟨4451340407319, 3, [3, 4, 7, 8], 31⟩, ⟨4451332084263, 3, [1, 3, 7, 8], 25⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4707956376359, 3, [0, 3, 5, 8], 24⟩, ⟨4434152215223, 3, [3, 4, 5, 8], 33⟩, ⟨4434152215351, 3, [3, 4, 5, 8], 33⟩
]

private theorem localIndexSound726 : checkSeedIndex localPlan726 localIndex726 = true :=
  index_of_summary_map localPlan726 (by decide +kernel)

private def localTags726 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 3448164750977120073189147573081385440514014872097259551, 3160818821779622329286245917086759413616430016884707384, 397209750398827380692170187229383587694001154970781745186,
  3448164658739854662753715032651046163324477277244362822, 484981872432097602270157240098520793405034137577918497, 393372501760830026808597563397658060027748674543354511373, 393857409004508230498732346188745446453532979322002345984,
  395677215397127395628233425247154622254210777006650036230, 1819864762097640316148803026286216837385318037809659908, 399508462927581107307813682382357025265819682666259742744, 397209750399652508264661530621551682099696353885766619210,
  3448164749862082813116907981549151665078008644082733124, 1245160027167316022933849157100838522317256587932143662, 393282672115783665011846701831337340817933650023117160466, 6040243040041073785768443993364871585550200280829071368,
  2969248110027757063383897408405694610333386579583893512, 397880142662062644384785889823746889638316168818324471840, 394527808666173204309942842343126614989535367058613735476, 395198320772300197686307409064342948387760478914760409122,
  3448164658739854662753715032651046163324459491512877061, 2496317963434319631519553560761181348273137662497394699, 1724076574942777219392374013391362801727291200179798047, 4405931987586821124263503098986209323779984252056244300,
  3543948553069548463693038366298161444731910337900707853, 398838023988640853948989069688986937948196171611195969573, 396437492842563194940172508605768162075726797135220244506, 1724076483108318019744354080467200936257408936707559425,
  392612253545316843810737264575637185783101901687251009555, 26563489575447521639542981965444412477450
]

private theorem localCoverage726 :
    indexedCliqueCoverage localPlan726 localIndex726 4434160603655 35184097194943 localTags726 = true := by decide +kernel

theorem localCovered726 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160603655 x) (upper : packedSubset x 35184097194943)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan726 localIndex726 localIndexSound726
    localCoverage726 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows726 kept (equal rfl ▸ correct) noClique absent

private def localKeys727 : List Nat := []

private def localRows727 : List SemanticReceipt := []

private theorem alignedRows727 :
    localRows727.map SemanticReceipt.core = localKeys727.map (fun c => c % 2^36) := by rfl

private def localPlan727 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[60]'(by decide), batch7[57]'(by decide), batch8[48]'(by decide),
  batch9[10]'(by decide), batch9[26]'(by decide), batch9[43]'(by decide), batch10[0]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide),
  batch13[19]'(by decide), batch17[1]'(by decide), batch19[43]'(by decide), batch19[45]'(by decide), batch25[26]'(by decide), batch30[61]'(by decide),
  batch36[37]'(by decide), batch47[56]'(by decide), batch48[38]'(by decide), batch50[19]'(by decide), batch50[38]'(by decide), batch56[35]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys727.contains
  exactCore := true

private def localIndex727 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩,
  ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4433615344223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344247, 3, [3, 4, 5, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4434160603663, 3, [3, 6, 7, 8], 39⟩,
  ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩, ⟨4434152735335, 3, [3, 5, 7, 8], 35⟩, ⟨4434160603735, 3, [3, 6, 7, 8], 27⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433145578087, 3, [3, 5, 6, 8], 39⟩, ⟨4434152215159, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound727 : checkSeedIndex localPlan727 localIndex727 = true :=
  index_of_summary_map localPlan727 (by decide +kernel)

private def localTags727 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 392324856465189992183396196933270359624611264570761150495, 392324856465189992162232072949705989193844717307422707725, 392899558460275833071209904816974482646410073531931037709,
  392707983364396778427748991135898228080328281511248072709, 287435080171570496554649917175629230319549236168036368, 3160818821779622307883271846162057882137266168646664196, 393378461855383981503110120303245358100878666580996915234,
  3448164749639075020651927548571007569092758736744353813, 1245160025918473270740569980454057299674098098193305608, 393857346250814750986561367324865191876298808054818996242, 287354607644009769853826848597826862880654966368178179,
  3160818821779622307883271846162057882137266168646664196, 393378461855383981503110120303245358100878666580996915234, 3448164749639075020651927548571007569092758736744353814, 1245160025918473270740569980455266225493712727368011784,
  393857346250814750986561367324865191876298808054818996242, 24160437799516458350827527955833472618499
]

private theorem localCoverage727 :
    indexedCliqueCoverage localPlan727 localIndex727 4434160603719 35184097195007 localTags727 = true := by decide +kernel

theorem localCovered727 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160603719 x) (upper : packedSubset x 35184097195007)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan727 localIndex727 localIndexSound727
    localCoverage727 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows727 kept (equal rfl ▸ correct) noClique absent

private def localKeys728 : List Nat := []

private def localRows728 : List SemanticReceipt := []

private theorem alignedRows728 :
    localRows728.map SemanticReceipt.core = localKeys728.map (fun c => c % 2^36) := by rfl

private def localPlan728 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch1[62]'(by decide), batch2[55]'(by decide), batch3[19]'(by decide), batch3[56]'(by decide),
  batch5[47]'(by decide), batch5[60]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch7[57]'(by decide), batch7[59]'(by decide),
  batch8[37]'(by decide), batch8[50]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch10[2]'(by decide), batch10[53]'(by decide),
  batch10[55]'(by decide), batch11[6]'(by decide), batch11[34]'(by decide), batch13[14]'(by decide), batch13[16]'(by decide), batch13[19]'(by decide),
  batch14[53]'(by decide), batch14[54]'(by decide), batch14[57]'(by decide), batch17[3]'(by decide), batch19[37]'(by decide), batch19[39]'(by decide),
  batch20[47]'(by decide), batch23[25]'(by decide), batch23[33]'(by decide), batch23[34]'(by decide), batch23[63]'(by decide), batch24[14]'(by decide),
  batch24[46]'(by decide), batch26[26]'(by decide), batch26[32]'(by decide), batch27[39]'(by decide), batch28[0]'(by decide), batch29[15]'(by decide),
  batch29[27]'(by decide), batch30[31]'(by decide), batch30[58]'(by decide), batch30[59]'(by decide), batch30[60]'(by decide), batch31[10]'(by decide),
  batch31[22]'(by decide), batch31[36]'(by decide), batch32[18]'(by decide), batch33[12]'(by decide), batch33[45]'(by decide), batch34[5]'(by decide),
  batch34[59]'(by decide), batch35[49]'(by decide), batch41[26]'(by decide), batch42[39]'(by decide), batch47[46]'(by decide), batch48[32]'(by decide),
  batch48[33]'(by decide), batch48[34]'(by decide), batch48[35]'(by decide), batch48[36]'(by decide), batch48[41]'(by decide), batch48[51]'(by decide),
  batch49[37]'(by decide), batch49[48]'(by decide), batch49[59]'(by decide), batch50[19]'(by decide), batch52[25]'(by decide), batch52[27]'(by decide),
  batch53[16]'(by decide), batch53[17]'(by decide), batch55[0]'(by decide), batch55[1]'(by decide), batch55[37]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys728.contains
  exactCore := true

private def localIndex728 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615604279, 3, [4, 5, 7, 8], 33⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433623738903, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433624189527, 3, [3, 5, 7, 8], 39⟩, ⟨4433624451607, 2, [3, 5, 6, 7, 8], 30⟩,
  ⟨4433632119559, 3, [3, 4, 6, 8], 31⟩, ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩, ⟨4433657285143, 3, [3, 6, 7, 8], 27⟩, ⟨4433690837655, 3, [3, 6, 7, 8], 27⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩,
  ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434160536215, 3, [0, 3, 8, 9], 21⟩, ⟨4434160601615, 3, [3, 6, 7, 8], 39⟩, ⟨4434160601623, 3, [3, 7, 8, 9], 21⟩, ⟨4434160601639, 3, [3, 7, 8, 9], 28⟩, ⟨4434160861719, 3, [4, 5, 7, 8], 31⟩,
  ⟨4434161060375, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434177313319, 3, [3, 4, 6, 8], 35⟩, ⟨4434194088727, 3, [3, 5, 6, 8], 35⟩, ⟨4434219319847, 3, [3, 6, 7, 8], 27⟩, ⟨4434227708439, 3, [3, 6, 7, 8], 27⟩,
  ⟨4436299694631, 3, [5, 7, 8], 32⟩, ⟨4437910309415, 3, [3, 5, 6, 7], 27⟩, ⟨4450803534487, 2, [3, 5, 6, 7, 8], 23⟩, ⟨4451340405271, 3, [2, 3, 7, 8], 25⟩, ⟨4434152219431, 3, [3, 4, 7, 8], 43⟩, ⟨4434160601655, 3, [3, 6, 7, 8], 31⟩,
  ⟨4434160601687, 3, [3, 6, 7, 8], 27⟩, ⟨4434152213095, 3, [3, 4, 5, 8], 35⟩, ⟨4434152213159, 3, [3, 4, 5, 8], 29⟩, ⟨4434160601879, 3, [3, 6, 7, 8], 25⟩, ⟨4434160609831, 3, [3, 4, 7, 8], 43⟩, ⟨4434152475175, 3, [4, 5, 7, 8], 45⟩,
  ⟨4434177378839, 3, [3, 6, 7, 8], 31⟩, ⟨4434185702055, 3, [3, 5, 6, 8], 39⟩, ⟨4434185767463, 3, [3, 6, 7, 8], 39⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4442742082343, 3, [3, 4, 6, 7], 29⟩, ⟨4442742147623, 3, [3, 4, 6, 7], 29⟩,
  ⟨4450266727207, 3, [3, 5, 7, 8], 25⟩, ⟨4450266728999, 3, [3, 4, 7, 8], 31⟩, ⟨4434152213175, 3, [3, 4, 5, 8], 33⟩, ⟨4434152213303, 3, [3, 4, 5, 8], 33⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound728 : checkSeedIndex localPlan728 localIndex728 = true :=
  index_of_summary_map localPlan728 (by decide +kernel)

private def localTags728 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 397497097698315107115447692078595411476469626917395300378, 1819864762097626386146082071491979014593008590875000863, 392324847787724728237645449535450854268075500268018008088,
  393474245750247509579531222030269017847705389642922201145, 395198335387225967390787439503546946428393831559808946242, 1724076484021246247956089747844749050129945545243103265, 399221076260141891174260871983199044019185682923384209427,
  1724076483108327547681779984100347299513014685395259462, 393378463317064033302946032605056498045877040920372183059, 396533227136690452026781413258608416108271534361841504307, 2298771080231360412176133651123203738438082873447415813,
  2298771080231360411963576776459188922565418210083864601, 392516517881409525681646688116493724748224453788808380441, 2969248201261499148236712902381662045646683372648927232, 399406676645493070060387399392371499335200504409621921824,
  1245219856140357006088097015429902440917408533337608198, 396156105639345231351075909528712151871023137545600040978, 398353109345618589850970264591446343917078297039199862789, 383237973979341905565850161512697680281664835284373531,
  484980319852810812232968858165331954821660620041293868, 392995365738631722125150624243492125858057736646795853837, 478910702594063286646396794999286476310255497873002530, 398065763508658357496099821404957355635891103540512096302,
  484936473868461571421631159838689783806907712374116375, 1819864762097626386130179152031061513905768816393916444, 395581408119395907384703602244319735755385891403706466328, 5625290284078953002145958531077
]

private theorem localCoverage728 :
    indexedCliqueCoverage localPlan728 localIndex728 4434160601607 35184097192959 localTags728 = true := by decide +kernel

theorem localCovered728 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160601607 x) (upper : packedSubset x 35184097192959)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan728 localIndex728 localIndexSound728
    localCoverage728 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows728 kept (equal rfl ▸ correct) noClique absent

private def localKeys729 : List Nat := []

private def localRows729 : List SemanticReceipt := []

private theorem alignedRows729 :
    localRows729.map SemanticReceipt.core = localKeys729.map (fun c => c % 2^36) := by rfl

private def localPlan729 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch3[61]'(by decide), batch5[60]'(by decide),
  batch5[63]'(by decide), batch7[57]'(by decide), batch7[59]'(by decide), batch8[37]'(by decide), batch8[50]'(by decide), batch9[12]'(by decide),
  batch9[13]'(by decide), batch9[26]'(by decide), batch9[55]'(by decide), batch10[2]'(by decide), batch10[53]'(by decide), batch11[34]'(by decide),
  batch13[16]'(by decide), batch13[19]'(by decide), batch14[53]'(by decide), batch14[57]'(by decide), batch19[37]'(by decide), batch19[39]'(by decide),
  batch20[50]'(by decide), batch23[25]'(by decide), batch23[33]'(by decide), batch23[34]'(by decide), batch24[47]'(by decide), batch25[26]'(by decide),
  batch25[39]'(by decide), batch27[39]'(by decide), batch28[0]'(by decide), batch29[5]'(by decide), batch29[27]'(by decide), batch30[58]'(by decide),
  batch30[60]'(by decide), batch31[36]'(by decide), batch31[40]'(by decide), batch32[18]'(by decide), batch32[37]'(by decide), batch33[45]'(by decide),
  batch34[5]'(by decide), batch34[59]'(by decide), batch35[49]'(by decide), batch36[37]'(by decide), batch41[26]'(by decide), batch42[39]'(by decide),
  batch45[28]'(by decide), batch47[46]'(by decide), batch47[48]'(by decide), batch48[32]'(by decide), batch48[34]'(by decide), batch48[35]'(by decide),
  batch48[39]'(by decide), batch48[51]'(by decide), batch49[48]'(by decide), batch49[59]'(by decide), batch50[19]'(by decide), batch50[39]'(by decide),
  batch52[25]'(by decide), batch52[27]'(by decide), batch53[17]'(by decide), batch55[0]'(by decide), batch55[1]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys729.contains
  exactCore := true

private def localIndex729 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434160538135, 3, [3, 4, 8, 9], 24⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩,
  ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615608343, 3, [3, 4, 7, 8], 33⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433623738903, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433632123399, 3, [3, 4, 6, 8], 31⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433648900631, 3, [3, 6, 7, 8], 27⟩, ⟨4433690837655, 3, [3, 6, 7, 8], 27⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434160601615, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434160601639, 3, [3, 7, 8, 9], 28⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4434177313319, 3, [3, 4, 6, 8], 35⟩, ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩, ⟨4434219319847, 3, [3, 6, 7, 8], 27⟩,
  ⟨4434227708439, 3, [3, 6, 7, 8], 27⟩, ⟨4436299694631, 3, [5, 7, 8], 32⟩, ⟨4437910309415, 3, [3, 5, 6, 7], 27⟩, ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩, ⟨4450803534487, 2, [3, 5, 6, 7, 8], 23⟩, ⟨4451340405271, 3, [2, 3, 7, 8], 25⟩,
  ⟨4433623734871, 3, [3, 6, 7, 8], 27⟩, ⟨4434152219431, 3, [3, 4, 7, 8], 43⟩, ⟨4434152223271, 3, [3, 4, 7, 8], 43⟩, ⟨4434160601655, 3, [3, 6, 7, 8], 31⟩, ⟨4434152213095, 3, [3, 4, 5, 8], 35⟩, ⟨4434152213159, 3, [3, 4, 5, 8], 29⟩,
  ⟨4434160603927, 3, [3, 6, 7, 8], 27⟩, ⟨4434152475175, 3, [4, 5, 7, 8], 45⟩, ⟨4434185702055, 3, [3, 5, 6, 8], 39⟩, ⟨4434185767463, 3, [3, 6, 7, 8], 39⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4434219319975, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4442742082343, 3, [3, 4, 6, 7], 29⟩, ⟨4442742147623, 3, [3, 4, 6, 7], 29⟩, ⟨4450266728999, 3, [3, 4, 7, 8], 31⟩, ⟨4434152213175, 3, [3, 4, 5, 8], 33⟩, ⟨4434152213303, 3, [3, 4, 5, 8], 33⟩
]

private theorem localIndexSound729 : checkSeedIndex localPlan729 localIndex729 = true :=
  index_of_summary_map localPlan729 (by decide +kernel)

private def localTags729 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 396443490937228786690302885102876333611127986255686467610, 1245160026922023478588313106064506432558947198237147167, 392324865234199816147649582171814985490390740626721406994,
  3065036388863753952610729809156572023326724987255328815, 2298771080231360433345453972221158687409714734463914014, 383128271127736861289809798388325220927837267204444211, 3256601254607680139049144342970379946981235082671292421,
  393474266211271834877522328244472982870727360950407790628, 394144762148954348401389277525952409030927805908903071793, 393570090935856099277215234830485768411899359965913550865, 4405931987586821123977605348099425421439427996671414283,
  395485666608636012918641954257693118510474004069826560013, 3256601254607680139049144342970379946981235082668609568, 394240509505743108929776738448444973618311253982511497252, 392899543845437864702968598619980157850002475464294207507,
  395671198395243295828390477625890687240071911235794505741, 484967166338074834106705025001837508281221605778194437, 392995335047298055410316459878879198505121222648877154317, 287435080349976458184433277185865022532922706703487005,
  2394559359065967566777140795252703648013303729877221380, 393570004798827746613861897002049356244376590467704225818, 478910702594044550103316617342653462898342063495581699, 2969248110027757063383897408405693855177418684815441966,
  394815154502421194045798492650514776029483662082098397216, 1881589023841188057111
]

private theorem localCoverage729 :
    indexedCliqueCoverage localPlan729 localIndex729 4434160605703 35184097197055 localTags729 = true := by decide +kernel

theorem localCovered729 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160605703 x) (upper : packedSubset x 35184097197055)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan729 localIndex729 localIndexSound729
    localCoverage729 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows729 kept (equal rfl ▸ correct) noClique absent

private def localKeys730 : List Nat := []

private def localRows730 : List SemanticReceipt := []

private theorem alignedRows730 :
    localRows730.map SemanticReceipt.core = localKeys730.map (fun c => c % 2^36) := by rfl

private def localPlan730 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch3[30]'(by decide), batch3[33]'(by decide), batch3[34]'(by decide), batch3[61]'(by decide), batch4[2]'(by decide),
  batch4[4]'(by decide), batch4[14]'(by decide), batch4[28]'(by decide), batch5[49]'(by decide), batch6[2]'(by decide), batch6[8]'(by decide),
  batch6[12]'(by decide), batch7[7]'(by decide), batch7[34]'(by decide), batch8[50]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide),
  batch11[37]'(by decide), batch13[19]'(by decide), batch19[29]'(by decide), batch19[30]'(by decide), batch19[31]'(by decide), batch19[32]'(by decide),
  batch19[33]'(by decide), batch20[43]'(by decide), batch20[46]'(by decide), batch23[18]'(by decide), batch23[20]'(by decide), batch23[21]'(by decide),
  batch23[22]'(by decide), batch23[33]'(by decide), batch28[0]'(by decide), batch29[0]'(by decide), batch30[56]'(by decide), batch30[57]'(by decide),
  batch30[61]'(by decide), batch32[33]'(by decide), batch34[29]'(by decide), batch34[43]'(by decide), batch34[44]'(by decide), batch35[48]'(by decide),
  batch37[28]'(by decide), batch42[38]'(by decide), batch45[27]'(by decide), batch47[4]'(by decide), batch47[43]'(by decide), batch47[44]'(by decide),
  batch47[46]'(by decide), batch47[48]'(by decide), batch48[27]'(by decide), batch48[28]'(by decide), batch48[29]'(by decide), batch48[30]'(by decide),
  batch48[31]'(by decide), batch48[40]'(by decide), batch49[43]'(by decide), batch49[58]'(by decide), batch50[5]'(by decide), batch50[19]'(by decide),
  batch50[20]'(by decide), batch50[40]'(by decide), batch56[34]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys730.contains
  exactCore := true

private def localIndex730 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615349271, 3, [3, 4, 6, 7], 35⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩,
  ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433648895511, 3, [3, 6, 7, 8], 39⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩,
  ⟨4435771212311, 3, [1, 7, 8], 28⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩, ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩, ⟨4433615603239, 3, [3, 4, 7, 8], 41⟩, ⟨4433623729695, 3, [3, 6, 7, 8], 35⟩, ⟨4433623729719, 3, [3, 6, 7, 8], 35⟩, ⟨4433623729751, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433623729815, 3, [3, 6, 7, 8], 27⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433078470183, 3, [3, 4, 8, 9], 27⟩, ⟨4434160600591, 3, [3, 6, 7, 8], 29⟩, ⟨4434160600599, 3, [3, 6, 7, 8], 27⟩,
  ⟨4434160603663, 3, [3, 6, 7, 8], 39⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4436836566567, 3, [3, 5, 8], 27⟩,
  ⟨4442205275687, 3, [3, 4, 7, 8], 41⟩, ⟨4450266662439, 3, [3, 4, 7, 8], 33⟩, ⟨4433623730071, 3, [3, 6, 7, 8], 35⟩, ⟨4433690838679, 3, [3, 6, 7, 8], 31⟩, ⟨4434152212071, 3, [3, 4, 5, 8], 35⟩, ⟨4434152212263, 3, [3, 4, 5, 8], 29⟩,
  ⟨4434152219431, 3, [3, 4, 7, 8], 43⟩, ⟨4434152223271, 3, [3, 4, 7, 8], 43⟩, ⟨4434160600623, 3, [3, 6, 7, 8], 39⟩, ⟨4434160600719, 3, [3, 6, 7, 8], 35⟩, ⟨4434152212135, 3, [3, 4, 5, 8], 29⟩, ⟨4434160600847, 3, [3, 6, 7, 8], 35⟩,
  ⟨4434160600855, 3, [3, 6, 7, 8], 35⟩, ⟨4433078478375, 3, [0, 3, 4, 8], 35⟩, ⟨4434185701031, 3, [3, 5, 6, 8], 39⟩, ⟨4434185766439, 3, [3, 6, 7, 8], 39⟩, ⟨4434219255463, 3, [3, 4, 6, 8], 31⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4433145579047, 3, [3, 4, 6, 8], 31⟩, ⟨4434227709463, 3, [3, 6, 7, 8], 31⟩, ⟨4434160600631, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound730 : checkSeedIndex localPlan730 localIndex730 = true :=
  index_of_summary_map localPlan730 (by decide +kernel)

private def localTags730 : Array Nat :=
  #[
  2298771080231360412176133651123203738438082632658321420, 396251926071215841410287783983297540059776211191995170841, 2298771080231360411963577964863492288057246215795642408, 478910794496807629310081815005843038558287264201965593,
  394904952086847205934293449889480591610706145904283484173, 395868809401760904452319361064522504497779552503684333631, 287354607331802739898070186214812526188101259580477452, 393953138915157815556617508063484142306219591421223305220,
  394048946101588631959456286344392934491574384732609187865, 6040221117516518245895442574077772727058832007753437229, 397880209799169684664421550645264165155700452661813051395, 394623662620367897390388169314054164764572001846594113573,
  389152671840164454455858173341747484136990714531086341, 392420633142710015682043077919226595730690766195959595013, 394432068524725048070312442007207375091186818623515987989, 4405931987586821123977606457275566733842012021362851844,
  670475569722028812599494085704929020897142276798877742, 2969248110027757063383897408405694610333386579583893512, 397784447919044313940927166315615574692403660051506593824, 2969248110027757063383897408405693855182203648019075084,
  484943781376647885653855336519911511209106354245603363, 2490341791983227017628437837943083635804101224978911259, 395766979367350257701994135304204879209391873324842946607, 2298771080231360412176133651123203738438082873446891525,
  1724076483108318700392161027552568230415310365803544601, 393282673577285313572088494840441128154894637615673770003, 478910702594063286620435310712656967274964836331819015, 395868825569936379481343977958440696867153559304377532462,
  484943781376659455316641216455680450323533621430915084, 394432068524725048070312442007207375091171319851781066775, 1245219856140357006088092653046470873655598697846931460, 147613339332357845748079510999880340390480044888110
]

private theorem localCoverage730 :
    indexedCliqueCoverage localPlan730 localIndex730 4434160600583 35184097196031 localTags730 = true := by decide +kernel

theorem localCovered730 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160600583 x) (upper : packedSubset x 35184097196031)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan730 localIndex730 localIndexSound730
    localCoverage730 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows730 kept (equal rfl ▸ correct) noClique absent

private def localKeys731 : List Nat := []

private def localRows731 : List SemanticReceipt := []

private theorem alignedRows731 :
    localRows731.map SemanticReceipt.core = localKeys731.map (fun c => c % 2^36) := by rfl

private def localPlan731 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch3[34]'(by decide), batch4[4]'(by decide), batch4[14]'(by decide), batch5[63]'(by decide), batch6[12]'(by decide),
  batch7[7]'(by decide), batch8[50]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch11[34]'(by decide), batch13[19]'(by decide),
  batch19[29]'(by decide), batch19[31]'(by decide), batch19[32]'(by decide), batch20[43]'(by decide), batch20[46]'(by decide), batch23[18]'(by decide),
  batch23[20]'(by decide), batch23[21]'(by decide), batch23[22]'(by decide), batch23[25]'(by decide), batch23[27]'(by decide), batch28[0]'(by decide),
  batch29[0]'(by decide), batch30[57]'(by decide), batch30[58]'(by decide), batch32[33]'(by decide), batch34[43]'(by decide), batch34[44]'(by decide),
  batch35[48]'(by decide), batch37[28]'(by decide), batch42[38]'(by decide), batch45[27]'(by decide), batch47[4]'(by decide), batch47[43]'(by decide),
  batch47[44]'(by decide), batch47[46]'(by decide), batch48[29]'(by decide), batch48[31]'(by decide), batch48[40]'(by decide), batch49[43]'(by decide),
  batch49[58]'(by decide), batch50[5]'(by decide), batch50[19]'(by decide), batch50[20]'(by decide), batch50[40]'(by decide), batch56[34]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys731.contains
  exactCore := true

private def localIndex731 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615349271, 3, [3, 4, 6, 7], 35⟩, ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩,
  ⟨4433648895511, 3, [3, 6, 7, 8], 39⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩, ⟨4433615603239, 3, [3, 4, 7, 8], 41⟩, ⟨4433623729695, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433623729719, 3, [3, 6, 7, 8], 35⟩, ⟨4433623729751, 3, [3, 6, 7, 8], 35⟩, ⟨4433623729815, 3, [3, 6, 7, 8], 27⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623731727, 3, [3, 6, 7, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩,
  ⟨4433078470183, 3, [3, 4, 8, 9], 27⟩, ⟨4434160600599, 3, [3, 6, 7, 8], 27⟩, ⟨4434160601615, 3, [3, 6, 7, 8], 39⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩,
  ⟨4436836566567, 3, [3, 5, 8], 27⟩, ⟨4442205275687, 3, [3, 4, 7, 8], 41⟩, ⟨4450266662439, 3, [3, 4, 7, 8], 33⟩, ⟨4433623730071, 3, [3, 6, 7, 8], 35⟩, ⟨4433690838679, 3, [3, 6, 7, 8], 31⟩, ⟨4434152212071, 3, [3, 4, 5, 8], 35⟩,
  ⟨4434152212263, 3, [3, 4, 5, 8], 29⟩, ⟨4434152219431, 3, [3, 4, 7, 8], 43⟩, ⟨4434152212135, 3, [3, 4, 5, 8], 29⟩, ⟨4434160600855, 3, [3, 6, 7, 8], 35⟩, ⟨4433078478375, 3, [0, 3, 4, 8], 35⟩, ⟨4434185701031, 3, [3, 5, 6, 8], 39⟩,
  ⟨4434185766439, 3, [3, 6, 7, 8], 39⟩, ⟨4434219255463, 3, [3, 4, 6, 8], 31⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433145579047, 3, [3, 4, 6, 8], 31⟩, ⟨4434227709463, 3, [3, 6, 7, 8], 31⟩, ⟨4434160600631, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound731 : checkSeedIndex localPlan731 localIndex731 = true :=
  index_of_summary_map localPlan731 (by decide +kernel)

private def localTags731 : Array Nat :=
  #[
  2298771080231360412176133651123203738438082632658321420, 395198319310107223983003752635314836267269205386707206169, 2298771080231360411963576776428965168320113041950445597, 394048903808739666076940296829339405408579968785131896857,
  1819864762097640316148803026286216837379407063297687556, 396054323742206714932175513346967786471248362765429571608, 1245219856140357006088092653000606566687312029130428463, 394527829126439284874959508949118732163062782863885926418,
  393282670653723124420844617959224935874303542339132260357, 6040207964001773760710007222785361541741552100035661858, 395767018735746382811379169930900360672447861174193881091, 396826560746258846304267873815258402595828298600613089308,
  395671259686498501926067658765743658257184277383211515908, 4405931987586821124263502148248259060374212700852649989, 393468237516637320402835706266567585197250354813484597261, 373668642893
]

private theorem localCoverage731 :
    indexedCliqueCoverage localPlan731 localIndex731 4434160602631 35184097198079 localTags731 = true := by decide +kernel

theorem localCovered731 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160602631 x) (upper : packedSubset x 35184097198079)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan731 localIndex731 localIndexSound731
    localCoverage731 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows731 kept (equal rfl ▸ correct) noClique absent

private def localKeys732 : List Nat := [4434160730639, 4434160730647, 4434160730655, 4434160730663, 4434160730671, 4434160730679, 4709038637607]

private def localRows732 : List SemanticReceipt := [(ofCompact SevenBitmap.row626 SevenBitmap.bank626 SevenBitmap.checked626), (ofCompact SevenBitmap.row627 SevenBitmap.bank627 SevenBitmap.checked627), (ofCompact SevenBitmap.row628 SevenBitmap.bank628 SevenBitmap.checked628), (ofCompact SevenBitmap.row629 SevenBitmap.bank629 SevenBitmap.checked629), (ofCompact SevenBitmap.row630 SevenBitmap.bank630 SevenBitmap.checked630), (ofCompact SevenBitmap.row631 SevenBitmap.bank631 SevenBitmap.checked631), (ofCompact SevenBitmap.row629 SevenBitmap.bank629 SevenBitmap.checked629)]

private theorem alignedRows732 :
    localRows732.map SemanticReceipt.core = localKeys732.map (fun c => c % 2^36) := by rfl

private def localPlan732 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[36]'(by decide), batch1[47]'(by decide),
  batch1[53]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch1[62]'(by decide), batch2[6]'(by decide), batch2[10]'(by decide),
  batch2[17]'(by decide), batch2[18]'(by decide), batch2[22]'(by decide), batch2[27]'(by decide), batch2[33]'(by decide), batch5[46]'(by decide),
  batch5[49]'(by decide), batch5[53]'(by decide), batch6[58]'(by decide), batch7[21]'(by decide), batch7[34]'(by decide), batch7[43]'(by decide),
  batch7[56]'(by decide), batch8[15]'(by decide), batch9[56]'(by decide), batch9[57]'(by decide), batch10[8]'(by decide), batch10[27]'(by decide),
  batch10[44]'(by decide), batch10[46]'(by decide), batch11[4]'(by decide), batch11[17]'(by decide), batch13[18]'(by decide), batch13[19]'(by decide),
  batch14[50]'(by decide), batch14[51]'(by decide), batch14[56]'(by decide), batch14[57]'(by decide), batch15[21]'(by decide), batch16[51]'(by decide),
  batch17[10]'(by decide), batch17[12]'(by decide), batch17[13]'(by decide), batch17[54]'(by decide), batch17[61]'(by decide), batch18[51]'(by decide),
  batch19[2]'(by decide), batch23[56]'(by decide), batch23[59]'(by decide), batch24[15]'(by decide), batch25[13]'(by decide), batch25[19]'(by decide),
  batch26[41]'(by decide), batch29[25]'(by decide), batch29[28]'(by decide), batch30[32]'(by decide), batch30[62]'(by decide), batch31[8]'(by decide),
  batch31[10]'(by decide), batch31[26]'(by decide), batch31[27]'(by decide), batch31[28]'(by decide), batch31[60]'(by decide), batch32[27]'(by decide),
  batch32[28]'(by decide), batch32[55]'(by decide), batch33[19]'(by decide), batch33[32]'(by decide), batch33[45]'(by decide), batch33[50]'(by decide),
  batch34[24]'(by decide), batch34[59]'(by decide), batch36[37]'(by decide), batch37[60]'(by decide), batch39[26]'(by decide), batch39[36]'(by decide),
  batch41[34]'(by decide), batch42[47]'(by decide), batch42[48]'(by decide), batch43[55]'(by decide), batch47[11]'(by decide), batch49[0]'(by decide),
  batch49[1]'(by decide), batch49[2]'(by decide), batch49[62]'(by decide), batch50[49]'(by decide), batch53[22]'(by decide), batch53[49]'(by decide),
  batch53[51]'(by decide), batch53[53]'(by decide), batch53[55]'(by decide), batch55[10]'(by decide), batch55[17]'(by decide), batch55[37]'(by decide),
  batch55[42]'(by decide), batch55[49]'(by decide), batch55[52]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys732.contains
  exactCore := true

private def localIndex732 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩,
  ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433623736847, 3, [3, 4, 7, 8], 33⟩,
  ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433624195607, 2, [4, 5, 6, 7, 8], 29⟩, ⟨4433640505871, 3, [4, 5, 8, 9], 24⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682973207, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4434160542231, 3, [0, 3, 4, 8], 31⟩, ⟨4434169053719, 3, [4, 5, 8, 9], 23⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩,
  ⟨4434219385367, 3, [3, 6, 7, 8], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩,
  ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4502343205391, 3, [5, 6, 7, 8], 23⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨22025801515543, 3, [0, 7, 8, 9], 19⟩,
  ⟨22026338320935, 3, [3, 4, 7, 9], 19⟩, ⟨4433623990839, 3, [4, 5, 7, 8], 33⟩, ⟨4433623998999, 2, [4, 5, 6, 7, 8], 31⟩, ⟨4433624515095, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433640505911, 3, [4, 5, 8, 9], 24⟩, ⟨4433641030159, 3, [5, 6, 7, 8], 31⟩,
  ⟨4433657807383, 3, [3, 5, 6, 7, 8], 41⟩, ⟨4434152473127, 3, [5, 7, 8, 9], 25⟩, ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩, ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩, ⟨4434160607783, 3, [3, 4, 7, 8], 31⟩, ⟨4433087062567, 3, [0, 4, 5, 8], 41⟩,
  ⟨4434160861719, 3, [4, 5, 7, 8], 31⟩, ⟨4434161123855, 3, [3, 5, 7, 8], 29⟩, ⟨4434161123863, 3, [3, 5, 7, 8], 21⟩, ⟨4434161123879, 3, [3, 5, 7, 8], 21⟩, ⟨4434168988199, 3, [4, 5, 8, 9], 23⟩, ⟨4434177835543, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433104093735, 3, [3, 4, 5, 8], 31⟩, ⟨4433112351271, 3, [3, 5, 6, 7], 31⟩, ⟨4434194219543, 3, [3, 6, 7, 8], 35⟩, ⟨4433128866343, 3, [3, 6, 7, 8], 31⟩, ⟨4434219319847, 3, [3, 6, 7, 8], 27⟩, ⟨4433146167847, 2, [3, 5, 6, 7, 8], 27⟩,
  ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4436299694631, 3, [5, 7, 8], 32⟩, ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩, ⟨4442205536807, 3, [0, 7, 8], 30⟩, ⟨4442213663271, 3, [3, 4, 7, 9], 23⟩, ⟨4441693504039, 2, [0, 3, 4, 6, 8], 24⟩,
  ⟨4450803597879, 3, [1, 3, 7, 8], 27⟩, ⟨4450266923559, 3, [1, 5, 7, 8], 25⟩, ⟨4451340927511, 3, [3, 5, 7, 8], 25⟩, ⟨4458856596007, 3, [0, 3, 7, 8], 28⟩, ⟨4433699357207, 3, [3, 6, 7, 8], 39⟩, ⟨4434161123871, 3, [3, 5, 7, 8], 33⟩,
  ⟨4434161123887, 3, [3, 5, 7, 8], 33⟩, ⟨4434161123895, 3, [3, 5, 7, 8], 33⟩, ⟨4434186289703, 3, [3, 5, 7, 8], 35⟩, ⟨4434236162599, 3, [3, 6, 7, 8], 31⟩, ⟨4450267251239, 3, [3, 5, 7, 8], 25⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨4433087709735, 3, [3, 5, 7, 8], 32⟩, ⟨4434177638919, 3, [2, 4, 5, 8], 42⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩,
  ⟨4708501570063, 3, [5, 7, 8, 9], 25⟩, ⟨4707956834855, 3, [3, 4, 5, 7], 27⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound732 : checkSeedIndex localPlan732 localIndex732 = true :=
  index_of_summary_map localPlan732 (by decide +kernel)

private def localTags732 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 396916413775823416288339047964072294062954918105470599201, 72416470769746497816103288925063474776367169270186443846, 399412755121990491353727866405713990307216842541255230535,
  392899572984549084433077735362268842179659512729772691529, 2969248110029167215060778700637892397341046599239995436, 398933859035973874340126067430164736007884007712938328096, 401615691064324099076949792062603347314352077949103570968,
  2394559359067377718552676515118391250562864327409668185, 399316963921713664444417961258891285661254181947881488410, 1724076483108327888177032338916950547617630139237732383, 3735513418747962489246745536482261419576510792636825619,
  393186875068965072558685575723432392103738152849659985960, 2969248110029165853723615651536019116337828069316497408, 394527927047584214138680383575120176510119948314025721888, 401424127660214225638752080480524725950116715902898077720,
  397209761999407445803531322945490167005912899200720310281, 2969248110027757063383897408405770243140968633997656082, 4501769958324537076477600872235381652551101162167795744, 395389887098833539681803198957941637921790013111591243791,
  392803749721398148720173559342171505906135083362615037976, 1724076483106915376077135112191811190185783892140822565, 3735513418747962489246745536482261419576510792636825619, 392995326279893872834594173539055311055501885574170083368,
  3160818821779622307883596211190674980864861387100917805, 2394559450478110508827254261468922060797722454812524578, 2969248110027757063383897408405769634398132838543462461, 4501769958324537076477600872235381652551101162167795744,
  392612237469534767290190251938827976242758295309989646352, 396251873456642598790544369434839554882250616754929012738, 1819864762097626385948771067194791762181385627761774630, 3831295851576018959288342646390428755272122105245270040,
  392324855096349364004770044268018047560294634802744328233, 3256601254607680139049144347919797497901320647783747626, 394815176426506811957899454649577316505498485039165603876, 63
]

private theorem localCoverage732 :
    indexedCliqueCoverage localPlan732 localIndex732 4434160730631 35184097321535 localTags732 = true := by decide +kernel

theorem localCovered732 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160730631 x) (upper : packedSubset x 35184097321535)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan732 localIndex732 localIndexSound732
    localCoverage732 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows732 kept (equal rfl ▸ correct) noClique absent

private def localKeys733 : List Nat := []

private def localRows733 : List SemanticReceipt := []

private theorem alignedRows733 :
    localRows733.map SemanticReceipt.core = localKeys733.map (fun c => c % 2^36) := by rfl

private def localPlan733 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[53]'(by decide), batch5[49]'(by decide), batch7[34]'(by decide),
  batch7[56]'(by decide), batch7[59]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch9[1]'(by decide), batch9[12]'(by decide),
  batch9[13]'(by decide), batch9[46]'(by decide), batch9[47]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch10[27]'(by decide),
  batch11[4]'(by decide), batch11[6]'(by decide), batch12[41]'(by decide), batch12[50]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide),
  batch14[54]'(by decide), batch14[56]'(by decide), batch17[2]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide), batch17[57]'(by decide),
  batch29[43]'(by decide), batch30[55]'(by decide), batch33[12]'(by decide), batch34[24]'(by decide), batch34[59]'(by decide), batch36[37]'(by decide),
  batch39[22]'(by decide), batch43[55]'(by decide), batch47[46]'(by decide), batch49[1]'(by decide), batch49[6]'(by decide), batch49[8]'(by decide),
  batch49[25]'(by decide), batch50[19]'(by decide), batch53[16]'(by decide), batch53[49]'(by decide), batch53[50]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys733.contains
  exactCore := true

private def localIndex733 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276759, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433086792463, 3, [2, 3, 8, 9], 35⟩, ⟨4434160534295, 3, [0, 3, 8, 9], 29⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩,
  ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩,
  ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩, ⟨4434160599847, 3, [3, 7, 8, 9], 21⟩, ⟨4434194088727, 3, [3, 5, 6, 8], 35⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4436299694631, 3, [5, 7, 8], 32⟩, ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩,
  ⟨4442750468903, 3, [3, 4, 7, 9], 23⟩, ⟨4458856596007, 3, [0, 3, 7, 8], 28⟩, ⟨4434152219431, 3, [3, 4, 7, 8], 43⟩, ⟨4434161123887, 3, [3, 5, 7, 8], 33⟩, ⟨4434152735503, 3, [3, 5, 7, 8], 35⟩, ⟨4434161124135, 3, [3, 5, 7, 8], 33⟩,
  ⟨4434168988455, 3, [3, 4, 5, 8], 39⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4450266727207, 3, [3, 5, 7, 8], 25⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4707956376359, 3, [0, 3, 5, 8], 24⟩
]

private theorem localIndexSound733 : checkSeedIndex localPlan733 localIndex733 = true :=
  index_of_summary_map localPlan733 (by decide +kernel)

private def localTags733 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3448164750330399142845917928323210889212272671354650657, 3160818821779622329244706437980801195039229982716198949, 395581449041241043561221644399081323618714265974074507298,
  2490341791983227017628437837893593844961372835636973601, 392995339431847560747887478149372662829320264869751029791, 2969248110027757063383897408405769486822209825245499424, 395389844714862323530870999050866432540566287836801728544,
  2490341791983227017628437837893517659907503861408862224, 392420628758472717395732134850107873317249966222310637599, 2969248110027757063383897408405769468373495469648580613, 392803751181786137164428225047415621156062409285519343648,
  2969248110027757063383897408405693855170663079486099471, 392803751181786137164412648156836389895717973909007564832, 1163300067557758603279
]

private theorem localCoverage733 :
    indexedCliqueCoverage localPlan733 localIndex733 4434160730887 35184097321791 localTags733 = true := by decide +kernel

theorem localCovered733 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160730887 x) (upper : packedSubset x 35184097321791)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan733 localIndex733 localIndexSound733
    localCoverage733 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows733 kept (equal rfl ▸ correct) noClique absent

private def localKeys734 : List Nat := []

private def localRows734 : List SemanticReceipt := []

private theorem alignedRows734 :
    localRows734.map SemanticReceipt.core = localKeys734.map (fun c => c % 2^36) := by rfl

private def localPlan734 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[62]'(by decide), batch5[47]'(by decide), batch5[59]'(by decide),
  batch5[61]'(by decide), batch7[34]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch8[50]'(by decide), batch9[13]'(by decide),
  batch9[44]'(by decide), batch9[47]'(by decide), batch10[27]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide),
  batch12[39]'(by decide), batch12[50]'(by decide), batch13[19]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[52]'(by decide),
  batch14[53]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide), batch23[33]'(by decide), batch24[52]'(by decide), batch28[0]'(by decide),
  batch28[27]'(by decide), batch29[15]'(by decide), batch29[40]'(by decide), batch29[43]'(by decide), batch30[53]'(by decide), batch30[54]'(by decide),
  batch31[36]'(by decide), batch33[12]'(by decide), batch33[19]'(by decide), batch33[43]'(by decide), batch34[43]'(by decide), batch36[37]'(by decide),
  batch38[50]'(by decide), batch41[34]'(by decide), batch41[50]'(by decide), batch42[36]'(by decide), batch46[42]'(by decide), batch47[55]'(by decide),
  batch49[4]'(by decide), batch49[5]'(by decide), batch53[49]'(by decide), batch55[37]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys734.contains
  exactCore := true

private def localIndex734 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4434160534295, 3, [0, 3, 8, 9], 29⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩,
  ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433632248471, 3, [3, 4, 5, 8], 39⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152276663, 3, [3, 7, 8, 9], 31⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩, ⟨4434160599703, 3, [3, 7, 8, 9], 21⟩, ⟨4434152211111, 3, [3, 7, 8, 9], 23⟩,
  ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434194088727, 3, [3, 5, 6, 8], 35⟩, ⟨4434194219543, 3, [3, 6, 7, 8], 35⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩,
  ⟨4442742080167, 3, [3, 7, 8, 9], 31⟩, ⟨4450803597879, 3, [1, 3, 7, 8], 27⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4451340403351, 3, [3, 5, 7, 8], 25⟩, ⟨4433682580119, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4434152800951, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434161123991, 3, [3, 5, 7, 8], 33⟩, ⟨4434152735399, 3, [3, 5, 7, 8], 35⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound734 : checkSeedIndex localPlan734 localIndex734 = true :=
  index_of_summary_map localPlan734 (by decide +kernel)

private def localTags734 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 397113905122007356800735959363299512191261624630434136096, 395389847637908810969523635639437171399031132988652785711, 395677232936150569668193223864911157849781580030850367522,
  3448164658739854662753715032651046163324459491512877061, 396539283599698562823614832390617109330204470765592903717, 3065036388862362857052744223633632371295241058488029218, 393378499854448859997808014795052156187940396611703799841,
  2969248110027757063383897408405693854016615799524560949, 393570003336790897183061980328099459725776761625684017184, 3065036388862362857052744223633632371286233824872501251, 392612206777242145414124815486275523972523204706111193121,
  3065036388862362857052744223633632370134438215875170342, 392612206777242145414124815327819198814867321003056431137, 2298771080231360412176133651123203738453581323061825574, 397113905122187158260326198374977728301895626069422768153,
  3160818821779622329255091982450328371112797993722708002, 396730838234999312858046957101496112848462161963362025506, 2490341791983227017628437837893593789622548049521414189, 393761591586874622192284499479644258866207585083162886175,
  2298771080231360411963249400784649600880378305546293291, 394623630558699424006097154556501911493608350549269938201, 2394559359065967566777464996836892247056556114137321477, 392803784796925911131509071681658881749683430268822552602,
  2394559359065967566777140795235777765361471022749782020, 392803784796925911131472725603649137956283716794518011930, 6184767854678794536683624534020
]

private theorem localCoverage734 :
    indexedCliqueCoverage localPlan734 localIndex734 4434160730759 35184097321919 localTags734 = true := by decide +kernel

theorem localCovered734 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160730759 x) (upper : packedSubset x 35184097321919)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan734 localIndex734 localIndexSound734
    localCoverage734 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows734 kept (equal rfl ▸ correct) noClique absent

private def localKeys735 : List Nat := []

private def localRows735 : List SemanticReceipt := []

private theorem alignedRows735 :
    localRows735.map SemanticReceipt.core = localKeys735.map (fun c => c % 2^36) := by rfl

private def localPlan735 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide),
  batch1[10]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[2]'(by decide),
  batch3[4]'(by decide), batch3[30]'(by decide), batch3[56]'(by decide), batch4[2]'(by decide), batch5[41]'(by decide), batch5[49]'(by decide),
  batch5[59]'(by decide), batch5[60]'(by decide), batch6[8]'(by decide), batch7[34]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide),
  batch8[48]'(by decide), batch8[50]'(by decide), batch8[62]'(by decide), batch9[10]'(by decide), batch9[43]'(by decide), batch9[44]'(by decide),
  batch9[46]'(by decide), batch10[0]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[39]'(by decide),
  batch12[41]'(by decide), batch12[50]'(by decide), batch13[18]'(by decide), batch13[19]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide),
  batch14[52]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch14[56]'(by decide), batch14[57]'(by decide), batch15[60]'(by decide),
  batch17[1]'(by decide), batch17[2]'(by decide), batch17[10]'(by decide), batch17[48]'(by decide), batch20[62]'(by decide), batch21[0]'(by decide),
  batch23[33]'(by decide), batch24[7]'(by decide), batch26[30]'(by decide), batch29[40]'(by decide), batch30[52]'(by decide), batch33[43]'(by decide),
  batch34[24]'(by decide), batch36[37]'(by decide), batch45[36]'(by decide), batch47[56]'(by decide), batch49[3]'(by decide), batch50[16]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys735.contains
  exactCore := true

private def localIndex735 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340127, 3, [3, 7, 8, 9], 27⟩,
  ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433623728727, 3, [3, 7, 8, 9], 27⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩,
  ⟨4433086792463, 3, [2, 3, 8, 9], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433624253015, 3, [3, 5, 7, 8], 35⟩, ⟨4433657283159, 3, [3, 6, 7, 8], 35⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4433086857807, 3, [2, 3, 8, 9], 25⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩, ⟨4433624253039, 3, [3, 5, 7, 8], 33⟩, ⟨4434152735335, 3, [3, 5, 7, 8], 35⟩, ⟨4434161123919, 3, [3, 5, 7, 8], 41⟩, ⟨4433145643623, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound735 : checkSeedIndex localPlan735 localIndex735 = true :=
  index_of_summary_map localPlan735 (by decide +kernel)

private def localTags735 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 393186914436959801284462862312863005126187867484203253791, 393186914436959801263117007226174692435302754705087467568, 394911023164224984082750679191616902095131435973149331504,
  3256601254607680139049144342970379946981235082668609560, 393665858844990740434542223957283018527249919571991199780, 3448164658739854662753715032651046163324459491512881162, 393282675038965350399406800886320974110938206124858413068,
  3256601254607680139049144342970379946981235082668605444, 393761652969831883301532917090464963243589947405289259044, 3448164658739854662753715032651046163324459491512881165, 393570022337583323599945156277990154920212364150849474588,
  3448164658739854662753715032651046163324459491512877061, 393282675038943049654026538446991153153332293171635294219, 2969248110027757063383897408405694610333386579583893567, 396922344640454743120373471567304725551622601149836754976,
  396922344640454743120373145855404599045114078744715333693, 394623627636967299987602770603863178272152703287167287330, 3448164658739854662753715032651046163324459491512877061, 393282675039009951889803862211832208024855196718925352976,
  393468282732134144862244960086854954351724845738490986509, 389146825121387484383350760559920349935045020616691712, 3448164658739854662753715032651046163324459491512877061, 393570022337627925090342217524273226319864172730740051998,
  3256601254607680139049144342970379946981235082668605517, 393665854460485816531851971333906122754304818075130331172, 2394559359065967566777144038602337396336323916542578701, 395000778273001432642562268477722174707512595069852909594,
  395000778273000033720603307114005339721552363308341792777, 398359091363745251443521085973520580804017762738786799625, 3160818821779622307883271846162057882137265992822689819, 397592826055225753064659880990928394392393478945896661026,
  3256601254607680139049144342970379946981235082937372686, 393665855921965165027532664550685119979178131587618045988, 3160818821779622307883271846162057882137265992552943670, 397784364613027259330049055173627468741813942991641116706,
  3256601254607680139049144342970379946981235082936782850, 392516490111987774619421312032473611460208044820504772644, 304947597325
]

private theorem localCoverage735 :
    indexedCliqueCoverage localPlan735 localIndex735 4434160730695 35184097321983 localTags735 = true := by decide +kernel

theorem localCovered735 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160730695 x) (upper : packedSubset x 35184097321983)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan735 localIndex735 localIndexSound735
    localCoverage735 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows735 kept (equal rfl ▸ correct) noClique absent

private def localKeys736 : List Nat := []

private def localRows736 : List SemanticReceipt := []

private theorem alignedRows736 :
    localRows736.map SemanticReceipt.core = localKeys736.map (fun c => c % 2^36) := by rfl

private def localPlan736 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch3[47]'(by decide), batch3[61]'(by decide), batch6[2]'(by decide), batch8[48]'(by decide),
  batch8[50]'(by decide), batch9[10]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[26]'(by decide), batch9[43]'(by decide),
  batch9[55]'(by decide), batch10[0]'(by decide), batch10[14]'(by decide), batch10[27]'(by decide), batch10[46]'(by decide), batch11[13]'(by decide),
  batch11[17]'(by decide), batch12[4]'(by decide), batch12[53]'(by decide), batch13[19]'(by decide), batch14[53]'(by decide), batch14[57]'(by decide),
  batch17[1]'(by decide), batch17[13]'(by decide), batch18[27]'(by decide), batch20[58]'(by decide), batch23[33]'(by decide), batch28[0]'(by decide),
  batch28[44]'(by decide), batch29[3]'(by decide), batch29[5]'(by decide), batch29[21]'(by decide), batch29[25]'(by decide), batch29[51]'(by decide),
  batch30[32]'(by decide), batch30[61]'(by decide), batch31[36]'(by decide), batch31[40]'(by decide), batch31[61]'(by decide), batch32[20]'(by decide),
  batch32[50]'(by decide), batch32[55]'(by decide), batch33[43]'(by decide), batch34[24]'(by decide), batch34[43]'(by decide), batch34[59]'(by decide),
  batch36[37]'(by decide), batch37[60]'(by decide), batch38[50]'(by decide), batch39[22]'(by decide), batch39[26]'(by decide), batch40[61]'(by decide),
  batch41[50]'(by decide), batch43[55]'(by decide), batch44[7]'(by decide), batch46[42]'(by decide), batch47[40]'(by decide), batch47[41]'(by decide),
  batch47[46]'(by decide), batch47[48]'(by decide), batch47[56]'(by decide), batch47[57]'(by decide), batch48[37]'(by decide), batch48[49]'(by decide),
  batch49[5]'(by decide), batch49[26]'(by decide), batch50[16]'(by decide), batch50[19]'(by decide), batch53[18]'(by decide), batch53[19]'(by decide),
  batch53[49]'(by decide), batch53[50]'(by decide), batch53[54]'(by decide), batch55[7]'(by decide), batch55[8]'(by decide), batch55[47]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys736.contains
  exactCore := true

private def localIndex736 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615409815, 3, [3, 4, 5, 8, 9], 28⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩,
  ⟨4434160538135, 3, [3, 4, 8, 9], 24⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩,
  ⟨4435762954775, 3, [5, 7, 8], 32⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4716546245159, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4433615737367, 3, [4, 5, 7, 8], 33⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152280743, 3, [3, 7, 8, 9], 23⟩, ⟨4434152215079, 3, [3, 7, 8, 9], 21⟩, ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4434152542743, 3, [4, 5, 7, 8], 45⟩, ⟨4434152473127, 3, [5, 7, 8, 9], 25⟩, ⟨4434152935975, 3, [3, 4, 5, 7], 43⟩,
  ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩, ⟨4434160603663, 3, [3, 6, 7, 8], 39⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095447047, 3, [4, 6, 7, 8], 33⟩, ⟨4434177315351, 3, [3, 4, 6, 8], 35⟩,
  ⟨4434185835031, 3, [3, 6, 7, 8], 39⟩, ⟨4433112351271, 3, [3, 5, 6, 7], 31⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4436299694631, 3, [5, 7, 8], 32⟩,
  ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩, ⟨4442205536807, 3, [0, 7, 8], 30⟩, ⟨4442742080167, 3, [3, 7, 8, 9], 31⟩, ⟨4442750468903, 3, [3, 4, 7, 9], 23⟩, ⟨4442213663271, 3, [3, 4, 7, 9], 23⟩, ⟨4450795278999, 2, [3, 4, 5, 7, 8], 23⟩,
  ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4458856596007, 3, [0, 3, 7, 8], 28⟩, ⟨4709030052519, 3, [3, 7, 8, 9], 24⟩, ⟨4433682580119, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4434152280759, 3, [3, 4, 5, 8], 33⟩, ⟨4434152280887, 3, [3, 4, 5, 8], 33⟩,
  ⟨4434152219431, 3, [3, 4, 7, 8], 43⟩, ⟨4434152223271, 3, [3, 4, 7, 8], 43⟩, ⟨4434152735335, 3, [3, 5, 7, 8], 35⟩, ⟨4434152739367, 3, [3, 5, 7, 8], 33⟩, ⟨4434160603703, 3, [3, 6, 7, 8], 31⟩, ⟨4434160669463, 3, [3, 4, 5, 8], 33⟩,
  ⟨4434152735399, 3, [3, 5, 7, 8], 35⟩, ⟨4434168992263, 3, [3, 4, 6, 8], 43⟩, ⟨4433145643623, 3, [3, 6, 7, 8], 39⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4451340407319, 3, [3, 4, 7, 8], 31⟩, ⟨4451332084263, 3, [1, 3, 7, 8], 25⟩,
  ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4707956376359, 3, [0, 3, 5, 8], 24⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4434160669271, 3, [3, 4, 5, 8], 39⟩, ⟨4434160546327, 3, [0, 3, 4, 8], 39⟩, ⟨4709030122023, 3, [3, 7, 8, 9], 22⟩
]

private theorem localIndexSound736 : checkSeedIndex localPlan736 localIndex736 = true :=
  index_of_summary_map localPlan736 (by decide +kernel)

private def localTags736 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 392420731064858475055741191892835930931135159662565851162, 2490708720752370233232179043106924905729052965987291207, 392420647667005571553426328689800125889112579311142961183,
  3065036388862362857052744228639870744310704224219435033, 396156146560811256560532433959033024764581049729332412449, 3160818821779622307883271846162057882137265992825114659, 393282714499262943792397838609400591489691219621323210786,
  389162902063097651059986400191978150284110155463004187, 2298771080231360412176133651123203738453581477412409381, 399412681956299290339652375692556198923914613147150450713, 392420731063721143856263468531386878566853708134562140233,
  392420647667005571532199897064696712531815255572613173303, 393186965680929259974517778786295172691428189377034063897, 393282740714435558461758453427554645982118150883942666300, 4405931987586821123977605348101843273079220204975951880,
  3543948553069548463693038366298161444731910337900707853, 396539274831246266995916285840289496523988484857010851870, 393755625646047890118610132931743497531741765915704754202, 1724076483108317679581409987273829139796404605220884481,
  397401236342880778035322069266545647543358882653595500563, 1819864762099028008898694951057482555999687241163411478, 478910702594063286693127466733353479884436264907837498, 3448164658739854662753715032651046163324459491512877102,
  397497018776756969189402180257480520059058151376560717861, 394719370608157019551678778273557403525853555219344789552, 398071716296952982580275415687067283600537179471441297442, 484945242876908434115788076076316107908065146595770373,
  2298771080231360412176133651123203738438082632663044133, 3448164749884383558133708214641968416352089634066006041, 3448164658739854662753715037654865597500517088552357899, 393570063258670246349611899625253498038179463021769854987,
  478910702594063286693127466733353479897665597402976318, 3448164658739854662753715032651046163324459491512877102, 2496391038493891918058336319085125717981925365990363147, 392420646205503934222518218189251922641922570642182373407,
  484945242878301210123979824543665633730280809244397592, 2394559359065967566777144038602337396336323916542578725, 393372501760831417563738178937104806715405123329214840858, 393372501760830026808597563397658135937252069704891633665,
  398263284085612363036104931651547042334455628751227588609, 5625290284189633466785786040327
]

private theorem localCoverage736 :
    indexedCliqueCoverage localPlan736 localIndex736 4434160734727 35184097326079 localTags736 = true := by decide +kernel

theorem localCovered736 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160734727 x) (upper : packedSubset x 35184097326079)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan736 localIndex736 localIndexSound736
    localCoverage736 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows736 kept (equal rfl ▸ correct) noClique absent

private def localKeys737 : List Nat := []

private def localRows737 : List SemanticReceipt := []

private theorem alignedRows737 :
    localRows737.map SemanticReceipt.core = localKeys737.map (fun c => c % 2^36) := by rfl

private def localPlan737 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch1[62]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[47]'(by decide),
  batch5[60]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[21]'(by decide), batch6[26]'(by decide), batch7[57]'(by decide),
  batch7[59]'(by decide), batch8[50]'(by decide), batch9[4]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[47]'(by decide),
  batch10[2]'(by decide), batch10[44]'(by decide), batch10[53]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide), batch11[17]'(by decide),
  batch12[50]'(by decide), batch12[52]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch14[57]'(by decide), batch17[3]'(by decide),
  batch19[37]'(by decide), batch19[39]'(by decide), batch21[16]'(by decide), batch23[25]'(by decide), batch23[33]'(by decide), batch23[34]'(by decide),
  batch23[63]'(by decide), batch24[14]'(by decide), batch26[26]'(by decide), batch26[30]'(by decide), batch28[0]'(by decide), batch29[15]'(by decide),
  batch29[19]'(by decide), batch29[27]'(by decide), batch29[43]'(by decide), batch29[46]'(by decide), batch30[58]'(by decide), batch30[60]'(by decide),
  batch31[10]'(by decide), batch31[36]'(by decide), batch31[57]'(by decide), batch33[12]'(by decide), batch33[19]'(by decide), batch33[43]'(by decide),
  batch33[45]'(by decide), batch34[43]'(by decide), batch34[59]'(by decide), batch35[49]'(by decide), batch36[37]'(by decide), batch39[9]'(by decide),
  batch41[26]'(by decide), batch42[13]'(by decide), batch46[42]'(by decide), batch47[37]'(by decide), batch47[38]'(by decide), batch47[46]'(by decide),
  batch48[32]'(by decide), batch48[33]'(by decide), batch48[34]'(by decide), batch48[35]'(by decide), batch48[36]'(by decide), batch48[41]'(by decide),
  batch49[48]'(by decide), batch49[59]'(by decide), batch50[19]'(by decide), batch53[17]'(by decide), batch53[51]'(by decide), batch55[37]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys737.contains
  exactCore := true

private def localIndex737 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152278551, 3, [3, 7, 8, 9], 21⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434160534295, 3, [0, 3, 8, 9], 29⟩,
  ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4434219385367, 3, [3, 6, 7, 8], 27⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩,
  ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩, ⟨4433615931991, 3, [3, 5, 7, 8], 33⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433623738903, 2, [3, 4, 6, 7, 8], 32⟩,
  ⟨4433624189527, 3, [3, 5, 7, 8], 39⟩, ⟨4433624451607, 2, [3, 5, 6, 7, 8], 30⟩, ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩, ⟨4433657283159, 3, [3, 6, 7, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩,
  ⟨4434152540711, 3, [3, 4, 7, 8], 45⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩, ⟨4434152802839, 3, [3, 5, 7, 8], 33⟩, ⟨4434160601615, 3, [3, 6, 7, 8], 39⟩, ⟨4434160601639, 3, [3, 7, 8, 9], 28⟩,
  ⟨4434160861719, 3, [4, 5, 7, 8], 31⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434169055751, 3, [3, 4, 6, 8], 43⟩, ⟨4434194088727, 3, [3, 5, 6, 8], 35⟩, ⟨4434194219543, 3, [3, 6, 7, 8], 35⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩,
  ⟨4434219319847, 3, [3, 6, 7, 8], 27⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4436299694631, 3, [5, 7, 8], 32⟩, ⟨4437910309415, 3, [3, 5, 6, 7], 27⟩, ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩, ⟨4442742213159, 3, [3, 4, 6, 7], 29⟩,
  ⟨4450803534487, 2, [3, 5, 6, 7, 8], 23⟩, ⟨4451332147735, 3, [2, 3, 7, 8], 25⟩, ⟨4433682580119, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4434152278711, 3, [3, 4, 5, 8], 33⟩, ⟨4434152278839, 3, [3, 4, 5, 8], 33⟩, ⟨4434152219431, 3, [3, 4, 7, 8], 43⟩,
  ⟨4434160601655, 3, [3, 6, 7, 8], 31⟩, ⟨4434160601687, 3, [3, 6, 7, 8], 27⟩, ⟨4434152213095, 3, [3, 4, 5, 8], 35⟩, ⟨4434152213159, 3, [3, 4, 5, 8], 29⟩, ⟨4434160601879, 3, [3, 6, 7, 8], 25⟩, ⟨4434160609831, 3, [3, 4, 7, 8], 43⟩,
  ⟨4434185702055, 3, [3, 5, 6, 8], 39⟩, ⟨4434185767463, 3, [3, 6, 7, 8], 39⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4450266728999, 3, [3, 4, 7, 8], 31⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound737 : checkSeedIndex localPlan737 localIndex737 = true :=
  index_of_summary_map localPlan737 (by decide +kernel)

private def localTags737 : Array Nat :=
  #[
  2298771080231360412176133651123203738438082632658321420, 397784446458323189080703779490577099455105066413600669721, 484995026125240222461135607371931438836651326286270520, 3543948553069548463693038366298161444731910337900707853,
  394138743685190910093552337322043216663918860555657281574, 1251190182387725783813779282168953428508055952709586969, 396724790541534852856924692581702929837569952750721237010, 2969248110027757063383897408405694610333386579583893567,
  399316963921289943139991367402469493983933227573012660256, 2969248110027757063383897408405693855186707204698476594, 396539233909267309674484985803019818288502742059956895776, 484958396393016090509844053104551024573032890658263055,
  2394559359065967566777144038602337396336323916541661230, 1819864762097626386021465045412451716538170884997054490, 393659849059336497304192867677750327338288886310699073560, 396635000265577372178414884907801513669297309605369286732,
  484958396393023236387626424225726553334869365325172741, 2490341791983227017628437837943083635804101224978911278, 1724076483108321422604367783310418410100411882218520607, 395102493031916455925762508072943219542020499392909803539,
  396724788989404383898153763635866214102605694994451271706, 1245160027322040011627102903716791115879812981815377925, 395964537850239821359024636068957215122893025494869147666, 383128271127735159877975035239682949298464478669574150,
  2490341791983227017628437837893594343039207711777357829, 392708021363128535138469366846221745626889323730670977055, 4405931987586821123977606457287655992041518210461143053, 3065036388862362857052744223633632370134438383383216141,
  395294104665291845413873119059096462564649802309285642273, 2767031596102172344324
]

private theorem localCoverage737 :
    indexedCliqueCoverage localPlan737 localIndex737 4434160732679 35184097328127 localTags737 = true := by decide +kernel

theorem localCovered737 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160732679 x) (upper : packedSubset x 35184097328127)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan737 localIndex737 localIndexSound737
    localCoverage737 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows737 kept (equal rfl ▸ correct) noClique absent

private def localKeys738 : List Nat := []

private def localRows738 : List SemanticReceipt := []

private theorem alignedRows738 :
    localRows738.map SemanticReceipt.core = localKeys738.map (fun c => c % 2^36) := by rfl

private def localPlan738 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[60]'(by decide), batch1[53]'(by decide), batch3[30]'(by decide), batch3[33]'(by decide), batch3[59]'(by decide), batch4[28]'(by decide),
  batch5[49]'(by decide), batch6[8]'(by decide), batch6[12]'(by decide), batch7[34]'(by decide), batch9[10]'(by decide), batch9[13]'(by decide),
  batch9[24]'(by decide), batch19[29]'(by decide), batch19[30]'(by decide), batch19[32]'(by decide), batch19[33]'(by decide), batch20[43]'(by decide),
  batch20[46]'(by decide), batch23[18]'(by decide), batch23[25]'(by decide), batch23[50]'(by decide), batch28[0]'(by decide), batch28[56]'(by decide),
  batch29[0]'(by decide), batch30[56]'(by decide), batch30[58]'(by decide), batch30[61]'(by decide), batch31[3]'(by decide), batch32[33]'(by decide),
  batch32[46]'(by decide), batch33[43]'(by decide), batch34[43]'(by decide), batch34[44]'(by decide), batch35[48]'(by decide), batch36[37]'(by decide),
  batch37[28]'(by decide), batch42[12]'(by decide), batch47[35]'(by decide), batch47[43]'(by decide), batch47[44]'(by decide), batch47[46]'(by decide),
  batch47[48]'(by decide), batch48[27]'(by decide), batch48[28]'(by decide), batch48[29]'(by decide), batch48[30]'(by decide), batch48[41]'(by decide),
  batch50[19]'(by decide), batch50[20]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys738.contains
  exactCore := true

private def localIndex738 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩, ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433615603239, 3, [3, 4, 7, 8], 41⟩, ⟨4433623729695, 3, [3, 6, 7, 8], 35⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623860759, 3, [3, 6, 7, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433078543911, 3, [3, 4, 6, 7], 35⟩,
  ⟨4433078470183, 3, [3, 4, 8, 9], 27⟩, ⟨4434160600591, 3, [3, 6, 7, 8], 29⟩, ⟨4434160601615, 3, [3, 6, 7, 8], 39⟩, ⟨4434160603663, 3, [3, 6, 7, 8], 39⟩, ⟨4434160666135, 3, [3, 6, 7, 8], 39⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433112090151, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4436836566567, 3, [3, 5, 8], 27⟩, ⟨4437381825063, 3, [3, 5, 7, 8], 39⟩,
  ⟨4442205275687, 3, [3, 4, 7, 8], 41⟩, ⟨4450258404903, 3, [3, 4, 7, 8], 29⟩, ⟨4433078535983, 3, [3, 4, 5, 8], 39⟩, ⟨4434152212071, 3, [3, 4, 5, 8], 35⟩, ⟨4434152212263, 3, [3, 4, 5, 8], 29⟩, ⟨4434152219431, 3, [3, 4, 7, 8], 43⟩,
  ⟨4434152223271, 3, [3, 4, 7, 8], 43⟩, ⟨4434160600623, 3, [3, 6, 7, 8], 39⟩, ⟨4434160600719, 3, [3, 6, 7, 8], 35⟩, ⟨4434152212135, 3, [3, 4, 5, 8], 29⟩, ⟨4434160600847, 3, [3, 6, 7, 8], 35⟩, ⟨4434160609831, 3, [3, 4, 7, 8], 43⟩,
  ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433145579047, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound738 : checkSeedIndex localPlan738 localIndex738 = true :=
  index_of_summary_map localPlan738 (by decide +kernel)

private def localTags738 : Array Nat :=
  #[
  1819864762097640316148803026286215821652746758924271627, 395773013906250441334722658249026944355648967253914353688, 1245159934552325296616880684135893038432646782567649314, 484954103209653303755497018432123431526997653927952402,
  2490341791983227017628437837943083635804101224978911251, 395964588911117363486760592192363938123024249611407593512, 2298771080231360412176133651123203738438082873446367237, 478910794496814094732168974416509128219098425151062041,
  1819864762097640316148803026286216837378844113343877164, 394432042309195520754080823564374958677384027376023306264, 766258002685262771821688797884463661291557824409899036, 2298771080231360411963249405675963890173475497798008835,
  393564018487786726356067216679362648102425312623047868441, 1245159934552327678686912132999550889550203454757208127, 1245219856140357006088092653017531288354243828080840750, 574789596114913287687774920388750944002059811866152999,
  2490341791983227017628437837943083635804101224975302663, 397018160687955656149938748770303379832618343856122888223, 287435080461480184187470986616658285637146321021833246, 395485675286166776073196418719194676514047149394805194756,
  6040226963523059402730309286339919744580815903937859632, 2969248110027757063383897408405694610333386579583893512, 484930627861911907626246015184411001827604206882656301, 2490341791983227017628437837943083635804101224978911247,
  395006771982047049618874648478247410502923556514332409887, 1245219856140357006088092652932832123311577286183682052, 383128269899824537733085618372756929555907052791533607, 9673987806284697072190516292689189307678844981403844613,
  2298771080231360412176133651123203738438082632658321420, 395677231474247504972030347136369613523303008881350410265, 394809171115006476879969798751559273581688485405478948897, 2969248110027757063383897408405694610333386579583893567,
  484929166360274576821980976442764924900357017979392040, 2394559359065967566777144038602337396336323916541661210, 389151209804693188478791322010146455053526878922932250, 2298771080231360412176133651123203738453581382923128858,
  393378453086262663660096614753579494704370868914338005017, 478910702594044549739535760432431390675485686025162774, 383128271127729375077736349319691331165902250439409710, 393564018487919137711362459479240433852557807144863137797,
  644251582541
]

private theorem localCoverage738 :
    indexedCliqueCoverage localPlan738 localIndex738 4434160731655 35184097329151 localTags738 = true := by decide +kernel

theorem localCovered738 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160731655 x) (upper : packedSubset x 35184097329151)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan738 localIndex738 localIndexSound738
    localCoverage738 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows738 kept (equal rfl ▸ correct) noClique absent

private def localKeys739 : List Nat := [4434160566799, 4434160566807, 4434160566815, 4434160566823, 4434160566831, 4434160566839]

private def localRows739 : List SemanticReceipt := [(ofCompact SevenBitmap.row593 SevenBitmap.bank593 SevenBitmap.checked593), (ofCompact SevenBitmap.row594 SevenBitmap.bank594 SevenBitmap.checked594), (ofCompact SevenBitmap.row595 SevenBitmap.bank595 SevenBitmap.checked595), (ofCompact SevenBitmap.row596 SevenBitmap.bank596 SevenBitmap.checked596), (ofCompact SevenBitmap.row597 SevenBitmap.bank597 SevenBitmap.checked597), (ofCompact SevenBitmap.row598 SevenBitmap.bank598 SevenBitmap.checked598)]

private theorem alignedRows739 :
    localRows739.map SemanticReceipt.core = localKeys739.map (fun c => c % 2^36) := by rfl

private def localPlan739 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch1[47]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide),
  batch1[55]'(by decide), batch1[62]'(by decide), batch2[1]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[9]'(by decide),
  batch2[10]'(by decide), batch2[21]'(by decide), batch2[22]'(by decide), batch2[27]'(by decide), batch7[61]'(by decide), batch9[16]'(by decide),
  batch9[56]'(by decide), batch10[6]'(by decide), batch10[11]'(by decide), batch10[25]'(by decide), batch10[42]'(by decide), batch11[10]'(by decide),
  batch12[15]'(by decide), batch12[24]'(by decide), batch13[29]'(by decide), batch13[62]'(by decide), batch13[63]'(by decide), batch14[50]'(by decide),
  batch14[51]'(by decide), batch15[0]'(by decide), batch15[16]'(by decide), batch15[21]'(by decide), batch15[23]'(by decide), batch15[24]'(by decide),
  batch16[51]'(by decide), batch17[10]'(by decide), batch17[12]'(by decide), batch17[13]'(by decide), batch17[61]'(by decide), batch18[19]'(by decide),
  batch18[38]'(by decide), batch18[49]'(by decide), batch18[52]'(by decide), batch18[62]'(by decide), batch18[63]'(by decide), batch23[39]'(by decide),
  batch23[60]'(by decide), batch25[16]'(by decide), batch26[33]'(by decide), batch29[13]'(by decide), batch29[53]'(by decide), batch30[51]'(by decide),
  batch31[9]'(by decide), batch31[23]'(by decide), batch31[24]'(by decide), batch31[25]'(by decide), batch32[23]'(by decide), batch32[26]'(by decide),
  batch32[27]'(by decide), batch32[28]'(by decide), batch32[52]'(by decide), batch32[60]'(by decide), batch33[15]'(by decide), batch33[30]'(by decide),
  batch34[4]'(by decide), batch36[25]'(by decide), batch36[36]'(by decide), batch39[15]'(by decide), batch39[36]'(by decide), batch42[21]'(by decide),
  batch42[43]'(by decide), batch42[44]'(by decide), batch48[56]'(by decide), batch48[57]'(by decide), batch48[58]'(by decide), batch53[49]'(by decide),
  batch53[51]'(by decide), batch53[53]'(by decide), batch53[55]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys739.contains
  exactCore := true

private def localIndex739 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩,
  ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078698535, 3, [5, 7, 8, 9], 23⟩,
  ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4434168955431, 3, [4, 5, 8, 9], 23⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩,
  ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437935407639, 3, [3, 6, 7, 8], 31⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442230374935, 3, [4, 6, 7, 8], 39⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩,
  ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4707956343335, 3, [5, 7, 8, 9], 15⟩,
  ⟨5533135290895, 2, [5, 6, 7, 8, 9], 17⟩, ⟨22025801351703, 3, [7, 8, 9], 23⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨22026338222607, 3, [3, 4, 7, 9], 19⟩, ⟨22025264480807, 3, [7, 8, 9], 23⟩, ⟨4433623704087, 3, [3, 4, 7, 8], 33⟩,
  ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433640473111, 3, [4, 5, 8, 9], 24⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4433078706727, 3, [4, 5, 7, 8], 45⟩, ⟨4434152964647, 3, [3, 4, 5, 7], 33⟩, ⟨4434160575015, 3, [3, 4, 7, 8], 31⟩,
  ⟨4433087087119, 3, [5, 6, 7, 8], 33⟩, ⟨4433087349263, 3, [3, 5, 7, 8], 29⟩, ⟨4434161091095, 3, [3, 5, 7, 8], 29⟩, ⟨4434161091111, 3, [3, 5, 7, 8], 21⟩, ⟨4433103602191, 3, [4, 5, 8, 9], 27⟩, ⟨4433104093711, 3, [5, 6, 7, 8], 39⟩,
  ⟨4434177835543, 3, [3, 4, 5, 8], 31⟩, ⟨4433104093735, 3, [3, 4, 5, 8], 31⟩, ⟨4433112252967, 3, [3, 5, 7, 8], 51⟩, ⟨4433112515111, 3, [3, 5, 7, 8], 35⟩, ⟨4433120379407, 3, [3, 6, 7, 8], 35⟩, ⟨4433665638951, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433153933839, 3, [3, 6, 7, 8], 31⟩, ⟨4437373665831, 3, [3, 5, 7], 31⟩, ⟨4437381792295, 3, [3, 5, 7, 8], 39⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4441693504039, 2, [0, 3, 4, 6, 8], 24⟩, ⟨4450258567719, 3, [0, 5, 7, 8], 35⟩,
  ⟨4450266694167, 3, [0, 3, 7, 8], 27⟩, ⟨4450266694183, 3, [0, 3, 7, 8], 27⟩, ⟨4433087349279, 3, [3, 5, 7, 8], 33⟩, ⟨4433087349295, 3, [3, 5, 7, 8], 33⟩, ⟨4434161091127, 3, [3, 5, 7, 8], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound739 : checkSeedIndex localPlan739 localIndex739 = true :=
  index_of_summary_map localPlan739 (by decide +kernel)

private def localTags739 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 396724851833215180181044254585678505415002575715197648929, 104790436238745173149107782115125178582855993000796292166, 398838057602108067921798934877914047603317421172081951815,
  3262596425044833364245353434132886898559571685985882136, 3160818821779622307883596211217272547936155248918593572, 2394559451437049358120450403149669650075983197486972962, 395485723606463951378223248597529409587387261429007450138,
  3160818821779622307883271846162134234377999995299696708, 397305484602948840365482697491626464447786909937728487458, 3065036388862362857052744223633632370134438430626873362, 396437508919302826020102064518087822443074062129788223521,
  393857374019747281514055125017828406114463748123188593712, 395294059358651889577647098278078211248237980409224826930, 1819864762099034474497323768993269569330851603629412378, 3831295851576018959288342646390428755272122105245270040,
  392324853632751452541816841981656781104838117006043185193, 3256601254607680139049144347953647679110576770373259336, 396826620668786315323171584398116372098917373767855570980, 3256601254607680139049144342970379946981235082668605444,
  105743804448399709073259743719585099101013893006357757988, 2400604222231351738651346426352894787786350916736258090, 394719408607624698131800769785970998752972388020548206618, 2394559359065967566777466343778519519566500623221264450,
  4118641688536249953008549040915959535464155373025296410, 395581451963709101018786269248354952589289842180105371692, 394138749531262971237776736911233214620722242213461364763, 1245160026208399292165853267968365676565779914384740356,
  3639730985919905678927973802494165374348972149657763858, 392420739832440022680387660385187114783129319980818497575, 3065036388862362878455716160341243342388328710702895109, 399412709815662723533973310603898045185997535253650079777,
  270852558896
]

private theorem localCoverage739 :
    indexedCliqueCoverage localPlan739 localIndex739 4434160566791 35184097157695 localTags739 = true := by decide +kernel

theorem localCovered739 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160566791 x) (upper : packedSubset x 35184097157695)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan739 localIndex739 localIndexSound739
    localCoverage739 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows739 kept (equal rfl ▸ correct) noClique absent

private def localKeys740 : List Nat := []

private def localRows740 : List SemanticReceipt := []

private theorem alignedRows740 :
    localRows740.map SemanticReceipt.core = localKeys740.map (fun c => c % 2^36) := by rfl

private def localPlan740 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch7[61]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch8[55]'(by decide),
  batch8[56]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide),
  batch10[25]'(by decide), batch10[42]'(by decide), batch11[10]'(by decide), batch12[5]'(by decide), batch12[15]'(by decide), batch13[14]'(by decide),
  batch13[62]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch15[16]'(by decide), batch15[23]'(by decide),
  batch17[2]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide), batch17[57]'(by decide), batch26[33]'(by decide), batch28[20]'(by decide),
  batch29[32]'(by decide), batch30[43]'(by decide), batch31[49]'(by decide), batch33[11]'(by decide), batch34[4]'(by decide), batch36[36]'(by decide),
  batch42[44]'(by decide), batch47[52]'(by decide), batch48[62]'(by decide), batch48[63]'(by decide), batch53[49]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys740.contains
  exactCore := true

private def localIndex740 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩,
  ⟨4434152178455, 3, [3, 7, 8, 9], 23⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩,
  ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩,
  ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩,
  ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4434160567079, 3, [3, 7, 8, 9], 21⟩, ⟨4433095213863, 3, [3, 4, 5, 8], 39⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4433153933839, 3, [3, 6, 7, 8], 31⟩, ⟨4437381792295, 3, [3, 5, 7, 8], 39⟩,
  ⟨4450266694183, 3, [0, 3, 7, 8], 27⟩, ⟨4433078960943, 3, [3, 5, 7, 8], 37⟩, ⟨4433087349519, 3, [3, 5, 7, 8], 37⟩, ⟨4434161091367, 3, [3, 5, 7, 8], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound740 : checkSeedIndex localPlan740 localIndex740 = true :=
  index_of_summary_map localPlan740 (by decide +kernel)

private def localTags740 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 392420657897517032869803871381068136618128768075250663457, 392420643282500659539491142453642214382950433872974909476, 393186930604733847927261323833258123228637677389495799834,
  3256601254607680139049144342970379946981235082668609565, 393091136479446683350481330219180655975219335186981716004, 3448164658739854662753715032651046163324459491512881156, 392707980441617898230134385932642387186822724836634136582,
  3256601254607680139049144342970379946981235082668605444, 392995367200133364900436736719715690941197844930300805156, 3448164658739854662753715032651046163324459491512881155, 392612198008968247721717380836616617450415034218487812101,
  3448164658739854662753715032651046163324459491512877061, 392612198008812142505301704118822196683188645074525229061, 63
]

private theorem localCoverage740 :
    indexedCliqueCoverage localPlan740 localIndex740 4434160567047 35184097157951 localTags740 = true := by decide +kernel

theorem localCovered740 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160567047 x) (upper : packedSubset x 35184097157951)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan740 localIndex740 localIndexSound740
    localCoverage740 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows740 kept (equal rfl ▸ correct) noClique absent

private def localKeys741 : List Nat := []

private def localRows741 : List SemanticReceipt := []

private theorem alignedRows741 :
    localRows741.map SemanticReceipt.core = localKeys741.map (fun c => c % 2^36) := by rfl

private def localPlan741 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch3[55]'(by decide), batch5[47]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide),
  batch7[61]'(by decide), batch8[50]'(by decide), batch8[55]'(by decide), batch8[56]'(by decide), batch9[13]'(by decide), batch9[44]'(by decide),
  batch10[25]'(by decide), batch10[42]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[10]'(by decide), batch12[15]'(by decide),
  batch13[12]'(by decide), batch13[14]'(by decide), batch13[63]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[52]'(by decide),
  batch14[53]'(by decide), batch15[16]'(by decide), batch15[59]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide), batch20[9]'(by decide),
  batch24[50]'(by decide), batch26[33]'(by decide), batch28[0]'(by decide), batch28[6]'(by decide), batch29[15]'(by decide), batch29[32]'(by decide),
  batch30[42]'(by decide), batch31[36]'(by decide), batch33[10]'(by decide), batch34[4]'(by decide), batch36[36]'(by decide), batch41[50]'(by decide),
  batch42[36]'(by decide), batch47[52]'(by decide), batch47[53]'(by decide), batch48[56]'(by decide), batch48[60]'(by decide), batch48[61]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys741.contains
  exactCore := true

private def localIndex741 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4434152178455, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩,
  ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩,
  ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩,
  ⟨4433632084631, 3, [3, 4, 5, 8], 39⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178343, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434160566935, 3, [3, 7, 8, 9], 29⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434194088591, 3, [3, 5, 6, 8], 35⟩, ⟨4433153933839, 3, [3, 6, 7, 8], 31⟩, ⟨4437381792295, 3, [3, 5, 7, 8], 39⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩,
  ⟨4451340403351, 3, [3, 5, 7, 8], 25⟩, ⟨4433078960943, 3, [3, 5, 7, 8], 37⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩, ⟨4433087349279, 3, [3, 5, 7, 8], 33⟩, ⟨4433624220303, 3, [3, 5, 7, 8], 35⟩, ⟨4434161091223, 3, [3, 5, 7, 8], 41⟩
]

private theorem localIndexSound741 : checkSeedIndex localPlan741 localIndex741 = true :=
  index_of_summary_map localPlan741 (by decide +kernel)

private def localTags741 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 396826560746214252640515830260932192786908953686264840224, 395581408118970808255518449567863055894155158888310575150, 395964580234456332435998880808216271607222552686902902818,
  3448164658739854662753715032651046163324459491512877061, 395677192014060120870778710321165962214883728598377697322, 396054368957345332310724670695171101099081468007175815181, 389161440003955301327516118669652095319424819278123008,
  3448164658739854662753715032651046163324459491512877061, 392420628759186333755966505141084242238554097691383959569, 393947187588654735130481943532839425971605701714173362189, 484892720118599633048164620328875748076521503385260038,
  393947187588654735130481943532839425971605701714173362189, 6040189055757447084879538960081609921481392685448499200, 3065036388862362857052744223633632370145961114645823491, 396730838234441802033393559368231433527965441283015704609,
  3262589117603547924479253522317940081838596195536277527, 484946795991391309443256774291353032942630116321787940, 393755625646046499023187150154445637323653359323900411917, 7476921163494967674033091269727411705305835408105476096,
  3256601254607680139049144342970379946981235082668605444, 392516482804479595791614044287592574531090333389774782500, 3448164658739854662753715032651046163324459491512881153, 392420628759119431520370911211727410118691744796333445137,
  3448164658739854662753715032651046163324459491512877061, 392420628758941025558746319593988242610325036851028561937, 78
]

private theorem localCoverage741 :
    indexedCliqueCoverage localPlan741 localIndex741 4434160566919 35184097158079 localTags741 = true := by decide +kernel

theorem localCovered741 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160566919 x) (upper : packedSubset x 35184097158079)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan741 localIndex741 localIndexSound741
    localCoverage741 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows741 kept (equal rfl ▸ correct) noClique absent

private def localKeys742 : List Nat := []

private def localRows742 : List SemanticReceipt := []

private theorem alignedRows742 :
    localRows742.map SemanticReceipt.core = localKeys742.map (fun c => c % 2^36) := by rfl

private def localPlan742 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide),
  batch7[61]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide), batch8[55]'(by decide), batch8[56]'(by decide), batch9[9]'(by decide),
  batch9[10]'(by decide), batch9[42]'(by decide), batch9[43]'(by decide), batch9[44]'(by decide), batch9[56]'(by decide), batch10[0]'(by decide),
  batch10[1]'(by decide), batch10[42]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide),
  batch12[24]'(by decide), batch13[12]'(by decide), batch13[14]'(by decide), batch13[62]'(by decide), batch13[63]'(by decide), batch14[50]'(by decide),
  batch14[51]'(by decide), batch14[52]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch15[23]'(by decide), batch15[24]'(by decide),
  batch15[60]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[10]'(by decide), batch17[57]'(by decide), batch17[61]'(by decide),
  batch22[29]'(by decide), batch26[33]'(by decide), batch29[31]'(by decide), batch29[32]'(by decide), batch30[41]'(by decide), batch32[12]'(by decide),
  batch33[10]'(by decide), batch33[11]'(by decide), batch33[15]'(by decide), batch34[4]'(by decide), batch36[16]'(by decide), batch47[53]'(by decide),
  batch48[56]'(by decide), batch48[57]'(by decide), batch48[58]'(by decide), batch48[59]'(by decide), batch48[61]'(by decide), batch48[63]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys742.contains
  exactCore := true

private def localIndex742 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4434152178455, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434160534103, 3, [0, 3, 8, 9], 36⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩,
  ⟨4435234275855, 3, [0, 6, 7, 8], 32⟩, ⟨4437918630543, 3, [3, 6, 7, 8], 27⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩,
  ⟨4433615831639, 3, [3, 5, 7, 8], 31⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4433078960743, 3, [3, 5, 7, 8], 31⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4433086825039, 3, [3, 7, 8, 9], 25⟩, ⟨4433103569487, 3, [3, 5, 6, 8], 31⟩,
  ⟨4434194088591, 3, [3, 5, 6, 8], 35⟩, ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4433120379407, 3, [3, 6, 7, 8], 35⟩, ⟨4433153933839, 3, [3, 6, 7, 8], 31⟩, ⟨4437373403751, 3, [3, 5, 7, 8], 41⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433087349279, 3, [3, 5, 7, 8], 33⟩, ⟨4433087349295, 3, [3, 5, 7, 8], 33⟩, ⟨4434161091127, 3, [3, 5, 7, 8], 33⟩, ⟨4433087349327, 3, [3, 5, 7, 8], 37⟩, ⟨4434161091223, 3, [3, 5, 7, 8], 41⟩, ⟨4434161091367, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound742 : checkSeedIndex localPlan742 localIndex742 = true :=
  index_of_summary_map localPlan742 (by decide +kernel)

private def localTags742 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 392995340802338466529918761662234302026382352402687721503, 392995340802338466508598868218302242057074996042515746859, 394048975422788218426683931104121779728816183834149261355,
  3256601254607680139049144342970379946981235082668609549, 393186943757780280506362883912984284992751425180165931044, 3448164658739854662753715032651046163324459491512881160, 393091105789049631622088909859970513055831836304632451091,
  3256601254607680139049144342970379946981235082668605444, 393953213451674418579634338696663020581690943825232789540, 3448164658739854662753715032651046163324459491512881174, 393570022337561023875775458471530737634409588997531045908,
  3448164658739854662753715032651046163324459491512877061, 393091105789005030131691848613687441600839514032934227987, 2969248110027757063383897408405694610333386579583893567, 396443436860752472228742406332675072182459649154495873056,
  396443436860752472228742081016918176246485996393320943674, 393570023799151864187311538202887889069138360332968001570, 3448164658739854662753715032651046163324459491512877061, 393091105788804323424905073005413620117940060605577695248,
  394138749531262971237776736911233214619558044104446312461, 389121979482048452434815410855653065255191871371218944, 3448164658739854662753715032651046163324459491512877061, 393665803308909743760097093566393041412955551477997113359,
  3256601254607680139049144342970379946981235082668605517, 393186948142285192499071638524038783030920019705706250276, 2394559359065967566777144038602337396336323916542578696, 394234530502568486511960875131912333029458426608910008346,
  394234530502567089291424133600430184502552006378379743239, 397975955785757453203248333588092511522910770524234387463, 3160818821779622307883271846162057882137265992821968914, 398454843104793607940736200894609867194460977727440945186,
  3256601254607680139049144342970379946981235082937241609, 393186959834275990401096453451147746547093935071826214948, 3160818821779622307883271846162057882137265992552943624, 398359050441587910278445200068440847396844554827761713186,
  3256601254607680139049144342970379946981235082936782850, 392516493034991060510654294985641445251687785354017112100, 304947597313
]

private theorem localCoverage742 :
    indexedCliqueCoverage localPlan742 localIndex742 4434160566855 35184097158143 localTags742 = true := by decide +kernel

theorem localCovered742 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160566855 x) (upper : packedSubset x 35184097158143)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan742 localIndex742 localIndexSound742
    localCoverage742 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows742 kept (equal rfl ▸ correct) noClique absent

private def localKeys743 : List Nat := []

private def localRows743 : List SemanticReceipt := []

private theorem alignedRows743 :
    localRows743.map SemanticReceipt.core = localKeys743.map (fun c => c % 2^36) := by rfl

private def localPlan743 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch8[48]'(by decide), batch8[60]'(by decide), batch9[10]'(by decide), batch9[13]'(by decide), batch9[16]'(by decide),
  batch9[26]'(by decide), batch9[43]'(by decide), batch10[0]'(by decide), batch10[25]'(by decide), batch10[42]'(by decide), batch12[4]'(by decide),
  batch12[15]'(by decide), batch15[16]'(by decide), batch17[1]'(by decide), batch17[13]'(by decide), batch20[54]'(by decide), batch23[39]'(by decide),
  batch28[0]'(by decide), batch28[6]'(by decide), batch28[13]'(by decide), batch28[14]'(by decide), batch28[15]'(by decide), batch28[20]'(by decide),
  batch28[24]'(by decide), batch28[25]'(by decide), batch29[5]'(by decide), batch29[34]'(by decide), batch30[49]'(by decide), batch30[50]'(by decide),
  batch31[36]'(by decide), batch31[40]'(by decide), batch31[52]'(by decide), batch32[52]'(by decide), batch36[16]'(by decide), batch36[18]'(by decide),
  batch39[15]'(by decide), batch41[50]'(by decide), batch42[4]'(by decide), batch44[9]'(by decide), batch47[28]'(by decide), batch47[29]'(by decide),
  batch53[49]'(by decide), batch54[62]'(by decide), batch54[63]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys743.contains
  exactCore := true

private def localIndex743 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152182311, 3, [3, 7, 8, 9], 21⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078698535, 3, [5, 7, 8, 9], 23⟩,
  ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩, ⟨4433623704087, 3, [3, 4, 7, 8], 33⟩,
  ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178343, 3, [3, 7, 8, 9], 23⟩, ⟨4434152182359, 3, [3, 4, 5, 8], 35⟩, ⟨4434152182423, 3, [3, 4, 5, 8], 35⟩, ⟨4434152182551, 3, [3, 4, 5, 8], 35⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩,
  ⟨4434152190487, 3, [3, 4, 7, 8], 51⟩, ⟨4433078448679, 3, [3, 4, 7, 8], 39⟩, ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4433078964775, 3, [3, 5, 7, 8], 33⟩, ⟨4434160570895, 3, [3, 6, 7, 8], 35⟩, ⟨4434160570903, 3, [3, 6, 7, 8], 31⟩,
  ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095217671, 3, [3, 4, 6, 8], 39⟩, ⟨4433112252967, 3, [3, 5, 7, 8], 51⟩, ⟨4437373403751, 3, [3, 5, 7, 8], 41⟩, ⟨4437373407783, 3, [3, 5, 7, 8], 43⟩,
  ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4450258309671, 3, [0, 3, 7, 8], 31⟩, ⟨4707956343591, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4433078440559, 3, [3, 4, 5, 8], 39⟩, ⟨4433078440751, 3, [3, 4, 5, 8], 39⟩,
  ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4434160571031, 3, [3, 4, 5, 8], 39⟩, ⟨4434160571159, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound743 : checkSeedIndex localPlan743 localIndex743 = true :=
  index_of_summary_map localPlan743 (by decide +kernel)

private def localTags743 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 3262594963454000219569128154646228224289498531484336154, 3256601254607680139049467678038929561219299519467683876, 393282672115560660962607175919657539833544528022104244260,
  392797815933005318486713183262476694083891647372804689952, 1245160026364495320708389543616059331944588418958626816, 389145363664335650657844032683381326144587007541444626, 2298771080231360412176133651123203738453581438757703708,
  396347702657099336030994826599227722755620991503018098713, 2969248201038487953124926352045984294055465415149490176, 393761559433480397213111032536414296113093646288322363424, 394426047229834606155746119459886634071790944505729650723,
  2490341791983227017628437837943083635804101224975302719, 392324863772698178838035403076312657253126855683246915615, 392324857926691629493134991153390821910124359267930804261, 394815189578839604357167117908841434801189761412430434319,
  1245219856140357006088097015450454179857612628747948050, 394138750992809210399364275658232324225198934721066893330, 2496306271242817085696095951109261218334138351294091306, 392324857926691629514309499730673470921970959848526839839,
  395000732965781651327250779639745840053987374097039036431, 1724076484021246247956089747778181889678431968062410793, 393665778462131677669066251503574447499651447850802872339, 3160818821779622329073358819400204705122386039439360034,
  393378485239432479542750149888485682470497843010508947490, 287435080305374967802948921474771272967629571575255050, 3160818821779622307883271846162057882137266168646664196, 393378485239432479542750149888485682470497843010508947490,
  3448164749661375765845265874854008459736876601921114122, 389174593362570069881087054710574873713067941792059399, 1245219856140357006088092653017531860203310224747790341, 392324855003688354831329154746021156476409603035193606162,
  3065036388863751570592622358823823522961813384760266766, 395581418349082240086661977911715454172829122924638240801, 7189617710549129538197663688372638865990071065481187339, 71
]

private theorem localCoverage743 :
    indexedCliqueCoverage localPlan743 localIndex743 4434160570887 35184097162239 localTags743 = true := by decide +kernel

theorem localCovered743 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160570887 x) (upper : packedSubset x 35184097162239)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan743 localIndex743 localIndexSound743
    localCoverage743 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows743 kept (equal rfl ▸ correct) noClique absent

private def localKeys744 : List Nat := []

private def localRows744 : List SemanticReceipt := []

private theorem alignedRows744 :
    localRows744.map SemanticReceipt.core = localKeys744.map (fun c => c % 2^36) := by rfl

private def localPlan744 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[47]'(by decide), batch5[60]'(by decide), batch5[61]'(by decide),
  batch5[63]'(by decide), batch7[61]'(by decide), batch8[50]'(by decide), batch9[12]'(by decide), batch9[26]'(by decide), batch10[2]'(by decide),
  batch10[42]'(by decide), batch10[53]'(by decide), batch10[55]'(by decide), batch11[10]'(by decide), batch12[15]'(by decide), batch13[14]'(by decide),
  batch13[16]'(by decide), batch13[63]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch17[3]'(by decide), batch20[9]'(by decide),
  batch20[12]'(by decide), batch20[54]'(by decide), batch21[8]'(by decide), batch23[10]'(by decide), batch23[60]'(by decide), batch24[51]'(by decide),
  batch26[26]'(by decide), batch26[33]'(by decide), batch28[0]'(by decide), batch28[17]'(by decide), batch28[20]'(by decide), batch28[25]'(by decide),
  batch29[27]'(by decide), batch30[47]'(by decide), batch30[48]'(by decide), batch30[50]'(by decide), batch36[18]'(by decide), batch36[36]'(by decide),
  batch42[4]'(by decide), batch42[44]'(by decide), batch44[18]'(by decide), batch44[37]'(by decide), batch47[28]'(by decide), batch47[29]'(by decide),
  batch47[30]'(by decide), batch47[31]'(by decide), batch47[42]'(by decide), batch47[50]'(by decide), batch48[24]'(by decide), batch48[25]'(by decide),
  batch48[26]'(by decide), batch49[46]'(by decide), batch52[26]'(by decide), batch54[21]'(by decide), batch54[22]'(by decide), batch54[63]'(by decide),
  batch55[53]'(by decide), batch55[54]'(by decide), batch55[55]'(by decide), batch56[3]'(by decide), batch57[4]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys744.contains
  exactCore := true

private def localIndex744 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩,
  ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩,
  ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4438455501335, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩,
  ⟨4433615317527, 3, [3, 4, 7, 8], 39⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩, ⟨4433615833623, 3, [3, 5, 7, 8], 33⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩,
  ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152180263, 3, [3, 7, 8, 9], 36⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4433078448679, 3, [3, 4, 7, 8], 39⟩,
  ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434160568847, 3, [3, 6, 7, 8], 35⟩, ⟨4434160568855, 3, [3, 6, 7, 8], 25⟩, ⟨4434160570903, 3, [3, 6, 7, 8], 31⟩, ⟨4437373407783, 3, [3, 5, 7, 8], 43⟩, ⟨4437381792295, 3, [3, 5, 7, 8], 39⟩,
  ⟨4450258309671, 3, [0, 3, 7, 8], 31⟩, ⟨4450266694183, 3, [0, 3, 7, 8], 27⟩, ⟨4433615309495, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309431, 3, [3, 4, 5, 8], 39⟩, ⟨4433078440559, 3, [3, 4, 5, 8], 39⟩, ⟨4433078440751, 3, [3, 4, 5, 8], 39⟩,
  ⟨4434152180327, 3, [3, 4, 5, 8], 35⟩, ⟨4434152180519, 3, [3, 4, 5, 8], 35⟩, ⟨4434152180391, 3, [3, 4, 5, 8], 35⟩, ⟨4433615571495, 3, [3, 4, 7, 8], 41⟩, ⟨4434160568887, 3, [3, 6, 7, 8], 31⟩, ⟨4434160568919, 3, [3, 6, 7, 8], 27⟩,
  ⟨4434152188455, 3, [3, 4, 7, 8], 51⟩, ⟨4433111992871, 3, [3, 6, 7, 8], 39⟩, ⟨4442205243943, 3, [3, 4, 7, 8], 41⟩, ⟨4433623702103, 3, [3, 4, 5, 8], 39⟩, ⟨4433623702167, 3, [3, 4, 5, 8], 39⟩, ⟨4434160571159, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615309407, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309471, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309487, 3, [3, 4, 5, 8], 39⟩, ⟨4433623698031, 3, [3, 6, 7, 8], 39⟩, ⟨4434160575111, 3, [3, 4, 7, 8], 43⟩
]

private theorem localIndexSound744 : checkSeedIndex localPlan744 localIndex744 = true :=
  index_of_summary_map localPlan744 (by decide +kernel)

private def localTags744 : Array Nat :=
  #[
  2298771080231360412176133651123203738438082632658321420, 396251946532238764042928638834885198087738486375050772505, 2298771080231360411963577885665553269776196818111827984, 395006750059923909534264204731264290799312458586741407769,
  395862761799597083667254230395998349450509903568869068824, 2394559359065967566777140795252627979466861393094049855, 394815166194835706787087431974686190149685584242572984346, 478910702594044550030625649745603811424908014229393417,
  3160818821779622307883271846162057882137265992824389678, 389174593853186464243568308534888187973709121960808486, 1724076483108324464033463510723907823231915737670291493, 394144712549020920210479200376201882128423677753856360467,
  398263319068901460796254924461230355831693261011591565326, 1245160026876025107656490440886076750426845751696752645, 394815155964301944725558092179307859597518609223601291282, 4405931987586821124263504128952322212130557856242012162,
  394144760687452711070486359322267576314644786252970528816, 398359100040205578849907512892687438457627703439803224077, 1724076483108324123751096589785444359841809762067677189, 392708012594141003050950389287309712337202885715786465299,
  670475569722028812812377147710581753972358646178385946, 2969248110027757063383897408405694610333386579583893512, 397592815823822267725317889360805820033483295423624970272, 394623624712782088531052888642527121976396886367554244637,
  484945242878283855541536704277903503822486355819233293, 396826604499339689991621861819609774178019827665183117349, 478910795165845957476965053170945741571674013620174853, 4405931987586821123977600906451563565326812017235726373,
  478910702594063286796973403915006530278445183844028464, 484958488249793708755926815089520673791671340077219886, 389193593575193764139322860812358391367269067860545593, 8081363322299018438688765706245
]

private theorem localCoverage744 :
    indexedCliqueCoverage localPlan744 localIndex744 4434160568839 35184097164287 localTags744 = true := by decide +kernel

theorem localCovered744 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160568839 x) (upper : packedSubset x 35184097164287)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan744 localIndex744 localIndexSound744
    localCoverage744 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows744 kept (equal rfl ▸ correct) noClique absent

private def localKeys745 : List Nat := []

private def localRows745 : List SemanticReceipt := []

private theorem alignedRows745 :
    localRows745.map SemanticReceipt.core = localKeys745.map (fun c => c % 2^36) := by rfl

private def localPlan745 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch9[9]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch9[56]'(by decide), batch10[42]'(by decide),
  batch12[15]'(by decide), batch21[32]'(by decide), batch23[10]'(by decide), batch24[51]'(by decide), batch28[0]'(by decide), batch28[9]'(by decide),
  batch28[10]'(by decide), batch28[11]'(by decide), batch28[16]'(by decide), batch28[17]'(by decide), batch28[20]'(by decide), batch28[22]'(by decide),
  batch29[10]'(by decide), batch30[44]'(by decide), batch30[45]'(by decide), batch30[46]'(by decide), batch30[47]'(by decide), batch30[49]'(by decide),
  batch31[9]'(by decide), batch31[21]'(by decide), batch31[37]'(by decide), batch31[38]'(by decide), batch31[52]'(by decide), batch32[33]'(by decide),
  batch32[41]'(by decide), batch33[15]'(by decide), batch36[17]'(by decide), batch36[18]'(by decide), batch39[1]'(by decide), batch42[2]'(by decide),
  batch47[26]'(by decide), batch47[27]'(by decide), batch47[28]'(by decide), batch47[31]'(by decide), batch48[21]'(by decide), batch48[22]'(by decide),
  batch48[23]'(by decide), batch49[33]'(by decide), batch49[35]'(by decide), batch55[55]'(by decide), batch55[56]'(by decide), batch56[3]'(by decide),
  batch57[3]'(by decide), batch57[4]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys745.contains
  exactCore := true

private def localIndex745 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4433615308375, 3, [3, 4, 5, 8], 35⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433078437479, 3, [3, 4, 5, 8], 35⟩,
  ⟨4434152179479, 3, [3, 4, 5, 8], 35⟩, ⟨4433078437671, 3, [3, 4, 5, 8], 27⟩, ⟨4433078441511, 3, [3, 7, 8, 9], 27⟩, ⟨4434152180263, 3, [3, 7, 8, 9], 36⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4434152187431, 3, [3, 4, 6, 7], 43⟩,
  ⟨4433078699559, 3, [4, 5, 7, 8], 41⟩, ⟨4434160567823, 3, [3, 6, 7, 8], 29⟩, ⟨4434160567831, 3, [3, 6, 7, 8], 39⟩, ⟨4433086826023, 3, [3, 7, 8, 9], 27⟩, ⟨4434160568847, 3, [3, 6, 7, 8], 35⟩, ⟨4434160570895, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433087087119, 3, [5, 6, 7, 8], 33⟩, ⟨4433087317519, 3, [3, 5, 7, 8], 41⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095217671, 3, [3, 4, 6, 8], 39⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433111991847, 3, [3, 6, 7, 8], 39⟩, ⟨4433120379407, 3, [3, 6, 7, 8], 35⟩, ⟨4437910275623, 3, [3, 5, 6, 7], 27⟩, ⟨4437373407783, 3, [3, 5, 7, 8], 43⟩, ⟨4441668372007, 3, [3, 4, 6, 7], 33⟩, ⟨4450258306599, 3, [4, 5, 7, 8], 31⟩,
  ⟨4433078437679, 3, [3, 4, 5, 8], 39⟩, ⟨4434152179367, 3, [3, 4, 5, 8], 35⟩, ⟨4433078440559, 3, [3, 4, 5, 8], 39⟩, ⟨4434152180519, 3, [3, 4, 5, 8], 35⟩, ⟨4433086826031, 3, [3, 6, 7, 8], 35⟩, ⟨4434160567951, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433086826255, 3, [3, 6, 7, 8], 35⟩, ⟨4434177312295, 3, [3, 4, 6, 8], 35⟩, ⟨4433103603207, 3, [3, 4, 6, 8], 35⟩, ⟨4433615309487, 3, [3, 4, 5, 8], 39⟩, ⟨4433615308463, 3, [3, 4, 5, 8], 39⟩, ⟨4433623698031, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433078448903, 3, [3, 4, 7, 8], 39⟩, ⟨4434160575111, 3, [3, 4, 7, 8], 43⟩
]

private theorem localIndexSound745 : checkSeedIndex localPlan745 localIndex745 = true :=
  index_of_summary_map localPlan745 (by decide +kernel)

private def localTags745 : Array Nat :=
  #[
  1819864762097640316148803026286215821652746758924271627, 395581449040616628799576397077306564166734114894965702680, 1245159934552324956303359982035340922546367101105737760, 6040216733011602531348299448372777459503810682427736082,
  393564056395751667577489046079371791220995923686054952963, 393468237517105636051999657768714286717348428651667197958, 394234485287516279736021840692908954068256354970301366335, 484943873544226146849118908486378395683937172012073023,
  478910794028494681339593356352549038056917497069572116, 393378441394093458435239856468220881722926761958360350733, 396341666564039296251783226832958691747206458222001455109, 389139517544902394381022530224502898066841749606961188,
  4405931987586821123977600906335506833069641544415903749, 393659844674742380969539753465248742999677188128763936781, 394240489135730911401977696166127724354834114954223882240, 1819864762097640316148803026286216837380251488227885060,
  392612227238822586676635474889868985499938406326844588056, 287354607331800357921500397741458824866817288377995266, 6040216733011604573140828585449825724874117832711143428, 394521839801295053383858839434933202955079645019085471747,
  393372516375199668638530138225018194481757857549797036080, 383128269899824537733086172969894733478706856327385108, 395964593387367544267378235911959731511737693166218641413, 1724076484021246247956089747778181889658148044415500363,
  395677178859696562757249826961841514049332229840716693523, 394426045768155961083479863635224541704218788237563400226, 394426047137956935178980677361059780441281888216490967045, 389139518124721769542818731904431573151758499088502820,
  395862773400467037006993465793064891769352555767373627397, 670580888046407145978171943871768931914042674857119754, 484959949638522628009137309298927556306854160114057224, 478910794318406091418244238270840727367606352471855124,
  29605079965616185721614099966685533831181
]

private theorem localCoverage745 :
    indexedCliqueCoverage localPlan745 localIndex745 4434160567815 35184097165311 localTags745 = true := by decide +kernel

theorem localCovered745 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160567815 x) (upper : packedSubset x 35184097165311)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan745 localIndex745 localIndexSound745
    localCoverage745 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows745 kept (equal rfl ▸ correct) noClique absent

private def localKeys746 : List Nat := [4434160697871, 4434160697879, 4434160697887, 4434160697895, 4434160697903, 4434160697911, 4709038604839]

private def localRows746 : List SemanticReceipt := [(ofCompact SevenBitmap.row620 SevenBitmap.bank620 SevenBitmap.checked620), (ofCompact SevenBitmap.row621 SevenBitmap.bank621 SevenBitmap.checked621), (ofCompact SevenBitmap.row622 SevenBitmap.bank622 SevenBitmap.checked622), (ofCompact SevenBitmap.row623 SevenBitmap.bank623 SevenBitmap.checked623), (ofCompact SevenBitmap.row624 SevenBitmap.bank624 SevenBitmap.checked624), (ofCompact SevenBitmap.row625 SevenBitmap.bank625 SevenBitmap.checked625), (ofCompact SevenBitmap.row623 SevenBitmap.bank623 SevenBitmap.checked623)]

private theorem alignedRows746 :
    localRows746.map SemanticReceipt.core = localKeys746.map (fun c => c % 2^36) := by rfl

private def localPlan746 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch1[47]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide),
  batch1[62]'(by decide), batch2[6]'(by decide), batch2[10]'(by decide), batch2[18]'(by decide), batch2[22]'(by decide), batch2[27]'(by decide),
  batch7[44]'(by decide), batch7[61]'(by decide), batch9[16]'(by decide), batch9[56]'(by decide), batch10[6]'(by decide), batch10[7]'(by decide),
  batch10[8]'(by decide), batch10[25]'(by decide), batch10[42]'(by decide), batch10[43]'(by decide), batch11[10]'(by decide), batch12[15]'(by decide),
  batch12[16]'(by decide), batch13[20]'(by decide), batch13[62]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch15[0]'(by decide),
  batch15[16]'(by decide), batch15[21]'(by decide), batch15[23]'(by decide), batch15[24]'(by decide), batch16[51]'(by decide), batch17[10]'(by decide),
  batch17[12]'(by decide), batch17[13]'(by decide), batch17[61]'(by decide), batch18[36]'(by decide), batch18[49]'(by decide), batch18[52]'(by decide),
  batch18[62]'(by decide), batch18[63]'(by decide), batch23[39]'(by decide), batch23[60]'(by decide), batch25[16]'(by decide), batch25[58]'(by decide),
  batch26[33]'(by decide), batch29[13]'(by decide), batch29[28]'(by decide), batch29[53]'(by decide), batch30[32]'(by decide), batch30[51]'(by decide),
  batch31[9]'(by decide), batch31[23]'(by decide), batch31[24]'(by decide), batch31[25]'(by decide), batch32[23]'(by decide), batch32[26]'(by decide),
  batch32[27]'(by decide), batch32[28]'(by decide), batch32[52]'(by decide), batch32[60]'(by decide), batch32[61]'(by decide), batch33[15]'(by decide),
  batch33[30]'(by decide), batch36[25]'(by decide), batch36[36]'(by decide), batch39[15]'(by decide), batch39[36]'(by decide), batch42[21]'(by decide),
  batch42[43]'(by decide), batch42[44]'(by decide), batch48[56]'(by decide), batch48[57]'(by decide), batch48[58]'(by decide), batch53[49]'(by decide),
  batch53[51]'(by decide), batch53[53]'(by decide), batch53[55]'(by decide), batch55[41]'(by decide), batch55[42]'(by decide), batch55[49]'(by decide),
  batch55[52]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys746.contains
  exactCore := true

private def localIndex746 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩,
  ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078698535, 3, [5, 7, 8, 9], 23⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4434168955431, 3, [4, 5, 8, 9], 23⟩, ⟨4434169053711, 3, [4, 5, 8, 9], 23⟩,
  ⟨4434169053719, 3, [4, 5, 8, 9], 23⟩, ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩,
  ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442230374935, 3, [4, 6, 7, 8], 39⟩,
  ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨5533127033359, 3, [5, 8, 9], 23⟩, ⟨22025801351703, 3, [7, 8, 9], 23⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩,
  ⟨22026338222607, 3, [3, 4, 7, 9], 19⟩, ⟨22025264480807, 3, [7, 8, 9], 23⟩, ⟨4433623704087, 3, [3, 4, 7, 8], 33⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433640473111, 3, [4, 5, 8, 9], 24⟩, ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4433078706727, 3, [4, 5, 7, 8], 45⟩, ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩, ⟨4434152964647, 3, [3, 4, 5, 7], 33⟩, ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩, ⟨4434160575015, 3, [3, 4, 7, 8], 31⟩,
  ⟨4433087087119, 3, [5, 6, 7, 8], 33⟩, ⟨4433087349263, 3, [3, 5, 7, 8], 29⟩, ⟨4434161091095, 3, [3, 5, 7, 8], 29⟩, ⟨4434161091111, 3, [3, 5, 7, 8], 21⟩, ⟨4433103602191, 3, [4, 5, 8, 9], 27⟩, ⟨4433104093711, 3, [5, 6, 7, 8], 39⟩,
  ⟨4434177835543, 3, [3, 4, 5, 8], 31⟩, ⟨4433104093735, 3, [3, 4, 5, 8], 31⟩, ⟨4433112252967, 3, [3, 5, 7, 8], 51⟩, ⟨4433112515111, 3, [3, 5, 7, 8], 35⟩, ⟨4433112613391, 3, [3, 5, 7, 8], 35⟩, ⟨4433120379407, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433665638951, 3, [3, 4, 5, 8], 35⟩, ⟨4437373665831, 3, [3, 5, 7], 31⟩, ⟨4437381792295, 3, [3, 5, 7, 8], 39⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4441693504039, 2, [0, 3, 4, 6, 8], 24⟩, ⟨4450258567719, 3, [0, 5, 7, 8], 35⟩,
  ⟨4450266694167, 3, [0, 3, 7, 8], 27⟩, ⟨4450266694183, 3, [0, 3, 7, 8], 27⟩, ⟨4433087349279, 3, [3, 5, 7, 8], 33⟩, ⟨4433087349295, 3, [3, 5, 7, 8], 33⟩, ⟨4434161091127, 3, [3, 5, 7, 8], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨4708501570071, 3, [5, 7, 8, 9], 25⟩, ⟨4708501570063, 3, [5, 7, 8, 9], 25⟩, ⟨4707956834855, 3, [3, 4, 5, 7], 27⟩,
  ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound746 : checkSeedIndex localPlan746 localIndex746 = true :=
  index_of_summary_map localPlan746 (by decide +kernel)

private def localTags746 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 396437508919302826020102064518087822443074062129788223521, 72416463462238311161588697906639311194948693273623331910, 398838057602085766496035670412895584939868235646727619655,
  3262593502019257276676252561744758820971669149078261783, 3160818821779622307883596052759738593587302478407467044, 2394559451459349422749054887555743577077116563846594594, 392612300315108711136083299972903147517878283727510896666,
  2969248110027757063384225338782622677955324735723081801, 398263294315120307152154135198773297670410983377421271072, 2298771080231360411963577489523532085073789468808511740, 3927078284404075429324747538668223777602414632341471257,
  399221074797749605943605226397623362785212716883139887147, 3448164658739854662753715032651122165061293439247257633, 396826632268316820988151217771579413873714583653427712018, 3160818821779622307883271846162057882137283752513835068,
  102683203626287221525272669174943270649197401016988074018, 396922350486328878047499328729690554579937940911338030129, 394719410068412699366216326414917561158187510517290631193, 2298771080231360411963249405704978221686074416676278294,
  3927078284404075429324747538668223777602414632341471257, 395677234396514857084264775590450512888367818498137391147, 3448164658739854662753715032651122478658194500713320480, 398454907318985190569529235651571848513540109263046053905,
  3160818821779622307883271846162057882137283627960373307, 105652457581764001115429512650591976180949297744195092514, 398550637229032647361327163671907339324907256930739094608, 398837997681209949863928445130770299260685886351335882777,
  2394559359065967566777140795211600208210285112579067927, 4118641688536249953008549040915959535464155373025296410, 394910982241487796660746011897682720998317188603599323180, 396724835756474158686256447519549361368074360843863986201,
  92166282924488976861547524392745456614300639694848
]

private theorem localCoverage746 :
    indexedCliqueCoverage localPlan746 localIndex746 4434160697863 35184097288767 localTags746 = true := by decide +kernel

theorem localCovered746 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160697863 x) (upper : packedSubset x 35184097288767)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan746 localIndex746 localIndexSound746
    localCoverage746 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows746 kept (equal rfl ▸ correct) noClique absent

private def localKeys747 : List Nat := []

private def localRows747 : List SemanticReceipt := []

private theorem alignedRows747 :
    localRows747.map SemanticReceipt.core = localKeys747.map (fun c => c % 2^36) := by rfl

private def localPlan747 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch7[61]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch8[55]'(by decide),
  batch8[56]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[46]'(by decide), batch9[47]'(by decide),
  batch10[1]'(by decide), batch10[2]'(by decide), batch10[25]'(by decide), batch10[42]'(by decide), batch10[43]'(by decide), batch11[10]'(by decide),
  batch12[5]'(by decide), batch12[15]'(by decide), batch12[50]'(by decide), batch13[62]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide),
  batch14[54]'(by decide), batch15[16]'(by decide), batch15[23]'(by decide), batch17[2]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide),
  batch17[57]'(by decide), batch26[33]'(by decide), batch28[20]'(by decide), batch29[32]'(by decide), batch30[43]'(by decide), batch31[49]'(by decide),
  batch33[11]'(by decide), batch36[19]'(by decide), batch36[36]'(by decide), batch42[44]'(by decide), batch44[9]'(by decide), batch47[52]'(by decide),
  batch48[62]'(by decide), batch48[63]'(by decide), batch53[49]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys747.contains
  exactCore := true

private def localIndex747 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩,
  ⟨4434152178455, 3, [3, 7, 8, 9], 23⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433086792463, 3, [2, 3, 8, 9], 35⟩, ⟨4434160534295, 3, [0, 3, 8, 9], 29⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩,
  ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩,
  ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4434160567079, 3, [3, 7, 8, 9], 21⟩, ⟨4433095213863, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4437381792295, 3, [3, 5, 7, 8], 39⟩, ⟨4450266694183, 3, [0, 3, 7, 8], 27⟩, ⟨4707956343591, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4433078960943, 3, [3, 5, 7, 8], 37⟩,
  ⟨4433087349519, 3, [3, 5, 7, 8], 37⟩, ⟨4434161091367, 3, [3, 5, 7, 8], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound747 : checkSeedIndex localPlan747 localIndex747 = true :=
  index_of_summary_map localPlan747 (by decide +kernel)

private def localTags747 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3448164750218894736283338198514722235344103830219522081, 3448164658739854662753715037590792529058127056950333465, 395677200782311720199969372951951857959020061709758959630,
  3065036388862362857052744223633632370134438349019615275, 393570042797268200499821882266001590586394388595587809313, 3160818821779622307883271846162057882137283580712718369, 395485635916967806123023595433145773399577297388463980578,
  3065036388862362857052744223633632370134420636574158856, 393474269133784479873756064695462474846764631963518238753, 3160818821779622307883271846162057882137283576417685546, 396251882226010621370968467474684723219471436585212575778,
  3160818821779622307883271846162057882137265992821313543, 395485634455466168792120677229459731739027919025352212514, 270851575815
]

private theorem localCoverage747 :
    indexedCliqueCoverage localPlan747 localIndex747 4434160698119 35184097289023 localTags747 = true := by decide +kernel

theorem localCovered747 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160698119 x) (upper : packedSubset x 35184097289023)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan747 localIndex747 localIndexSound747
    localCoverage747 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows747 kept (equal rfl ▸ correct) noClique absent

private def localKeys748 : List Nat := []

private def localRows748 : List SemanticReceipt := []

private theorem alignedRows748 :
    localRows748.map SemanticReceipt.core = localKeys748.map (fun c => c % 2^36) := by rfl

private def localPlan748 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch5[47]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch7[61]'(by decide),
  batch8[50]'(by decide), batch9[13]'(by decide), batch9[44]'(by decide), batch9[47]'(by decide), batch10[25]'(by decide), batch10[42]'(by decide),
  batch10[43]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[10]'(by decide), batch12[15]'(by decide), batch12[49]'(by decide),
  batch12[50]'(by decide), batch13[20]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[52]'(by decide), batch14[53]'(by decide),
  batch15[16]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide), batch20[9]'(by decide), batch24[50]'(by decide), batch26[33]'(by decide),
  batch26[34]'(by decide), batch28[0]'(by decide), batch28[6]'(by decide), batch28[27]'(by decide), batch29[15]'(by decide), batch29[32]'(by decide),
  batch29[40]'(by decide), batch30[42]'(by decide), batch31[36]'(by decide), batch33[10]'(by decide), batch36[36]'(by decide), batch41[50]'(by decide),
  batch42[36]'(by decide), batch47[53]'(by decide), batch48[61]'(by decide), batch53[49]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys748.contains
  exactCore := true

private def localIndex748 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4434160534295, 3, [0, 3, 8, 9], 29⟩, ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433632084631, 3, [3, 4, 5, 8], 39⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433657348751, 3, [3, 5, 6, 8], 31⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178343, 3, [3, 7, 8, 9], 23⟩, ⟨4434152276663, 3, [3, 7, 8, 9], 31⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4434160566935, 3, [3, 7, 8, 9], 29⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434194088591, 3, [3, 5, 6, 8], 35⟩, ⟨4437381792295, 3, [3, 5, 7, 8], 39⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩,
  ⟨4451340403351, 3, [3, 5, 7, 8], 25⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩, ⟨4434161091223, 3, [3, 5, 7, 8], 41⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound748 : checkSeedIndex localPlan748 localIndex748 = true :=
  index_of_summary_map localPlan748 (by decide +kernel)

private def localTags748 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 396826560746191951895317299637790657050189561251049308192, 395389846176317970657826594943186195809657519766435663918, 395868799263129913977424935743871072821933453819817230370,
  3448164658739854662753715032651046163324459491512877061, 395485628609883344516410288354839365655293167840054480939, 396054368957345332310724670695171101099081468007175815181, 389158517000680299234120335045454398954932210072752128,
  3448164658739854662753715032651046163324459491512877061, 392420628758963326303939658395640218531215229531317473294, 393659844674742380969539753465248742999677188128763936781, 484892720118596910789228618993450075325450563266875398,
  393659844674742380969539753465248742999677188128763936781, 6040189055757444022338236513177904796761354504000311296, 3065036388862362857052744223633632370145961114645823491, 392995355417354839838968712886554320794892782951303610401,
  392995334956331917184987195403562911191940665593201299503, 393570069105234303754423082441014560448420943418682904608, 3256601254607680139049144342970379946981235082668609573, 393091152555942395627238199430245775542237898935098081316,
  3065036388862362857052744223633632370134420636310573068, 392612240392092014117383803597981806753314773729210925089, 3160818821779622307883271846162057882137283567827423274, 396347650044000710833768416515657526147415594764624724002,
  3160818821779622307883271846162057882137265992823541762, 396251869072473583286441512069414493860463606513958912034, 335276675074
]

private theorem localCoverage748 :
    indexedCliqueCoverage localPlan748 localIndex748 4434160697991 35184097289151 localTags748 = true := by decide +kernel

theorem localCovered748 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160697991 x) (upper : packedSubset x 35184097289151)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan748 localIndex748 localIndexSound748
    localCoverage748 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows748 kept (equal rfl ▸ correct) noClique absent

private def localKeys749 : List Nat := []

private def localRows749 : List SemanticReceipt := []

private theorem alignedRows749 :
    localRows749.map SemanticReceipt.core = localKeys749.map (fun c => c % 2^36) := by rfl

private def localPlan749 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide),
  batch7[61]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch8[62]'(by decide), batch9[9]'(by decide),
  batch9[10]'(by decide), batch9[42]'(by decide), batch9[43]'(by decide), batch9[44]'(by decide), batch9[46]'(by decide), batch9[56]'(by decide),
  batch10[0]'(by decide), batch10[1]'(by decide), batch10[42]'(by decide), batch10[43]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide),
  batch12[4]'(by decide), batch12[5]'(by decide), batch12[16]'(by decide), batch12[49]'(by decide), batch12[50]'(by decide), batch13[20]'(by decide),
  batch13[62]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[52]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide),
  batch15[23]'(by decide), batch15[24]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[10]'(by decide),
  batch17[57]'(by decide), batch17[61]'(by decide), batch20[9]'(by decide), batch26[33]'(by decide), batch26[34]'(by decide), batch28[0]'(by decide),
  batch29[32]'(by decide), batch29[39]'(by decide), batch29[40]'(by decide), batch30[41]'(by decide), batch31[53]'(by decide), batch33[10]'(by decide),
  batch33[11]'(by decide), batch33[15]'(by decide), batch36[16]'(by decide), batch36[19]'(by decide), batch47[53]'(by decide), batch47[54]'(by decide),
  batch48[59]'(by decide), batch48[63]'(by decide), batch55[9]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys749.contains
  exactCore := true

private def localIndex749 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434160534103, 3, [0, 3, 8, 9], 36⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4433086792463, 3, [2, 3, 8, 9], 35⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437918761495, 2, [3, 5, 6, 7, 8], 24⟩,
  ⟨4437381759503, 3, [3, 5, 8], 27⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩,
  ⟨4441676726799, 3, [4, 6, 7, 8], 29⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩,
  ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4433657348751, 3, [3, 5, 6, 8], 31⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4434152800855, 3, [3, 5, 7, 8], 35⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4433086825039, 3, [3, 7, 8, 9], 25⟩, ⟨4433095311951, 3, [3, 4, 5, 8], 39⟩, ⟨4434194088591, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433120346895, 3, [3, 5, 6, 8], 31⟩, ⟨4433120379407, 3, [3, 6, 7, 8], 35⟩, ⟨4437373403751, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩, ⟨4433079059055, 3, [3, 5, 7, 8], 37⟩,
  ⟨4433087349327, 3, [3, 5, 7, 8], 37⟩, ⟨4434161091367, 3, [3, 5, 7, 8], 33⟩, ⟨4434152702567, 3, [3, 5, 7, 8], 35⟩
]

private theorem localIndexSound749 : checkSeedIndex localPlan749 localIndex749 = true :=
  index_of_summary_map localPlan749 (by decide +kernel)

private def localTags749 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 392995340802338466529929146255946535978360954878647336991, 392995340802338466508598868218302242057075277526082654253, 394049001729839991468427741225160905367511434059392880685,
  3256601254607680139049144342970379946981235082668609549, 393186953988291742503248045339112574924724118548865286180, 3448164658739854662753715032651046163324459491512881160, 393091105788893526405709580091699250553266895057351348243,
  3256601254607680139049144342970379946981235082668605444, 393953217836290835999591812280821421652801937050099580964, 3448164658739854662753715032651046163324459491512881175, 393570022337650227196877909448558599009877150304982994964,
  3448164658739854662753715032651046163324459491512877061, 393091105788893526405709580091699250553266613582374637587, 2969248110027757063383897408405694610333386579583893567, 396634998803360708336037199869525185858940666731856724000,
  396634998803360708336036874395311964894438338787888992318, 393570023799196466017996158825429119565387416835283222562, 3448164658739854662753715032651046163324459491512877061, 393091105788871225660511049468557714816548347047065948179,
  394138749531262971237776736911233214619558044104446312461, 389132209993510789602343757921197534782315122775560192, 3448164658739854662753715032651046163324459491512877061, 393665803308976646336001011464206329146402743097790304278,
  3256601254607680139049144342970379946981235082668605517, 393186952526790105172345127135426533264174740190048485412, 2394559359065967566777144038602337396336323916542578703, 394234530502568487192525608973789259956207641472446431258,
  394234530502567089291424133600430184520999313419222716423, 398454862103801982228172269048670742843139306553296621575, 3160818821779622307883271846162057882137265992821968914, 397592814363101146948317076611068539773274849686195535906,
  3256601254607680139049144342970379946981235082937241609, 393186953988269441758049514636742876636846900372686700580, 3160818821779622307883271846162057882137265992552943666, 397688583642414472204045354528084354671395741231185395746,
  3256601254607680139049144342970379946981235082936782850, 392516488650486150219362567276107576138743416459441209380, 304947597365
]

private theorem localCoverage749 :
    indexedCliqueCoverage localPlan749 localIndex749 4434160697927 35184097289215 localTags749 = true := by decide +kernel

theorem localCovered749 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160697927 x) (upper : packedSubset x 35184097289215)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan749 localIndex749 localIndexSound749
    localCoverage749 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows749 kept (equal rfl ▸ correct) noClique absent

private def localKeys750 : List Nat := []

private def localRows750 : List SemanticReceipt := []

private theorem alignedRows750 :
    localRows750.map SemanticReceipt.core = localKeys750.map (fun c => c % 2^36) := by rfl

private def localPlan750 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch8[48]'(by decide), batch8[60]'(by decide), batch9[10]'(by decide), batch9[13]'(by decide), batch9[26]'(by decide),
  batch9[43]'(by decide), batch10[0]'(by decide), batch10[14]'(by decide), batch10[25]'(by decide), batch10[42]'(by decide), batch12[4]'(by decide),
  batch12[15]'(by decide), batch15[16]'(by decide), batch17[1]'(by decide), batch17[13]'(by decide), batch20[54]'(by decide), batch28[0]'(by decide),
  batch28[6]'(by decide), batch28[20]'(by decide), batch28[24]'(by decide), batch28[25]'(by decide), batch29[5]'(by decide), batch29[34]'(by decide),
  batch30[49]'(by decide), batch30[50]'(by decide), batch31[13]'(by decide), batch31[36]'(by decide), batch31[40]'(by decide), batch31[52]'(by decide),
  batch32[52]'(by decide), batch36[16]'(by decide), batch36[18]'(by decide), batch39[15]'(by decide), batch41[50]'(by decide), batch42[4]'(by decide),
  batch44[7]'(by decide), batch44[9]'(by decide), batch47[53]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide), batch54[62]'(by decide),
  batch54[63]'(by decide), batch55[5]'(by decide), batch55[6]'(by decide), batch55[9]'(by decide), batch55[48]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys750.contains
  exactCore := true

private def localIndex750 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152182311, 3, [3, 7, 8, 9], 21⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩, ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152178343, 3, [3, 7, 8, 9], 23⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4434152190487, 3, [3, 4, 7, 8], 51⟩, ⟨4433078448679, 3, [3, 4, 7, 8], 39⟩, ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4433078964775, 3, [3, 5, 7, 8], 33⟩,
  ⟨4434160570895, 3, [3, 6, 7, 8], 35⟩, ⟨4434160570903, 3, [3, 6, 7, 8], 31⟩, ⟨4434160927271, 3, [5, 7, 8, 9], 25⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095217671, 3, [3, 4, 6, 8], 39⟩,
  ⟨4433112252967, 3, [3, 5, 7, 8], 51⟩, ⟨4437373403751, 3, [3, 5, 7, 8], 41⟩, ⟨4437373407783, 3, [3, 5, 7, 8], 43⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4450258309671, 3, [0, 3, 7, 8], 31⟩,
  ⟨4709030052519, 3, [3, 7, 8, 9], 24⟩, ⟨4707956343591, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4434160571031, 3, [3, 4, 5, 8], 39⟩,
  ⟨4434160571159, 3, [3, 4, 5, 8], 39⟩, ⟨4434160570967, 3, [3, 4, 5, 8], 39⟩, ⟨4434160669199, 3, [3, 6, 7, 8], 39⟩, ⟨4434152702567, 3, [3, 5, 7, 8], 35⟩, ⟨4707956347431, 3, [3, 7, 8, 9], 23⟩
]

private theorem localIndexSound750 : checkSeedIndex localPlan750 localIndex750 = true :=
  index_of_summary_map localPlan750 (by decide +kernel)

private def localTags750 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 392324901863308992112954404457436509265503625093691932698, 3065036388863751570597814497251420764275264756530679843, 395389857867975641990834836578884634093729192632962383905,
  3256601254607680139049144342970379948135581623333294092, 394336278876290170825756883027801110729742840358321651748, 2298771080231360433309107260376443316848026914281816069, 383128271127733118183772796555439337761255914351693849,
  3256601254607680139049144342970379946981235082671292421, 3448164750129691415180887063040282666642427684520788004, 3448164658739854662753715037584747770831156528069742605, 395006726675518599911766396986274208571453744194833616905,
  383128269899811628161427173860441649872382825630797847, 3256601254607680139049144342970379946981235082671292421, 395389885636506752639119750132673279147186135541251112996, 3262561348916330358392791001869197274181217316361605132,
  396251889533206600315009293669184595146349032866306392100, 1819864762097640316148803026286216837386162462740185092, 395772986047199217913827274855775321319069750528814153752, 2496306271242816064833418297718266345324724554116894759,
  392324857926691629514309499730673470921970959848526839839, 484955473389750956631047529516307455979342943548870671, 2298771080231360412176133651123203738438082632663044137, 3448164749661375765840073577995473632108346105591889945,
  3448164658739854662753715037584747752384130889189167110, 392995326278109819699684976672197266981219518915545141254, 478910702594063286724281247893024926397143763166367767, 3448164658739854662753715032651046163324459491512877102,
  2496306271220514979248674816459108130369556344136011782, 392324856465189992183401389230126476600600565808740958239, 484955473389751296913414371235070516892033707510009870, 2394559359065967566777144038602337396336323916542578730,
  392893596904310823892672333588736353062827974571801378842, 392893596904309436540360579951673663690179663350255718400, 395964532004010259819287920540117876645690464266395455488, 5625290284318760675155723227139
]

private theorem localCoverage750 :
    indexedCliqueCoverage localPlan750 localIndex750 4434160701959 35184097293311 localTags750 = true := by decide +kernel

theorem localCovered750 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160701959 x) (upper : packedSubset x 35184097293311)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan750 localIndex750 localIndexSound750
    localCoverage750 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows750 kept (equal rfl ▸ correct) noClique absent

private def localKeys751 : List Nat := []

private def localRows751 : List SemanticReceipt := []

private theorem alignedRows751 :
    localRows751.map SemanticReceipt.core = localKeys751.map (fun c => c % 2^36) := by rfl

private def localPlan751 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch5[47]'(by decide),
  batch5[60]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[21]'(by decide), batch7[61]'(by decide), batch8[50]'(by decide),
  batch9[12]'(by decide), batch9[26]'(by decide), batch9[47]'(by decide), batch10[2]'(by decide), batch10[42]'(by decide), batch10[53]'(by decide),
  batch10[55]'(by decide), batch11[10]'(by decide), batch12[15]'(by decide), batch12[50]'(by decide), batch12[52]'(by decide), batch14[53]'(by decide),
  batch14[54]'(by decide), batch15[24]'(by decide), batch17[3]'(by decide), batch20[9]'(by decide), batch20[12]'(by decide), batch20[54]'(by decide),
  batch21[8]'(by decide), batch23[60]'(by decide), batch23[63]'(by decide), batch24[51]'(by decide), batch25[42]'(by decide), batch26[26]'(by decide),
  batch26[33]'(by decide), batch28[0]'(by decide), batch28[17]'(by decide), batch28[20]'(by decide), batch28[25]'(by decide), batch29[19]'(by decide),
  batch29[27]'(by decide), batch29[32]'(by decide), batch30[47]'(by decide), batch30[48]'(by decide), batch30[50]'(by decide), batch31[4]'(by decide),
  batch36[18]'(by decide), batch36[36]'(by decide), batch39[9]'(by decide), batch40[51]'(by decide), batch42[4]'(by decide), batch42[44]'(by decide),
  batch44[18]'(by decide), batch44[37]'(by decide), batch47[30]'(by decide), batch47[31]'(by decide), batch47[42]'(by decide), batch48[24]'(by decide),
  batch48[25]'(by decide), batch48[26]'(by decide), batch49[46]'(by decide), batch54[21]'(by decide), batch54[22]'(by decide), batch54[63]'(by decide),
  batch56[28]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys751.contains
  exactCore := true

private def localIndex751 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434160534295, 3, [0, 3, 8, 9], 29⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442750468631, 3, [3, 4, 6, 8], 29⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615317527, 3, [3, 4, 7, 8], 39⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩,
  ⟨4433615833623, 3, [3, 5, 7, 8], 33⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433624189527, 3, [3, 5, 7, 8], 39⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩, ⟨4433648865815, 3, [3, 6, 7, 8], 39⟩, ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩,
  ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152180263, 3, [3, 7, 8, 9], 36⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4433078448679, 3, [3, 4, 7, 8], 39⟩, ⟨4434152540711, 3, [3, 4, 7, 8], 45⟩,
  ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4434160568847, 3, [3, 6, 7, 8], 35⟩, ⟨4434160568855, 3, [3, 6, 7, 8], 25⟩, ⟨4434160570903, 3, [3, 6, 7, 8], 31⟩, ⟨4434160667151, 3, [3, 6, 7, 8], 39⟩,
  ⟨4437373407783, 3, [3, 5, 7, 8], 43⟩, ⟨4437381792295, 3, [3, 5, 7, 8], 39⟩, ⟨4442742213159, 3, [3, 4, 6, 7], 29⟩, ⟨4450795178519, 3, [0, 3, 7, 8], 31⟩, ⟨4450258309671, 3, [0, 3, 7, 8], 31⟩, ⟨4450266694183, 3, [0, 3, 7, 8], 27⟩,
  ⟨4433615309495, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309431, 3, [3, 4, 5, 8], 39⟩, ⟨4434152180327, 3, [3, 4, 5, 8], 35⟩, ⟨4434152180519, 3, [3, 4, 5, 8], 35⟩, ⟨4434152180391, 3, [3, 4, 5, 8], 35⟩, ⟨4434160568887, 3, [3, 6, 7, 8], 31⟩,
  ⟨4434160568919, 3, [3, 6, 7, 8], 27⟩, ⟨4434152188455, 3, [3, 4, 7, 8], 51⟩, ⟨4433111992871, 3, [3, 6, 7, 8], 39⟩, ⟨4433623702103, 3, [3, 4, 5, 8], 39⟩, ⟨4433623702167, 3, [3, 4, 5, 8], 39⟩, ⟨4434160571159, 3, [3, 4, 5, 8], 39⟩,
  ⟨4434152180535, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound751 : checkSeedIndex localPlan751 localIndex751 = true :=
  index_of_summary_map localPlan751 (by decide +kernel)

private def localTags751 : Array Nat :=
  #[
  2298771080231360412176133651123203738438082632658321420, 397018185533884892278983937762997851166093481529021431833, 2298771080231360411963578440250601722112004053401604116, 393186926219738321581910250027613098503023276473865338905,
  395006757367454397614811735840899905105959416782517112862, 1245160027076731814443266049159899230614940824487329796, 394623626175062856445990329152762565370436609163236933650, 484959857894671456357437422979742054369516906161049621,
  1819864762097626386114602261455457031020177327405338671, 394144715472046500062479100656145016832039114139927904280, 6040256193555812826436013838721143636456132388973711370, 2298771080231360411963576538793968098913151656063664131,
  394336278876223258381710730095629563035298312250690502681, 396820571512861271655869271078234544352277232533518290962, 1819864762097626386104217667738387375763116334743224398, 395198282772633196348814035958336091792388552650672111640,
  4405931987586821124263504921233947539241374571726770179, 3065036388862362857052744223633632370134438379087462413, 397592814362030717984315522370489687769843395282396250145, 397682611855245280026294002887739318499586415847124434948,
  398065764970182297273618297212568783376758901435219120165, 396820570051517141164160609106078812691100047469557714967, 1819864762097640316148803026286215821652746758928138315, 397113969427032658813283121846194444122805162869568110616,
  1819864762097626386021465045411242495567836167785418800, 396724819679733135830313210577290196615854254365214638104, 383128271127740944678213800387836971034603295265067042, 766339937428085356498912832647271374026185848159862789,
  396820571512861271655921196106816114955466880443488665603, 398359104517191684222201284117846185656226224461991772223, 397682619162017556040839319477050457830903400811652382724, 478910702594044550103318598046716725335151695505068036,
  149074840973431854705661880846873496044137209462830
]

private theorem localCoverage751 :
    indexedCliqueCoverage localPlan751 localIndex751 4434160699911 35184097295359 localTags751 = true := by decide +kernel

theorem localCovered751 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160699911 x) (upper : packedSubset x 35184097295359)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan751 localIndex751 localIndexSound751
    localCoverage751 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows751 kept (equal rfl ▸ correct) noClique absent

private def localKeys752 : List Nat := []

private def localRows752 : List SemanticReceipt := []

private theorem alignedRows752 :
    localRows752.map SemanticReceipt.core = localKeys752.map (fun c => c % 2^36) := by rfl

private def localPlan752 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch3[59]'(by decide), batch9[9]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch9[56]'(by decide),
  batch10[42]'(by decide), batch10[43]'(by decide), batch12[15]'(by decide), batch24[51]'(by decide), batch28[0]'(by decide), batch28[9]'(by decide),
  batch28[11]'(by decide), batch28[17]'(by decide), batch28[20]'(by decide), batch28[22]'(by decide), batch28[52]'(by decide), batch28[55]'(by decide),
  batch28[62]'(by decide), batch29[10]'(by decide), batch29[45]'(by decide), batch30[44]'(by decide), batch30[45]'(by decide), batch31[4]'(by decide),
  batch31[9]'(by decide), batch31[37]'(by decide), batch31[38]'(by decide), batch31[56]'(by decide), batch32[33]'(by decide), batch32[41]'(by decide),
  batch33[15]'(by decide), batch36[17]'(by decide), batch36[36]'(by decide), batch39[1]'(by decide), batch42[2]'(by decide), batch47[26]'(by decide),
  batch47[27]'(by decide), batch47[31]'(by decide), batch47[32]'(by decide), batch48[21]'(by decide), batch48[22]'(by decide), batch48[23]'(by decide),
  batch55[56]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys752.contains
  exactCore := true

private def localIndex752 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433078437479, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433078437671, 3, [3, 4, 5, 8], 27⟩, ⟨4434152180263, 3, [3, 7, 8, 9], 36⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4434152187431, 3, [3, 4, 6, 7], 43⟩, ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4433078543887, 3, [3, 4, 7, 8], 39⟩,
  ⟨4433078568487, 3, [3, 7, 8, 9], 27⟩, ⟨4433078699559, 3, [4, 5, 7, 8], 41⟩, ⟨4433079059983, 3, [3, 5, 7, 8], 33⟩, ⟨4434160567823, 3, [3, 6, 7, 8], 29⟩, ⟨4434160567831, 3, [3, 6, 7, 8], 39⟩, ⟨4434160667151, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433087087119, 3, [5, 6, 7, 8], 33⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095312903, 3, [3, 4, 6, 8], 39⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433111991847, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433120379407, 3, [3, 6, 7, 8], 35⟩, ⟨4437910275623, 3, [3, 5, 6, 7], 27⟩, ⟨4437381792295, 3, [3, 5, 7, 8], 39⟩, ⟨4441668372007, 3, [3, 4, 6, 7], 33⟩, ⟨4450258306599, 3, [4, 5, 7, 8], 31⟩, ⟨4433078437679, 3, [3, 4, 5, 8], 39⟩,
  ⟨4434152179367, 3, [3, 4, 5, 8], 35⟩, ⟨4434152180519, 3, [3, 4, 5, 8], 35⟩, ⟨4433078535791, 3, [3, 4, 5, 8], 39⟩, ⟨4433086826031, 3, [3, 6, 7, 8], 35⟩, ⟨4434160567951, 3, [3, 6, 7, 8], 35⟩, ⟨4433086826255, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433615308463, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound752 : checkSeedIndex localPlan752 localIndex752 = true :=
  index_of_summary_map localPlan752 (by decide +kernel)

private def localTags752 : Array Nat :=
  #[
  1819864762097640316148803026286215821652746758924271627, 395485666607810872394178981421609446736351101748592050200, 1245159934552325636857709309424569338974286544667938847, 484948257247711595701375985106703897558452165141528594,
  2490341791983227017628437837943083635804101224978911254, 394432046693499724678857757755110256822149646887967260703, 4405931987586821123977605348083709385784455568231301124, 478910702594063286615243013861451915341651516748861476,
  484942411508776637685621105956393356432995774249107502, 478910794363005859317552703475584812146642919659278358, 392516436036917812832937892646958246279096459470969110541, 393665794447439643849681193398061873105164546849670303749,
  287354607644011471265662884363337034380497401009147926, 393857398773595348601578704577601154618178286884644782084, 4405931987586821123977600906335505744732552858750881830, 393564063703438262915892356776051848675701016933627461645,
  394432048155358173932848896961692731475374359574405582848, 393665832446482214453157066693867523728523057903915433988, 1245219856140357006088092653000606492900335721407320086, 4405931987586821124263502940529884239911076822365376548,
  670580888091008636307408495527654629180179392597458957, 484924781855360542284025116484954388092808285747609608, 394432046693455125549127752936089922162323883690179891222, 11805115899703086557377819246596
]

private theorem localCoverage752 :
    indexedCliqueCoverage localPlan752 localIndex752 4434160698887 35184097296383 localTags752 = true := by decide +kernel

theorem localCovered752 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160698887 x) (upper : packedSubset x 35184097296383)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan752 localIndex752 localIndexSound752
    localCoverage752 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows752 kept (equal rfl ▸ correct) noClique absent

private def localKeys753 : List Nat := [4434160632335, 4434160632343, 4434160632351, 4434160632359, 4434160632367, 4434160632375, 4709038539303]

private def localRows753 : List SemanticReceipt := [(ofCompact SevenBitmap.row605 SevenBitmap.bank605 SevenBitmap.checked605), (ofCompact SevenBitmap.row606 SevenBitmap.bank606 SevenBitmap.checked606), (ofCompact SevenBitmap.row607 SevenBitmap.bank607 SevenBitmap.checked607), (ofCompact SevenBitmap.row608 SevenBitmap.bank608 SevenBitmap.checked608), (ofCompact SevenBitmap.row609 SevenBitmap.bank609 SevenBitmap.checked609), (ofCompact SevenBitmap.row610 SevenBitmap.bank610 SevenBitmap.checked610), (ofCompact SevenBitmap.row608 SevenBitmap.bank608 SevenBitmap.checked608)]

private theorem alignedRows753 :
    localRows753.map SemanticReceipt.core = localKeys753.map (fun c => c % 2^36) := by rfl

private def localPlan753 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[47]'(by decide), batch1[53]'(by decide),
  batch1[54]'(by decide), batch1[55]'(by decide), batch1[62]'(by decide), batch2[6]'(by decide), batch2[10]'(by decide), batch2[17]'(by decide),
  batch2[21]'(by decide), batch2[22]'(by decide), batch2[27]'(by decide), batch2[33]'(by decide), batch5[46]'(by decide), batch5[49]'(by decide),
  batch6[58]'(by decide), batch7[21]'(by decide), batch7[34]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[61]'(by decide),
  batch9[16]'(by decide), batch9[56]'(by decide), batch10[6]'(by decide), batch10[25]'(by decide), batch10[42]'(by decide), batch11[4]'(by decide),
  batch11[10]'(by decide), batch12[15]'(by decide), batch13[18]'(by decide), batch13[19]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide),
  batch14[56]'(by decide), batch14[57]'(by decide), batch15[16]'(by decide), batch15[21]'(by decide), batch16[51]'(by decide), batch17[10]'(by decide),
  batch17[12]'(by decide), batch17[13]'(by decide), batch17[54]'(by decide), batch17[61]'(by decide), batch18[49]'(by decide), batch18[63]'(by decide),
  batch23[39]'(by decide), batch23[56]'(by decide), batch23[60]'(by decide), batch25[13]'(by decide), batch25[16]'(by decide), batch25[19]'(by decide),
  batch25[58]'(by decide), batch26[33]'(by decide), batch29[13]'(by decide), batch29[28]'(by decide), batch29[53]'(by decide), batch30[32]'(by decide),
  batch30[51]'(by decide), batch31[23]'(by decide), batch31[24]'(by decide), batch31[25]'(by decide), batch32[27]'(by decide), batch32[28]'(by decide),
  batch32[52]'(by decide), batch32[60]'(by decide), batch33[30]'(by decide), batch36[25]'(by decide), batch36[36]'(by decide), batch37[60]'(by decide),
  batch39[36]'(by decide), batch41[34]'(by decide), batch42[21]'(by decide), batch42[43]'(by decide), batch42[44]'(by decide), batch48[56]'(by decide),
  batch48[57]'(by decide), batch48[58]'(by decide), batch53[49]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide), batch53[55]'(by decide),
  batch55[17]'(by decide), batch55[37]'(by decide), batch55[42]'(by decide), batch55[49]'(by decide), batch55[52]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys753.contains
  exactCore := true

private def localIndex753 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩,
  ⟨5533135290903, 2, [5, 6, 7, 8, 9], 16⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433623736847, 3, [3, 4, 7, 8], 33⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩,
  ⟨4433640505871, 3, [4, 5, 8, 9], 24⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433078698535, 3, [5, 7, 8, 9], 23⟩, ⟨4433086800399, 3, [2, 3, 4, 8], 35⟩, ⟨4434168955431, 3, [4, 5, 8, 9], 23⟩, ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4502343205391, 3, [5, 6, 7, 8], 23⟩, ⟨4501806268943, 3, [3, 4, 7, 8], 28⟩, ⟨22025801351703, 3, [7, 8, 9], 23⟩, ⟨22025264480807, 3, [7, 8, 9], 23⟩,
  ⟨4433623704087, 3, [3, 4, 7, 8], 33⟩, ⟨4433623990839, 3, [4, 5, 7, 8], 33⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433640505911, 3, [4, 5, 8, 9], 24⟩, ⟨4433640473111, 3, [4, 5, 8, 9], 24⟩, ⟨4433641030159, 3, [5, 6, 7, 8], 31⟩,
  ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4433078706727, 3, [4, 5, 7, 8], 45⟩, ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩, ⟨4434152964647, 3, [3, 4, 5, 7], 33⟩, ⟨4433086800439, 3, [0, 3, 4, 8], 36⟩,
  ⟨4434160575015, 3, [3, 4, 7, 8], 31⟩, ⟨4433087349263, 3, [3, 5, 7, 8], 29⟩, ⟨4434161091095, 3, [3, 5, 7, 8], 29⟩, ⟨4434161091111, 3, [3, 5, 7, 8], 21⟩, ⟨4434177835543, 3, [3, 4, 5, 8], 31⟩, ⟨4433104093735, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433112252967, 3, [3, 5, 7, 8], 51⟩, ⟨4433112515111, 3, [3, 5, 7, 8], 35⟩, ⟨4433665638951, 3, [3, 4, 5, 8], 35⟩, ⟨4437373665831, 3, [3, 5, 7], 31⟩, ⟨4437381792295, 3, [3, 5, 7, 8], 39⟩, ⟨4442205536807, 3, [0, 7, 8], 30⟩,
  ⟨4441693504039, 2, [0, 3, 4, 6, 8], 24⟩, ⟨4450803597879, 3, [1, 3, 7, 8], 27⟩, ⟨4450258567719, 3, [0, 5, 7, 8], 35⟩, ⟨4450266694167, 3, [0, 3, 7, 8], 27⟩, ⟨4450266694183, 3, [0, 3, 7, 8], 27⟩, ⟨4433087349279, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433087349295, 3, [3, 5, 7, 8], 33⟩, ⟨4434161091127, 3, [3, 5, 7, 8], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩,
  ⟨4434177638919, 3, [2, 4, 5, 8], 42⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩, ⟨4708501570063, 3, [5, 7, 8, 9], 25⟩, ⟨4707956834855, 3, [3, 4, 5, 7], 27⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound753 : checkSeedIndex localPlan753 localIndex753 = true :=
  index_of_summary_map localPlan753 (by decide +kernel)

private def localTags753 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 396820632804519298234691651274875399738978746910334124065, 104790437609036762618020451669928923564027480291297133638, 399029623929243518808695215016138277694564969654714369095,
  3262602271073685474749758397644534262211943261831696415, 3160818821779622307883596686594710151154097266026545188, 2394559451503953635446590034673544332496448592235724834, 392803866642311064258575171980548357968017923122214666266,
  2969248110027757063384225655700108585867338024678264908, 398646429892528284656130431243452724603666970929747001376, 2298771080231360411963578044129132294788663543806431316, 3927078284404075429324747538668223777602414632341471257,
  399508417711706561594960054839757209219366820311041048619, 3448164658739854662753715032651122294191316739341488165, 397497107836455471349147235282084780584679171788858462260, 3160818821779622307883271846162057882137283769694031936,
  102683208010792133517981423785997768798046459984785702946, 397592830439128548339842365273968673373782379293433267249, 395485668069401706602138950084862290338665966874568294425, 2298771080231360411963249405713440776211197579322855453,
  3927078284404075429324747538668223777602414632341471257, 396251928993393991562544034708087927576694014236485746731, 3448164658739854662753715032651121648549363069032075300, 394144772379309702140580238995826057886473919960615555090,
  3160818821779622307883271846162057882137283632252915765, 105652419582721430511953639354786325557590786689948975138, 394240467212871850128686143717325704552313867568440607824, 395389888560402054407782062840806182593919687129556451353,
  2394559359065967566777140795223688783877744908728143875, 4118641688536249953008549040915959535464155373025296410, 395581457809626447702280801211167949195544083685610291244, 394042968559958853184129340222036320296733686033448898592,
  92166505922413071471517050379016192454097027469312
]

private theorem localCoverage753 :
    indexedCliqueCoverage localPlan753 localIndex753 4434160632327 35184097223231 localTags753 = true := by decide +kernel

theorem localCovered753 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160632327 x) (upper : packedSubset x 35184097223231)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan753 localIndex753 localIndexSound753
    localCoverage753 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows753 kept (equal rfl ▸ correct) noClique absent

private def localKeys754 : List Nat := []

private def localRows754 : List SemanticReceipt := []

private theorem alignedRows754 :
    localRows754.map SemanticReceipt.core = localKeys754.map (fun c => c % 2^36) := by rfl

private def localPlan754 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[53]'(by decide), batch5[49]'(by decide), batch7[34]'(by decide),
  batch7[56]'(by decide), batch7[59]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch8[55]'(by decide), batch8[56]'(by decide),
  batch9[12]'(by decide), batch9[13]'(by decide), batch9[46]'(by decide), batch9[47]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide),
  batch10[25]'(by decide), batch10[42]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch12[15]'(by decide), batch12[41]'(by decide),
  batch13[14]'(by decide), batch13[19]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[54]'(by decide), batch14[56]'(by decide),
  batch15[16]'(by decide), batch17[2]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide), batch17[57]'(by decide), batch26[33]'(by decide),
  batch28[20]'(by decide), batch29[32]'(by decide), batch30[43]'(by decide), batch31[49]'(by decide), batch36[36]'(by decide), batch42[44]'(by decide),
  batch44[9]'(by decide), batch47[52]'(by decide), batch48[62]'(by decide), batch48[63]'(by decide), batch53[49]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys754.contains
  exactCore := true

private def localIndex754 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4434152178455, 3, [3, 7, 8, 9], 23⟩,
  ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433086792463, 3, [2, 3, 8, 9], 35⟩, ⟨4434160534295, 3, [0, 3, 8, 9], 29⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩,
  ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩,
  ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4434160567079, 3, [3, 7, 8, 9], 21⟩, ⟨4433095213863, 3, [3, 4, 5, 8], 39⟩, ⟨4437381792295, 3, [3, 5, 7, 8], 39⟩, ⟨4450266694183, 3, [0, 3, 7, 8], 27⟩,
  ⟨4707956343591, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4433078960943, 3, [3, 5, 7, 8], 37⟩, ⟨4433087349519, 3, [3, 5, 7, 8], 37⟩, ⟨4434161091367, 3, [3, 5, 7, 8], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound754 : checkSeedIndex localPlan754 localIndex754 = true :=
  index_of_summary_map localPlan754 (by decide +kernel)

private def localTags754 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3448164750263496907255518038852950985702810113213071393, 3448164658739854662753715037595628287677380753321299998, 396060330513601644654351727580675600243945240768373002258,
  3065036388862362857052744223633632370134438366199746605, 393953172528602727125166032141341656263144161785541689377, 3160818821779622307883271846162057882137283602187816997, 395868765648280032003164022467713931118475798251261132834,
  3065036388862362857052744223633632370134420636574486540, 393857347712115678207869741887288179724929179038985093153, 3160818821779622307883271846162057882137283597892325420, 396443450013934078936684269598364541388348423246388133922,
  3160818821779622307883271846162057882137265992821641220, 395868764186109370614799889463179548667031707763115032610, 270851903492
]

private theorem localCoverage754 :
    indexedCliqueCoverage localPlan754 localIndex754 4434160632583 35184097223487 localTags754 = true := by decide +kernel

theorem localCovered754 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160632583 x) (upper : packedSubset x 35184097223487)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan754 localIndex754 localIndexSound754
    localCoverage754 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows754 kept (equal rfl ▸ correct) noClique absent

private def localKeys755 : List Nat := []

private def localRows755 : List SemanticReceipt := []

private theorem alignedRows755 :
    localRows755.map SemanticReceipt.core = localKeys755.map (fun c => c % 2^36) := by rfl

private def localPlan755 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch5[47]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide),
  batch7[34]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch7[61]'(by decide), batch8[50]'(by decide), batch9[13]'(by decide),
  batch9[44]'(by decide), batch9[47]'(by decide), batch10[25]'(by decide), batch10[42]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide),
  batch11[10]'(by decide), batch12[15]'(by decide), batch12[39]'(by decide), batch13[19]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide),
  batch14[52]'(by decide), batch14[53]'(by decide), batch15[16]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide), batch20[9]'(by decide),
  batch24[50]'(by decide), batch26[33]'(by decide), batch28[0]'(by decide), batch28[6]'(by decide), batch29[15]'(by decide), batch29[32]'(by decide),
  batch30[29]'(by decide), batch30[42]'(by decide), batch31[36]'(by decide), batch36[36]'(by decide), batch41[34]'(by decide), batch41[50]'(by decide),
  batch42[36]'(by decide), batch47[52]'(by decide), batch47[53]'(by decide), batch48[56]'(by decide), batch48[60]'(by decide), batch48[61]'(by decide),
  batch53[49]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys755.contains
  exactCore := true

private def localIndex755 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4434160534295, 3, [0, 3, 8, 9], 29⟩, ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩,
  ⟨4433632084631, 3, [3, 4, 5, 8], 39⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178343, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434160534199, 3, [0, 3, 8, 9], 40⟩, ⟨4434160566935, 3, [3, 7, 8, 9], 29⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4437381792295, 3, [3, 5, 7, 8], 39⟩, ⟨4450803597879, 3, [1, 3, 7, 8], 27⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩,
  ⟨4451340403351, 3, [3, 5, 7, 8], 25⟩, ⟨4433078960943, 3, [3, 5, 7, 8], 37⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩, ⟨4433087349279, 3, [3, 5, 7, 8], 33⟩, ⟨4433624220303, 3, [3, 5, 7, 8], 35⟩, ⟨4434161091223, 3, [3, 5, 7, 8], 41⟩,
  ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound755 : checkSeedIndex localPlan755 localIndex755 = true :=
  index_of_summary_map localPlan755 (by decide +kernel)

private def localTags755 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 396826562207738190716617279087759770147284236332878069792, 395581409580517047076818429017830960046983475275845144621, 395964580234456332776291632481326920828563563152809394210,
  3448164658739854662753715032651046163324459491512877061, 395677192014060120870778710558852867627762996186045222955, 396341711871257686471666860762761784071009981592585240589, 389161440026256046526046741812396776305457436650508288,
  3448164658739854662753715032651046163324459491512877061, 392420628759186333755800348393257673632316664729412505618, 394042968559958853184129340222036320295581872909309837325, 484892720118599633048162085009541422770806100316262407,
  394042968559958853184129340222036320295581872909309837325, 6040189055757447084879536979367875676763342841410097152, 3065036388862362857052744223633632370145961114645823491, 393091139311662232554421946062352669861604919013082791969,
  393091121773642584562246264907499136381050041324859625519, 393953194451952414661060631896590684152815430709643710498, 3256601254607680139049144342970379946981235082668609574, 393186933527268815106664437712724851351267432609793376292,
  3065036388862362857052744223633632370134420636310573072, 392612205315740508083232281955535923425761583636381040673, 3160818821779622307883271846162057882137283567827423284, 397018116842393608194083105338710522928889298689072562210,
  3160818821779622307883271846162057882137265992823607298, 396251869071960663764903931825135368337077958803143786530, 335276937218
]

private theorem localCoverage755 :
    indexedCliqueCoverage localPlan755 localIndex755 4434160632455 35184097223615 localTags755 = true := by decide +kernel

theorem localCovered755 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160632455 x) (upper : packedSubset x 35184097223615)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan755 localIndex755 localIndexSound755
    localCoverage755 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows755 kept (equal rfl ▸ correct) noClique absent

private def localKeys756 : List Nat := []

private def localRows756 : List SemanticReceipt := []

private theorem alignedRows756 :
    localRows756.map SemanticReceipt.core = localKeys756.map (fun c => c % 2^36) := by rfl

private def localPlan756 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide),
  batch1[10]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[2]'(by decide),
  batch3[4]'(by decide), batch3[30]'(by decide), batch3[56]'(by decide), batch4[2]'(by decide), batch5[41]'(by decide), batch5[49]'(by decide),
  batch5[59]'(by decide), batch5[60]'(by decide), batch6[8]'(by decide), batch7[34]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide),
  batch8[48]'(by decide), batch8[50]'(by decide), batch9[10]'(by decide), batch9[43]'(by decide), batch9[44]'(by decide), batch9[46]'(by decide),
  batch10[0]'(by decide), batch10[42]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[39]'(by decide),
  batch12[41]'(by decide), batch13[18]'(by decide), batch13[19]'(by decide), batch14[50]'(by decide), batch14[51]'(by decide), batch14[52]'(by decide),
  batch14[53]'(by decide), batch14[54]'(by decide), batch14[56]'(by decide), batch14[57]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide),
  batch17[2]'(by decide), batch17[10]'(by decide), batch17[48]'(by decide), batch20[9]'(by decide), batch20[62]'(by decide), batch21[0]'(by decide),
  batch24[7]'(by decide), batch26[30]'(by decide), batch30[41]'(by decide), batch36[16]'(by decide), batch45[36]'(by decide), batch47[53]'(by decide),
  batch47[56]'(by decide), batch48[59]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys756.contains
  exactCore := true

private def localIndex756 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340127, 3, [3, 7, 8, 9], 27⟩,
  ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433623728727, 3, [3, 7, 8, 9], 27⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433086792335, 3, [2, 3, 8, 9], 29⟩, ⟨4433086792463, 3, [2, 3, 8, 9], 35⟩,
  ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597727, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597751, 3, [4, 6, 7, 8], 27⟩, ⟨4442213597839, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4441139921423, 3, [4, 6, 7, 8], 33⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩,
  ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450266661391, 3, [5, 6, 7, 8], 29⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433624253015, 3, [3, 5, 7, 8], 35⟩, ⟨4433657283159, 3, [3, 6, 7, 8], 35⟩, ⟨4433086825039, 3, [3, 7, 8, 9], 25⟩, ⟨4437373403751, 3, [3, 5, 7, 8], 41⟩, ⟨4433624253039, 3, [3, 5, 7, 8], 33⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434152735335, 3, [3, 5, 7, 8], 35⟩, ⟨4433087349327, 3, [3, 5, 7, 8], 37⟩
]

private theorem localIndexSound756 : checkSeedIndex localPlan756 localIndex756 = true :=
  index_of_summary_map localPlan756 (by decide +kernel)

private def localTags756 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 393186912975458163953554751812320846508095931961116196895, 393186912975458163932214089022489859719010164899946500143, 394815237808393643423007356244094674483292695449103896623,
  3256601254607680139049144342970379946981235082668609560, 393665857383489102763356938832658513403325652306429476900, 3448164658739854662753715032651046163324459491512881162, 393282675038965350399401608589462439264862650075547963404,
  3256601254607680139049144342970379946981235082668605444, 393761648585326971308824162479409256150474248255335563300, 3448164658739854662753715032651046163324459491512881165, 393570022337494120619151033785424012028674745151844323355,
  3448164658739854662753715032651046163324459491512877061, 393282675038943049654026538446991153134885267618654064651, 2969248110027757063383897408405694610333386579583893567, 396826563669128324321527544175738132976662699925940797472,
  396826563669128324321527218543066169002865259042043990073, 394623626175398760080671317000912929214724544126697865250, 3448164658739854662753715032651046163324459491512877061, 393282675038987651144600139291832137497400480455528026128,
  393468282732134144862244960086854954351724845738490986509, 389146825121387484383350681331757835670988897754419200, 3448164658739854662753715032651046163324459491512877061, 393570022337561022854746625654848619165045946166950367261,
  3256601254607680139049144342970379946981235082668605517, 393665854460485816531851971333906122735857792526444068900, 2394559359065967566777144038602337396336323916542578701, 394904997301697314248632504788358654405897478849404272666,
  394904997301695915666955910424808444881067358032157937673, 397975966016402721032448954298422868836970700527570456585, 3160818821779622307883271846162057882137265992822689818, 397497045083899334265813953599360592891613963092825997346,
  3256601254607680139049144342970379946981235082937372686, 393665855921965164687250297629745447571536883977988866084, 3160818821779622307883271846162057882137265992552943667, 398167488498243731544638641930413837111899013138717343778,
  3256601254607680139049144342970379946981235082936782850, 392516493034991049281227148439843276874327340058660241444, 304947597325
]

private theorem localCoverage756 :
    indexedCliqueCoverage localPlan756 localIndex756 4434160632391 35184097223679 localTags756 = true := by decide +kernel

theorem localCovered756 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160632391 x) (upper : packedSubset x 35184097223679)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan756 localIndex756 localIndexSound756
    localCoverage756 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows756 kept (equal rfl ▸ correct) noClique absent

private def localKeys757 : List Nat := []

private def localRows757 : List SemanticReceipt := []

private theorem alignedRows757 :
    localRows757.map SemanticReceipt.core = localKeys757.map (fun c => c % 2^36) := by rfl

private def localPlan757 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch8[48]'(by decide), batch8[60]'(by decide), batch9[10]'(by decide), batch9[13]'(by decide), batch9[26]'(by decide),
  batch9[43]'(by decide), batch10[0]'(by decide), batch10[14]'(by decide), batch10[25]'(by decide), batch10[42]'(by decide), batch12[4]'(by decide),
  batch12[15]'(by decide), batch15[16]'(by decide), batch17[1]'(by decide), batch17[13]'(by decide), batch20[54]'(by decide), batch28[0]'(by decide),
  batch28[6]'(by decide), batch28[20]'(by decide), batch28[24]'(by decide), batch28[25]'(by decide), batch29[5]'(by decide), batch29[25]'(by decide),
  batch29[34]'(by decide), batch30[49]'(by decide), batch30[50]'(by decide), batch30[61]'(by decide), batch31[36]'(by decide), batch31[40]'(by decide),
  batch31[52]'(by decide), batch32[52]'(by decide), batch36[16]'(by decide), batch36[18]'(by decide), batch37[60]'(by decide), batch41[50]'(by decide),
  batch42[4]'(by decide), batch44[7]'(by decide), batch44[9]'(by decide), batch47[53]'(by decide), batch47[56]'(by decide), batch53[49]'(by decide),
  batch53[54]'(by decide), batch54[62]'(by decide), batch54[63]'(by decide), batch55[5]'(by decide), batch55[47]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys757.contains
  exactCore := true

private def localIndex757 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152182311, 3, [3, 7, 8, 9], 21⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433086792295, 3, [0, 3, 8, 9], 26⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩, ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152178343, 3, [3, 7, 8, 9], 23⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4434152190487, 3, [3, 4, 7, 8], 51⟩, ⟨4433078448679, 3, [3, 4, 7, 8], 39⟩, ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4434152473127, 3, [5, 7, 8, 9], 25⟩,
  ⟨4433078964775, 3, [3, 5, 7, 8], 33⟩, ⟨4434160570895, 3, [3, 6, 7, 8], 35⟩, ⟨4434160570903, 3, [3, 6, 7, 8], 31⟩, ⟨4434160603663, 3, [3, 6, 7, 8], 39⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩,
  ⟨4433095217671, 3, [3, 4, 6, 8], 39⟩, ⟨4433112252967, 3, [3, 5, 7, 8], 51⟩, ⟨4437373403751, 3, [3, 5, 7, 8], 41⟩, ⟨4437373407783, 3, [3, 5, 7, 8], 43⟩, ⟨4442205536807, 3, [0, 7, 8], 30⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩,
  ⟨4450258309671, 3, [0, 3, 7, 8], 31⟩, ⟨4709030052519, 3, [3, 7, 8, 9], 24⟩, ⟨4707956343591, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩, ⟨4434152735335, 3, [3, 5, 7, 8], 35⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩,
  ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4434160571031, 3, [3, 4, 5, 8], 39⟩, ⟨4434160571159, 3, [3, 4, 5, 8], 39⟩, ⟨4434160570967, 3, [3, 4, 5, 8], 39⟩, ⟨4709030122023, 3, [3, 7, 8, 9], 22⟩
]

private theorem localIndexSound757 : checkSeedIndex localPlan757 localIndex757 = true :=
  index_of_summary_map localPlan757 (by decide +kernel)

private def localTags757 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 392324904786312266774760240864806174698069664405557018650, 3065036388863751570597814576480792204359216979249336356, 395485638839279760044482233268081528417705363828098859041,
  3256601254607680139049144342970379948135863102604972044, 394336280337814109242140698775567151571939755985389158436, 2298771080231360433309107260376443335294770987991367685, 383128271127733458466139796722065315400200939663921178,
  3256601254607680139049144342970379946981235082671292421, 3448164750151992160389802359129468406075703890578571300, 3448164658739854662753715037584747770831438007341420557, 395102507646822718305696160596409566358804522821738303497,
  383128269899811628083542720961867496511539634675912728, 3256601254607680139049144342970379946981235082671292421, 395485668069312508023670065025556215113265503971448258596, 3262561348916330358392791001869197274181217316361605132,
  396443451475814836762591646265375382103751257258386325540, 1819864762097640316148803026286216837382221813065121796, 395868767018503335967474671544972215643045921723950628888, 2496306271242816405120977515515264636327862486509293609,
  392324857926691629514309499730673470921970959848526839839, 484930627861917011835787315035217494926521366457946127, 2298771080231360412176133651123203738438082632663044123, 3448164749661375765840073577995473632108346105591889945,
  3448164658739854662753715037584747752384412364165877766, 392995326278109820039967343593135730444594126347313352710, 478910702594063286641204498135915945407770075882262552, 3448164658739854662753715032651046163324459491512877102,
  2496306271220515319531041737397571593744163775904223238, 392324856465189992183401389230126476600600565808740958239, 484930627861917352128538750463796637731841274319736846, 2394559359065967566777144038602337396336323916542578715,
  392893596904310823892672333588736353062827974571801378842, 392893596904309436540360579951673663690179663354550685696, 396060312975314377872940509526173305797295165957861150720, 5625290284005166025911250784259
]

private theorem localCoverage757 :
    indexedCliqueCoverage localPlan757 localIndex757 4434160636423 35184097227775 localTags757 = true := by decide +kernel

theorem localCovered757 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160636423 x) (upper : packedSubset x 35184097227775)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan757 localIndex757 localIndexSound757
    localCoverage757 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows757 kept (equal rfl ▸ correct) noClique absent

private def localKeys758 : List Nat := []

private def localRows758 : List SemanticReceipt := []

private theorem alignedRows758 :
    localRows758.map SemanticReceipt.core = localKeys758.map (fun c => c % 2^36) := by rfl

private def localPlan758 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch5[47]'(by decide),
  batch5[60]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch7[57]'(by decide), batch7[59]'(by decide), batch7[61]'(by decide),
  batch8[50]'(by decide), batch9[12]'(by decide), batch9[26]'(by decide), batch9[47]'(by decide), batch10[2]'(by decide), batch10[42]'(by decide),
  batch10[53]'(by decide), batch10[55]'(by decide), batch11[10]'(by decide), batch12[15]'(by decide), batch13[16]'(by decide), batch13[19]'(by decide),
  batch14[53]'(by decide), batch14[54]'(by decide), batch14[57]'(by decide), batch17[3]'(by decide), batch19[37]'(by decide), batch19[39]'(by decide),
  batch20[9]'(by decide), batch20[12]'(by decide), batch20[54]'(by decide), batch21[8]'(by decide), batch23[25]'(by decide), batch23[36]'(by decide),
  batch23[60]'(by decide), batch23[63]'(by decide), batch24[51]'(by decide), batch25[35]'(by decide), batch26[26]'(by decide), batch26[30]'(by decide),
  batch26[33]'(by decide), batch28[0]'(by decide), batch28[17]'(by decide), batch28[20]'(by decide), batch28[25]'(by decide), batch29[27]'(by decide),
  batch29[32]'(by decide), batch30[48]'(by decide), batch30[50]'(by decide), batch30[58]'(by decide), batch35[49]'(by decide), batch36[18]'(by decide),
  batch40[51]'(by decide), batch42[4]'(by decide), batch42[44]'(by decide), batch44[18]'(by decide), batch47[30]'(by decide), batch47[31]'(by decide),
  batch47[42]'(by decide), batch47[50]'(by decide), batch48[24]'(by decide), batch48[25]'(by decide), batch48[26]'(by decide), batch49[46]'(by decide),
  batch52[26]'(by decide), batch54[21]'(by decide), batch54[22]'(by decide), batch54[63]'(by decide), batch56[28]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys758.contains
  exactCore := true

private def localIndex758 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433623925399, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434160534295, 3, [0, 3, 8, 9], 29⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615317527, 3, [3, 4, 7, 8], 39⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩, ⟨4433615833623, 3, [3, 5, 7, 8], 33⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623763471, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433624189527, 3, [3, 5, 7, 8], 39⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩, ⟨4433648896567, 3, [3, 6, 7, 8], 39⟩, ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩, ⟨4433657283159, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152180263, 3, [3, 7, 8, 9], 36⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4433078448679, 3, [3, 4, 7, 8], 39⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4434160568855, 3, [3, 6, 7, 8], 25⟩, ⟨4434160570903, 3, [3, 6, 7, 8], 31⟩, ⟨4434160601615, 3, [3, 6, 7, 8], 39⟩, ⟨4437910309415, 3, [3, 5, 6, 7], 27⟩, ⟨4437373407783, 3, [3, 5, 7, 8], 43⟩,
  ⟨4450795178519, 3, [0, 3, 7, 8], 31⟩, ⟨4450258309671, 3, [0, 3, 7, 8], 31⟩, ⟨4450266694183, 3, [0, 3, 7, 8], 27⟩, ⟨4433615309495, 3, [3, 4, 5, 8], 39⟩, ⟨4434152180327, 3, [3, 4, 5, 8], 35⟩, ⟨4434152180519, 3, [3, 4, 5, 8], 35⟩,
  ⟨4434152180391, 3, [3, 4, 5, 8], 35⟩, ⟨4433615571495, 3, [3, 4, 7, 8], 41⟩, ⟨4434160568887, 3, [3, 6, 7, 8], 31⟩, ⟨4434160568919, 3, [3, 6, 7, 8], 27⟩, ⟨4434152188455, 3, [3, 4, 7, 8], 51⟩, ⟨4433111992871, 3, [3, 6, 7, 8], 39⟩,
  ⟨4442205243943, 3, [3, 4, 7, 8], 41⟩, ⟨4433623702103, 3, [3, 4, 5, 8], 39⟩, ⟨4433623702167, 3, [3, 4, 5, 8], 39⟩, ⟨4434160571159, 3, [3, 4, 5, 8], 39⟩, ⟨4434152180535, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound758 : checkSeedIndex localPlan758 localIndex758 = true :=
  index_of_summary_map localPlan758 (by decide +kernel)

private def localTags758 : Array Nat :=
  #[
  2298771080231360412176133651123203738438082632658321420, 397305551831890345969999564740121673719139437671844806681, 2298771080231360411963578677959267873532437173843857429, 395964583156589870208583160859745027595220410971935342617,
  395294107588941842367291520291607280613879602392821141537, 1245160027121333304840327295442970667157704272708304900, 394719408607957814811334766538210435283786393460329873426, 484965703901222141103770297563250910800170157931237399,
  1819864762097626386124986855172526686277238320063778867, 394240497904874557213095816122417809291208897633124417560, 6040262039562363511177154574902442675339341832863223819, 2298771080231360411963577014165361036138406475676778499,
  394527842280355432565112164597708254945434853154731196441, 397203695398166946851268557297392031610656160236937285651, 1819864762097626386114602261455457031020177327401664590, 395485625686657053895471704596786314011657412589240516632,
  4405931987586821124263503415898859528411287224498393091, 3065036388862362857052744223633632370134438404857397261, 395102510569625287621797961655887189043568381390124679201, 397874173797853516133588796266133107147533410212839030788,
  398353107884094651434560487280159466348687415020628545579, 395575417424006088857628287726936996576272562056024494104, 1819864762097640316148803026286215821652746758928138315, 398646469352403461706044425010030032235520605550158610456,
  1819864762097626386052620411131746467958408960286199861, 397107943564949608044902797334081400744558296750865121304, 383128271127742305807681801054340936931460046867796007, 766339937517288337313804512652389371590387188410220549,
  397203695398166946851325675018975367372201535474988482563, 398742237171462581912605441343025830686374323901144891455, 397874181104625792148134112855444246478850395177366978564, 478910702594044550103317092711628714505064477126103044,
  149074840969008183936006600725461601748623400173614
]

private theorem localCoverage758 :
    indexedCliqueCoverage localPlan758 localIndex758 4434160634375 35184097229823 localTags758 = true := by decide +kernel

theorem localCovered758 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160634375 x) (upper : packedSubset x 35184097229823)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan758 localIndex758 localIndexSound758
    localCoverage758 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows758 kept (equal rfl ▸ correct) noClique absent

private def localKeys759 : List Nat := []

private def localRows759 : List SemanticReceipt := []

private theorem alignedRows759 :
    localRows759.map SemanticReceipt.core = localKeys759.map (fun c => c % 2^36) := by rfl

private def localPlan759 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[60]'(by decide), batch1[53]'(by decide), batch3[30]'(by decide), batch3[33]'(by decide), batch4[28]'(by decide), batch5[49]'(by decide),
  batch6[8]'(by decide), batch6[12]'(by decide), batch7[34]'(by decide), batch9[10]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide),
  batch10[42]'(by decide), batch12[15]'(by decide), batch19[29]'(by decide), batch19[30]'(by decide), batch19[32]'(by decide), batch19[33]'(by decide),
  batch20[46]'(by decide), batch23[18]'(by decide), batch28[0]'(by decide), batch28[9]'(by decide), batch28[16]'(by decide), batch28[20]'(by decide),
  batch28[22]'(by decide), batch29[0]'(by decide), batch30[44]'(by decide), batch30[45]'(by decide), batch30[61]'(by decide), batch32[41]'(by decide),
  batch35[48]'(by decide), batch36[18]'(by decide), batch37[28]'(by decide), batch42[2]'(by decide), batch47[26]'(by decide), batch47[27]'(by decide),
  batch48[21]'(by decide), batch48[22]'(by decide), batch48[23]'(by decide), batch55[4]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys759.contains
  exactCore := true

private def localIndex759 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩, ⟨4433623990799, 3, [4, 5, 7, 8], 41⟩,
  ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433657283087, 3, [3, 6, 7, 8], 35⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615603239, 3, [3, 4, 7, 8], 41⟩, ⟨4433623729695, 3, [3, 6, 7, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433078437479, 3, [3, 4, 5, 8], 35⟩, ⟨4433078441511, 3, [3, 7, 8, 9], 27⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩,
  ⟨4434152187431, 3, [3, 4, 6, 7], 43⟩, ⟨4433078470183, 3, [3, 4, 8, 9], 27⟩, ⟨4434160567823, 3, [3, 6, 7, 8], 29⟩, ⟨4434160567831, 3, [3, 6, 7, 8], 39⟩, ⟨4434160603663, 3, [3, 6, 7, 8], 39⟩, ⟨4433111991847, 3, [3, 6, 7, 8], 39⟩,
  ⟨4436836566567, 3, [3, 5, 8], 27⟩, ⟨4437373407783, 3, [3, 5, 7, 8], 43⟩, ⟨4442205275687, 3, [3, 4, 7, 8], 41⟩, ⟨4450258306599, 3, [4, 5, 7, 8], 31⟩, ⟨4433078437679, 3, [3, 4, 5, 8], 39⟩, ⟨4434152179367, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433086826031, 3, [3, 6, 7, 8], 35⟩, ⟨4434160567951, 3, [3, 6, 7, 8], 35⟩, ⟨4433086826255, 3, [3, 6, 7, 8], 35⟩, ⟨4433078503207, 3, [3, 4, 5, 8], 35⟩
]

private theorem localIndexSound759 : checkSeedIndex localPlan759 localIndex759 = true :=
  index_of_summary_map localPlan759 (by decide +kernel)

private def localTags759 : Array Nat :=
  #[
  1819864762097640316148803026286215821652746758924271627, 395389884175027420136803765598438499657986811281406492696, 1245159934552327338316274506623999702042181532730069022, 484943872698191647147510295611924704905513985293615122,
  395581453333887792624942468771980241055856269966366937107, 478910794474517752087011921706386524500463330409512965, 394240515351303648113235610421679224239812356913008545829, 766258002685263112104055798051089509803294333755199515,
  2298771080231360411963249405674754632312467541851373571, 393659799459113145154907951615613171858514905391227863065, 1245159934552327338311082442500535272103970405271928895, 1245219856140357006088092653017531306800987906085359654,
  574789596114913627970141286730076807526304084531613717, 2490341791983227017628437837943083635804101224975302663, 393474235519581337204982347832565081631097242100659388447, 287435080461480184192663283473984205892806257590865949,
  6040226963523059743012676128028460544294199022007418884, 484932089363548898236414125370009766867698450952290312, 394910960319186254676345827314980334665347271217448423440, 1245219856140357006088092652932832123311858761160458244,
  383128269899824537733085697600919462266988715748888597, 9673987806306997817383854460514655911933279703546068997, 147
]

private theorem localCoverage759 :
    indexedCliqueCoverage localPlan759 localIndex759 4434160633351 35184097230847 localTags759 = true := by decide +kernel

theorem localCovered759 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160633351 x) (upper : packedSubset x 35184097230847)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan759 localIndex759 localIndexSound759
    localCoverage759 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows759 kept (equal rfl ▸ correct) noClique absent

private def localKeys760 : List Nat := []

private def localRows760 : List SemanticReceipt := []

private theorem alignedRows760 :
    localRows760.map SemanticReceipt.core = localKeys760.map (fun c => c % 2^36) := by rfl

private def localPlan760 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group10_sharedEarTable
  accepted := localKeys760.contains
  exactCore := true

private def localIndex760 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound760 : checkSeedIndex localPlan760 localIndex760 = true :=
  index_of_summary_map localPlan760 (by decide +kernel)

private def localTags760 : Array Nat :=
  #[
  119
]

private theorem localCoverage760 :
    indexedCliqueCoverage localPlan760 localIndex760 4434160763399 35184097361919 localTags760 = true := by decide +kernel

theorem localCovered760 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434160763399 x) (upper : packedSubset x 35184097361919)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan760 localIndex760 localIndexSound760
    localCoverage760 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows760 kept (equal rfl ▸ correct) noClique absent

private def localKeys761 : List Nat := []

private def localRows761 : List SemanticReceipt := []

private theorem alignedRows761 :
    localRows761.map SemanticReceipt.core = localKeys761.map (fun c => c % 2^36) := by rfl

private def localPlan761 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group10_sharedEarTable
  accepted := localKeys761.contains
  exactCore := true

private def localIndex761 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound761 : checkSeedIndex localPlan761 localIndex761 = true :=
  index_of_summary_map localPlan761 (by decide +kernel)

private def localTags761 : Array Nat :=
  #[
  1881198624791
]

private theorem localCoverage761 :
    indexedCliqueCoverage localPlan761 localIndex761 4434156339719 35184101556223 localTags761 = true := by decide +kernel

theorem localCovered761 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434156339719 x) (upper : packedSubset x 35184101556223)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan761 localIndex761 localIndexSound761
    localCoverage761 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows761 kept (equal rfl ▸ correct) noClique absent

private def localKeys762 : List Nat := [4434154242599, 4434154242615, 4434171019815, 4434171019831]

private def localRows762 : List SemanticReceipt := [(ofCompact SevenBitmap.row550 SevenBitmap.bank550 SevenBitmap.checked550), (ofCompact SevenBitmap.row552 SevenBitmap.bank552 SevenBitmap.checked552), (ofCompact SevenBitmap.row699 SevenBitmap.bank699 SevenBitmap.checked699), (ofCompact SevenBitmap.row701 SevenBitmap.bank701 SevenBitmap.checked701)]

private theorem alignedRows762 :
    localRows762.map SemanticReceipt.core = localKeys762.map (fun c => c % 2^36) := by rfl

private def localPlan762 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[62]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide),
  batch1[53]'(by decide), batch1[55]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[10]'(by decide), batch2[22]'(by decide),
  batch2[27]'(by decide), batch5[32]'(by decide), batch7[32]'(by decide), batch8[25]'(by decide), batch9[38]'(by decide), batch9[39]'(by decide),
  batch9[40]'(by decide), batch10[11]'(by decide), batch10[28]'(by decide), batch10[31]'(by decide), batch10[46]'(by decide), batch10[49]'(by decide),
  batch11[31]'(by decide), batch12[22]'(by decide), batch12[23]'(by decide), batch13[9]'(by decide), batch13[61]'(by decide), batch14[49]'(by decide),
  batch15[21]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide), batch17[9]'(by decide), batch18[21]'(by decide), batch18[22]'(by decide),
  batch19[10]'(by decide), batch22[56]'(by decide), batch22[57]'(by decide), batch22[62]'(by decide), batch26[54]'(by decide), batch30[28]'(by decide),
  batch32[11]'(by decide), batch33[6]'(by decide), batch33[35]'(by decide), batch33[57]'(by decide), batch53[51]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys762.contains
  exactCore := true

private def localIndex762 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩,
  ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433650926103, 3, [0, 3, 8, 9], 27⟩, ⟨4433684480535, 3, [0, 3, 8, 9], 27⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433080762919, 3, [4, 7, 8, 9], 21⟩,
  ⟨4433081025063, 3, [5, 7, 8, 9], 19⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4434185962023, 3, [1, 5, 8, 9], 27⟩, ⟨4433114055207, 3, [0, 3, 8, 9], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4433147609639, 3, [0, 3, 8, 9], 27⟩,
  ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435226411559, 3, [0, 3, 4, 5], 26⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4707956834855, 3, [3, 5, 7, 9], 21⟩, ⟨4707958407719, 2, [3, 4, 7, 8, 9], 19⟩,
  ⟨22025281225255, 2, [1, 4, 7, 8, 9], 14⟩, ⟨4433617633815, 3, [4, 5, 8, 9], 23⟩, ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4433618158103, 3, [5, 6, 7, 8], 37⟩, ⟨4433667703319, 3, [0, 3, 6, 8], 31⟩, ⟨4433081287207, 3, [5, 6, 7, 8], 37⟩,
  ⟨4433097802279, 3, [5, 6, 7, 8], 39⟩, ⟨4433114579495, 3, [3, 5, 6, 8], 29⟩, ⟨4433130832423, 3, [0, 3, 6, 8], 31⟩, ⟨4433148133927, 3, [5, 6, 7, 8], 29⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound762 : checkSeedIndex localPlan762 localIndex762 = true :=
  index_of_summary_map localPlan762 (by decide +kernel)

private def localTags762 : Array Nat :=
  #[
  3160818821779622307883271846162057882137266168646664196, 104786023874092023291207476541734120388142514007282286626, 3065036480207610028960505181379330687803642550239822919, 3065036388863757015198761902772813165105183946220634145,
  3160818821781016125741729911362218796727053654866133025, 3065036388862362878331101986484029167706555403534073890, 395767042120173999644570287693709562175240863763832897569, 2975234512146415210406024230490640624143949667930408006,
  2304794020002458279872230608781807578470542806901391392, 393091142325607947475645238118373723651378446372810915865, 2490341791983227039021027795455734479286865535105568774, 394432064232076900467316292978208547506569271884707266591,
  394815191040363550259731850942752368566874946061931053082, 2490341791983227017628437837941874711140803555791933462, 4214425582865943753947872057650424778259874019039772703, 394910973473191595160167778864240515885360086540912164911,
  394623627636209074990823557016160190765626808915250319384, 394623627636209065803199650071593514740248070663964655642, 2400545761296130800807158435520374357868944308201062431, 4118641688536249953008549040915959535464155373025296410,
  395102498877545276530482055440679307518840323755165548588, 394910973472567174294650138040664674302483723900570570779, 3160818821779622307883271846162133883882808136805388312, 3065036388863749188683553216836528916248171727825403938,
  396060330513177925051030623284736381447146020952648843297, 4109
]

private theorem localCoverage762 :
    indexedCliqueCoverage localPlan762 localIndex762 4434154242567 35184090833463 localTags762 = true := by decide +kernel

theorem localCovered762 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154242567 x) (upper : packedSubset x 35184090833463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan762 localIndex762 localIndexSound762
    localCoverage762 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows762 kept (equal rfl ▸ correct) noClique absent

private def localKeys763 : List Nat := [4434154242575, 4434154504719, 4434154766863, 4434171019791, 4434221351439, 4436301726223, 4442744177167, 4451334111759, 4502873719311]

private def localRows763 : List SemanticReceipt := [(ofOriginal (liftPart31_1[0]'(by decide))), (ofCompact SevenBitmap.row578 SevenBitmap.bank578 SevenBitmap.checked578), (ofCompact SevenBitmap.row580 SevenBitmap.bank580 SevenBitmap.checked580), (ofCompact SevenBitmap.row698 SevenBitmap.bank698 SevenBitmap.checked698), (ofCompact SevenBitmap.row749 SevenBitmap.bank749 SevenBitmap.checked749), (ofCompact SevenBitmap.row809 SevenBitmap.bank809 SevenBitmap.checked809), (ofCompact SevenBitmap.row1096 SevenBitmap.bank1096 SevenBitmap.checked1096), (ofCompact SevenBitmap.row1219 SevenBitmap.bank1219 SevenBitmap.checked1219), (ofOriginal (liftPart31_1[0]'(by decide)))]

private theorem alignedRows763 :
    localRows763.map SemanticReceipt.core = localKeys763.map (fun c => c % 2^36) := by rfl

private def localPlan763 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch8[7]'(by decide), batch9[28]'(by decide), batch9[37]'(by decide),
  batch10[10]'(by decide), batch10[30]'(by decide), batch12[21]'(by decide), batch12[28]'(by decide), batch12[37]'(by decide), batch13[60]'(by decide),
  batch14[41]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide), batch17[52]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide),
  batch17[60]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch18[1]'(by decide), batch18[3]'(by decide), batch18[14]'(by decide),
  batch18[37]'(by decide), batch19[3]'(by decide), batch19[5]'(by decide), batch19[7]'(by decide), batch19[9]'(by decide), batch19[13]'(by decide),
  batch30[14]'(by decide), batch30[27]'(by decide), batch32[8]'(by decide), batch32[10]'(by decide), batch32[40]'(by decide), batch33[54]'(by decide),
  batch33[56]'(by decide), batch34[17]'(by decide), batch35[2]'(by decide), batch35[4]'(by decide), batch35[16]'(by decide), batch35[26]'(by decide),
  batch35[33]'(by decide), batch36[34]'(by decide), batch36[35]'(by decide), batch36[43]'(by decide), batch36[56]'(by decide), batch36[58]'(by decide),
  batch36[63]'(by decide), batch37[9]'(by decide), batch39[16]'(by decide), batch39[20]'(by decide), batch39[35]'(by decide), batch39[42]'(by decide),
  batch39[51]'(by decide), batch40[2]'(by decide), batch40[6]'(by decide), batch40[21]'(by decide), batch42[31]'(by decide), batch42[33]'(by decide),
  batch42[34]'(by decide), batch43[0]'(by decide), batch43[10]'(by decide), batch43[23]'(by decide), batch43[25]'(by decide), batch43[54]'(by decide),
  batch43[63]'(by decide), batch44[17]'(by decide), batch51[23]'(by decide), batch51[33]'(by decide), batch51[35]'(by decide), batch51[46]'(by decide),
  batch52[34]'(by decide), batch52[36]'(by decide), batch53[53]'(by decide), batch55[44]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys763.contains
  exactCore := true

private def localIndex763 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4434152677903, 3, [2, 3, 4, 5], 35⟩, ⟨4434154250767, 3, [2, 3, 4, 8], 21⟩,
  ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4433650926095, 3, [1, 3, 8, 9], 19⟩, ⟨4435763282447, 3, [1, 3, 4, 5], 26⟩, ⟨4436333183503, 3, [2, 5, 6], 24⟩, ⟨4437910249999, 3, [1, 7], 25⟩, ⟨4438449209871, 3, [3, 7, 8, 9], 21⟩,
  ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4502334759439, 3, [3, 4, 7, 8], 23⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩,
  ⟨4502335013391, 3, [5, 7, 8, 9], 21⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4519514620431, 2, [1, 3, 7, 8, 9], 20⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩,
  ⟨5533128999439, 3, [1, 3, 8, 9], 31⟩, ⟨22025801581071, 3, [1, 7, 8, 9], 15⟩, ⟨22025801843215, 3, [1, 7, 8, 9], 15⟩, ⟨22025803416079, 3, [1, 4, 9], 14⟩, ⟨22025818096143, 2, [2, 4, 7, 8, 9], 14⟩, ⟨22027948802575, 3, [1, 4, 9], 21⟩,
  ⟨4433617641999, 3, [1, 4, 5, 8], 41⟩, ⟨4434155029007, 3, [2, 3, 5, 8], 31⟩, ⟨4434171027983, 3, [2, 3, 4, 8], 31⟩, ⟨4433634673167, 3, [3, 4, 5, 8], 31⟩, ⟨4434185708047, 3, [4, 5, 6, 8], 31⟩, ⟨4433684488719, 2, [1, 3, 4, 8, 9], 22⟩,
  ⟨4433685004815, 3, [3, 5, 6, 8], 25⟩, ⟨4433701257743, 3, [3, 4, 8, 9], 19⟩, ⟨4435764863495, 3, [1, 3, 4, 8], 26⟩, ⟨4436301988359, 3, [2, 4, 5], 28⟩, ⟨4435781632527, 3, [1, 3, 4, 8], 26⟩, ⟨4435813089807, 3, [1, 6, 7, 8], 31⟩,
  ⟨4436366737935, 3, [2, 3, 4, 9], 26⟩, ⟨4437912601103, 2, [2, 3, 5, 7, 8], 25⟩, ⟨4437912863247, 3, [3, 7, 8, 9], 27⟩, ⟨4437929116175, 3, [3, 6, 7, 8], 31⟩, ⟨4437944320527, 3, [3, 5, 6, 7], 27⟩, ⟨4437945893391, 3, [1, 3, 5, 8], 39⟩,
  ⟨4437977874959, 3, [5, 6, 7, 8], 27⟩, ⟨4440059822607, 3, [1, 3, 7], 26⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4442744185359, 3, [2, 3, 4, 8], 29⟩, ⟨4442224083471, 2, [1, 3, 4, 6, 8], 24⟩, ⟨4442777731599, 3, [2, 3, 8, 9], 27⟩,
  ⟨4442811286031, 3, [2, 3, 8, 9], 17⟩, ⟨4444891660815, 3, [2, 4, 7], 23⟩, ⟨4444419801615, 3, [1, 4, 6, 7], 30⟩, ⟨4446502273551, 3, [3, 4, 7], 30⟩, ⟨4450797249039, 2, [2, 3, 4, 7, 8], 23⟩, ⟨4450797502991, 3, [2, 5, 7, 8], 25⟩,
  ⟨4450797765135, 3, [1, 3, 7, 8], 19⟩, ⟨4450864349711, 2, [2, 3, 6, 7, 8], 23⟩, ⟨4452944724495, 3, [1, 3, 7], 26⟩, ⟨4455090635279, 3, [1, 3, 5, 7], 35⟩, ⟨4455092208143, 3, [2, 3, 7, 8], 29⟩, ⟨4459387175439, 3, [1, 3, 7, 8], 28⟩,
  ⟨4504482234895, 3, [1, 4, 7], 25⟩, ⟨22025803416079, 3, [1, 3, 8, 9], 17⟩, ⟨4436300153359, 3, [2, 3, 4, 5], 30⟩, ⟨4436301734407, 3, [2, 3, 4, 8], 28⟩, ⟨4435863421455, 3, [1, 5, 6, 8], 30⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩,
  ⟨4442844840463, 3, [2, 3, 6, 8], 27⟩, ⟨4444925215247, 3, [2, 4, 7], 28⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound763 : checkSeedIndex localPlan763 localIndex763 = true :=
  index_of_summary_map localPlan763 (by decide +kernel)

private def localTags763 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516441815641985219090996925280289827726011215276081190, 105652495580806571718905385946397626804307808798707290113, 4118641688536249953008549040916034891557628245500757072,
  394527839266231313022037831707739980661477241953989885996, 105652495580806571718905385946397626804307808798441209890, 394240480275777265227889088482721141196854967713480049744, 4118641688536249953008549040915959535464155373295439936,
  3262630040965131052477904944654813744813187107751133228, 3831295851576018959288342646390428755272139796486426679, 394144683318519845714302293881378487279592663656782561321, 399412671749539521900880610315812505355594413260650188861,
  398167511881801615550790939672596821621401296053645348865, 2969248201908231988426763388895787193325496390725406777, 3262559887793802654409831025053550860546967566811201568, 3065036480675940990721604655220684622417705689641451556,
  393665803307504788986193874800855921150158769615532064801, 3639730985919905678927973802494165374348989939682578504, 392420628758560893728949712571274283532653894203351760935, 3543948553069548463693038371266922491307464004899901440,
  396150144174233461854234861338675614989415950386844860454, 399412646880259994397982338804120213733122141404769423405, 3448164658739854662754040744603157053073930454879440897, 397305474371433838029281127458145342882583566113713815589,
  3639730985919905678927973802494165374348972149927645229, 392420628758560893728949712412817958504125219016263860263, 393474239903394915547996167417869913041933300027423199232, 396922384009744300022085763929026912111370400514976120865,
  399412646880259994397982338804120213733122141404769423428, 2394559359067366469015763919297348490075007376102002689, 4118641688536249953008549040915959535464155373025296410, 394527833420224763698426158893000649796345163149871087660,
  3543948553069548463693038366298236597924427955407294523, 392612244777154460392997970607501371347332608051863027750, 3448164658739854662753715032651046163324459491782496262, 395671245072128860096135083943349866352476783773939077125,
  1404026334659970940842510661294106143756303
]

private theorem localCoverage763 :
    indexedCliqueCoverage localPlan763 localIndex763 4434154242575 35184090833423 localTags763 = true := by decide +kernel

theorem localCovered763 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154242575 x) (upper : packedSubset x 35184090833423)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan763 localIndex763 localIndexSound763
    localCoverage763 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows763 kept (equal rfl ▸ correct) noClique absent

private def localKeys764 : List Nat := [4434154242607, 4434171019823]

private def localRows764 : List SemanticReceipt := [(ofCompact SevenBitmap.row551 SevenBitmap.bank551 SevenBitmap.checked551), (ofCompact SevenBitmap.row700 SevenBitmap.bank700 SevenBitmap.checked700)]

private theorem alignedRows764 :
    localRows764.map SemanticReceipt.core = localKeys764.map (fun c => c % 2^36) := by rfl

private def localPlan764 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[22]'(by decide), batch8[7]'(by decide),
  batch9[38]'(by decide), batch10[10]'(by decide), batch10[28]'(by decide), batch10[31]'(by decide), batch10[49]'(by decide), batch12[23]'(by decide),
  batch13[61]'(by decide), batch15[22]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide), batch17[9]'(by decide), batch18[52]'(by decide),
  batch30[12]'(by decide), batch30[18]'(by decide), batch30[27]'(by decide), batch32[10]'(by decide), batch33[35]'(by decide), batch53[53]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys764.contains
  exactCore := true

private def localIndex764 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4434185962023, 3, [1, 5, 8, 9], 27⟩, ⟨4433114055207, 3, [0, 3, 8, 9], 27⟩, ⟨4433147609639, 3, [0, 3, 8, 9], 27⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩,
  ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩,
  ⟨4433080762919, 3, [4, 5, 8, 9], 23⟩, ⟨4433081025071, 3, [5, 6, 7, 8], 29⟩, ⟨4434155029007, 3, [2, 3, 5, 8], 31⟩, ⟨4433634673167, 3, [3, 4, 5, 8], 31⟩, ⟨4433130832423, 3, [0, 3, 6, 8], 31⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound764 : checkSeedIndex localPlan764 localIndex764 = true :=
  index_of_summary_map localPlan764 (by decide +kernel)

private def localTags764 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392612193556913356654628106572195181549756484328469495846, 3448164658739854662754038367718386353674345363038867458, 3448164658739854662753715037585956696645423051082567690,
  393180939818221790701302770024197972968849529626293178377, 3448164658739854662753715032651121482531481198361776128, 392703595869290754806746587158778441285990092499411402789, 3256601254607680160239231316177094680208223262556164119,
  1825855548786709026727305853616098229406017979127824420, 393570020874699039364978519971344571363733324039076773912, 393761559433458096467912178815912877541900284913999613964, 324998898647873991903349855490061
]

private theorem localCoverage764 :
    indexedCliqueCoverage localPlan764 localIndex764 4434154242607 35184090833455 localTags764 = true := by decide +kernel

theorem localCovered764 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154242607 x) (upper : packedSubset x 35184090833455)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan764 localIndex764 localIndexSound764
    localCoverage764 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows764 kept (equal rfl ▸ correct) noClique absent

private def localKeys765 : List Nat := []

private def localRows765 : List SemanticReceipt := []

private theorem alignedRows765 :
    localRows765.map SemanticReceipt.core = localKeys765.map (fun c => c % 2^36) := by rfl

private def localPlan765 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group10_sharedEarTable
  accepted := localKeys765.contains
  exactCore := true

private def localIndex765 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound765 : checkSeedIndex localPlan765 localIndex765 = true :=
  index_of_summary_map localPlan765 (by decide +kernel)

private def localTags765 : Array Nat :=
  #[
  270585888773
]

private theorem localCoverage765 :
    indexedCliqueCoverage localPlan765 localIndex765 4434154242591 35184090833471 localTags765 = true := by decide +kernel

theorem localCovered765 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154242591 x) (upper : packedSubset x 35184090833471)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan765 localIndex765 localIndexSound765
    localCoverage765 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows765 kept (equal rfl ▸ correct) noClique absent

private def localKeys766 : List Nat := []

private def localRows766 : List SemanticReceipt := []

private theorem alignedRows766 :
    localRows766.map SemanticReceipt.core = localKeys766.map (fun c => c % 2^36) := by rfl

private def localPlan766 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide), batch5[29]'(by decide),
  batch5[32]'(by decide), batch6[34]'(by decide), batch8[49]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide),
  batch9[21]'(by decide), batch9[32]'(by decide), batch9[33]'(by decide), batch9[38]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide),
  batch10[37]'(by decide), batch10[49]'(by decide), batch11[31]'(by decide), batch12[5]'(by decide), batch12[23]'(by decide), batch13[9]'(by decide),
  batch13[61]'(by decide), batch14[41]'(by decide), batch14[49]'(by decide), batch15[21]'(by decide), batch15[22]'(by decide), batch16[42]'(by decide),
  batch16[52]'(by decide), batch17[2]'(by decide), batch17[9]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch17[57]'(by decide),
  batch18[22]'(by decide), batch22[57]'(by decide), batch22[59]'(by decide), batch26[23]'(by decide), batch27[31]'(by decide), batch30[18]'(by decide),
  batch30[20]'(by decide), batch31[63]'(by decide), batch32[2]'(by decide), batch33[1]'(by decide), batch33[2]'(by decide), batch33[6]'(by decide),
  batch33[57]'(by decide), batch36[47]'(by decide), batch40[12]'(by decide), batch48[6]'(by decide), batch49[49]'(by decide), batch50[22]'(by decide),
  batch50[53]'(by decide), batch50[61]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys766.contains
  exactCore := true

private def localIndex766 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩,
  ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4434152669967, 3, [3, 4, 5, 9], 25⟩, ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080501031, 3, [0, 3, 8, 9], 17⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩,
  ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4433147609639, 3, [0, 3, 8, 9], 27⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩,
  ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩,
  ⟨4707958407719, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4433617896215, 3, [5, 6, 7, 8], 25⟩, ⟨4433651450391, 3, [3, 5, 6, 8], 29⟩, ⟨4433685004823, 3, [5, 6, 7, 8], 29⟩, ⟨4433081025071, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433081025319, 3, [3, 5, 8, 9], 23⟩, ⟨4433095705383, 3, [3, 4, 5, 8], 31⟩, ⟨4433097278247, 3, [3, 5, 6, 8], 31⟩, ⟨4434187797271, 3, [3, 5, 6, 8], 35⟩, ⟨4433114055463, 3, [3, 5, 6, 8], 23⟩, ⟨4433114579495, 3, [3, 5, 6, 8], 29⟩,
  ⟨4433148133927, 3, [5, 6, 7, 8], 29⟩, ⟨4437943796495, 3, [1, 3, 5, 8], 27⟩, ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩, ⟨4433617895967, 3, [5, 6, 7, 8], 29⟩, ⟨4433114055471, 3, [3, 5, 6, 8], 35⟩, ⟨4433146037007, 3, [3, 5, 6, 8], 33⟩,
  ⟨4434252808975, 3, [3, 5, 6, 8], 31⟩, ⟨4433181164327, 3, [3, 5, 6, 8], 27⟩
]

private theorem localIndexSound766 : checkSeedIndex localPlan766 localIndex766 = true :=
  index_of_summary_map localPlan766 (by decide +kernel)

private def localTags766 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 392516459420453384885711393317208623303048383767611834401, 392420653513012120855811569879436118881011417360271151105, 395006758829311453391195955754800674683464154913015861280,
  3160818821779622307883271851144116817584598596246179864, 393378498393683156446059744516003130540452155694350860322, 3256601254607680139049144342970379946981235082668609551, 3448164658739854662754039080785147405880476758777856036,
  2969248110027757084641487409921623006027422634887614469, 1819864762099020522722968530778854979147633761263681568, 394815192501173854940461843606606997863232908489987260440, 394527845203403308717263139282775643538260884226584088599,
  478910794006193616924171860020159657679866928221196308, 393564063703438262915892356776051848675701016933627461645, 395677197768342310694405872534303621204215287203399405603, 395581416797038192640758151400824559790448510364770504735,
  2394559450344323732412612943286200922226599827746197534, 3256601345796821073720088031826728833924205543952416794, 3256601254607680139049471084860797822492936784231268388, 1251150721219099025596617630496123342357427961560039460,
  392420644744002296870394060657327047098083892165925339154, 396245914823213938359248545710552312455749918063379353631, 2969248110027757063383897408405693855170663100959428660, 394042961343483698845004810338347851725414953402746601504,
  92166082205531676995510519279796597168024941563924
]

private theorem localCoverage766 :
    indexedCliqueCoverage localPlan766 localIndex766 4434154242823 35184090833727 localTags766 = true := by decide +kernel

theorem localCovered766 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154242823 x) (upper : packedSubset x 35184090833727)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan766 localIndex766 localIndexSound766
    localCoverage766 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows766 kept (equal rfl ▸ correct) noClique absent

private def localKeys767 : List Nat := []

private def localRows767 : List SemanticReceipt := []

private theorem alignedRows767 :
    localRows767.map SemanticReceipt.core = localKeys767.map (fun c => c % 2^36) := by rfl

private def localPlan767 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch8[10]'(by decide), batch9[13]'(by decide), batch9[21]'(by decide),
  batch9[32]'(by decide), batch9[38]'(by decide), batch10[37]'(by decide), batch10[49]'(by decide), batch12[23]'(by decide), batch13[31]'(by decide),
  batch13[45]'(by decide), batch13[61]'(by decide), batch14[41]'(by decide), batch15[21]'(by decide), batch15[22]'(by decide), batch17[9]'(by decide),
  batch29[57]'(by decide), batch30[18]'(by decide), batch31[36]'(by decide), batch33[57]'(by decide), batch48[7]'(by decide), batch49[49]'(by decide),
  batch49[50]'(by decide), batch50[53]'(by decide), batch56[53]'(by decide)
]
  ears := group10_sharedEarTable
  accepted := localKeys767.contains
  exactCore := true

private def localIndex767 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152669967, 3, [3, 4, 5, 9], 25⟩,
  ⟨4433080501007, 3, [2, 3, 8, 9], 26⟩, ⟨4433080508967, 3, [0, 3, 4, 8], 35⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4433147609639, 3, [0, 3, 8, 9], 27⟩, ⟨4435227984423, 3, [2, 6, 7, 8], 32⟩, ⟨4437943796367, 3, [1, 3, 5, 8], 39⟩,
  ⟨4437977350799, 3, [3, 6, 7, 8], 31⟩, ⟨4437375468071, 3, [3, 5, 8], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4441670435367, 3, [4, 6, 7, 8], 29⟩, ⟨4450260369959, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433080500903, 3, [0, 3, 8, 9], 29⟩, ⟨4433081025071, 3, [5, 6, 7, 8], 29⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433148133927, 3, [5, 6, 7, 8], 29⟩, ⟨4433081025191, 3, [5, 6, 7, 8], 25⟩, ⟨4433114055471, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434187797159, 3, [3, 5, 6, 8], 35⟩, ⟨4434252808975, 3, [3, 5, 6, 8], 31⟩, ⟨4442205733391, 3, [1, 5, 7], 30⟩
]

private theorem localIndexSound767 : checkSeedIndex localPlan767 localIndex767 = true :=
  index_of_summary_map localPlan767 (by decide +kernel)

private def localTags767 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224977727496, 2975219896929332131996841486812564851282771291158872095, 394815193963032308979689668102199539964525001058417704992, 395198313463743869201565308342293284599352144901822808088,
  2298771080231360411963249400784574576817901537640189978, 3448164749482972186259550820583641095320594213896847385, 3160818821779622329042205270978096162015249451652157445, 392707993594597414962236317875468085065208271356693839906,
  392995327648823730530472604385138747609374880025146429471, 392606253990397082379418389884082980699802419041129467910, 1819864762099018480982035937244179740249456820909117447, 394432035001575831713471420973628262364349562175912214552,
  2490341791984615050728195354356269567634924126031056915, 26542258273592926865692430433239654010905
]

private theorem localCoverage767 :
    indexedCliqueCoverage localPlan767 localIndex767 4434154242695 35184090833855 localTags767 = true := by decide +kernel

theorem localCovered767 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434154242695 x) (upper : packedSubset x 35184090833855)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan767 localIndex767 localIndexSound767
    localCoverage767 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows767 kept (equal rfl ▸ correct) noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end
