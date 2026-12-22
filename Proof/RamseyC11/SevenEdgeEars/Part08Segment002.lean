module
import all RamseyC11.SevenEdgeEars.Part07
import all RamseyC11.SevenEdgeEars.Part01
import all RamseyC11.SevenEdgeEars.Part02
import all RamseyC11.SevenEdgeEars.Part03

import all RamseyC11.SevenEdgeEars.Part08Segment001


section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def group4_sharedEarTable : Array Nat := #[
  15446009154, 15443060034, 15476483394, 15441831234, 15439587234, 15443056194, 15446009153, 15443060033, 15476483393,
  15441831233, 15443056193, 15693355074, 15693355073, 9757566817, 9757555297, 15389468513, 15389456993, 15695701314,
  15439587233, 15194350914, 15194350913, 10899383617, 14049323154, 14049507474, 14049376914, 14049388434, 14051604114,
  14051419794, 15693334674, 14103831954, 14100882834, 11151041857, 11148092737, 11181516097, 11146863937, 11144619937,
  11148088897, 14300981394, 14301165714, 14623982994, 14671168914, 14584096914, 14052534114, 14052522594, 15389468514,
  15389456994, 14052534113, 14052522593, 11094501217, 11094489697, 14938359954, 14049323393, 9754356097
]

private def localKeys432 : List Nat := []

private def localRows432 : List SemanticReceipt := []

private theorem alignedRows432 :
    localRows432.map SemanticReceipt.core = localKeys432.map (fun c => c % 2^36) := by rfl

private def localPlan432 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide),
  batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide), batch1[52]'(by decide), batch3[45]'(by decide), batch4[14]'(by decide),
  batch4[49]'(by decide), batch4[51]'(by decide), batch5[26]'(by decide), batch6[55]'(by decide), batch8[7]'(by decide), batch11[23]'(by decide),
  batch11[40]'(by decide), batch11[55]'(by decide), batch12[50]'(by decide), batch14[42]'(by decide), batch14[54]'(by decide), batch16[25]'(by decide),
  batch16[33]'(by decide), batch22[22]'(by decide), batch27[7]'(by decide), batch27[16]'(by decide), batch27[26]'(by decide), batch34[29]'(by decide),
  batch36[19]'(by decide), batch37[57]'(by decide), batch45[59]'(by decide), batch45[60]'(by decide), batch45[61]'(by decide), batch46[1]'(by decide),
  batch46[2]'(by decide), batch47[23]'(by decide), batch54[44]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys432.contains
  exactCore := true

private def localIndex432 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩,
  ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433620255247, 3, [5, 6, 7, 8], 37⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩,
  ⟨4435775341079, 3, [1, 6, 7, 8], 28⟩, ⟨4435804701207, 3, [0, 6, 7, 8], 31⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩,
  ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4433619994127, 3, [3, 5, 7, 8], 41⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩, ⟨4433686578735, 3, [3, 4, 6, 8], 33⟩, ⟨4433686709775, 3, [3, 4, 6, 8], 29⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩,
  ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4442205472279, 3, [4, 7, 8], 30⟩, ⟨4433636247071, 3, [3, 4, 6, 8], 33⟩, ⟨4433636247087, 3, [3, 4, 6, 8], 33⟩, ⟨4433636247095, 3, [3, 4, 6, 8], 33⟩, ⟨4433632183823, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632183831, 3, [3, 4, 6, 8], 31⟩, ⟨4433716068879, 3, [3, 4, 6, 8], 31⟩, ⟨4433636508175, 3, [1, 5, 6, 8], 36⟩
]

private theorem localIndexSound432 : checkSeedIndex localPlan432 localIndex432 = true :=
  index_of_summary_map localPlan432 (by decide +kernel)

private def localTags432 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 2969248201395301917917732127441727905016806153715318817, 395772997830133842768429919781360113744591485597233774624, 392324859388193266824037909357075654625258662002991239179,
  393276720789525908754950166708461240856962206117171433495, 1819864762099022904704729907988412447625364864489754624, 394336280337145079719122103746890679978809991393483227160, 393091092634373871582777463237817688710612383361250955284,
  3065036388862362857052744228577005992942840921311154197, 2969248200882384438069160795018571481287334184590901281, 393761563818165103540665217080332574202408611193578127392, 3065036388862362857052744223633632370134420636574683147,
  2969248201439898644283770760037136638744954582956376097, 395677232935013227579477256366004138569419888976822599712, 393186874976415593328738215726684209094497025855826628633, 392414692047788846272123596505689192180977301487698186247,
  1819864762099019161614272490504372420426682971558711305, 392899540922256177933307017266122759236438457683222790168, 392995324816383782800469554773510467368729553820247658526, 3065036388862362857052744228593930935970983075190280198,
  2969248201172289702031210703802078710186436653115113505, 395485640300870607523221180710228862879524133811966246944, 3160818821779622307883271846162057882137265992821248014, 3065036388863757015074145906625548666423431108726358050,
  393378482316696815184523970648357154170427338653060694049, 392995311662869046822343290940346972922182359315811663891, 392324846234678530845911645523912160179858231661272764422, 21459067473940432337556746502599082381319
]

private theorem localCoverage432 :
    indexedCliqueCoverage localPlan432 localIndex432 4433627989767 35183564580671 localTags432 = true := by decide +kernel

theorem localCovered432 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627989767 x) (upper : packedSubset x 35183564580671)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan432 localIndex432 localIndexSound432
    localCoverage432 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows432 kept (equal rfl ▸ correct) noClique absent

private def localKeys433 : List Nat := []

private def localRows433 : List SemanticReceipt := []

private theorem alignedRows433 :
    localRows433.map SemanticReceipt.core = localKeys433.map (fun c => c % 2^36) := by rfl

private def localPlan433 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch4[14]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide),
  batch5[8]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch11[13]'(by decide), batch20[34]'(by decide), batch22[0]'(by decide),
  batch22[22]'(by decide), batch23[49]'(by decide), batch25[7]'(by decide), batch25[24]'(by decide), batch27[7]'(by decide), batch44[24]'(by decide),
  batch44[54]'(by decide), batch44[55]'(by decide), batch45[33]'(by decide), batch54[23]'(by decide), batch56[57]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys433.contains
  exactCore := true

private def localIndex433 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4433615414807, 3, [0, 3, 4, 8], 35⟩, ⟨4433619601039, 3, [3, 5, 6, 8], 31⟩,
  ⟨4433619994127, 3, [3, 5, 7, 8], 41⟩, ⟨4433623802519, 2, [3, 4, 5, 6, 8], 32⟩, ⟨4433636377239, 3, [3, 5, 6, 8], 39⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩, ⟨4433615406775, 3, [3, 4, 5, 8], 29⟩,
  ⟨4433615406751, 3, [3, 4, 5, 8], 35⟩, ⟨4433615406767, 3, [3, 4, 5, 8], 35⟩, ⟨4433623795351, 3, [3, 5, 6, 8], 27⟩, ⟨4433623795607, 3, [3, 5, 6, 8], 29⟩, ⟨4433619609223, 3, [0, 3, 4, 8], 37⟩
]

private theorem localIndexSound433 : checkSeedIndex localPlan433 localIndex433 = true :=
  index_of_summary_map localPlan433 (by decide +kernel)

private def localTags433 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 2298771080231360433257183499507051844517745134959923220, 1245159934552319511728372793158439877439432684463587353, 383128271127731076489570879730770089565722664032731154,
  393091114557033624709810285373105537433203437330344771630, 392516422792035526215539863689134352757029346216790855683, 114088762873752914963377106104339543792328630145036
]

private theorem localCoverage433 :
    indexedCliqueCoverage localPlan433 localIndex433 4433627989639 35183564580799 localTags433 = true := by decide +kernel

theorem localCovered433 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627989639 x) (upper : packedSubset x 35183564580799)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan433 localIndex433 localIndexSound433
    localCoverage433 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows433 kept (equal rfl ▸ correct) noClique absent

private def localKeys434 : List Nat := []

private def localRows434 : List SemanticReceipt := []

private theorem alignedRows434 :
    localRows434.map SemanticReceipt.core = localKeys434.map (fun c => c % 2^36) := by rfl

private def localPlan434 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[37]'(by decide), batch0[41]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide),
  batch1[37]'(by decide), batch1[46]'(by decide), batch1[52]'(by decide), batch4[43]'(by decide), batch4[49]'(by decide), batch5[7]'(by decide),
  batch6[41]'(by decide), batch22[0]'(by decide), batch22[22]'(by decide), batch26[1]'(by decide), batch26[4]'(by decide), batch26[5]'(by decide),
  batch27[16]'(by decide), batch27[26]'(by decide), batch31[37]'(by decide), batch36[19]'(by decide), batch44[51]'(by decide), batch44[52]'(by decide),
  batch44[53]'(by decide), batch44[55]'(by decide), batch44[56]'(by decide), batch45[26]'(by decide), batch45[52]'(by decide), batch46[48]'(by decide),
  batch56[57]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys434.contains
  exactCore := true

private def localIndex434 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩,
  ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433619469903, 3, [1, 3, 8, 9], 25⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619731023, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433636246095, 3, [3, 5, 6, 8], 31⟩, ⟨4433619601039, 3, [3, 5, 6, 8], 31⟩, ⟨4433619994127, 3, [3, 5, 7, 8], 41⟩, ⟨4433653023343, 3, [3, 5, 6, 8], 35⟩, ⟨4433653023567, 3, [3, 5, 6, 8], 31⟩, ⟨4433653024335, 3, [3, 5, 6, 8], 31⟩,
  ⟨4433686578735, 3, [3, 4, 6, 8], 33⟩, ⟨4433686709775, 3, [3, 4, 6, 8], 29⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4433615406687, 3, [3, 4, 5, 8], 35⟩, ⟨4433619601007, 3, [3, 5, 6, 8], 29⟩,
  ⟨4433615406711, 3, [3, 4, 5, 8], 35⟩, ⟨4433615406767, 3, [3, 4, 5, 8], 35⟩, ⟨4433619601231, 3, [3, 5, 6, 8], 25⟩, ⟨4433623672599, 3, [3, 4, 6, 8], 39⟩, ⟨4433623795287, 3, [3, 5, 6, 8], 35⟩, ⟨4433686708815, 3, [3, 4, 6, 8], 35⟩,
  ⟨4433619609223, 3, [0, 3, 4, 8], 37⟩
]

private theorem localIndexSound434 : checkSeedIndex localPlan434 localIndex434 = true :=
  index_of_summary_map localPlan434 (by decide +kernel)

private def localTags434 : Array Nat :=
  #[
  2298771080231360411963249405675888461425136141829931015, 392803758489405823461463665649362952596542127081539633177, 2394559359065967566777465076075934650978100893195636740, 287435080349976458065335522579480013322106987355766810,
  1819864762097626364566891969850460200724101433020776452, 392707999440603964285967413359496107932053697983290081304, 7381160653502278594827142519585706558903260830237724701, 1245159934552321553515711935996125969653464646339985416,
  7189603095465856737078700567164817347834432931969040402, 71
]

private theorem localCoverage434 :
    indexedCliqueCoverage localPlan434 localIndex434 4433627989575 35183564580863 localTags434 = true := by decide +kernel

theorem localCovered434 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627989575 x) (upper : packedSubset x 35183564580863)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan434 localIndex434 localIndexSound434
    localCoverage434 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows434 kept (equal rfl ▸ correct) noClique absent

private def localKeys435 : List Nat := []

private def localRows435 : List SemanticReceipt := []

private theorem alignedRows435 :
    localRows435.map SemanticReceipt.core = localKeys435.map (fun c => c % 2^36) := by rfl

private def localPlan435 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[24]'(by decide), batch0[36]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide), batch1[52]'(by decide), batch3[45]'(by decide),
  batch4[14]'(by decide), batch4[49]'(by decide), batch5[26]'(by decide), batch6[55]'(by decide), batch8[7]'(by decide), batch11[23]'(by decide),
  batch11[26]'(by decide), batch11[51]'(by decide), batch12[53]'(by decide), batch12[57]'(by decide), batch13[0]'(by decide), batch13[6]'(by decide),
  batch14[42]'(by decide), batch16[34]'(by decide), batch20[34]'(by decide), batch22[22]'(by decide), batch27[7]'(by decide), batch27[16]'(by decide),
  batch27[26]'(by decide), batch34[29]'(by decide), batch36[21]'(by decide), batch37[57]'(by decide), batch38[18]'(by decide), batch45[59]'(by decide),
  batch45[60]'(by decide), batch45[61]'(by decide), batch46[1]'(by decide), batch46[2]'(by decide), batch47[21]'(by decide), batch54[44]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys435.contains
  exactCore := true

private def localIndex435 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433619472911, 3, [3, 4, 8, 9], 27⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433620255247, 3, [5, 6, 7, 8], 37⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩,
  ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4437910635031, 3, [2, 5, 7, 8], 43⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914567191, 3, [3, 5, 7, 8], 39⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4450799339031, 3, [3, 4, 7, 8], 33⟩, ⟨4433615414807, 3, [0, 3, 4, 8], 35⟩, ⟨4433619994127, 3, [3, 5, 7, 8], 41⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩, ⟨4433686578735, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433686709775, 3, [3, 4, 6, 8], 29⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4437910373903, 3, [3, 5, 7, 8], 43⟩, ⟨4442205472279, 3, [4, 7, 8], 30⟩, ⟨4442217793047, 3, [3, 4, 6, 8], 27⟩, ⟨4433636247071, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433636247087, 3, [3, 4, 6, 8], 33⟩, ⟨4433636247095, 3, [3, 4, 6, 8], 33⟩, ⟨4433632183823, 3, [3, 4, 6, 8], 31⟩, ⟨4433632183831, 3, [3, 4, 6, 8], 31⟩, ⟨4433720136207, 3, [3, 4, 6, 8], 31⟩, ⟨4433636508175, 3, [1, 5, 6, 8], 36⟩
]

private theorem localIndexSound435 : checkSeedIndex localPlan435 localIndex435 = true :=
  index_of_summary_map localPlan435 (by decide +kernel)

private def localTags435 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 2969248201439903408314794324463958438554050103406100513, 396060343667049472612087354660666433003463308413017063456, 392324846234678530845911645523912160178711485099598352396,
  393372501760830026808597563397658135199385684340266569753, 1819864762099027328380692177048181224943688086547140608, 394623624712559071551249578939104659130396132066593407000, 393186873605700290381623390550156118752861202926483345430,
  3065036388862362857052744228578214974103250721568067608, 2969248200904685183272883952705547421621036556384075809, 393761565279666741211866079174759637397662911437520044064, 3065036388862362857052744223633632370134420636574748684,
  2969248201484500474968391303346577824824367005470687265, 395964580233452795158896657885755688621378551547829485600, 393282657409221348713288530619565936134756216706895646747, 392510473019092964325770993194886086504953754166401372168,
  1819864762099019501896639649127323445041610211916779530, 392995323355084234403338229703084485458344904327566000152, 393091107249211838930218400289533730127261393041412657184, 3065036388862362857052744228596348842951007508916867079,
  2969248201172290042323962297686983287349082848946683937, 395772983214805263109931827618925914782633737415175503904, 3160818821779622307883271846162057882137265992821313550, 3065036388863757695644072283046706907860547956403077154,
  393474267672550447061575127085635057466142298157457997857, 393091092634195465621189218252685402964431178872454119443, 392324847696180168176814563727596992896141532796477050887, 21459072666316519034917086396241936846856
]

private theorem localCoverage435 :
    indexedCliqueCoverage localPlan435 localIndex435 4433627993607 35183564584511 localTags435 = true := by decide +kernel

theorem localCovered435 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627993607 x) (upper : packedSubset x 35183564584511)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan435 localIndex435 localIndexSound435
    localCoverage435 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows435 kept (equal rfl ▸ correct) noClique absent

private def localKeys436 : List Nat := []

private def localRows436 : List SemanticReceipt := []

private theorem alignedRows436 :
    localRows436.map SemanticReceipt.core = localKeys436.map (fun c => c % 2^36) := by rfl

private def localPlan436 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide), batch1[37]'(by decide),
  batch1[46]'(by decide), batch1[48]'(by decide), batch1[52]'(by decide), batch3[45]'(by decide), batch4[14]'(by decide), batch4[49]'(by decide),
  batch4[51]'(by decide), batch5[26]'(by decide), batch6[55]'(by decide), batch8[7]'(by decide), batch11[23]'(by decide), batch11[51]'(by decide),
  batch12[50]'(by decide), batch14[42]'(by decide), batch14[54]'(by decide), batch16[25]'(by decide), batch16[33]'(by decide), batch16[34]'(by decide),
  batch22[22]'(by decide), batch27[7]'(by decide), batch27[15]'(by decide), batch27[16]'(by decide), batch27[17]'(by decide), batch34[29]'(by decide),
  batch36[19]'(by decide), batch37[57]'(by decide), batch38[23]'(by decide), batch45[26]'(by decide), batch45[59]'(by decide), batch45[60]'(by decide),
  batch45[61]'(by decide), batch47[21]'(by decide), batch54[44]'(by decide), batch56[17]'(by decide), batch56[18]'(by decide), batch56[59]'(by decide),
  batch57[6]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys436.contains
  exactCore := true

private def localIndex436 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩,
  ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433620255247, 3, [5, 6, 7, 8], 37⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450799339031, 3, [3, 4, 7, 8], 33⟩,
  ⟨4433619994127, 3, [3, 5, 7, 8], 41⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩, ⟨4433686578719, 3, [3, 4, 6, 8], 33⟩, ⟨4433686578735, 3, [3, 4, 6, 8], 33⟩, ⟨4433686578743, 3, [3, 4, 6, 8], 33⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩,
  ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4442205472279, 3, [4, 7, 8], 30⟩, ⟨4442238764567, 3, [4, 6, 7, 8], 33⟩, ⟨4433623672599, 3, [3, 4, 6, 8], 39⟩, ⟨4433636247071, 3, [3, 4, 6, 8], 33⟩, ⟨4433636247087, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433636247095, 3, [3, 4, 6, 8], 33⟩, ⟨4433720136207, 3, [3, 4, 6, 8], 31⟩, ⟨4433636508175, 3, [1, 5, 6, 8], 36⟩, ⟨4433636378127, 3, [3, 4, 6, 8], 33⟩, ⟨4433636378135, 3, [3, 4, 6, 8], 33⟩, ⟨4433619608079, 3, [1, 3, 4, 8], 39⟩,
  ⟨4442209669639, 3, [0, 3, 4], 30⟩
]

private theorem localIndexSound436 : checkSeedIndex localPlan436 localIndex436 = true :=
  index_of_summary_map localPlan436 (by decide +kernel)

private def localTags436 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 2969248201373004915814852882447477748439592628587200545, 396156120253804075481206716135660045704492862431337447456, 392324857926691629493134991153390821908975642347058696202,
  393180939818221790701302770019264346532986034913445613589, 1819864762099022564417170610963251605463838245475782656, 394144716933035205940642025243873595151200021915509522456, 394527807203913341642289882952629567851982302922497069074,
  3065036388862362857052744228575797104017277385213874195, 2969248200882384097776409121904295482487479839750225953, 393665782846838684061244172362366260245143160423102611488, 3065036388862362857052744223633632370134420636574617610,
  2969248115626631120467740253641691957776625619746029601, 396060356820229699794061650746703809597612091038320623648, 393091094005111475275090819037487314770520854660690153496, 392414692047788846272123596505689192162530557413988569094,
  1819864762099019161609080193644628666978537841759752200, 392803758489428121803558171750099496477906618470647791640, 392899542383578027415919239880628740328470362969178640414, 3065036388862362857052744228592722047044856593434677253,
  2969248201149988956832680001431171533383091995180924961, 395964543695889560460742168560206384137665115776849346592, 3160818821779622307883271846162057882137265992823803917, 3065036388863756674791778827229551230253789786985988130,
  393282704268395971792672025693583484183676193554412208161, 392899530691564928768695894251150078598206188120675188755, 392324846234678530845911645523912160179858231661272633349, 21459228435063817545773146995753981251590
]

private theorem localCoverage436 :
    indexedCliqueCoverage localPlan436 localIndex436 4433627993863 35183564584767 localTags436 = true := by decide +kernel

theorem localCovered436 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627993863 x) (upper : packedSubset x 35183564584767)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan436 localIndex436 localIndexSound436
    localCoverage436 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows436 kept (equal rfl ▸ correct) noClique absent

private def localKeys437 : List Nat := []

private def localRows437 : List SemanticReceipt := []

private theorem alignedRows437 :
    localRows437.map SemanticReceipt.core = localKeys437.map (fun c => c % 2^36) := by rfl

private def localPlan437 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[21]'(by decide), batch3[61]'(by decide), batch4[14]'(by decide), batch4[49]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide),
  batch6[2]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide), batch13[6]'(by decide), batch20[24]'(by decide),
  batch20[25]'(by decide), batch20[34]'(by decide), batch22[4]'(by decide), batch23[49]'(by decide), batch25[24]'(by decide), batch27[7]'(by decide),
  batch44[24]'(by decide), batch45[33]'(by decide), batch54[23]'(by decide), batch56[57]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys437.contains
  exactCore := true

private def localIndex437 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437914567191, 3, [3, 5, 7, 8], 39⟩, ⟨4433615409823, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615409839, 3, [3, 4, 5, 8], 35⟩, ⟨4433615414807, 3, [0, 3, 4, 8], 35⟩, ⟨4433619604111, 3, [3, 4, 5, 8], 35⟩, ⟨4433623802519, 2, [3, 4, 5, 6, 8], 32⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433615406775, 3, [3, 4, 5, 8], 29⟩, ⟨4433623795351, 3, [3, 5, 6, 8], 27⟩, ⟨4433623795607, 3, [3, 5, 6, 8], 29⟩, ⟨4433619609223, 3, [0, 3, 4, 8], 37⟩
]

private theorem localIndexSound437 : checkSeedIndex localPlan437 localIndex437 = true :=
  index_of_summary_map localPlan437 (by decide +kernel)

private def localTags437 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 1724076574630566446289040152071534948229087845023940640, 392420628758115902409967610176656786428906024970522984467, 6040209516979669675745053653842871891991265036093100035,
  394234523194880493953020822903750051488817581754058801155, 393659811059557990880065774913494886673194461176676814856, 393761559433524992578316125660965897536664086310860689429, 78
]

private theorem localCoverage437 :
    indexedCliqueCoverage localPlan437 localIndex437 4433627993735 35183564584895 localTags437 = true := by decide +kernel

theorem localCovered437 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627993735 x) (upper : packedSubset x 35183564584895)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan437 localIndex437 localIndexSound437
    localCoverage437 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows437 kept (equal rfl ▸ correct) noClique absent

private def localKeys438 : List Nat := []

private def localRows438 : List SemanticReceipt := []

private theorem alignedRows438 :
    localRows438.map SemanticReceipt.core = localKeys438.map (fun c => c % 2^36) := by rfl

private def localPlan438 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[21]'(by decide), batch0[37]'(by decide), batch1[15]'(by decide), batch3[56]'(by decide), batch4[49]'(by decide), batch5[7]'(by decide),
  batch20[25]'(by decide), batch22[3]'(by decide), batch22[4]'(by decide), batch22[22]'(by decide), batch23[49]'(by decide), batch26[1]'(by decide),
  batch26[5]'(by decide), batch27[16]'(by decide), batch27[21]'(by decide), batch31[37]'(by decide), batch36[21]'(by decide), batch44[26]'(by decide),
  batch44[51]'(by decide), batch44[52]'(by decide), batch45[34]'(by decide), batch56[57]'(by decide), batch56[58]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys438.contains
  exactCore := true

private def localIndex438 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619731023, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433615409839, 3, [3, 4, 5, 8], 35⟩, ⟨4433619604047, 3, [3, 4, 5, 8], 27⟩, ⟨4433619604111, 3, [3, 4, 5, 8], 35⟩, ⟨4433619994127, 3, [3, 5, 7, 8], 41⟩, ⟨4433623802519, 2, [3, 4, 5, 6, 8], 32⟩, ⟨4433653023343, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433653024335, 3, [3, 5, 6, 8], 31⟩, ⟨4433686578735, 3, [3, 4, 6, 8], 33⟩, ⟨4433686581839, 3, [3, 4, 6, 8], 31⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4437910373903, 3, [3, 5, 7, 8], 43⟩, ⟨4433615409783, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615406687, 3, [3, 4, 5, 8], 35⟩, ⟨4433619601007, 3, [3, 5, 6, 8], 29⟩, ⟨4433623798359, 3, [3, 4, 5, 8], 35⟩, ⟨4433619609223, 3, [0, 3, 4, 8], 37⟩, ⟨4433619608135, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound438 : checkSeedIndex localPlan438 localIndex438 = true :=
  index_of_summary_map localPlan438 (by decide +kernel)

private def localTags438 : Array Nat :=
  #[
  478910793961594487267182923204379211465441565070589959, 393665781385337042966034746223768191591815296044762267661, 2969248110027757063383897408405769339246568295514443788, 394432052448384035664959992160848510074209342104149299219,
  1724076574563670654847562510665573612611376657264345151, 392324853541785296962128642973393181167512802409289289745, 433796616213
]

private theorem localCoverage438 :
    indexedCliqueCoverage localPlan438 localIndex438 4433627993671 35183564584959 localTags438 = true := by decide +kernel

theorem localCovered438 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627993671 x) (upper : packedSubset x 35183564584959)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan438 localIndex438 localIndexSound438
    localCoverage438 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows438 kept (equal rfl ▸ correct) noClique absent

private def localKeys439 : List Nat := []

private def localRows439 : List SemanticReceipt := []

private theorem alignedRows439 :
    localRows439.map SemanticReceipt.core = localKeys439.map (fun c => c % 2^36) := by rfl

private def localPlan439 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide), batch1[52]'(by decide), batch3[42]'(by decide),
  batch3[45]'(by decide), batch4[14]'(by decide), batch4[49]'(by decide), batch6[20]'(by decide), batch6[21]'(by decide), batch6[26]'(by decide),
  batch8[3]'(by decide), batch8[7]'(by decide), batch11[23]'(by decide), batch11[34]'(by decide), batch12[52]'(by decide), batch13[15]'(by decide),
  batch14[42]'(by decide), batch16[34]'(by decide), batch20[34]'(by decide), batch24[61]'(by decide), batch27[4]'(by decide), batch27[7]'(by decide),
  batch37[57]'(by decide), batch38[18]'(by decide), batch45[59]'(by decide), batch45[60]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys439.contains
  exactCore := true

private def localIndex439 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩,
  ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4450799339031, 3, [3, 4, 7, 8], 33⟩, ⟨4433615414807, 3, [0, 3, 4, 8], 35⟩, ⟨4433636248119, 3, [3, 4, 6, 8], 33⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩,
  ⟨4442205472279, 3, [4, 7, 8], 30⟩, ⟨4442217793047, 3, [3, 4, 6, 8], 27⟩, ⟨4433636247071, 3, [3, 4, 6, 8], 33⟩, ⟨4433636247087, 3, [3, 4, 6, 8], 33⟩
]

private theorem localIndexSound439 : checkSeedIndex localPlan439 localIndex439 = true :=
  index_of_summary_map localPlan439 (by decide +kernel)

private def localTags439 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 2969248201462205174370810066453466659414850447220015137, 393857382788600995859199266447591699777026232456776319008, 392324862311196541485843745764445320057824701314856325133,
  393468282732134144862244960086855029523359040789930709017, 1819864762099027328385884632363041117994663379475173376, 394623624712559071551249578939104659130396132066593407000, 393186873605700290381623390550156118752861202926483542038,
  3065036388862362857052744228579423715455424626532159512, 2969248200904686204125177012379472639373389348017930273, 393953127222341879895038831343516496663807806344079147040, 3065036388862362857052744223633632370134420636574814221,
  2969248201216891532586023825648149205552305192422211617, 393761585740422055582601031264714628222881970669551157280, 393282655947719711382385612415881103418473197050963103746, 392414692047788846272123596505689192217871071080029294600,
  1819864762099019501834330185351423022791837994470346762, 392995323355084234063055862782146021994970296895797788696, 393091107249189538185019869666392194408988744632662036503, 3065036388862362857052744228566125642117313333676150791,
  2969248201216891532674292872243241275237323630018953249, 393953149144531929020798742846793249587117332715756650528, 3160818821779622307883271846162057882137265992821313538, 3065036388863754292820402994433909759850136040882044962,
  392516453574781347080401907054337724067176231651929882657, 393091092634173164875990687629543867246158530510948139027, 392324846234678530845911645523912160179858513140544573447, 21459072665524239827626082249569141723144
]

private theorem localCoverage439 :
    indexedCliqueCoverage localPlan439 localIndex439 4433627991559 35183564582463 localTags439 = true := by decide +kernel

theorem localCovered439 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627991559 x) (upper : packedSubset x 35183564582463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan439 localIndex439 localIndexSound439
    localCoverage439 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows439 kept (equal rfl ▸ correct) noClique absent

private def localKeys440 : List Nat := []

private def localRows440 : List SemanticReceipt := []

private theorem alignedRows440 :
    localRows440.map SemanticReceipt.core = localKeys440.map (fun c => c % 2^36) := by rfl

private def localPlan440 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide),
  batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide), batch1[52]'(by decide), batch3[42]'(by decide), batch3[45]'(by decide),
  batch4[14]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch6[26]'(by decide), batch6[55]'(by decide), batch8[3]'(by decide),
  batch8[7]'(by decide), batch11[23]'(by decide), batch11[34]'(by decide), batch12[50]'(by decide), batch13[15]'(by decide), batch14[42]'(by decide),
  batch14[54]'(by decide), batch15[2]'(by decide), batch16[25]'(by decide), batch16[33]'(by decide), batch23[10]'(by decide), batch24[61]'(by decide),
  batch27[4]'(by decide), batch27[7]'(by decide), batch27[15]'(by decide), batch27[16]'(by decide), batch27[17]'(by decide), batch37[57]'(by decide),
  batch38[23]'(by decide), batch45[59]'(by decide), batch45[60]'(by decide), batch54[44]'(by decide), batch56[10]'(by decide), batch56[11]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys440.contains
  exactCore := true

private def localIndex440 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433636248119, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩, ⟨4433686578719, 3, [3, 4, 6, 8], 33⟩, ⟨4433686578735, 3, [3, 4, 6, 8], 33⟩, ⟨4433686578743, 3, [3, 4, 6, 8], 33⟩, ⟨4442205472279, 3, [4, 7, 8], 30⟩,
  ⟨4442238764567, 3, [4, 6, 7, 8], 33⟩, ⟨4433636247071, 3, [3, 4, 6, 8], 33⟩, ⟨4433636247087, 3, [3, 4, 6, 8], 33⟩, ⟨4433636508175, 3, [1, 5, 6, 8], 36⟩, ⟨4433636379159, 3, [3, 4, 6, 8], 33⟩, ⟨4433636379151, 3, [3, 4, 6, 8], 33⟩
]

private theorem localIndexSound440 : checkSeedIndex localPlan440 localIndex440 = true :=
  index_of_summary_map localPlan440 (by decide +kernel)

private def localTags440 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 2969248201506806324480311540344820056745593870699593761, 396156129022880802723087687256671341408804695473035214880, 392324860849694904154940827560760487341541681658923782156,
  393372501760830026808597563397658135199382588115522883610, 1819864762099023244992289125786619682895142987628023808, 394527846664258227819125651736338966775611392751553806360, 393091092634373871582777463237817688710612383378430955541,
  3065036388862362857052744228578214826530986990341787671, 2969248200904685863837617715355520759925246980574543905, 393857346251015460755905344734152905797844767192085757984, 3065036388862362857052744223633632370134420636574748684,
  2969248201194590787470569873013799270805448475755544609, 396251889532827487306242867683122678198892311936350879776, 393186874976415593328738215726684209094497025855826628610, 392414692047788846272123596505689192199424327002024710151,
  1819864762099019501834330026895097994262881328110702601, 392899540922256177933307017266122759236438457683222790168, 392995324816383782800469554773510467368729553777298051094, 3065036388862362857052744228566125734355255826874503174,
  2969248201216891532669100496155334989078096837261525025, 396060329051720888529949646148725883992165068632265654304, 3160818821779622307883271846162057882137265992822951938, 3065036388863753952538035994266074837944832312685625378,
  392516460882601744167690734420655481436695924273628446753, 392995311662869046822343290940346972922182359315811663891, 392324846234678530845911645523912160179858513140544507910, 21459202472945701989390975897343903731719
]

private theorem localCoverage440 :
    indexedCliqueCoverage localPlan440 localIndex440 4433627991815 35183564582719 localTags440 = true := by decide +kernel

theorem localCovered440 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627991815 x) (upper : packedSubset x 35183564582719)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan440 localIndex440 localIndexSound440
    localCoverage440 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows440 kept (equal rfl ▸ correct) noClique absent

private def localKeys441 : List Nat := []

private def localRows441 : List SemanticReceipt := []

private theorem alignedRows441 :
    localRows441.map SemanticReceipt.core = localKeys441.map (fun c => c % 2^36) := by rfl

private def localPlan441 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[21]'(by decide), batch4[14]'(by decide), batch4[49]'(by decide), batch5[8]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide),
  batch5[63]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide), batch12[52]'(by decide), batch20[20]'(by decide),
  batch20[21]'(by decide), batch20[34]'(by decide), batch22[2]'(by decide), batch23[10]'(by decide), batch23[49]'(by decide), batch25[22]'(by decide),
  batch25[24]'(by decide), batch27[4]'(by decide), batch27[7]'(by decide), batch44[24]'(by decide), batch45[33]'(by decide), batch54[23]'(by decide),
  batch56[57]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys441.contains
  exactCore := true

private def localIndex441 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4433615407775, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615407791, 3, [3, 4, 5, 8], 35⟩, ⟨4433615414807, 3, [0, 3, 4, 8], 35⟩, ⟨4433619602063, 3, [3, 5, 6, 8], 35⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433623802519, 2, [3, 4, 5, 6, 8], 32⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩, ⟨4433615406775, 3, [3, 4, 5, 8], 29⟩, ⟨4433623795351, 3, [3, 5, 6, 8], 27⟩, ⟨4433623795607, 3, [3, 5, 6, 8], 29⟩,
  ⟨4433619609223, 3, [0, 3, 4, 8], 37⟩
]

private theorem localIndexSound441 : checkSeedIndex localPlan441 localIndex441 = true :=
  index_of_summary_map localPlan441 (by decide +kernel)

private def localTags441 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 1724076574630567126848581697092344954329233691709407264, 392612189239222501526652236866024902256665860016814161939, 6040210978481307006647972095212192151067297472657494018,
  394521866108792848113963012971340734460746095339468226563, 393659811059557990880065774992725467020651283963450757128, 393761559433524992578316125660958643981746398535812452367, 78
]

private theorem localCoverage441 :
    indexedCliqueCoverage localPlan441 localIndex441 4433627991687 35183564582847 localTags441 = true := by decide +kernel

theorem localCovered441 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627991687 x) (upper : packedSubset x 35183564582847)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan441 localIndex441 localIndexSound441
    localCoverage441 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows441 kept (equal rfl ▸ correct) noClique absent

private def localKeys442 : List Nat := []

private def localRows442 : List SemanticReceipt := []

private theorem alignedRows442 :
    localRows442.map SemanticReceipt.core = localKeys442.map (fun c => c % 2^36) := by rfl

private def localPlan442 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[27]'(by decide), batch0[37]'(by decide), batch1[15]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch4[49]'(by decide),
  batch5[62]'(by decide), batch6[62]'(by decide), batch8[3]'(by decide), batch13[15]'(by decide), batch20[17]'(by decide), batch20[18]'(by decide),
  batch20[19]'(by decide), batch22[1]'(by decide), batch23[10]'(by decide), batch44[58]'(by decide), batch45[26]'(by decide), batch45[52]'(by decide),
  batch56[58]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys442.contains
  exactCore := true

private def localIndex442 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩,
  ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4437918632463, 3, [3, 6, 7, 8], 39⟩, ⟨4433615407711, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407727, 3, [3, 4, 5, 8], 29⟩,
  ⟨4433615407735, 3, [3, 4, 5, 8], 35⟩, ⟨4433619601999, 3, [3, 5, 6, 8], 27⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433619602255, 3, [3, 5, 6, 8], 29⟩, ⟨4433623672599, 3, [3, 4, 6, 8], 39⟩, ⟨4433623795287, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433619608135, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound442 : checkSeedIndex localPlan442 localIndex442 = true :=
  index_of_summary_map localPlan442 (by decide +kernel)

private def localTags442 : Array Nat :=
  #[
  478910793983893531053878703969110070072039987103662087, 393091095557356231469454853252226856400297374934010822669, 2969248110027757063383897408405769339246286781882437639, 394048916871154464803126290507909088724863686249942224907,
  392612205224707475108462381491853648927387624121340985407, 392516428638198183137554166261970134563710350771167170576, 392612202301704200425331462126570583477098417668093317128, 425206812686
]

private theorem localCoverage442 :
    indexedCliqueCoverage localPlan442 localIndex442 4433627991623 35183564582911 localTags442 = true := by decide +kernel

theorem localCovered442 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627991623 x) (upper : packedSubset x 35183564582911)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan442 localIndex442 localIndexSound442
    localCoverage442 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows442 kept (equal rfl ▸ correct) noClique absent

private def localKeys443 : List Nat := []

private def localRows443 : List SemanticReceipt := []

private theorem alignedRows443 :
    localRows443.map SemanticReceipt.core = localKeys443.map (fun c => c % 2^36) := by rfl

private def localPlan443 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group4_sharedEarTable
  accepted := localKeys443.contains
  exactCore := true

private def localIndex443 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound443 : checkSeedIndex localPlan443 localIndex443 = true :=
  index_of_summary_map localPlan443 (by decide +kernel)

private def localTags443 : Array Nat :=
  #[
  87
]

private theorem localCoverage443 :
    indexedCliqueCoverage localPlan443 localIndex443 4433627995655 35183564587007 localTags443 = true := by decide +kernel

theorem localCovered443 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627995655 x) (upper : packedSubset x 35183564587007)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan443 localIndex443 localIndexSound443
    localCoverage443 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows443 kept (equal rfl ▸ correct) noClique absent

private def localKeys444 : List Nat := [4433627922959, 4433627922967, 4433627922975, 4433627922991, 4433627922999]

private def localRows444 : List SemanticReceipt := [(ofCompact SevenBitmap.row185 SevenBitmap.bank185 SevenBitmap.checked185), (ofCompact SevenBitmap.row186 SevenBitmap.bank186 SevenBitmap.checked186), (ofCompact SevenBitmap.row187 SevenBitmap.bank187 SevenBitmap.checked187), (ofCompact SevenBitmap.row188 SevenBitmap.bank188 SevenBitmap.checked188), (ofCompact SevenBitmap.row189 SevenBitmap.bank189 SevenBitmap.checked189)]

private theorem alignedRows444 :
    localRows444.map SemanticReceipt.core = localKeys444.map (fun c => c % 2^36) := by rfl

private def localPlan444 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[37]'(by decide), batch0[60]'(by decide), batch0[62]'(by decide),
  batch1[10]'(by decide), batch1[27]'(by decide), batch1[36]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide),
  batch1[52]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch1[62]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide),
  batch2[10]'(by decide), batch2[17]'(by decide), batch2[20]'(by decide), batch2[27]'(by decide), batch2[33]'(by decide), batch2[37]'(by decide),
  batch4[49]'(by decide), batch5[9]'(by decide), batch5[11]'(by decide), batch5[22]'(by decide), batch5[25]'(by decide), batch6[51]'(by decide),
  batch6[55]'(by decide), batch6[56]'(by decide), batch6[57]'(by decide), batch7[16]'(by decide), batch7[29]'(by decide), batch7[43]'(by decide),
  batch7[56]'(by decide), batch8[15]'(by decide), batch8[26]'(by decide), batch8[31]'(by decide), batch8[37]'(by decide), batch11[4]'(by decide),
  batch11[28]'(by decide), batch11[37]'(by decide), batch13[0]'(by decide), batch13[19]'(by decide), batch14[42]'(by decide), batch14[57]'(by decide),
  batch16[49]'(by decide), batch16[60]'(by decide), batch22[15]'(by decide), batch22[34]'(by decide), batch22[35]'(by decide), batch22[36]'(by decide),
  batch22[47]'(by decide), batch24[31]'(by decide), batch24[33]'(by decide), batch24[37]'(by decide), batch25[6]'(by decide), batch25[20]'(by decide),
  batch25[40]'(by decide), batch26[13]'(by decide), batch26[20]'(by decide), batch26[45]'(by decide), batch41[34]'(by decide), batch41[46]'(by decide),
  batch44[15]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys444.contains
  exactCore := true

private def localIndex444 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩,
  ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨5533131096599, 3, [0, 3, 8, 9], 31⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619739159, 3, [0, 4, 5, 8], 41⟩, ⟨4433619796495, 3, [5, 6, 7, 8], 35⟩, ⟨4433620001303, 2, [0, 3, 4, 5, 8], 29⟩, ⟨4433620058639, 3, [3, 5, 7, 8], 29⟩, ⟨4433636311567, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433636770319, 3, [5, 6, 7, 8], 39⟩, ⟨4433636770327, 3, [3, 4, 5, 8], 31⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433653088783, 3, [3, 6, 7, 8], 35⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682973207, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433690837527, 3, [3, 6, 7, 8], 23⟩, ⟨4433699226135, 3, [3, 6, 7, 8], 27⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435767018007, 3, [0, 3, 7], 26⟩, ⟨4435771212311, 3, [1, 7, 8], 28⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4450807726615, 3, [0, 3, 7, 8], 19⟩, ⟨4450862318103, 2, [2, 3, 6, 7, 8], 22⟩, ⟨4433619796535, 3, [5, 6, 7, 8], 33⟩, ⟨4433620058655, 3, [3, 5, 7, 8], 33⟩, ⟨4433620058671, 3, [3, 5, 7, 8], 33⟩, ⟨4433620058679, 3, [3, 5, 7, 8], 28⟩,
  ⟨4433620320791, 3, [3, 5, 7, 8], 32⟩, ⟨4433627931159, 3, [3, 4, 7, 8], 28⟩, ⟨4433628185111, 3, [4, 5, 7, 8], 27⟩, ⟨4433628447255, 3, [3, 5, 7, 8], 16⟩, ⟨4433636319751, 3, [0, 3, 4, 8], 31⟩, ⟨4433644700183, 3, [4, 5, 8, 9], 15⟩,
  ⟨4433648902679, 2, [3, 4, 6, 8], 28⟩, ⟨4433653088823, 3, [3, 6, 7, 8], 39⟩, ⟨4433653613079, 3, [3, 5, 7, 8], 33⟩, ⟨4433661477399, 3, [3, 6, 7, 8], 27⟩, ⟨4450803597879, 3, [1, 3, 7, 8], 27⟩, ⟨4450808250903, 3, [3, 5, 7, 8], 25⟩,
  ⟨22025805513239, 3, [0, 3, 8, 9], 17⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound444 : checkSeedIndex localPlan444 localIndex444 = true :=
  index_of_summary_map localPlan444 (by decide +kernel)

private def localTags444 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 398640471259297541253992188369616391894525999617927151649, 396916402083676511128204676940170941774765905621411759152, 395958585063015638509785673152704259129450446165863632963,
  3160818821779622307883597637371269579033351536400863281, 102683221255918330771671487484589993908633105954746138658, 396054361741383102597487454212306456552478416404978336817, 3639730985919905678927973802494165374348972149927252011,
  392324866786266184776878608059365456850054981313628733479, 397682630854298256144305979221566210257871693704998686785, 394911015857363517316266935580336923759379102789202415621, 3448164658739854662753715032651046163324459491512881177,
  394044484160306328559794694859671394203929210417800675365, 2299021089315530017604757071297529830519370573565464643, 1724076483106915375905789395024252025248692351169855513, 3735513418747962489246745536482261419576510792636825619,
  393570020875078152379051555828281094396099289479738097704, 3160818821779622307883597161931043059008774040179052556, 395000760826325622032468959350494268762265462342517260322, 3160818821779622307883271846162057882137283576418930719,
  103257905530629940487089149550657796472167644403064897570, 395581403734199671269951758148169895412679081713468638263, 392995324816585875158296119129160396954230513177785401369, 2394559359065967566777140795197092581859601441005768710,
  4118641688536249953008549040915959535464155373025296410, 393186888220472741484645834068283491359872436840703131692, 395096559244304151774250703803202157860475509838214205447, 92166015309081110101487257551972897014932551897088
]

private theorem localCoverage444 :
    indexedCliqueCoverage localPlan444 localIndex444 4433627922951 35183564513855 localTags444 = true := by decide +kernel

theorem localCovered444 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627922951 x) (upper : packedSubset x 35183564513855)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan444 localIndex444 localIndexSound444
    localCoverage444 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows444 kept (equal rfl ▸ correct) noClique absent

private def localKeys445 : List Nat := [4433627923223, 4433627923255]

private def localRows445 : List SemanticReceipt := [(ofCompact SevenBitmap.row190 SevenBitmap.bank190 SevenBitmap.checked190), (ofCompact SevenBitmap.row191 SevenBitmap.bank191 SevenBitmap.checked191)]

private theorem alignedRows445 :
    localRows445.map SemanticReceipt.core = localKeys445.map (fun c => c % 2^36) := by rfl

private def localPlan445 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide),
  batch1[27]'(by decide), batch1[36]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[52]'(by decide),
  batch1[55]'(by decide), batch1[62]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide), batch2[27]'(by decide), batch2[29]'(by decide),
  batch4[49]'(by decide), batch4[51]'(by decide), batch5[11]'(by decide), batch6[11]'(by decide), batch6[34]'(by decide), batch7[29]'(by decide),
  batch7[39]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch12[41]'(by decide),
  batch13[0]'(by decide), batch13[14]'(by decide), batch14[42]'(by decide), batch14[54]'(by decide), batch16[33]'(by decide), batch22[15]'(by decide),
  batch22[34]'(by decide), batch22[35]'(by decide), batch22[36]'(by decide), batch22[39]'(by decide), batch26[13]'(by decide), batch26[20]'(by decide),
  batch45[53]'(by decide), batch45[56]'(by decide), batch46[30]'(by decide), batch53[51]'(by decide), batch55[37]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys445.contains
  exactCore := true

private def localIndex445 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619796495, 3, [5, 6, 7, 8], 35⟩, ⟨4433632117527, 3, [4, 5, 8, 9], 24⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433653088783, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4433619796535, 3, [5, 6, 7, 8], 33⟩,
  ⟨4433620058655, 3, [3, 5, 7, 8], 33⟩, ⟨4433620058671, 3, [3, 5, 7, 8], 33⟩, ⟨4433620058679, 3, [3, 5, 7, 8], 28⟩, ⟨4433620058895, 3, [3, 5, 7, 8], 37⟩, ⟨4433653088823, 3, [3, 6, 7, 8], 39⟩, ⟨4433653613079, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433628185367, 3, [4, 5, 7, 8], 39⟩, ⟨4433628447511, 3, [3, 5, 7, 8], 24⟩, ⟨4433661477655, 3, [3, 6, 7, 8], 35⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound445 : checkSeedIndex localPlan445 localIndex445 = true :=
  index_of_summary_map localPlan445 (by decide +kernel)

private def localTags445 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 393947203665395756625269750598968570019693611056239869985, 394815191040363550259877233675152123268754920922323944496, 395485631531771577473356045295988851935682452301515657260,
  396437489919536228778022330807508457438709219642775965727, 1819864762099024946559893190876849794482634220531814434, 3831295851576018959288342646390428755272122105245270040, 392324862402764798831860505447882660107147171027424575529,
  395958580678354618918673976862288371565147220980640256034, 2298771080231360411963249405663874558230903050638790683, 392899542383757818688124714677018230386353743132553248793, 393378438380525466766935927308762830458732405490190651397,
  1819864762099019501927793271830669844567076504651436041, 393091105787912290533087075219107748216876743540140998680, 392510473019092964325770993194886011113115791344785494022, 1245160025873876544390108079936824597776763728519827467,
  392324847696180168176814563727596992894994504755530891282, 3256601254607680139049144347921006460614986254070059017, 392612217008467236701776979590872046729352676173789921316, 63
]

private theorem localCoverage445 :
    indexedCliqueCoverage localPlan445 localIndex445 4433627923207 35183564514111 localTags445 = true := by decide +kernel

theorem localCovered445 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627923207 x) (upper : packedSubset x 35183564514111)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan445 localIndex445 localIndexSound445
    localCoverage445 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows445 kept (equal rfl ▸ correct) noClique absent

private def localKeys446 : List Nat := []

private def localRows446 : List SemanticReceipt := []

private theorem alignedRows446 :
    localRows446.map SemanticReceipt.core = localKeys446.map (fun c => c % 2^36) := by rfl

private def localPlan446 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[32]'(by decide), batch0[41]'(by decide),
  batch0[60]'(by decide), batch1[4]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide),
  batch1[62]'(by decide), batch2[12]'(by decide), batch3[55]'(by decide), batch4[27]'(by decide), batch4[38]'(by decide), batch4[49]'(by decide),
  batch4[51]'(by decide), batch5[8]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[33]'(by decide), batch7[25]'(by decide),
  batch7[56]'(by decide), batch7[59]'(by decide), batch8[15]'(by decide), batch8[37]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide),
  batch11[37]'(by decide), batch12[39]'(by decide), batch13[0]'(by decide), batch13[14]'(by decide), batch13[19]'(by decide), batch14[42]'(by decide),
  batch14[53]'(by decide), batch15[59]'(by decide), batch16[33]'(by decide), batch21[59]'(by decide), batch22[34]'(by decide), batch22[35]'(by decide),
  batch22[39]'(by decide), batch24[16]'(by decide), batch24[28]'(by decide), batch25[4]'(by decide), batch26[3]'(by decide), batch26[20]'(by decide),
  batch26[45]'(by decide), batch27[39]'(by decide), batch41[43]'(by decide), batch45[7]'(by decide), batch45[55]'(by decide), batch46[30]'(by decide),
  batch53[51]'(by decide), batch54[42]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys446.contains
  exactCore := true

private def localIndex446 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩,
  ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩, ⟨4433619468983, 3, [0, 3, 8, 9], 36⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩,
  ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩, ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682973207, 2, [3, 5, 6, 7, 8], 26⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435771212311, 3, [1, 7, 8], 28⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4433619542679, 3, [3, 4, 7, 8], 33⟩, ⟨4433620058655, 3, [3, 5, 7, 8], 33⟩, ⟨4433620058671, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433620058895, 3, [3, 5, 7, 8], 37⟩, ⟨4433627857815, 3, [0, 3, 8, 9], 25⟩, ⟨4433627923095, 3, [3, 7, 8, 9], 17⟩, ⟨4433636311687, 3, [3, 5, 6, 8], 31⟩, ⟨4433653023415, 3, [3, 5, 6, 8], 35⟩, ⟨4433653613079, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433661477399, 3, [3, 6, 7, 8], 27⟩, ⟨4433690837655, 3, [3, 6, 7, 8], 27⟩, ⟨4450807726743, 3, [3, 5, 7, 8], 25⟩, ⟨4433620058807, 3, [3, 5, 7, 8], 39⟩, ⟨4433628447383, 3, [3, 5, 7, 8], 27⟩, ⟨4433661477655, 3, [3, 6, 7, 8], 35⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433628447639, 3, [3, 5, 7, 8], 35⟩
]

private theorem localIndexSound446 : checkSeedIndex localPlan446 localIndex446 = true :=
  index_of_summary_map localPlan446 (by decide +kernel)

private def localTags446 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 393565579372203037569685746992584828462026058851118284832, 2496335502099296118359373849118200086892445967488978998, 394815193963833746072403062312455776556823732766733500447,
  3065036388862362857052744223633632371296929947000901679, 394240531519412206976433450418912311418421253400386732065, 2969248110027757063383897408405693854016615730805346355, 394527815972879948427117128518452513370166872635990933536,
  3065036388862362857052744223633632371286515304142671877, 392803783334911357001327507655382666396318509591974510625, 3065036388862362857052744223633632370134438220170203177, 392803783334911357001327507655382666193404324781169442849,
  2298771080231360411963252728277938890521672313160798248, 395485669531661569269750371100491058855190786851070410777, 1724076483106915354918522957509562147929946449145040925, 393282670653366313858813173117895422928042034200997003283,
  1819864762099019161557157541959841540035818970526781449, 393186888220718046598202123953866402183885149254746439704, 1819864762097626385824154754115534061299422492520550431, 393186888220472738401018287099309509282886017278180655128,
  26563302977120714212575640115168468733983
]

private theorem localCoverage446 :
    indexedCliqueCoverage localPlan446 localIndex446 4433627923079 35183564514239 localTags446 = true := by decide +kernel

theorem localCovered446 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627923079 x) (upper : packedSubset x 35183564514239)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan446 localIndex446 localIndexSound446
    localCoverage446 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows446 kept (equal rfl ▸ correct) noClique absent

private def localKeys447 : List Nat := []

private def localRows447 : List SemanticReceipt := []

private theorem alignedRows447 :
    localRows447.map SemanticReceipt.core = localKeys447.map (fun c => c % 2^36) := by rfl

private def localPlan447 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[31]'(by decide), batch0[32]'(by decide), batch0[33]'(by decide),
  batch0[37]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide), batch1[10]'(by decide), batch1[27]'(by decide),
  batch1[37]'(by decide), batch1[42]'(by decide), batch1[46]'(by decide), batch1[49]'(by decide), batch1[52]'(by decide), batch2[55]'(by decide),
  batch3[56]'(by decide), batch4[2]'(by decide), batch4[37]'(by decide), batch4[61]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide),
  batch6[8]'(by decide), batch7[25]'(by decide), batch7[29]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide), batch10[52]'(by decide),
  batch10[53]'(by decide), batch12[39]'(by decide), batch12[41]'(by decide), batch13[0]'(by decide), batch13[14]'(by decide), batch13[19]'(by decide),
  batch14[42]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch14[57]'(by decide), batch15[60]'(by decide), batch20[62]'(by decide),
  batch21[0]'(by decide), batch22[35]'(by decide), batch22[37]'(by decide), batch24[7]'(by decide), batch26[2]'(by decide), batch26[30]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys447.contains
  exactCore := true

private def localIndex447 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩,
  ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩,
  ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433619468911, 3, [1, 3, 8, 9], 39⟩, ⟨4433619534415, 3, [3, 7, 8, 9], 25⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩, ⟨4433653088783, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩,
  ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433620058671, 3, [3, 5, 7, 8], 33⟩, ⟨4433620058703, 3, [3, 5, 7, 8], 37⟩, ⟨4433624253015, 3, [3, 5, 7, 8], 35⟩, ⟨4433653023351, 3, [3, 5, 6, 8], 35⟩, ⟨4433657283159, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound447 : checkSeedIndex localPlan447 localIndex447 = true :=
  index_of_summary_map localPlan447 (by decide +kernel)

private def localTags447 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 395006755906064266051497341260251545796802858768538796063, 2969248110027757063383897408405769634398132804183855151, 396730809004921973256734106395091495539636267220132233248,
  2490341791983227017628437837893517659909755691288104983, 393091107249413931287967403131232089616601752330561388575, 2969248110027757063383897408405769431484229464060596250, 394815161809862480506323424833147158783792113101477838880,
  2969248110027757063383897408405693855170100193957449752, 394815161809862480506323424833127815657083629781620162592, 1819864762097626364784643439009142771787174133577093143, 395964580233341281543597970275625962703310964183346511896,
  2298771080231360433293530528305520859543028071311216674, 395485669531706170759939740472432737186594863720913567769, 1819864762097626364566892524440420338474691258343952414, 393474236980748454149031006872842558075683590703184150552,
  1724076483106940216425110824019926439390050416530690059, 393665778462042474688272129011008304626560854404778950675, 287354607644006048082940416444965636792286512980955148, 3160818821779622307883271846162057882137265992555692036,
  396635022187990416846407068702621769646195209313536180258, 3256601254607680139049144342970379946981235082937831442, 394048963730752826180186565596721978546616892366409367588, 3160818821779622307883271846162057882137265992552943633,
  396539217832169478298188928491049141426108834776434868258, 3256601254607680139049144342970379946981235082936782850, 392516469651054056328724816861547903269727173321976709156, 304947597313
]

private theorem localCoverage447 :
    indexedCliqueCoverage localPlan447 localIndex447 4433627923015 35183564514303 localTags447 = true := by decide +kernel

theorem localCovered447 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627923015 x) (upper : packedSubset x 35183564514303)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan447 localIndex447 localIndexSound447
    localCoverage447 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows447 kept (equal rfl ▸ correct) noClique absent

private def localKeys448 : List Nat := []

private def localRows448 : List SemanticReceipt := []

private theorem alignedRows448 :
    localRows448.map SemanticReceipt.core = localKeys448.map (fun c => c % 2^36) := by rfl

private def localPlan448 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[33]'(by decide), batch0[36]'(by decide), batch0[37]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[52]'(by decide), batch3[61]'(by decide),
  batch4[6]'(by decide), batch4[46]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[21]'(by decide), batch5[59]'(by decide),
  batch5[61]'(by decide), batch6[2]'(by decide), batch6[11]'(by decide), batch6[16]'(by decide), batch7[9]'(by decide), batch7[39]'(by decide),
  batch7[43]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch8[26]'(by decide), batch8[37]'(by decide), batch10[55]'(by decide),
  batch11[4]'(by decide), batch11[6]'(by decide), batch11[26]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide), batch11[57]'(by decide),
  batch12[41]'(by decide), batch13[0]'(by decide), batch13[14]'(by decide), batch13[17]'(by decide), batch13[18]'(by decide), batch13[19]'(by decide),
  batch14[42]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch14[57]'(by decide), batch16[33]'(by decide), batch16[60]'(by decide),
  batch19[46]'(by decide), batch19[47]'(by decide), batch19[49]'(by decide), batch20[48]'(by decide), batch20[49]'(by decide), batch21[56]'(by decide),
  batch21[57]'(by decide), batch22[18]'(by decide), batch22[24]'(by decide), batch23[33]'(by decide), batch24[19]'(by decide), batch24[30]'(by decide),
  batch26[3]'(by decide), batch26[13]'(by decide), batch26[14]'(by decide), batch27[39]'(by decide), batch40[44]'(by decide), batch41[30]'(by decide),
  batch44[49]'(by decide), batch45[51]'(by decide), batch45[53]'(by decide), batch46[14]'(by decide), batch46[15]'(by decide), batch47[9]'(by decide),
  batch53[5]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys448.contains
  exactCore := true

private def localIndex448 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619472911, 3, [3, 4, 8, 9], 27⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433619472951, 3, [3, 4, 8, 9], 28⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433632117527, 3, [4, 5, 8, 9], 24⟩, ⟨4433632121367, 3, [4, 5, 8, 9], 24⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩,
  ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433690837527, 3, [3, 6, 7, 8], 23⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩,
  ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450862318103, 2, [2, 3, 6, 7, 8], 22⟩,
  ⟨4433615344287, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344303, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344535, 3, [3, 7, 8, 9], 24⟩, ⟨4433615606327, 3, [4, 5, 7, 8], 33⟩, ⟨4433615606551, 3, [4, 5, 7, 8], 33⟩, ⟨4433619538575, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433619538711, 3, [3, 7, 8, 9], 32⟩, ⟨4433619800599, 3, [5, 6, 7, 8], 33⟩, ⟨4433619997199, 3, [3, 4, 5, 8], 41⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433627861655, 3, [3, 4, 8, 9], 24⟩, ⟨4433627927063, 3, [3, 7, 8, 9], 24⟩,
  ⟨4433653023415, 3, [3, 5, 6, 8], 35⟩, ⟨4433653088823, 3, [3, 6, 7, 8], 39⟩, ⟨4433653092887, 3, [3, 6, 7, 8], 27⟩, ⟨4433690837655, 3, [3, 6, 7, 8], 27⟩, ⟨4450795213367, 3, [4, 5, 7, 8], 33⟩, ⟨4450803536535, 2, [3, 4, 5, 7, 8], 23⟩,
  ⟨4433619538615, 3, [3, 4, 5, 8], 29⟩, ⟨4433627935255, 3, [3, 4, 7, 8], 39⟩, ⟨4433628185367, 3, [4, 5, 7, 8], 39⟩, ⟨4433653027735, 3, [3, 5, 6, 8], 35⟩, ⟨4433653093143, 3, [3, 6, 7, 8], 39⟩, ⟨4433699230215, 3, [0, 3, 6, 8], 29⟩,
  ⟨4450807730711, 3, [3, 4, 7, 8], 31⟩
]

private theorem localIndexSound448 : checkSeedIndex localPlan448 localIndex448 = true :=
  index_of_summary_map localPlan448 (by decide +kernel)

private def localTags448 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 2975243281401552157163006302470481178249829539762929695, 2969248201529113535168430608137094770086890362875478048, 392324875464711277463970009597608814504371895827884412990,
  1819864762099041280181004779694522801219822391651012617, 396347739194597053102681263130234159823754195023955558424, 1724076483106915375853866505647650271887187263262429221, 393091107249211838930218400289533730127261375431779549203,
  3448164658739854662753715032651121685443414174992830471, 1251143413777828217811332769488569965208732444683538434, 393282657409221348713288530619565936134756216706895642642, 3256601254607680139049144347919797534795371624895287304,
  392612205316900152618241879503298934066735614139866152996, 3448164658739854662753715032651046163324459491512877061, 3065036388862362878310330897542556945476542243870347266, 393857372557710416089750311285718044281509185172334051361,
  2394559359065967566777140790297240270102682613890355212, 395294110512190427948218533411231473230216619112022343706, 393186873605900997088410166158429940217315020574969696282, 2298771080231360433283148628310917840498710060045242412,
  395868802186066271431189943158763873366118861569382809625, 1819864762097626364566892286816378605941148900927279134, 392995323355084234063055862782146021994970296895797788696, 392414692047788846272123596505689116789139338674672308230,
  1724076574407562737690155348976249451604629654770028554, 393091107249189538185019869666392194408988727070273568787, 3448164658739854662753715032651121685443414174994796551, 484895643344883788632159255913415926801685094878285825,
  392414692047788846272123596505689116787986962591989760013, 3160818821779622307883596211193092869398141609676640256, 393474239903885532962852671509997435321860460825194790946, 2394559359065967566777140790297240270102682377402650627,
  395389892944973889052935289495715120413378053179357200410, 395006761752204627651485128620593318234446830563210821663, 394719465514664898181212905771778474075020212032603426835, 383128271127741284960581196695275261735752719666319420,
  3256601254607680139049144342970379946981235082668605486, 393378458932492234046874039868707721148007844333751500836, 397784430289077287448885315471652360985048071680157421583, 78
]

private theorem localCoverage448 :
    indexedCliqueCoverage localPlan448 localIndex448 4433627927047 35183564518335 localTags448 = true := by decide +kernel

theorem localCovered448 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627927047 x) (upper : packedSubset x 35183564518335)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan448 localIndex448 localIndexSound448
    localCoverage448 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows448 kept (equal rfl ▸ correct) noClique absent

private def localKeys449 : List Nat := []

private def localRows449 : List SemanticReceipt := []

private theorem alignedRows449 :
    localRows449.map SemanticReceipt.core = localKeys449.map (fun c => c % 2^36) := by rfl

private def localPlan449 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[31]'(by decide), batch2[55]'(by decide), batch3[30]'(by decide), batch3[56]'(by decide), batch4[49]'(by decide),
  batch5[21]'(by decide), batch5[60]'(by decide), batch7[57]'(by decide), batch10[53]'(by decide), batch13[17]'(by decide), batch13[19]'(by decide),
  batch14[53]'(by decide), batch14[54]'(by decide), batch14[57]'(by decide), batch15[60]'(by decide), batch19[43]'(by decide), batch19[45]'(by decide),
  batch19[47]'(by decide), batch21[55]'(by decide), batch25[26]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys449.contains
  exactCore := true

private def localIndex449 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩,
  ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433615344223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344247, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615344303, 3, [3, 4, 5, 8], 35⟩, ⟨4433619538511, 3, [3, 4, 5, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩
]

private theorem localIndexSound449 : checkSeedIndex localPlan449 localIndex449 = true :=
  index_of_summary_map localPlan449 (by decide +kernel)

private def localTags449 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 393091105787889993892435879175466404191802135592791179295, 287435080216171986962095757178188192208443229556117524, 3160818821779622307883271846162057882137265992555692036,
  392899540922501488533595201185860687486359968192777158690, 393851373002166251848934330622518190390161515779335524356, 2394559359065967566777140790297240270102682377403568131, 393186889682241988438490656060695191157751851698005934106,
  394138704224044575913688750338923225278883638055965822984, 1309739957461972025357
]

private theorem localCoverage449 :
    indexedCliqueCoverage localPlan449 localIndex449 4433627927111 35183564518399 localTags449 = true := by decide +kernel

theorem localCovered449 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627927111 x) (upper : packedSubset x 35183564518399)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan449 localIndex449 localIndexSound449
    localCoverage449 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows449 kept (equal rfl ▸ correct) noClique absent

private def localKeys450 : List Nat := []

private def localRows450 : List SemanticReceipt := []

private theorem alignedRows450 :
    localRows450.map SemanticReceipt.core = localKeys450.map (fun c => c % 2^36) := by rfl

private def localPlan450 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[62]'(by decide), batch1[62]'(by decide), batch2[15]'(by decide), batch2[55]'(by decide),
  batch3[19]'(by decide), batch3[56]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch4[63]'(by decide), batch5[8]'(by decide),
  batch5[60]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[26]'(by decide), batch7[16]'(by decide), batch7[43]'(by decide),
  batch7[56]'(by decide), batch7[57]'(by decide), batch7[59]'(by decide), batch8[37]'(by decide), batch10[53]'(by decide), batch10[55]'(by decide),
  batch11[4]'(by decide), batch11[6]'(by decide), batch11[22]'(by decide), batch11[34]'(by decide), batch13[0]'(by decide), batch13[14]'(by decide),
  batch13[16]'(by decide), batch13[19]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch14[57]'(by decide), batch16[33]'(by decide),
  batch19[37]'(by decide), batch19[39]'(by decide), batch20[47]'(by decide), batch21[53]'(by decide), batch22[45]'(by decide), batch23[25]'(by decide),
  batch23[33]'(by decide), batch23[34]'(by decide), batch23[63]'(by decide), batch24[29]'(by decide), batch24[33]'(by decide), batch24[35]'(by decide),
  batch24[46]'(by decide), batch24[61]'(by decide), batch25[5]'(by decide), batch25[35]'(by decide), batch26[26]'(by decide), batch26[32]'(by decide),
  batch41[26]'(by decide), batch41[44]'(by decide), batch44[47]'(by decide), batch45[48]'(by decide), batch45[49]'(by decide), batch45[50]'(by decide),
  batch45[53]'(by decide), batch46[23]'(by decide), batch46[24]'(by decide), batch53[51]'(by decide), batch54[0]'(by decide), batch54[6]'(by decide),
  batch54[38]'(by decide), batch54[40]'(by decide), batch55[37]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys450.contains
  exactCore := true

private def localIndex450 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨5533126904343, 2, [3, 5, 7, 8, 9], 16⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619536399, 3, [3, 6, 7, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433649156631, 3, [3, 5, 6, 7], 31⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435763085847, 3, [4, 5, 7], 30⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437918630679, 3, [3, 5, 6, 8], 27⟩,
  ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩,
  ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩, ⟨4433615604279, 3, [4, 5, 7, 8], 33⟩, ⟨4433619536439, 3, [3, 6, 7, 8], 27⟩, ⟨4433620257303, 3, [3, 5, 7, 8], 47⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433623738903, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433624189527, 3, [3, 5, 7, 8], 39⟩, ⟨4433627925015, 3, [3, 7, 8, 9], 17⟩, ⟨4433628185111, 3, [4, 5, 7, 8], 27⟩, ⟨4433628383767, 3, [3, 5, 7, 8], 31⟩,
  ⟨4433632119559, 3, [3, 4, 6, 8], 31⟩, ⟨4433636248119, 3, [3, 4, 6, 8], 33⟩, ⟨4433636313623, 3, [3, 6, 7, 8], 27⟩, ⟨4433648896567, 3, [3, 6, 7, 8], 39⟩, ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩, ⟨4433657285143, 3, [3, 6, 7, 8], 27⟩,
  ⟨4450803534487, 2, [3, 5, 6, 7, 8], 23⟩, ⟨4450807728663, 3, [2, 3, 7, 8], 25⟩, ⟨4433619536567, 3, [3, 4, 5, 8], 33⟩, ⟨4433627925079, 3, [3, 6, 7, 8], 27⟩, ⟨4433627925143, 3, [3, 7, 8, 9], 21⟩, ⟨4433627925271, 3, [3, 7, 8, 9], 25⟩,
  ⟨4433628185367, 3, [4, 5, 7, 8], 39⟩, ⟨4433657219991, 3, [3, 5, 6, 8], 31⟩, ⟨4433657285399, 3, [3, 6, 7, 8], 35⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433619536527, 3, [3, 6, 7, 8], 39⟩, ⟨4433619995191, 2, [3, 5, 6, 7, 8], 32⟩,
  ⟨4433627925399, 3, [3, 6, 7, 8], 25⟩, ⟨4433628383767, 3, [3, 5, 6, 7, 8], 41⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩
]

private theorem localIndexSound450 : checkSeedIndex localPlan450 localIndex450 = true :=
  index_of_summary_map localPlan450 (by decide +kernel)

private def localTags450 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 396629062092812033800040181369788899189813713042300403738, 2490705797303074542264091640218703595282295482149504049, 396826575275307245454990526100105658429268534103570186271,
  396443485090196387434575116769997799435202760517545885715, 397018186994606011354437915239021644102623500517095112717, 478972085685111491739884083797407913512139574124875841, 397969988383427693383672604479108987578604891909905317901,
  1251152183858091715999352346287844420576576207090552832, 397209700707794021374257059397653228438179950467281518610, 383128269899811627995273674346223687882939578045239345, 3256601254607680139049144342970379946981235082668605486,
  26250012000593341408414803834896541240827844842565730340, 1251200412319387120891111192415689229773081577747578906, 4405930526062903486075430521153964406009326909710139410, 398640452259530944011912454659037026889006810624609288197,
  383237973890140626282216310103935844546126310453284899, 1724076483106929646393377957452219438858753939008196672, 392995375969187796841538394787704752360504027559843332115, 1245159935487556992208206213161979077411562086757371909,
  397305483140555176289350875150520901329331215824569171986, 287354607644016235218800247904533267597841368336830476, 397778420594746003335157631337366672663962589954833252356, 7189619080173101358037901560162811366185772388745351199,
  71
]

private theorem localCoverage450 :
    indexedCliqueCoverage localPlan450 localIndex450 4433627924999 35183564516351 localTags450 = true := by decide +kernel

theorem localCovered450 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627924999 x) (upper : packedSubset x 35183564516351)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan450 localIndex450 localIndexSound450
    localCoverage450 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows450 kept (equal rfl ▸ correct) noClique absent

private def localKeys451 : List Nat := []

private def localRows451 : List SemanticReceipt := []

private theorem alignedRows451 :
    localRows451.map SemanticReceipt.core = localKeys451.map (fun c => c % 2^36) := by rfl

private def localPlan451 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch3[61]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide),
  batch4[63]'(by decide), batch5[21]'(by decide), batch5[60]'(by decide), batch5[63]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide),
  batch7[59]'(by decide), batch8[37]'(by decide), batch10[53]'(by decide), batch11[4]'(by decide), batch11[26]'(by decide), batch11[34]'(by decide),
  batch13[0]'(by decide), batch13[16]'(by decide), batch13[19]'(by decide), batch14[42]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide),
  batch14[57]'(by decide), batch16[33]'(by decide), batch19[37]'(by decide), batch19[39]'(by decide), batch19[54]'(by decide), batch19[62]'(by decide),
  batch20[50]'(by decide), batch21[53]'(by decide), batch23[25]'(by decide), batch23[33]'(by decide), batch23[34]'(by decide), batch24[19]'(by decide),
  batch24[30]'(by decide), batch24[47]'(by decide), batch24[61]'(by decide), batch25[26]'(by decide), batch25[35]'(by decide), batch25[39]'(by decide),
  batch41[26]'(by decide), batch41[44]'(by decide), batch44[47]'(by decide), batch45[28]'(by decide), batch45[53]'(by decide), batch46[12]'(by decide),
  batch54[0]'(by decide), batch55[62]'(by decide), batch56[16]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys451.contains
  exactCore := true

private def localIndex451 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433619536399, 3, [3, 6, 7, 8], 35⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433716003351, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩,
  ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩, ⟨4433615346455, 3, [3, 7, 8, 9], 24⟩, ⟨4433615354383, 3, [3, 4, 7, 8], 39⟩,
  ⟨4433615608343, 3, [3, 4, 7, 8], 33⟩, ⟨4433619536439, 3, [3, 6, 7, 8], 27⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433623738903, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433627861655, 3, [3, 4, 8, 9], 24⟩,
  ⟨4433627927063, 3, [3, 7, 8, 9], 24⟩, ⟨4433632123399, 3, [3, 4, 6, 8], 31⟩, ⟨4433636248119, 3, [3, 4, 6, 8], 33⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4433648896567, 3, [3, 6, 7, 8], 39⟩, ⟨4433648900631, 3, [3, 6, 7, 8], 27⟩,
  ⟨4450803534487, 2, [3, 5, 6, 7, 8], 23⟩, ⟨4450807728663, 3, [2, 3, 7, 8], 25⟩, ⟨4433619536567, 3, [3, 4, 5, 8], 33⟩, ⟨4433623734871, 3, [3, 6, 7, 8], 27⟩, ⟨4433628185367, 3, [4, 5, 7, 8], 39⟩, ⟨4433648900887, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433619536527, 3, [3, 6, 7, 8], 39⟩, ⟨4433619802631, 3, [3, 4, 7, 8], 41⟩, ⟨4433636317703, 3, [3, 4, 6, 8], 39⟩
]

private theorem localIndexSound451 : checkSeedIndex localPlan451 localIndex451 = true :=
  index_of_summary_map localPlan451 (by decide +kernel)

private def localTags451 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 393857368173651531931534422551513206748861811513041551386, 395581441733264552827117939437311934487830264663309418770, 393282676499686465710356963463689634165125741876788461581,
  383128271127726993101166793556171445121628962201931816, 3256601254607680139049144342970379946981235082668605486, 396730779775335246306474874730535649261985865596917252132, 394336290477047226983423811327197090056478558575366311941,
  1251147706781371169597494562207187107242895473699131410, 478972085685111491453987442097721526253883152496660486, 395671245072128860096135083938383523803176783226629914637, 394432086063367718346100390053543409502258706981906419712,
  392995375877998644337272492443845814453222633886475948052, 383128269899792551392774075498184941203737671085854723, 394240529966743730476910410381985808908356800200646656046, 394809171115140281351155788450511034844532863623527862286,
  2969248110027757063383897408405693854028420031537414207, 395581400811218697693782588269866854485649240153376489504, 1245159935487556992208201850742354609736693791857053723, 393665807692500332324213593000698748392218589233683824658,
  149074840968327619198995585208669175057904633843723
]

private theorem localCoverage451 :
    indexedCliqueCoverage localPlan451 localIndex451 4433627929095 35183564520447 localTags451 = true := by decide +kernel

theorem localCovered451 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627929095 x) (upper : packedSubset x 35183564520447)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan451 localIndex451 localIndexSound451
    localCoverage451 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows451 kept (equal rfl ▸ correct) noClique absent

private def localKeys452 : List Nat := []

private def localRows452 : List SemanticReceipt := []

private theorem alignedRows452 :
    localRows452.map SemanticReceipt.core = localKeys452.map (fun c => c % 2^36) := by rfl

private def localPlan452 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[37]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[27]'(by decide), batch3[33]'(by decide),
  batch3[34]'(by decide), batch3[61]'(by decide), batch4[2]'(by decide), batch4[4]'(by decide), batch4[14]'(by decide), batch4[28]'(by decide),
  batch4[49]'(by decide), batch4[62]'(by decide), batch4[63]'(by decide), batch5[11]'(by decide), batch5[43]'(by decide), batch5[63]'(by decide),
  batch6[2]'(by decide), batch6[8]'(by decide), batch6[12]'(by decide), batch7[7]'(by decide), batch7[29]'(by decide), batch11[26]'(by decide),
  batch11[34]'(by decide), batch11[37]'(by decide), batch13[16]'(by decide), batch13[17]'(by decide), batch13[19]'(by decide), batch14[57]'(by decide),
  batch16[16]'(by decide), batch19[29]'(by decide), batch19[30]'(by decide), batch19[31]'(by decide), batch19[32]'(by decide), batch19[33]'(by decide),
  batch21[47]'(by decide), batch21[48]'(by decide), batch21[49]'(by decide), batch21[50]'(by decide), batch21[51]'(by decide), batch21[52]'(by decide),
  batch21[58]'(by decide), batch23[21]'(by decide), batch23[22]'(by decide), batch23[23]'(by decide), batch23[25]'(by decide), batch23[33]'(by decide),
  batch23[34]'(by decide), batch27[40]'(by decide), batch34[29]'(by decide), batch44[46]'(by decide), batch45[27]'(by decide), batch47[4]'(by decide),
  batch54[0]'(by decide), batch54[1]'(by decide), batch54[2]'(by decide), batch55[61]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys452.contains
  exactCore := true

private def localIndex452 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩,
  ⟨4433615349271, 3, [3, 4, 6, 7], 35⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619535375, 3, [3, 6, 7, 8], 25⟩, ⟨4433619536399, 3, [3, 6, 7, 8], 35⟩, ⟨4433619796495, 3, [5, 6, 7, 8], 35⟩, ⟨4433623729687, 3, [3, 6, 7, 8], 23⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433648895511, 3, [3, 6, 7, 8], 39⟩, ⟨4433653088783, 3, [3, 6, 7, 8], 35⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩,
  ⟨4435771148823, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4435771212311, 3, [1, 7, 8], 28⟩, ⟨4437918632471, 3, [3, 6, 7, 8], 27⟩, ⟨4437918634519, 3, [3, 6, 7, 8], 27⟩, ⟨4437918695959, 3, [3, 6, 7, 8], 35⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4450795210263, 3, [3, 4, 7, 8], 29⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433619535391, 3, [3, 6, 7, 8], 35⟩, ⟨4433619535407, 3, [3, 6, 7, 8], 35⟩, ⟨4433619535415, 3, [3, 6, 7, 8], 35⟩, ⟨4433619535439, 3, [3, 6, 7, 8], 29⟩, ⟨4433619535503, 3, [3, 6, 7, 8], 35⟩, ⟨4433619535631, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433619539471, 3, [3, 6, 7, 8], 35⟩, ⟨4433623729751, 3, [3, 6, 7, 8], 35⟩, ⟨4433623729815, 3, [3, 6, 7, 8], 27⟩, ⟨4433623729943, 3, [3, 6, 7, 8], 31⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623736983, 2, [3, 4, 6, 7, 8], 32⟩,
  ⟨4433623738903, 2, [3, 4, 6, 7, 8], 32⟩, ⟨4433690838551, 3, [3, 6, 7, 8], 27⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4433619535695, 3, [3, 6, 7, 8], 35⟩, ⟨4433623730071, 3, [3, 6, 7, 8], 35⟩, ⟨4433690838679, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433619536527, 3, [3, 6, 7, 8], 39⟩, ⟨4433619539599, 3, [3, 6, 7, 8], 39⟩, ⟨4433619539535, 3, [3, 6, 7, 8], 39⟩, ⟨4433619535543, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound452 : checkSeedIndex localPlan452 localIndex452 = true :=
  index_of_summary_map localPlan452 (by decide +kernel)

private def localTags452 : Array Nat :=
  #[
  1819864762097626364784643439009141756063592405925625867, 394719410069014829694891891803679350651136008954698072088, 1245159934552331081328848580438799587456082591431589919, 394432029155480076707954915245168690859284684454780665874,
  478972085685111491739886143729633783599084106165194772, 1724076483106915375978478064976782749784696490214686733, 383128269899811628130273392700845705879791277898792979, 397401272881358340904779936917215397937949525588067024942,
  287435080617585400644685207780450017315545059148697621, 7476951763596294267474866691262893267577050306773385220, 2298771080231360411963249405694022348719355579450523655, 287435080550683165007879244320467443051222674000248857,
  7381166407787263200328729893639993065817442264336433156, 7189606018803639833356684744361479974660303789402292232, 2298771080231360411963252728277938890506173618462261319, 394910973473146993669817126539203137805201111795786973209,
  395964530542486321402846990081566745904768910115748122647, 1819864762097626364784643439009142771795600734857854980, 396341666564039293529664480871055106149670272830385487896, 4405930526062884749573887376506231494953396228078239757,
  397113934351950899076854829945139722248705284971588026373, 6040237194034530246957012795985126169242700574792945717, 395575418886086142920056938846653402284272276186897580035, 484973011409396205331421286563767561122652595096584270,
  395485685608289694241306031844047955765445888889375887391, 478972085685111491453983000340979829299828969954541572, 393851406617350617076834546843642531647629530519036887053, 395964530542486321402846990076885785057427633311552770048,
  1819864762097626364784643439009142771789408285368385540, 393659799367523988027537373573542065078337479366564184088, 4405930526062884749573887376479635126921874386233196557, 394623629098043829682022516026020469825324833898039672837,
  6040237194034529906674645875046662742761581286148870197, 395575418886063842174858408223511866565999627825391599619, 484958396393022896302239249715440398292456035771154510, 396724789079744714607481140516117003464144990256693710879,
  1604894600766408294405
]

private theorem localCoverage452 :
    indexedCliqueCoverage localPlan452 localIndex452 4433627923975 35183564521471 localTags452 = true := by decide +kernel

theorem localCovered452 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627923975 x) (upper : packedSubset x 35183564521471)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan452 localIndex452 localIndexSound452
    localCoverage452 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows452 kept (equal rfl ▸ correct) noClique absent

private def localKeys453 : List Nat := []

private def localRows453 : List SemanticReceipt := []

private theorem alignedRows453 :
    localRows453.map SemanticReceipt.core = localKeys453.map (fun c => c % 2^36) := by rfl

private def localPlan453 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group4_sharedEarTable
  accepted := localKeys453.contains
  exactCore := true

private def localIndex453 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound453 : checkSeedIndex localPlan453 localIndex453 = true :=
  index_of_summary_map localPlan453 (by decide +kernel)

private def localTags453 : Array Nat :=
  #[
  246
]

private theorem localCoverage453 :
    indexedCliqueCoverage localPlan453 localIndex453 4433628054023 35183564652543 localTags453 = true := by decide +kernel

theorem localCovered453 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433628054023 x) (upper : packedSubset x 35183564652543)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan453 localIndex453 localIndexSound453
    localCoverage453 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows453 kept (equal rfl ▸ correct) noClique absent

private def localKeys454 : List Nat := [4433627890191, 4433627890199, 4433627890207, 4433627890223, 4433627890231, 4433627890455, 4433627890487]

private def localRows454 : List SemanticReceipt := [(ofCompact SevenBitmap.row178 SevenBitmap.bank178 SevenBitmap.checked178), (ofCompact SevenBitmap.row179 SevenBitmap.bank179 SevenBitmap.checked179), (ofCompact SevenBitmap.row180 SevenBitmap.bank180 SevenBitmap.checked180), (ofCompact SevenBitmap.row181 SevenBitmap.bank181 SevenBitmap.checked181), (ofCompact SevenBitmap.row182 SevenBitmap.bank182 SevenBitmap.checked182), (ofCompact SevenBitmap.row183 SevenBitmap.bank183 SevenBitmap.checked183), (ofCompact SevenBitmap.row184 SevenBitmap.bank184 SevenBitmap.checked184)]

private theorem alignedRows454 :
    localRows454.map SemanticReceipt.core = localKeys454.map (fun c => c % 2^36) := by rfl

private def localPlan454 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide), batch1[15]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[52]'(by decide), batch1[54]'(by decide),
  batch1[55]'(by decide), batch1[62]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide),
  batch2[19]'(by decide), batch2[20]'(by decide), batch2[27]'(by decide), batch2[29]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide),
  batch5[10]'(by decide), batch5[23]'(by decide), batch6[34]'(by decide), batch6[42]'(by decide), batch6[49]'(by decide), batch6[50]'(by decide),
  batch6[56]'(by decide), batch6[57]'(by decide), batch7[28]'(by decide), batch7[39]'(by decide), batch7[61]'(by decide), batch8[21]'(by decide),
  batch11[10]'(by decide), batch13[0]'(by decide), batch13[5]'(by decide), batch14[42]'(by decide), batch14[54]'(by decide), batch14[63]'(by decide),
  batch16[33]'(by decide), batch16[38]'(by decide), batch18[49]'(by decide), batch18[52]'(by decide), batch22[13]'(by decide), batch22[25]'(by decide),
  batch22[26]'(by decide), batch22[27]'(by decide), batch22[32]'(by decide), batch23[39]'(by decide), batch23[60]'(by decide), batch24[36]'(by decide),
  batch25[58]'(by decide), batch26[11]'(by decide), batch26[33]'(by decide), batch38[19]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide),
  batch55[39]'(by decide), batch56[8]'(by decide), batch56[42]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys454.contains
  exactCore := true

private def localIndex454 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩,
  ⟨5533131096591, 2, [3, 5, 8, 9], 16⟩, ⟨5533131096599, 3, [0, 3, 8, 9], 31⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433619763727, 3, [5, 6, 7, 8], 33⟩, ⟨4433620025871, 3, [3, 5, 7, 8], 29⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433636246295, 3, [3, 4, 8, 9], 29⟩, ⟨4433636278799, 3, [4, 5, 8, 9], 27⟩, ⟨4433636278807, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433636770319, 3, [5, 6, 7, 8], 39⟩, ⟨4433636770327, 3, [3, 4, 5, 8], 31⟩, ⟨4433653056015, 3, [3, 6, 7, 8], 35⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433686610447, 3, [3, 6, 7, 8], 31⟩,
  ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914468887, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442226180631, 2, [0, 3, 4, 6, 8], 23⟩,
  ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450799370775, 3, [0, 3, 7, 8], 27⟩, ⟨22025801351703, 3, [7, 8, 9], 23⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨4433619763767, 3, [5, 6, 7, 8], 33⟩, ⟨4433620025887, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433620025903, 3, [3, 5, 7, 8], 33⟩, ⟨4433620025911, 3, [3, 5, 7, 8], 30⟩, ⟨4433620026127, 3, [3, 5, 7, 8], 37⟩, ⟨4433623704087, 3, [3, 4, 7, 8], 33⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433628414487, 3, [3, 5, 7, 8], 26⟩,
  ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩, ⟨4433653056055, 3, [3, 6, 7, 8], 39⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4441139888663, 3, [4, 6, 7, 8], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708497375767, 3, [3, 7, 8, 9], 27⟩, ⟨4433636803079, 3, [1, 3, 5, 8], 35⟩, ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound454 : checkSeedIndex localPlan454 localIndex454 = true :=
  index_of_summary_map localPlan454 (by decide +kernel)

private def localTags454 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 395773015369000926883189310951795378434852150116837494828, 393186873606101703795196941766703761681768855828522602530,
  395581450503298815232198275671281463367520023786337734697, 3065036388862362857052744223633632371300307788455940150, 394234546579308110786211940666559252991622124641649295393, 395581450502943399849211868754411539203552801507301721136,
  1819864762097626364566892920615082629838704694611808311, 3831295851576018959288342646390428755272122105245270040, 393282670653590707982628336230294036004960369594111557673, 3256601254607680139049144347931887364840584201638449160,
  395198310449575152591909744843216571908642677950936514596, 3256601254607680139049144342970379946981235082936979480, 103349243628255824459501871397541923094534121729632305188, 2400557453487627242847135799056692665279761050230263826,
  392803758489405823461469181830952263606868994796868796442, 2490341791983227017628437837893593217775452059296862243, 4214425582865943753947872057650424778259874019039772703, 392899540922233876868964282142144397389078681020795715631,
  392324885695222738780290437023402643518353033436592214021, 383128271127726333902737777890333928093915853210718216, 3256601254607680139049144342970379946981235082668605486, 102774549030886074267435247084854703614435415947074666532,
  2400592529504632988238172727487090250648550834368548881, 395773015368621802645213816150766265947009291640570314778, 397497067006000185174924669567303785710454060152243949602, 3160818821779622307883271846162057882137283662319980570,
  102683216779801957503398933008106765095744577920380960802, 397592847977304302888217332495292371311131923403039048753, 1724076483106915375895404484429591032579538176687210686, 393091107249234139675416930912675265845534023793285529619,
  3448164658739854662753715032651121869919580636366376967, 1251144875547072449454342349899436738995658211233239043, 393282658870722986044191448823250768851039236362828185618, 3256601254607680139049144347931887364840584201638449160,
  392708003826045516084120680063607345898188875859876839460, 3448164658739854662753715032651046163324459491512877061, 3065036388862362878362256242972780649691975013481058307, 396826597283823471417794324788199097380523360108387893281,
  270851641368
]

private theorem localCoverage454 :
    indexedCliqueCoverage localPlan454 localIndex454 4433627890183 35183564481343 localTags454 = true := by decide +kernel

theorem localCovered454 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627890183 x) (upper : packedSubset x 35183564481343)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan454 localIndex454 localIndexSound454
    localCoverage454 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows454 kept (equal rfl ▸ correct) noClique absent

private def localKeys455 : List Nat := []

private def localRows455 : List SemanticReceipt := []

private theorem alignedRows455 :
    localRows455.map SemanticReceipt.core = localKeys455.map (fun c => c % 2^36) := by rfl

private def localPlan455 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[32]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch3[55]'(by decide), batch4[38]'(by decide),
  batch4[49]'(by decide), batch4[51]'(by decide), batch5[8]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch7[25]'(by decide),
  batch7[61]'(by decide), batch8[21]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[10]'(by decide), batch13[0]'(by decide),
  batch13[5]'(by decide), batch14[42]'(by decide), batch14[53]'(by decide), batch15[59]'(by decide), batch16[33]'(by decide), batch16[38]'(by decide),
  batch20[9]'(by decide), batch22[25]'(by decide), batch22[26]'(by decide), batch22[30]'(by decide), batch24[16]'(by decide), batch24[26]'(by decide),
  batch24[50]'(by decide), batch26[3]'(by decide), batch26[33]'(by decide), batch45[5]'(by decide), batch45[54]'(by decide), batch56[42]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys455.contains
  exactCore := true

private def localIndex455 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433619468983, 3, [0, 3, 8, 9], 36⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩,
  ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433686610447, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩,
  ⟨4437914468887, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450799370775, 3, [0, 3, 7, 8], 27⟩,
  ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433620025887, 3, [3, 5, 7, 8], 33⟩, ⟨4433620025903, 3, [3, 5, 7, 8], 33⟩, ⟨4433620025999, 3, [3, 5, 7, 8], 37⟩, ⟨4433627857815, 3, [0, 3, 8, 9], 25⟩, ⟨4433627890327, 3, [3, 7, 8, 9], 25⟩,
  ⟨4433632084631, 3, [3, 4, 5, 8], 39⟩, ⟨4433653023415, 3, [3, 5, 6, 8], 35⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4433620026039, 3, [3, 5, 7, 8], 41⟩, ⟨4433628414615, 3, [3, 5, 7, 8], 37⟩, ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound455 : checkSeedIndex localPlan455 localIndex455 = true :=
  index_of_summary_map localPlan455 (by decide +kernel)

private def localTags455 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 395964548080795883825247197934679254241829858844115796000, 3065036388862362857052744223633632371294396650736848932, 393761613509243073536573352569386895485862766829096796193,
  2969248110027757063383897408405693854016615709330247719, 393953149144531923235998505190838161820822879893941452832, 3065036388862362857052744223633632371286233824872173572, 392707993594887323969268381250864000613120699236792533025,
  3065036388862362857052744223633632370134438215875170336, 392707993594865023224069850627722464728827354211900588065, 2298771080231360411963252728277938890521672308865765407, 394623626174685126025862581957728512145191791453493919769,
  1724076483106915354918522561362704670807616790599962645, 393091105787732502344514012708990433129251004137352986643, 1819864762099018821269597611108171584157222795208953863, 392995323355061933998422066000881413203446863397828231192,
  1819864762097626385818962378017956368581589872339652649, 392995323354861227291635290392607591738993028144274407448, 26563297784744616634882922282543992868888
]

private theorem localCoverage455 :
    indexedCliqueCoverage localPlan455 localIndex455 4433627890311 35183564481471 localTags455 = true := by decide +kernel

theorem localCovered455 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627890311 x) (upper : packedSubset x 35183564481471)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan455 localIndex455 localIndexSound455
    localCoverage455 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows455 kept (equal rfl ▸ correct) noClique absent

private def localKeys456 : List Nat := []

private def localRows456 : List SemanticReceipt := []

private theorem alignedRows456 :
    localRows456.map SemanticReceipt.core = localKeys456.map (fun c => c % 2^36) := by rfl

private def localPlan456 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[31]'(by decide), batch0[32]'(by decide), batch0[33]'(by decide),
  batch0[37]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide),
  batch1[42]'(by decide), batch1[46]'(by decide), batch1[49]'(by decide), batch1[52]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide),
  batch4[37]'(by decide), batch4[54]'(by decide), batch5[7]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch6[41]'(by decide),
  batch7[25]'(by decide), batch7[28]'(by decide), batch7[61]'(by decide), batch8[21]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide),
  batch13[0]'(by decide), batch13[5]'(by decide), batch14[42]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch15[60]'(by decide),
  batch22[25]'(by decide), batch22[26]'(by decide), batch22[28]'(by decide), batch22[29]'(by decide), batch26[2]'(by decide), batch26[33]'(by decide),
  batch38[11]'(by decide), batch45[5]'(by decide), batch45[54]'(by decide), batch54[7]'(by decide), batch54[41]'(by decide), batch56[42]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys456.contains
  exactCore := true

private def localIndex456 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩,
  ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433619468911, 3, [1, 3, 8, 9], 39⟩, ⟨4433619501647, 3, [3, 7, 8, 9], 25⟩, ⟨4433619731023, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433636246095, 3, [3, 5, 6, 8], 31⟩,
  ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩, ⟨4433653056015, 3, [3, 6, 7, 8], 35⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433686610447, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩,
  ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914468887, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4433620025887, 3, [3, 5, 7, 8], 33⟩, ⟨4433620025903, 3, [3, 5, 7, 8], 33⟩, ⟨4433620025935, 3, [3, 5, 7, 8], 37⟩, ⟨4433615831639, 3, [3, 5, 7, 8], 31⟩, ⟨4433653023351, 3, [3, 5, 6, 8], 35⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩,
  ⟨4442213597783, 2, [3, 4, 6, 7, 8], 24⟩, ⟨4433620026039, 3, [3, 5, 7, 8], 41⟩, ⟨4433628414615, 3, [3, 5, 7, 8], 37⟩, ⟨4433615831671, 3, [3, 5, 7, 8], 37⟩, ⟨4433624220247, 3, [3, 5, 7, 8], 37⟩, ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound456 : checkSeedIndex localPlan456 localIndex456 = true :=
  index_of_summary_map localPlan456 (by decide +kernel)

private def localTags456 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 394815192501865190653326646464129497811458073089967915039, 2969248110027757063383897408405769615951107229727723561, 396156121715573325837880407086693418889263939783533592608,
  2490341791983227017628437837893517659909474212016623638, 394910944242668235890878932102119134680686632240725098527, 2969248110027757063383897408405769431484510913267437593, 394719408607067170654345384093794180582940088709318508576,
  2969248110027757063383897408405693855170100198252023831, 394719407145565533323442465890091213702661688510122098720, 1819864762097626364784643439009142771787174129281798166, 395581449040616622674493792500414221825991181123137896472,
  2298771080231360433288338152220032425021341678452936735, 395198320771675763549393224474395044758171029704244068377, 1819864762097626364566892445211048953730689756007370781, 393378454547920398019282161356819295317151751490609152024,
  1724076483106940216425110903240835380289674767944454154, 393569997490738356634624732321811410302584683209642475539, 287354607644006048077747723444409293580775891333484555, 3160818821779622307883271846162057882137265992555692036,
  396539239755050856310095643615237880689352853674143252514, 3256601254607680139049144342970379946981235082937765905, 393953184220928042670544162586347276247263352227971137572, 3160818821779622307883271846162057882137265992552943632,
  395964532004322475696465796854469139281937192179971915810, 3256601254607680139049144342970379946981235082936782850, 392516460882044232003123594279603785513998998305138540580, 304947597313
]

private theorem localCoverage456 :
    indexedCliqueCoverage localPlan456 localIndex456 4433627890247 35183564481535 localTags456 = true := by decide +kernel

theorem localCovered456 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627890247 x) (upper : packedSubset x 35183564481535)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan456 localIndex456 localIndexSound456
    localCoverage456 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows456 kept (equal rfl ▸ correct) noClique absent

private def localKeys457 : List Nat := []

private def localRows457 : List SemanticReceipt := []

private theorem alignedRows457 :
    localRows457.map SemanticReceipt.core = localKeys457.map (fun c => c % 2^36) := by rfl

private def localPlan457 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[33]'(by decide), batch0[36]'(by decide),
  batch0[37]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide),
  batch1[42]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[49]'(by decide), batch1[52]'(by decide), batch4[15]'(by decide),
  batch4[46]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch4[59]'(by decide), batch5[10]'(by decide), batch5[21]'(by decide),
  batch7[2]'(by decide), batch7[28]'(by decide), batch7[39]'(by decide), batch7[61]'(by decide), batch8[21]'(by decide), batch11[10]'(by decide),
  batch13[0]'(by decide), batch13[5]'(by decide), batch14[42]'(by decide), batch14[54]'(by decide), batch14[63]'(by decide), batch16[33]'(by decide),
  batch16[38]'(by decide), batch20[9]'(by decide), batch20[54]'(by decide), batch21[45]'(by decide), batch22[24]'(by decide), batch25[42]'(by decide),
  batch37[39]'(by decide), batch44[41]'(by decide), batch44[42]'(by decide), batch45[47]'(by decide), batch56[5]'(by decide), batch56[42]'(by decide),
  batch57[0]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys457.contains
  exactCore := true

private def localIndex457 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619472911, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433619472951, 3, [3, 4, 8, 9], 28⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619505687, 3, [3, 7, 8, 9], 32⟩, ⟨4433619763727, 3, [5, 6, 7, 8], 33⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4433653056015, 3, [3, 6, 7, 8], 35⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433686610447, 3, [3, 6, 7, 8], 31⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩,
  ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914468887, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442226180631, 2, [0, 3, 4, 6, 8], 23⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩,
  ⟨4450799370775, 3, [0, 3, 7, 8], 27⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩, ⟨4433619513879, 3, [3, 4, 7, 8], 47⟩, ⟨4433619997199, 3, [3, 4, 5, 8], 41⟩, ⟨4433648865815, 3, [3, 6, 7, 8], 39⟩,
  ⟨4442205245975, 3, [3, 4, 7, 8], 41⟩, ⟨4433615311519, 3, [3, 4, 5, 8], 35⟩, ⟨4433615311535, 3, [3, 4, 5, 8], 35⟩, ⟨4433627894423, 3, [3, 4, 5, 8], 35⟩, ⟨4433619763727, 3, [4, 5, 7, 8], 39⟩, ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433627898503, 3, [3, 4, 7, 8], 40⟩
]

private theorem localIndexSound457 : checkSeedIndex localPlan457 localIndex457 = true :=
  index_of_summary_map localPlan457 (by decide +kernel)

private def localTags457 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 394910973473169308706979235450206687627815838106578321439, 395581418349082244850615114799925077124790702120382304297, 2394559359065967566777468007550588841917046322699767839,
  395102536877301480848494354864062109085466111450952957978, 2298771080231360411963249405665083540496648136498417691, 393282670653568407577644590032694370503956708974749417497, 393857347621550969027881665365801800227462320442262163465,
  1819864762099020522785278707593710698574510330624020493, 393378454547942698764480691979960831035424399852115132440, 392797815933005318486713183262476694085044867983227817994, 1245160025940779460566010840299302484220984310146863120,
  392324852080685080169523318338651491043843563723328520210, 3256601254607680139049144347923424736530455124826066957, 392899562845092956517628264951530726722546154404156080164, 2969248110027757063383897408405693854028420031537414207,
  396251904148379081562718281197372144552567661889471971360, 395294103204013203284867857624758148612018153897613459481, 2490341791983227017628437842863487889400209533172387869, 394910973473147004558951843320818355670709741043536887839,
  2394559359065967566777140790246541221406545757442281513, 393186888220718049681907550379412940581296469538930360346, 393570020874786854674269954203910269481385646066337648668, 2298771080231360433236415579768243220476609881250402315,
  396826566591820775562593075236120925663446512698469777433, 393857346160049331696978747162116967511179300786329620489, 1724076483108309853159661139445202910086786034592059405, 393569997490760657379823262944952946020857331571148455955,
  3448164658739854662753715032651121740790120337767337995, 6040196364068451038749188363926597172006705741426593796, 2394559359065967566777140790246541699871204295294779400, 393091107249413931287972594234734560423524147635064602650,
  383128271127739583548745883898837419073473060577742876, 2490341791983227017628437837893517658774004275953860654, 395006723753295844185963851346987722372086179334176374815, 395868803555486739742378900394196061721905373158528454680,
  78
]

private theorem localCoverage457 :
    indexedCliqueCoverage localPlan457 localIndex457 4433627894279 35183564485567 localTags457 = true := by decide +kernel

theorem localCovered457 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627894279 x) (upper : packedSubset x 35183564485567)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan457 localIndex457 localIndexSound457
    localCoverage457 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows457 kept (equal rfl ▸ correct) noClique absent

private def localKeys458 : List Nat := []

private def localRows458 : List SemanticReceipt := []

private theorem alignedRows458 :
    localRows458.map SemanticReceipt.core = localKeys458.map (fun c => c % 2^36) := by rfl

private def localPlan458 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[33]'(by decide), batch0[36]'(by decide), batch0[37]'(by decide),
  batch0[41]'(by decide), batch1[4]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide),
  batch1[46]'(by decide), batch1[49]'(by decide), batch1[52]'(by decide), batch4[15]'(by decide), batch4[49]'(by decide), batch5[7]'(by decide),
  batch6[41]'(by decide), batch7[2]'(by decide), batch7[28]'(by decide), batch8[21]'(by decide), batch21[45]'(by decide), batch22[24]'(by decide),
  batch31[39]'(by decide), batch44[38]'(by decide), batch44[39]'(by decide), batch44[40]'(by decide), batch44[42]'(by decide), batch45[46]'(by decide),
  batch56[42]'(by decide), batch57[0]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys458.contains
  exactCore := true

private def localIndex458 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619472911, 3, [3, 4, 8, 9], 27⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619731023, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433636246095, 3, [3, 5, 6, 8], 31⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4433653056015, 3, [3, 6, 7, 8], 35⟩, ⟨4433686610447, 3, [3, 6, 7, 8], 31⟩, ⟨4433619513879, 3, [3, 4, 7, 8], 47⟩, ⟨4433619997199, 3, [3, 4, 5, 8], 41⟩,
  ⟨4433632055887, 3, [3, 5, 6, 8], 35⟩, ⟨4433615311455, 3, [3, 4, 5, 8], 35⟩, ⟨4433619505775, 3, [3, 4, 5, 8], 29⟩, ⟨4433615311479, 3, [3, 4, 5, 8], 35⟩, ⟨4433615311535, 3, [3, 4, 5, 8], 35⟩, ⟨4433623700055, 3, [3, 4, 5, 8], 35⟩,
  ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩, ⟨4433627898503, 3, [3, 4, 7, 8], 40⟩
]

private theorem localIndexSound458 : checkSeedIndex localPlan458 localIndex458 = true :=
  index_of_summary_map localPlan458 (by decide +kernel)

private def localTags458 : Array Nat :=
  #[
  2298771080231360411963249405677097387244750771004637191, 393186888220740350767325818377935645991047124402308775961, 2394559359065967566777465313767675914711186975006986248, 287435080416878693676504757959547142776584467304284186,
  1819864762097626364566892445223062063769252356785307652, 393282672115092341208968581998919105631870697414497730584, 394713401743903314331688534143537090415249662371376402462, 389133671895153786019994431224085314180680099228880918,
  3448164658739854662753715032651046163324459491512877061, 392420628758361207204338163524727166907666526288676196352, 1309739957582231765005
]

private theorem localCoverage458 :
    indexedCliqueCoverage localPlan458 localIndex458 4433627894343 35183564485631 localTags458 = true := by decide +kernel

theorem localCovered458 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627894343 x) (upper : packedSubset x 35183564485631)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan458 localIndex458 localIndexSound458
    localCoverage458 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows458 kept (equal rfl ▸ correct) noClique absent

private def localKeys459 : List Nat := []

private def localRows459 : List SemanticReceipt := []

private theorem alignedRows459 :
    localRows459.map SemanticReceipt.core = localKeys459.map (fun c => c % 2^36) := by rfl

private def localPlan459 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch0[37]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch4[49]'(by decide),
  batch4[51]'(by decide), batch4[58]'(by decide), batch5[8]'(by decide), batch5[10]'(by decide), batch5[21]'(by decide), batch5[60]'(by decide),
  batch5[61]'(by decide), batch5[63]'(by decide), batch7[61]'(by decide), batch10[53]'(by decide), batch10[55]'(by decide), batch11[10]'(by decide),
  batch13[0]'(by decide), batch13[5]'(by decide), batch14[42]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide), batch16[33]'(by decide),
  batch16[38]'(by decide), batch20[9]'(by decide), batch20[12]'(by decide), batch20[54]'(by decide), batch21[8]'(by decide), batch21[36]'(by decide),
  batch21[37]'(by decide), batch21[38]'(by decide), batch21[39]'(by decide), batch21[40]'(by decide), batch22[13]'(by decide), batch23[10]'(by decide),
  batch23[37]'(by decide), batch23[60]'(by decide), batch24[51]'(by decide), batch25[42]'(by decide), batch26[11]'(by decide), batch26[26]'(by decide),
  batch26[33]'(by decide), batch38[19]'(by decide), batch44[18]'(by decide), batch44[37]'(by decide), batch45[31]'(by decide), batch45[44]'(by decide),
  batch45[45]'(by decide), batch54[21]'(by decide), batch54[22]'(by decide), batch55[53]'(by decide), batch55[54]'(by decide), batch55[55]'(by decide),
  batch56[3]'(by decide), batch56[5]'(by decide), batch56[61]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys459.contains
  exactCore := true

private def localIndex459 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩,
  ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619503631, 3, [3, 6, 7, 8], 31⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433619763727, 3, [5, 6, 7, 8], 33⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩,
  ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914468887, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩,
  ⟨4450799370775, 3, [0, 3, 7, 8], 27⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615317527, 3, [3, 4, 7, 8], 39⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩, ⟨4433615833623, 3, [3, 5, 7, 8], 33⟩, ⟨4433619503647, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433619503663, 3, [3, 6, 7, 8], 35⟩, ⟨4433619503671, 3, [3, 6, 7, 8], 27⟩, ⟨4433619503695, 3, [3, 6, 7, 8], 35⟩, ⟨4433619503759, 3, [3, 6, 7, 8], 35⟩, ⟨4433619763767, 3, [5, 6, 7, 8], 33⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩,
  ⟨4433623697943, 3, [3, 7, 8, 9], 25⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩, ⟨4433648865815, 3, [3, 6, 7, 8], 39⟩, ⟨4433653056055, 3, [3, 6, 7, 8], 39⟩, ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩,
  ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4441139888663, 3, [4, 6, 7, 8], 33⟩, ⟨4433615309495, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309431, 3, [3, 4, 5, 8], 39⟩, ⟨4433623702039, 3, [3, 6, 7, 8], 27⟩, ⟨4433627892311, 3, [3, 6, 7, 8], 27⟩,
  ⟨4433627892375, 3, [3, 6, 7, 8], 25⟩, ⟨4433623702103, 3, [3, 4, 5, 8], 39⟩, ⟨4433623702167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309407, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309471, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309487, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433623698031, 3, [3, 6, 7, 8], 39⟩, ⟨4433619763727, 3, [4, 5, 7, 8], 39⟩, ⟨4433619479111, 3, [3, 4, 6, 8], 41⟩
]

private theorem localIndexSound459 : checkSeedIndex localPlan459 localIndex459 = true :=
  index_of_summary_map localPlan459 (by decide +kernel)

private def localTags459 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 394144746163603167402191470075537123484288737175299293209, 2394559359065967566777466977583267322893918985494859793, 478910793983901038611485018837542974305910427930787866,
  4405930526062903486194853348929355182106798649905381389, 3448164658739854662753715032651046163324459491512877061, 392899584767729024630913345943712831253876114231123775524, 393665803307906212586752386627846876893596465969199448077,
  392420635974613354771979812030432877912558130416834711592, 1245159935487556992208201850725429703602321196218191881, 393953149144888749429901435004278453319715257096959361042, 6040229886526336106230348486971623317174338636294524942,
  3065036388862362857052744223633632370134420816694345731, 393091133556465714197889469048852175559880155938703933473, 287354606081584588117517662619431839975559967586127878, 393761628033204112423863705739444407696457205297785470980,
  6040229886526335765947981645234725926245570652798521358, 3065036388862362857052744223633632370134420816694345731, 478910794875920297674719478485084984163327906724122671, 1724076483106929646393377957452220731276142933595000864,
  393378495469943945963368714080719834353221028129814347795, 670475569722028812765646079842955733993896220085719068, 2969248110027757063383897408405693854028420031537414152, 2298771080231360433340261913043484809591238104754229294,
  394910945704794303615252173995357670879059847749809340441, 484935103666068277645361238601104380980769462277115909, 2490341791983227017628437837893518433516408450907574301, 1251147798617235735592247887229910349517973025078640671,
  393953147683364805568999748521498206007791262739461242898, 2298771080231360411963249405648158376104216281901109262, 394815192410118518519549180993087338171348228697147969543, 397107914426908833931243798204112897665466619692331827263,
  397497063990960329712586799900689601697316650195863601215, 395677225536360492973655898177115558413969353814385426437, 1245159934552334803374603732889867406967963000064249910, 1881589023961718984736
]

private theorem localCoverage459 :
    indexedCliqueCoverage localPlan459 localIndex459 4433627892231 35183564487679 localTags459 = true := by decide +kernel

theorem localCovered459 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627892231 x) (upper : packedSubset x 35183564487679)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan459 localIndex459 localIndexSound459
    localCoverage459 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows459 kept (equal rfl ▸ correct) noClique absent

private def localKeys460 : List Nat := []

private def localRows460 : List SemanticReceipt := []

private theorem alignedRows460 :
    localRows460.map SemanticReceipt.core = localKeys460.map (fun c => c % 2^36) := by rfl

private def localPlan460 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[27]'(by decide), batch0[37]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide), batch4[49]'(by decide), batch4[56]'(by decide),
  batch4[58]'(by decide), batch5[7]'(by decide), batch5[10]'(by decide), batch6[41]'(by decide), batch7[28]'(by decide), batch8[21]'(by decide),
  batch20[12]'(by decide), batch21[28]'(by decide), batch21[29]'(by decide), batch21[30]'(by decide), batch21[31]'(by decide), batch21[32]'(by decide),
  batch21[33]'(by decide), batch21[35]'(by decide), batch21[39]'(by decide), batch21[43]'(by decide), batch21[44]'(by decide), batch22[22]'(by decide),
  batch23[10]'(by decide), batch24[27]'(by decide), batch24[51]'(by decide), batch44[35]'(by decide), batch44[44]'(by decide), batch46[0]'(by decide),
  batch54[36]'(by decide), batch54[37]'(by decide), batch55[55]'(by decide), batch55[56]'(by decide), batch55[63]'(by decide), batch56[3]'(by decide),
  batch56[4]'(by decide), batch57[0]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys460.contains
  exactCore := true

private def localIndex460 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619502607, 3, [3, 6, 7, 8], 25⟩,
  ⟨4433619503631, 3, [3, 6, 7, 8], 31⟩, ⟨4433619731023, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433619763727, 3, [5, 6, 7, 8], 33⟩, ⟨4433636246095, 3, [3, 5, 6, 8], 31⟩, ⟨4433653056015, 3, [3, 6, 7, 8], 35⟩, ⟨4433686610447, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433615317527, 3, [3, 4, 7, 8], 39⟩, ⟨4433619502623, 3, [3, 6, 7, 8], 35⟩, ⟨4433619502639, 3, [3, 6, 7, 8], 35⟩, ⟨4433619502647, 3, [3, 6, 7, 8], 35⟩, ⟨4433619502671, 3, [3, 6, 7, 8], 29⟩, ⟨4433615308375, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433619502735, 3, [3, 6, 7, 8], 35⟩, ⟨4433619502863, 3, [3, 6, 7, 8], 31⟩, ⟨4433619503695, 3, [3, 6, 7, 8], 35⟩, ⟨4433619506703, 3, [3, 6, 7, 8], 31⟩, ⟨4433619510807, 3, [3, 4, 7, 8], 39⟩, ⟨4433619994127, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433627891223, 3, [3, 6, 7, 8], 35⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩, ⟨4433619502927, 3, [3, 6, 7, 8], 35⟩, ⟨4433619506767, 3, [3, 6, 7, 8], 35⟩, ⟨4433636279815, 3, [3, 4, 6, 8], 35⟩,
  ⟨4433623697047, 3, [3, 6, 7, 8], 39⟩, ⟨4433623696983, 3, [3, 6, 7, 8], 39⟩, ⟨4433615309487, 3, [3, 4, 5, 8], 39⟩, ⟨4433615308463, 3, [3, 4, 5, 8], 39⟩, ⟨4433619764743, 3, [3, 4, 7, 8], 39⟩, ⟨4433623698031, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433619502703, 3, [3, 6, 7, 8], 39⟩, ⟨4433627898503, 3, [3, 4, 7, 8], 40⟩
]

private theorem localIndexSound460 : checkSeedIndex localPlan460 localIndex460 = true :=
  index_of_summary_map localPlan460 (by decide +kernel)

private def localTags460 : Array Nat :=
  #[
  1245159934552326636597797630366744285957663612388245515, 393282670653323094956789982889021175615442307252627898386, 394713449973435020304424657055898933017164844911002325021, 393564018487786726015795235778262611286357060641844690948,
  287435080149269751361311590904642868958958901057290303, 766258002685267876057193958858235964409367464577466372, 393851390540609594220891309896403725426545241546727620611, 4405930526062903486111776599173455108489169687166914570,
  4405930526062884749646581587468783578373961976098590751, 383128269899792550894314205985098517331700392868974622, 393665779923657005139271985486333637606796640780784566318, 389116133607896872781839321873524788998542141137158149,
  393659811150814044258481073315314494886662990504416575493, 389154041997935160307549033149004462168729660984459372, 478910794540029933995655131064360684402345673063792645, 4405930526062884749282800017523232560994712182997516301,
  383128269899824537733087044479682353494339612775288863, 574703368096757100387831770938721632299663172524965934, 392893572058424783186046947950607314858792426020851417095, 394713390052804521375713805434007488748982819074127433728,
  392324882862894290692813751834897050109988404464320446477, 287354607331797656971424991885842538165564484005990434, 383128271127735159877974960980129515018541044167737348, 670580888269414597942710255498751329077347284605075502,
  6040232809529611469951315805084283225744857210130989064, 395288075971729174457173940697862067827281229348438540291, 373668642893
]

private theorem localCoverage460 :
    indexedCliqueCoverage localPlan460 localIndex460 4433627891207 35183564488703 localTags460 = true := by decide +kernel

theorem localCovered460 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627891207 x) (upper : packedSubset x 35183564488703)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan460 localIndex460 localIndexSound460
    localCoverage460 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows460 kept (equal rfl ▸ correct) noClique absent

private def localKeys461 : List Nat := [4433628021263, 4433628021271, 4433628021279, 4433628021295, 4433628021303, 4433628021527, 4433628021559]

private def localRows461 : List SemanticReceipt := [(ofCompact SevenBitmap.row207 SevenBitmap.bank207 SevenBitmap.checked207), (ofCompact SevenBitmap.row208 SevenBitmap.bank208 SevenBitmap.checked208), (ofCompact SevenBitmap.row209 SevenBitmap.bank209 SevenBitmap.checked209), (ofCompact SevenBitmap.row210 SevenBitmap.bank210 SevenBitmap.checked210), (ofCompact SevenBitmap.row211 SevenBitmap.bank211 SevenBitmap.checked211), (ofCompact SevenBitmap.row212 SevenBitmap.bank212 SevenBitmap.checked212), (ofCompact SevenBitmap.row213 SevenBitmap.bank213 SevenBitmap.checked213)]

private theorem alignedRows461 :
    localRows461.map SemanticReceipt.core = localKeys461.map (fun c => c % 2^36) := by rfl

private def localPlan461 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide),
  batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[52]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide),
  batch1[62]'(by decide), batch2[6]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide),
  batch2[27]'(by decide), batch2[29]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[10]'(by decide), batch5[23]'(by decide),
  batch6[19]'(by decide), batch6[49]'(by decide), batch6[50]'(by decide), batch6[56]'(by decide), batch6[57]'(by decide), batch7[28]'(by decide),
  batch7[39]'(by decide), batch7[44]'(by decide), batch7[61]'(by decide), batch8[21]'(by decide), batch11[10]'(by decide), batch12[50]'(by decide),
  batch13[0]'(by decide), batch13[5]'(by decide), batch14[42]'(by decide), batch14[54]'(by decide), batch14[63]'(by decide), batch16[33]'(by decide),
  batch16[38]'(by decide), batch18[49]'(by decide), batch18[52]'(by decide), batch22[13]'(by decide), batch22[25]'(by decide), batch22[26]'(by decide),
  batch22[27]'(by decide), batch22[32]'(by decide), batch23[39]'(by decide), batch23[60]'(by decide), batch24[36]'(by decide), batch25[58]'(by decide),
  batch26[11]'(by decide), batch26[33]'(by decide), batch36[19]'(by decide), batch38[19]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide),
  batch55[39]'(by decide), batch55[40]'(by decide), batch56[5]'(by decide), batch56[8]'(by decide), batch56[42]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys461.contains
  exactCore := true

private def localIndex461 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩,
  ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨5533131096591, 2, [3, 5, 8, 9], 16⟩,
  ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619763727, 3, [5, 6, 7, 8], 33⟩, ⟨4433620025871, 3, [3, 5, 7, 8], 29⟩,
  ⟨4433632183063, 3, [4, 5, 8, 9], 24⟩, ⟨4433636278799, 3, [4, 5, 8, 9], 27⟩, ⟨4433636278807, 3, [4, 5, 8, 9], 27⟩, ⟨4433636770319, 3, [5, 6, 7, 8], 39⟩, ⟨4433636770327, 3, [3, 4, 5, 8], 31⟩, ⟨4433653056015, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433686610447, 3, [3, 6, 7, 8], 31⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩,
  ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914468887, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442226180631, 2, [0, 3, 4, 6, 8], 23⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩,
  ⟨4450799370775, 3, [0, 3, 7, 8], 27⟩, ⟨22025801351703, 3, [7, 8, 9], 23⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨4433619763767, 3, [5, 6, 7, 8], 33⟩, ⟨4433620025887, 3, [3, 5, 7, 8], 33⟩, ⟨4433620025903, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433620025911, 3, [3, 5, 7, 8], 30⟩, ⟨4433620026127, 3, [3, 5, 7, 8], 37⟩, ⟨4433623704087, 3, [3, 4, 7, 8], 33⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433628414487, 3, [3, 5, 7, 8], 26⟩, ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433653056055, 3, [3, 6, 7, 8], 39⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4441139888663, 3, [4, 6, 7, 8], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708497375767, 3, [3, 7, 8, 9], 27⟩, ⟨4708497375759, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4433619763727, 3, [4, 5, 7, 8], 39⟩, ⟨4433636803079, 3, [1, 3, 5, 8], 35⟩, ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound461 : checkSeedIndex localPlan461 localIndex461 = true :=
  index_of_summary_map localPlan461 (by decide +kernel)

private def localTags461 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 395581451964891053104709232369550132125994666748124598315, 393091092634730683505953953208082260202974739548868120608,
  395868816709425198705236581524126917210314382745264263208, 2490341791983227017628437842899755903797728857485742114, 4214425582865943753947872057650424778259874019039772703, 395773015368666401073126692993554844002214723348625227823,
  389139518304527334023415723324673589296500803570241570, 3448164658739854662753715032651046163324459491512877061, 393948711958144809948878422213519197242474173660223897637, 2490341883439981658525848064636902154113641248256233531,
  395485622762873252130813079241963410638452761401319489567, 2298771080231360433220838689176922775721579609209704477, 3927078284404075429324747538668223777602414632341471257, 392995324816585891832288190175383068903647704890087309355,
  3448164658739854662753715032651121814578785460989267974, 484895643567888178112511574507850236911143466524282905, 3543948553069548463693038366298161444731910337900707853, 397880164516101970439182504038564287941002534004871069734,
  2969248110029152582706111383065511433988399586165264444, 395102539799680334985054853658956973398115341655175397408, 2298771080231360411963252728277938890521672317457010734, 3927078284404075429324747538668223777602414632341471257,
  396251864687455770828282915644936475923698643137437892651, 3448164658739854662753715032651122294193850031311884327, 2969248110027757084708986239133388262601123148559552536, 1251169721677031618944086605942885554177932149626306592,
  3639730985919905678927973802494165374348972149657763858, 398071787909372531423809893864837751412629960127106514983, 2490341791983285227368077966712318991433883407620247563, 2298771080231360411963249405666292706135211726740656176,
  392803758489405823801709686492291672266517021039003303961, 393186876437917230659641133930369041810780063125689405444, 1819864762099019501938178657836618732340498085146136583, 392899540922256178273589384187061222699813065114991001624,
  392510473019092964325770993194886011113117480319199744056, 1245160025873890836301442203341672251711286375478661129, 392324847696180168176814563727596992894994504755530891282, 3256601254607680139049144347928260532041226742562951175,
  392612262315241003453592335894966065074458566694717751332, 63
]

private theorem localCoverage461 :
    indexedCliqueCoverage localPlan461 localIndex461 4433628021255 35183564612415 localTags461 = true := by decide +kernel

theorem localCovered461 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433628021255 x) (upper : packedSubset x 35183564612415)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan461 localIndex461 localIndexSound461
    localCoverage461 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows461 kept (equal rfl ▸ correct) noClique absent

private def localKeys462 : List Nat := []

private def localRows462 : List SemanticReceipt := []

private theorem alignedRows462 :
    localRows462.map SemanticReceipt.core = localKeys462.map (fun c => c % 2^36) := by rfl

private def localPlan462 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[32]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch4[38]'(by decide), batch4[49]'(by decide),
  batch4[51]'(by decide), batch5[8]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch7[25]'(by decide), batch7[28]'(by decide),
  batch7[61]'(by decide), batch8[21]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[10]'(by decide), batch12[49]'(by decide),
  batch12[50]'(by decide), batch13[0]'(by decide), batch13[5]'(by decide), batch14[42]'(by decide), batch14[53]'(by decide), batch16[33]'(by decide),
  batch16[38]'(by decide), batch20[9]'(by decide), batch22[25]'(by decide), batch22[26]'(by decide), batch22[30]'(by decide), batch24[16]'(by decide),
  batch24[26]'(by decide), batch24[50]'(by decide), batch26[3]'(by decide), batch26[33]'(by decide), batch45[5]'(by decide), batch45[54]'(by decide),
  batch56[59]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys462.contains
  exactCore := true

private def localIndex462 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433619468983, 3, [0, 3, 8, 9], 36⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩,
  ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩, ⟨4433653056015, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433686610447, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914468887, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩,
  ⟨4450799370775, 3, [0, 3, 7, 8], 27⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433620025887, 3, [3, 5, 7, 8], 33⟩, ⟨4433620025903, 3, [3, 5, 7, 8], 33⟩, ⟨4433620025999, 3, [3, 5, 7, 8], 37⟩, ⟨4433627857815, 3, [0, 3, 8, 9], 25⟩,
  ⟨4433627890327, 3, [3, 7, 8, 9], 25⟩, ⟨4433632084631, 3, [3, 4, 5, 8], 39⟩, ⟨4433653023415, 3, [3, 5, 6, 8], 35⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4433620026039, 3, [3, 5, 7, 8], 41⟩, ⟨4433628414615, 3, [3, 5, 7, 8], 37⟩,
  ⟨4433619608079, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound462 : checkSeedIndex localPlan462 localIndex462 = true :=
  index_of_summary_map localPlan462 (by decide +kernel)

private def localTags462 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 396060329052100002559469713138698307680523387562700636192, 3065036388862362857052744223633632371294678121418657829, 393665833999440592813839258836051855339413913882186612769,
  2969248110027757063383897408405693854016615705035477032, 393857368173227805182351108501641267496846708698804977696, 3065036388862362857052744223633632371286233824872239108, 392707992133385686638453732093774259966522698018456731681,
  3065036388862362857052744223633632370134438215875170337, 392707992133363385893255201470632724082229352993564786721, 2298771080231360411963252728277938890521672308865765408, 394623629097710701432872141285098248123659009623194206233,
  1724076483106915354918522482133333249170127170909114389, 393091105787732502344514012708990433129251004137352986643, 1819864762099018821269597690336334079974816315044466695, 392995323355061933998422066000881413203446863397828231192,
  1819864762097626386031846549220302152990569480187088919, 392995323354861227291635290392607591738993028144274407448, 26563453553650376306489237041321393590295
]

private theorem localCoverage462 :
    indexedCliqueCoverage localPlan462 localIndex462 4433628021383 35183564612543 localTags462 = true := by decide +kernel

theorem localCovered462 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433628021383 x) (upper : packedSubset x 35183564612543)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan462 localIndex462 localIndexSound462
    localCoverage462 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows462 kept (equal rfl ▸ correct) noClique absent

private def localKeys463 : List Nat := []

private def localRows463 : List SemanticReceipt := []

private theorem alignedRows463 :
    localRows463.map SemanticReceipt.core = localKeys463.map (fun c => c % 2^36) := by rfl

private def localPlan463 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[31]'(by decide), batch0[32]'(by decide), batch0[33]'(by decide),
  batch0[37]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide),
  batch1[42]'(by decide), batch1[46]'(by decide), batch1[49]'(by decide), batch1[52]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide),
  batch4[37]'(by decide), batch4[49]'(by decide), batch4[54]'(by decide), batch5[7]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide),
  batch6[41]'(by decide), batch7[25]'(by decide), batch7[28]'(by decide), batch7[61]'(by decide), batch8[21]'(by decide), batch10[52]'(by decide),
  batch10[53]'(by decide), batch12[49]'(by decide), batch12[50]'(by decide), batch13[0]'(by decide), batch13[5]'(by decide), batch14[42]'(by decide),
  batch14[53]'(by decide), batch14[54]'(by decide), batch15[60]'(by decide), batch22[25]'(by decide), batch22[26]'(by decide), batch22[28]'(by decide),
  batch26[2]'(by decide), batch26[33]'(by decide), batch36[19]'(by decide), batch38[11]'(by decide), batch45[5]'(by decide), batch45[54]'(by decide),
  batch51[51]'(by decide), batch54[7]'(by decide), batch54[41]'(by decide), batch56[19]'(by decide), batch56[58]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys463.contains
  exactCore := true

private def localIndex463 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩,
  ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433619468911, 3, [1, 3, 8, 9], 39⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619501647, 3, [3, 7, 8, 9], 25⟩, ⟨4433619731023, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433636246095, 3, [3, 5, 6, 8], 31⟩, ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩, ⟨4433653056015, 3, [3, 6, 7, 8], 35⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433686610447, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914468887, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433620025887, 3, [3, 5, 7, 8], 33⟩, ⟨4433620025903, 3, [3, 5, 7, 8], 33⟩, ⟨4433620025935, 3, [3, 5, 7, 8], 37⟩,
  ⟨4433653023351, 3, [3, 5, 6, 8], 35⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4442213597783, 2, [3, 4, 6, 7, 8], 24⟩, ⟨4433620026039, 3, [3, 5, 7, 8], 41⟩, ⟨4433628414615, 3, [3, 5, 7, 8], 37⟩,
  ⟨4437910372975, 3, [3, 5, 7, 8], 39⟩, ⟨4433615831671, 3, [3, 5, 7, 8], 37⟩, ⟨4433624220247, 3, [3, 5, 7, 8], 37⟩, ⟨4433636278855, 3, [3, 5, 6, 8], 39⟩, ⟨4433619608135, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound463 : checkSeedIndex localPlan463 localIndex463 = true :=
  index_of_summary_map localPlan463 (by decide +kernel)

private def localTags463 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 394910974934737849294335230879826826879544622809847169055, 2969248110027757063383897408405769615951107276972429355, 396347685119705501042139327182989058387574376756169211936,
  2490341791983227017628437837893517659909474212016885783, 395006725213972353944526328791317237930482418065036279839, 2969248110027757063383897408405769431484792401129115674, 394815191039872938969625641982337519231434361967579562016,
  2969248110027757063383897408405693855170100202547187763, 394815189578371296874769586885496063863911457723628191776, 1819864762097626364784643439009142771787174129281994775, 395868796339033888828144737179059402946768753676344950808,
  2298771080231360433288338152224868146747107223109767200, 395389887098855813884992364333267938709790376146832588825, 1819864762097626364566892682895536570310960315044139038, 393378454547920398019282161356819295317151751490609152024,
  1724076483106940216425110982472625188521971792151646252, 393569997490738356634624732321811410302584683209642475539, 287354607644021701066626482755750124401045898251997195, 3160818821779622307883271846162057882137265992555692036,
  396826584130509449632625372588281580480704910455879237666, 3256601254607680139049144342970379946981235082937765905, 393953188605455256089021374038510561215827063044267245604, 3160818821779622307883271846162057882137265992552943635,
  396251874918257130942888886129931234235064051023078490146, 3256601254607680139049144342970379946981235082936782850, 392516466728050782007305193233059235320394988221939056676, 304947597364
]

private theorem localCoverage463 :
    indexedCliqueCoverage localPlan463 localIndex463 4433628021319 35183564612607 localTags463 = true := by decide +kernel

theorem localCovered463 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433628021319 x) (upper : packedSubset x 35183564612607)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan463 localIndex463 localIndexSound463
    localCoverage463 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows463 kept (equal rfl ▸ correct) noClique absent

private def localKeys464 : List Nat := []

private def localRows464 : List SemanticReceipt := []

private theorem alignedRows464 :
    localRows464.map SemanticReceipt.core = localKeys464.map (fun c => c % 2^36) := by rfl

private def localPlan464 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[21]'(by decide), batch0[33]'(by decide), batch0[36]'(by decide), batch0[37]'(by decide), batch1[15]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[52]'(by decide), batch4[46]'(by decide),
  batch4[49]'(by decide), batch4[51]'(by decide), batch4[59]'(by decide), batch5[10]'(by decide), batch5[21]'(by decide), batch7[28]'(by decide),
  batch7[44]'(by decide), batch7[61]'(by decide), batch8[21]'(by decide), batch11[10]'(by decide), batch12[50]'(by decide), batch12[53]'(by decide),
  batch13[0]'(by decide), batch13[5]'(by decide), batch14[42]'(by decide), batch14[54]'(by decide), batch14[60]'(by decide), batch14[63]'(by decide),
  batch16[33]'(by decide), batch16[38]'(by decide), batch20[9]'(by decide), batch20[24]'(by decide), batch20[25]'(by decide), batch20[54]'(by decide),
  batch21[45]'(by decide), batch22[4]'(by decide), batch22[24]'(by decide), batch25[42]'(by decide), batch36[19]'(by decide), batch37[39]'(by decide),
  batch44[43]'(by decide), batch45[47]'(by decide), batch56[5]'(by decide), batch56[42]'(by decide), batch56[59]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys464.contains
  exactCore := true

private def localIndex464 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619472911, 3, [3, 4, 8, 9], 27⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433619472951, 3, [3, 4, 8, 9], 28⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619505687, 3, [3, 7, 8, 9], 32⟩, ⟨4433619763727, 3, [5, 6, 7, 8], 33⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433653056015, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433686610447, 3, [3, 6, 7, 8], 31⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩,
  ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914468887, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442221986583, 2, [1, 3, 4, 6, 8], 23⟩, ⟨4442226180631, 2, [0, 3, 4, 6, 8], 23⟩,
  ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450799370775, 3, [0, 3, 7, 8], 27⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615409823, 3, [3, 4, 5, 8], 35⟩, ⟨4433615409839, 3, [3, 4, 5, 8], 35⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩,
  ⟨4433619513879, 3, [3, 4, 7, 8], 47⟩, ⟨4433619604111, 3, [3, 4, 5, 8], 35⟩, ⟨4433619997199, 3, [3, 4, 5, 8], 41⟩, ⟨4433648865815, 3, [3, 6, 7, 8], 39⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4442205245975, 3, [3, 4, 7, 8], 41⟩,
  ⟨4433619505847, 3, [3, 4, 5, 8], 35⟩, ⟨4433627894423, 3, [3, 4, 5, 8], 35⟩, ⟨4433619763727, 3, [4, 5, 7, 8], 39⟩, ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩, ⟨4433619608079, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound464 : checkSeedIndex localPlan464 localIndex464 = true :=
  index_of_summary_map localPlan464 (by decide +kernel)

private def localTags464 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 394144714010544859328680142916780985477306562088341078047, 395102506185053465545886971888947197679872495842659733543, 2394559359065967566777467769862474392531507179752329241,
  394336280337724906261294653230239288969599333471581306906, 2298771080231360411963249405656621004417143186309713939, 392899540922233880271746091226111933316051998179675734041, 393282658870722986044191448823250768851039253925217964037,
  1819864762099019842184198629241043395764911433037844488, 392995323355084234743620596624022948921719511759334211608, 392606253990397082379418389884082905437090273758781181997, 1245160025896185456370636627110385992200833049656037386,
  392324849157681805507717481931281825611277524411463434258, 3256601254607680139049144347913753182398459666269409288, 392708019901849897773381219799753123344576003766738944036, 2969248110027757063383897408405693854028420031537414207,
  396060330513579337784039440738629215591578429012114997280, 394432067155124766070666840295816763813780175171513614361, 2490341791983227017628437842855025353320704638817865749, 394144714010522553479246108479558871030955958362787807263,
  2394559359065967566777140790246541092278492786480517159, 392803808180461492712168398696304350589618885666432548890, 393091107249211838930218400289533730127261375432047530004, 2298771080231360433226032729068330879819542281539031047,
  396156093946573894095752386361947805503613288317986668569, 393282657409221348713288530619565936134756234269285421061, 1724076483108323464443953224800604371656108527850033160, 393091092634195465621189218252685402964431178872454119443,
  3448164658739854662753715032651121593213915931096780807, 6040240209050666348223035149779312657613872492055629826, 395862761707518703261448266612549428462835771843700523016, 478972085685111491739885831802517804895085293570490381,
  395575437793328352678605302623752776526909753067467112461, 26563458745868005394576018245660082835457
]

private theorem localCoverage464 :
    indexedCliqueCoverage localPlan464 localIndex464 4433628025351 35183564616639 localTags464 = true := by decide +kernel

theorem localCovered464 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433628025351 x) (upper : packedSubset x 35183564616639)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan464 localIndex464 localIndexSound464
    localCoverage464 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows464 kept (equal rfl ▸ correct) noClique absent

private def localKeys465 : List Nat := []

private def localRows465 : List SemanticReceipt := []

private theorem alignedRows465 :
    localRows465.map SemanticReceipt.core = localKeys465.map (fun c => c % 2^36) := by rfl

private def localPlan465 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[21]'(by decide), batch0[37]'(by decide), batch1[15]'(by decide), batch3[56]'(by decide), batch4[49]'(by decide), batch5[7]'(by decide),
  batch7[28]'(by decide), batch8[21]'(by decide), batch20[9]'(by decide), batch20[25]'(by decide), batch21[45]'(by decide), batch22[4]'(by decide),
  batch22[24]'(by decide), batch31[39]'(by decide), batch44[26]'(by decide), batch44[38]'(by decide), batch44[39]'(by decide), batch44[62]'(by decide),
  batch45[1]'(by decide), batch45[34]'(by decide), batch56[58]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys465.contains
  exactCore := true

private def localIndex465 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619731023, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433653056015, 3, [3, 6, 7, 8], 35⟩, ⟨4433686610447, 3, [3, 6, 7, 8], 31⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615409839, 3, [3, 4, 5, 8], 35⟩, ⟨4433619513879, 3, [3, 4, 7, 8], 47⟩, ⟨4433619604111, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433619997199, 3, [3, 4, 5, 8], 41⟩, ⟨4433632055887, 3, [3, 5, 6, 8], 35⟩, ⟨4433615409783, 3, [3, 4, 5, 8], 35⟩, ⟨4433615311455, 3, [3, 4, 5, 8], 35⟩, ⟨4433619505775, 3, [3, 4, 5, 8], 29⟩, ⟨4433619604303, 3, [3, 4, 5, 8], 29⟩,
  ⟨4433619636815, 3, [3, 4, 5, 8], 29⟩, ⟨4433623798359, 3, [3, 4, 5, 8], 35⟩, ⟨4433619608135, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound465 : checkSeedIndex localPlan465 localIndex465 = true :=
  index_of_summary_map localPlan465 (by decide +kernel)

private def localTags465 : Array Nat :=
  #[
  478910793961593466420082081160826307077281676222005255, 392803767258549451237497563267164228237705444327777501197, 392899540922100077821126844600081315352757430042051284993, 4405930526062903486096525014480089627939511038770941965,
  1245159934552321553406998294784866263824536233380216837, 393474235519023810067798949290660242652425839891736363026, 287354607644007409134521582430691119925205010994171909, 389121979348231369564426371962035645443429402036535300,
  103768290207007487208944141452903713251231460556805
]

private theorem localCoverage465 :
    indexedCliqueCoverage localPlan465 localIndex465 4433628025415 35183564616703 localTags465 = true := by decide +kernel

theorem localCovered465 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433628025415 x) (upper : packedSubset x 35183564616703)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan465 localIndex465 localIndexSound465
    localCoverage465 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows465 kept (equal rfl ▸ correct) noClique absent

private def localKeys466 : List Nat := []

private def localRows466 : List SemanticReceipt := []

private theorem alignedRows466 :
    localRows466.map SemanticReceipt.core = localKeys466.map (fun c => c % 2^36) := by rfl

private def localPlan466 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[8]'(by decide),
  batch5[21]'(by decide), batch5[60]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[21]'(by decide), batch7[61]'(by decide),
  batch10[53]'(by decide), batch10[55]'(by decide), batch11[10]'(by decide), batch12[50]'(by decide), batch12[52]'(by decide), batch14[42]'(by decide),
  batch14[53]'(by decide), batch14[54]'(by decide), batch16[33]'(by decide), batch16[38]'(by decide), batch20[9]'(by decide), batch20[12]'(by decide),
  batch20[54]'(by decide), batch21[8]'(by decide), batch21[36]'(by decide), batch21[37]'(by decide), batch21[38]'(by decide), batch22[9]'(by decide),
  batch23[10]'(by decide), batch23[37]'(by decide), batch23[60]'(by decide), batch23[63]'(by decide), batch24[51]'(by decide), batch25[42]'(by decide),
  batch26[11]'(by decide), batch26[26]'(by decide), batch26[33]'(by decide), batch37[39]'(by decide), batch38[11]'(by decide), batch38[19]'(by decide),
  batch40[51]'(by decide), batch44[18]'(by decide), batch44[37]'(by decide), batch45[31]'(by decide), batch45[44]'(by decide), batch45[45]'(by decide),
  batch45[54]'(by decide), batch47[50]'(by decide), batch54[3]'(by decide), batch54[4]'(by decide), batch54[6]'(by decide), batch54[21]'(by decide),
  batch54[22]'(by decide), batch56[59]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys466.contains
  exactCore := true

private def localIndex466 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩,
  ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450799370775, 3, [0, 3, 7, 8], 27⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615317527, 3, [3, 4, 7, 8], 39⟩,
  ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩, ⟨4433615833623, 3, [3, 5, 7, 8], 33⟩, ⟨4433619503647, 3, [3, 6, 7, 8], 35⟩, ⟨4433619503663, 3, [3, 6, 7, 8], 35⟩, ⟨4433619503671, 3, [3, 6, 7, 8], 27⟩, ⟨4433619634703, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433623697943, 3, [3, 7, 8, 9], 25⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433624189527, 3, [3, 5, 7, 8], 39⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩, ⟨4433648865815, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433653056055, 3, [3, 6, 7, 8], 39⟩, ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4442205245975, 3, [3, 4, 7, 8], 41⟩, ⟨4442213597783, 2, [3, 4, 6, 7, 8], 24⟩, ⟨4441139888663, 3, [4, 6, 7, 8], 33⟩,
  ⟨4450795178519, 3, [0, 3, 7, 8], 31⟩, ⟨4433615309495, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309431, 3, [3, 4, 5, 8], 39⟩, ⟨4433623702039, 3, [3, 6, 7, 8], 27⟩, ⟨4433627892311, 3, [3, 6, 7, 8], 27⟩, ⟨4433627892375, 3, [3, 6, 7, 8], 25⟩,
  ⟨4433628414615, 3, [3, 5, 7, 8], 37⟩, ⟨4433615571495, 3, [3, 4, 7, 8], 41⟩, ⟨4433619634831, 3, [3, 6, 7, 8], 39⟩, ⟨4433619634767, 3, [3, 6, 7, 8], 39⟩, ⟨4433619995191, 2, [3, 5, 6, 7, 8], 32⟩, ⟨4433623702103, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433623702167, 3, [3, 4, 5, 8], 39⟩, ⟨4433619608079, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound466 : checkSeedIndex localPlan466 localIndex466 = true :=
  index_of_summary_map localPlan466 (by decide +kernel)

private def localTags466 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 393857400326620636343821890246859493786833586711860740121, 2394559359065967566777466739892735095654719521332858894, 392612234546241580218700351285680200350854526983263420442,
  1819864762097626364784643439009142771792785985089896452, 394144712548530301434145342893465293196592326446612545560, 2298771080231360433226031778314664986592216808151715855, 395581450502363571966845516564129079357379304636315992089,
  394809182715208810188753499408001183312463261463748808756, 2394559359065967566777140790297240270102682377402650647, 395964537850106013825038051147608596976738303337067118618, 383128271127741965525314800887715180650629117647589385,
  3256601254607680139049144342970379946981235082668605486, 392803819872496902313066475750373222402724872660581285924, 4405930526062884749282800017547411077391772107177398294, 393474239904419366557815798557722816778759840408223416325,
  6040262039562363511177153544901271085791644845487755275, 3065036388862362857052744223633632370134420816694345731, 396539241215682766960118205986654839236345118235955167265, 1724076483106929646393377957452220731276142933594800132,
  393378453086441065878568114570390654127225391061340258323, 670475569722028812749742457322917653160243385004920870, 2969248110027757063383897408405693854028420031537414152, 1724076574853581724789556970917210978380737908017266720,
  393378456009444340199998122713368229199103274007511171091, 484971641763127744881201064078756229346635353990238243, 2298771080231360411963252728277938890521672403356614669, 395581449040861934635942600103484373693845160734320361497,
  3160818821779622307883271846162057882137283662318145542, 394527842279887128485647665303591711606855121610540318754, 1245160026476006532886827723753030791071703758161641476, 397107912965428107972630080050734047640228837338367262738,
  397203693936709925281078946116789405211783989638135414789, 7381195637820016262240707901813820232448848059893481477, 34709191176680080081715125976302004404232
]

private theorem localCoverage466 :
    indexedCliqueCoverage localPlan466 localIndex466 4433628023303 35183564618751 localTags466 = true := by decide +kernel

theorem localCovered466 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433628023303 x) (upper : packedSubset x 35183564618751)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan466 localIndex466 localIndexSound466
    localCoverage466 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows466 kept (equal rfl ▸ correct) noClique absent

private def localKeys467 : List Nat := []

private def localRows467 : List SemanticReceipt := []

private theorem alignedRows467 :
    localRows467.map SemanticReceipt.core = localKeys467.map (fun c => c % 2^36) := by rfl

private def localPlan467 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[37]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch4[49]'(by decide), batch4[56]'(by decide),
  batch5[7]'(by decide), batch5[10]'(by decide), batch7[28]'(by decide), batch8[21]'(by decide), batch20[12]'(by decide), batch21[28]'(by decide),
  batch21[29]'(by decide), batch21[30]'(by decide), batch21[31]'(by decide), batch21[33]'(by decide), batch21[35]'(by decide), batch21[44]'(by decide),
  batch22[9]'(by decide), batch22[22]'(by decide), batch23[10]'(by decide), batch23[60]'(by decide), batch24[27]'(by decide), batch31[37]'(by decide),
  batch44[35]'(by decide), batch46[0]'(by decide), batch47[50]'(by decide), batch54[3]'(by decide), batch54[4]'(by decide), batch54[36]'(by decide),
  batch54[37]'(by decide), batch55[56]'(by decide), batch55[63]'(by decide), batch56[4]'(by decide), batch56[57]'(by decide), batch56[58]'(by decide),
  batch56[59]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys467.contains
  exactCore := true

private def localIndex467 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619502607, 3, [3, 6, 7, 8], 25⟩,
  ⟨4433619731023, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433619763727, 3, [5, 6, 7, 8], 33⟩, ⟨4433653056015, 3, [3, 6, 7, 8], 35⟩, ⟨4433686610447, 3, [3, 6, 7, 8], 31⟩, ⟨4433615317527, 3, [3, 4, 7, 8], 39⟩, ⟨4433619502623, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433619502639, 3, [3, 6, 7, 8], 35⟩, ⟨4433619502647, 3, [3, 6, 7, 8], 35⟩, ⟨4433619502671, 3, [3, 6, 7, 8], 29⟩, ⟨4433619502735, 3, [3, 6, 7, 8], 35⟩, ⟨4433619502863, 3, [3, 6, 7, 8], 31⟩, ⟨4433619510807, 3, [3, 4, 7, 8], 39⟩,
  ⟨4433619634703, 3, [3, 6, 7, 8], 35⟩, ⟨4433619994127, 3, [3, 5, 7, 8], 41⟩, ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433627891223, 3, [3, 6, 7, 8], 35⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩,
  ⟨4433619502927, 3, [3, 6, 7, 8], 35⟩, ⟨4433636279815, 3, [3, 4, 6, 8], 35⟩, ⟨4433615571495, 3, [3, 4, 7, 8], 41⟩, ⟨4433619634831, 3, [3, 6, 7, 8], 39⟩, ⟨4433619634767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623697047, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433623696983, 3, [3, 6, 7, 8], 39⟩, ⟨4433615308463, 3, [3, 4, 5, 8], 39⟩, ⟨4433619764743, 3, [3, 4, 7, 8], 39⟩, ⟨4433619502703, 3, [3, 6, 7, 8], 39⟩, ⟨4433619609223, 3, [0, 3, 4, 8], 37⟩, ⟨4433619608135, 3, [1, 3, 4, 8], 39⟩,
  ⟨4433619608079, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound467 : checkSeedIndex localPlan467 localIndex467 = true :=
  index_of_summary_map localPlan467 (by decide +kernel)

private def localTags467 : Array Nat :=
  #[
  1245159934552325615750696867551353895833841317083611147, 392420628758093597900478149697584416105269393750781788178, 383128271127728694513001878564388356775542314339143689, 2298771080231360411963249405646949190878107472125820974,
  393953137361351984080475273994739909896438825952097144848, 395096514029031732285198189444946601277013919656837644351, 484936565881331475389795861161583245555155882811260991, 1724076483106915375936618335723465798209308299277242397,
  395485616916889007976153783693054767582174648491549655059, 395677213844347394326432551042301808912682782289588781061, 1245159934552327997727265314120598139475814283095642145, 383128269899792550894309531612895828362954092534960143,
  395772977277633262629495473146700793674158586074839187502, 393282686638741168323659547294530381622780563849348972549, 1724076574786677426268134900153304653867027007873875981, 287354607331796976448553884990167904364343857033908236,
  395096573858651492519014244921880785751425851969638367236, 389154041997935160307549033081230091428193256196472836, 395000733057659314477671715268678521879158178131411800092, 639956615245
]

private theorem localCoverage467 :
    indexedCliqueCoverage localPlan467 localIndex467 4433628022279 35183564619775 localTags467 = true := by decide +kernel

theorem localCovered467 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433628022279 x) (upper : packedSubset x 35183564619775)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan467 localIndex467 localIndexSound467
    localCoverage467 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows467 kept (equal rfl ▸ correct) noClique absent

private def localKeys468 : List Nat := [4433627955727, 4433627955735, 4433627955743, 4433627955759, 4433627955767, 4433627955991, 4433627956023]

private def localRows468 : List SemanticReceipt := [(ofCompact SevenBitmap.row192 SevenBitmap.bank192 SevenBitmap.checked192), (ofCompact SevenBitmap.row193 SevenBitmap.bank193 SevenBitmap.checked193), (ofCompact SevenBitmap.row194 SevenBitmap.bank194 SevenBitmap.checked194), (ofCompact SevenBitmap.row195 SevenBitmap.bank195 SevenBitmap.checked195), (ofCompact SevenBitmap.row196 SevenBitmap.bank196 SevenBitmap.checked196), (ofCompact SevenBitmap.row197 SevenBitmap.bank197 SevenBitmap.checked197), (ofCompact SevenBitmap.row198 SevenBitmap.bank198 SevenBitmap.checked198)]

private theorem alignedRows468 :
    localRows468.map SemanticReceipt.core = localKeys468.map (fun c => c % 2^36) := by rfl

private def localPlan468 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[52]'(by decide), batch1[54]'(by decide),
  batch1[55]'(by decide), batch1[62]'(by decide), batch2[6]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide), batch2[17]'(by decide),
  batch2[20]'(by decide), batch2[27]'(by decide), batch2[29]'(by decide), batch2[33]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide),
  batch5[10]'(by decide), batch5[11]'(by decide), batch5[23]'(by decide), batch6[11]'(by decide), batch6[49]'(by decide), batch6[50]'(by decide),
  batch6[56]'(by decide), batch6[57]'(by decide), batch7[21]'(by decide), batch7[28]'(by decide), batch7[39]'(by decide), batch7[43]'(by decide),
  batch7[56]'(by decide), batch7[59]'(by decide), batch7[61]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide), batch11[10]'(by decide),
  batch12[41]'(by decide), batch13[0]'(by decide), batch13[5]'(by decide), batch13[18]'(by decide), batch14[42]'(by decide), batch14[54]'(by decide),
  batch14[57]'(by decide), batch16[33]'(by decide), batch16[38]'(by decide), batch18[49]'(by decide), batch22[13]'(by decide), batch22[25]'(by decide),
  batch22[26]'(by decide), batch22[27]'(by decide), batch22[32]'(by decide), batch23[39]'(by decide), batch23[60]'(by decide), batch24[36]'(by decide),
  batch25[58]'(by decide), batch26[11]'(by decide), batch26[33]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide), batch55[37]'(by decide),
  batch55[40]'(by decide), batch56[8]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys468.contains
  exactCore := true

private def localIndex468 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571062616599, 3, [3, 4, 7, 8, 9], 30⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩,
  ⟨5533131096599, 3, [0, 3, 8, 9], 31⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433619763727, 3, [5, 6, 7, 8], 33⟩, ⟨4433619796495, 3, [5, 6, 7, 8], 35⟩, ⟨4433620025871, 3, [3, 5, 7, 8], 29⟩, ⟨4433632117527, 3, [4, 5, 8, 9], 24⟩, ⟨4433636278799, 3, [4, 5, 8, 9], 27⟩, ⟨4433636278807, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433636770319, 3, [5, 6, 7, 8], 39⟩, ⟨4433636770327, 3, [3, 4, 5, 8], 31⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433653056015, 3, [3, 6, 7, 8], 35⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩,
  ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914468887, 3, [3, 5, 7, 8], 39⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450799370775, 3, [0, 3, 7, 8], 27⟩, ⟨22025801351703, 3, [7, 8, 9], 23⟩, ⟨4433619763767, 3, [5, 6, 7, 8], 33⟩, ⟨4433620025887, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433620025903, 3, [3, 5, 7, 8], 33⟩, ⟨4433620025911, 3, [3, 5, 7, 8], 30⟩, ⟨4433620026127, 3, [3, 5, 7, 8], 37⟩, ⟨4433623704087, 3, [3, 4, 7, 8], 33⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433628414487, 3, [3, 5, 7, 8], 26⟩,
  ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩, ⟨4433653056055, 3, [3, 6, 7, 8], 39⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩,
  ⟨4708497375759, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4433636803079, 3, [1, 3, 5, 8], 35⟩
]

private theorem localIndexSound468 : checkSeedIndex localPlan468 localIndex468 = true :=
  index_of_summary_map localPlan468 (by decide +kernel)

private def localTags468 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 396251928994330636812033596458184270256850647818244722739, 393186873606101703795196941766703761681768855828522995750,
  396539293739065486397088785774299006565917383877511090224, 2490341791983227017628437842908218513663084232670842921, 4214425582865943753947872057650424778259874019039772703, 396443493859986732057475253125549443792988301537720860719,
  389142441463908573384780809045824296519585032227262503, 3448164658739854662753715032651046163324459491512877061, 393948711958145838962755991131432710487287047327295340581, 2490341883529174771136522226075510875500127445031194688,
  392707976056577766991427583379108631260425784168965734431, 2298771080231360433220838847636874637050175329880510497, 3927078284404075429324747538668223777602414632341471257, 393091107249413949663474831780391323117188759818685120555,
  3448164658739854662753715032651121888357598985797898247, 484895643612492050506908157178800889258782692421013532, 3543948553069548463693038366298161444731910337900707853, 398359070834124198038208175157345826069338738717243146278,
  2969248110029153943690194834009761572418953187424931905, 395485622762873265061543022158366711997223476764495380512, 2298771080231360411963252728277938890521672317457141813, 3927078284404075429324747538668223777602414632341471257,
  397018112457911017704098415949866320203060969769043492907, 3448164658739854662753715032651122423322465947932692527, 2969248110027757084729755822716802791197183973313744923, 1251172644836412858305451533216173879632592058617757728,
  3639730985919905678927973802494165374348972149657763858, 398550700073423609091759999031616084846462900337501536295, 2490341791983285227404424361640757618565224825823957004, 2298771080231360411963249405668710686902775431028805687,
  392899540922233880271740898929253398488423467683346513945, 393282657409221348713288530619565936134756234338003849221, 1819864762099019501948563806155661155771084026581291016, 392995323355084234403338229703084485458344904327566000152,
  392510473019092964325770993194886011113118606094552600618, 1245160025873878245890212523505859126981854430799335434, 392324847696180168176814563727596992894994504755530891282, 3256601254607680139049144347933095718811132700435877896,
  392612224316354539427490260412102668172356835547321335844, 63
]

private theorem localCoverage468 :
    indexedCliqueCoverage localPlan468 localIndex468 4433627955719 35183564546879 localTags468 = true := by decide +kernel

theorem localCovered468 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627955719 x) (upper : packedSubset x 35183564546879)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan468 localIndex468 localIndexSound468
    localCoverage468 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows468 kept (equal rfl ▸ correct) noClique absent

private def localKeys469 : List Nat := []

private def localRows469 : List SemanticReceipt := []

private theorem alignedRows469 :
    localRows469.map SemanticReceipt.core = localKeys469.map (fun c => c % 2^36) := by rfl

private def localPlan469 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[32]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide),
  batch1[4]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch4[38]'(by decide),
  batch4[49]'(by decide), batch4[51]'(by decide), batch5[8]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch7[25]'(by decide),
  batch7[28]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch7[61]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide),
  batch11[10]'(by decide), batch12[39]'(by decide), batch13[0]'(by decide), batch13[5]'(by decide), batch14[42]'(by decide), batch14[53]'(by decide),
  batch16[33]'(by decide), batch16[38]'(by decide), batch20[9]'(by decide), batch22[25]'(by decide), batch22[26]'(by decide), batch22[30]'(by decide),
  batch24[16]'(by decide), batch24[26]'(by decide), batch24[50]'(by decide), batch26[3]'(by decide), batch26[33]'(by decide), batch45[5]'(by decide),
  batch45[54]'(by decide), batch57[0]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys469.contains
  exactCore := true

private def localIndex469 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433619468983, 3, [0, 3, 8, 9], 36⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩,
  ⟨4433653056015, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914468887, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450799370775, 3, [0, 3, 7, 8], 27⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433620025887, 3, [3, 5, 7, 8], 33⟩, ⟨4433620025903, 3, [3, 5, 7, 8], 33⟩, ⟨4433620025999, 3, [3, 5, 7, 8], 37⟩,
  ⟨4433627857815, 3, [0, 3, 8, 9], 25⟩, ⟨4433627890327, 3, [3, 7, 8, 9], 25⟩, ⟨4433632084631, 3, [3, 4, 5, 8], 39⟩, ⟨4433653023415, 3, [3, 5, 6, 8], 35⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4433620026039, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433628414615, 3, [3, 5, 7, 8], 37⟩, ⟨4433627898503, 3, [3, 4, 7, 8], 40⟩
]

private theorem localIndexSound469 : checkSeedIndex localPlan469 localIndex469 = true :=
  index_of_summary_map localPlan469 (by decide +kernel)

private def localTags469 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 396156114407953634436510484982257932413608134043997634592, 3065036388862362857052744223633632371294959600690401318, 393761616432268649624158030570039951292407732152322621473,
  2969248110027757063383897408405693854016615709330509865, 393953128683531301688843740259418409242220343223207919648, 3065036388862362857052744223633632371286233824872304644, 392707993594575113876869973167362497204151005334160408609,
  3065036388862362857052744223633632370134438215875170338, 392707993594575113876869973167362497019683564597064892449, 2298771080231360411963252728277938890521672308865765409, 394910973473146993669920972476373834357771721722371375129,
  1724076483106915354918522561362704707701104946609131543, 393186888220538257729064327601872160169510194988422004755, 1819864762099018821269597769564496612681957336919117832, 393091105787889990128170911516904675961978702610403229720,
  1819864762097626386037038846080045906438996020538249241, 393091105787666982676185605285489318779252218995343425560, 26563458745947236050242685467866039717913
]

private theorem localCoverage469 :
    indexedCliqueCoverage localPlan469 localIndex469 4433627955847 35183564547007 localTags469 = true := by decide +kernel

theorem localCovered469 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627955847 x) (upper : packedSubset x 35183564547007)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan469 localIndex469 localIndexSound469
    localCoverage469 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows469 kept (equal rfl ▸ correct) noClique absent

private def localKeys470 : List Nat := []

private def localRows470 : List SemanticReceipt := []

private theorem alignedRows470 :
    localRows470.map SemanticReceipt.core = localKeys470.map (fun c => c % 2^36) := by rfl

private def localPlan470 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[31]'(by decide), batch0[32]'(by decide), batch0[33]'(by decide),
  batch0[37]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide), batch1[10]'(by decide), batch1[27]'(by decide),
  batch1[37]'(by decide), batch1[42]'(by decide), batch1[46]'(by decide), batch1[49]'(by decide), batch1[52]'(by decide), batch2[55]'(by decide),
  batch3[30]'(by decide), batch3[56]'(by decide), batch4[2]'(by decide), batch4[37]'(by decide), batch4[49]'(by decide), batch4[54]'(by decide),
  batch5[7]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch6[8]'(by decide), batch7[25]'(by decide), batch7[28]'(by decide),
  batch7[56]'(by decide), batch7[57]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[39]'(by decide), batch12[41]'(by decide),
  batch13[0]'(by decide), batch13[5]'(by decide), batch13[18]'(by decide), batch14[42]'(by decide), batch14[53]'(by decide), batch14[54]'(by decide),
  batch14[57]'(by decide), batch15[60]'(by decide), batch20[62]'(by decide), batch21[0]'(by decide), batch22[26]'(by decide), batch22[28]'(by decide),
  batch24[7]'(by decide), batch26[2]'(by decide), batch26[30]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys470.contains
  exactCore := true

private def localIndex470 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩,
  ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩,
  ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433619468911, 3, [1, 3, 8, 9], 39⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619501647, 3, [3, 7, 8, 9], 25⟩,
  ⟨4433619731023, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩, ⟨4433653056015, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914468887, 3, [3, 5, 7, 8], 39⟩, ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩,
  ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433620025903, 3, [3, 5, 7, 8], 33⟩, ⟨4433620025935, 3, [3, 5, 7, 8], 37⟩,
  ⟨4433624253015, 3, [3, 5, 7, 8], 35⟩, ⟨4433653023351, 3, [3, 5, 6, 8], 35⟩, ⟨4433657283159, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound470 : checkSeedIndex localPlan470 localIndex470 = true :=
  index_of_summary_map localPlan470 (by decide +kernel)

private def localTags470 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 395294103204526134716408024838570793227135141829050105887, 2969248110027757063383897408405769634398414292045664306, 397018156303406142666843320834236766231034211422781374496,
  2490341791983227017628437837893517659909755695583268890, 393091107249413931287967403131234507468240981588910800927, 2969248110027757063383897408405769431484510951922405405, 395102504723774843854889521766076355285281771418338525216,
  2969248110027757063383897408405693855170100215432482843, 395102504723774843514607154845118548676751936593003085856, 1819864762097626364784643439009142771787174137872257050, 396251927531758547697248914954271143824088536736553566232,
  2298771080231360433293530607537310206607286211323170853, 395773016830190339149186277020502525462190381358638563353, 1819864762097626364566892920582441890957070514182295585, 393474236980748454149031006872842558075683590703184150552,
  1724076483106940216425111220164365843511658917833347107, 393665778462042474688272129011008304626560854404778950675, 287354607644010131476536002253176400508195079813533708, 3160818821779622307883271846162057882137265992555692036,
  396922369486474586256516283062542504656127892031294144546, 3256601254607680139049144342970379946981235082937831443, 394144749086628759483000986657477087422862414712368463908, 3160818821779622307883271846162057882137265992552943638,
  396826560746148734694726712250312169380935058097873092642, 3256601254607680139049144342970379946981235082936782850, 392516475497060607013465957360044714765816525560303845412, 304947597330
]

private theorem localCoverage470 :
    indexedCliqueCoverage localPlan470 localIndex470 4433627955783 35183564547071 localTags470 = true := by decide +kernel

theorem localCovered470 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627955783 x) (upper : packedSubset x 35183564547071)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan470 localIndex470 localIndexSound470
    localCoverage470 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows470 kept (equal rfl ▸ correct) noClique absent

private def localKeys471 : List Nat := []

private def localRows471 : List SemanticReceipt := []

private theorem alignedRows471 :
    localRows471.map SemanticReceipt.core = localKeys471.map (fun c => c % 2^36) := by rfl

private def localPlan471 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[21]'(by decide), batch0[33]'(by decide), batch0[36]'(by decide), batch0[37]'(by decide), batch0[60]'(by decide),
  batch1[10]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[52]'(by decide),
  batch3[30]'(by decide), batch3[56]'(by decide), batch4[6]'(by decide), batch4[46]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide),
  batch4[59]'(by decide), batch5[21]'(by decide), batch7[9]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide),
  batch7[61]'(by decide), batch11[4]'(by decide), batch11[10]'(by decide), batch12[41]'(by decide), batch13[0]'(by decide), batch13[5]'(by decide),
  batch13[18]'(by decide), batch14[42]'(by decide), batch14[54]'(by decide), batch14[57]'(by decide), batch16[33]'(by decide), batch16[38]'(by decide),
  batch19[43]'(by decide), batch19[45]'(by decide), batch19[46]'(by decide), batch19[47]'(by decide), batch20[9]'(by decide), batch20[54]'(by decide),
  batch21[45]'(by decide), batch21[55]'(by decide), batch21[56]'(by decide), batch22[24]'(by decide), batch25[42]'(by decide), batch44[43]'(by decide),
  batch45[46]'(by decide), batch45[47]'(by decide), batch57[0]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys471.contains
  exactCore := true

private def localIndex471 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619472911, 3, [3, 4, 8, 9], 27⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩,
  ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433619472951, 3, [3, 4, 8, 9], 28⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433619505687, 3, [3, 7, 8, 9], 32⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914468887, 3, [3, 5, 7, 8], 39⟩,
  ⟨4437918695951, 2, [3, 5, 6, 7, 8], 24⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450799370775, 3, [0, 3, 7, 8], 27⟩,
  ⟨4433615344223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344247, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344287, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344303, 3, [3, 4, 5, 8], 35⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩,
  ⟨4433619513879, 3, [3, 4, 7, 8], 47⟩, ⟨4433619538511, 3, [3, 4, 5, 8], 35⟩, ⟨4433619538575, 3, [3, 4, 5, 8], 35⟩, ⟨4433619997199, 3, [3, 4, 5, 8], 41⟩, ⟨4433648865815, 3, [3, 6, 7, 8], 39⟩, ⟨4433619505847, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433623700055, 3, [3, 4, 5, 8], 35⟩, ⟨4433627894423, 3, [3, 4, 5, 8], 35⟩, ⟨4433627898503, 3, [3, 4, 7, 8], 40⟩
]

private theorem localIndexSound471 : checkSeedIndex localPlan471 localIndex471 = true :=
  index_of_summary_map localPlan471 (by decide +kernel)

private def localTags471 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 394815192501909789761565410294989665652152619139348758554, 393282654577160513651660501601343763104745895047092637720, 2298771080231360433423339771985197270126112692036767777,
  395006757367565890111257820454618841325478033613989216281, 1819864762097626364566892445240062692680461257002061849, 393091105787912290873369442140046211680251350971909210136, 392606253990397082379418389884082905437091118119286870023,
  1724076574429864163396304390095712908448652090422136843, 393186889682039895059967245805556992885793214644354547731, 3448164658739854662753715032651121648550207506846978056, 484897104891118866815718061070523656656027991447113731,
  392606253990397082379418389884082905435939304982262710285, 3160818821779622307883596052737976785133854804931055616, 393665806230954079912746716916363720317535698945017380898, 2490341791983227017628437837893518433516408450907574276,
  394527845203403319606449779032976209680054818437358157855, 395485666607810872394178981421609446736351101748592054318, 2394559359065967566777466264534640231774894215122259997, 394719410069059432546335666997201916169180511352867717146,
  2298771080231360411963249405661456818376910570196439062, 394910942781144297814720045150153011189853338230419226649, 393378438380525466766935927308762830458732405477305815046, 1819864762099019842179006886983272668744708271064485897,
  393091105787912290533087075219107748216876743540140998680, 392510473019092964325770993194886011113114946924150394907, 1245159936871600415401727733621992213890535310475464715, 392324847696180168176814563727596992894994504755530891282,
  3256601254607680139049144347917379701603168005426515977, 396347666119938903119391012267304710956220029239134650404, 478910794229213638120560326673424645641235068963258431, 4405930526062903486252295742483872284883634975220240428,
  1724076575455708629565593538799351946306490356128874501, 766258002685271300127742304556437815856633780369428519, 1251201782341952413067774942850446493958767203177463811, 1245159935487556992208206213164473057611506469042917419,
  393474279272883788379697874016434953013485009980168474672, 4405930526062884749646580087095127369894531086720237645, 1245159934552331761929930713771856269436273175084990469, 24160437799125265671929888696282234228779
]

private theorem localCoverage471 :
    indexedCliqueCoverage localPlan471 localIndex471 4433627959815 35183564551167 localTags471 = true := by decide +kernel

theorem localCovered471 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627959815 x) (upper : packedSubset x 35183564551167)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan471 localIndex471 localIndexSound471
    localCoverage471 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows471 kept (equal rfl ▸ correct) noClique absent

private def localKeys472 : List Nat := []

private def localRows472 : List SemanticReceipt := []

private theorem alignedRows472 :
    localRows472.map SemanticReceipt.core = localKeys472.map (fun c => c % 2^36) := by rfl

private def localPlan472 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch4[5]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide),
  batch4[63]'(by decide), batch5[8]'(by decide), batch5[21]'(by decide), batch5[60]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide),
  batch7[56]'(by decide), batch7[57]'(by decide), batch7[59]'(by decide), batch7[61]'(by decide), batch10[53]'(by decide), batch10[55]'(by decide),
  batch11[4]'(by decide), batch11[10]'(by decide), batch13[0]'(by decide), batch13[5]'(by decide), batch14[42]'(by decide), batch14[53]'(by decide),
  batch14[54]'(by decide), batch14[57]'(by decide), batch16[33]'(by decide), batch16[38]'(by decide), batch19[37]'(by decide), batch19[39]'(by decide),
  batch19[62]'(by decide), batch20[9]'(by decide), batch20[12]'(by decide), batch20[54]'(by decide), batch21[8]'(by decide), batch21[38]'(by decide),
  batch23[10]'(by decide), batch23[25]'(by decide), batch23[37]'(by decide), batch23[60]'(by decide), batch23[63]'(by decide), batch24[51]'(by decide),
  batch25[35]'(by decide), batch25[42]'(by decide), batch26[26]'(by decide), batch26[30]'(by decide), batch26[33]'(by decide), batch44[18]'(by decide),
  batch45[31]'(by decide), batch45[44]'(by decide), batch45[45]'(by decide), batch45[54]'(by decide), batch54[0]'(by decide), batch54[6]'(by decide),
  batch54[21]'(by decide), batch54[22]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys472.contains
  exactCore := true

private def localIndex472 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615604239, 3, [4, 5, 7, 8], 41⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433619536399, 3, [3, 6, 7, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914468887, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442213597847, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨4442213597975, 3, [4, 6, 7, 8], 27⟩, ⟨4442213663255, 2, [3, 4, 6, 7, 8], 23⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450799370775, 3, [0, 3, 7, 8], 27⟩, ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615354383, 3, [3, 4, 7, 8], 39⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615317527, 3, [3, 4, 7, 8], 39⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩, ⟨4433615833623, 3, [3, 5, 7, 8], 33⟩, ⟨4433619503671, 3, [3, 6, 7, 8], 27⟩,
  ⟨4433623673615, 3, [3, 4, 6, 8], 39⟩, ⟨4433623730767, 3, [3, 6, 7, 8], 39⟩, ⟨4433623697943, 3, [3, 7, 8, 9], 25⟩, ⟨4433623958039, 3, [4, 5, 7, 8], 41⟩, ⟨4433624189527, 3, [3, 5, 7, 8], 39⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩,
  ⟨4433648896567, 3, [3, 6, 7, 8], 39⟩, ⟨4433648865815, 3, [3, 6, 7, 8], 39⟩, ⟨4433657219671, 3, [3, 5, 6, 8], 31⟩, ⟨4433657283159, 3, [3, 6, 7, 8], 35⟩, ⟨4433657250327, 3, [3, 6, 7, 8], 35⟩, ⟨4433615309495, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433623702039, 3, [3, 6, 7, 8], 27⟩, ⟨4433627892311, 3, [3, 6, 7, 8], 27⟩, ⟨4433627892375, 3, [3, 6, 7, 8], 25⟩, ⟨4433628414615, 3, [3, 5, 7, 8], 37⟩, ⟨4433619536527, 3, [3, 6, 7, 8], 39⟩, ⟨4433619995191, 2, [3, 5, 6, 7, 8], 32⟩,
  ⟨4433623702103, 3, [3, 4, 5, 8], 39⟩, ⟨4433623702167, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound472 : checkSeedIndex localPlan472 localIndex472 = true :=
  index_of_summary_map localPlan472 (by decide +kernel)

private def localTags472 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 394336281799248833788839712250745600049221731835962851353, 2394559359065967566777467452954660370800482689475350547, 392708025748257868677462673315898196653990848753752277018,
  1819864762097626364784643439009142771787156485554176004, 394623626174060718069776404008128005357793552380267659288, 2298771080231360433231224629781217875577102450526720021, 396251926070524524434148762797953674684883341880034197529,
  392893563289126451157390728915637040939137205261992136757, 2394559359065967566777140790297240270102682377402650656, 396730791466657013005259347155988354343103552418693971994, 383128271127742646090048801220967209718028746491039755,
  3256601254607680139049144342970379946981235082668605486, 392995386199654654625741597561107796530164469052429697060, 4405930526062884749282800017549828929031564315480494111, 393857371097210927662515568202359164810897568552949972997,
  6040228425024700136456896778589192410075158094505840653, 3065036388862362857052744223633632370134420816694345731, 395102539799635734515520473076750788247407297720768069665, 1724076483106929646393377957452220731269669009129537540,
  393570020875167356736894645374499374031431682530702000147, 670475569722028812682242598145040098535438817730039853, 2969248110027757063383897408405693854028420031537414152, 1724076575054291494128020015961082348658764919545528352,
  393474242826844212259499495392572658371574867905547337747, 484935103753878823019680058239387221538604305569353770, 2298771080231360411963252728277938890521672433420075021, 396251927532070763595736301703418780707162799146979164185,
  3160818821779622307883271846162057882137283700973441032, 395389884175183530819010475189622312752533025274810531874, 1245160026475990879788911126554480095634147549445947396, 397299474908058644825123404052269372006455798324787544082,
  395862760338474573275213923091174420394390241267730874373, 7381162023282352887520452403152341784959229522232475653, 34709191175650113969048136331659642601480
]

private theorem localCoverage472 :
    indexedCliqueCoverage localPlan472 localIndex472 4433627957767 35183564553215 localTags472 = true := by decide +kernel

theorem localCovered472 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627957767 x) (upper : packedSubset x 35183564553215)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan472 localIndex472 localIndexSound472
    localCoverage472 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows472 kept (equal rfl ▸ correct) noClique absent

private def localKeys473 : List Nat := []

private def localRows473 : List SemanticReceipt := []

private theorem alignedRows473 :
    localRows473.map SemanticReceipt.core = localKeys473.map (fun c => c % 2^36) := by rfl

private def localPlan473 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[37]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch3[30]'(by decide),
  batch3[33]'(by decide), batch4[4]'(by decide), batch4[6]'(by decide), batch4[28]'(by decide), batch4[49]'(by decide), batch4[56]'(by decide),
  batch5[7]'(by decide), batch5[10]'(by decide), batch5[11]'(by decide), batch6[8]'(by decide), batch6[12]'(by decide), batch7[28]'(by decide),
  batch19[29]'(by decide), batch19[30]'(by decide), batch19[32]'(by decide), batch19[33]'(by decide), batch21[28]'(by decide), batch21[29]'(by decide),
  batch21[30]'(by decide), batch21[31]'(by decide), batch21[33]'(by decide), batch21[35]'(by decide), batch21[44]'(by decide), batch21[58]'(by decide),
  batch24[27]'(by decide), batch44[35]'(by decide), batch54[1]'(by decide), batch54[2]'(by decide), batch54[36]'(by decide), batch54[37]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys473.contains
  exactCore := true

private def localIndex473 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩,
  ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619502607, 3, [3, 6, 7, 8], 25⟩,
  ⟨4433619731023, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433619763727, 3, [5, 6, 7, 8], 33⟩, ⟨4433619796495, 3, [5, 6, 7, 8], 35⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433653056015, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩, ⟨4433619502623, 3, [3, 6, 7, 8], 35⟩, ⟨4433619502639, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433619502647, 3, [3, 6, 7, 8], 35⟩, ⟨4433619502671, 3, [3, 6, 7, 8], 29⟩, ⟨4433619502735, 3, [3, 6, 7, 8], 35⟩, ⟨4433619502863, 3, [3, 6, 7, 8], 31⟩, ⟨4433619510807, 3, [3, 4, 7, 8], 39⟩, ⟨4433619539471, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433627891223, 3, [3, 6, 7, 8], 35⟩, ⟨4433619502927, 3, [3, 6, 7, 8], 35⟩, ⟨4433619539599, 3, [3, 6, 7, 8], 39⟩, ⟨4433619539535, 3, [3, 6, 7, 8], 39⟩, ⟨4433623697047, 3, [3, 6, 7, 8], 39⟩, ⟨4433623696983, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound473 : checkSeedIndex localPlan473 localIndex473 = true :=
  index_of_summary_map localPlan473 (by decide +kernel)

private def localTags473 : Array Nat :=
  #[
  1245159934552328338009632235059061602830700771229302795, 392516411190921656071921196739238459644048877553966055442, 383128271127732437619038880397274221481587246609010689, 2298771080231360411963249405654202948709980092338864174,
  392899562753524696130130242619860975039860891067429687323, 394234485287071666093492349141088337904720650180873420863, 484921950240541043907792506673354160445207319316463679, 1724076483106915375962579820016139936351960780923342868,
  394144683318765156293416206911938339526106129759661981715, 392803794935735314033331078188329620778700471994741293061, 1245159934552329699139099918812915456348851390397091859, 478972085685111491453983000340980917650428321088213018,
  1245160025940779779440538125431680591121187378658349086, 1724076574965087471244782936597851175265121718539522070, 393091126157746076016579543160523882321256638218028650520, 4405930526062884749573887455699410884336973769865498630,
  395383855481507968103006327182425801126779335925114867746, 484939396871738253876965322426346279067429744292397061, 9673987806396200798214000567511228846422053041622421522, 147
]

private theorem localCoverage473 :
    indexedCliqueCoverage localPlan473 localIndex473 4433627956743 35183564554239 localTags473 = true := by decide +kernel

theorem localCovered473 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433627956743 x) (upper : packedSubset x 35183564554239)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan473 localIndex473 localIndexSound473
    localCoverage473 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows473 kept (equal rfl ▸ correct) noClique absent

private def localKeys474 : List Nat := []

private def localRows474 : List SemanticReceipt := []

private theorem alignedRows474 :
    localRows474.map SemanticReceipt.core = localKeys474.map (fun c => c % 2^36) := by rfl

private def localPlan474 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group4_sharedEarTable
  accepted := localKeys474.contains
  exactCore := true

private def localIndex474 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound474 : checkSeedIndex localPlan474 localIndex474 = true :=
  index_of_summary_map localPlan474 (by decide +kernel)

private def localTags474 : Array Nat :=
  #[
  246
]

private theorem localCoverage474 :
    indexedCliqueCoverage localPlan474 localIndex474 4433628086791 35183564685311 localTags474 = true := by decide +kernel

theorem localCovered474 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433628086791 x) (upper : packedSubset x 35183564685311)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan474 localIndex474 localIndexSound474
    localCoverage474 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows474 kept (equal rfl ▸ correct) noClique absent

private def localKeys475 : List Nat := []

private def localRows475 : List SemanticReceipt := []

private theorem alignedRows475 :
    localRows475.map SemanticReceipt.core = localKeys475.map (fun c => c % 2^36) := by rfl

private def localPlan475 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group4_sharedEarTable
  accepted := localKeys475.contains
  exactCore := true

private def localIndex475 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound475 : checkSeedIndex localPlan475 localIndex475 = true :=
  index_of_summary_map localPlan475 (by decide +kernel)

private def localTags475 : Array Nat :=
  #[
  45
]

private theorem localCoverage475 :
    indexedCliqueCoverage localPlan475 localIndex475 4433617371655 35183562588159 localTags475 = true := by decide +kernel

theorem localCovered475 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433617371655 x) (upper : packedSubset x 35183562588159)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan475 localIndex475 localIndexSound475
    localCoverage475 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows475 kept (equal rfl ▸ correct) noClique absent

private def localKeys476 : List Nat := [4433621565975, 4433621565983, 4433621566007, 4433638343191, 4433638343223]

private def localRows476 : List SemanticReceipt := [(ofCompact SevenBitmap.row39 SevenBitmap.bank39 SevenBitmap.checked39), (ofCompact SevenBitmap.row40 SevenBitmap.bank40 SevenBitmap.checked40), (ofCompact SevenBitmap.row41 SevenBitmap.bank41 SevenBitmap.checked41), (ofCompact SevenBitmap.row273 SevenBitmap.bank273 SevenBitmap.checked273), (ofCompact SevenBitmap.row274 SevenBitmap.bank274 SevenBitmap.checked274)]

private theorem alignedRows476 :
    localRows476.map SemanticReceipt.core = localKeys476.map (fun c => c % 2^36) := by rfl

private def localPlan476 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[37]'(by decide), batch0[55]'(by decide), batch0[62]'(by decide),
  batch1[0]'(by decide), batch1[14]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide), batch1[36]'(by decide), batch1[37]'(by decide),
  batch1[46]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch1[61]'(by decide),
  batch2[10]'(by decide), batch2[19]'(by decide), batch2[20]'(by decide), batch2[27]'(by decide), batch2[36]'(by decide), batch2[37]'(by decide),
  batch4[49]'(by decide), batch5[6]'(by decide), batch5[12]'(by decide), batch5[26]'(by decide), batch5[32]'(by decide), batch5[33]'(by decide),
  batch5[34]'(by decide), batch6[54]'(by decide), batch6[55]'(by decide), batch6[56]'(by decide), batch6[57]'(by decide), batch7[23]'(by decide),
  batch7[32]'(by decide), batch8[17]'(by decide), batch8[25]'(by decide), batch11[23]'(by decide), batch11[31]'(by decide), batch13[0]'(by decide),
  batch13[7]'(by decide), batch13[9]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide), batch16[31]'(by decide), batch16[40]'(by decide),
  batch16[42]'(by decide), batch18[12]'(by decide), batch22[19]'(by decide), batch22[43]'(by decide), batch22[57]'(by decide), batch22[62]'(by decide),
  batch26[23]'(by decide), batch26[51]'(by decide), batch26[54]'(by decide), batch27[31]'(by decide), batch44[15]'(by decide), batch53[51]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys476.contains
  exactCore := true

private def localIndex476 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433653023247, 3, [1, 3, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433686577679, 3, [1, 3, 8, 9], 27⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩,
  ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533131096591, 2, [3, 5, 8, 9], 16⟩, ⟨5533131096599, 3, [0, 3, 8, 9], 31⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025805513239, 3, [0, 4, 9], 14⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619730999, 3, [4, 7, 8, 9], 28⟩, ⟨4433619993119, 3, [5, 6, 7, 8], 29⟩, ⟨4433620255247, 3, [5, 6, 7, 8], 37⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433617633815, 3, [4, 7, 8, 9], 21⟩,
  ⟨4433617895959, 3, [5, 7, 8, 9], 19⟩, ⟨4433636508175, 3, [4, 5, 8], 30⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433636770319, 3, [5, 6, 7, 8], 39⟩, ⟨4433636770327, 3, [3, 4, 5, 8], 31⟩, ⟨4433653023287, 3, [1, 3, 8, 9], 31⟩,
  ⟨4433650926103, 3, [0, 3, 8, 9], 27⟩, ⟨4433686577719, 3, [1, 3, 8, 9], 25⟩, ⟨4433684480535, 3, [0, 3, 8, 9], 27⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩,
  ⟨4437914698263, 2, [2, 3, 5, 7, 8], 24⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450799338039, 3, [3, 7, 8], 23⟩, ⟨4450799600151, 3, [2, 5, 7, 8], 25⟩,
  ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4571056325143, 2, [3, 4, 7, 8, 9], 20⟩, ⟨4433619730959, 3, [4, 5, 8, 9], 23⟩, ⟨4433620255287, 3, [5, 6, 7, 8], 35⟩, ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4433618158103, 3, [5, 6, 7, 8], 37⟩,
  ⟨4433651450391, 3, [3, 5, 6, 8], 29⟩, ⟨4433669800503, 3, [1, 3, 6, 8], 31⟩, ⟨4433667703319, 3, [0, 3, 6, 8], 31⟩, ⟨4433685004823, 3, [5, 6, 7, 8], 29⟩, ⟨22025805513239, 3, [0, 3, 8, 9], 17⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound476 : checkSeedIndex localPlan476 localIndex476 = true :=
  index_of_summary_map localPlan476 (by decide +kernel)

private def localTags476 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394426108521916346893506734044953041639574467031922245665, 2975254973503853785055859299898435573695317205859763248, 2969248201707520857886143356251397086945029386345185312,
  3065036480519825566048128370114929470455332533230960672, 2969248110029156325869266027198035941564970687344541729, 4501769958324537076477600872235381652551101162167795744, 396156146561457966601440116473368637305178364728486924311,
  397688637717774352865795885090237852615110868894568415263, 392420669589574734007003409178102012575299994570228039704, 2394559359067366829350780436340381062809648087049441297, 396156145099956340840137671992118789336173054446656225306,
  396347711426378149845902124103020001185580230360243507205, 2969248110027757063383897408405769837322169183338041384, 4501769958324537076477600872235381652551101162167795744, 396060362667128284370106458530100473151001847571426578453,
  2496348655437024355236529482993014314404546693107286047, 2975253511957614623296974835784883943276136535246766111, 2490341883662991832977782250947569737803049631735676960, 4214425582865943753947872057650424778259874019039772703,
  396251928993550093716049754400376070886040220162795569199, 396060362667128273140788351798013068937019263302313644071, 3256601254607680139049144342970379948138677946593841207, 3160818821779622329047399553504544000534040086641704996,
  394623662712315263980667780551058860002279224839013400610, 3160818821779622307883271846162057882137265992555626500, 103257958144688884399594204883311774258356352016636444706, 3065036479806190149918134866031519176856682010175013943,
  3065036388863750890017502100979671261236262143728418849, 3160818821781010000560470109569076892858131852373917729, 395485654824987803030806625997745832869942891255613882402, 393474216520482373605308274920266694737422985005287079955,
  392324850619183442838620400134966658328707853596202962955, 21459072667504960815462612882658991738892
]

private theorem localCoverage476 :
    indexedCliqueCoverage localPlan476 localIndex476 4433621565959 35183558156863 localTags476 = true := by decide +kernel

theorem localCovered476 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621565959 x) (upper : packedSubset x 35183558156863)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan476 localIndex476 localIndexSound476
    localCoverage476 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows476 kept (equal rfl ▸ correct) noClique absent

private def localKeys477 : List Nat := []

private def localRows477 : List SemanticReceipt := []

private theorem alignedRows477 :
    localRows477.map SemanticReceipt.core = localKeys477.map (fun c => c % 2^36) := by rfl

private def localPlan477 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide),
  batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide),
  batch5[6]'(by decide), batch5[12]'(by decide), batch5[26]'(by decide), batch5[29]'(by decide), batch6[25]'(by decide), batch6[34]'(by decide),
  batch6[55]'(by decide), batch7[39]'(by decide), batch11[23]'(by decide), batch11[31]'(by decide), batch12[55]'(by decide), batch13[0]'(by decide),
  batch13[9]'(by decide), batch13[42]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide), batch16[25]'(by decide), batch16[33]'(by decide),
  batch22[43]'(by decide), batch22[57]'(by decide), batch22[59]'(by decide), batch22[62]'(by decide), batch26[23]'(by decide), batch27[29]'(by decide),
  batch54[49]'(by decide), batch54[50]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys477.contains
  exactCore := true

private def localIndex477 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩,
  ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433619730999, 3, [4, 7, 8, 9], 28⟩, ⟨4433619993119, 3, [5, 6, 7, 8], 29⟩, ⟨4433620255247, 3, [5, 6, 7, 8], 37⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433632314135, 3, [4, 7, 8], 30⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩,
  ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩,
  ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437947990551, 3, [0, 3, 5, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩,
  ⟨4433620255287, 3, [5, 6, 7, 8], 35⟩, ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4433617896215, 3, [5, 6, 7, 8], 25⟩, ⟨4433618158103, 3, [5, 6, 7, 8], 37⟩, ⟨4433651450391, 3, [3, 5, 6, 8], 29⟩, ⟨4433687102231, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433653547575, 3, [3, 5, 6, 8], 33⟩, ⟨4433651450647, 3, [3, 5, 6, 8], 37⟩
]

private theorem localIndexSound477 : checkSeedIndex localPlan477 localIndex477 = true :=
  index_of_summary_map localPlan477 (by decide +kernel)

private def localTags477 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 3160818821781014424309125802318276298321932327715995681, 3160818821779622329130475114801738290436468950912204834, 3256601254607680160291155235517317996906463848137228322,
  3160818821779622307883596131989109277346866366801444900, 3256601254607680160291155235517317978459719774427676706, 2969248110027757084651870102167628096000749519894413348, 2969248110027757063384221852708413478256244340434141216,
  2496296040932058052439753411176789902880742588039626784, 392612218469656664961055897842464094806162614269828399135, 3160818821779622307883271846162057882137283610779127824, 3256601254607680160285962859429412098128862603280384034,
  3256601254607680139049468470333852721855206437652725796, 3448164658739854662754039080785147405874847259244298276, 3256601254607680139049144347917380033650190754422722575, 3448164658739854662754039080785147405874565784267587620,
  393953173990638189884120596174604230808681157757782462479, 395006712060500834146122458268038646626681086390243426323, 392324862311196541485843745764445320058971447945250344986, 1245159935465256268313991504622883502533169952675467273,
  392324846234678530845911645523912160178711485099598348306, 392995311662869046822343290940346972923329105877484834823, 392995311662869046822343290940346972922182376818070589446, 392899540922055471226520241657848937771984639927632859142,
  2490341791983227038891219898584627517742119195305578521, 392612193623749710521391177852974104071117836105136734239, 392708000902105601616735653748886957400351462314399957018, 1163298378750847225859
]

private theorem localCoverage477 :
    indexedCliqueCoverage localPlan477 localIndex477 4433621566215 35183558157119 localTags477 = true := by decide +kernel

theorem localCovered477 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621566215 x) (upper : packedSubset x 35183558157119)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan477 localIndex477 localIndexSound477
    localCoverage477 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows477 kept (equal rfl ▸ correct) noClique absent

private def localKeys478 : List Nat := []

private def localRows478 : List SemanticReceipt := []

private theorem alignedRows478 :
    localRows478.map SemanticReceipt.core = localKeys478.map (fun c => c % 2^36) := by rfl

private def localPlan478 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[32]'(by decide),
  batch0[41]'(by decide), batch0[57]'(by decide), batch1[4]'(by decide), batch1[27]'(by decide), batch1[36]'(by decide), batch1[37]'(by decide),
  batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch2[12]'(by decide), batch3[55]'(by decide), batch4[38]'(by decide),
  batch4[49]'(by decide), batch4[51]'(by decide), batch5[8]'(by decide), batch5[12]'(by decide), batch5[13]'(by decide), batch5[16]'(by decide),
  batch5[28]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[33]'(by decide),
  batch7[25]'(by decide), batch8[10]'(by decide), batch8[25]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[24]'(by decide),
  batch11[31]'(by decide), batch13[0]'(by decide), batch13[9]'(by decide), batch13[45]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide),
  batch15[59]'(by decide), batch16[33]'(by decide), batch16[42]'(by decide), batch18[12]'(by decide), batch22[57]'(by decide), batch22[58]'(by decide),
  batch22[59]'(by decide), batch25[9]'(by decide), batch26[3]'(by decide), batch26[21]'(by decide), batch26[23]'(by decide), batch27[29]'(by decide),
  batch27[31]'(by decide), batch46[18]'(by decide), batch47[24]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys478.contains
  exactCore := true

private def localIndex478 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682383503, 3, [3, 4, 5, 6], 23⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433619468983, 3, [0, 3, 8, 9], 36⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433619993119, 3, [5, 6, 7, 8], 29⟩, ⟨4433619993135, 3, [5, 6, 7, 8], 29⟩, ⟨4433619993231, 3, [5, 6, 7, 8], 25⟩,
  ⟨4433617371799, 3, [0, 3, 8, 9], 17⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4433684480535, 3, [0, 3, 8, 9], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435766952599, 3, [0, 3, 7], 26⟩,
  ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437977350799, 3, [3, 6, 7, 8], 31⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4571056325143, 2, [3, 4, 7, 8, 9], 20⟩, ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4433617896087, 3, [3, 5, 8, 9], 23⟩,
  ⟨4433617896215, 3, [5, 6, 7, 8], 25⟩, ⟨4433634149015, 3, [3, 5, 6, 8], 31⟩, ⟨4433653023415, 3, [3, 5, 6, 8], 35⟩, ⟨4433650926231, 3, [3, 5, 6, 8], 23⟩, ⟨4433651450391, 3, [3, 5, 6, 8], 29⟩, ⟨4433687102231, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433685004823, 3, [5, 6, 7, 8], 29⟩, ⟨4433650926487, 3, [3, 5, 6, 8], 31⟩, ⟨4433718035095, 3, [3, 5, 6, 8], 27⟩
]

private theorem localIndexSound478 : checkSeedIndex localPlan478 localIndex478 = true :=
  index_of_summary_map localPlan478 (by decide +kernel)

private def localTags478 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 392420628758361213308261835305728994605563375404284182560, 395383902158216505935192893875755557119595445554975346733, 393570071936669330257789092124399221077129613038666387456,
  3065036388862362857053071124005763397766973186510295081, 395102569030828118522923535706002744476989993659412906017, 3256601254607680139049144342970379946981235082938421268, 3448164658739854662754040110768185311049546489926844452,
  397113960567212801840142113186655103530401135287555067921, 2969248110027757063383897408405693854016615735100444699, 3065036479806190149918134866048443952720758746088800288, 2490341791984616411862855651870427919249780333820903457,
  1724076574407560015171605772399741529758173585442078751, 393474236980501762704015251730485245443116083920573562899, 393378453086396459943180712529992926882596100988314652683, 484895643166460812967108019905503469702282573416763401,
  392797815933005318486713183262476694083891647372535660557, 392324852080685080169523318338651566270814331752478937088, 392707977518614626949868671135979343658992277447311560716, 2490341791983227017628437837893518433516408450907574275,
  2975246204382524712490267794006143559950508977561796639, 395006792443582898238594594511958336040717401562539950112, 397592875745790811025107507901519109236513063956442054680, 2490341791983227017628437837893517658774004164554133532,
  2975208204693222289625038705497570232270960826511261727, 392899574536771538542272703986798315714703013995306090528, 395198319309572009160713143597789534236949969384811069464, 3160818821779622307883271846162057882137283576417488902,
  3256601254607680160223654187914584766000842253755744290, 2490341791984616411862855651906695693838219239393394724, 2394559359065967566777140795197092176018283953288843286, 393091105787912293956991791895084355349870520908369559578,
  395198285695725674331670398551831623263170729445941051423, 114088539861558208148606369770495242888653225594886
]

private theorem localCoverage478 :
    indexedCliqueCoverage localPlan478 localIndex478 4433621566087 35183558157247 localTags478 = true := by decide +kernel

theorem localCovered478 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621566087 x) (upper : packedSubset x 35183558157247)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan478 localIndex478 localIndexSound478
    localCoverage478 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows478 kept (equal rfl ▸ correct) noClique absent

private def localKeys479 : List Nat := []

private def localRows479 : List SemanticReceipt := []

private theorem alignedRows479 :
    localRows479.map SemanticReceipt.core = localKeys479.map (fun c => c % 2^36) := by rfl

private def localPlan479 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[31]'(by decide), batch1[36]'(by decide), batch2[55]'(by decide), batch3[55]'(by decide), batch3[56]'(by decide),
  batch5[59]'(by decide), batch5[60]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch13[0]'(by decide), batch13[9]'(by decide),
  batch14[42]'(by decide), batch14[49]'(by decide), batch15[59]'(by decide), batch15[60]'(by decide), batch22[57]'(by decide), batch26[2]'(by decide),
  batch27[13]'(by decide), batch45[21]'(by decide), batch46[19]'(by decide)
]
  ears := group4_sharedEarTable
  accepted := localKeys479.contains
  exactCore := true

private def localIndex479 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4433653023351, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433682907735, 3, [3, 5, 6, 8], 33⟩, ⟨4433617896023, 3, [5, 6, 7, 8], 25⟩, ⟨4433650926167, 3, [3, 5, 6, 8], 31⟩
]

private theorem localIndexSound479 : checkSeedIndex localPlan479 localIndex479 = true :=
  index_of_summary_map localPlan479 (by decide +kernel)

private def localTags479 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377401466887, 393186889682264289183689186683836726876024500059511914522, 394240477443561710941120803148032208334414230864166649887, 394048915500953471090740420917810881894882246342787731463,
  3065036388862362857052744223633632371286796787708792852, 3160818821781010000565662485658192086389384775666368545, 2394559450121303689912227688066643763914736178307530786, 103768288821696724594588098114388556169257549824026
]

private theorem localCoverage479 :
    indexedCliqueCoverage localPlan479 localIndex479 4433621566023 35183558157311 localTags479 = true := by decide +kernel

theorem localCovered479 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621566023 x) (upper : packedSubset x 35183558157311)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan479 localIndex479 localIndexSound479
    localCoverage479 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows479 kept (equal rfl ▸ correct) noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def group5_sharedEarTable : Array Nat := #[
  15446009154, 15443060034, 15476483394, 15441831234, 15439587234, 15443056194, 15446009153, 15443060033, 15476483393,
  15441831233, 15443056193, 15693355074, 15693355073, 9757566817, 9757555297, 15389468513, 15389456993, 15695701314,
  15439587233, 15194350914, 15194350913, 10899383617, 14049323154, 14049507474, 14049376914, 14049388434, 14051604114,
  14051419794, 15693334674, 14103831954, 14100882834, 11151041857, 11148092737, 11181516097, 11146863937, 11144619937,
  11148088897, 14300981394, 14301165714, 14623982994, 14671168914, 14584096914, 14052534114, 14052522594, 15389468514,
  15389456994, 14052534113, 14052522593, 11094501217, 11094489697, 14938359954, 14049323393, 9754356097
]

private def localKeys480 : List Nat := []

private def localRows480 : List SemanticReceipt := []

private theorem alignedRows480 :
    localRows480.map SemanticReceipt.core = localKeys480.map (fun c => c % 2^36) := by rfl

private def localPlan480 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[24]'(by decide), batch0[36]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch4[35]'(by decide),
  batch4[46]'(by decide), batch4[49]'(by decide), batch5[21]'(by decide), batch5[31]'(by decide), batch5[32]'(by decide), batch6[55]'(by decide),
  batch11[23]'(by decide), batch11[26]'(by decide), batch13[0]'(by decide), batch13[7]'(by decide), batch13[9]'(by decide), batch14[42]'(by decide),
  batch14[49]'(by decide), batch16[40]'(by decide), batch16[42]'(by decide), batch26[51]'(by decide), batch26[52]'(by decide), batch47[21]'(by decide),
  batch47[22]'(by decide), batch47[25]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys480.contains
  exactCore := true

private def localIndex480 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433619472911, 3, [3, 4, 8, 9], 27⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433619472951, 3, [3, 4, 8, 9], 28⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩,
  ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914698263, 2, [2, 3, 5, 7, 8], 24⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450799600151, 3, [2, 5, 7, 8], 25⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4433669800503, 3, [1, 3, 6, 8], 31⟩, ⟨4433669804567, 3, [0, 3, 6, 8], 31⟩, ⟨4433720136207, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433720136247, 3, [3, 4, 6, 8], 31⟩, ⟨4433718039063, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound480 : checkSeedIndex localPlan480 localIndex480 = true :=
  index_of_summary_map localPlan480 (by decide +kernel)

private def localTags480 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 3160818821781013743734007129036165396063799803365163041, 3160818821779622329120090362624716773851656662513090594, 2969248110029153263203346791911380522682478669691355170,
  3065036480051502770840241314264902316960506935938973728, 1825845318477346512356728625312605013567854912372604961, 394623624712559068148425909729720024496650057748911292440, 393282654576781400983285481007937655894110890403480932373,
  2394559359065967566777466185270209906016807632715976728, 394048931577739098839733363953020513175112096612626661402, 2496317963434317611062168249013555104550725611155357727, 395198300310318337565305517206543726164796137729435893791,
  394240497904540027659677928219309491845430057917293920281, 394048931577739093054933126297066634297743770272567070738, 392414692047788846272123596505689116787986962592257937435, 3448164658739854662753715037577494326590555444020318208,
  4310149646327021319544040431032937175667291914999173121, 3448164658739854662753715032651046163324459491512877061, 392510473019092964325770993199812459035416490163107270658, 392510473019092964325770993194886086302039850723198898176,
  2490341791983227038875330373699159750970933862935826432, 392707976056577766991427582586794365120652813245809164319, 392803780411930383424961029778479018189691869646878081050, 1163298660212938969092
]

private theorem localCoverage480 :
    indexedCliqueCoverage localPlan480 localIndex480 4433621570055 35183558160959 localTags480 = true := by decide +kernel

theorem localCovered480 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621570055 x) (upper : packedSubset x 35183558160959)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan480 localIndex480 localIndexSound480
    localCoverage480 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows480 kept (equal rfl ▸ correct) noClique absent

private def localKeys481 : List Nat := []

private def localRows481 : List SemanticReceipt := []

private theorem alignedRows481 :
    localRows481.map SemanticReceipt.core = localKeys481.map (fun c => c % 2^36) := by rfl

private def localPlan481 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[24]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch4[35]'(by decide),
  batch4[46]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[21]'(by decide), batch5[29]'(by decide), batch6[55]'(by decide),
  batch7[39]'(by decide), batch11[23]'(by decide), batch11[26]'(by decide), batch11[31]'(by decide), batch12[55]'(by decide), batch13[0]'(by decide),
  batch13[9]'(by decide), batch13[25]'(by decide), batch13[42]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide), batch16[25]'(by decide),
  batch16[33]'(by decide), batch36[9]'(by decide), batch47[17]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys481.contains
  exactCore := true

private def localIndex481 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433619472951, 3, [3, 4, 8, 9], 28⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩,
  ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩,
  ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4437947990551, 3, [0, 3, 5, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩,
  ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4437981545239, 3, [3, 6, 7, 8], 39⟩, ⟨4433715942167, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound481 : checkSeedIndex localPlan481 localIndex481 = true :=
  index_of_summary_map localPlan481 (by decide +kernel)

private def localTags481 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 3160818821781014084026758960609184275031558593643151393, 3160818821779622329125282817944412407074297161762209826, 2969248110029153603490906168169539545492750305870479394,
  3065036480073804196624274966717504290943236220007809056, 1825846779755977071854651646947262013816829154921938977, 395006754443782089686627169301246932657686821153187364888, 393282654576781400983285481007937655894110890403480997910,
  2394559359065967566777466026813884877488132454218076188, 394144716933637333228013105429591902374526349948657532954, 2496319425002858538710915193310988139664242063995568159, 395389863714495114600228288341800808537347874587232174111,
  394527846664458931144231791101639505682490650126433517593, 394144716933637333228013105429591902374526349948657537043, 392414692047788846272123596505689116787986962592258002962, 3448164658739854662753715037577494345037862484863422464,
  4310149646327021319544040431034146138381520591499825164, 3448164658739854662753715032651046163324459491512877061, 392510473019092964325770993199812459035416490163107270658, 392510473019092964325770993194886086302046887597616664576,
  2490341791983227038880522670561321356063937746323378176, 392707976056934578914604072557058936613015187029904850975, 392803781873432020755863948061392013420239226896354574362, 1163298660212938969092
]

private theorem localCoverage481 :
    indexedCliqueCoverage localPlan481 localIndex481 4433621570311 35183558161215 localTags481 = true := by decide +kernel

theorem localCovered481 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621570311 x) (upper : packedSubset x 35183558161215)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan481 localIndex481 localIndexSound481
    localCoverage481 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows481 kept (equal rfl ▸ correct) noClique absent

private def localKeys482 : List Nat := []

private def localRows482 : List SemanticReceipt := []

private theorem alignedRows482 :
    localRows482.map SemanticReceipt.core = localKeys482.map (fun c => c % 2^36) := by rfl

private def localPlan482 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch3[55]'(by decide), batch3[61]'(by decide),
  batch4[15]'(by decide), batch4[38]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[21]'(by decide), batch5[29]'(by decide),
  batch5[31]'(by decide), batch5[32]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide), batch7[2]'(by decide),
  batch10[52]'(by decide), batch10[55]'(by decide), batch11[26]'(by decide), batch13[0]'(by decide), batch13[9]'(by decide), batch14[42]'(by decide),
  batch14[49]'(by decide), batch15[59]'(by decide), batch16[33]'(by decide), batch16[42]'(by decide), batch26[3]'(by decide), batch46[14]'(by decide),
  batch46[21]'(by decide), batch46[45]'(by decide), batch46[46]'(by decide), batch46[51]'(by decide), batch56[42]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys482.contains
  exactCore := true

private def localIndex482 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433619468983, 3, [0, 3, 8, 9], 36⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩,
  ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4433653023415, 3, [3, 5, 6, 8], 35⟩, ⟨4433653027735, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433650930327, 3, [3, 5, 6, 8], 35⟩, ⟨4433686581903, 3, [3, 4, 6, 8], 35⟩, ⟨4433686581943, 3, [3, 4, 6, 8], 39⟩, ⟨4433684484759, 3, [3, 4, 6, 8], 31⟩, ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound482 : checkSeedIndex localPlan482 localIndex482 = true :=
  index_of_summary_map localPlan482 (by decide +kernel)

private def localTags482 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 395773016829811236008858046514333738416386775507953319968, 3065036388862362857052744223633632371291300413106556950, 394240513981704768077222431055253062246696454620318924833,
  2969248110027757063383897408405693854016615717920182288, 394527861279386103514135412992346516620880772724126973984, 3065036388862362857052744223633632371286515304142475268, 392708002364298561368259441689520639839725924729542017057,
  3065036388862362857052744223633632370134438220170203148, 392708002364298561368259441689520639673705228066156052513, 2298771080231360411963252728277938890521672313160798220, 395006755905997350544769694975226471109634129866197172249,
  1724076483106915354918522719815402479156997683134533657, 393091105787687900854116951462707361692705707414341025811, 1819864762099019161557155165113757186294802250721529863, 392995323355061933317857332159004486276697648534291808280,
  1819864762097626385824154754080475194083854305888374824, 392995323354861226611070556550730664812243813280737984536, 26563302977120680362634244161611011264552
]

private theorem localCoverage482 :
    indexedCliqueCoverage localPlan482 localIndex482 4433621570183 35183558161343 localTags482 = true := by decide +kernel

theorem localCovered482 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621570183 x) (upper : packedSubset x 35183558161343)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan482 localIndex482 localIndexSound482
    localCoverage482 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows482 kept (equal rfl ▸ correct) noClique absent

private def localKeys483 : List Nat := []

private def localRows483 : List SemanticReceipt := []

private theorem alignedRows483 :
    localRows483.map SemanticReceipt.core = localKeys483.map (fun c => c % 2^36) := by rfl

private def localPlan483 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[31]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[21]'(by decide), batch5[59]'(by decide),
  batch5[60]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch13[0]'(by decide), batch13[9]'(by decide), batch14[42]'(by decide),
  batch14[49]'(by decide), batch15[60]'(by decide), batch25[26]'(by decide), batch46[44]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys483.contains
  exactCore := true

private def localIndex483 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4433686581847, 3, [3, 4, 6, 8], 35⟩
]

private theorem localIndexSound483 : checkSeedIndex localPlan483 localIndex483 = true :=
  index_of_summary_map localPlan483 (by decide +kernel)

private def localTags483 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377401466887, 393091107249436232373375607325936537190743445983400493082, 2490341791983227017628437842841726579005755517735669775, 393761569663993243840105803612801003263415762997412364319,
  24160437477216293242412821562707325292558
]

private theorem localCoverage483 :
    indexedCliqueCoverage localPlan483 localIndex483 4433621570119 35183558161407 localTags483 = true := by decide +kernel

theorem localCovered483 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621570119 x) (upper : packedSubset x 35183558161407)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan483 localIndex483 localIndexSound483
    localCoverage483 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows483 kept (equal rfl ▸ correct) noClique absent

private def localKeys484 : List Nat := []

private def localRows484 : List SemanticReceipt := []

private theorem alignedRows484 :
    localRows484.map SemanticReceipt.core = localKeys484.map (fun c => c % 2^36) := by rfl

private def localPlan484 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[35]'(by decide), batch0[37]'(by decide),
  batch0[62]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide),
  batch1[52]'(by decide), batch3[58]'(by decide), batch4[12]'(by decide), batch4[45]'(by decide), batch4[49]'(by decide), batch5[30]'(by decide),
  batch5[32]'(by decide), batch6[26]'(by decide), batch6[45]'(by decide), batch7[32]'(by decide), batch8[7]'(by decide), batch8[19]'(by decide),
  batch8[25]'(by decide), batch11[23]'(by decide), batch11[31]'(by decide), batch13[0]'(by decide), batch13[7]'(by decide), batch13[9]'(by decide),
  batch13[34]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide), batch16[40]'(by decide), batch16[42]'(by decide), batch18[12]'(by decide),
  batch22[43]'(by decide), batch22[45]'(by decide), batch22[54]'(by decide), batch22[60]'(by decide), batch24[61]'(by decide), batch25[10]'(by decide),
  batch27[19]'(by decide), batch45[62]'(by decide), batch45[63]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys484.contains
  exactCore := true

private def localIndex484 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619470863, 3, [3, 4, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433619470903, 3, [3, 4, 8, 9], 30⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433617373719, 3, [0, 3, 8, 9], 19⟩,
  ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433636248079, 3, [3, 4, 6, 8], 29⟩, ⟨4433650926103, 3, [0, 3, 8, 9], 27⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩,
  ⟨4433684480535, 3, [0, 3, 8, 9], 27⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914698263, 2, [2, 3, 5, 7, 8], 24⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩,
  ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450799600151, 3, [2, 5, 7, 8], 25⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4571056325143, 2, [3, 4, 7, 8, 9], 20⟩,
  ⟨4433620255287, 3, [5, 6, 7, 8], 35⟩, ⟨4433620257303, 3, [3, 5, 7, 8], 47⟩, ⟨4433617635847, 3, [3, 4, 8, 9], 23⟩, ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4433636248119, 3, [3, 4, 6, 8], 33⟩, ⟨4433634150935, 3, [3, 4, 6, 8], 29⟩,
  ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩, ⟨4433636248095, 3, [3, 4, 6, 8], 33⟩, ⟨4433636248111, 3, [3, 4, 6, 8], 33⟩
]

private theorem localIndexSound484 : checkSeedIndex localPlan484 localIndex484 = true :=
  index_of_summary_map localPlan484 (by decide +kernel)

private def localTags484 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395102539800349344750713772412028908137953353580652134433, 394815192501887488676084513226278641556091388907338272794, 394815192501887480849590073807009494355682405196037554202,
  396251902686877444571983496610777633253628542421766766623, 392324900310239112089319619060250970681183212369102442535, 394330311473871207345071530289627078476039477094231576609, 1819864762099024606251564547918912246485849509666164736,
  395294104665202635266037087280400267698274937063014465560, 393378435548397729469712306421116050273904138822910283803, 3065036388862362857052744228580632881086652885080150047, 2969248200949289395960034902254344537342218849675771937,
  394144692088064896091580295086146015511384343821399687200, 3065036388862362857052744223633632370134420636574945316, 2969248201328395939153795535408567295984059873933525025, 394240497904495428891524547913505195500869307830609444896,
  393474219351829584820583323997959724782708559097168596995, 392510473019092964325770993194886086615634781455533019146, 1819864762099020182404256482548045545865983089481224204, 393186888220740347343400654577007937902157797616252420120,
  393282672114867951189716091321580255644325071440792981512, 3065036388862362857052744228567334770852520157128429577, 2969248201306095193955264912267031577710848562474123297, 394144715471689680993186305281269664617957992331021975584,
  3160818821779622307883271846162057882137265992821444611, 3065036388863755994242621083651439420812225301419655202, 392612250622714980180466098944091639081747397655149019169, 393282654576803701728484011631079191612383521262727069715,
  392324847696180168176814563727596992896142095755019554825, 21459083050197187477684136928536835985418
]

private theorem localCoverage484 :
    indexedCliqueCoverage localPlan484 localIndex484 4433621568007 35183558158911 localTags484 = true := by decide +kernel

theorem localCovered484 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621568007 x) (upper : packedSubset x 35183558158911)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan484 localIndex484 localIndexSound484
    localCoverage484 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows484 kept (equal rfl ▸ correct) noClique absent

private def localKeys485 : List Nat := []

private def localRows485 : List SemanticReceipt := []

private theorem alignedRows485 :
    localRows485.map SemanticReceipt.core = localKeys485.map (fun c => c % 2^36) := by rfl

private def localPlan485 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide),
  batch1[15]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide), batch1[52]'(by decide),
  batch3[58]'(by decide), batch4[45]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[29]'(by decide), batch6[26]'(by decide),
  batch6[45]'(by decide), batch7[39]'(by decide), batch7[47]'(by decide), batch8[7]'(by decide), batch8[19]'(by decide), batch11[23]'(by decide),
  batch11[31]'(by decide), batch12[55]'(by decide), batch13[0]'(by decide), batch13[9]'(by decide), batch13[34]'(by decide), batch13[35]'(by decide),
  batch14[42]'(by decide), batch14[49]'(by decide), batch16[25]'(by decide), batch16[33]'(by decide), batch22[43]'(by decide), batch22[45]'(by decide),
  batch22[60]'(by decide), batch24[39]'(by decide), batch24[40]'(by decide), batch24[41]'(by decide), batch24[62]'(by decide), batch27[19]'(by decide),
  batch35[58]'(by decide), batch47[13]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys485.contains
  exactCore := true

private def localIndex485 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩,
  ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩, ⟨4433619470903, 3, [3, 4, 8, 9], 30⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433636248079, 3, [3, 4, 6, 8], 29⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433669800463, 3, [1, 3, 6, 8], 31⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩,
  ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4433620255287, 3, [5, 6, 7, 8], 35⟩, ⟨4433620257303, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4433632054047, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054063, 3, [3, 4, 6, 8], 31⟩, ⟨4433632054071, 3, [3, 4, 6, 8], 31⟩, ⟨4433636248343, 3, [3, 4, 6, 8], 29⟩, ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩,
  ⟨4437910506247, 2, [0, 3, 5, 7, 8], 25⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩
]

private theorem localIndexSound485 : checkSeedIndex localPlan485 localIndex485 = true :=
  index_of_summary_map localPlan485 (by decide +kernel)

private def localTags485 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 3160818821781015445171803772626756931667436477859627041, 3160818821779622329146052243066666093180508036363714594, 3256601254607680160306732363782245744310270712460083234,
  1825877471312668210111787795853965642871855612410462244, 395294101742199360944513617793969065729083505182917591064, 393282654577115912161263440355060691668200615830365933593, 2394559359065967566777466106071061611423502635816783903,
  394527845203425620691754139508902137878486198670367588378, 394815193962898498043086458700284757349169401537475776553, 3256601254607680139049144342970379948139240840982237207, 3160818821779622329047398285834600700932165366557966372,
  393665828153411737640783166831920642306068982721411285026, 3256601254607680139049144342970379946981235082668605444, 3160818821779622329135665985529168957535537889932410916, 394240490506044808081339635488771933655261255045774311458,
  393378436919023829436033009105077997742449368246099578882, 392414692047788846272123596505689192273211584707415248905, 1819864762099019842116697106293513282073440766650814475, 393091105787912290873369442140046211680251350971909210136,
  393186889682039895059967245805556992885793232223922950151, 3065036388862362857052744228566125734358070580936970248, 2969248201283794108650905382147845076902651872988495905, 393953152067557506129220136858084674322541540267016650784,
  3160818821779622307883271846162057882137265992821379074, 3065036388863755653955061786625069671278391072599048226, 392516460882847052705193284432619324474637844551657717793, 393186873605477282929638084318740761570134701706084614163,
  392324846234678530845911645523912160179858794619816448008, 21459077857821098362472157805627042172937
]

private theorem localCoverage485 :
    indexedCliqueCoverage localPlan485 localIndex485 4433621568263 35183558159167 localTags485 = true := by decide +kernel

theorem localCovered485 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621568263 x) (upper : packedSubset x 35183558159167)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan485 localIndex485 localIndexSound485
    localCoverage485 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows485 kept (equal rfl ▸ correct) noClique absent

private def localKeys486 : List Nat := []

private def localRows486 : List SemanticReceipt := []

private theorem alignedRows486 :
    localRows486.map SemanticReceipt.core = localKeys486.map (fun c => c % 2^36) := by rfl

private def localPlan486 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide),
  batch1[4]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch3[55]'(by decide),
  batch4[38]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[8]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[63]'(by decide), batch8[19]'(by decide), batch8[25]'(by decide),
  batch10[52]'(by decide), batch10[55]'(by decide), batch11[31]'(by decide), batch13[0]'(by decide), batch13[9]'(by decide), batch14[42]'(by decide),
  batch14[49]'(by decide), batch15[59]'(by decide), batch16[33]'(by decide), batch16[42]'(by decide), batch22[48]'(by decide), batch22[60]'(by decide),
  batch25[22]'(by decide), batch27[19]'(by decide), batch36[8]'(by decide), batch46[18]'(by decide), batch46[20]'(by decide), batch56[20]'(by decide),
  batch56[42]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys486.contains
  exactCore := true

private def localIndex486 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433619468983, 3, [0, 3, 8, 9], 36⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩, ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩, ⟨4433684480535, 3, [0, 3, 8, 9], 27⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4433617373847, 3, [0, 3, 8, 9], 25⟩, ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩, ⟨4437977352983, 3, [3, 6, 7, 8], 31⟩, ⟨4433650926487, 3, [3, 5, 6, 8], 31⟩, ⟨4433650928279, 3, [3, 5, 6, 8], 31⟩, ⟨4433686579855, 3, [3, 4, 6, 8], 35⟩,
  ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound486 : checkSeedIndex localPlan486 localIndex486 = true :=
  index_of_summary_map localPlan486 (by decide +kernel)

private def localTags486 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 3065036480207610028955312884513542783720112680601714720, 395677208090288218420259514005867932635206171048848523297, 3256601254607680139049144342970379946981235082937831439,
  393378486701023332104768492217036393778882076074987749412, 3160818821779622307883271846162057882137265992552943629, 392707976056912283273630661708882958331640074195372867618, 3256601254607680139049144342970379946981235082936848387,
  392612193623749715625704566595305382119169412337223401508, 3256601254607680139049144342970379946981235082668609538, 392612193623749715625704566595305382119169412294273728548, 2490341791983227017628437837893518433516408450907574274,
  2975233050644777539215546333649430397265799587465003039, 394144740317618931754477441305001471273107465405846323232, 2490341791983227017628437837893517658774004143078969379, 394432035001575830373469731829243454820426076639241175071,
  2969248110027757063383897408405769357692749397795082261, 394336305182806729725821224581706185505531507581793665056, 2969248110027757063383897408405693855168974225328574469, 394336305182806729725821224581694096247335361290046603296,
  1439999539809244942341
]

private theorem localCoverage486 :
    indexedCliqueCoverage localPlan486 localIndex486 4433621568135 35183558159295 localTags486 = true := by decide +kernel

theorem localCovered486 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621568135 x) (upper : packedSubset x 35183558159295)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan486 localIndex486 localIndexSound486
    localCoverage486 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows486 kept (equal rfl ▸ correct) noClique absent

private def localKeys487 : List Nat := []

private def localRows487 : List SemanticReceipt := []

private theorem alignedRows487 :
    localRows487.map SemanticReceipt.core = localKeys487.map (fun c => c % 2^36) := by rfl

private def localPlan487 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[31]'(by decide),
  batch0[33]'(by decide), batch0[35]'(by decide), batch0[37]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[15]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[46]'(by decide), batch1[49]'(by decide), batch1[52]'(by decide),
  batch2[55]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch5[62]'(by decide),
  batch6[62]'(by decide), batch8[19]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch13[0]'(by decide), batch13[9]'(by decide),
  batch14[42]'(by decide), batch14[49]'(by decide), batch15[60]'(by decide), batch22[60]'(by decide), batch25[21]'(by decide), batch27[19]'(by decide),
  batch36[6]'(by decide), batch46[19]'(by decide), batch56[20]'(by decide), batch56[21]'(by decide), batch56[42]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys487.contains
  exactCore := true

private def localIndex487 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩,
  ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619470863, 3, [3, 4, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩,
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩, ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩,
  ⟨4437977350743, 3, [3, 6, 7, 8], 31⟩, ⟨4433650926167, 3, [3, 5, 6, 8], 31⟩, ⟨4433686579855, 3, [3, 4, 6, 8], 35⟩, ⟨4433686579791, 3, [3, 4, 6, 8], 35⟩, ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound487 : checkSeedIndex localPlan487 localIndex487 = true :=
  index_of_summary_map localPlan487 (by decide +kernel)

private def localTags487 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 2975235973670353286502280285085796827463333771682512927, 394432080308572609681474746219917923703358115202012872736, 3160818821779622307883271846162057882137283640842981409,
  395485649070549455566115483129122280237228749009660936226, 3065036388862362857052744223633632370134420636575076371, 394527842280310834817805885292407463552202213728603734049, 3160818821779622307883271846162057882137283597893373956,
  392708002364008658486351843887889476218921043770084687906, 3160818821779622307883271846162057882137265992821641236, 392708000902507021155448925684204643502633239030958129186, 2394559359065967566777140790297240270102682613890682899,
  394910973473169305303968643945121985464023282600097284122, 395868780263318714564513213732737063805626114752045383711, 3065036388862362857052744223633632371291018972490698774, 394432075924246102969773925703125540397664905140612759585,
  2969248110027757063383897408405693854016615735100641313, 394623624712804380109864330837563431503756426342446465056, 2490341791983227017628437837893519006519539805882421271, 396060318821989950232984564721252237455712783883997020191,
  1245159935487556992208201850742354278852162499376451608, 392324852080685080169523318338651491043843563723328520210, 395389835945561201144322330662835473895830453229465833504, 2298771080231360433298722904377711073150961783316680735,
  395006755905997350544707387412924053178091763910246531097, 1819864762097626364566892603669791612537383816184139802, 393570017952052570841548935878285598546161332171247779864, 2298771080231360433215644886955494514284915957766426636,
  396156102715717524594050088551678262063566410516897857561, 24160437798332986463994398912894558670858
]

private theorem localCoverage487 :
    indexedCliqueCoverage localPlan487 localIndex487 4433621568071 35183558159359 localTags487 = true := by decide +kernel

theorem localCovered487 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621568071 x) (upper : packedSubset x 35183558159359)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan487 localIndex487 localIndexSound487
    localCoverage487 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows487 kept (equal rfl ▸ correct) noClique absent

private def localKeys488 : List Nat := []

private def localRows488 : List SemanticReceipt := []

private theorem alignedRows488 :
    localRows488.map SemanticReceipt.core = localKeys488.map (fun c => c % 2^36) := by rfl

private def localPlan488 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[23]'(by decide), batch0[24]'(by decide), batch0[27]'(by decide), batch0[35]'(by decide), batch0[37]'(by decide),
  batch0[62]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide),
  batch1[52]'(by decide), batch4[35]'(by decide), batch4[45]'(by decide), batch4[49]'(by decide), batch5[21]'(by decide), batch5[31]'(by decide),
  batch5[32]'(by decide), batch6[26]'(by decide), batch6[45]'(by decide), batch7[47]'(by decide), batch8[7]'(by decide), batch8[19]'(by decide),
  batch11[23]'(by decide), batch11[26]'(by decide), batch11[31]'(by decide), batch13[0]'(by decide), batch13[7]'(by decide), batch13[9]'(by decide),
  batch13[34]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide), batch16[40]'(by decide), batch16[42]'(by decide), batch24[61]'(by decide),
  batch24[63]'(by decide), batch26[50]'(by decide), batch27[19]'(by decide), batch36[34]'(by decide), batch45[62]'(by decide), batch45[63]'(by decide),
  batch46[52]'(by decide), batch47[13]'(by decide), batch47[25]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys488.contains
  exactCore := true

private def localIndex488 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619470863, 3, [3, 4, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433619470903, 3, [3, 4, 8, 9], 30⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433636248079, 3, [3, 4, 6, 8], 29⟩, ⟨4433669800463, 3, [1, 3, 6, 8], 31⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩,
  ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914698263, 2, [2, 3, 5, 7, 8], 24⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩,
  ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450799600151, 3, [2, 5, 7, 8], 25⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4433636248119, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433636252183, 3, [3, 4, 6, 8], 29⟩, ⟨4433665612311, 3, [3, 4, 6, 8], 33⟩, ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩, ⟨4437912601103, 2, [2, 3, 5, 7, 8], 25⟩, ⟨4433636248095, 3, [3, 4, 6, 8], 33⟩, ⟨4433636248111, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433684486679, 3, [3, 4, 6, 8], 25⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩, ⟨4433718039063, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound488 : checkSeedIndex localPlan488 localIndex488 = true :=
  index_of_summary_map localPlan488 (by decide +kernel)

private def localTags488 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 3160818821781015785464555366511661490383338599981645857, 392324869618704728140358336782869483640392738713056055338, 2394559359067360704179905144131534378893114755508080651,
  394719410069081732951251829669438875738642163566534131738, 395006758828532309557328503843745864044046596141498372102, 2969248110027757063383897408405769652843469391339589658, 2496347193556268571070086677065973822130816261908660256,
  395964556849917213918556041968587287468476782965489139743, 392510473019092964325770993194886011111963133787394543651, 3448164658739854662753715037579912288912219503824343040, 478910794206901344620352703497810947747839970958643214,
  392702034961701200433065786573279799759915476177399185421, 3448164658739854662753715037600463714245670827683614732, 1825829241803230975065209822513528868014100491549806596, 393186888220740346322553553814192547512033975320947785752,
  393282672114801048954120499452155648489507126351980072968, 2394559359065967566777465313750750879450731715795750921, 392995323355061936401541989397116885363594846833158848538, 395198287156580590392056435559225595714969188257693831191,
  3256601254607680139049144342970379948129952175340851207, 3160818821779622329135666064796017116474569170048057380, 392803754105168525175080354863534597386480126156310052898, 3448164658739854662753715032651046163324459491512877061,
  3256601254607680139049468707998997119487362368131829764, 2298771171242104572830817444991630339602460769175994404, 395006725213972350201357662238994641023635965197214679065, 393186888220472737380171186336494118892762194983143215111,
  4996332118799255107921580068892
]

private theorem localCoverage488 :
    indexedCliqueCoverage localPlan488 localIndex488 4433621572103 35183558163007 localTags488 = true := by decide +kernel

theorem localCovered488 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621572103 x) (upper : packedSubset x 35183558163007)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan488 localIndex488 localIndexSound488
    localCoverage488 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows488 kept (equal rfl ▸ correct) noClique absent

private def localKeys489 : List Nat := []

private def localRows489 : List SemanticReceipt := []

private theorem alignedRows489 :
    localRows489.map SemanticReceipt.core = localKeys489.map (fun c => c % 2^36) := by rfl

private def localPlan489 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[23]'(by decide), batch0[24]'(by decide), batch0[27]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide),
  batch0[62]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide),
  batch1[52]'(by decide), batch4[35]'(by decide), batch4[45]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[21]'(by decide),
  batch5[29]'(by decide), batch6[26]'(by decide), batch6[45]'(by decide), batch7[39]'(by decide), batch7[47]'(by decide), batch8[7]'(by decide),
  batch8[19]'(by decide), batch11[23]'(by decide), batch11[26]'(by decide), batch11[31]'(by decide), batch12[55]'(by decide), batch13[0]'(by decide),
  batch13[9]'(by decide), batch13[34]'(by decide), batch13[35]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide), batch16[25]'(by decide),
  batch16[33]'(by decide), batch24[61]'(by decide), batch24[62]'(by decide), batch27[19]'(by decide), batch35[58]'(by decide), batch36[8]'(by decide),
  batch45[62]'(by decide), batch45[63]'(by decide), batch46[52]'(by decide), batch47[13]'(by decide), batch47[17]'(by decide), batch56[22]'(by decide),
  batch56[23]'(by decide), batch56[42]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys489.contains
  exactCore := true

private def localIndex489 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433619470903, 3, [3, 4, 8, 9], 30⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433636248079, 3, [3, 4, 6, 8], 29⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433669800463, 3, [1, 3, 6, 8], 31⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩,
  ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩,
  ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4433636248119, 3, [3, 4, 6, 8], 33⟩, ⟨4433636248343, 3, [3, 4, 6, 8], 29⟩, ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩, ⟨4437910506247, 2, [0, 3, 5, 7, 8], 25⟩, ⟨4437977352983, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433636248095, 3, [3, 4, 6, 8], 33⟩, ⟨4433636248111, 3, [3, 4, 6, 8], 33⟩, ⟨4433684486679, 3, [3, 4, 6, 8], 25⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩, ⟨4433715942167, 3, [3, 4, 6, 8], 31⟩, ⟨4433686579743, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433686579759, 3, [3, 4, 6, 8], 33⟩, ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound489 : checkSeedIndex localPlan489 localIndex489 = true :=
  index_of_summary_map localPlan489 (by decide +kernel)

private def localTags489 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 3160818821781016125752114742767402661554662448493101089, 3448164658739854662753715037605300044720746315868012578, 395958580769966080534525649055196640986326186240923144210,
  3448164658739854662753715032651046163324477079672918043, 3256601254607680139049467361144413262327834317361778690, 1251162413321401674217149038348769246684534468565401636, 392324865234199816147649582171814985490390740626721406994,
  393659844674742380969539753465248818816948551690009776164, 2490341791983227038891219898616135148070171278423298048, 392899567229709374958630145707594800325628919513998163999, 394719410069104026210238288982672165433845499551666864154,
  2490341791983227017628437837893517659909192737038209030, 394623598405708004897153533410720561999924744049662099487, 392995356969599595012309108081868037838104298919607336986, 2394559359067356280431248426382413757300094585760452653,
  392995370123114330990435371677347044741858463042368372762, 395294068127884708445688255357846885556059767963842646039, 2969248110027757063383897408405769413032981683349426183, 2496361808193536697822087948805230343763515823236382752,
  396634998803607401163315068216110664323695251462165626911, 392414692047788846272123596505689116787986962592257216555, 3448164658739854662753715037600463714254678026938355724, 1245160025918472249893470326816017516708745490574610433,
  392324850619183442838620400134966658327560544067395977234, 392702034961701200433065786573279875724755725864638418954, 2490341791983227038818528138744713355469289592684417024, 392899540922679894835471004517265601585175734757273632799,
  392995352585094683019538045670826634214919861215227215898, 1163299223128532783110
]

private theorem localCoverage489 :
    indexedCliqueCoverage localPlan489 localIndex489 4433621572359 35183558163263 localTags489 = true := by decide +kernel

theorem localCovered489 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621572359 x) (upper : packedSubset x 35183558163263)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan489 localIndex489 localIndexSound489
    localCoverage489 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows489 kept (equal rfl ▸ correct) noClique absent

private def localKeys490 : List Nat := []

private def localRows490 : List SemanticReceipt := []

private theorem alignedRows490 :
    localRows490.map SemanticReceipt.core = localKeys490.map (fun c => c % 2^36) := by rfl

private def localPlan490 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide),
  batch1[4]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch3[61]'(by decide),
  batch4[38]'(by decide), batch4[49]'(by decide), batch5[21]'(by decide), batch5[31]'(by decide), batch5[32]'(by decide), batch5[59]'(by decide),
  batch5[63]'(by decide), batch6[63]'(by decide), batch8[19]'(by decide), batch10[52]'(by decide), batch11[26]'(by decide), batch13[0]'(by decide),
  batch13[9]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide), batch16[42]'(by decide), batch25[22]'(by decide), batch27[19]'(by decide),
  batch46[20]'(by decide), batch46[45]'(by decide), batch46[51]'(by decide), batch56[42]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys490.contains
  exactCore := true

private def localIndex490 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433619468983, 3, [0, 3, 8, 9], 36⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩, ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩,
  ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433650928279, 3, [3, 5, 6, 8], 31⟩, ⟨4433686581903, 3, [3, 4, 6, 8], 35⟩, ⟨4433684484759, 3, [3, 4, 6, 8], 31⟩, ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound490 : checkSeedIndex localPlan490 localIndex490 = true :=
  index_of_summary_map localPlan490 (by decide +kernel)

private def localTags490 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 395198320771385862028708879114235432280519207804800663584, 3065036388862362857052744223633632371290455988176293906, 393953162298581882203208085890112546051641953199287566369,
  2969248110027757063383897408405693854016615713625280526, 394144712548664097759682306693084688597524492305049911328, 3065036388862362857052744223633632371286515304141950981, 392803777489462325967526540840477264256809754260997799969,
  3065036388862362857052744223633632370134438220170203140, 392803777489462325967526540840477264072342313523902283809, 1881585646042951651332
]

private theorem localCoverage490 :
    indexedCliqueCoverage localPlan490 localIndex490 4433621572231 35183558163391 localTags490 = true := by decide +kernel

theorem localCovered490 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621572231 x) (upper : packedSubset x 35183558163391)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan490 localIndex490 localIndexSound490
    localCoverage490 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows490 kept (equal rfl ▸ correct) noClique absent

private def localKeys491 : List Nat := []

private def localRows491 : List SemanticReceipt := []

private theorem alignedRows491 :
    localRows491.map SemanticReceipt.core = localKeys491.map (fun c => c % 2^36) := by rfl

private def localPlan491 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[31]'(by decide),
  batch0[33]'(by decide), batch0[35]'(by decide), batch0[37]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[15]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[46]'(by decide), batch1[49]'(by decide), batch1[52]'(by decide),
  batch2[55]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide), batch4[49]'(by decide), batch5[21]'(by decide), batch5[59]'(by decide),
  batch5[60]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch8[19]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide),
  batch13[0]'(by decide), batch13[9]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide), batch15[60]'(by decide), batch25[21]'(by decide),
  batch25[26]'(by decide), batch27[19]'(by decide), batch27[21]'(by decide), batch46[44]'(by decide), batch56[42]'(by decide), batch56[43]'(by decide),
  batch56[60]'(by decide), batch56[61]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys491.contains
  exactCore := true

private def localIndex491 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩,
  ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619470863, 3, [3, 4, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩,
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩,
  ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩, ⟨4433686581839, 3, [3, 4, 6, 8], 31⟩, ⟨4433686581847, 3, [3, 4, 6, 8], 35⟩, ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩, ⟨4437912338967, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433617382023, 3, [0, 3, 4, 8], 37⟩, ⟨4433619479111, 3, [3, 4, 6, 8], 41⟩
]

private theorem localIndexSound491 : checkSeedIndex localPlan491 localIndex491 = true :=
  index_of_summary_map localPlan491 (by decide +kernel)

private def localTags491 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 396060345128818722288196308838386835876787530502848380959, 2969248110027757063383897408405769652845158254085935140, 395677232935570746209575523802013944671125450576984342560,
  2490341791983227017628437837893517659910037170558472216, 394910947165716112723656948349807686050497543768788434975, 2969248110027757063383897408405769468377998914657783834, 394815205654933911046803334650137022456323776423061946400,
  2969248110027757063383897408405693855170663148203282457, 394815205654933911046803334650116470680496839579672838176, 1819864762097626364784643439009142771787737087823056920, 395485666607810867970508211449409421712481205135605301272,
  2298771080231360433298722904364412926028407586376454185, 395198320771653462804205078444970578695155442335396528153, 1819864762097626364566892841354278952417056215236153373, 393570019413576510619062219309804284297590037347527360536,
  1724076483106940216435495496916801594573608038303469608, 393761559433391194232316586946488270387082322322927386643, 287354607644018638535705856585844507328859906379354125, 3160818821779622307883271846162057882137265992555692036,
  394432061309252034489336870509049842551146413368782618658, 3256601254607680139049144342970379946981235082937896979, 394144715472046494617920015594394215076858095392476430372, 3160818821779622307883271846162057882137265992552943637,
  392707981903030341767773630176314930204699858471473119266, 3256601254607680139049144342970379946981235082936848387, 392612193623838920307993600759252944252529291789498122276, 438091583530
]

private theorem localCoverage491 :
    indexedCliqueCoverage localPlan491 localIndex491 4433621572167 35183558163455 localTags491 = true := by decide +kernel

theorem localCovered491 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621572167 x) (upper : packedSubset x 35183558163455)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan491 localIndex491 localIndexSound491
    localCoverage491 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows491 kept (equal rfl ▸ correct) noClique absent

private def localKeys492 : List Nat := []

private def localRows492 : List SemanticReceipt := []

private theorem alignedRows492 :
    localRows492.map SemanticReceipt.core = localKeys492.map (fun c => c % 2^36) := by rfl

private def localPlan492 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group5_sharedEarTable
  accepted := localKeys492.contains
  exactCore := true

private def localIndex492 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound492 : checkSeedIndex localPlan492 localIndex492 = true :=
  index_of_summary_map localPlan492 (by decide +kernel)

private def localTags492 : Array Nat :=
  #[
  45
]

private theorem localCoverage492 :
    indexedCliqueCoverage localPlan492 localIndex492 4433621566983 35183558162431 localTags492 = true := by decide +kernel

theorem localCovered492 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621566983 x) (upper : packedSubset x 35183558162431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan492 localIndex492 localIndexSound492
    localCoverage492 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows492 kept (equal rfl ▸ correct) noClique absent

private def localKeys493 : List Nat := []

private def localRows493 : List SemanticReceipt := []

private theorem alignedRows493 :
    localRows493.map SemanticReceipt.core = localKeys493.map (fun c => c % 2^36) := by rfl

private def localPlan493 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[33]'(by decide), batch0[35]'(by decide), batch0[37]'(by decide),
  batch0[62]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide),
  batch3[58]'(by decide), batch3[60]'(by decide), batch4[14]'(by decide), batch4[42]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide),
  batch5[29]'(by decide), batch5[32]'(by decide), batch6[26]'(by decide), batch6[44]'(by decide), batch7[27]'(by decide), batch7[39]'(by decide),
  batch8[19]'(by decide), batch11[23]'(by decide), batch11[31]'(by decide), batch12[55]'(by decide), batch13[0]'(by decide), batch13[7]'(by decide),
  batch13[9]'(by decide), batch13[34]'(by decide), batch13[35]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide), batch16[25]'(by decide),
  batch16[33]'(by decide), batch16[34]'(by decide), batch22[49]'(by decide), batch24[61]'(by decide), batch26[49]'(by decide), batch27[15]'(by decide),
  batch27[17]'(by decide), batch45[59]'(by decide), batch47[16]'(by decide), batch50[43]'(by decide), batch56[42]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys493.contains
  exactCore := true

private def localIndex493 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619470863, 3, [3, 4, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩, ⟨4433615537687, 3, [4, 7, 8, 9], 29⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433619469879, 3, [3, 4, 8, 9], 33⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433636247063, 3, [3, 4, 6, 8], 29⟩, ⟨4433648829975, 3, [4, 5, 8, 9], 27⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩,
  ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437910504215, 2, [0, 3, 5, 7, 8], 24⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914698263, 2, [2, 3, 5, 7, 8], 24⟩,
  ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩,
  ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450799339031, 3, [3, 4, 7, 8], 33⟩, ⟨4433617372695, 3, [3, 4, 8, 9], 29⟩, ⟨4433636248119, 3, [3, 4, 6, 8], 33⟩, ⟨4433665607191, 3, [3, 4, 6, 8], 33⟩, ⟨4433686578719, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433686578743, 3, [3, 4, 6, 8], 33⟩, ⟨4433636247071, 3, [3, 4, 6, 8], 33⟩, ⟨4433715938839, 3, [3, 4, 6, 8], 33⟩, ⟨4433684481559, 3, [3, 4, 6, 8], 29⟩, ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound493 : checkSeedIndex localPlan493 localIndex493 = true :=
  index_of_summary_map localPlan493 (by decide +kernel)

private def localTags493 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 2496357424112332398650253240218357131181534910401806368, 396539245600812100158688951143387987796398533861393301535, 3256601254607680139049144342970379948133048395788255257,
  3160818821779622329052590820382458848420550829939687460, 394144703779966483866855322202064620480150142548300791842, 393755625646046499023187150154445637323653359323900411917, 3448164658739854662753715037623433636865371711390158848,
  2394559359067360023625556376292412054982854088639647759, 394719410069104035057579828768615890453056617590552461338, 395006760290033946888288537312874579864243451257052336134, 2298771080231360411963252649049852175067862900222070809,
  393091105787889989128425305345632359026998132783472836633, 393186888220472738401018287099309509282886017278449029127, 3160818821779622307883271846162133146014470228505202719, 3065036388863750209442385091488973342994988412898115618,
  392516436036494090847785601210766716452825048225945878561, 2490341791983227017628437837893518433516408450907574277, 396635026572116218212466155254043417107809508948061454367, 394815196886436994332695889426662576398283748106215292954,
  2969248110027757063384221615010555440210684113573187628, 2496300425548475472589342375238165316322669003901304864, 392899568691188711884492285084470515998109551699116949535, 3160818821779622307883271846162057882137283636547686420,
  3065036388863762459701055509528137106816164373706571810, 393665835461477449730934323965747472589013877843919241249, 395677178859651961266852765715558442612786933117704732691, 392324863772698178816746663968130152775255312047588184097,
  1245159935465256268345144018125910147055820309784498187, 392324849157681805507717481931281825611277524411463434258, 392606253990397082379418389884082981290099090214359732234, 2490341791983227038813335921109505338826638173200322560,
  392899540922657594090272473894124065866903086395767652383, 392995351123593045688635127467141801498636841559294672922, 1163299223124237881350
]

private theorem localCoverage493 :
    indexedCliqueCoverage localPlan493 localIndex493 4433621569031 35183558160191 localTags493 = true := by decide +kernel

theorem localCovered493 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621569031 x) (upper : packedSubset x 35183558160191)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan493 localIndex493 localIndexSound493
    localCoverage493 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows493 kept (equal rfl ▸ correct) noClique absent

private def localKeys494 : List Nat := []

private def localRows494 : List SemanticReceipt := []

private theorem alignedRows494 :
    localRows494.map SemanticReceipt.core = localKeys494.map (fun c => c % 2^36) := by rfl

private def localPlan494 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[6]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[41]'(by decide),
  batch1[4]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch4[14]'(by decide),
  batch4[38]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[8]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[63]'(by decide), batch8[19]'(by decide), batch10[52]'(by decide),
  batch10[55]'(by decide), batch11[31]'(by decide), batch13[0]'(by decide), batch13[9]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide),
  batch16[33]'(by decide), batch16[34]'(by decide), batch22[48]'(by decide), batch25[22]'(by decide), batch25[24]'(by decide), batch27[15]'(by decide),
  batch27[16]'(by decide), batch27[17]'(by decide), batch50[43]'(by decide), batch56[20]'(by decide), batch56[42]'(by decide), batch56[43]'(by decide),
  batch56[60]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys494.contains
  exactCore := true

private def localIndex494 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615276687, 3, [3, 4, 8, 9], 27⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433619468983, 3, [0, 3, 8, 9], 36⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831119, 3, [3, 5, 6, 8], 35⟩, ⟨4433686579727, 3, [3, 4, 6, 8], 29⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450799339031, 3, [3, 4, 7, 8], 33⟩, ⟨4433617373847, 3, [0, 3, 8, 9], 25⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4433686578719, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433686578735, 3, [3, 4, 6, 8], 33⟩, ⟨4433686578743, 3, [3, 4, 6, 8], 33⟩, ⟨4433684481559, 3, [3, 4, 6, 8], 29⟩, ⟨4433686579855, 3, [3, 4, 6, 8], 35⟩, ⟨4437914436111, 3, [3, 6, 7, 8], 35⟩, ⟨4437912338967, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433617382023, 3, [0, 3, 4, 8], 37⟩
]

private theorem localIndexSound494 : checkSeedIndex localPlan494 localIndex494 = true :=
  index_of_summary_map localPlan494 (by decide +kernel)

private def localTags494 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 395581453425679061485174244932860258272601369016990236704, 3065036388862362857052744223633632371290737480332677140, 394048950577572593553538629553007744358920687215989358625,
  2969248110027757063383897408405693854016615713625542667, 394336277414275608528782936478848142678042874007187947552, 3065036388862362857052744223633632371286515304141950981, 392803780412577104355361376441564352074138748854697328673,
  3065036388862362857052744223633632370134438220170203140, 392803780412554803610162845818422816171398659756095832097, 2298771080231360411963252728277938890521672313160798212, 396251907071404646420880680187959658340867508527697625113,
  1724076483106915354918522640592075575936835283236098072, 393186888220493656238667266355589088732964898265410043923, 1819864762099019161557154531289665961106790938376146952, 393091105787889989447606177675027749035229487746866806808,
  1819864762097626386031846628412196911114338245120757800, 393091105787666981995620871443612391852503004131807002648, 26563510668995012084351274645545948680232
]

private theorem localCoverage494 :
    indexedCliqueCoverage localPlan494 localIndex494 4433621569159 35183558160319 localTags494 = true := by decide +kernel

theorem localCovered494 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621569159 x) (upper : packedSubset x 35183558160319)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan494 localIndex494 localIndexSound494
    localCoverage494 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows494 kept (equal rfl ▸ correct) noClique absent

private def localKeys495 : List Nat := []

private def localRows495 : List SemanticReceipt := []

private theorem alignedRows495 :
    localRows495.map SemanticReceipt.core = localKeys495.map (fun c => c % 2^36) := by rfl

private def localPlan495 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group5_sharedEarTable
  accepted := localKeys495.contains
  exactCore := true

private def localIndex495 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound495 : checkSeedIndex localPlan495 localIndex495 = true :=
  index_of_summary_map localPlan495 (by decide +kernel)

private def localTags495 : Array Nat :=
  #[
  425204711431
]

private theorem localCoverage495 :
    indexedCliqueCoverage localPlan495 localIndex495 4433621569095 35183558160383 localTags495 = true := by decide +kernel

theorem localCovered495 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621569095 x) (upper : packedSubset x 35183558160383)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan495 localIndex495 localIndexSound495
    localCoverage495 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows495 kept (equal rfl ▸ correct) noClique absent

private def localKeys496 : List Nat := []

private def localRows496 : List SemanticReceipt := []

private theorem alignedRows496 :
    localRows496.map SemanticReceipt.core = localKeys496.map (fun c => c % 2^36) := by rfl

private def localPlan496 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group5_sharedEarTable
  accepted := localKeys496.contains
  exactCore := true

private def localIndex496 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound496 : checkSeedIndex localPlan496 localIndex496 = true :=
  index_of_summary_map localPlan496 (by decide +kernel)

private def localTags496 : Array Nat :=
  #[
  87
]

private theorem localCoverage496 :
    indexedCliqueCoverage localPlan496 localIndex496 4433621573127 35183558164479 localTags496 = true := by decide +kernel

theorem localCovered496 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621573127 x) (upper : packedSubset x 35183558164479)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan496 localIndex496 localIndexSound496
    localCoverage496 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows496 kept (equal rfl ▸ correct) noClique absent

private def localKeys497 : List Nat := [4433621697047, 4433621697055, 4433621697079]

private def localRows497 : List SemanticReceipt := [(ofCompact SevenBitmap.row47 SevenBitmap.bank47 SevenBitmap.checked47), (ofCompact SevenBitmap.row48 SevenBitmap.bank48 SevenBitmap.checked48), (ofCompact SevenBitmap.row49 SevenBitmap.bank49 SevenBitmap.checked49)]

private theorem alignedRows497 :
    localRows497.map SemanticReceipt.core = localKeys497.map (fun c => c % 2^36) := by rfl

private def localPlan497 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[37]'(by decide), batch0[55]'(by decide), batch0[62]'(by decide),
  batch1[0]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide), batch1[36]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[18]'(by decide),
  batch2[27]'(by decide), batch4[49]'(by decide), batch5[6]'(by decide), batch5[12]'(by decide), batch5[26]'(by decide), batch5[32]'(by decide),
  batch5[34]'(by decide), batch6[31]'(by decide), batch6[53]'(by decide), batch6[56]'(by decide), batch6[57]'(by decide), batch7[23]'(by decide),
  batch7[32]'(by decide), batch7[44]'(by decide), batch8[16]'(by decide), batch8[17]'(by decide), batch8[25]'(by decide), batch8[32]'(by decide),
  batch11[23]'(by decide), batch11[31]'(by decide), batch12[57]'(by decide), batch13[0]'(by decide), batch13[6]'(by decide), batch14[42]'(by decide),
  batch14[49]'(by decide), batch16[40]'(by decide), batch16[42]'(by decide), batch18[12]'(by decide), batch22[19]'(by decide), batch22[43]'(by decide),
  batch22[56]'(by decide), batch22[57]'(by decide), batch22[62]'(by decide), batch26[23]'(by decide), batch44[15]'(by decide), batch47[18]'(by decide),
  batch53[51]'(by decide), batch54[48]'(by decide), batch54[49]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys497.contains
  exactCore := true

private def localIndex497 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433653023247, 3, [1, 3, 8, 9], 27⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433686577679, 3, [1, 3, 8, 9], 27⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩,
  ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619730999, 3, [4, 7, 8, 9], 28⟩, ⟨4433619993119, 3, [5, 6, 7, 8], 29⟩, ⟨4433620255247, 3, [5, 6, 7, 8], 37⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433617895959, 3, [5, 7, 8, 9], 19⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433636377111, 3, [4, 5, 8, 9], 27⟩, ⟨4433636770319, 3, [5, 6, 7, 8], 39⟩, ⟨4433636770327, 3, [3, 4, 5, 8], 31⟩, ⟨4433653023287, 3, [1, 3, 8, 9], 31⟩,
  ⟨4433650926103, 3, [0, 3, 8, 9], 27⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433686577719, 3, [1, 3, 8, 9], 25⟩, ⟨4433684480535, 3, [0, 3, 8, 9], 27⟩, ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩,
  ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437910635031, 3, [2, 5, 7, 8], 43⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914567191, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450799600151, 3, [2, 5, 7, 8], 25⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4571056325143, 2, [3, 4, 7, 8, 9], 20⟩, ⟨4433619730959, 3, [4, 5, 8, 9], 23⟩, ⟨4433620255287, 3, [5, 6, 7, 8], 35⟩,
  ⟨4433617633815, 3, [4, 5, 8, 9], 23⟩, ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4433618158103, 3, [5, 6, 7, 8], 37⟩, ⟨4433651450391, 3, [3, 5, 6, 8], 29⟩, ⟨22025805513239, 3, [0, 3, 8, 9], 17⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4433653678607, 3, [3, 5, 6, 8], 37⟩, ⟨4433653547575, 3, [3, 5, 6, 8], 33⟩
]

private theorem localIndexSound497 : checkSeedIndex localPlan497 localIndex497 = true :=
  index_of_summary_map localPlan497 (by decide +kernel)

private def localTags497 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 397299537661039888502928634720859871358859602886016499745, 2975250588932038535883642869164964866111910343338951728, 2969248201640617601427873516523144928273343848520941600,
  2400588145066624592275244717834030203324916392876113952, 395868799262973797871911211177203125015956283572344520730, 3448164658739854662753715032651046164480776369900552223, 395868799262237884169395443593807888593372744463442903077,
  3448164658739854662753715032651046163324477126919524384, 3256601254607680139049467281928340190729335586833829936, 1251172644657992604572219541445380337786813296911712292, 3639730985919905678927973802494165374348972149657763858,
  392420704756467618425398877633764726869449077713336270887, 395479683129520623988840290564953660387837975452996079631, 395096559244304151774250703803202233621254828097142525952, 3256601254607680139049144347957274825508805787549241344,
  395773016830010550258936926244446584688293898063185575972, 3065036388862362857052744228597558137711115605261160479, 2969248200926992393924656467173504420945580249265078305, 394719376454633279022903553129564213171019353728649068576,
  2969248110027757063383897408405693854028138556830191663, 4501769958324537076477600872235381652551101162167795744, 392995323355084237486960580176085615437745151474796990516, 2496301886648693604999046105696665612950187224852332575,
  397401246573527428793215595664489545515064795514189905951, 3065036388862362857052744228596349193436875603029000379, 2969248200926982525580244398090295585811234654051762209, 394719376453986557411985203697388772360951525492329087008,
  270851575830
]

private theorem localCoverage497 :
    indexedCliqueCoverage localPlan497 localIndex497 4433621697031 35183558287935 localTags497 = true := by decide +kernel

theorem localCovered497 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621697031 x) (upper : packedSubset x 35183558287935)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan497 localIndex497 localIndexSound497
    localCoverage497 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows497 kept (equal rfl ▸ correct) noClique absent

private def localKeys498 : List Nat := []

private def localRows498 : List SemanticReceipt := []

private theorem alignedRows498 :
    localRows498.map SemanticReceipt.core = localKeys498.map (fun c => c % 2^36) := by rfl

private def localPlan498 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide), batch1[27]'(by decide),
  batch1[36]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch4[49]'(by decide),
  batch4[51]'(by decide), batch5[6]'(by decide), batch5[12]'(by decide), batch5[26]'(by decide), batch5[29]'(by decide), batch6[31]'(by decide),
  batch6[34]'(by decide), batch6[55]'(by decide), batch6[56]'(by decide), batch7[39]'(by decide), batch8[16]'(by decide), batch8[32]'(by decide),
  batch11[23]'(by decide), batch11[31]'(by decide), batch12[50]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide), batch16[25]'(by decide),
  batch16[33]'(by decide), batch22[43]'(by decide), batch22[57]'(by decide), batch22[59]'(by decide), batch22[62]'(by decide), batch27[2]'(by decide),
  batch47[18]'(by decide), batch54[48]'(by decide), batch54[49]'(by decide), batch54[50]'(by decide), batch56[12]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys498.contains
  exactCore := true

private def localIndex498 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩,
  ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619730999, 3, [4, 7, 8, 9], 28⟩, ⟨4433619993119, 3, [5, 6, 7, 8], 29⟩, ⟨4433620255247, 3, [5, 6, 7, 8], 37⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩,
  ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433636770319, 3, [5, 6, 7, 8], 39⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩,
  ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩,
  ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4433620255287, 3, [5, 6, 7, 8], 35⟩, ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4433617896215, 3, [5, 6, 7, 8], 25⟩, ⟨4433618158103, 3, [5, 6, 7, 8], 37⟩, ⟨4433682514719, 3, [4, 5, 6, 8], 27⟩,
  ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4433653678607, 3, [3, 5, 6, 8], 37⟩, ⟨4433653547575, 3, [3, 5, 6, 8], 33⟩, ⟨4433651450647, 3, [3, 5, 6, 8], 37⟩, ⟨4433634673175, 3, [5, 6, 7, 8], 39⟩
]

private theorem localIndexSound498 : checkSeedIndex localPlan498 localIndex498 = true :=
  index_of_summary_map localPlan498 (by decide +kernel)

private def localTags498 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 3160818821781015785448978159018571247161656745142648865, 3160818821779622329151244460693411573745624830496210978, 2969248110029154964646335494672392565662507701677326370,
  3065036480185308603181661924302109809055692891074134048, 392899578830488730840518697396613340630555532037264642071, 3160818821779622307883271846162133441161249426347986970, 3065036388863749188688745434465692248452517690112999458,
  395581422733654060461264977976240055145279501102823374881, 3448164658739854662753715032651046163324459491512881164, 393851406617350617076834546848591949530596075917551865872, 393851406617350617076834546843642607188200014441026031616,
  3256601254607680139049144347936722865210768972237639680, 394910964612858836658085170197950172365584754601865773092, 2298771172067231464502680401069685341065753581042798618, 394815189578817300209149785928919437847500661438291771417,
  394910945703946866429212729793299778284828565676818108440, 1819864762097626364779451147112114475428656436131401754, 392995323354861226611070556550730664812243813280737984536, 3256601254607680139049467202686879435953250953140113413,
  2490341791983284206427513642045079381520864036499030052, 3256601254607680139049144342970379948134737232763686926, 3160818821779622329037012186783651776190435630977712164, 392516428729275812519592634534840428777351270269842620450,
  63
]

private theorem localCoverage498 :
    indexedCliqueCoverage localPlan498 localIndex498 4433621697287 35183558288191 localTags498 = true := by decide +kernel

theorem localCovered498 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621697287 x) (upper : packedSubset x 35183558288191)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan498 localIndex498 localIndexSound498
    localCoverage498 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows498 kept (equal rfl ▸ correct) noClique absent

private def localKeys499 : List Nat := []

private def localRows499 : List SemanticReceipt := []

private theorem alignedRows499 :
    localRows499.map SemanticReceipt.core = localKeys499.map (fun c => c % 2^36) := by rfl

private def localPlan499 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[32]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[27]'(by decide), batch1[36]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch3[55]'(by decide),
  batch4[38]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[8]'(by decide), batch5[12]'(by decide), batch5[13]'(by decide),
  batch5[16]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[33]'(by decide),
  batch7[25]'(by decide), batch8[10]'(by decide), batch8[16]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide),
  batch12[49]'(by decide), batch12[50]'(by decide), batch13[0]'(by decide), batch13[6]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide),
  batch15[59]'(by decide), batch16[33]'(by decide), batch16[42]'(by decide), batch22[53]'(by decide), batch22[57]'(by decide), batch22[59]'(by decide),
  batch25[7]'(by decide), batch26[3]'(by decide), batch46[18]'(by decide), batch46[22]'(by decide), batch46[38]'(by decide), batch46[39]'(by decide),
  batch46[40]'(by decide), batch46[49]'(by decide), batch54[48]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys499.contains
  exactCore := true

private def localIndex499 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433619468983, 3, [0, 3, 8, 9], 36⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433619993119, 3, [5, 6, 7, 8], 29⟩, ⟨4433619993135, 3, [5, 6, 7, 8], 29⟩,
  ⟨4433619993231, 3, [5, 6, 7, 8], 25⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩,
  ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914567191, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4433617502871, 3, [0, 3, 8, 9], 25⟩, ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4433617896215, 3, [5, 6, 7, 8], 25⟩,
  ⟨4433636377239, 3, [3, 5, 6, 8], 39⟩, ⟨4433653023415, 3, [3, 5, 6, 8], 35⟩, ⟨4433650926487, 3, [3, 5, 6, 8], 31⟩, ⟨4433651057303, 3, [3, 5, 6, 8], 31⟩, ⟨4433682514839, 3, [3, 4, 5, 6, 8], 41⟩, ⟨4433682514575, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433682514615, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433686708887, 3, [3, 4, 5, 6, 8], 35⟩, ⟨4433653678607, 3, [3, 5, 6, 8], 37⟩
]

private theorem localIndexSound499 : checkSeedIndex localPlan499 localIndex499 = true :=
  index_of_summary_map localPlan499 (by decide +kernel)

private def localTags499 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 396635060186631575737747187108504526063539461064132460576, 395964521774144134802956751984829054259804304102269653034, 2298771080231360433309107181170041837426543589217865735,
  395389885637309575063739115555026848005618834234851065881, 393378466240557924699282486260126511499796407926056292379, 3160818821779622307883271846162057882137265992552943629, 2304735559892370018588410855456357485773525960607662114,
  392708003825532589756779992494747220592911583985595449369, 3256601254607680139049144342970379946981235082936782850, 2394559450076704581694234069687608593140329889489158180, 2298771080231360411963573686513702058307969668283957274,
  392899542383757814945023870843553667116861591879432142873, 392516412652869313091927242709479828433555089650483138565, 2490341791983227017628437837893518433516408450907574273, 396730810466445912013405478191549719799447120373841133599,
  395677232935836962695249670481895419940197115079240847404, 1724076483106915354918522640592075778858056934355636255, 393186888220538257729064327601872160169510194988422004755, 3160818821779622307883271851095759821691267257379196936,
  1251140490551528409347496499411930151966912771194486818, 393282658870722986044191448823250768851039236362828185618, 393947180280968139792078956171249679127915959744945721353, 2394559359065967566777140795194674287485003683465859077,
  392803793565467420488568191314178836846414977530633060378, 392708041824575160360307466057890209995747590519425339438, 335275954178
]

private theorem localCoverage499 :
    indexedCliqueCoverage localPlan499 localIndex499 4433621697159 35183558288319 localTags499 = true := by decide +kernel

theorem localCovered499 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621697159 x) (upper : packedSubset x 35183558288319)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan499 localIndex499 localIndexSound499
    localCoverage499 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows499 kept (equal rfl ▸ correct) noClique absent

private def localKeys500 : List Nat := []

private def localRows500 : List SemanticReceipt := []

private theorem alignedRows500 :
    localRows500.map SemanticReceipt.core = localKeys500.map (fun c => c % 2^36) := by rfl

private def localPlan500 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[31]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide),
  batch8[16]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch13[0]'(by decide), batch13[6]'(by decide), batch14[42]'(by decide),
  batch14[49]'(by decide), batch15[60]'(by decide), batch22[57]'(by decide), batch26[2]'(by decide), batch45[21]'(by decide), batch46[19]'(by decide),
  batch46[37]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys500.contains
  exactCore := true

private def localIndex500 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914567191, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433617895991, 3, [5, 6, 7, 8], 29⟩, ⟨4433653023351, 3, [3, 5, 6, 8], 35⟩, ⟨4433617896023, 3, [5, 6, 7, 8], 25⟩, ⟨4433650926167, 3, [3, 5, 6, 8], 31⟩,
  ⟨4433682514519, 3, [3, 5, 6, 8], 39⟩
]

private theorem localIndexSound500 : checkSeedIndex localPlan500 localIndex500 = true :=
  index_of_summary_map localPlan500 (by decide +kernel)

private def localTags500 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377401466887, 393091107249436232373375607325936537190743445983400493082, 393570020784112023676186954995430000245289152046997508114, 2298771080231360433215644886956703587673416554022309900,
  393186889682264284079458553421047921455472696886004678681, 393761568202447006018478415872999283218022695045866590215, 5625290208779343693147604717572
]

private theorem localCoverage500 :
    indexedCliqueCoverage localPlan500 localIndex500 4433621697095 35183558288383 localTags500 = true := by decide +kernel

theorem localCovered500 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621697095 x) (upper : packedSubset x 35183558288383)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan500 localIndex500 localIndexSound500
    localCoverage500 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows500 kept (equal rfl ▸ correct) noClique absent

private def localKeys501 : List Nat := []

private def localRows501 : List SemanticReceipt := []

private theorem alignedRows501 :
    localRows501.map SemanticReceipt.core = localKeys501.map (fun c => c % 2^36) := by rfl

private def localPlan501 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[24]'(by decide), batch0[36]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch4[35]'(by decide),
  batch4[46]'(by decide), batch4[49]'(by decide), batch5[21]'(by decide), batch5[31]'(by decide), batch5[32]'(by decide), batch6[31]'(by decide),
  batch6[55]'(by decide), batch7[44]'(by decide), batch8[32]'(by decide), batch11[23]'(by decide), batch11[26]'(by decide), batch11[31]'(by decide),
  batch12[53]'(by decide), batch12[57]'(by decide), batch13[0]'(by decide), batch13[6]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide),
  batch16[40]'(by decide), batch16[42]'(by decide), batch47[18]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys501.contains
  exactCore := true

private def localIndex501 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433619472911, 3, [3, 4, 8, 9], 27⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433619472951, 3, [3, 4, 8, 9], 28⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩,
  ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩,
  ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4437910635031, 3, [2, 5, 7, 8], 43⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914567191, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450799600151, 3, [2, 5, 7, 8], 25⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound501 : checkSeedIndex localPlan501 localIndex501 = true :=
  index_of_summary_map localPlan501 (by decide +kernel)

private def localTags501 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 3160818821781014764591492881715482641864444204921520161, 3160818821779622329135667411662691006597716853009940514, 2969248110029153603501290761887818126569425923408658466,
  3065036480118405687026528509859110536670319365639438368, 3160818821779622307883271846162133367368643636270665748, 3065036388863749528955535306373435144679217084265398306, 393378460393681645292003458688345722171982582085218074657,
  3448164658739854662753715032651046163324459491512881168, 393468282732134144862244960091800745420339340581334421516, 393468282732134144862244960086855029836955097443646509056, 3256601254607680139049144347931887106592078238705127424,
  395006741199658042719023812038408081016365598122282057764, 3256601254607680139049144342970379948133048305593946138, 3160818821779622329042205830519740807881190060744310820, 393570013567592261381274430566456180255585110114261270562,
  3160818821779622307883271846162057882137265992555626500, 3256601254607680160208077059649656963252862510040350754, 3256601254607680139049467281916250360674552676199039012, 2298771171486068994890568089652471427481439061468643364,
  394719379377012119888212574517751221182596115576928206873, 392995323354861226951352923471669128275618420712773259269, 4996329701095189549769340293145
]

private theorem localCoverage501 :
    indexedCliqueCoverage localPlan501 localIndex501 4433621701127 35183558292031 localTags501 = true := by decide +kernel

theorem localCovered501 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621701127 x) (upper : packedSubset x 35183558292031)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan501 localIndex501 localIndexSound501
    localCoverage501 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows501 kept (equal rfl ▸ correct) noClique absent

private def localKeys502 : List Nat := []

private def localRows502 : List SemanticReceipt := []

private theorem alignedRows502 :
    localRows502.map SemanticReceipt.core = localKeys502.map (fun c => c % 2^36) := by rfl

private def localPlan502 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[24]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide),
  batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch4[35]'(by decide), batch4[46]'(by decide),
  batch4[49]'(by decide), batch4[51]'(by decide), batch5[21]'(by decide), batch5[29]'(by decide), batch6[55]'(by decide), batch7[39]'(by decide),
  batch8[32]'(by decide), batch11[23]'(by decide), batch11[26]'(by decide), batch11[31]'(by decide), batch12[50]'(by decide), batch14[42]'(by decide),
  batch14[49]'(by decide), batch16[25]'(by decide), batch16[33]'(by decide), batch27[2]'(by decide), batch47[17]'(by decide), batch57[1]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys502.contains
  exactCore := true

private def localIndex502 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433619472951, 3, [3, 4, 8, 9], 28⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩,
  ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4433682514719, 3, [4, 5, 6, 8], 27⟩, ⟨4433715942167, 3, [3, 4, 6, 8], 31⟩, ⟨4433669931543, 3, [1, 3, 6, 8], 33⟩
]

private theorem localIndexSound502 : checkSeedIndex localPlan502 localIndex502 = true :=
  index_of_summary_map localPlan502 (by decide +kernel)

private def localTags502 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 3160818821781014084016374049974628859438407235133374497, 3160818821779622329130474956341786429108717655171530786, 2969248110029152242366630622813059769368973293335609378,
  3065036480096104261237302481319811239241466065406984224, 2969248110027757063384221615003373938275647306874355745, 2496297502433695383327094486601530335230740942418935840, 392707999440960781993856193768845598740014963169660239903,
  3160818821779622307883271846162057882137283619367555088, 3256601254607680160280770483339087923436918387574571042, 3256601254607680139049468391104481226430177568875020324, 3065036388862362878341485867136755677741449989631705124,
  3160818821781013743734007049808002881798336309914370081, 2490341791983227038875642374191051979335665356536676386, 392707996517957506991851067190269191382852345850595639327, 394144715472046485770386359314405031540021643186024677402,
  2394559359065967566777140790296031345438540145846390788, 392803781873409719670383050517312014238591971103080382490, 3256601254607680139049467281910205713135066030454865951, 2298771171486068994869798902212287469422218381591969828,
  394432035001575827651174127920192704603740464470409478169, 392899540922055471566802608578787401235359229861704241157, 4996329701150529219040515526678
]

private theorem localCoverage502 :
    indexedCliqueCoverage localPlan502 localIndex502 4433621701383 35183558292287 localTags502 = true := by decide +kernel

theorem localCovered502 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621701383 x) (upper : packedSubset x 35183558292287)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan502 localIndex502 localIndexSound502
    localCoverage502 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows502 kept (equal rfl ▸ correct) noClique absent

private def localKeys503 : List Nat := []

private def localRows503 : List SemanticReceipt := []

private theorem alignedRows503 :
    localRows503.map SemanticReceipt.core = localKeys503.map (fun c => c % 2^36) := by rfl

private def localPlan503 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch3[61]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[21]'(by decide), batch5[32]'(by decide), batch5[59]'(by decide),
  batch5[61]'(by decide), batch6[2]'(by decide), batch11[13]'(by decide), batch20[24]'(by decide), batch20[25]'(by decide), batch22[4]'(by decide),
  batch26[3]'(by decide), batch44[61]'(by decide), batch45[19]'(by decide), batch46[14]'(by decide), batch46[16]'(by decide), batch46[38]'(by decide),
  batch46[40]'(by decide), batch46[49]'(by decide), batch54[14]'(by decide), batch56[59]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys503.contains
  exactCore := true

private def localIndex503 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4433615409823, 3, [3, 4, 5, 8], 35⟩, ⟨4433615409839, 3, [3, 4, 5, 8], 35⟩, ⟨4433619604111, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433653023415, 3, [3, 5, 6, 8], 35⟩, ⟨4433619604151, 3, [3, 4, 5, 8], 29⟩, ⟨4433617506967, 3, [3, 4, 5, 8], 27⟩, ⟨4433653027735, 3, [3, 5, 6, 8], 35⟩, ⟨4433653158551, 3, [3, 5, 6, 8], 35⟩, ⟨4433682514839, 3, [3, 4, 5, 6, 8], 41⟩,
  ⟨4433682514615, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433686708887, 3, [3, 4, 5, 6, 8], 35⟩, ⟨4433617507223, 3, [3, 4, 5, 8], 29⟩, ⟨4433619608079, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound503 : checkSeedIndex localPlan503 localIndex503 = true :=
  index_of_summary_map localPlan503 (by decide +kernel)

private def localTags503 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 2298771080231360433226029242986867664033609567615586318, 484907243835705425441416250798070215702787938678603801, 2490341791983227017628437837893518433516408450907574281,
  1251155014289557803228664129556660212694568289514360852, 6184773899435859842382844727306
]

private theorem localCoverage503 :
    indexedCliqueCoverage localPlan503 localIndex503 4433621701255 35183558292415 localTags503 = true := by decide +kernel

theorem localCovered503 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621701255 x) (upper : packedSubset x 35183558292415)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan503 localIndex503 localIndexSound503
    localCoverage503 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows503 kept (equal rfl ▸ correct) noClique absent

private def localKeys504 : List Nat := []

private def localRows504 : List SemanticReceipt := []

private theorem alignedRows504 :
    localRows504.map SemanticReceipt.core = localKeys504.map (fun c => c % 2^36) := by rfl

private def localPlan504 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch4[49]'(by decide), batch44[26]'(by decide), batch54[13]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys504.contains
  exactCore := true

private def localIndex504 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433615409783, 3, [3, 4, 5, 8], 35⟩, ⟨4433617506903, 3, [3, 4, 5, 8], 35⟩
]

private theorem localIndexSound504 : checkSeedIndex localPlan504 localIndex504 = true :=
  index_of_summary_map localPlan504 (by decide +kernel)

private def localTags504 : Array Nat :=
  #[
  389110287289137116271314955406392832593184804261658631, 304947593261
]

private theorem localCoverage504 :
    indexedCliqueCoverage localPlan504 localIndex504 4433621701191 35183558292479 localTags504 = true := by decide +kernel

theorem localCovered504 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621701191 x) (upper : packedSubset x 35183558292479)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan504 localIndex504 localIndexSound504
    localCoverage504 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows504 kept (equal rfl ▸ correct) noClique absent

private def localKeys505 : List Nat := []

private def localRows505 : List SemanticReceipt := []

private theorem alignedRows505 :
    localRows505.map SemanticReceipt.core = localKeys505.map (fun c => c % 2^36) := by rfl

private def localPlan505 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide),
  batch1[15]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide), batch1[52]'(by decide),
  batch3[42]'(by decide), batch4[49]'(by decide), batch5[30]'(by decide), batch5[32]'(by decide), batch6[20]'(by decide), batch6[21]'(by decide),
  batch6[26]'(by decide), batch7[32]'(by decide), batch8[3]'(by decide), batch11[23]'(by decide), batch11[31]'(by decide), batch12[52]'(by decide),
  batch13[34]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide), batch16[40]'(by decide), batch16[42]'(by decide), batch18[12]'(by decide),
  batch22[41]'(by decide), batch22[43]'(by decide), batch22[45]'(by decide), batch22[54]'(by decide), batch22[60]'(by decide), batch27[4]'(by decide),
  batch36[26]'(by decide), batch46[53]'(by decide), batch53[51]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys505.contains
  exactCore := true

private def localIndex505 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩,
  ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433617373719, 3, [0, 3, 8, 9], 19⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433650926103, 3, [0, 3, 8, 9], 27⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩,
  ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450799600151, 3, [2, 5, 7, 8], 25⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4571056325143, 2, [3, 4, 7, 8, 9], 20⟩,
  ⟨4433620126231, 3, [3, 5, 7, 8], 31⟩, ⟨4433620255287, 3, [5, 6, 7, 8], 35⟩, ⟨4433620257303, 3, [3, 5, 7, 8], 47⟩, ⟨4433617635847, 3, [3, 4, 8, 9], 23⟩, ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩,
  ⟨4437910635023, 3, [2, 5, 7, 8], 43⟩, ⟨4433684613655, 3, [3, 4, 6, 8], 29⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound505 : checkSeedIndex localPlan505 localIndex505 = true :=
  index_of_summary_map localPlan505 (by decide +kernel)

private def localTags505 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395006712060881328722478284925764705144143899967218647073, 392324872541708002802164173190239149072962155694576308250, 2969248110027757063384222882653974461652953978635948042,
  2496298963957633799721294986539757507242562930077663264, 392803781873788838804174965423609158956203006258799706143, 3160818821779622307883271846162057882137283627958931473, 3065036388863760077703717479374269427227232762333495330,
  395581422734367682946472913104755252250826088774415548449, 395006712060500834146122458268038646626681086390243426323, 392324862311196541485843745764445320058972010899498799129, 1724076483106915375848672624228355155815947424801296394,
  393186889682017594314768715182415457167520566282848567315, 393378438380525466766935927308762830459883919546899697672, 2969248110027757063384220743492377337097071402364178441, 2496320886125376395477244566985006803226834094887338016,
  394240473059346706934549959123485144823192708617288548383, 3160818821779622307883271846162057882137283580712390672, 3065036388863754973390327944748142744532272429511475234, 392612211162103869670292425324745271128799472008084717601,
  393186889682017594314768715182415457167520566282848567315, 393378438380525466766935927308762830459883919546901598216, 1819864762097626385834539347804798699401723122509418505, 393091105787666982335903238364550855315877611563575214104,
  393186873605499583674836614941882297288407367638569062407, 3065036388862362857052744228567334254342841664036868104, 2969248200926982185375761771571111656684295322809270305, 394048909654835425187009007683618629703547342961179164704,
  270851641347
]

private theorem localCoverage505 :
    indexedCliqueCoverage localPlan505 localIndex505 4433621699079 35183558289983 localTags505 = true := by decide +kernel

theorem localCovered505 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621699079 x) (upper : packedSubset x 35183558289983)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan505 localIndex505 localIndexSound505
    localCoverage505 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows505 kept (equal rfl ▸ correct) noClique absent

private def localKeys506 : List Nat := []

private def localRows506 : List SemanticReceipt := []

private theorem alignedRows506 :
    localRows506.map SemanticReceipt.core = localKeys506.map (fun c => c % 2^36) := by rfl

private def localPlan506 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide), batch1[52]'(by decide), batch3[42]'(by decide),
  batch4[49]'(by decide), batch4[51]'(by decide), batch5[29]'(by decide), batch6[20]'(by decide), batch6[21]'(by decide), batch6[26]'(by decide),
  batch8[3]'(by decide), batch8[7]'(by decide), batch11[23]'(by decide), batch11[31]'(by decide), batch12[50]'(by decide), batch13[34]'(by decide),
  batch14[42]'(by decide), batch14[49]'(by decide), batch16[25]'(by decide), batch16[33]'(by decide), batch22[43]'(by decide), batch22[45]'(by decide),
  batch22[60]'(by decide), batch24[61]'(by decide), batch27[4]'(by decide), batch35[58]'(by decide), batch36[19]'(by decide), batch45[62]'(by decide),
  batch45[63]'(by decide), batch46[50]'(by decide), batch47[18]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys506.contains
  exactCore := true

private def localIndex506 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4433620255287, 3, [5, 6, 7, 8], 35⟩, ⟨4433620257303, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4433636248119, 3, [3, 4, 6, 8], 33⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4437910506247, 2, [0, 3, 5, 7, 8], 25⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4433636248095, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433636248111, 3, [3, 4, 6, 8], 33⟩, ⟨4433686711063, 3, [3, 4, 6, 8], 29⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound506 : checkSeedIndex localPlan506 localIndex506 = true :=
  index_of_summary_map localPlan506 (by decide +kernel)

private def localTags506 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 2969248201640611135959054576219195171649803986306990113, 393857395942115731837294376499603985294695714529612988448, 392324865234199816147649582171814985490390740626721411102,
  393659844674742380969539753465248818171311383180203331610, 1819864762099022904798191409899573336181254686281109504, 394623627635562346213055415346474324562962171378458492952, 393186873605700290381623390550156118752861202943663411222,
  3065036388862362857052744228599975528176975517247213592, 2969248200904686204125177012380681565193003977192636449, 393953127222341879895038831343516496663807806344079147040, 3065036388862362857052744223633632370134420636574683164,
  2969248201216891532586023825648149205552305192422211617, 393761585740422055582601031264714628222881970669551157280, 393282655947719711382385612415881103418473197050963103746, 392414692047788846272123596505689192217871071122978967560,
  1819864762099019501834330185351423022791837994470346762, 392995323355084234063055862782146021994970296895797788696, 393091107249189538185019869666392194408988744632662036514, 3065036388862362857052744228566125697457545554804805639,
  2969248201216891532726215840828589551522628593311154209, 393953149144531929020798742846793249587117332715756650528, 3160818821779622307883271846162057882137265992821313538, 3065036388863754292820402994433909759850136040882044962,
  392516457959286259073110661665392222216025290619727511585, 393091092634173164875990687629543867246158530510948139027, 392324846234678530845911645523912160179858513140544573447, 21459072665524239827626082249569141723144
]

private theorem localCoverage506 :
    indexedCliqueCoverage localPlan506 localIndex506 4433621699335 35183558290239 localTags506 = true := by decide +kernel

theorem localCovered506 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621699335 x) (upper : packedSubset x 35183558290239)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan506 localIndex506 localIndexSound506
    localCoverage506 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows506 kept (equal rfl ▸ correct) noClique absent

private def localKeys507 : List Nat := []

private def localRows507 : List SemanticReceipt := []

private theorem alignedRows507 :
    localRows507.map SemanticReceipt.core = localKeys507.map (fun c => c % 2^36) := by rfl

private def localPlan507 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[8]'(by decide), batch5[32]'(by decide), batch5[59]'(by decide),
  batch5[61]'(by decide), batch5[63]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide), batch12[50]'(by decide), batch12[52]'(by decide),
  batch14[49]'(by decide), batch16[33]'(by decide), batch16[42]'(by decide), batch20[20]'(by decide), batch20[21]'(by decide), batch22[2]'(by decide),
  batch22[48]'(by decide), batch22[60]'(by decide), batch25[22]'(by decide), batch27[4]'(by decide), batch44[57]'(by decide), batch46[18]'(by decide),
  batch46[20]'(by decide), batch46[38]'(by decide), batch46[49]'(by decide), batch54[11]'(by decide), batch56[59]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys507.contains
  exactCore := true

private def localIndex507 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4433615407775, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407791, 3, [3, 4, 5, 8], 35⟩, ⟨4433619602063, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433617373847, 3, [0, 3, 8, 9], 25⟩, ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4433619602103, 3, [3, 4, 5, 8], 29⟩, ⟨4433650926487, 3, [3, 5, 6, 8], 31⟩,
  ⟨4433650928279, 3, [3, 5, 6, 8], 31⟩, ⟨4433682514839, 3, [3, 4, 5, 6, 8], 41⟩, ⟨4433686708887, 3, [3, 4, 5, 6, 8], 35⟩, ⟨4433617505175, 3, [3, 5, 6, 8], 25⟩, ⟨4433619608079, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound507 : checkSeedIndex localPlan507 localIndex507 = true :=
  index_of_summary_map localPlan507 (by decide +kernel)

private def localTags507 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 394623626174261415610082628497919480460654153942270279712, 394336277323376383406894918052858257262647744182900428807, 383128271127730055642469953512130217047629358579388436,
  3256601254607680139049144342970379946981235082668605486, 7476905086843145076671772436227607780315081752735191067, 114089097383910045821961421003223087151082581065732
]

private theorem localCoverage507 :
    indexedCliqueCoverage localPlan507 localIndex507 4433621699207 35183558290367 localTags507 = true := by decide +kernel

theorem localCovered507 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621699207 x) (upper : packedSubset x 35183558290367)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan507 localIndex507 localIndexSound507
    localCoverage507 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows507 kept (equal rfl ▸ correct) noClique absent

private def localKeys508 : List Nat := []

private def localRows508 : List SemanticReceipt := []

private theorem alignedRows508 :
    localRows508.map SemanticReceipt.core = localKeys508.map (fun c => c % 2^36) := by rfl

private def localPlan508 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[27]'(by decide), batch0[37]'(by decide), batch1[15]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide),
  batch4[49]'(by decide), batch5[60]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch8[3]'(by decide), batch20[17]'(by decide),
  batch20[18]'(by decide), batch20[19]'(by decide), batch20[21]'(by decide), batch21[16]'(by decide), batch22[1]'(by decide), batch22[2]'(by decide),
  batch44[58]'(by decide), batch45[18]'(by decide), batch56[58]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys508.contains
  exactCore := true

private def localIndex508 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4433615407711, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615407727, 3, [3, 4, 5, 8], 29⟩, ⟨4433615407735, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407791, 3, [3, 4, 5, 8], 35⟩, ⟨4433615931991, 3, [3, 5, 7, 8], 33⟩, ⟨4433619601999, 3, [3, 5, 6, 8], 27⟩, ⟨4433619602063, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433619602255, 3, [3, 5, 6, 8], 29⟩, ⟨4433617504855, 3, [3, 5, 6, 8], 31⟩, ⟨4433619608135, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound508 : checkSeedIndex localPlan508 localIndex508 = true :=
  index_of_summary_map localPlan508 (by decide +kernel)

private def localTags508 : Array Nat :=
  #[
  392707990671882660253635109154290096498260618498240151559, 393851399309664021738431236146962474192912896793393303555, 2394559359065967566777464996840518323540532558402555906, 287435080104668260876305895778152016271196376015831066,
  392612193623972718313720835945622584739942850000956817412, 394042953944741770105704579399325218648723605425788616717, 7381150422745509081322878239233775607418971489498107914, 393761569664214861897950154403678607697809831984793583624,
  7189588480204175230953626515749831624023254834637639684, 71
]

private theorem localCoverage508 :
    indexedCliqueCoverage localPlan508 localIndex508 4433621699143 35183558290431 localTags508 = true := by decide +kernel

theorem localCovered508 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621699143 x) (upper : packedSubset x 35183558290431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan508 localIndex508 localIndexSound508
    localCoverage508 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows508 kept (equal rfl ▸ correct) noClique absent

private def localKeys509 : List Nat := []

private def localRows509 : List SemanticReceipt := []

private theorem alignedRows509 :
    localRows509.map SemanticReceipt.core = localKeys509.map (fun c => c % 2^36) := by rfl

private def localPlan509 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[24]'(by decide), batch0[27]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide),
  batch1[15]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide), batch1[52]'(by decide),
  batch3[42]'(by decide), batch4[35]'(by decide), batch4[49]'(by decide), batch5[21]'(by decide), batch5[31]'(by decide), batch5[32]'(by decide),
  batch6[20]'(by decide), batch6[21]'(by decide), batch6[26]'(by decide), batch8[3]'(by decide), batch8[7]'(by decide), batch11[23]'(by decide),
  batch11[26]'(by decide), batch11[31]'(by decide), batch12[52]'(by decide), batch13[34]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide),
  batch16[42]'(by decide), batch24[61]'(by decide), batch27[4]'(by decide), batch36[26]'(by decide), batch36[33]'(by decide), batch45[62]'(by decide),
  batch45[63]'(by decide), batch46[53]'(by decide), batch47[18]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys509.contains
  exactCore := true

private def localIndex509 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩,
  ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩,
  ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4433636248119, 3, [3, 4, 6, 8], 33⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4437910635023, 3, [2, 5, 7, 8], 43⟩, ⟨4437912470031, 3, [3, 5, 7, 8], 39⟩, ⟨4433636248095, 3, [3, 4, 6, 8], 33⟩,
  ⟨4433636248111, 3, [3, 4, 6, 8], 33⟩, ⟨4433684613655, 3, [3, 4, 6, 8], 29⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound509 : checkSeedIndex localPlan509 localIndex509 = true :=
  index_of_summary_map localPlan509 (by decide +kernel)

private def localTags509 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 2969248201640612156826924843385001706804505478581846049, 394144738856117290340180926010176966854885199014399115296, 392324847696180168176814563727596992894994504755530895375,
  393851406617350617076834546843642606837711595561272807454, 1819864762099024265844582581602566490023926093817974784, 395006755905283730760636123635254863471090522558570233880, 393282654577026709180469317862494548795110022500306063386,
  3065036388862362857052744228581841640882756092511784988, 2969248200926987970191577902689232744439686985171468321, 394240471597822774983629768434632775203560918049582284832, 3065036388862362857052744223633632370134420636574814223,
  2969248201283794108469174992099126109904084501465792545, 394048933038861623842585166626343105183143104030384914464, 393378436919023829436033009105077997742449368246099578883, 392414692047788846272123596505689192273211584819084398601,
  1819864762099019842121889640836535652494702568635174923, 393091105787912290192804708298169284753502136108372787224, 393186889681995293569570184559273921449247935496616022050, 3065036388862362857052744228567334623278004613204873224,
  2969248201283794108604174710421031628245877406025515041, 394240496442971497280782878208421726547378466076590407712, 3160818821779622307883271846162057882137265992821379075, 3065036388863755313672696371021693978926197909575958562,
  392612238930657279702656786411615697908792088539185676321, 393186873605477282929638084318740761570134701706084614163, 392324846234678530845911645523912160179858794619816513544, 21459077857900330151763880987112405209097
]

private theorem localCoverage509 :
    indexedCliqueCoverage localPlan509 localIndex509 4433621703175 35183558294079 localTags509 = true := by decide +kernel

theorem localCovered509 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621703175 x) (upper : packedSubset x 35183558294079)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan509 localIndex509 localIndexSound509
    localCoverage509 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows509 kept (equal rfl ▸ correct) noClique absent

private def localKeys510 : List Nat := []

private def localRows510 : List SemanticReceipt := []

private theorem alignedRows510 :
    localRows510.map SemanticReceipt.core = localKeys510.map (fun c => c % 2^36) := by rfl

private def localPlan510 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide), batch1[15]'(by decide),
  batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide), batch1[52]'(by decide), batch3[42]'(by decide), batch4[49]'(by decide),
  batch4[51]'(by decide), batch5[21]'(by decide), batch5[29]'(by decide), batch6[26]'(by decide), batch6[55]'(by decide), batch8[3]'(by decide),
  batch8[7]'(by decide), batch11[23]'(by decide), batch11[31]'(by decide), batch12[50]'(by decide), batch13[34]'(by decide), batch14[42]'(by decide),
  batch14[49]'(by decide), batch15[2]'(by decide), batch16[25]'(by decide), batch16[33]'(by decide), batch24[61]'(by decide), batch27[4]'(by decide),
  batch27[19]'(by decide), batch35[58]'(by decide), batch36[19]'(by decide), batch45[62]'(by decide), batch45[63]'(by decide), batch46[50]'(by decide),
  batch47[13]'(by decide), batch47[17]'(by decide), batch54[44]'(by decide), batch56[10]'(by decide), batch56[11]'(by decide), batch56[59]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys510.contains
  exactCore := true

private def localIndex510 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩,
  ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩,
  ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4433636248119, 3, [3, 4, 6, 8], 33⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433686579767, 3, [3, 4, 6, 8], 33⟩, ⟨4437910506247, 2, [0, 3, 5, 7, 8], 25⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4433636248095, 3, [3, 4, 6, 8], 33⟩, ⟨4433636248111, 3, [3, 4, 6, 8], 33⟩, ⟨4433686711063, 3, [3, 4, 6, 8], 29⟩,
  ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩, ⟨4433715942167, 3, [3, 4, 6, 8], 31⟩, ⟨4433636508175, 3, [1, 5, 6, 8], 36⟩, ⟨4433636379159, 3, [3, 4, 6, 8], 33⟩, ⟨4433636379151, 3, [3, 4, 6, 8], 33⟩, ⟨4433619608079, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound510 : checkSeedIndex localPlan510 localIndex510 = true :=
  index_of_summary_map localPlan510 (by decide +kernel)

private def localTags510 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394240515351706446497393580648166131796433769302723788833, 394240494981871266898047001739804652945405848435598229530, 3448164658739854662753715032651046163324477062494228517,
  3256601254607680139049467202679625623931833421662261262, 1251156567314850989465623391532914607741014404047437860, 392324859388193266824037909357075654625258662002991235090, 393276720789525908754950166708461241336574737288147701787,
  2490341791983227038870449998117652766117763003617644544, 392707996517935206246657728863984981566388613356244172831, 394144714010544848099201074110553572846099678504779972634, 2490341791983227017628437837893517659908066819951300612,
  393953128684111120723717977243290384344807796595536953375, 392803781873409719670429781109810665172984407976499413018, 3448164658739854662753715032651046163324477015249653777, 3256601254607680139049468232627604606536376806023958529,
  1251143413554806814228213671410785726807008435618512932, 393186874976415593328738215726684209094497025855826624530, 392414692047788846272123596505689192199424327044974383111, 2490341791983227038813335208049998044453505250336641033,
  394048909655392938032166843309345742950511319429167448095, 392803781873833433829201862949499843820164726845113040922, 2969248110027757063383897408405693855179951745127550994, 2496316501598168421512711473740768537101389635961028640,
  395772967138644055545834676770421020970976878984668643359, 392414692047788846272123596505689116787986962592257151009, 3448164658739854662753715037577494086783163887757234176, 92166862729231695726297220400953864221405309046785
]

private theorem localCoverage510 :
    indexedCliqueCoverage localPlan510 localIndex510 4433621703431 35183558294335 localTags510 = true := by decide +kernel

theorem localCovered510 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621703431 x) (upper : packedSubset x 35183558294335)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan510 localIndex510 localIndexSound510
    localCoverage510 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows510 kept (equal rfl ▸ correct) noClique absent

private def localKeys511 : List Nat := []

private def localRows511 : List SemanticReceipt := []

private theorem alignedRows511 :
    localRows511.map SemanticReceipt.core = localKeys511.map (fun c => c % 2^36) := by rfl

private def localPlan511 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch3[61]'(by decide), batch4[49]'(by decide), batch5[21]'(by decide), batch5[32]'(by decide), batch5[59]'(by decide), batch5[63]'(by decide),
  batch10[52]'(by decide), batch11[13]'(by decide), batch12[52]'(by decide), batch20[20]'(by decide), batch20[21]'(by decide), batch22[2]'(by decide),
  batch25[22]'(by decide), batch27[4]'(by decide), batch44[57]'(by decide), batch45[19]'(by decide), batch46[13]'(by decide), batch46[49]'(by decide),
  batch56[59]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys511.contains
  exactCore := true

private def localIndex511 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4433615407775, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407791, 3, [3, 4, 5, 8], 35⟩, ⟨4433619602063, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4433619602103, 3, [3, 4, 5, 8], 29⟩, ⟨4433617506967, 3, [3, 4, 5, 8], 27⟩, ⟨4433648966295, 3, [3, 5, 6, 8], 35⟩, ⟨4433686708887, 3, [3, 4, 5, 6, 8], 35⟩,
  ⟨4433619608079, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound511 : checkSeedIndex localPlan511 localIndex511 = true :=
  index_of_summary_map localPlan511 (by decide +kernel)

private def localTags511 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 1724076574407558654021366920489551787863096246108356640, 392324847786811782995169976537038900723374505952754008083, 6040213901439980178056746780927393209861940816967372801,
  102
]

private theorem localCoverage511 :
    indexedCliqueCoverage localPlan511 localIndex511 4433621703303 35183558294463 localTags511 = true := by decide +kernel

theorem localCovered511 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621703303 x) (upper : packedSubset x 35183558294463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan511 localIndex511 localIndexSound511
    localCoverage511 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows511 kept (equal rfl ▸ correct) noClique absent

private def localKeys512 : List Nat := []

private def localRows512 : List SemanticReceipt := []

private theorem alignedRows512 :
    localRows512.map SemanticReceipt.core = localKeys512.map (fun c => c % 2^36) := by rfl

private def localPlan512 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[21]'(by decide), batch0[27]'(by decide), batch0[37]'(by decide), batch1[15]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide),
  batch4[49]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch8[3]'(by decide), batch20[17]'(by decide), batch20[18]'(by decide),
  batch20[19]'(by decide), batch20[21]'(by decide), batch22[1]'(by decide), batch22[2]'(by decide), batch36[33]'(by decide), batch44[58]'(by decide),
  batch54[13]'(by decide), batch56[58]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys512.contains
  exactCore := true

private def localIndex512 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4433615407711, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407727, 3, [3, 4, 5, 8], 29⟩,
  ⟨4433615407735, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407791, 3, [3, 4, 5, 8], 35⟩, ⟨4433619601999, 3, [3, 5, 6, 8], 27⟩, ⟨4433619602063, 3, [3, 5, 6, 8], 35⟩, ⟨4437912470031, 3, [3, 5, 7, 8], 39⟩, ⟨4433619602255, 3, [3, 5, 6, 8], 29⟩,
  ⟨4433617506903, 3, [3, 4, 5, 8], 35⟩, ⟨4433619608135, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound512 : checkSeedIndex localPlan512 localIndex512 = true :=
  index_of_summary_map localPlan512 (by decide +kernel)

private def localTags512 : Array Nat :=
  #[
  478910794006194276252409406338808302609025942153592839, 393186877990318092410677249428037796931839711747389915149, 2969248110027757063383897408405769357693312334863732744, 394144697842458582856778879573193889334999365717107871755,
  392707986196011593162125355150854310248513724399009071167, 392612212532505575853007399358536694320252561278168731667, 392707983273008318478978858815773522448619687562084618249, 1724076574764376681069604277062468150315997047280177171,
  392324863772296758278438686360067078126087242201621073932, 438091583507
]

private theorem localCoverage512 :
    indexedCliqueCoverage localPlan512 localIndex512 4433621703239 35183558294527 localTags512 = true := by decide +kernel

theorem localCovered512 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621703239 x) (upper : packedSubset x 35183558294527)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan512 localIndex512 localIndexSound512
    localCoverage512 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows512 kept (equal rfl ▸ correct) noClique absent

private def localKeys513 : List Nat := []

private def localRows513 : List SemanticReceipt := []

private theorem alignedRows513 :
    localRows513.map SemanticReceipt.core = localKeys513.map (fun c => c % 2^36) := by rfl

private def localPlan513 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[21]'(by decide), batch0[27]'(by decide), batch0[37]'(by decide), batch0[62]'(by decide),
  batch1[15]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[48]'(by decide), batch3[42]'(by decide), batch3[45]'(by decide),
  batch4[14]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[8]'(by decide), batch5[32]'(by decide), batch5[59]'(by decide),
  batch5[61]'(by decide), batch5[63]'(by decide), batch6[21]'(by decide), batch6[26]'(by decide), batch6[55]'(by decide), batch8[3]'(by decide),
  batch10[52]'(by decide), batch10[55]'(by decide), batch11[13]'(by decide), batch11[23]'(by decide), batch11[31]'(by decide), batch12[50]'(by decide),
  batch12[52]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide), batch15[2]'(by decide), batch16[25]'(by decide), batch16[33]'(by decide),
  batch16[34]'(by decide), batch20[20]'(by decide), batch20[21]'(by decide), batch22[2]'(by decide), batch24[61]'(by decide), batch25[22]'(by decide),
  batch25[24]'(by decide), batch27[4]'(by decide), batch27[7]'(by decide), batch27[15]'(by decide), batch27[17]'(by decide), batch44[24]'(by decide),
  batch45[59]'(by decide), batch54[12]'(by decide), batch56[1]'(by decide), batch56[10]'(by decide), batch56[57]'(by decide), batch56[59]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys513.contains
  exactCore := true

private def localIndex513 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435766952463, 3, [0, 6, 7, 8], 32⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433636508183, 3, [0, 4, 5, 8], 39⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4435766952503, 3, [0, 6, 7, 8], 32⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩,
  ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450795406103, 3, [0, 5, 7, 8], 29⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩,
  ⟨4450799339031, 3, [3, 4, 7, 8], 33⟩, ⟨4433615407775, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407791, 3, [3, 4, 5, 8], 35⟩, ⟨4433619602063, 3, [3, 5, 6, 8], 35⟩, ⟨4433636248119, 3, [3, 4, 6, 8], 33⟩, ⟨4433648831159, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩, ⟨4433686578719, 3, [3, 4, 6, 8], 33⟩, ⟨4433686578743, 3, [3, 4, 6, 8], 33⟩, ⟨4433615406775, 3, [3, 4, 5, 8], 29⟩,
  ⟨4433636247071, 3, [3, 4, 6, 8], 33⟩, ⟨4433617503895, 3, [3, 5, 6, 8], 27⟩, ⟨4433617504151, 3, [3, 5, 6, 8], 29⟩, ⟨4433636379159, 3, [3, 4, 6, 8], 33⟩, ⟨4433619609223, 3, [0, 3, 4, 8], 37⟩, ⟨4433619608079, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound513 : checkSeedIndex localPlan513 localIndex513 = true :=
  index_of_summary_map localPlan513 (by decide +kernel)

private def localTags513 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925163302923, 395772959830911477830103101158472265500217807589829246995, 392324860849694904154940827560760487342699968797723201568, 2969248110027757063384221456550676111482618578261250057,
  2496298964091440652920201666162887248822556819751764000, 392803790642954770047671198236471479827871859785819226143, 3160818821779622307883271846162057882137283632252588053, 3065036388863762799993807182637577402337278705396875298,
  393474274980393152380316097691315306077454167506958811169, 395772959830889177084904570535330729781945159228323266579, 392324859388193266824037909357075654626405971613403975711, 1245159935465256268329566969095189543014987152012283913,
  392324846234678530845911645523912160178711485099598348306, 392414692047788846272123596505689192310105072953618534408, 2490341791983227038818528614087092054576767754828255232, 392803758489918740260742632435072949399455564773021712415,
  392899574536749237456734690300839406960215217745407442970, 1819864762097626364784643439009142771786611119197851653, 395389887098008389289457934489528140885035698187010637848, 393186873605700290381623390550156118752861202995203543069,
  3065036388862362857052744228578215232362171400374259744, 2969248200926989671618989714874640304533843048898101281, 394336252569238397784137688110558715286827193665616674848, 3256601254607680139049144342970379946981235082937634828,
  3160818821779622329244705883376409929599721616582508580, 1825842395741689980583128441439964954900350906782711842, 395294104665202633564625252675707950381401899904173408280, 393186873605677989636424859927014583034588554466193772573,
  1724076483106929306111336352305711240971545907625267231, 393091092634173164875990687629543867246158530510948139027, 392324846234678530845911645523912160179863861169397501959, 2969248110027757063384220743531063424493341473182781448,
  2496298963600823918140351396258716708867529670295355424, 392803758489896448362885641756331463728922709637489229855, 1819864762097626364784643439009141756079372798938779670, 393474244288836473470935753180132142433897632170392485912,
  396443461706882425272998643690986229136722739065556832271, 484967257503523949408206276166499442246920814124404777, 2298771080231360411963252728277938890521672527911387149, 7476978162192618182285790719258903576858941793943289881,
  1245160026966606934040371414202917324208438249185935364, 29605079963075917046311461473367915560978
]

private theorem localCoverage513 :
    indexedCliqueCoverage localPlan513 localIndex513 4433621698055 35183558295551 localTags513 = true := by decide +kernel

theorem localCovered513 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621698055 x) (upper : packedSubset x 35183558295551)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan513 localIndex513 localIndexSound513
    localCoverage513 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows513 kept (equal rfl ▸ correct) noClique absent

private def localKeys514 : List Nat := [4433621631503, 4433621631511, 4433621631519, 4433621631535, 4433621631543]

private def localRows514 : List SemanticReceipt := [(ofCompact SevenBitmap.row42 SevenBitmap.bank42 SevenBitmap.checked42), (ofCompact SevenBitmap.row43 SevenBitmap.bank43 SevenBitmap.checked43), (ofCompact SevenBitmap.row44 SevenBitmap.bank44 SevenBitmap.checked44), (ofCompact SevenBitmap.row45 SevenBitmap.bank45 SevenBitmap.checked45), (ofCompact SevenBitmap.row46 SevenBitmap.bank46 SevenBitmap.checked46)]

private theorem alignedRows514 :
    localRows514.map SemanticReceipt.core = localKeys514.map (fun c => c % 2^36) := by rfl

private def localPlan514 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide), batch0[60]'(by decide),
  batch1[10]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[52]'(by decide),
  batch1[54]'(by decide), batch1[55]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[10]'(by decide), batch2[17]'(by decide),
  batch2[20]'(by decide), batch2[27]'(by decide), batch2[33]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[11]'(by decide),
  batch5[25]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch6[51]'(by decide), batch6[56]'(by decide), batch6[57]'(by decide),
  batch7[29]'(by decide), batch7[39]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch11[4]'(by decide),
  batch11[6]'(by decide), batch11[28]'(by decide), batch11[31]'(by decide), batch12[41]'(by decide), batch13[0]'(by decide), batch13[9]'(by decide),
  batch14[42]'(by decide), batch14[49]'(by decide), batch16[33]'(by decide), batch16[42]'(by decide), batch18[12]'(by decide), batch22[15]'(by decide),
  batch22[34]'(by decide), batch22[35]'(by decide), batch22[39]'(by decide), batch22[55]'(by decide), batch22[61]'(by decide), batch25[3]'(by decide),
  batch25[11]'(by decide), batch26[13]'(by decide), batch26[22]'(by decide), batch27[30]'(by decide), batch44[15]'(by decide), batch45[22]'(by decide),
  batch45[25]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys514.contains
  exactCore := true

private def localIndex514 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩,
  ⟨5533131096599, 3, [0, 3, 8, 9], 31⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619796495, 3, [5, 6, 7, 8], 35⟩,
  ⟨4433620058639, 3, [3, 5, 7, 8], 29⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433636311567, 3, [4, 5, 8, 9], 27⟩, ⟨4433636770319, 3, [5, 6, 7, 8], 39⟩, ⟨4433636770327, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433653088783, 3, [3, 6, 7, 8], 35⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435767018007, 3, [0, 3, 7], 26⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4571056325143, 2, [3, 4, 7, 8, 9], 20⟩, ⟨4433619796535, 3, [5, 6, 7, 8], 33⟩,
  ⟨4433620058655, 3, [3, 5, 7, 8], 33⟩, ⟨4433620058671, 3, [3, 5, 7, 8], 33⟩, ⟨4433620058895, 3, [3, 5, 7, 8], 37⟩, ⟨4433617699351, 3, [5, 6, 7, 8], 33⟩, ⟨4433617961495, 3, [3, 5, 7, 8], 29⟩, ⟨4433636311591, 3, [4, 5, 8, 9], 27⟩,
  ⟨4433634214423, 3, [4, 5, 8, 9], 27⟩, ⟨4433653088823, 3, [3, 6, 7, 8], 39⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4433684546071, 3, [3, 6, 7, 8], 31⟩, ⟨22025805513239, 3, [0, 3, 8, 9], 17⟩, ⟨4433617961527, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433617961751, 3, [3, 5, 7, 8], 37⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound514 : checkSeedIndex localPlan514 localIndex514 = true :=
  index_of_summary_map localPlan514 (by decide +kernel)

private def localTags514 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 395868800724497747177330769984471560749332377194197946426, 393282654577963340478807604034439048962561236061308588089,
  1724076574920493148128479954568499982763808795509985323, 3735513418747962489246745536482261419576510792636825619, 393569998953534824183364875171896974036910647824945315880, 3160818821779622307883598825757515242293554704213151744,
  396826636744323087389666754551678348408279662652333228066, 3160818821779622307883271846162057882137265992552943637, 103257902607626665825283313143288131039601605091199811618, 395198281310484836386259897218979244546897626618511033399,
  392995323355061936741901918787678495401043176735920226329, 2298771080231360433226031065264828950047719544007757830, 3927078284404075429324747538668223777602414632341471257, 393186889682241988098530212813897416124983670111677972523,
  3448164658739854662753715032651121833017648243940986888, 484897105091826934783884321683546826618484240046297115, 3543948553069548463693038366298161444731910337900707853, 398167508891515961930908189482093502593757865830640975910,
  394527877268619005613785075607256185896686462571945660417, 2490341791983227017628437837893518433516408450907574276, 395581450503032604191140651227605711880037967598222049311, 396443441244812759370959479871711649028942593979953254456,
  2394559359065967566777466660687542817605013419275325481, 395677237320365572653652159189612004681727041405110386714, 393282654577316618868050215963334513132654433577635090465, 1724076483106915375890212266796800443296516356010676266,
  393186889682039895059967245805556992885793214644354547731, 3448164658739854662753715032651121833017648243940986888, 1251144875524771704245424756197164881802461232906309635, 393378439842027104097838845512447663175015407557964660754,
  3256601254607680139049144347929468959799314211274231817, 392708002364566178817695789814631434383433601487544188964, 3448164658739854662753715032651046163324459491512877061, 392708002364542537700383764957077630038536895885698142211,
  63
]

private theorem localCoverage514 :
    indexedCliqueCoverage localPlan514 localIndex514 4433621631495 35183558222655 localTags514 = true := by decide +kernel

theorem localCovered514 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621631495 x) (upper : packedSubset x 35183558222655)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan514 localIndex514 localIndexSound514
    localCoverage514 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows514 kept (equal rfl ▸ correct) noClique absent

private def localKeys515 : List Nat := []

private def localRows515 : List SemanticReceipt := []

private theorem alignedRows515 :
    localRows515.map SemanticReceipt.core = localKeys515.map (fun c => c % 2^36) := by rfl

private def localPlan515 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[32]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide),
  batch1[4]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch3[55]'(by decide),
  batch4[27]'(by decide), batch4[38]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[8]'(by decide), batch5[29]'(by decide),
  batch5[32]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch7[25]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide),
  batch10[52]'(by decide), batch10[55]'(by decide), batch11[31]'(by decide), batch12[39]'(by decide), batch13[0]'(by decide), batch13[9]'(by decide),
  batch14[42]'(by decide), batch14[49]'(by decide), batch15[59]'(by decide), batch16[33]'(by decide), batch16[42]'(by decide), batch22[34]'(by decide),
  batch22[35]'(by decide), batch22[39]'(by decide), batch22[50]'(by decide), batch25[4]'(by decide), batch26[3]'(by decide), batch26[22]'(by decide),
  batch27[30]'(by decide), batch45[7]'(by decide), batch45[24]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys515.contains
  exactCore := true

private def localIndex515 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433615864463, 3, [3, 5, 7, 8], 31⟩, ⟨4433619468983, 3, [0, 3, 8, 9], 36⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩,
  ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4433620058655, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433620058671, 3, [3, 5, 7, 8], 33⟩, ⟨4433620058895, 3, [3, 5, 7, 8], 37⟩, ⟨4433617437335, 3, [3, 7, 8, 9], 25⟩, ⟨4433636311687, 3, [3, 5, 6, 8], 31⟩, ⟨4433653023415, 3, [3, 5, 6, 8], 35⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433684546071, 3, [3, 6, 7, 8], 31⟩, ⟨4433620058807, 3, [3, 5, 7, 8], 39⟩, ⟨4433617961623, 3, [3, 5, 7, 8], 37⟩
]

private theorem localIndexSound515 : checkSeedIndex localPlan515 localIndex515 = true :=
  index_of_summary_map localPlan515 (by decide +kernel)

private def localTags515 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 396251926070836738610091343868397869359319047447265738784, 3065036388862362857052744223633632371291018959606517799, 394144741779053662085821245993988498995768510295729897505,
  2969248110027757063383897408405693854016615717920247851, 394336252568747773903433327016205986538125028003753820192, 3065036388862362857052744223633632371286233824870797316, 392707999440581663200388184638648201171969535023964618785,
  3065036388862362857052744223633632370134438215875170340, 392707999440581663200388184638648200987502094286869102625, 2298771080231360411963252728277938890521672308865765411, 395102538338825406674518540491249733868165969078772170777,
  1724076483106915354918522719821447624763623443667554329, 393186888220538257729064327601872160169510194988422004755, 1819864762099018821269597928020821714997608818844045320, 393091105787889990128170911516904675961978702610403229720,
  1819864762097626385818962378022792071861174228815843355, 393091105787666982676185605285489318779252218995343425560, 26563297784744621470586201866904764026907
]

private theorem localCoverage515 :
    indexedCliqueCoverage localPlan515 localIndex515 4433621631623 35183558222783 localTags515 = true := by decide +kernel

theorem localCovered515 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621631623 x) (upper : packedSubset x 35183558222783)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan515 localIndex515 localIndexSound515
    localCoverage515 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows515 kept (equal rfl ▸ correct) noClique absent

private def localKeys516 : List Nat := []

private def localRows516 : List SemanticReceipt := []

private theorem alignedRows516 :
    localRows516.map SemanticReceipt.core = localKeys516.map (fun c => c % 2^36) := by rfl

private def localPlan516 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[31]'(by decide), batch0[32]'(by decide), batch0[33]'(by decide),
  batch0[37]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide), batch1[10]'(by decide), batch1[27]'(by decide),
  batch1[37]'(by decide), batch1[42]'(by decide), batch1[46]'(by decide), batch1[49]'(by decide), batch1[52]'(by decide), batch2[55]'(by decide),
  batch3[56]'(by decide), batch4[2]'(by decide), batch4[37]'(by decide), batch4[61]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide),
  batch6[8]'(by decide), batch7[25]'(by decide), batch7[29]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide), batch10[52]'(by decide),
  batch10[53]'(by decide), batch12[39]'(by decide), batch12[41]'(by decide), batch13[0]'(by decide), batch13[9]'(by decide), batch14[42]'(by decide),
  batch14[49]'(by decide), batch15[60]'(by decide), batch20[62]'(by decide), batch21[0]'(by decide), batch22[35]'(by decide), batch22[37]'(by decide),
  batch26[2]'(by decide), batch26[22]'(by decide), batch45[23]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys516.contains
  exactCore := true

private def localIndex516 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩,
  ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩,
  ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433619468911, 3, [1, 3, 8, 9], 39⟩, ⟨4433619534415, 3, [3, 7, 8, 9], 25⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩, ⟨4433653088783, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩,
  ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433620058671, 3, [3, 5, 7, 8], 33⟩, ⟨4433620058703, 3, [3, 5, 7, 8], 37⟩,
  ⟨4433653023351, 3, [3, 5, 6, 8], 35⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4433617961559, 3, [3, 5, 7, 8], 37⟩
]

private theorem localIndexSound516 : checkSeedIndex localPlan516 localIndex516 = true :=
  index_of_summary_map localPlan516 (by decide +kernel)

private def localTags516 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 395006755906041964285436132983719015205520796622740520991, 2969248110027757063383897408405769634398132799888887851, 396347685119705501042139327103760895873310039162625261600,
  2490341791983227017628437837893517659909755691287908375, 393091107249413931287967403131232089616601752330561388575, 2969248110027757063383897408405769431484229451175694362, 394815161809862480506323424833147158783792113101477838880,
  2969248110027757063383897408405693855170100193957253144, 394815161809862480506323424833127815657083629781620162592, 1819864762097626364784643439009142771787174133576896535, 395773013906228133443594422286177675906509562825275932696,
  2298771080231360433293530528304311933722287542229667874, 395485668070137631193441230399323297315493898980463083545, 1819864762097626364566892524440420283134459020035428382, 393474236980748454149031006872842558075683590703184150552,
  1724076483106940216425110824016299661931206529006571531, 393665778462042474688272129011008304626560854404778950675, 287354607644006048082940178760478093999273732349104140, 3160818821779622307883271846162057882137265992555692036,
  396539241216597095811965549441629360953704260228528472098, 3256601254607680139049144342970379946981235082937831442, 394048959346247912826348343301913626525821815172899209252, 3160818821779622307883271846162057882137265992552943633,
  396251874918257124137246738423458458454180321191025442850, 3256601254607680139049144342970379946981235082936782850, 392516465266549144336016062250493405120878114354179080228, 304947597313
]

private theorem localCoverage516 :
    indexedCliqueCoverage localPlan516 localIndex516 4433621631559 35183558222847 localTags516 = true := by decide +kernel

theorem localCovered516 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621631559 x) (upper : packedSubset x 35183558222847)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan516 localIndex516 localIndexSound516
    localCoverage516 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows516 kept (equal rfl ▸ correct) noClique absent

private def localKeys517 : List Nat := []

private def localRows517 : List SemanticReceipt := []

private theorem alignedRows517 :
    localRows517.map SemanticReceipt.core = localKeys517.map (fun c => c % 2^36) := by rfl

private def localPlan517 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[33]'(by decide), batch0[36]'(by decide), batch0[37]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[52]'(by decide), batch3[61]'(by decide),
  batch4[6]'(by decide), batch4[46]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[21]'(by decide), batch5[29]'(by decide),
  batch5[31]'(by decide), batch5[32]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide), batch7[9]'(by decide),
  batch7[39]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch10[55]'(by decide), batch11[4]'(by decide),
  batch11[6]'(by decide), batch11[26]'(by decide), batch11[31]'(by decide), batch12[41]'(by decide), batch13[0]'(by decide), batch13[9]'(by decide),
  batch13[25]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide), batch16[33]'(by decide), batch16[42]'(by decide), batch19[46]'(by decide),
  batch19[47]'(by decide), batch20[48]'(by decide), batch20[49]'(by decide), batch21[56]'(by decide), batch22[18]'(by decide), batch22[24]'(by decide),
  batch26[3]'(by decide), batch26[13]'(by decide), batch26[22]'(by decide), batch27[30]'(by decide), batch36[1]'(by decide), batch44[49]'(by decide),
  batch56[2]'(by decide), batch56[43]'(by decide), batch56[62]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys517.contains
  exactCore := true

private def localIndex517 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619472911, 3, [3, 4, 8, 9], 27⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433619472951, 3, [3, 4, 8, 9], 28⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩,
  ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435766956567, 3, [0, 4, 6, 8], 28⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩,
  ⟨4437927019287, 3, [2, 5, 6, 8], 43⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4433615344287, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615344303, 3, [3, 4, 5, 8], 35⟩, ⟨4433615606327, 3, [4, 5, 7, 8], 33⟩, ⟨4433615606551, 3, [4, 5, 7, 8], 33⟩, ⟨4433619538575, 3, [3, 4, 5, 8], 35⟩, ⟨4433619800599, 3, [5, 6, 7, 8], 33⟩, ⟨4433619997199, 3, [3, 4, 5, 8], 41⟩,
  ⟨4433653023415, 3, [3, 5, 6, 8], 35⟩, ⟨4433653088823, 3, [3, 6, 7, 8], 39⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4433684546071, 3, [3, 6, 7, 8], 31⟩, ⟨4437927088647, 2, [1, 3, 5, 6, 8], 25⟩, ⟨4433619538615, 3, [3, 4, 5, 8], 29⟩,
  ⟨4433617699351, 3, [4, 5, 7, 8], 39⟩, ⟨4437912338967, 3, [3, 6, 7, 8], 35⟩, ⟨4433617445511, 3, [3, 4, 7, 8], 39⟩
]

private theorem localIndexSound517 : checkSeedIndex localPlan517 localIndex517 = true :=
  index_of_summary_map localPlan517 (by decide +kernel)

private def localTags517 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 397209719707560618276008016394544618388457427918462648351, 395964534926790529389843009775473100449156466325960855602, 2394559359065967566777466422997009834055499472703524899,
  395102542723419535259228148082122159824138173641566126106, 393186873605744891872020451796439190189406482044426457114, 1724076483106915375853865871822422671913588660153487397, 393091107249211838930218400289533730127261375431779549203,
  3448164658739854662753715032651121703890158248702382087, 1251143413777825155275222777900933622465796055098855426, 393282657409221348713288530619565936134756216706895642642, 3256601254607680139049144347921006460614986254069993480,
  392612205316699446251737470815978083175491761868177014820, 3448164658739854662753715032651046163324459491512877061, 392612205316006785160414941929579317598792069657107894274, 2969248110027757063383897408405693854028420031537414207,
  397113932890138446151898811508244907161537307295262769184, 395773015367930476481606009786024965911436744360111767577, 2490341791983227017628437842857443370980630496129257504, 394815192501932091187531172916308016218113249292708741151,
  395868797800535529561871324592128870296797847649959612465, 1819864762097626364566892286799453645579777475048443938, 392995323355084234063055862782146021994970296895797788696, 392414692047788846272123596505689116789139620149649018886,
  1724076574407562737643424756477598517211348356420866058, 393091107249189538185019869666392194408988727070273568787, 3448164658739854662753715032651121703890158248704151559, 484895643344880726096049264325779528718516484164947969,
  392414692047788846272123596505689116787986962591989760013, 6040191978983717268475572946228219048042987780164816896, 2969248110027757063383897408405693854028420031537414152, 397113967966200042838767379099050590603313509066403282976,
  394815227486447730933122365813072543087306431651501838358, 383128271127738902984012116300730903998799948937433136, 3256601254607680139049144342970379946981235082668605486, 393378458932559129817109852457948819681311355232517685284,
  397688639087261708099915139297979342829443774304375148559, 78
]

private theorem localCoverage517 :
    indexedCliqueCoverage localPlan517 localIndex517 4433621635591 35183558226879 localTags517 = true := by decide +kernel

theorem localCovered517 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621635591 x) (upper : packedSubset x 35183558226879)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan517 localIndex517 localIndexSound517
    localCoverage517 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows517 kept (equal rfl ▸ correct) noClique absent

private def localKeys518 : List Nat := []

private def localRows518 : List SemanticReceipt := []

private theorem alignedRows518 :
    localRows518.map SemanticReceipt.core = localKeys518.map (fun c => c % 2^36) := by rfl

private def localPlan518 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[31]'(by decide), batch2[55]'(by decide), batch3[30]'(by decide), batch3[56]'(by decide), batch4[49]'(by decide),
  batch5[21]'(by decide), batch5[60]'(by decide), batch7[57]'(by decide), batch10[53]'(by decide), batch13[9]'(by decide), batch14[49]'(by decide),
  batch15[60]'(by decide), batch19[43]'(by decide), batch19[45]'(by decide), batch19[47]'(by decide), batch21[55]'(by decide), batch25[26]'(by decide),
  batch56[43]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys518.contains
  exactCore := true

private def localIndex518 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩,
  ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4433615344223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344247, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344303, 3, [3, 4, 5, 8], 35⟩, ⟨4433619538511, 3, [3, 4, 5, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩,
  ⟨4437912338967, 3, [3, 6, 7, 8], 35⟩
]

private theorem localIndexSound518 : checkSeedIndex localPlan518 localIndex518 = true :=
  index_of_summary_map localPlan518 (by decide +kernel)

private def localTags518 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 393091105787889992871573201522075409318792721808498884639, 287435080149269751350926997174349777046062768526397457, 3160818821779622307883271846162057882137265992555692036,
  392899540922434586297999609871030800024412924783588802594, 393564030088253897687976563664351902935346566280008306692, 2394559359065967566777140790297240270102682377403568131, 393186899912731147988765452100532094063336518632723120154,
  393851361310132221752730983380756937824069532981568540680, 1309739957461971828749
]

private theorem localCoverage518 :
    indexedCliqueCoverage localPlan518 localIndex518 4433621635655 35183558226943 localTags518 = true := by decide +kernel

theorem localCovered518 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621635655 x) (upper : packedSubset x 35183558226943)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan518 localIndex518 localIndexSound518
    localCoverage518 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows518 kept (equal rfl ▸ correct) noClique absent

private def localKeys519 : List Nat := []

private def localRows519 : List SemanticReceipt := []

private theorem alignedRows519 :
    localRows519.map SemanticReceipt.core = localKeys519.map (fun c => c % 2^36) := by rfl

private def localPlan519 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch3[19]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch4[63]'(by decide), batch5[8]'(by decide), batch5[21]'(by decide),
  batch5[32]'(by decide), batch5[63]'(by decide), batch11[31]'(by decide), batch13[9]'(by decide), batch19[37]'(by decide), batch19[39]'(by decide),
  batch19[62]'(by decide), batch20[50]'(by decide), batch22[52]'(by decide), batch22[55]'(by decide), batch22[60]'(by decide), batch26[22]'(by decide),
  batch27[30]'(by decide), batch45[13]'(by decide), batch45[14]'(by decide), batch45[15]'(by decide), batch45[16]'(by decide), batch45[17]'(by decide),
  batch46[3]'(by decide), batch53[63]'(by decide), batch54[0]'(by decide), batch54[9]'(by decide), batch54[10]'(by decide), batch55[62]'(by decide),
  batch56[0]'(by decide), batch56[60]'(by decide), batch56[61]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys519.contains
  exactCore := true

private def localIndex519 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615342223, 3, [3, 4, 5, 8], 35⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619536399, 3, [3, 6, 7, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4435764855319, 3, [1, 6, 7, 8], 32⟩, ⟨4437912338967, 3, [3, 5, 8], 27⟩, ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615354383, 3, [3, 4, 7, 8], 39⟩, ⟨4433615608343, 3, [3, 4, 7, 8], 33⟩, ⟨4433617439255, 3, [3, 6, 7, 8], 25⟩, ⟨4433617699351, 3, [5, 6, 7, 8], 33⟩, ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433684546071, 3, [3, 6, 7, 8], 31⟩, ⟨4433617439287, 3, [3, 6, 7, 8], 35⟩, ⟨4433617439319, 3, [3, 6, 7, 8], 35⟩, ⟨4433617439383, 3, [3, 6, 7, 8], 29⟩, ⟨4433617439511, 3, [3, 6, 7, 8], 31⟩, ⟨4433617443351, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433634216455, 3, [3, 4, 6, 8], 35⟩, ⟨4433619536463, 3, [3, 6, 7, 8], 39⟩, ⟨4433619536527, 3, [3, 6, 7, 8], 39⟩, ⟨4433617439639, 3, [3, 6, 7, 8], 35⟩, ⟨4433617443479, 3, [3, 6, 7, 8], 35⟩, ⟨4433619802631, 3, [3, 4, 7, 8], 41⟩,
  ⟨4433617439415, 3, [3, 6, 7, 8], 39⟩, ⟨4433617382023, 3, [0, 3, 4, 8], 37⟩, ⟨4433619479111, 3, [3, 4, 6, 8], 41⟩
]

private theorem localIndexSound519 : checkSeedIndex localPlan519 localIndex519 = true :=
  index_of_summary_map localPlan519 (by decide +kernel)

private def localTags519 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 393761582817842493037930190436846035075149373511569113113, 1245159935487556992208206213153516596672289357696274438, 6040191887483755294283465582280200771241859174016155666,
  393953151976635972775895553984778966638592650998662234120, 383128271127724951406964792556415855977016479087333383, 287354606081584587982517944264809232844844093132832814, 478972085685111491739883529200270184534567954622054404,
  478972085685111491453988551268951560227760719790805012, 4405930526062884749282794308193338626694899770334056468, 484895551822612903331829771644585136357650586923761669, 394623620237244134035714691091999188538360733071535181827,
  393474220812819688259596184958731256834785809480751583237, 395198314833654961371795712526641400006615841120218578949, 478972085685111491453983000457037649898591710617403396, 1245159935487556992208206213161979077415784211406327828,
  4405930526062884749646579923677370574749309890025492500, 34709191174699376018084903002408466841605
]

private theorem localCoverage519 :
    indexedCliqueCoverage localPlan519 localIndex519 4433621633543 35183558228991 localTags519 = true := by decide +kernel

theorem localCovered519 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621633543 x) (upper : packedSubset x 35183558228991)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan519 localIndex519 localIndexSound519
    localCoverage519 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows519 kept (equal rfl ▸ correct) noClique absent

private def localKeys520 : List Nat := []

private def localRows520 : List SemanticReceipt := []

private theorem alignedRows520 :
    localRows520.map SemanticReceipt.core = localKeys520.map (fun c => c % 2^36) := by rfl

private def localPlan520 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[37]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[27]'(by decide), batch3[33]'(by decide), batch3[34]'(by decide),
  batch4[2]'(by decide), batch4[4]'(by decide), batch4[14]'(by decide), batch4[28]'(by decide), batch4[49]'(by decide), batch4[62]'(by decide),
  batch4[63]'(by decide), batch5[11]'(by decide), batch6[8]'(by decide), batch6[12]'(by decide), batch7[29]'(by decide), batch19[29]'(by decide),
  batch19[30]'(by decide), batch19[31]'(by decide), batch19[32]'(by decide), batch19[33]'(by decide), batch21[47]'(by decide), batch21[48]'(by decide),
  batch21[49]'(by decide), batch21[50]'(by decide), batch21[51]'(by decide), batch21[52]'(by decide), batch21[58]'(by decide), batch22[51]'(by decide),
  batch44[46]'(by decide), batch45[11]'(by decide), batch45[12]'(by decide), batch53[63]'(by decide), batch54[0]'(by decide), batch54[1]'(by decide),
  batch54[2]'(by decide), batch55[61]'(by decide), batch56[60]'(by decide), batch56[61]'(by decide), batch56[62]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys520.contains
  exactCore := true

private def localIndex520 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615349271, 3, [3, 4, 6, 7], 35⟩,
  ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619535375, 3, [3, 6, 7, 8], 25⟩,
  ⟨4433619536399, 3, [3, 6, 7, 8], 35⟩, ⟨4433619796495, 3, [5, 6, 7, 8], 35⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433653088783, 3, [3, 6, 7, 8], 35⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩, ⟨4433619535391, 3, [3, 6, 7, 8], 35⟩, ⟨4433619535407, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433619535415, 3, [3, 6, 7, 8], 35⟩, ⟨4433619535439, 3, [3, 6, 7, 8], 29⟩, ⟨4433619535503, 3, [3, 6, 7, 8], 35⟩, ⟨4433619535631, 3, [3, 6, 7, 8], 31⟩, ⟨4433619539471, 3, [3, 6, 7, 8], 35⟩, ⟨4433617438231, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433619535695, 3, [3, 6, 7, 8], 35⟩, ⟨4433617438295, 3, [3, 6, 7, 8], 35⟩, ⟨4433617438359, 3, [3, 6, 7, 8], 35⟩, ⟨4433619536463, 3, [3, 6, 7, 8], 39⟩, ⟨4433619536527, 3, [3, 6, 7, 8], 39⟩, ⟨4433619539599, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433619539535, 3, [3, 6, 7, 8], 39⟩, ⟨4433619535543, 3, [3, 6, 7, 8], 39⟩, ⟨4433617382023, 3, [0, 3, 4, 8], 37⟩, ⟨4433619479111, 3, [3, 4, 6, 8], 41⟩, ⟨4433617445511, 3, [3, 4, 7, 8], 39⟩
]

private theorem localIndexSound520 : checkSeedIndex localPlan520 localIndex520 = true :=
  index_of_summary_map localPlan520 (by decide +kernel)

private def localTags520 : Array Nat :=
  #[
  395096532936806354640995449281457236002222519636292534283, 2969248110027757063383897408405693854016615760869527559, 484924873110006832098879263919845144197306330857013280, 392995323355506560550242178027502307638934478107185188886,
  394527807204003929253266307489141252876189082621830500357, 394234485287181768558105865102537365506045074274654748677, 484921950685155005327387852963569234439616306761367615, 1724076483106915375941810632582000625837838795606462484,
  393947142373092400870886192403760554011600256562678464531, 484917566269445993412754308367079776103459472021848127, 394809171023173407053246355573735518526550079819007987729, 1724076483106929646393377957452219438838470178568343570,
  287435080349976458200010167762678486579486924428083219, 392803759950929763919645527909173177492117877245923426308, 394426058829992329126801603519378207732485046872802066445, 484942319875013617442491427492251268763834087968280580,
  395671198395488616275837848794565717962587005642449293332, 389138056489266016084557202093310481627914379617107973, 395288087571728012083546373867490998390935915356968259620, 383128269899792550894309531554867463950072984374546472,
  393468236055203979444354501315281211998925335025166909486, 395096541705949987521103566497563968572404582673438998533, 393468249208449712662240264842115953684361604109972279311, 395383856851933347751245577895945572405533061504049680388,
  395383868543032130137193770556754457698652021624928473125, 4405930526062884749282800017511143302798829632308449318, 478972085685111491739884638394545937637616471496392709, 127152850247786306585704140382497061356917502181389
]

private theorem localCoverage520 :
    indexedCliqueCoverage localPlan520 localIndex520 4433621632519 35183558230015 localTags520 = true := by decide +kernel

theorem localCovered520 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621632519 x) (upper : packedSubset x 35183558230015)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan520 localIndex520 localIndexSound520
    localCoverage520 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows520 kept (equal rfl ▸ correct) noClique absent

private def localKeys521 : List Nat := [4433621762575, 4433621762583, 4433621762591, 4433621762607, 4433621762615]

private def localRows521 : List SemanticReceipt := [(ofCompact SevenBitmap.row50 SevenBitmap.bank50 SevenBitmap.checked50), (ofCompact SevenBitmap.row51 SevenBitmap.bank51 SevenBitmap.checked51), (ofCompact SevenBitmap.row52 SevenBitmap.bank52 SevenBitmap.checked52), (ofCompact SevenBitmap.row53 SevenBitmap.bank53 SevenBitmap.checked53), (ofCompact SevenBitmap.row54 SevenBitmap.bank54 SevenBitmap.checked54)]

private theorem alignedRows521 :
    localRows521.map SemanticReceipt.core = localKeys521.map (fun c => c % 2^36) := by rfl

private def localPlan521 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[33]'(by decide), batch0[37]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide),
  batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[52]'(by decide), batch1[54]'(by decide),
  batch1[55]'(by decide), batch2[6]'(by decide), batch2[10]'(by decide), batch2[17]'(by decide), batch2[18]'(by decide), batch2[27]'(by decide),
  batch2[33]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[11]'(by decide), batch5[25]'(by decide), batch5[29]'(by decide),
  batch5[32]'(by decide), batch6[51]'(by decide), batch6[53]'(by decide), batch6[56]'(by decide), batch6[57]'(by decide), batch7[21]'(by decide),
  batch7[29]'(by decide), batch7[39]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch11[4]'(by decide),
  batch11[6]'(by decide), batch11[17]'(by decide), batch12[41]'(by decide), batch12[50]'(by decide), batch13[0]'(by decide), batch13[6]'(by decide),
  batch14[42]'(by decide), batch14[49]'(by decide), batch16[33]'(by decide), batch16[42]'(by decide), batch18[12]'(by decide), batch18[51]'(by decide),
  batch22[15]'(by decide), batch22[34]'(by decide), batch22[35]'(by decide), batch22[39]'(by decide), batch22[55]'(by decide), batch22[61]'(by decide),
  batch26[13]'(by decide), batch26[20]'(by decide), batch26[22]'(by decide), batch27[30]'(by decide), batch36[33]'(by decide), batch45[22]'(by decide),
  batch45[25]'(by decide), batch53[51]'(by decide), batch53[53]'(by decide), batch55[37]'(by decide), batch55[40]'(by decide), batch56[2]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys521.contains
  exactCore := true

private def localIndex521 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩,
  ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩,
  ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619796495, 3, [5, 6, 7, 8], 35⟩, ⟨4433620058639, 3, [3, 5, 7, 8], 29⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩,
  ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433636311567, 3, [4, 5, 8, 9], 27⟩, ⟨4433636377111, 3, [4, 5, 8, 9], 27⟩, ⟨4433636770319, 3, [5, 6, 7, 8], 39⟩, ⟨4433636770327, 3, [3, 4, 5, 8], 31⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433653088783, 3, [3, 6, 7, 8], 35⟩, ⟨4433665606423, 3, [0, 3, 6, 8], 31⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435762823959, 3, [1, 5, 7], 28⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914567191, 3, [3, 5, 7, 8], 39⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4571056325143, 2, [3, 4, 7, 8, 9], 20⟩, ⟨22025801515543, 3, [0, 7, 8, 9], 19⟩,
  ⟨4433619796535, 3, [5, 6, 7, 8], 33⟩, ⟨4433620058655, 3, [3, 5, 7, 8], 33⟩, ⟨4433620058671, 3, [3, 5, 7, 8], 33⟩, ⟨4433620058895, 3, [3, 5, 7, 8], 37⟩, ⟨4433617699351, 3, [5, 6, 7, 8], 33⟩, ⟨4433617961495, 3, [3, 5, 7, 8], 29⟩,
  ⟨4433653088823, 3, [3, 6, 7, 8], 39⟩, ⟨4433653613079, 3, [3, 5, 7, 8], 33⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4433684546071, 3, [3, 6, 7, 8], 31⟩, ⟨4437912470031, 3, [3, 5, 7, 8], 39⟩, ⟨4433617961527, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433617961751, 3, [3, 5, 7, 8], 37⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩, ⟨4708497375759, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4433617699351, 3, [4, 5, 7, 8], 39⟩
]

private theorem localIndexSound521 : checkSeedIndex localPlan521 localIndex521 = true :=
  index_of_summary_map localPlan521 (by decide +kernel)

private def localTags521 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501769958324537076477600872235381652551101162167795744, 395868800724497747177330769984471561837689714593108070447, 393186873606034801559601349897279154526950910744004661305,
  394623664173727715344967288673940013604568888702380085291, 3543948553069548463693038366298161444731910337900707853, 398167504506877243425298472715983404872139680614210535462, 2969248110029161089770479159500983855956576000335941695,
  395389884175785650599088434855799065584505313527156768800, 2969248110027757063383897408405693854016615739397509179, 4501769958324537076477600872235381652551101162167795744, 392803758489405823461469180488997531803186059765316194322,
  393091107249724756069784604621789051647532287746685931524, 392612218469768169367680462116419253136890390838293958663, 3543948553069548463693038366298161444731910337900707853, 398263286939816805322739365170203661829910936721253924902,
  2969248110029152922843094071194371182295130935069970496, 395198279848960915664553968983926606715395381294459322400, 3065036388862362857052744223633632370134438224466350130, 394042984636699874678917147288165464343669782251376345121,
  392707976056577766991427582586806530435935314285960823862, 1724076483106929646393377957518785844151185529624006686, 396539207601612031201664642149745848711298957488992813075, 3448164658739854662753715032651122312641157063565053995,
  1251168260197694012278367890156383837991688725592018967, 392324878387714552125775846004978479936937917530114293778, 3256601254607680139049144347958483695987062287100416044, 394144778317419733139236803650941992345143851134314020900,
  3256601254607680139049144342970379946981235082668605444, 2969248110029152922843094071194371182295130935069376548, 395198279848960908858906630565157337023628118963775406112, 3160818821779622307883271846162057882137283576418603059,
  2490341883462272535540932891952104177140985314997960738, 392707976057291390837780563319606342173840551378614747167, 2969248110027757063383897408405693855169255777617711134, 395198279848960908858906630565145247765431972672028344352,
  1163298660255890735291
]

private theorem localCoverage521 :
    indexedCliqueCoverage localPlan521 localIndex521 4433621762567 35183558353727 localTags521 = true := by decide +kernel

theorem localCovered521 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621762567 x) (upper : packedSubset x 35183558353727)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan521 localIndex521 localIndexSound521
    localCoverage521 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows521 kept (equal rfl ▸ correct) noClique absent

private def localKeys522 : List Nat := []

private def localRows522 : List SemanticReceipt := []

private theorem alignedRows522 :
    localRows522.map SemanticReceipt.core = localKeys522.map (fun c => c % 2^36) := by rfl

private def localPlan522 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[32]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide),
  batch1[4]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch4[38]'(by decide),
  batch4[49]'(by decide), batch4[51]'(by decide), batch5[8]'(by decide), batch5[29]'(by decide), batch5[32]'(by decide), batch5[59]'(by decide),
  batch5[61]'(by decide), batch7[25]'(by decide), batch7[29]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch10[52]'(by decide),
  batch10[55]'(by decide), batch11[13]'(by decide), batch12[39]'(by decide), batch12[50]'(by decide), batch13[0]'(by decide), batch13[6]'(by decide),
  batch14[42]'(by decide), batch14[49]'(by decide), batch16[33]'(by decide), batch16[42]'(by decide), batch22[34]'(by decide), batch22[35]'(by decide),
  batch22[39]'(by decide), batch22[50]'(by decide), batch24[52]'(by decide), batch26[3]'(by decide), batch26[22]'(by decide), batch27[30]'(by decide),
  batch45[7]'(by decide), batch45[24]'(by decide), batch54[18]'(by decide), batch56[59]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys522.contains
  exactCore := true

private def localIndex522 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433619468983, 3, [0, 3, 8, 9], 36⟩,
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩, ⟨4433653088783, 3, [3, 6, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914567191, 3, [3, 5, 7, 8], 39⟩,
  ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4433620058655, 3, [3, 5, 7, 8], 33⟩, ⟨4433620058671, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433620058895, 3, [3, 5, 7, 8], 37⟩, ⟨4433617437335, 3, [3, 7, 8, 9], 25⟩, ⟨4433632248471, 3, [3, 4, 5, 8], 39⟩, ⟨4433653023415, 3, [3, 5, 6, 8], 35⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4433684546071, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433620058807, 3, [3, 5, 7, 8], 39⟩, ⟨4433617961623, 3, [3, 5, 7, 8], 37⟩, ⟨4433620058767, 3, [3, 5, 7, 8], 37⟩, ⟨4433619608079, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound522 : checkSeedIndex localPlan522 localIndex522 = true :=
  index_of_summary_map localPlan522 (by decide +kernel)

private def localTags522 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 396156143638008682480342498273146444068076126567437238304, 3065036388862362857052744223633632371290456001063096358, 393953178374921487562142636867831087375704944135471497249,
  2969248110027757063383897408405693854016615709330509866, 394144690626139537796138533637812197890172685613480869920, 3065036388862362857052744223633632371286233824872894468, 392707996517578388538681001871590697464345575142354714657,
  3065036388862362857052744223633632370134438215875170339, 392707996517578388538681001871590697279878134405259198497, 2298771080231360411963252728277938890521672308865765410, 394910976396194869822014831895997339846683917334334799897,
  1724076483106915354918522561362704726148411970272235544, 393186888220538257729064327601872160169510194988422004755, 1819864762099018821269597848792659163839783077882236936, 393091105787889990128170911516904675961978702610403229720,
  1819864762097626386047423439798324487516234592324816922, 393091105787666982676185605285489318779252218995343425560, 26563526245806398211927676541897447706650
]

private theorem localCoverage522 :
    indexedCliqueCoverage localPlan522 localIndex522 4433621762695 35183558353855 localTags522 = true := by decide +kernel

theorem localCovered522 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621762695 x) (upper : packedSubset x 35183558353855)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan522 localIndex522 localIndexSound522
    localCoverage522 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows522 kept (equal rfl ▸ correct) noClique absent

private def localKeys523 : List Nat := []

private def localRows523 : List SemanticReceipt := []

private theorem alignedRows523 :
    localRows523.map SemanticReceipt.core = localKeys523.map (fun c => c % 2^36) := by rfl

private def localPlan523 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[31]'(by decide), batch0[32]'(by decide), batch0[33]'(by decide),
  batch0[37]'(by decide), batch0[41]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide), batch1[10]'(by decide), batch1[27]'(by decide),
  batch1[37]'(by decide), batch1[42]'(by decide), batch1[46]'(by decide), batch1[49]'(by decide), batch1[52]'(by decide), batch2[55]'(by decide),
  batch3[30]'(by decide), batch3[56]'(by decide), batch4[2]'(by decide), batch4[37]'(by decide), batch4[49]'(by decide), batch4[61]'(by decide),
  batch5[7]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch6[8]'(by decide), batch7[25]'(by decide), batch7[29]'(by decide),
  batch7[56]'(by decide), batch7[57]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[39]'(by decide), batch12[41]'(by decide),
  batch12[50]'(by decide), batch13[0]'(by decide), batch13[6]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide), batch15[60]'(by decide),
  batch20[62]'(by decide), batch21[0]'(by decide), batch22[35]'(by decide), batch22[37]'(by decide), batch26[2]'(by decide), batch26[22]'(by decide),
  batch36[33]'(by decide), batch45[23]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys523.contains
  exactCore := true

private def localIndex523 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619468887, 3, [0, 3, 8, 9], 26⟩, ⟨4433619468943, 3, [1, 3, 8, 9], 35⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩,
  ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩,
  ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433619468911, 3, [1, 3, 8, 9], 39⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619534415, 3, [3, 7, 8, 9], 25⟩,
  ⟨4433619731023, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433653023375, 3, [3, 5, 6, 8], 31⟩, ⟨4433653088783, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩, ⟨4437914567191, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩, ⟨4433620058671, 3, [3, 5, 7, 8], 33⟩, ⟨4433620058703, 3, [3, 5, 7, 8], 37⟩, ⟨4433653023351, 3, [3, 5, 6, 8], 35⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩,
  ⟨4437912470031, 3, [3, 5, 7, 8], 39⟩, ⟨4433617961559, 3, [3, 5, 7, 8], 37⟩
]

private theorem localIndexSound523 : checkSeedIndex localPlan523 localIndex523 = true :=
  index_of_summary_map localPlan523 (by decide +kernel)

private def localTags523 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 395294103204548434781031437026118332363401514334361223199, 2969248110027757063383897408405769634398414296340631599, 396730813389493788846183497529128221693951630082052259872,
  2490341791983227017628437837893517659909755695583137818, 393091107249413931287967403131234507468240981588910800927, 2969248110027757063383897408405769431484510943332470813, 395102504723774847257713190975460989919027845736020639776,
  2969248110027757063383897408405693855170100215432351771, 395102504723774843854889521766057012140126544024771297312, 1819864762097626364784643439009142771787174137872125978, 396156143637451154981795681857704584067546326229552005144,
  2298771080231360433293530607538519132426056415567745060, 395773016830145737658789215774219454025645084635626602521, 1819864762097626364566892920582441854063582353878290465, 393474236980748454149031006872842558075683590703184150552,
  1724076483106940216425111220161947991872429659483934755, 393665778462042474688272129011008304626560854404778950675, 287354607644010131476535843796851371979519892725633036, 3160818821779622307883271846162057882137265992555692036,
  397018150457711802074568087961542954302656967588037525538, 3256601254607680139049144342970379946981235082937831443, 394144746163625483800348049487293240525991604784420028452, 3160818821779622307883271846162057882137265992552943638,
  396634998803540498587431918871918380732982715707600142370, 3256601254607680139049144342970379946981235082936782850, 392516472574057332351660120952675049333250486248438759460, 304947597330
]

private theorem localCoverage523 :
    indexedCliqueCoverage localPlan523 localIndex523 4433621762631 35183558353919 localTags523 = true := by decide +kernel

theorem localCovered523 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621762631 x) (upper : packedSubset x 35183558353919)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan523 localIndex523 localIndexSound523
    localCoverage523 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows523 kept (equal rfl ▸ correct) noClique absent

private def localKeys524 : List Nat := []

private def localRows524 : List SemanticReceipt := []

private theorem alignedRows524 :
    localRows524.map SemanticReceipt.core = localKeys524.map (fun c => c % 2^36) := by rfl

private def localPlan524 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[21]'(by decide), batch0[33]'(by decide), batch0[36]'(by decide), batch0[37]'(by decide), batch0[60]'(by decide),
  batch1[10]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch1[52]'(by decide),
  batch3[61]'(by decide), batch4[6]'(by decide), batch4[46]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[21]'(by decide),
  batch5[29]'(by decide), batch5[31]'(by decide), batch5[32]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide),
  batch7[9]'(by decide), batch7[43]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide),
  batch11[4]'(by decide), batch11[17]'(by decide), batch12[41]'(by decide), batch12[50]'(by decide), batch12[53]'(by decide), batch13[0]'(by decide),
  batch13[6]'(by decide), batch14[42]'(by decide), batch14[49]'(by decide), batch16[33]'(by decide), batch16[42]'(by decide), batch19[46]'(by decide),
  batch19[47]'(by decide), batch20[58]'(by decide), batch21[56]'(by decide), batch22[24]'(by decide), batch26[3]'(by decide), batch26[13]'(by decide),
  batch26[22]'(by decide), batch27[30]'(by decide), batch36[1]'(by decide), batch36[33]'(by decide), batch44[49]'(by decide), batch45[4]'(by decide),
  batch54[14]'(by decide), batch54[17]'(by decide), batch56[2]'(by decide), batch56[59]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys524.contains
  exactCore := true

private def localIndex524 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433619469071, 3, [1, 3, 8, 9], 29⟩, ⟨4433619472911, 3, [3, 4, 8, 9], 27⟩, ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4450799337999, 3, [5, 6, 7, 8], 29⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4502338945551, 3, [3, 4, 7, 8], 28⟩,
  ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433619472951, 3, [3, 4, 8, 9], 28⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619997207, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433617371927, 3, [0, 3, 8, 9], 29⟩, ⟨4433617375767, 3, [3, 4, 8, 9], 27⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4437914436151, 3, [3, 5, 8], 35⟩,
  ⟨4437914567191, 3, [3, 5, 7, 8], 39⟩, ⟨4442209403447, 3, [4, 6, 7, 8], 31⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4450799338263, 3, [2, 3, 7, 8], 35⟩, ⟨4450797240855, 3, [5, 6, 7, 8], 29⟩, ⟨4433615344287, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615344303, 3, [3, 4, 5, 8], 35⟩, ⟨4433615737367, 3, [4, 5, 7, 8], 33⟩, ⟨4433619538575, 3, [3, 4, 5, 8], 35⟩, ⟨4433619997199, 3, [3, 4, 5, 8], 41⟩, ⟨4433653023415, 3, [3, 5, 6, 8], 35⟩, ⟨4433653088823, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4433684546071, 3, [3, 6, 7, 8], 31⟩, ⟨4437927088647, 2, [1, 3, 5, 6, 8], 25⟩, ⟨4437912470031, 3, [3, 5, 7, 8], 39⟩, ⟨4433619538615, 3, [3, 4, 5, 8], 29⟩, ⟨4433619677719, 3, [3, 4, 7, 8], 39⟩,
  ⟨4433617507223, 3, [3, 4, 5, 8], 29⟩, ⟨4433617572503, 3, [3, 4, 5, 8], 29⟩, ⟨4433617699351, 3, [4, 5, 7, 8], 39⟩, ⟨4433619608079, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound524 : checkSeedIndex localPlan524 localIndex524 = true :=
  index_of_summary_map localPlan524 (by decide +kernel)

private def localTags524 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 397018157764930081423514692393010502948052051795858423839, 395964536388292167061028294900096396628814093413661610032, 2394559359065967566777466502221545589307737243842973732,
  395198325156225290643778463054232049378661702086179094554, 396156083716194852280288279784684449950940437455163035674, 1724076483106915375859059198648279516626492127633936421, 393186889682039895059967245805556992885793214644354547731,
  3448164658739854662753715032651121722337183801683677192, 1251144875301762550817130138938282209641752650540847107, 393378439842027104097838845512447663175015407557964660754, 3256601254607680139049144347922215404881626625204555785,
  392707987749460600486178283759599481751280927812507336740, 3448164658739854662753715032651046163324459491512877061, 392707987748834841290168979821690487178438995279288995843, 2969248110027757063383897408405693854028420031537414207,
  396922370947552510109237814911115727323555142476668928032, 395485672454687144676624930709538889315316212116210974745, 2490341791983227017628437842858652518161455587874508831, 394815193963411427773235560496852522141943235216310009887,
  395868797800535529902153691513067333760172455081727823919, 1819864762097626364566892366030034029929525450698002465, 393091105787912290533087075219107748216876743540140998680, 392510473019092964325770993194886011113116072824057237536,
  1724076574429863823113937786069899502131957982783148043, 393186889682017594314768715182415457167520566282848567315, 3448164658739854662753715032651121722337183801685315592, 484974564455596659492621420659261248791031527101894658,
  392510473019092964325770993194886011111963133787126235149, 6040265054087884899102380753779225502371641195812687872, 397586849882994138090658256899610308635853743993814974472, 2490341791983227017628437842863487409783174753980256305,
  396533228506647530657671700129426822723017031940461297695, 478972085685111491739887495603602011003091838636261389, 394432096385090620321525944685495160402172649137945837581, 396341685563761300850926858345660773009239517942506065937,
  26563567784102044297362774303116394827777
]

private theorem localCoverage524 :
    indexedCliqueCoverage localPlan524 localIndex524 4433621766663 35183558357951 localTags524 = true := by decide +kernel

theorem localCovered524 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621766663 x) (upper : packedSubset x 35183558357951)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan524 localIndex524 localIndexSound524
    localCoverage524 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows524 kept (equal rfl ▸ correct) noClique absent

private def localKeys525 : List Nat := []

private def localRows525 : List SemanticReceipt := []

private theorem alignedRows525 :
    localRows525.map SemanticReceipt.core = localKeys525.map (fun c => c % 2^36) := by rfl

private def localPlan525 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[21]'(by decide), batch3[30]'(by decide), batch3[56]'(by decide), batch4[49]'(by decide), batch19[43]'(by decide), batch19[45]'(by decide),
  batch19[47]'(by decide), batch21[55]'(by decide), batch45[4]'(by decide), batch54[13]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys525.contains
  exactCore := true

private def localIndex525 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433615344223, 3, [3, 4, 5, 8], 35⟩, ⟨4433615344247, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615344303, 3, [3, 4, 5, 8], 35⟩, ⟨4433619538511, 3, [3, 4, 5, 8], 35⟩, ⟨4433619677719, 3, [3, 4, 7, 8], 39⟩, ⟨4433617506903, 3, [3, 4, 5, 8], 35⟩
]

private theorem localIndexSound525 : checkSeedIndex localPlan525 localIndex525 = true :=
  index_of_summary_map localPlan525 (by decide +kernel)

private def localTags525 : Array Nat :=
  #[
  478910793939289658680248377291494275789790493362618375, 4405930526062903486049793471243488522369675026588569607, 1245159934552320872837071442995941881067189538715926533, 287354607644004346588026125616197465017494099766349831,
  389121979325927561824593460374328572331873417521135620, 103768290200542122237208626159556797349205495316485
]

private theorem localCoverage525 :
    indexedCliqueCoverage localPlan525 localIndex525 4433621766727 35183558358015 localTags525 = true := by decide +kernel

theorem localCovered525 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621766727 x) (upper : packedSubset x 35183558358015)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan525 localIndex525 localIndexSound525
    localCoverage525 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows525 kept (equal rfl ▸ correct) noClique absent

private def localKeys526 : List Nat := []

private def localRows526 : List SemanticReceipt := []

private theorem alignedRows526 :
    localRows526.map SemanticReceipt.core = localKeys526.map (fun c => c % 2^36) := by rfl

private def localPlan526 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch4[49]'(by decide), batch4[51]'(by decide), batch4[63]'(by decide), batch5[8]'(by decide), batch5[32]'(by decide), batch5[63]'(by decide),
  batch6[21]'(by decide), batch11[17]'(by decide), batch12[52]'(by decide), batch14[49]'(by decide), batch19[37]'(by decide), batch19[39]'(by decide),
  batch22[52]'(by decide), batch22[55]'(by decide), batch22[60]'(by decide), batch26[22]'(by decide), batch27[30]'(by decide), batch45[3]'(by decide),
  batch45[13]'(by decide), batch45[14]'(by decide), batch45[15]'(by decide), batch45[16]'(by decide), batch46[3]'(by decide), batch53[63]'(by decide),
  batch54[0]'(by decide), batch54[9]'(by decide), batch56[0]'(by decide), batch56[2]'(by decide), batch56[59]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys526.contains
  exactCore := true

private def localIndex526 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩, ⟨4433619477271, 3, [1, 3, 4, 8], 35⟩, ⟨4433619536399, 3, [3, 6, 7, 8], 35⟩, ⟨4433619731095, 3, [3, 5, 7, 8], 43⟩, ⟨4433617379863, 3, [0, 3, 4, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4442207306263, 3, [4, 6, 7, 8], 29⟩, ⟨4433615342175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615342199, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433617439255, 3, [3, 6, 7, 8], 25⟩, ⟨4433617699351, 3, [5, 6, 7, 8], 33⟩, ⟨4433617898007, 3, [3, 5, 7, 8], 41⟩, ⟨4433650991639, 3, [3, 6, 7, 8], 35⟩, ⟨4433684546071, 3, [3, 6, 7, 8], 31⟩, ⟨4433619675671, 3, [3, 4, 7, 8], 39⟩,
  ⟨4433617439287, 3, [3, 6, 7, 8], 35⟩, ⟨4433617439319, 3, [3, 6, 7, 8], 35⟩, ⟨4433617439383, 3, [3, 6, 7, 8], 29⟩, ⟨4433617439511, 3, [3, 6, 7, 8], 31⟩, ⟨4433634216455, 3, [3, 4, 6, 8], 35⟩, ⟨4433619536463, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433619536527, 3, [3, 6, 7, 8], 39⟩, ⟨4433617439639, 3, [3, 6, 7, 8], 35⟩, ⟨4433617439415, 3, [3, 6, 7, 8], 39⟩, ⟨4433617699351, 3, [4, 5, 7, 8], 39⟩, ⟨4433619608079, 3, [1, 3, 4, 8], 39⟩
]

private theorem localIndexSound526 : checkSeedIndex localPlan526 localIndex526 = true :=
  index_of_summary_map localPlan526 (by decide +kernel)

private def localTags526 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 392899552614425383859736864946518598871215839893612265497, 4405930526062903486054661333714989392219561127393955854, 394042935036030514091047360399211294742077514899163774981,
  6040212439782237630764115007523764201754308257744424960, 394234515887350006212999372777719007296687752164038344712, 6040222579018146389174453753968975774180128521674756112, 394617609172353639282267559057804755696514296848606035971,
  484924781855356799198433179713255866456908538520731726, 394521826739259372430345353281777444982997226518707376138, 393378460394014759249211023615774441910935972139439357957, 2767031596102171688964
]

private theorem localCoverage526 :
    indexedCliqueCoverage localPlan526 localIndex526 4433621764615 35183558360063 localTags526 = true := by decide +kernel

theorem localCovered526 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621764615 x) (upper : packedSubset x 35183558360063)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan526 localIndex526 localIndexSound526
    localCoverage526 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows526 kept (equal rfl ▸ correct) noClique absent

private def localKeys527 : List Nat := []

private def localRows527 : List SemanticReceipt := []

private theorem alignedRows527 :
    localRows527.map SemanticReceipt.core = localKeys527.map (fun c => c % 2^36) := by rfl

private def localPlan527 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[37]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[27]'(by decide), batch1[37]'(by decide), batch3[30]'(by decide),
  batch3[33]'(by decide), batch4[4]'(by decide), batch4[5]'(by decide), batch4[6]'(by decide), batch4[28]'(by decide), batch4[49]'(by decide),
  batch4[62]'(by decide), batch4[63]'(by decide), batch5[7]'(by decide), batch5[11]'(by decide), batch6[8]'(by decide), batch6[12]'(by decide),
  batch7[29]'(by decide), batch19[29]'(by decide), batch19[30]'(by decide), batch19[32]'(by decide), batch19[33]'(by decide), batch21[47]'(by decide),
  batch21[48]'(by decide), batch21[49]'(by decide), batch21[50]'(by decide), batch21[51]'(by decide), batch21[52]'(by decide), batch21[58]'(by decide),
  batch44[46]'(by decide), batch45[3]'(by decide), batch45[4]'(by decide), batch45[20]'(by decide), batch53[63]'(by decide), batch54[0]'(by decide),
  batch54[1]'(by decide), batch54[2]'(by decide), batch54[15]'(by decide), batch54[16]'(by decide)
]
  ears := group5_sharedEarTable
  accepted := localKeys527.contains
  exactCore := true

private def localIndex527 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433619477007, 3, [1, 3, 4, 8], 35⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437914436111, 3, [3, 5, 8], 27⟩, ⟨4442209403407, 3, [4, 6, 7, 8], 29⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩,
  ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩, ⟨4433615604239, 3, [4, 5, 7, 8], 41⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩, ⟨4433619477047, 3, [0, 3, 4, 8], 36⟩,
  ⟨4433619535375, 3, [3, 6, 7, 8], 25⟩, ⟨4433619536399, 3, [3, 6, 7, 8], 35⟩, ⟨4433619731023, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433619796495, 3, [5, 6, 7, 8], 35⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩,
  ⟨4433653088783, 3, [3, 6, 7, 8], 35⟩, ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩, ⟨4433619535391, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433619535407, 3, [3, 6, 7, 8], 35⟩, ⟨4433619535415, 3, [3, 6, 7, 8], 35⟩, ⟨4433619535439, 3, [3, 6, 7, 8], 29⟩, ⟨4433619535503, 3, [3, 6, 7, 8], 35⟩, ⟨4433619535631, 3, [3, 6, 7, 8], 31⟩, ⟨4433619539471, 3, [3, 6, 7, 8], 35⟩,
  ⟨4433619535695, 3, [3, 6, 7, 8], 35⟩, ⟨4433619675671, 3, [3, 4, 7, 8], 39⟩, ⟨4433619677719, 3, [3, 4, 7, 8], 39⟩, ⟨4433617569303, 3, [3, 6, 7, 8], 35⟩, ⟨4433619536463, 3, [3, 6, 7, 8], 39⟩, ⟨4433619536527, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433619539599, 3, [3, 6, 7, 8], 39⟩, ⟨4433619539535, 3, [3, 6, 7, 8], 39⟩, ⟨4433617569367, 3, [3, 6, 7, 8], 39⟩, ⟨4433617569431, 3, [3, 6, 7, 8], 39⟩
]

private theorem localIndexSound527 : checkSeedIndex localPlan527 localIndex527 = true :=
  index_of_summary_map localPlan527 (by decide +kernel)

private def localTags527 : Array Nat :=
  #[
  1245159934552329358856732997874451992954523066533937163, 392516411190921656412203563660176923107423484985734266898, 383128271127732777901405880563900236014301898612019201, 2298771080231360411963249405655411892976338808108023854,
  392899564215026333461033160902773970270408529796177924124, 394330266258398085232620643374371276039442150315157618751, 484923411742178715093077631296650432336554775564976191, 1724076483106915375978156710591744419237552269911003157,
  394240464290113876177748224144443466110341817273161351187, 392803793474233676702428160222329275605210465119440666629, 1245159934552331060268567602566769309847281121764904980, 478972085685111491453983000340980917650428325383180315,
  1245160025940780119722905046370144054496076289698238497, 1724076575054291472886006191979384438479537459868078103, 393186908590551831401129858053405609361515829086277537817, 4405930526062884749573887455699410902783717843575050246,
  395766979366835944043588567054921057032494006604080091175, 484945242878288598335738899981067534323330663327268869, 9673987806485403779028892247511511030026768472963223571, 393378471994551601694283999701389202536680739346409979916,
  287435079994561032511831422721886298651136932182294532, 389155593975096704231703679630234642269710186911236100, 1724076483108309852962351714700193102620957053381574661, 484942319875014276812269413549865565147678664873676813,
  670580888068707891171185434709013686449748658685415445, 383128271127731416771938984144747494428493165665386504, 51042869081635307710880880039698438160430
]

private theorem localCoverage527 :
    indexedCliqueCoverage localPlan527 localIndex527 4433621763591 35183558361087 localTags527 = true := by decide +kernel

theorem localCovered527 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621763591 x) (upper : packedSubset x 35183558361087)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan527 localIndex527 localIndexSound527
    localCoverage527 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows527 kept (equal rfl ▸ correct) noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def group6_sharedEarTable : Array Nat := #[
  15446009154, 15443060034, 15476483394, 15441831234, 15439587234, 15443056194, 15446009153, 15443060033, 15476483393,
  15441831233, 15443056193, 15693355074, 15693355073, 9757566817, 9757555297, 15389468513, 15389456993, 15695701314,
  15439587233, 15194350914, 15194350913, 10899383617, 14049323154, 14049507474, 14049376914, 14049388434, 14051604114,
  14051419794, 15693334674, 14103831954, 14100882834, 11151041857, 11148092737, 11181516097, 11146863937, 11144619937,
  11148088897, 14300981394, 14301165714, 14623982994, 14671168914, 14584096914, 14052534114, 14052522594, 15389468514,
  15389456994, 14052534113, 14052522593, 11094501217, 11094489697, 14938359954, 14049323393, 9754356097
]

private def localKeys528 : List Nat := []

private def localRows528 : List SemanticReceipt := []

private theorem alignedRows528 :
    localRows528.map SemanticReceipt.core = localKeys528.map (fun c => c % 2^36) := by rfl

private def localPlan528 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group6_sharedEarTable
  accepted := localKeys528.contains
  exactCore := true

private def localIndex528 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound528 : checkSeedIndex localPlan528 localIndex528 = true :=
  index_of_summary_map localPlan528 (by decide +kernel)

private def localTags528 : Array Nat :=
  #[
  1043680002064
]

private theorem localCoverage528 :
    indexedCliqueCoverage localPlan528 localIndex528 4433621598727 35183558393855 localTags528 = true := by decide +kernel

theorem localCovered528 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433621598727 x) (upper : packedSubset x 35183558393855)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan528 localIndex528 localIndexSound528
    localCoverage528 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows528 kept (equal rfl ▸ correct) noClique absent

private def localKeys529 : List Nat := []

private def localRows529 : List SemanticReceipt := []

private theorem alignedRows529 :
    localRows529.map SemanticReceipt.core = localKeys529.map (fun c => c % 2^36) := by rfl

private def localPlan529 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group6_sharedEarTable
  accepted := localKeys529.contains
  exactCore := true

private def localIndex529 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound529 : checkSeedIndex localPlan529 localIndex529 = true :=
  index_of_summary_map localPlan529 (by decide +kernel)

private def localTags529 : Array Nat :=
  #[
  183
]

private theorem localCoverage529 :
    indexedCliqueCoverage localPlan529 localIndex529 4433629954567 35183566782463 localTags529 = true := by decide +kernel

theorem localCovered529 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433629954567 x) (upper : packedSubset x 35183566782463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan529 localIndex529 localIndexSound529
    localCoverage529 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows529 kept (equal rfl ▸ correct) noClique absent

private def localKeys530 : List Nat := []

private def localRows530 : List SemanticReceipt := []

private theorem alignedRows530 :
    localRows530.map SemanticReceipt.core = localKeys530.map (fun c => c % 2^36) := by rfl

private def localPlan530 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group6_sharedEarTable
  accepted := localKeys530.contains
  exactCore := true

private def localIndex530 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound530 : checkSeedIndex localPlan530 localIndex530 = true :=
  index_of_summary_map localPlan530 (by decide +kernel)

private def localTags530 : Array Nat :=
  #[
  45
]

private theorem localCoverage530 :
    indexedCliqueCoverage localPlan530 localIndex530 4433078403591 35183029911551 localTags530 = true := by decide +kernel

theorem localCovered530 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4433078403591 x) (upper : packedSubset x 35183029911551)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan530 localIndex530 localIndexSound530
    localCoverage530 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows530 kept (equal rfl ▸ correct) noClique absent

private def localKeys531 : List Nat := []

private def localRows531 : List SemanticReceipt := []

private theorem alignedRows531 :
    localRows531.map SemanticReceipt.core = localKeys531.map (fun c => c % 2^36) := by rfl

private def localPlan531 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group6_sharedEarTable
  accepted := localKeys531.contains
  exactCore := true

private def localIndex531 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound531 : checkSeedIndex localPlan531 localIndex531 = true :=
  index_of_summary_map localPlan531 (by decide +kernel)

private def localTags531 : Array Nat :=
  #[
  46
]

private theorem localCoverage531 :
    indexedCliqueCoverage localPlan531 localIndex531 4434152145415 35184088736263 localTags531 = true := by decide +kernel

theorem localCovered531 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145415 x) (upper : packedSubset x 35184088736263)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan531 localIndex531 localIndexSound531
    localCoverage531 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows531 kept (equal rfl ▸ correct) noClique absent

private def localKeys532 : List Nat := [4434152145447, 4434168922663, 4434185699879, 4434219254311, 4434236031527, 4434252808743, 4438447112743, 4438463889959, 4438514221607, 4438530998823, 4442742080039, 4442775634471, 4442809188903, 4442842743335, 4451332014631, 4451399123495, 4459921949223, 4709030052391, 22026338189863, 22043518059047]

private def localRows532 : List SemanticReceipt := [(ofOriginal (liftPart26_3[1]'(by decide))), (ofCompact SevenBitmap.row672 SevenBitmap.bank672 SevenBitmap.checked672), (ofCompact SevenBitmap.row714 SevenBitmap.bank714 SevenBitmap.checked714), (ofCompact SevenBitmap.row722 SevenBitmap.bank722 SevenBitmap.checked722), (ofCompact SevenBitmap.row754 SevenBitmap.bank754 SevenBitmap.checked754), (ofCompact SevenBitmap.row799 SevenBitmap.bank799 SevenBitmap.checked799), (ofCompact SevenBitmap.row897 SevenBitmap.bank897 SevenBitmap.checked897), (ofCompact SevenBitmap.row930 SevenBitmap.bank930 SevenBitmap.checked930), (ofCompact SevenBitmap.row956 SevenBitmap.bank956 SevenBitmap.checked956), (ofCompact SevenBitmap.row984 SevenBitmap.bank984 SevenBitmap.checked984), (ofCompact SevenBitmap.row1073 SevenBitmap.bank1073 SevenBitmap.checked1073), (ofCompact SevenBitmap.row1100 SevenBitmap.bank1100 SevenBitmap.checked1100), (ofCompact SevenBitmap.row1104 SevenBitmap.bank1104 SevenBitmap.checked1104), (ofCompact SevenBitmap.row1116 SevenBitmap.bank1116 SevenBitmap.checked1116), (ofOriginal (liftPart56_2[2]'(by decide))), (ofCompact SevenBitmap.row1223 SevenBitmap.bank1223 SevenBitmap.checked1223), (ofCompact SevenBitmap.row1239 SevenBitmap.bank1239 SevenBitmap.checked1239), (ofOriginal (liftPart26_3[1]'(by decide))), (ofOriginal (liftPart26_3[1]'(by decide))), (ofOriginal (liftPart56_2[2]'(by decide)))]

private theorem alignedRows532 :
    localRows532.map SemanticReceipt.core = localKeys532.map (fun c => c % 2^36) := by rfl

private def localPlan532 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[20]'(by decide), batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide), batch10[35]'(by decide),
  batch12[27]'(by decide), batch12[29]'(by decide), batch12[31]'(by decide), batch14[1]'(by decide), batch14[14]'(by decide), batch15[26]'(by decide),
  batch15[39]'(by decide), batch15[57]'(by decide), batch17[12]'(by decide), batch17[13]'(by decide), batch17[36]'(by decide), batch18[23]'(by decide),
  batch18[24]'(by decide), batch18[25]'(by decide), batch18[26]'(by decide), batch18[27]'(by decide), batch18[28]'(by decide), batch19[10]'(by decide),
  batch19[12]'(by decide), batch19[15]'(by decide), batch19[18]'(by decide), batch19[20]'(by decide), batch35[27]'(by decide), batch35[37]'(by decide),
  batch35[39]'(by decide), batch36[61]'(by decide), batch37[2]'(by decide), batch37[12]'(by decide), batch37[14]'(by decide), batch37[16]'(by decide),
  batch39[45]'(by decide), batch39[54]'(by decide), batch40[5]'(by decide), batch40[7]'(by decide), batch40[24]'(by decide), batch40[26]'(by decide),
  batch40[28]'(by decide), batch40[30]'(by decide), batch43[13]'(by decide), batch43[28]'(by decide), batch43[58]'(by decide), batch53[49]'(by decide),
  batch53[55]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys532.contains
  exactCore := true

private def localIndex532 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4436299629095, 3, [0, 7, 8, 9], 17⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4434202477095, 3, [4, 5, 8, 9], 15⟩,
  ⟨4435242664487, 3, [0, 4, 8, 9], 25⟩, ⟨4436333183527, 3, [0, 5, 6], 24⟩, ⟨4435292996135, 3, [0, 3, 4, 9], 21⟩, ⟨4438480667175, 3, [1, 5, 8, 9], 23⟩, ⟨4439520854567, 3, [0, 3, 4, 9], 26⟩, ⟨4441685115431, 3, [4, 7, 8, 9], 31⟩,
  ⟨4444889563687, 3, [1, 7, 8, 9], 22⟩, ⟨4447037047335, 3, [1, 7, 8, 9], 22⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4455626981927, 3, [1, 3, 7, 9], 27⟩, ⟨4707989864999, 2, [0, 3, 5, 8, 9], 19⟩,
  ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4710103794183, 3, [0, 3, 4, 7], 21⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4716546245159, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4725136179751, 2, [0, 3, 7, 8, 9], 19⟩, ⟨22025281225255, 2, [1, 4, 7, 8, 9], 14⟩,
  ⟨22025298002471, 2, [5, 7, 8, 9], 14⟩, ⟨22030633157159, 3, [6, 7, 9], 19⟩, ⟨22034928124455, 3, [0, 6, 7, 9], 21⟩, ⟨22300142354983, 3, [0, 4, 9], 14⟩, ⟨4435276218919, 3, [0, 6, 7, 8], 31⟩, ⟨4435309773351, 3, [0, 6, 7, 8], 26⟩,
  ⟨4435326550567, 3, [0, 6, 7, 8], 26⟩, ⟨4437423702567, 3, [1, 5, 6, 8], 31⟩, ⟨4437474034215, 3, [3, 4, 5, 6], 27⟩, ⟨4439537631783, 3, [0, 5], 25⟩, ⟨4439554408999, 3, [0, 5, 6], 26⟩, ⟨4439587963431, 3, [0, 3, 6, 7], 31⟩,
  ⟨4441718669863, 3, [4, 6, 7, 8], 31⟩, ⟨4441752224295, 3, [4, 6, 7, 8], 31⟩, ⟨4443832599079, 3, [0, 4, 7], 25⟩, ⟨4443882930727, 3, [0, 4, 6, 7], 30⟩, ⟨4445980082727, 3, [4, 7], 25⟩, ⟨4445996859943, 3, [0, 3, 6, 7], 35⟩,
  ⟨4446030414375, 3, [0, 6, 7, 8], 26⟩, ⟨4448110789159, 3, [0, 6, 7], 26⟩, ⟨4452472865319, 3, [1, 6, 7, 8], 24⟩, ⟨4454620348967, 3, [0, 6, 7, 8], 28⟩, ⟨4463143174695, 3, [0, 5, 6, 7], 23⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩,
  ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound532 : checkSeedIndex localPlan532 localIndex532 = true :=
  index_of_summary_map localPlan532 (by decide +kernel)

private def localTags532 : Array Nat :=
  #[
  3831295851576018959288342646390428755272122105245270040, 3927078284405457337113199509900917429586259329321467945, 3543948643678859474261887509558539332995829408820101163, 392612193556712646864188149648672579777326184114392858662,
  4214425582865943753947872057650424778259891474053337110, 3639730985921288267291783957377147531703355225600032815, 394336249645698874166241918977436978715450453991929413671, 4214425582865943753947872057650424778259874019306180610,
  392420649128508591451466625344036364890022996616121221167, 3735513418747962489246745536482337255287299983439822882, 392707968658482570411830233054712971384700783647021797376, 3166759916855514026622145958222885998107439881761525763,
  3256601254607680160405383944136719577919566949235556386, 104881762485242141482781162217673293598466914561026228260, 4118641688536249953008549040916034485729540167585435652, 3448164749371466758886538790274661582154204722808946732,
  392703582715575315184374850005787296545360547228378595365, 3831295851576018959288342646390437906001677409863208963, 392420628758428108419008530747313585266507820006707494953, 2496342809385873540983758098491806108446033412050522157,
  4214425582865943753947872057650424778259874019039772703, 3448164749683676851300524952774262638886676630223716399, 392703588561671066808215911471215843356834004434596266021, 396251886609735005218859937399868219512097850728498925571,
  3831295851576018959288342646390428755272139732058308640, 392420628758405807673810000124172049529788427571491962921, 394617670464524583000801527423346830287526809422195200015, 2490341883462282063499126715420773598950785294822736970,
  4214425582865943753947872057650424778259874019039772703, 3448164749661376106101755615179071442164858920795308079, 4118641688536249953008549040915959535464172888168402955, 396156104176929247473517947310636611238429630755620454444,
  3160818821781018507770219979599362946764504028151873568, 104790402532997466676350414781492938372069403181181042722, 3543948553069548484986970959745997379959537617518986311, 396922337265554066897830316279046636731160859501037813798,
  3448164658739854662753715037607717822567369629521350674, 393953125760482401951652330556853152861375144575612878885, 3543948553069548463693038371252415123213167827733254146, 396922337265397959299464354661457475287254673175293132838,
  326741931521906781202698164178961
]

private theorem localCoverage532 :
    indexedCliqueCoverage localPlan532 localIndex532 4434152145447 35184087941671 localTags532 = true := by decide +kernel

theorem localCovered532 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145447 x) (upper : packedSubset x 35184087941671)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan532 localIndex532 localIndexSound532
    localCoverage532 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows532 kept (equal rfl ▸ correct) noClique absent

private def localKeys533 : List Nat := [4434152669735, 4451332538919]

private def localRows533 : List SemanticReceipt := [(ofCompact SevenBitmap.row534 SevenBitmap.bank534 SevenBitmap.checked534), (ofCompact SevenBitmap.row1212 SevenBitmap.bank1212 SevenBitmap.checked1212)]

private theorem alignedRows533 :
    localRows533.map SemanticReceipt.core = localKeys533.map (fun c => c % 2^36) := by rfl

private def localPlan533 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide), batch10[12]'(by decide), batch10[29]'(by decide),
  batch10[48]'(by decide), batch12[22]'(by decide), batch13[59]'(by decide), batch15[21]'(by decide), batch17[12]'(by decide), batch17[13]'(by decide),
  batch18[21]'(by decide), batch19[6]'(by decide), batch33[34]'(by decide), batch34[16]'(by decide), batch36[57]'(by decide), batch37[0]'(by decide),
  batch42[63]'(by decide), batch43[24]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys533.contains
  exactCore := true

private def localIndex533 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4434169446951, 3, [5, 7, 8, 9], 31⟩, ⟨4434186224167, 3, [3, 4, 5, 9], 21⟩,
  ⟨4434219778599, 3, [3, 4, 5, 9], 21⟩, ⟨4435226411559, 3, [0, 3, 4, 5], 26⟩, ⟨4438447637031, 3, [3, 5, 7, 9], 27⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩,
  ⟨4707956834855, 3, [3, 5, 7, 9], 21⟩, ⟨22025264972327, 3, [0, 7, 8, 9], 15⟩, ⟨4433129259559, 3, [5, 6, 7, 8], 31⟩, ⟨4433162813991, 3, [5, 6, 7, 8], 31⟩, ⟨4437407449639, 3, [3, 5, 6, 7], 27⟩, ⟨4437441004071, 3, [5, 6, 7, 8], 27⟩,
  ⟨4450325905959, 2, [3, 5, 6, 7], 23⟩, ⟨4454553764391, 3, [0, 3, 5, 7], 35⟩
]

private theorem localIndexSound533 : checkSeedIndex localPlan533 localIndex533 = true :=
  index_of_summary_map localPlan533 (by decide +kernel)

private def localTags533 : Array Nat :=
  #[
  3831295851576018959288342646390428755272122105245270040, 392324846325488548222979472897785645404248672173990543401, 104881762552434286765953929743120412753956427778545221668, 394144683318674568682501765577624484688255898612704350211,
  393953134529805457572850505127253763344221921424674590729, 393857353558345234302808201779207584164708681202399842311, 393282654576848303218881072877362263048928817985756336135, 6006863409189722019389410103978741372695655668060169
]

private theorem localCoverage533 :
    indexedCliqueCoverage localPlan533 localIndex533 4434152669735 35184088465959 localTags533 = true := by decide +kernel

theorem localCovered533 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152669735 x) (upper : packedSubset x 35184088465959)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan533 localIndex533 localIndexSound533
    localCoverage533 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows533 kept (equal rfl ▸ correct) noClique absent

private def localKeys534 : List Nat := [4434152407591, 4451332276775]

private def localRows534 : List SemanticReceipt := [(ofCompact SevenBitmap.row521 SevenBitmap.bank521 SevenBitmap.checked521), (ofCompact SevenBitmap.row1206 SevenBitmap.bank1206 SevenBitmap.checked1206)]

private theorem alignedRows534 :
    localRows534.map SemanticReceipt.core = localKeys534.map (fun c => c % 2^36) := by rfl

private def localPlan534 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide), batch9[30]'(by decide), batch10[11]'(by decide),
  batch10[28]'(by decide), batch10[46]'(by decide), batch12[20]'(by decide), batch12[22]'(by decide), batch13[58]'(by decide), batch15[20]'(by decide),
  batch15[21]'(by decide), batch17[13]'(by decide), batch18[20]'(by decide), batch19[4]'(by decide), batch35[25]'(by decide), batch36[32]'(by decide),
  batch36[55]'(by decide), batch37[8]'(by decide), batch39[15]'(by decide), batch43[9]'(by decide), batch53[49]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys534.contains
  exactCore := true

private def localIndex534 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4434152931879, 3, [4, 5, 7, 9], 21⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩,
  ⟨4434185962023, 3, [1, 5, 8, 9], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435226149415, 3, [0, 4, 7, 9], 29⟩, ⟨4435226411559, 3, [0, 3, 4, 5], 26⟩, ⟨4437373633063, 3, [1, 7, 8, 9], 27⟩, ⟨4441668600359, 3, [0, 4, 7], 23⟩,
  ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4707956572711, 3, [5, 7, 8, 9], 21⟩, ⟨22025264710183, 3, [0, 7, 8, 9], 15⟩, ⟨4436333445671, 3, [0, 4, 5], 28⟩, ⟨4437374157351, 3, [3, 4, 5, 7], 43⟩,
  ⟨4437407187495, 3, [1, 5, 7, 8], 43⟩, ⟨4439521116711, 3, [0, 4, 7], 25⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4452406018599, 3, [0, 4, 5, 7], 30⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound534 : checkSeedIndex localPlan534 localIndex534 = true :=
  index_of_summary_map localPlan534 (by decide +kernel)

private def localTags534 : Array Nat :=
  #[
  3735513418747962489246745536482261419576510792636825619, 392420646296090944451064207085788940877284338529102004264, 104790390840984368029127069152014276641805245933720702976, 392324859388193266824038232216752258807012790139181270087,
  394240494981336048992201218604762360580385389127660077092, 394240483289322949664413139133406771922222174256283193363, 3448164658739854662753715032651046164473457891655815186, 2496301886670996732179337472285398183156212165559455748,
  392995335047253441690923505838466136956807437809403035679, 4101
]

private theorem localCoverage534 :
    indexedCliqueCoverage localPlan534 localIndex534 4434152407591 35184088728103 localTags534 = true := by decide +kernel

theorem localCovered534 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152407591 x) (upper : packedSubset x 35184088728103)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan534 localIndex534 localIndexSound534
    localCoverage534 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows534 kept (equal rfl ▸ correct) noClique absent

private def localKeys535 : List Nat := [4434152153639, 4434152415783, 4442742088231, 4451332022823, 4459921957415]

private def localRows535 : List SemanticReceipt := [(ofCompact SevenBitmap.row455 SevenBitmap.bank455 SevenBitmap.checked455), (ofCompact SevenBitmap.row527 SevenBitmap.bank527 SevenBitmap.checked527), (ofCompact SevenBitmap.row1089 SevenBitmap.bank1089 SevenBitmap.checked1089), (ofCompact SevenBitmap.row1192 SevenBitmap.bank1192 SevenBitmap.checked1192), (ofCompact SevenBitmap.row1243 SevenBitmap.bank1243 SevenBitmap.checked1243)]

private theorem alignedRows535 :
    localRows535.map SemanticReceipt.core = localKeys535.map (fun c => c % 2^36) := by rfl

private def localPlan535 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[20]'(by decide), batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide), batch9[29]'(by decide),
  batch10[5]'(by decide), batch10[11]'(by decide), batch10[23]'(by decide), batch10[40]'(by decide), batch10[46]'(by decide), batch12[20]'(by decide),
  batch13[54]'(by decide), batch17[12]'(by decide), batch18[18]'(by decide), batch18[61]'(by decide), batch29[28]'(by decide), batch32[39]'(by decide),
  batch34[12]'(by decide), batch35[28]'(by decide), batch37[16]'(by decide), batch39[15]'(by decide), batch39[63]'(by decide), batch42[19]'(by decide),
  batch42[59]'(by decide), batch43[7]'(by decide), batch43[13]'(by decide), batch51[48]'(by decide), batch53[49]'(by decide), batch53[55]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys535.contains
  exactCore := true

private def localIndex535 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4436299629095, 3, [0, 7, 8, 9], 17⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4434152677927, 3, [2, 3, 4, 5], 29⟩,
  ⟨4433095189031, 3, [0, 4, 8, 9], 24⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4433111966247, 3, [4, 5, 6, 8], 27⟩, ⟨4434219262503, 3, [0, 3, 4, 9], 19⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435226149415, 3, [0, 4, 7, 9], 29⟩,
  ⟨4437373379111, 3, [0, 7], 25⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4707956318759, 2, [3, 4, 7, 8, 9], 19⟩, ⟨22025264456231, 2, [4, 5, 6, 7, 9], 14⟩, ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩,
  ⟨4433162297895, 3, [0, 4, 6, 8], 27⟩, ⟨4436366737959, 3, [1, 3, 4, 9], 22⟩, ⟨4439587963431, 3, [0, 3, 6, 7], 31⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4443815830055, 3, [0, 4, 6, 7], 25⟩, ⟨4451332284967, 3, [1, 4, 5, 7], 25⟩,
  ⟨4450325389863, 3, [0, 4, 7, 9], 21⟩, ⟨4452405764647, 3, [0, 4, 7, 9], 25⟩, ⟨4452472865319, 3, [1, 6, 7, 8], 24⟩, ⟨4437373379111, 3, [0, 6, 7], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound535 : checkSeedIndex localPlan535 localIndex535 = true :=
  index_of_summary_map localPlan535 (by decide +kernel)

private def localTags535 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 393665782846570047790710141281548930790709542096990634023, 393755641722787520517974957220574781371741268666233196546, 3735513418747962489247067524650287017813114923071767622,
  392516427267417363590192501319065834382907765517512671272, 104790390840984368029127069152014276641805245933720702977, 3543948553069548463693361384438344726441517112510121031, 392420662282023327429592888701830884251828849836196036646,
  392516427267549785828915718301221881917407190830054903830, 393180944202815907035955884236679005734549584147523047425, 392420653513012120855811569884364843223762561963792404509, 392893596904309436540360579951673588409016254069401325594,
  3448164658739854683923032818407905309431575196239466497, 2490341791983227038828910751725079525920663975606947846, 4214425582865943753947872057650424778259874019039772703, 393474247211416019341703113755147728656813212509938843695,
  392995336508598978909713753691347218512506652913421058080, 4112
]

private theorem localCoverage535 :
    indexedCliqueCoverage localPlan535 localIndex535 4434152153639 35184088736295 localTags535 = true := by decide +kernel

theorem localCovered535 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152153639 x) (upper : packedSubset x 35184088736295)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan535 localIndex535 localIndexSound535
    localCoverage535 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows535 kept (equal rfl ▸ correct) noClique absent

private def localKeys536 : List Nat := []

private def localRows536 : List SemanticReceipt := []

private theorem alignedRows536 :
    localRows536.map SemanticReceipt.core = localKeys536.map (fun c => c % 2^36) := by rfl

private def localPlan536 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group6_sharedEarTable
  accepted := localKeys536.contains
  exactCore := true

private def localIndex536 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound536 : checkSeedIndex localPlan536 localIndex536 = true :=
  index_of_summary_map localPlan536 (by decide +kernel)

private def localTags536 : Array Nat :=
  #[
  45
]

private theorem localCoverage536 :
    indexedCliqueCoverage localPlan536 localIndex536 4434152145431 35184088736279 localTags536 = true := by decide +kernel

theorem localCovered536 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145431 x) (upper : packedSubset x 35184088736279)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan536 localIndex536 localIndexSound536
    localCoverage536 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows536 kept (equal rfl ▸ correct) noClique absent

private def localKeys537 : List Nat := [4434152145463, 4434152669751, 4434168922679, 4434185699895, 4434219254327, 4434236031543, 4434252808759, 4434269585975, 4438447112759, 4438463889975, 4438514221623, 4438530998839, 4442742080055, 4442775634487, 4442809188919, 4442842743351, 4451332014647, 4451332538935]

private def localRows537 : List SemanticReceipt := [(ofCompact SevenBitmap.row425 SevenBitmap.bank425 SevenBitmap.checked425), (ofCompact SevenBitmap.row536 SevenBitmap.bank536 SevenBitmap.checked536), (ofCompact SevenBitmap.row674 SevenBitmap.bank674 SevenBitmap.checked674), (ofCompact SevenBitmap.row716 SevenBitmap.bank716 SevenBitmap.checked716), (ofCompact SevenBitmap.row724 SevenBitmap.bank724 SevenBitmap.checked724), (ofCompact SevenBitmap.row777 SevenBitmap.bank777 SevenBitmap.checked777), (ofCompact SevenBitmap.row801 SevenBitmap.bank801 SevenBitmap.checked801), (ofCompact SevenBitmap.row803 SevenBitmap.bank803 SevenBitmap.checked803), (ofCompact SevenBitmap.row899 SevenBitmap.bank899 SevenBitmap.checked899), (ofCompact SevenBitmap.row932 SevenBitmap.bank932 SevenBitmap.checked932), (ofCompact SevenBitmap.row958 SevenBitmap.bank958 SevenBitmap.checked958), (ofCompact SevenBitmap.row986 SevenBitmap.bank986 SevenBitmap.checked986), (ofCompact SevenBitmap.row1075 SevenBitmap.bank1075 SevenBitmap.checked1075), (ofCompact SevenBitmap.row1102 SevenBitmap.bank1102 SevenBitmap.checked1102), (ofCompact SevenBitmap.row1106 SevenBitmap.bank1106 SevenBitmap.checked1106), (ofCompact SevenBitmap.row1118 SevenBitmap.bank1118 SevenBitmap.checked1118), (ofCompact SevenBitmap.row1184 SevenBitmap.bank1184 SevenBitmap.checked1184), (ofCompact SevenBitmap.row1214 SevenBitmap.bank1214 SevenBitmap.checked1214)]

private theorem alignedRows537 :
    localRows537.map SemanticReceipt.core = localKeys537.map (fun c => c % 2^36) := by rfl

private def localPlan537 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch1[14]'(by decide), batch1[36]'(by decide), batch1[39]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch6[32]'(by decide),
  batch7[17]'(by decide), batch7[38]'(by decide), batch7[46]'(by decide), batch8[9]'(by decide), batch8[33]'(by decide), batch11[56]'(by decide),
  batch12[58]'(by decide), batch13[30]'(by decide), batch13[41]'(by decide), batch13[44]'(by decide), batch13[48]'(by decide), batch13[50]'(by decide),
  batch15[6]'(by decide), batch15[11]'(by decide), batch15[53]'(by decide), batch15[54]'(by decide), batch15[55]'(by decide), batch15[57]'(by decide),
  batch16[54]'(by decide), batch17[25]'(by decide), batch17[32]'(by decide), batch17[37]'(by decide), batch18[23]'(by decide), batch18[24]'(by decide),
  batch51[17]'(by decide), batch51[24]'(by decide), batch51[36]'(by decide), batch53[40]'(by decide), batch53[51]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys537.contains
  exactCore := true

private def localIndex537 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433632576055, 3, [5, 7, 8, 9], 28⟩,
  ⟨4433649353271, 3, [5, 7, 8, 9], 21⟩, ⟨4433665606199, 3, [4, 5, 8, 9], 15⟩, ⟨4433666130455, 3, [5, 6, 7, 8], 31⟩, ⟨4433682907703, 3, [5, 7, 8, 9], 21⟩, ⟨4433699684887, 3, [5, 6, 7, 8], 31⟩, ⟨4435813089815, 3, [0, 6, 7, 8], 31⟩,
  ⟨4437910766135, 3, [3, 5, 7, 9], 31⟩, ⟨4437943796279, 3, [2, 5, 8, 9], 31⟩, ⟨4437944320535, 3, [3, 5, 6, 7], 27⟩, ⟨4437960573463, 3, [2, 5, 6, 8], 31⟩, ⟨4437977874967, 3, [5, 6, 7, 8], 27⟩, ⟨4438010905111, 3, [3, 4, 5, 6], 27⟩,
  ⟨4442255540759, 3, [4, 6, 7, 8], 31⟩, ⟨4442289095191, 3, [4, 6, 7, 8], 31⟩, ⟨4446516953623, 3, [4, 7], 25⟩, ⟨4446533730839, 3, [0, 3, 6, 7], 35⟩, ⟨4446567285271, 3, [0, 6, 7, 8], 26⟩, ⟨4447037047335, 3, [1, 7, 8, 9], 22⟩,
  ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4455090111031, 3, [2, 7, 8, 9], 27⟩, ⟨4455090635287, 3, [0, 3, 5, 7], 35⟩, ⟨4459385078327, 3, [0, 7, 8, 9], 27⟩, ⟨4707989864999, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩,
  ⟨4435796836887, 3, [0, 5, 7, 8], 37⟩, ⟨4436300153383, 3, [0, 3, 4, 5], 30⟩, ⟨4435326550567, 3, [0, 5, 6, 8], 30⟩, ⟨4463680045623, 3, [2, 5, 6, 7], 28⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound537 : checkSeedIndex localPlan537 localIndex537 = true :=
  index_of_summary_map localPlan537 (by decide +kernel)

private def localTags537 : Array Nat :=
  #[
  3735513418747962489246745536482261419576510792636825619, 393091094095698487566438016513981770462944754835460259880, 102683202164785584194369750971258437932914381361055535104, 3831295851576018959288342651302369476652723332050388017,
  392324856555754701342147215507127618745814679645988782121, 4118641688536249953008549040915959535464172828040953892, 395288121277499400188599632478811041102524923113653600300, 3448164658739854662753738172243260563424767191367684096,
  393182455418569262333862088526576247191022987912122073125, 3927078284404075429324747538668299281269840124556939266, 395198274003021249180614319417012549164866220300608208939, 393276736866266930249737973774590309751860412690284544033,
  2969248116563270585582832131970920397419762940478817328, 4501769958324537076477600872235381652551101162167795744, 3543948553070933434028223720157529606767584717134893066, 396156096801982577644152205146414716693825273762377302054,
  30464374737461607740116260295970852607064256253482504193, 4214425582865943753947872057650424778259874019039772703, 3448164749505270549461065560248852514425932891713830959, 393182455418569262333862088526576247191022987912122073125,
  3160818821779622307883597478866662725083576113253453864, 102683202164785584194369750971258437932914381361055531042, 392899530691654131749490339128022641678534817005900989489, 393276736866266930249737973774590309751860412690284544033,
  3065036395375574613055470873110215512977085639840302128, 393276736866266930249737973774590309751860412690284544033, 3448164658741246098490217724676147786651438927211201584, 393182455418569262333862088526576247191022987912122073125,
  3256601254607680139049167561775041028597211201924173864, 102774549030642148297225843082336398941091671812983816228, 3160818821781013063164080990276525125291808977299443721, 102683202164785584194369750971258437932914381361055531042,
  2394559450366613248308608659186790464458421699953099825, 4118641688536249953008549040915959535464155373025296410, 3543948643656560770747173663513256039984735005470294060, 396156096801982577644152205146414716693825273762377302054,
  392612193624351828600114096746356997215644927094436663297, 394432032079085470128965972480995442117191853209951404063, 392995311663026537668546684492023455725705370557528805413, 393372501760830026808597563397658060027823001602675183620,
  393857394480234976393368759699582270275034300747878895616, 4110
]

private theorem localCoverage537 :
    indexedCliqueCoverage localPlan537 localIndex537 4434152145463 35184088465975 localTags537 = true := by decide +kernel

theorem localCovered537 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145463 x) (upper : packedSubset x 35184088465975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan537 localIndex537 localIndexSound537
    localCoverage537 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows537 kept (equal rfl ▸ correct) noClique absent

private def localKeys538 : List Nat := [4434152407607, 4451332276791]

private def localRows538 : List SemanticReceipt := [(ofCompact SevenBitmap.row523 SevenBitmap.bank523 SevenBitmap.checked523), (ofCompact SevenBitmap.row1208 SevenBitmap.bank1208 SevenBitmap.checked1208)]

private theorem alignedRows538 :
    localRows538.map SemanticReceipt.core = localKeys538.map (fun c => c % 2^36) := by rfl

private def localPlan538 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[62]'(by decide), batch1[26]'(by decide), batch1[36]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch6[40]'(by decide), batch10[11]'(by decide),
  batch10[28]'(by decide), batch12[63]'(by decide), batch13[40]'(by decide), batch29[49]'(by decide), batch34[42]'(by decide), batch37[53]'(by decide),
  batch51[6]'(by decide), batch53[51]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys538.contains
  exactCore := true

private def localIndex538 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910503959, 3, [2, 7, 8, 9], 27⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433632838167, 3, [0, 4, 5], 30⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩,
  ⟨4434185962023, 3, [1, 5, 8, 9], 27⟩, ⟨4437911028247, 3, [3, 4, 5, 7], 43⟩, ⟨4437944058391, 3, [2, 5, 7, 8], 43⟩, ⟨4434152931895, 3, [4, 5, 7, 9], 23⟩, ⟨4435796574775, 3, [0, 4, 5], 28⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩,
  ⟨4435763544599, 3, [0, 4, 5, 7], 41⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound538 : checkSeedIndex localPlan538 localIndex538 = true :=
  index_of_summary_map localPlan538 (by decide +kernel)

private def localTags538 : Array Nat :=
  #[
  3735513418747962489246745536482261419576510792636825619, 392995313124394369172508252903845203749774361579380867112, 102683200703283946863466832767573605216631361705122992128, 392324850619183442838620723470012237705577503105424557105,
  3448164658739854662753715037576215376929592489671917604, 2969248110027757084610330301182752571852372174406946828, 394048921346826215262575407206987569549540599218659459104, 393570004798314827092298031859179635529684560660034883587,
  17635404353552
]

private theorem localCoverage538 :
    indexedCliqueCoverage localPlan538 localIndex538 4434152407607 35184088728119 localTags538 = true := by decide +kernel

theorem localCovered538 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152407607 x) (upper : packedSubset x 35184088728119)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan538 localIndex538 localIndexSound538
    localCoverage538 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows538 kept (equal rfl ▸ correct) noClique absent

private def localKeys539 : List Nat := [4434152153655, 4434152415799, 4442742088247, 4451332022839]

private def localRows539 : List SemanticReceipt := [(ofCompact SevenBitmap.row457 SevenBitmap.bank457 SevenBitmap.checked457), (ofCompact SevenBitmap.row529 SevenBitmap.bank529 SevenBitmap.checked529), (ofCompact SevenBitmap.row1091 SevenBitmap.bank1091 SevenBitmap.checked1091), (ofCompact SevenBitmap.row1194 SevenBitmap.bank1194 SevenBitmap.checked1194)]

private theorem alignedRows539 :
    localRows539.map SemanticReceipt.core = localKeys539.map (fun c => c % 2^36) := by rfl

private def localPlan539 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[62]'(by decide), batch1[23]'(by decide),
  batch1[47]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch10[11]'(by decide), batch10[40]'(by decide),
  batch16[54]'(by decide), batch18[18]'(by decide), batch25[50]'(by decide), batch29[28]'(by decide), batch32[39]'(by decide), batch37[53]'(by decide),
  batch42[19]'(by decide), batch43[35]'(by decide), batch50[46]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys539.contains
  exactCore := true

private def localIndex539 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910250007, 3, [0, 7], 25⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4434219262503, 3, [0, 3, 4, 9], 19⟩,
  ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4707956318759, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4433649099287, 2, [0, 4, 5, 6, 8], 28⟩, ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩,
  ⟨4451332284967, 3, [1, 4, 5, 7], 25⟩, ⟨4459385086519, 3, [0, 4, 6, 7], 27⟩, ⟨4434236039719, 3, [1, 4, 6, 8], 31⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound539 : checkSeedIndex localPlan539 localIndex539 = true :=
  index_of_summary_map localPlan539 (by decide +kernel)

private def localTags539 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628758204071256858885343967677248171830370900639783, 393180955894962812196090577085393415427884241495414280199, 3735513418747962489247067445428168892844525558913106992,
  392995313124840384076478865366675918115227328809500475432, 3735513418747962489246745536482261419658718992391147520, 3831295851576018959288342651316876438915835138036600843, 2490341883148775154932883868497655010559109848826908683,
  392324849157681805528845259836830407620698379670920364063, 3065036388862362857052744228581841364178200961976963078, 393180955894962812196090577085393415427884241495148068897, 392702447196218258766541569572172546574405491955866862640,
  17656879648782
]

private theorem localCoverage539 :
    indexedCliqueCoverage localPlan539 localIndex539 4434152153655 35184088736311 localTags539 = true := by decide +kernel

theorem localCovered539 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152153655 x) (upper : packedSubset x 35184088736311)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan539 localIndex539 localIndexSound539
    localCoverage539 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows539 kept (equal rfl ▸ correct) noClique absent

private def localKeys540 : List Nat := [4434152145423, 4434185699855, 4434219254287, 4434252808719, 4436299629071, 4438447112719, 4438480667151, 4438514221583, 4442742080015, 4442775634447, 4442809188879, 4442842743311, 4451332014607, 4451399123471, 4453479498255, 4455626981903, 4459921949199, 4502871622159, 5533663773199, 5533697327631, 5537958740495, 22026338189839, 22030633157135, 22034928124431, 22043518059023, 22047813026319, 22052107993615]

private def localRows540 : List SemanticReceipt := [(ofOriginal (liftPart26_3[0]'(by decide))), (ofOriginal (liftPart38_1[0]'(by decide))), (ofCompact SevenBitmap.row721 SevenBitmap.bank721 SevenBitmap.checked721), (ofCompact SevenBitmap.row798 SevenBitmap.bank798 SevenBitmap.checked798), (ofCompact SevenBitmap.row808 SevenBitmap.bank808 SevenBitmap.checked808), (ofOriginal (liftPart45_0[5]'(by decide))), (ofCompact SevenBitmap.row954 SevenBitmap.bank954 SevenBitmap.checked954), (ofCompact SevenBitmap.row955 SevenBitmap.bank955 SevenBitmap.checked955), (ofOriginal (liftPart51_3[1]'(by decide))), (ofOriginal (liftPart52_3[5]'(by decide))), (ofCompact SevenBitmap.row1103 SevenBitmap.bank1103 SevenBitmap.checked1103), (ofCompact SevenBitmap.row1115 SevenBitmap.bank1115 SevenBitmap.checked1115), (ofOriginal (liftPart56_2[1]'(by decide))), (ofCompact SevenBitmap.row1222 SevenBitmap.bank1222 SevenBitmap.checked1222), (ofCompact SevenBitmap.row1226 SevenBitmap.bank1226 SevenBitmap.checked1226), (ofCompact SevenBitmap.row1231 SevenBitmap.bank1231 SevenBitmap.checked1231), (ofCompact SevenBitmap.row1238 SevenBitmap.bank1238 SevenBitmap.checked1238), (ofOriginal (liftPart26_3[0]'(by decide))), (ofOriginal (liftPart26_3[0]'(by decide))), (ofOriginal (liftPart38_1[0]'(by decide))), (ofOriginal (liftPart45_0[5]'(by decide))), (ofOriginal (liftPart26_3[0]'(by decide))), (ofOriginal (liftPart45_0[5]'(by decide))), (ofOriginal (liftPart51_3[1]'(by decide))), (ofOriginal (liftPart56_2[1]'(by decide))), (ofCompact SevenBitmap.row1231 SevenBitmap.bank1231 SevenBitmap.checked1231), (ofCompact SevenBitmap.row1238 SevenBitmap.bank1238 SevenBitmap.checked1238)]

private theorem alignedRows540 :
    localRows540.map SemanticReceipt.core = localKeys540.map (fun c => c % 2^36) := by rfl

private def localPlan540 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch12[28]'(by decide), batch12[30]'(by decide), batch14[13]'(by decide),
  batch15[38]'(by decide), batch15[56]'(by decide), batch16[52]'(by decide), batch17[55]'(by decide), batch17[62]'(by decide), batch17[63]'(by decide),
  batch18[0]'(by decide), batch18[1]'(by decide), batch18[3]'(by decide), batch18[14]'(by decide), batch18[40]'(by decide), batch18[44]'(by decide),
  batch18[45]'(by decide), batch18[46]'(by decide), batch19[11]'(by decide), batch19[13]'(by decide), batch19[19]'(by decide), batch19[21]'(by decide),
  batch35[38]'(by decide), batch37[1]'(by decide), batch37[13]'(by decide), batch37[15]'(by decide), batch40[6]'(by decide), batch40[25]'(by decide),
  batch40[27]'(by decide), batch40[29]'(by decide), batch43[12]'(by decide), batch43[27]'(by decide), batch43[56]'(by decide), batch43[57]'(by decide),
  batch43[63]'(by decide), batch44[14]'(by decide), batch53[53]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys540.contains
  exactCore := true

private def localIndex540 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4436333183503, 3, [2, 5, 6], 24⟩, ⟨4435829867023, 3, [1, 3, 4, 9], 21⟩, ⟨4440057725455, 3, [1, 3, 4, 9], 26⟩,
  ⟨4444889563663, 3, [2, 4, 7], 19⟩, ⟨4446500176399, 3, [1, 3, 7], 19⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4504482234887, 3, [1, 3, 4, 7], 21⟩,
  ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4519514620431, 2, [1, 3, 7, 8, 9], 20⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨5535274385935, 3, [1, 7, 9], 21⟩, ⟨5541716836879, 2, [5, 7, 8, 9], 17⟩,
  ⟨5550306771471, 2, [1, 5, 7, 8, 9], 17⟩, ⟨5601846379023, 2, [3, 5, 7, 8, 9], 17⟩, ⟨22025834873359, 2, [5, 7, 8, 9], 14⟩, ⟨22027948802575, 3, [1, 4, 9], 21⟩, ⟨22094520795663, 3, [1, 4, 9], 14⟩, ⟨23125312946703, 2, [5, 7, 8, 9], 14⟩,
  ⟨4435863421455, 3, [1, 6, 7, 8], 26⟩, ⟨4438010905103, 3, [3, 4, 5, 6], 27⟩, ⟨4440091279887, 3, [1, 5, 6], 26⟩, ⟨4440124834319, 3, [1, 3, 6, 7], 31⟩, ⟨4444419801615, 3, [1, 4, 6, 7], 30⟩, ⟨4446533730831, 3, [1, 3, 6, 7], 35⟩,
  ⟨4446567285263, 3, [1, 6, 7, 8], 26⟩, ⟨4448647660047, 3, [1, 6, 7], 26⟩, ⟨4453009736207, 3, [2, 6, 7, 8], 24⟩, ⟨4455157219855, 3, [1, 6, 7, 8], 28⟩, ⟨4461532561935, 3, [1, 4, 7], 21⟩, ⟨4463680045583, 3, [1, 5, 6, 7], 23⟩,
  ⟨4504482234895, 3, [1, 4, 7], 25⟩, ⟨5537455424015, 3, [3, 6, 7, 9], 27⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound540 : checkSeedIndex localPlan540 localIndex540 = true :=
  index_of_summary_map localPlan540 (by decide +kernel)

private def localTags540 : Array Nat :=
  #[
  3927078284404075429324747538668223777602414632341471257, 105652431274734529159176984985551303987263137124000202795, 4501769958324537076477600872235381653693907018331587664, 3831295851576018959288665664522148947501296087905275926,
  3549882340326422940187441555292149212196739523747184681, 4501769958324537076477600872235381652551101162435055630, 3735513418747962510405677143950337942633934139362836527, 392324846325265545859678742021694911274995375694450065448,
  4501769958324537076477600872235381652551101162167799821, 392420628691301845885558630567582936435009290174221713455, 4501774342851750494954812324396248732581531631598964736, 392989380798683732512267213292336189222433381855270011983,
  3831295851576018959288342646390428756426187042082263041, 393378435548086901285081581992935053218204822734417625129, 105743804447864491188495008764188241862470332330214228004, 392324846325353362184287396405500736417305537732281503760,
  3454118907129773590010096918290758333319614143547052045, 3831295851576018959288342646390428755272139719173738501, 393282654576782783215826140946982411481272829560476074025, 105743804380694646650520771861882658425253467474201215012,
  3927078284404075429324747538668298912334958620301201426, 50578353865642459504524662091541266850894225138992807979, 105838041982608651253900509494710443499370656085722660897, 3256601254609073616646002931600702103062539051551687759,
  3448164658739854662753715037605299804912510296018649124, 3928633345875576072810526471399770656835033735763460133, 3262551118605572707404076422960190834432770006881927211, 105743804447842190443296478141046706144197683968708247588,
  3735513418747962489246745541405082510228257729339854865, 392324846325265552665326080445383299702499450441693724712, 3543948553069548463693038371249996753911057165427675145, 392512036849707069877659184941184739157305054760287010854,
  4118641688536249953008549040915959536610057496882581505, 394719380838536057964314348026518801247379694529031372844, 4120
]

private theorem localCoverage540 :
    indexedCliqueCoverage localPlan540 localIndex540 4434152145423 35184071164431 localTags540 = true := by decide +kernel

theorem localCovered540 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145423 x) (upper : packedSubset x 35184071164431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan540 localIndex540 localIndexSound540
    localCoverage540 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows540 kept (equal rfl ▸ correct) noClique absent

private def localKeys541 : List Nat := [4434168922639, 4434202477071, 4434236031503, 4438463889935, 4438530998799, 5533680550415]

private def localRows541 : List SemanticReceipt := [(ofOriginal (liftPart36_1[5]'(by decide))), (ofCompact SevenBitmap.row720 SevenBitmap.bank720 SevenBitmap.checked720), (ofCompact SevenBitmap.row753 SevenBitmap.bank753 SevenBitmap.checked753), (ofCompact SevenBitmap.row929 SevenBitmap.bank929 SevenBitmap.checked929), (ofCompact SevenBitmap.row983 SevenBitmap.bank983 SevenBitmap.checked983), (ofOriginal (liftPart36_1[5]'(by decide)))]

private theorem alignedRows541 :
    localRows541.map SemanticReceipt.core = localKeys541.map (fun c => c % 2^36) := by rfl

private def localPlan541 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch12[26]'(by decide), batch15[25]'(by decide), batch16[51]'(by decide),
  batch17[55]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch18[1]'(by decide), batch19[9]'(by decide), batch34[25]'(by decide),
  batch35[26]'(by decide), batch35[36]'(by decide), batch36[60]'(by decide), batch37[11]'(by decide), batch39[44]'(by decide), batch39[53]'(by decide),
  batch40[4]'(by decide), batch40[23]'(by decide), batch43[63]'(by decide), batch44[11]'(by decide), batch44[13]'(by decide), batch53[53]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys541.contains
  exactCore := true

private def localIndex541 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4435779535375, 3, [1, 4, 8, 9], 25⟩, ⟨4442221986319, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨22025818096143, 2, [2, 4, 7, 8, 9], 14⟩, ⟨4433732715023, 3, [4, 5, 6, 8], 15⟩,
  ⟨4435813089807, 3, [1, 6, 7, 8], 31⟩, ⟨4435846644239, 3, [1, 6, 7, 8], 26⟩, ⟨4437960573455, 3, [2, 5, 6, 8], 31⟩, ⟨4440074502671, 3, [1, 5], 25⟩, ⟨4442255540751, 3, [4, 6, 7, 8], 31⟩, ⟨4442289095183, 3, [4, 6, 7, 8], 31⟩,
  ⟨4444369469967, 3, [1, 4, 7], 25⟩, ⟨4446516953615, 3, [4, 7], 25⟩, ⟨4504482234895, 3, [1, 4, 7], 25⟩, ⟨5533177233935, 3, [6, 8, 9], 19⟩, ⟨5537438646799, 3, [6, 7, 9], 15⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound541 : checkSeedIndex localPlan541 localIndex541 = true :=
  index_of_summary_map localPlan541 (by decide +kernel)

private def localTags541 : Array Nat :=
  #[
  3927078284404075429324747538668223777602414632341471257, 105652412275213243857439048337648478676726388527345696811, 3166765762796544001091153284323410000542051642225329232, 105652412275213243857439048336362161976175688410286260258,
  393091092634174547108520962899273850480140869653297169488, 2975218435405388271079577712378647400951582301030125573, 4501769958324537076477600872235381652551101162167795744, 3256601345618406264655302438144060071814333287229231114,
  105743804447619182991311171909631348961471200353648443428, 3160818821779622329088936185309725295697970302155162706, 105652412275213243857439048336362161976175688410286260258, 3065036479895394832150052892992769183329128611283534928,
  393282670562914493715585880735011137860920215776409026593, 6003940383617377535555163692159339143050153920824399
]

private theorem localCoverage541 :
    indexedCliqueCoverage localPlan541 localIndex541 4434168922639 35184087941647 localTags541 = true := by decide +kernel

theorem localCovered541 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434168922639 x) (upper : packedSubset x 35184087941647)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan541 localIndex541 localIndexSound541
    localCoverage541 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows541 kept (equal rfl ▸ correct) noClique absent

private def localKeys542 : List Nat := [4434152669711, 4434169446927, 4434186224143, 4438447637007, 4438464414223, 4451332538895, 5533664297487, 5533681074703, 5533697851919, 5537959264783, 5537976041999]

private def localRows542 : List SemanticReceipt := [(ofCompact SevenBitmap.row533 SevenBitmap.bank533 SevenBitmap.checked533), (ofCompact SevenBitmap.row696 SevenBitmap.bank696 SevenBitmap.checked696), (ofCompact SevenBitmap.row718 SevenBitmap.bank718 SevenBitmap.checked718), (ofCompact SevenBitmap.row928 SevenBitmap.bank928 SevenBitmap.checked928), (ofCompact SevenBitmap.row953 SevenBitmap.bank953 SevenBitmap.checked953), (ofCompact SevenBitmap.row1211 SevenBitmap.bank1211 SevenBitmap.checked1211), (ofCompact SevenBitmap.row533 SevenBitmap.bank533 SevenBitmap.checked533), (ofCompact SevenBitmap.row696 SevenBitmap.bank696 SevenBitmap.checked696), (ofCompact SevenBitmap.row718 SevenBitmap.bank718 SevenBitmap.checked718), (ofCompact SevenBitmap.row928 SevenBitmap.bank928 SevenBitmap.checked928), (ofCompact SevenBitmap.row953 SevenBitmap.bank953 SevenBitmap.checked953)]

private theorem alignedRows542 :
    localRows542.map SemanticReceipt.core = localKeys542.map (fun c => c % 2^36) := by rfl

private def localPlan542 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch10[47]'(by decide), batch12[21]'(by decide), batch14[41]'(by decide),
  batch16[51]'(by decide), batch16[52]'(by decide), batch17[53]'(by decide), batch18[45]'(by decide), batch19[5]'(by decide), batch19[9]'(by decide),
  batch19[11]'(by decide), batch19[21]'(by decide), batch33[33]'(by decide), batch34[15]'(by decide), batch36[56]'(by decide), batch36[63]'(by decide),
  batch42[62]'(by decide), batch43[23]'(by decide), batch53[53]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys542.contains
  exactCore := true

private def localIndex542 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4434219778575, 3, [3, 4, 5, 6], 21⟩, ⟨4435763282447, 3, [1, 3, 4, 5], 26⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩,
  ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨5550306771471, 2, [1, 5, 7, 8, 9], 17⟩, ⟨22025801843215, 3, [1, 7, 8, 9], 15⟩, ⟨22025818096143, 2, [2, 4, 7, 8, 9], 14⟩,
  ⟨22025834873359, 2, [5, 7, 8, 9], 14⟩, ⟨23125312946703, 2, [5, 7, 8, 9], 14⟩, ⟨4433666130447, 3, [5, 6, 7, 8], 31⟩, ⟨4433699684879, 3, [5, 6, 7, 8], 31⟩, ⟨4437944320527, 3, [3, 5, 6, 7], 27⟩, ⟨4437977874959, 3, [5, 6, 7, 8], 27⟩,
  ⟨4450862776847, 2, [3, 5, 6, 7], 23⟩, ⟨4455090635279, 3, [1, 3, 5, 7], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound542 : checkSeedIndex localPlan542 localIndex542 = true :=
  index_of_summary_map localPlan542 (by decide +kernel)

private def localTags542 : Array Nat :=
  #[
  3831295851576018959288342646390428755272122105245270040, 393276736866266930249738058074641597042543284297518481449, 3927078284404075429324747543588626813699340103306970191, 392803761412252990524867195550849720871917871706510458923,
  393276736866266930249737973774590309751860412690284544033, 392324846325264374948049212935440116798600964972194301007, 394048914039272045550085061397274543653876442994459217928, 3735513418747962489246745536482261419576528294896537605,
  4501769958324537082002289033399263845224752845490290728, 27590911984001115928063865891052430937220622488378019852, 3927078284404075429324747538668223777602414632341471257, 105652413736714881188341966541333311393009408183278239787,
  3639730985919905678928296186809048154558030361630212768, 4214425582866305819911202173061966352960929835614994471, 393761565279399127165165130420195446049355827309097713711, 4110
]

private theorem localCoverage542 :
    indexedCliqueCoverage localPlan542 localIndex542 4434152669711 35184088465935 localTags542 = true := by decide +kernel

theorem localCovered542 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152669711 x) (upper : packedSubset x 35184088465935)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan542 localIndex542 localIndexSound542
    localCoverage542 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows542 kept (equal rfl ▸ correct) noClique absent

private def localKeys543 : List Nat := [4434152407567, 4434152931855, 4434185961999, 4434186486287, 4451332276751, 5533664035343, 5533664559631, 5533697589775, 5533698114063]

private def localRows543 : List SemanticReceipt := [(ofOriginal (liftPart30_0[0]'(by decide))), (ofCompact SevenBitmap.row549 SevenBitmap.bank549 SevenBitmap.checked549), (ofCompact SevenBitmap.row717 SevenBitmap.bank717 SevenBitmap.checked717), (ofCompact SevenBitmap.row719 SevenBitmap.bank719 SevenBitmap.checked719), (ofCompact SevenBitmap.row1205 SevenBitmap.bank1205 SevenBitmap.checked1205), (ofOriginal (liftPart30_0[0]'(by decide))), (ofCompact SevenBitmap.row549 SevenBitmap.bank549 SevenBitmap.checked549), (ofCompact SevenBitmap.row717 SevenBitmap.bank717 SevenBitmap.checked717), (ofCompact SevenBitmap.row719 SevenBitmap.bank719 SevenBitmap.checked719)]

private theorem alignedRows543 :
    localRows543.map SemanticReceipt.core = localKeys543.map (fun c => c % 2^36) := by rfl

private def localPlan543 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch8[7]'(by decide), batch10[10]'(by decide), batch12[19]'(by decide),
  batch12[21]'(by decide), batch13[57]'(by decide), batch14[40]'(by decide), batch14[41]'(by decide), batch16[52]'(by decide), batch17[53]'(by decide),
  batch17[55]'(by decide), batch17[60]'(by decide), batch18[0]'(by decide), batch18[14]'(by decide), batch18[45]'(by decide), batch19[3]'(by decide),
  batch19[11]'(by decide), batch19[21]'(by decide), batch35[24]'(by decide), batch36[31]'(by decide), batch36[54]'(by decide), batch37[7]'(by decide),
  batch39[16]'(by decide), batch42[27]'(by decide), batch43[8]'(by decide), batch43[63]'(by decide), batch44[1]'(by decide), batch53[53]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys543.contains
  exactCore := true

private def localIndex543 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4435763020303, 3, [1, 4, 7, 9], 29⟩,
  ⟨4435763282447, 3, [1, 3, 4, 5], 26⟩, ⟨4437910503951, 3, [2, 7, 8, 9], 27⟩, ⟨4442205471247, 3, [1, 4, 7], 23⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502335013391, 3, [5, 7, 8, 9], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨5550306771471, 2, [1, 5, 7, 8, 9], 17⟩, ⟨22025801581071, 3, [1, 7, 8, 9], 15⟩,
  ⟨22025834873359, 2, [5, 7, 8, 9], 14⟩, ⟨23125312946703, 2, [5, 7, 8, 9], 14⟩, ⟨4436333445647, 3, [2, 4, 5], 28⟩, ⟨4437911028239, 3, [3, 4, 5, 7], 43⟩, ⟨4437944058383, 3, [2, 5, 7, 8], 43⟩, ⟨4440057987599, 3, [1, 4, 7], 25⟩,
  ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4451332801039, 3, [4, 5, 7, 9], 21⟩, ⟨4452942889487, 3, [1, 4, 5, 7], 30⟩, ⟨4504482234895, 3, [1, 4, 7], 25⟩, ⟨4519514882575, 3, [1, 5, 7, 8], 27⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound543 : checkSeedIndex localPlan543 localIndex543 = true :=
  index_of_summary_map localPlan543 (by decide +kernel)

private def localTags543 : Array Nat :=
  #[
  3735513418747962489246745536482261419576510792636825619, 4501769958324537082002289033407726325962055249713233960, 3639730985921293031301712865052834092410506359820193809, 392420628758382487767361466714632210129564993782320463911,
  394623608636195780859345197701145274995740422329106960384, 2969248200882386479784131904229139937737364449681014816, 4501769958324537076477600872235381652551101162167795744, 392420628691301845885532669083290262296866637692575617041,
  2969248110027757084573984223177844629307040148495273984, 4501769958324537076477600872235381652551101162167795744, 392420628681667923959772632183005366830711076018321297425, 2496296040597546534085964452782901210076843930437750784,
  4214425582865943753947872057650424778259874019039772703, 395097488775715629896645448565377063793466781287561953327, 1395178987926778928590321644114514087514113
]

private theorem localCoverage543 :
    indexedCliqueCoverage localPlan543 localIndex543 4434152407567 35184088728079 localTags543 = true := by decide +kernel

theorem localCovered543 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152407567 x) (upper : packedSubset x 35184088728079)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan543 localIndex543 localIndexSound543
    localCoverage543 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows543 kept (equal rfl ▸ correct) noClique absent

private def localKeys544 : List Nat := [4434152153615, 4434152415759, 4442742088207, 4451332022799, 4459921957391]

private def localRows544 : List SemanticReceipt := [(ofCompact SevenBitmap.row454 SevenBitmap.bank454 SevenBitmap.checked454), (ofCompact SevenBitmap.row526 SevenBitmap.bank526 SevenBitmap.checked526), (ofCompact SevenBitmap.row1088 SevenBitmap.bank1088 SevenBitmap.checked1088), (ofCompact SevenBitmap.row1191 SevenBitmap.bank1191 SevenBitmap.checked1191), (ofCompact SevenBitmap.row1242 SevenBitmap.bank1242 SevenBitmap.checked1242)]

private theorem alignedRows544 :
    localRows544.map SemanticReceipt.core = localKeys544.map (fun c => c % 2^36) := by rfl

private def localPlan544 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch7[5]'(by decide), batch8[7]'(by decide), batch9[28]'(by decide),
  batch10[4]'(by decide), batch10[10]'(by decide), batch10[39]'(by decide), batch12[13]'(by decide), batch12[19]'(by decide), batch12[37]'(by decide),
  batch16[51]'(by decide), batch17[52]'(by decide), batch18[40]'(by decide), batch18[44]'(by decide), batch18[45]'(by decide), batch18[60]'(by decide),
  batch32[40]'(by decide), batch34[11]'(by decide), batch35[33]'(by decide), batch37[15]'(by decide), batch39[16]'(by decide), batch39[62]'(by decide),
  batch42[18]'(by decide), batch42[58]'(by decide), batch43[6]'(by decide), batch43[12]'(by decide), batch51[46]'(by decide), batch53[53]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys544.contains
  exactCore := true

private def localIndex544 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4433648837135, 3, [4, 5, 6, 8], 27⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4434152677903, 3, [2, 3, 4, 5], 35⟩,
  ⟨4433632059919, 3, [1, 4, 8, 9], 24⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4434219262479, 3, [2, 3, 4, 9], 19⟩, ⟨4436299637263, 3, [2, 7, 8, 9], 17⟩, ⟨4435763020303, 3, [1, 4, 7, 9], 29⟩, ⟨4437910249999, 3, [1, 7], 25⟩,
  ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4502334759439, 3, [3, 4, 7, 8], 23⟩, ⟨5535274385935, 3, [1, 7, 9], 21⟩, ⟨5541716836879, 2, [5, 7, 8, 9], 17⟩, ⟨5550306771471, 2, [1, 5, 7, 8, 9], 17⟩, ⟨22025801327119, 2, [4, 5, 6, 7, 9], 14⟩,
  ⟨4434185708047, 3, [4, 5, 6, 8], 31⟩, ⟨4433699168783, 3, [1, 4, 6, 8], 27⟩, ⟨4436366737935, 3, [2, 3, 4, 9], 26⟩, ⟨4440124834319, 3, [1, 3, 6, 7], 31⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4444352700943, 3, [1, 4, 6, 7], 25⟩,
  ⟨4451332284943, 3, [2, 4, 5, 7], 27⟩, ⟨4450862260751, 3, [1, 4, 7, 9], 21⟩, ⟨4452942635535, 3, [1, 4, 7, 9], 25⟩, ⟨4453009736207, 3, [2, 6, 7, 8], 24⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound544 : checkSeedIndex localPlan544 localIndex544 = true :=
  index_of_summary_map localPlan544 (by decide +kernel)

private def localTags544 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628691391049190975474797458912438529315818355294247, 393947203665395756625269750598968570019693611056506933248, 3735513418747962489247068475385819097537982405589075023,
  392324846325265545179114008184733476730799243055268954152, 105652422505724705173759475762155990990156826001814065165, 3543948553069548463693361305224688805500061830498681936, 393570035399174385487642584603455619334278122688966230054,
  392324846325397963674684457651783732239502944551152848919, 393085163231511788982308487547496618003900235913592311821, 393570026630163174830483248358411198901943398911648534557, 392893596904309436540360579951673588409014846698812805147,
  3448164658739854683917840442335715077374082656462704653, 2490341791983227038828910830954450984451641742717685766, 4214425582865943753947872057650424778259874019039772703, 393378467701635843447535183320354317868719198950021726255,
  392995337969966812109713047453222504815809889398346022944, 4101
]

private theorem localCoverage544 :
    indexedCliqueCoverage localPlan544 localIndex544 4434152153615 35184088736271 localTags544 = true := by decide +kernel

theorem localCovered544 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152153615 x) (upper : packedSubset x 35184088736271)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan544 localIndex544 localIndexSound544
    localCoverage544 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows544 kept (equal rfl ▸ correct) noClique absent

private def localKeys545 : List Nat := [4434152145455, 4434168922671, 4434185699887, 4434219254319, 4434236031535, 4434252808751, 4434269585967, 4438447112751, 4438463889967, 4438514221615, 4438530998831, 4442742080047, 4442775634479, 4442809188911, 4442842743343, 4451332014639]

private def localRows545 : List SemanticReceipt := [(ofCompact SevenBitmap.row424 SevenBitmap.bank424 SevenBitmap.checked424), (ofCompact SevenBitmap.row673 SevenBitmap.bank673 SevenBitmap.checked673), (ofCompact SevenBitmap.row715 SevenBitmap.bank715 SevenBitmap.checked715), (ofCompact SevenBitmap.row723 SevenBitmap.bank723 SevenBitmap.checked723), (ofCompact SevenBitmap.row776 SevenBitmap.bank776 SevenBitmap.checked776), (ofCompact SevenBitmap.row800 SevenBitmap.bank800 SevenBitmap.checked800), (ofCompact SevenBitmap.row802 SevenBitmap.bank802 SevenBitmap.checked802), (ofCompact SevenBitmap.row898 SevenBitmap.bank898 SevenBitmap.checked898), (ofCompact SevenBitmap.row931 SevenBitmap.bank931 SevenBitmap.checked931), (ofCompact SevenBitmap.row957 SevenBitmap.bank957 SevenBitmap.checked957), (ofCompact SevenBitmap.row985 SevenBitmap.bank985 SevenBitmap.checked985), (ofCompact SevenBitmap.row1074 SevenBitmap.bank1074 SevenBitmap.checked1074), (ofCompact SevenBitmap.row1101 SevenBitmap.bank1101 SevenBitmap.checked1101), (ofCompact SevenBitmap.row1105 SevenBitmap.bank1105 SevenBitmap.checked1105), (ofCompact SevenBitmap.row1117 SevenBitmap.bank1117 SevenBitmap.checked1117), (ofCompact SevenBitmap.row1183 SevenBitmap.bank1183 SevenBitmap.checked1183)]

private theorem alignedRows545 :
    localRows545.map SemanticReceipt.core = localKeys545.map (fun c => c % 2^36) := by rfl

private def localPlan545 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[22]'(by decide), batch10[35]'(by decide),
  batch12[2]'(by decide), batch12[26]'(by decide), batch14[1]'(by decide), batch14[13]'(by decide), batch15[25]'(by decide), batch15[39]'(by decide),
  batch15[57]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide), batch17[36]'(by decide), batch18[23]'(by decide), batch18[24]'(by decide),
  batch18[44]'(by decide), batch18[52]'(by decide), batch35[17]'(by decide), batch35[28]'(by decide), batch35[36]'(by decide), batch36[60]'(by decide),
  batch37[1]'(by decide), batch37[15]'(by decide), batch39[44]'(by decide), batch39[53]'(by decide), batch40[4]'(by decide), batch40[6]'(by decide),
  batch40[23]'(by decide), batch40[25]'(by decide), batch40[27]'(by decide), batch40[29]'(by decide), batch42[50]'(by decide), batch43[43]'(by decide),
  batch52[1]'(by decide), batch53[39]'(by decide), batch53[53]'(by decide), batch55[52]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys545.contains
  exactCore := true

private def localIndex545 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4434202477095, 3, [4, 5, 8, 9], 15⟩,
  ⟨4436299629103, 3, [2, 7, 8, 9], 21⟩, ⟨4435779535375, 3, [1, 4, 8, 9], 25⟩, ⟨4438480667175, 3, [1, 5, 8, 9], 23⟩, ⟨4440057725455, 3, [1, 3, 4, 9], 26⟩, ⟨4442221986319, 3, [4, 7, 8, 9], 31⟩, ⟨4444889563687, 3, [1, 7, 8, 9], 22⟩,
  ⟨4447037047335, 3, [1, 7, 8, 9], 22⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4455626981927, 3, [1, 3, 7, 9], 27⟩, ⟨4707989864999, 2, [0, 3, 5, 8, 9], 19⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩,
  ⟨5541716836879, 2, [5, 7, 8, 9], 17⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨4436333183535, 3, [2, 5, 8], 33⟩, ⟨4436366737959, 3, [1, 3, 4, 9], 22⟩, ⟨4435846644239, 3, [1, 6, 7, 8], 26⟩, ⟨4437960573455, 3, [2, 5, 6, 8], 31⟩,
  ⟨4438010905103, 3, [3, 4, 5, 6], 27⟩, ⟨4440124834319, 3, [1, 3, 6, 7], 31⟩, ⟨4442255540751, 3, [4, 6, 7, 8], 31⟩, ⟨4442289095183, 3, [4, 6, 7, 8], 31⟩, ⟨4444369469967, 3, [1, 4, 7], 25⟩, ⟨4444419801615, 3, [1, 4, 6, 7], 30⟩,
  ⟨4446516953615, 3, [4, 7], 25⟩, ⟨4446533730831, 3, [1, 3, 6, 7], 35⟩, ⟨4446567285263, 3, [1, 6, 7, 8], 26⟩, ⟨4448647660047, 3, [1, 6, 7], 26⟩, ⟨4450862252591, 3, [1, 6, 7, 8], 27⟩, ⟨4459385078319, 3, [1, 7, 8, 9], 27⟩,
  ⟨4439537631783, 3, [0, 5, 6], 33⟩, ⟨4463680045615, 3, [2, 5, 6, 7], 28⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound545 : checkSeedIndex localPlan545 localIndex545 = true :=
  index_of_summary_map localPlan545 (by decide +kernel)

private def localTags545 : Array Nat :=
  #[
  3831295851576018959288342646390428755272122105245270040, 392324846325265541111281726597231629583961360933753389097, 105743804447819889698097947517905170425925035607202267172, 3927078284404075429324747538668298727867799362477428740,
  3454101369022304886462397780793353616474437825952743467, 4214425582865943753947872057650424778259874019306115107, 392324866695702835726628749807250714302005124466608373807, 3454101369132426364373609092285511572147161551442542626,
  3166758455866793835280239710706677460202182971320827941, 3256601254607680160353460896321999861550028283953020962, 105743804447819889698097947517905170425925035607202267172, 3831295851576018959288342651343472806945668134313594884,
  392324846325265553021164568830077850802072621045640790057, 4501769958324537076477600872235381652551101162167799842, 3160818913147171926235241600820437555118244862257729555, 3256601254607680139049468866481918995660372085699772450,
  105743804447819889698097947517905170425925035607202267172, 3831295851576018959288342651319294290553375550819471364, 392324846325265553021164568830077850802072621045640790057, 3160818821781014084063103929388385240568767459104985102,
  105652425428727979835565312169525656422722865313679147042, 3735513418747962489247068554613981611802320093818651728, 392420649219897051044299381125115955898599101657262915624, 3543948553069548463693038366298161445883723556529770496,
  392612193556913356654638491165912251205013545321127936038, 3448164658741242015070661679627017219707259876016197634, 392703595869290755487311321000655368212739307362947825701, 392324855003688354831329154750971783026933464585572847654,
  3831295851576018959288342646390428755272139740649623565, 392324846325265553021164568830077850802072621045640790057, 4214425582865943753947872057650424778259874019307884557, 3071016944617648868058852599229905546026018221130448943,
  3831295851576018959288342646390428755272122105513709590, 392324846325265553021164568830077850803213720601225789481, 3735513418747962489246745536482261420727761031248089101, 392420649219897058190229086464823688629465857724395356200,
  75927958020521710129152
]

private theorem localCoverage545 :
    indexedCliqueCoverage localPlan545 localIndex545 4434152145455 35184087941679 localTags545 = true := by decide +kernel

theorem localCovered545 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145455 x) (upper : packedSubset x 35184087941679)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan545 localIndex545 localIndexSound545
    localCoverage545 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows545 kept (equal rfl ▸ correct) noClique absent

private def localKeys546 : List Nat := [4434152669743, 4451332538927]

private def localRows546 : List SemanticReceipt := [(ofCompact SevenBitmap.row535 SevenBitmap.bank535 SevenBitmap.checked535), (ofCompact SevenBitmap.row1213 SevenBitmap.bank1213 SevenBitmap.checked1213)]

private theorem alignedRows546 :
    localRows546.map SemanticReceipt.core = localKeys546.map (fun c => c % 2^36) := by rfl

private def localPlan546 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[22]'(by decide), batch10[12]'(by decide),
  batch10[29]'(by decide), batch10[47]'(by decide), batch12[21]'(by decide), batch13[59]'(by decide), batch14[41]'(by decide), batch16[51]'(by decide),
  batch16[52]'(by decide), batch18[52]'(by decide), batch33[33]'(by decide), batch34[15]'(by decide), batch35[17]'(by decide), batch36[56]'(by decide),
  batch36[63]'(by decide), batch42[50]'(by decide), batch43[23]'(by decide), batch51[23]'(by decide), batch53[53]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys546.contains
  exactCore := true

private def localIndex546 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4434169446951, 3, [5, 7, 8, 9], 31⟩,
  ⟨4434186224167, 3, [3, 4, 5, 9], 21⟩, ⟨4434219778575, 3, [3, 4, 5, 6], 21⟩, ⟨4435763282447, 3, [1, 3, 4, 5], 26⟩, ⟨4438447637031, 3, [3, 5, 7, 9], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨4433666130447, 3, [5, 6, 7, 8], 31⟩, ⟨4433699684879, 3, [5, 6, 7, 8], 31⟩, ⟨4436333183535, 3, [2, 5, 8], 33⟩, ⟨4437944320527, 3, [3, 5, 6, 7], 27⟩,
  ⟨4437977874959, 3, [5, 6, 7, 8], 27⟩, ⟨4450862252591, 3, [1, 6, 7, 8], 27⟩, ⟨4455090635279, 3, [1, 3, 5, 7], 35⟩, ⟨4436300153359, 3, [2, 3, 4, 5], 30⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound546 : checkSeedIndex localPlan546 localIndex546 = true :=
  index_of_summary_map localPlan546 (by decide +kernel)

private def localTags546 : Array Nat :=
  #[
  3831295851576018959288342646390428755272122105245270040, 392324846325265541111281726597231629473280896491496079401, 105743804447686085226906763779055956116289145438166384676, 394240464290000987481347692889964123656324332755573149700,
  394144683318519847394513895795703120268637849210050842634, 392420634513513136979842090072639587089071119941581803530, 3256601254607680139049144343289611867035648487185977344, 393282670653278494125850968913129774939702481339587821604,
  17652585009173
]

private theorem localCoverage546 :
    indexedCliqueCoverage localPlan546 localIndex546 4434152669743 35184088465967 localTags546 = true := by decide +kernel

theorem localCovered546 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152669743 x) (upper : packedSubset x 35184088465967)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan546 localIndex546 localIndexSound546
    localCoverage546 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows546 kept (equal rfl ▸ correct) noClique absent

private def localKeys547 : List Nat := [4434152407599, 4451332276783]

private def localRows547 : List SemanticReceipt := [(ofCompact SevenBitmap.row522 SevenBitmap.bank522 SevenBitmap.checked522), (ofCompact SevenBitmap.row1207 SevenBitmap.bank1207 SevenBitmap.checked1207)]

private theorem alignedRows547 :
    localRows547.map SemanticReceipt.core = localKeys547.map (fun c => c % 2^36) := by rfl

private def localPlan547 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[22]'(by decide), batch8[7]'(by decide),
  batch10[10]'(by decide), batch10[28]'(by decide), batch12[19]'(by decide), batch13[57]'(by decide), batch14[41]'(by decide), batch16[52]'(by decide),
  batch18[52]'(by decide), batch29[48]'(by decide), batch35[17]'(by decide), batch36[31]'(by decide), batch36[54]'(by decide), batch39[15]'(by decide),
  batch43[8]'(by decide), batch51[23]'(by decide), batch52[0]'(by decide), batch53[53]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys547.contains
  exactCore := true

private def localIndex547 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4434185962023, 3, [1, 5, 8, 9], 27⟩, ⟨4435763020303, 3, [1, 4, 7, 9], 29⟩, ⟨4437910503951, 3, [2, 7, 8, 9], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨4434152931887, 3, [4, 5, 7, 9], 23⟩, ⟨4436333183535, 3, [2, 5, 8], 33⟩, ⟨4437911028239, 3, [3, 4, 5, 7], 43⟩, ⟨4437944058383, 3, [2, 5, 7, 8], 43⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩,
  ⟨4452942889487, 3, [1, 4, 5, 7], 30⟩, ⟨4436300153359, 3, [2, 3, 4, 5], 30⟩, ⟨4439521116711, 3, [1, 4, 5, 7], 37⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound547 : checkSeedIndex localPlan547 localIndex547 = true :=
  index_of_summary_map localPlan547 (by decide +kernel)

private def localTags547 : Array Nat :=
  #[
  3735513418747962489246745536482261419576510792636825619, 392420628758093597565756817570427596763112327372520095784, 105652415198216518519244884743731827408741727722151350272, 392324857926691629493135314488436401176312418426396345424,
  393953147682918782838550273926117179459606972149522825252, 393953137452407321181947479579384886981102228790776762388, 3448164658739854662753715032651046164473739358042460176, 3065036388863749869222324623659861352817836252645560333,
  5995171173086004818459776943711149149033158456508449
]

private theorem localCoverage547 :
    indexedCliqueCoverage localPlan547 localIndex547 4434152407599 35184088728111 localTags547 = true := by decide +kernel

theorem localCovered547 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152407599 x) (upper : packedSubset x 35184088728111)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan547 localIndex547 localIndexSound547
    localCoverage547 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows547 kept (equal rfl ▸ correct) noClique absent

private def localKeys548 : List Nat := [4434152153647, 4434152415791, 4442742088239, 4451332022831]

private def localRows548 : List SemanticReceipt := [(ofCompact SevenBitmap.row456 SevenBitmap.bank456 SevenBitmap.checked456), (ofCompact SevenBitmap.row528 SevenBitmap.bank528 SevenBitmap.checked528), (ofCompact SevenBitmap.row1090 SevenBitmap.bank1090 SevenBitmap.checked1090), (ofCompact SevenBitmap.row1193 SevenBitmap.bank1193 SevenBitmap.checked1193)]

private theorem alignedRows548 :
    localRows548.map SemanticReceipt.core = localKeys548.map (fun c => c % 2^36) := by rfl

private def localPlan548 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[22]'(by decide), batch8[7]'(by decide),
  batch9[28]'(by decide), batch10[4]'(by decide), batch10[10]'(by decide), batch10[39]'(by decide), batch12[2]'(by decide), batch12[19]'(by decide),
  batch12[37]'(by decide), batch16[51]'(by decide), batch18[18]'(by decide), batch18[44]'(by decide), batch18[52]'(by decide), batch32[39]'(by decide),
  batch35[33]'(by decide), batch37[15]'(by decide), batch39[15]'(by decide), batch39[62]'(by decide), batch40[6]'(by decide), batch42[18]'(by decide),
  batch42[50]'(by decide), batch43[6]'(by decide), batch50[46]'(by decide), batch51[46]'(by decide), batch53[33]'(by decide), batch53[53]'(by decide),
  batch55[33]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys548.contains
  exactCore := true

private def localIndex548 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4434152677903, 3, [2, 3, 4, 5], 35⟩, ⟨4433632059919, 3, [1, 4, 8, 9], 24⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4434219262479, 3, [2, 3, 4, 9], 19⟩, ⟨4436299629103, 3, [2, 7, 8, 9], 21⟩, ⟨4435763020303, 3, [1, 4, 7, 9], 29⟩,
  ⟨4437910249999, 3, [1, 7], 25⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4707956318759, 2, [3, 4, 7, 8, 9], 19⟩, ⟨5541716836879, 2, [5, 7, 8, 9], 17⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩,
  ⟨4436366737935, 3, [2, 3, 4, 9], 26⟩, ⟨4440124834319, 3, [1, 3, 6, 7], 31⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4444352700943, 3, [1, 4, 6, 7], 25⟩, ⟨4444419801615, 3, [1, 4, 6, 7], 30⟩, ⟨4451332284943, 3, [2, 4, 5, 7], 27⟩,
  ⟨4450862252591, 3, [1, 6, 7, 8], 27⟩, ⟨4452942635535, 3, [1, 4, 7, 9], 25⟩, ⟨4434236039719, 3, [1, 4, 6, 8], 31⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4459385086511, 3, [1, 4, 6, 7], 27⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩,
  ⟨4443832599079, 3, [0, 4, 7, 8], 41⟩
]

private theorem localIndexSound548 : checkSeedIndex localPlan548 localIndex548 = true :=
  index_of_summary_map localPlan548 (by decide +kernel)

private def localTags548 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392516411190920634209529414050587346036288066701773766695, 393851422694091638571622353909771675695717439861369606145, 3735513418747962489247067445420915356375552165233558607,
  392420628758673416940918613772112361141479643288374411304, 3454101369022307587629901324386563159959384054256373760, 3735513418747962489246745536482261420729731347493425177, 3831295851576018959288342651331383548749521842568237065,
  3448164658739854684000918142794506363860657798269308937, 3256601254607680139049144347913753182403244736578064402, 3160818913035661054312883615863269007551492757570125860, 2298771171308998981843702670799736126190329931176869922,
  3927078284404075429324747538668223777602414632341471257, 394527807203736317928918079490034783929522376047810314283, 392803789181230122202194941707786555918196903694281936916, 17618224812049
]

private theorem localCoverage548 :
    indexedCliqueCoverage localPlan548 localIndex548 4434152153647 35184088736303 localTags548 = true := by decide +kernel

theorem localCovered548 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152153647 x) (upper : packedSubset x 35184088736303)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan548 localIndex548 localIndexSound548
    localCoverage548 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows548 kept (equal rfl ▸ correct) noClique absent

private def localKeys549 : List Nat := []

private def localRows549 : List SemanticReceipt := []

private theorem alignedRows549 :
    localRows549.map SemanticReceipt.core = localKeys549.map (fun c => c % 2^36) := by rfl

private def localPlan549 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group6_sharedEarTable
  accepted := localKeys549.contains
  exactCore := true

private def localIndex549 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound549 : checkSeedIndex localPlan549 localIndex549 = true :=
  index_of_summary_map localPlan549 (by decide +kernel)

private def localTags549 : Array Nat :=
  #[
  270585888773
]

private theorem localCoverage549 :
    indexedCliqueCoverage localPlan549 localIndex549 4434152145439 35184088736319 localTags549 = true := by decide +kernel

theorem localCovered549 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145439 x) (upper : packedSubset x 35184088736319)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan549 localIndex549 localIndexSound549
    localCoverage549 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows549 kept (equal rfl ▸ correct) noClique absent

private def localKeys550 : List Nat := [4434152145703, 4434152153895, 4434152669991, 4434219254567, 4438447112999, 4438514221863, 4442742080295, 4442742088487, 4451332014887, 4451332539175]

private def localRows550 : List SemanticReceipt := [(ofCompact SevenBitmap.row428 SevenBitmap.bank428 SevenBitmap.checked428), (ofCompact SevenBitmap.row459 SevenBitmap.bank459 SevenBitmap.checked459), (ofCompact SevenBitmap.row538 SevenBitmap.bank538 SevenBitmap.checked538), (ofCompact SevenBitmap.row726 SevenBitmap.bank726 SevenBitmap.checked726), (ofCompact SevenBitmap.row901 SevenBitmap.bank901 SevenBitmap.checked901), (ofCompact SevenBitmap.row960 SevenBitmap.bank960 SevenBitmap.checked960), (ofCompact SevenBitmap.row1077 SevenBitmap.bank1077 SevenBitmap.checked1077), (ofCompact SevenBitmap.row1093 SevenBitmap.bank1093 SevenBitmap.checked1093), (ofCompact SevenBitmap.row1186 SevenBitmap.bank1186 SevenBitmap.checked1186), (ofCompact SevenBitmap.row1216 SevenBitmap.bank1216 SevenBitmap.checked1216)]

private theorem alignedRows550 :
    localRows550.map SemanticReceipt.core = localKeys550.map (fun c => c % 2^36) := by rfl

private def localPlan550 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide), batch9[13]'(by decide), batch10[3]'(by decide),
  batch10[17]'(by decide), batch10[29]'(by decide), batch10[40]'(by decide), batch10[48]'(by decide), batch12[7]'(by decide), batch12[22]'(by decide),
  batch13[54]'(by decide), batch13[59]'(by decide), batch14[1]'(by decide), batch15[21]'(by decide), batch15[57]'(by decide), batch17[12]'(by decide),
  batch17[13]'(by decide), batch17[36]'(by decide), batch18[15]'(by decide), batch18[18]'(by decide), batch18[21]'(by decide), batch18[23]'(by decide),
  batch18[24]'(by decide), batch18[26]'(by decide), batch18[27]'(by decide), batch18[28]'(by decide), batch18[54]'(by decide), batch29[28]'(by decide),
  batch31[42]'(by decide), batch31[63]'(by decide), batch32[39]'(by decide), batch34[10]'(by decide), batch34[50]'(by decide), batch35[11]'(by decide),
  batch35[19]'(by decide), batch35[30]'(by decide), batch36[40]'(by decide), batch36[57]'(by decide), batch37[0]'(by decide), batch37[2]'(by decide),
  batch39[29]'(by decide), batch39[38]'(by decide), batch39[48]'(by decide), batch39[60]'(by decide), batch40[26]'(by decide), batch40[28]'(by decide),
  batch41[57]'(by decide), batch42[52]'(by decide), batch43[3]'(by decide), batch43[24]'(by decide), batch43[45]'(by decide), batch51[24]'(by decide),
  batch51[48]'(by decide), batch53[42]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide), batch55[52]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys550.contains
  exactCore := true

private def localIndex550 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433095181095, 2, [3, 4, 5, 8, 9], 21⟩,
  ⟨4434185700135, 3, [3, 4, 5, 9], 15⟩, ⟨4434186224167, 3, [3, 4, 5, 9], 21⟩, ⟨4434219262503, 3, [0, 3, 4, 9], 19⟩, ⟨4434219778599, 3, [3, 4, 5, 9], 21⟩, ⟨4435225887527, 2, [1, 3, 4, 5, 9], 21⟩, ⟨4435226411559, 3, [0, 3, 4, 5], 26⟩,
  ⟨4437373379111, 3, [0, 7], 25⟩, ⟨4438447637031, 3, [3, 5, 7, 9], 27⟩, ⟨4438480667175, 3, [1, 5, 8, 9], 23⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4447037047335, 3, [1, 7, 8, 9], 22⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩,
  ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4455626981927, 3, [1, 3, 7, 9], 27⟩, ⟨4709030052647, 3, [3, 4, 7, 9], 18⟩, ⟨4707956318759, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4707956834855, 3, [3, 5, 7, 9], 21⟩, ⟨4707989864999, 2, [0, 3, 5, 8, 9], 19⟩,
  ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4716546245159, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4725136179751, 2, [0, 3, 7, 8, 9], 19⟩, ⟨22025264448295, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩,
  ⟨4434168931079, 3, [3, 5, 6, 8], 31⟩, ⟨4433095705383, 3, [3, 4, 5, 8], 31⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩, ⟨4433162289959, 2, [3, 4, 5, 6, 8], 27⟩, ⟨4435225895687, 3, [0, 6, 7], 33⟩, ⟨4435242664711, 3, [0, 5, 8], 33⟩,
  ⟨4435259441959, 3, [0, 5, 6], 26⟩, ⟨4435292996391, 2, [1, 3, 4, 5, 6], 26⟩, ⟨4437390148391, 3, [3, 4, 5, 8], 43⟩, ⟨4437407449639, 3, [3, 5, 6, 7], 27⟩, ⟨4437441004071, 3, [5, 6, 7, 8], 27⟩, ⟨4437474034215, 3, [3, 4, 5, 6], 27⟩,
  ⟨4441685115687, 3, [3, 4, 7, 8], 43⟩, ⟨4441701892903, 3, [3, 4, 7, 9], 19⟩, ⟨4441735447335, 3, [3, 4, 7, 9], 19⟩, ⟨4443815822119, 3, [0, 6, 7], 26⟩, ⟨4445996859943, 3, [0, 3, 6, 7], 35⟩, ⟨4446030414375, 3, [0, 6, 7, 8], 26⟩,
  ⟨4450258281255, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4450325381927, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4452405756711, 3, [1, 3, 5, 7], 24⟩, ⟨4454553764391, 3, [0, 3, 5, 7], 35⟩, ⟨4458848207655, 2, [3, 4, 5, 7, 9], 22⟩, ⟨4436300153383, 3, [0, 3, 4, 5], 30⟩,
  ⟨4437373379111, 3, [0, 6, 7], 33⟩, ⟨4463143174951, 3, [3, 4, 5, 7], 24⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound550 : checkSeedIndex localPlan550 localIndex550 = true :=
  index_of_summary_map localPlan550 (by decide +kernel)

private def localTags550 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671292421, 104881762552768797943931889090243448528046153201134927908, 3831295851576018959288664476099711233536509085778841603, 392324846325823059400957432244908681455039558702223523881,
  104790409840505653330865005799917101953484501460843757602, 3448164658741237591669568690357683953427168462773617735, 392607801744271197811292187158467329148133590896778543141, 397592798285801224575396613277881275917997816607483170818,
  3160818821779726455659370106475977968263314111803228192, 104790409840505653330865005799917101953484501460843757602, 3735513418747962489247071327599669611060328162725659719, 3735513418747962489246745541454648302827523559600492588,
  397688614334060351696619391301266636399454600883033669672, 3639730985919905678927973802494165375505289045225836544, 392324846325733856420163309752342538176119469721797525543, 394048902348442275792675373057192297130592926918445764626,
  3256601254607680160369041431404035226756543172766203937, 104881762552770177788929753495712792512079289021232381988, 3831295851576018959288342651324129993847315281435234307, 2969248110029155305011778531488264082586394200936943659,
  2496339886293393856902482562086921434234931414250356768, 395485668070159946230572185529156295359223608246483812383, 3831295851576018959288342646390428755272122105245270040, 392324846325711555674964779129201002863676316894693621801,
  104881762552768797943931889090243448528046153201134927908, 397209674400517850125211112747640035201789787606322057219, 397018112458869930670419714586271341419667859810510639119, 397688589396741267261351826182153607624043555398741397519,
  2394559359065967587998384629907601096770379475743543296, 4118641688536249953008549040915959535464155373025296410, 3262609578470359577120241823809570995271583498807214124, 106318499044855128712186612483469354131934015967170199588,
  3256601254607680160358654143965707861112282351907966979, 3448164750419601102850052942845290695256386463219384356, 397497087466220287105335199567457583400663846068668465189, 75632811804209398681634
]

private theorem localCoverage550 :
    indexedCliqueCoverage localPlan550 localIndex550 4434152145671 35184088736551 localTags550 = true := by decide +kernel

theorem localCovered550 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145671 x) (upper : packedSubset x 35184088736551)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan550 localIndex550 localIndexSound550
    localCoverage550 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows550 kept (equal rfl ▸ correct) noClique absent

private def localKeys551 : List Nat := [4434152145687, 4434152145719]

private def localRows551 : List SemanticReceipt := [(ofCompact SevenBitmap.row427 SevenBitmap.bank427 SevenBitmap.checked427), (ofCompact SevenBitmap.row429 SevenBitmap.bank429 SevenBitmap.checked429)]

private theorem alignedRows551 :
    localRows551.map SemanticReceipt.core = localKeys551.map (fun c => c % 2^36) := by rfl

private def localPlan551 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch1[14]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide),
  batch1[55]'(by decide), batch2[10]'(by decide), batch2[13]'(by decide), batch2[27]'(by decide), batch2[29]'(by decide), batch6[34]'(by decide),
  batch8[50]'(by decide), batch9[12]'(by decide), batch9[22]'(by decide), batch10[2]'(by decide), batch10[16]'(by decide), batch10[38]'(by decide),
  batch11[58]'(by decide), batch12[6]'(by decide), batch13[33]'(by decide), batch13[53]'(by decide), batch15[14]'(by decide), batch15[44]'(by decide),
  batch16[54]'(by decide), batch16[56]'(by decide), batch17[3]'(by decide), batch18[13]'(by decide), batch33[46]'(by decide), batch34[19]'(by decide),
  batch36[62]'(by decide), batch39[47]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys551.contains
  exactCore := true

private def localIndex551 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533126902551, 3, [0, 3, 8, 9], 21⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801319191, 3, [0, 3, 8, 9], 21⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152669975, 3, [3, 4, 5, 9], 23⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4434185700119, 3, [3, 5, 8, 9], 31⟩, ⟨4434219254551, 3, [2, 3, 8, 9], 25⟩,
  ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4436299629335, 3, [2, 3, 7, 8], 33⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4438447112983, 3, [3, 7, 8, 9], 31⟩, ⟨4442742080279, 3, [3, 7, 8, 9], 31⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩,
  ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4450862252823, 2, [0, 3, 6, 7, 8], 22⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4571591099159, 3, [3, 7, 8, 9], 24⟩, ⟨4434219778839, 3, [3, 5, 6, 8], 37⟩, ⟨4434252808983, 3, [3, 5, 6, 8], 31⟩,
  ⟨4438514221847, 3, [3, 6, 7, 8], 31⟩, ⟨4442809189143, 3, [3, 6, 7, 8], 31⟩
]

private theorem localIndexSound551 : checkSeedIndex localPlan551 localIndex551 = true :=
  index_of_summary_map localPlan551 (by decide +kernel)

private def localTags551 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 393086674447265144280214691837379352867046816716985597989, 3256601345819111270107806223351913559081701617707323394, 393947187588654735130481943537782799170133660141861797924,
  393851406617350617076834546843642607077520675915855106048, 2304751636521874856684774799060407603349266613861158912, 3166764301674017998587205545501322307237777850607730713, 3160818821779622329166819528992263935093724264351924258,
  393474235519135320939809577035274427918773797642356129826, 3543948553069548463693038366298161444731910337900707853, 392516416969422816943740102252704532122536198538996940838, 3448164658741246438741432602564992414752866786227916801,
  392324869618704728140358336782869559069128693148572192789, 392324868157203090809455418579184650924107748736581439512, 2394559450322014480144522405319072277987094656039653381, 3256601345328503722967764703286837150112721601709408282,
  3256601254607680139049469104154316726862234622765170724, 6003940361314931044613793594898596617412930261876772
]

private theorem localCoverage551 :
    indexedCliqueCoverage localPlan551 localIndex551 4434152145687 35184088736567 localTags551 = true := by decide +kernel

theorem localCovered551 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145687 x) (upper : packedSubset x 35184088736567)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan551 localIndex551 localIndexSound551
    localCoverage551 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows551 kept (equal rfl ▸ correct) noClique absent

private def localKeys552 : List Nat := []

private def localRows552 : List SemanticReceipt := []

private theorem alignedRows552 :
    localRows552.map SemanticReceipt.core = localKeys552.map (fun c => c % 2^36) := by rfl

private def localPlan552 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch1[2]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide),
  batch1[54]'(by decide), batch2[6]'(by decide), batch6[34]'(by decide), batch8[49]'(by decide), batch9[11]'(by decide), batch9[21]'(by decide),
  batch10[1]'(by decide), batch10[15]'(by decide), batch10[37]'(by decide), batch12[5]'(by decide), batch13[33]'(by decide), batch13[52]'(by decide),
  batch14[41]'(by decide), batch15[13]'(by decide), batch15[44]'(by decide), batch16[52]'(by decide), batch17[2]'(by decide), batch17[53]'(by decide),
  batch17[55]'(by decide), batch17[57]'(by decide), batch33[46]'(by decide), batch34[19]'(by decide), batch36[47]'(by decide), batch40[12]'(by decide),
  batch50[22]'(by decide), batch50[53]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys552.contains
  exactCore := true

private def localIndex552 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4434152145679, 3, [3, 4, 5, 9], 19⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩,
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4433632576279, 3, [5, 6, 7, 8], 31⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669967, 3, [3, 4, 5, 9], 25⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4437373371151, 3, [3, 7, 8, 9], 27⟩,
  ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668338447, 3, [3, 7, 8, 9], 31⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4434219778839, 3, [3, 5, 6, 8], 37⟩, ⟨4434252808983, 3, [3, 5, 6, 8], 31⟩, ⟨4437943796495, 3, [1, 3, 5, 8], 27⟩, ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩,
  ⟨4433146037007, 3, [3, 5, 6, 8], 33⟩, ⟨4434252808975, 3, [3, 5, 6, 8], 31⟩
]

private theorem localIndexSound552 : checkSeedIndex localPlan552 localIndex552 = true :=
  index_of_summary_map localPlan552 (by decide +kernel)

private def localTags552 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 3166790608681195653852756531327696957756646764145082404, 3160818821779622329094128323740949591176774760102363170, 393761600355795241155119901668829345712508673667591569442,
  394527823189689619388830951412289056792993619147330686990, 2496312117316262860025240348686617922928396058341019670, 395198295925991829832830290063619608451429213976802623519, 3160818821779622307883271846162057882137283602187685900,
  394138749531264361312373387405013137395599731849873850402, 2496312117316266603131275052910044318208688899048738821, 392803768629218769106189310168694130647355223910333284383, 3256601254607680139049144342970455376874350761375174677,
  394048934500340954962649097308576548929813002349972226084, 394048933038839317631746179104891640912770268079843053583, 2394559359065967566777140795204345841618125020453605404, 392324853632751426659224225694467922305894800180148895770,
  394432026232787629550230731253504705160298286691146403862, 392707968749224301603783468350454718569525643613683257364, 2490341791984618453541480841531204168068912804555653154, 3448164658741238612361222213770060698543096078970912799,
  3448164658739854662753715037604090639277059985834512395, 92166149108107560145092362351534879749839423279115
]

private theorem localCoverage552 :
    indexedCliqueCoverage localPlan552 localIndex552 4434152145679 35184088736575 localTags552 = true := by decide +kernel

theorem localCovered552 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145679 x) (upper : packedSubset x 35184088736575)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan552 localIndex552 localIndexSound552
    localCoverage552 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows552 kept (equal rfl ▸ correct) noClique absent

private def localKeys553 : List Nat := [4434152145831]

private def localRows553 : List SemanticReceipt := [(ofCompact SevenBitmap.row430 SevenBitmap.bank430 SevenBitmap.checked430)]

private theorem alignedRows553 :
    localRows553.map SemanticReceipt.core = localKeys553.map (fun c => c % 2^36) := by rfl

private def localPlan553 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[2]'(by decide), batch1[4]'(by decide),
  batch1[31]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[1]'(by decide),
  batch2[6]'(by decide), batch2[7]'(by decide), batch2[22]'(by decide), batch8[10]'(by decide), batch9[13]'(by decide), batch9[21]'(by decide),
  batch10[37]'(by decide), batch13[31]'(by decide), batch14[41]'(by decide), batch15[21]'(by decide), batch17[13]'(by decide), batch18[54]'(by decide),
  batch28[0]'(by decide), batch29[26]'(by decide), batch31[36]'(by decide), batch32[29]'(by decide), batch33[38]'(by decide), batch34[43]'(by decide),
  batch36[57]'(by decide), batch38[50]'(by decide), batch41[50]'(by decide), batch44[7]'(by decide), batch50[23]'(by decide), batch50[53]'(by decide),
  batch50[54]'(by decide), batch51[61]'(by decide), batch51[63]'(by decide), batch52[29]'(by decide), batch53[53]'(by decide), batch56[53]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys553.contains
  exactCore := true

private def localIndex553 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4434152145679, 3, [3, 4, 5, 9], 19⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩,
  ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088519, 3, [3, 5, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152669967, 3, [3, 4, 5, 9], 25⟩,
  ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4437943796367, 3, [1, 3, 5, 8], 39⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨22025264448295, 2, [3, 4, 5, 7, 9], 14⟩,
  ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152669863, 3, [3, 4, 5, 9], 23⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434185700007, 3, [3, 5, 8, 9], 31⟩, ⟨4434219254439, 3, [1, 3, 8, 9], 25⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩,
  ⟨4437407449639, 3, [3, 5, 6, 7], 27⟩, ⟨4442742080167, 3, [3, 7, 8, 9], 31⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4709030052519, 3, [3, 7, 8, 9], 24⟩, ⟨4434219778727, 3, [3, 5, 6, 8], 37⟩, ⟨4434252808975, 3, [3, 5, 6, 8], 31⟩,
  ⟨4434252808871, 3, [3, 5, 6, 8], 31⟩, ⟨4437406925479, 3, [0, 3, 5, 8], 27⟩, ⟨4438514221735, 3, [3, 6, 7, 8], 31⟩, ⟨4442809189031, 3, [3, 6, 7, 8], 31⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4442205733391, 3, [1, 5, 7], 30⟩
]

private theorem localIndexSound553 : checkSeedIndex localPlan553 localIndex553 = true :=
  index_of_summary_map localPlan553 (by decide +kernel)

private def localTags553 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224977727496, 4214425582865943753947872057650424778259874019039772703, 3448164750062792241981212853077580676068321222479773743, 393186914436959801263117007226174768047427256296260833311,
  393186912975458163932214089022489859719009601967171768352, 2394559450567325059356852021929872346344764292622061590, 395096983170834313859138607549710991504000994825421651994, 395198304694867846284535758952355857919712522594565099554,
  1724076483106915354918200573147605915873678634925559837, 392702037884771378351324700365070111086807734241862352915, 394048909570627805872839503723571540755181864431815102476, 392606253990398467349795113211760216925512440154016383002,
  3160818821779622307883271851093342172954400920942612488, 3065036388863753271973001798441981296568657001012527138, 392420628758361206864055796524560540524197223831837999137, 3448164658739854662753715032651046163324459491512881152,
  392893596904310821510737303838870859104451036010565206053, 3256601254607680139049467281905294913155292251375996936, 395677186167295336342077778285513093255048403714662662180, 392995323355238957392743126540090206144808890347367698434,
  393091096928114749936896655444856980204237018237996765204, 113998131247067041305068773105261169764234863120391
]

private theorem localCoverage553 :
    indexedCliqueCoverage localPlan553 localIndex553 4434152145543 35184088736703 localTags553 = true := by decide +kernel

theorem localCovered553 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145543 x) (upper : packedSubset x 35184088736703)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan553 localIndex553 localIndexSound553
    localCoverage553 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows553 kept (equal rfl ▸ correct) noClique absent

private def localKeys554 : List Nat := []

private def localRows554 : List SemanticReceipt := []

private theorem alignedRows554 :
    localRows554.map SemanticReceipt.core = localKeys554.map (fun c => c % 2^36) := by rfl

private def localPlan554 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch1[1]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide),
  batch1[55]'(by decide), batch2[1]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[60]'(by decide), batch6[61]'(by decide),
  batch8[48]'(by decide), batch9[10]'(by decide), batch9[20]'(by decide), batch10[0]'(by decide), batch10[14]'(by decide), batch10[36]'(by decide),
  batch10[53]'(by decide), batch12[4]'(by decide), batch12[33]'(by decide), batch13[41]'(by decide), batch13[51]'(by decide), batch14[16]'(by decide),
  batch15[12]'(by decide), batch15[21]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide), batch27[13]'(by decide), batch36[3]'(by decide),
  batch36[46]'(by decide), batch40[9]'(by decide), batch40[11]'(by decide), batch50[21]'(by decide), batch50[52]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys554.contains
  exactCore := true

private def localIndex554 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4434152145511, 3, [3, 4, 5, 9], 19⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩,
  ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩,
  ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669799, 3, [3, 4, 5, 9], 25⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437910241879, 3, [3, 7, 8, 9], 27⟩, ⟨4437944320535, 3, [3, 5, 6, 7], 27⟩, ⟨4437373370983, 3, [3, 7, 8, 9], 27⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩,
  ⟨4441668338279, 3, [3, 7, 8, 9], 31⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4433682907735, 3, [3, 5, 6, 8], 33⟩, ⟨4437943796311, 3, [0, 3, 5, 8], 39⟩,
  ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4446500176471, 3, [3, 7, 8], 26⟩, ⟨4445963305575, 3, [3, 7, 8], 26⟩, ⟨4433146036839, 3, [3, 5, 6, 8], 33⟩, ⟨4434252808807, 3, [3, 5, 6, 8], 31⟩
]

private theorem localIndexSound554 : checkSeedIndex localPlan554 localIndex554 = true :=
  index_of_summary_map localPlan554 (by decide +kernel)

private def localTags554 : Array Nat :=
  #[
  3160818821779622307883271846162057882137266168646664196, 394910938396972511689372344123068222120832511821478101026, 3065036388863753952610729021820737486976566863153201185, 395198313463498559962344283207000268078229646187268538401,
  393659844674742380969539753465248742999677205704038486035, 393953149144977945285888438870109320201444155147461267461, 394144727164104192033115332489036268728509696190602739738, 2490341791983227017628437837941874711139677535625744417,
  394815150117760175475430041911128165208377304639906775071, 395294092973189538320225576255613998733211291806091968546, 3262545272398320399025424603212964321817215964640514066, 2969248110027757084605140460399673814755038241466548260,
  393659844674742380990657148916243136261100271496721399840, 393372501760830026808597563397658135642103882857288699904, 1396540148547451560490645031446541689425920
]

private theorem localCoverage554 :
    indexedCliqueCoverage localPlan554 localIndex554 4434152145479 35184088736375 localTags554 = true := by decide +kernel

theorem localCovered554 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145479 x) (upper : packedSubset x 35184088736375)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan554 localIndex554 localIndexSound554
    localCoverage554 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows554 kept (equal rfl ▸ correct) noClique absent

private def localKeys555 : List Nat := [4434152145487, 4434152153679, 4434152669775, 4434219254351, 4438447112783, 4438514221647, 4442742080079, 4442742088271, 4451332014671, 4451332538959]

private def localRows555 : List SemanticReceipt := [(ofCompact SevenBitmap.row426 SevenBitmap.bank426 SevenBitmap.checked426), (ofCompact SevenBitmap.row458 SevenBitmap.bank458 SevenBitmap.checked458), (ofCompact SevenBitmap.row537 SevenBitmap.bank537 SevenBitmap.checked537), (ofCompact SevenBitmap.row725 SevenBitmap.bank725 SevenBitmap.checked725), (ofCompact SevenBitmap.row900 SevenBitmap.bank900 SevenBitmap.checked900), (ofCompact SevenBitmap.row959 SevenBitmap.bank959 SevenBitmap.checked959), (ofCompact SevenBitmap.row1076 SevenBitmap.bank1076 SevenBitmap.checked1076), (ofCompact SevenBitmap.row1092 SevenBitmap.bank1092 SevenBitmap.checked1092), (ofCompact SevenBitmap.row1185 SevenBitmap.bank1185 SevenBitmap.checked1185), (ofCompact SevenBitmap.row1215 SevenBitmap.bank1215 SevenBitmap.checked1215)]

private theorem alignedRows555 :
    localRows555.map SemanticReceipt.core = localKeys555.map (fun c => c % 2^36) := by rfl

private def localPlan555 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch9[9]'(by decide), batch9[28]'(by decide), batch9[63]'(by decide),
  batch10[13]'(by decide), batch10[39]'(by decide), batch10[47]'(by decide), batch12[3]'(by decide), batch12[21]'(by decide), batch12[37]'(by decide),
  batch14[41]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide), batch17[52]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide),
  batch17[56]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch18[1]'(by decide), batch18[14]'(by decide), batch18[33]'(by decide),
  batch18[44]'(by decide), batch18[53]'(by decide), batch31[41]'(by decide), batch31[62]'(by decide), batch32[40]'(by decide), batch32[56]'(by decide),
  batch34[9]'(by decide), batch34[49]'(by decide), batch35[10]'(by decide), batch35[18]'(by decide), batch35[29]'(by decide), batch36[27]'(by decide),
  batch36[39]'(by decide), batch36[45]'(by decide), batch36[56]'(by decide), batch36[63]'(by decide), batch37[1]'(by decide), batch39[28]'(by decide),
  batch39[37]'(by decide), batch39[46]'(by decide), batch39[59]'(by decide), batch40[10]'(by decide), batch40[25]'(by decide), batch40[27]'(by decide),
  batch41[56]'(by decide), batch42[51]'(by decide), batch43[2]'(by decide), batch43[18]'(by decide), batch43[23]'(by decide), batch43[44]'(by decide),
  batch43[61]'(by decide), batch51[23]'(by decide), batch51[46]'(by decide), batch53[41]'(by decide), batch53[52]'(by decide), batch55[44]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys555.contains
  exactCore := true

private def localIndex555 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4434152677903, 3, [2, 3, 4, 5], 35⟩, ⟨4433632051791, 2, [3, 4, 5, 8, 9], 21⟩,
  ⟨4434185699919, 3, [3, 4, 5, 9], 15⟩, ⟨4434219262479, 3, [2, 3, 4, 9], 19⟩, ⟨4434219778575, 3, [3, 4, 5, 6], 21⟩, ⟨4435762758223, 2, [2, 3, 4, 5, 9], 21⟩, ⟨4435763282447, 3, [1, 3, 4, 5], 26⟩, ⟨4437910249999, 3, [1, 7], 25⟩,
  ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4502334759439, 3, [3, 4, 7, 8], 23⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩,
  ⟨4502871622223, 3, [3, 4, 7, 9], 21⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨5533126902351, 3, [5, 8, 9], 19⟩,
  ⟨5541716836879, 2, [5, 7, 8, 9], 17⟩, ⟨22025801318991, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4434168930887, 3, [3, 5, 6, 8], 31⟩, ⟨4433632576079, 3, [3, 4, 5, 8], 31⟩, ⟨4434185708047, 3, [4, 5, 6, 8], 31⟩, ⟨4434186224207, 3, [3, 4, 5, 9], 21⟩,
  ⟨4433699160655, 2, [3, 4, 5, 6, 8], 27⟩, ⟨4435762766407, 3, [1, 6, 7], 33⟩, ⟨4435779535431, 3, [1, 5, 8], 33⟩, ⟨4435796312655, 3, [1, 5, 6], 26⟩, ⟨4435829867087, 2, [2, 3, 4, 5, 6], 26⟩, ⟨4437910766159, 3, [3, 5, 7, 9], 27⟩,
  ⟨4437927019087, 3, [3, 4, 5, 8], 43⟩, ⟨4437943796303, 3, [2, 5, 8, 9], 23⟩, ⟨4437944320527, 3, [3, 5, 6, 7], 27⟩, ⟨4437977874959, 3, [5, 6, 7, 8], 27⟩, ⟨4438010905103, 3, [3, 4, 5, 6], 27⟩, ⟨4442221986383, 3, [3, 4, 7, 8], 43⟩,
  ⟨4442238763599, 3, [3, 4, 7, 9], 19⟩, ⟨4442272318031, 3, [3, 4, 7, 9], 19⟩, ⟨4444352692815, 3, [1, 6, 7], 26⟩, ⟨4446500176463, 3, [1, 7, 8, 9], 26⟩, ⟨4446533730831, 3, [1, 3, 6, 7], 35⟩, ⟨4446567285263, 3, [1, 6, 7, 8], 26⟩,
  ⟨4450795151951, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4450862252623, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4452942627407, 3, [2, 3, 5, 7], 24⟩, ⟨4455090111055, 2, [1, 3, 5, 7, 9], 22⟩, ⟨4455090635279, 3, [1, 3, 5, 7], 35⟩, ⟨4459385078351, 2, [3, 4, 5, 7, 9], 22⟩,
  ⟨4504482234951, 2, [2, 3, 4, 5, 7], 22⟩, ⟨4436300153359, 3, [2, 3, 4, 5], 30⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4463680045647, 3, [3, 4, 5, 7], 24⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound555 : checkSeedIndex localPlan555 localIndex555 = true :=
  index_of_summary_map localPlan555 (by decide +kernel)

private def localTags555 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516440354140347888177694127878387456185930566685098022, 4118641688536249953008549040916034873115651804531527681, 394432052448920645644778762203802546546549377325559906348,
  105652434197737803820982821391634652720420983249274404898, 3448164658741244737604466326949338935680581290778100816, 394523434324069000548306059621027141148534204661150122021, 397784389459088928911507160385678190633037404099787689986,
  393180939818221790722633051542999774818358737722478231584, 3831295851576018959288342646390428755272139775010803732, 394144683318519845714297101584519951677200882064652173353, 397018140226152195525575521432594181193350466183488475185,
  394713451435828701054448924112543724611502980617331671073, 2969248201573717747845194190973462346285501488777135183, 105652406429117490532170575217206950447881647000544935968, 3735513418747962489247068554634533332288743086484816976,
  393665803308328534650371779665392750017785620148266864682, 3927078284404075429324747538668223777602414632610369582, 393665803307504788986110799320057489781153263010926297131, 393953121377205071884335064594707628297806757129462480930,
  106035528852676217817454614329134356679067879095809871886, 392797815933005318486713183262476769735144284625297805325, 3160818821779622307883271851127192040572104135473434641, 105652434197737803820982821391634652720420983249274404898,
  3927078284404075429324747543598298220256257136930522192, 393474239903394915547913087737978868416917883548628418603, 3256601254607680160234039019365707996447985633515929633, 3065036388863759737514811030408659202568282934006317092,
  27590986521075238580493283146496973936155316590901067809, 3448164658739854662753715032651046163324459491780661275, 394523434324069000548306059621027141148534204661150122021, 3927078284404075429324747538668299613315455541619789826,
  396922353408841528148316450345382231363777026917608980523, 397880151339394105539623991776969904549503402282854584331, 394623598315076392801098594264444611929097121491119509505, 5990786645877350367079117016006948574369915552337978
]

private theorem localCoverage555 :
    indexedCliqueCoverage localPlan555 localIndex555 4434152145487 35184088736335 localTags555 = true := by decide +kernel

theorem localCovered555 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145487 x) (upper : packedSubset x 35184088736335)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan555 localIndex555 localIndexSound555
    localCoverage555 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows555 kept (equal rfl ▸ correct) noClique absent

private def localKeys556 : List Nat := []

private def localRows556 : List SemanticReceipt := []

private theorem alignedRows556 :
    localRows556.map SemanticReceipt.core = localKeys556.map (fun c => c % 2^36) := by rfl

private def localPlan556 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[1]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch8[48]'(by decide), batch9[9]'(by decide),
  batch9[20]'(by decide), batch10[0]'(by decide), batch10[14]'(by decide), batch10[36]'(by decide), batch12[4]'(by decide), batch13[51]'(by decide),
  batch14[41]'(by decide), batch15[12]'(by decide), batch16[52]'(by decide), batch17[1]'(by decide), batch36[46]'(by decide), batch40[11]'(by decide),
  batch50[21]'(by decide), batch50[52]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys556.contains
  exactCore := true

private def localIndex556 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4434152145511, 3, [3, 4, 5, 9], 19⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩,
  ⟨4434152669799, 3, [3, 4, 5, 9], 25⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437373370983, 3, [3, 7, 8, 9], 27⟩,
  ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668338279, 3, [3, 7, 8, 9], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4445963305575, 3, [3, 7, 8], 26⟩,
  ⟨4433146036839, 3, [3, 5, 6, 8], 33⟩, ⟨4434252808807, 3, [3, 5, 6, 8], 31⟩
]

private theorem localIndexSound556 : checkSeedIndex localPlan556 localIndex556 = true :=
  index_of_summary_map localPlan556 (by decide +kernel)

private def localTags556 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 3166780377634514411073392624497767001524017837266436134, 3160818821779622329068166443292955642743094819462316066, 393282677961098889873137784750758797544430737415955808290,
  392420634513490835554073633231533218084102754574665191443, 2496317963211306415913710701052125680136374605786648591, 394048916962566615550434021950468139846467422748676194335, 17609634680839
]

private theorem localCoverage556 :
    indexedCliqueCoverage localPlan556 localIndex556 4434152145519 35184088736367 localTags556 = true := by decide +kernel

theorem localCovered556 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145519 x) (upper : packedSubset x 35184088736367)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan556 localIndex556 localIndexSound556
    localCoverage556 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows556 kept (equal rfl ▸ correct) noClique absent

private def localKeys557 : List Nat := []

private def localRows557 : List SemanticReceipt := []

private theorem alignedRows557 :
    localRows557.map SemanticReceipt.core = localKeys557.map (fun c => c % 2^36) := by rfl

private def localPlan557 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group6_sharedEarTable
  accepted := localKeys557.contains
  exactCore := true

private def localIndex557 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound557 : checkSeedIndex localPlan557 localIndex557 = true :=
  index_of_summary_map localPlan557 (by decide +kernel)

private def localTags557 : Array Nat :=
  #[
  270585888773
]

private theorem localCoverage557 :
    indexedCliqueCoverage localPlan557 localIndex557 4434152145503 35184088736383 localTags557 = true := by decide +kernel

theorem localCovered557 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145503 x) (upper : packedSubset x 35184088736383)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan557 localIndex557 localIndexSound557
    localCoverage557 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows557 kept (equal rfl ▸ correct) noClique absent

private def localKeys558 : List Nat := []

private def localRows558 : List SemanticReceipt := []

private theorem alignedRows558 :
    localRows558.map SemanticReceipt.core = localKeys558.map (fun c => c % 2^36) := by rfl

private def localPlan558 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch1[1]'(by decide), batch1[2]'(by decide), batch1[36]'(by decide), batch1[48]'(by decide),
  batch1[53]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide), batch2[1]'(by decide), batch2[6]'(by decide), batch2[55]'(by decide),
  batch3[56]'(by decide), batch5[60]'(by decide), batch6[61]'(by decide), batch8[40]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide),
  batch9[9]'(by decide), batch9[10]'(by decide), batch9[20]'(by decide), batch9[21]'(by decide), batch9[22]'(by decide), batch10[0]'(by decide),
  batch10[1]'(by decide), batch10[14]'(by decide), batch10[15]'(by decide), batch10[36]'(by decide), batch10[37]'(by decide), batch10[53]'(by decide),
  batch12[4]'(by decide), batch12[5]'(by decide), batch12[33]'(by decide), batch13[33]'(by decide), batch13[51]'(by decide), batch13[52]'(by decide),
  batch14[16]'(by decide), batch14[41]'(by decide), batch15[12]'(by decide), batch15[13]'(by decide), batch15[21]'(by decide), batch15[44]'(by decide),
  batch15[60]'(by decide), batch16[52]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide),
  batch17[57]'(by decide), batch18[4]'(by decide), batch27[13]'(by decide), batch33[37]'(by decide), batch34[19]'(by decide), batch36[3]'(by decide),
  batch36[46]'(by decide), batch36[47]'(by decide), batch40[11]'(by decide), batch40[12]'(by decide), batch44[6]'(by decide), batch50[21]'(by decide),
  batch50[22]'(by decide), batch50[52]'(by decide), batch50[53]'(by decide), batch53[51]'(by decide), batch56[52]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys558.contains
  exactCore := true

private def localIndex558 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4434152145511, 3, [3, 4, 5, 9], 19⟩, ⟨4434152145679, 3, [3, 4, 5, 9], 19⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4434152145495, 3, [3, 4, 5, 9], 19⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669799, 3, [3, 4, 5, 9], 25⟩, ⟨4434152669967, 3, [3, 4, 5, 9], 25⟩, ⟨4434152669975, 3, [3, 4, 5, 9], 23⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩, ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437910241879, 3, [3, 7, 8, 9], 27⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4437373370983, 3, [3, 7, 8, 9], 27⟩, ⟨4437373371151, 3, [3, 7, 8, 9], 27⟩,
  ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668338279, 3, [3, 7, 8, 9], 31⟩, ⟨4441668338447, 3, [3, 7, 8, 9], 31⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩,
  ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4571054228055, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4433682907735, 3, [3, 5, 6, 8], 33⟩, ⟨4434219254359, 3, [3, 4, 5, 6], 27⟩, ⟨4434252808983, 3, [3, 5, 6, 8], 31⟩, ⟨4437943796311, 3, [0, 3, 5, 8], 39⟩,
  ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4437943796495, 3, [1, 3, 5, 8], 27⟩, ⟨4445963305575, 3, [3, 7, 8], 26⟩, ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩, ⟨4707956310631, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4433146036839, 3, [3, 5, 6, 8], 33⟩,
  ⟨4433146037007, 3, [3, 5, 6, 8], 33⟩, ⟨4434252808807, 3, [3, 5, 6, 8], 31⟩, ⟨4434252808975, 3, [3, 5, 6, 8], 31⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4442205733399, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound558 : checkSeedIndex localPlan558 localIndex558 = true :=
  index_of_summary_map localPlan558 (by decide +kernel)

private def localTags558 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3448164750330400163506096954934238807112223975268286497, 394910974935228465348254386857374694577054791309640208422, 394713435359089077120475033598117545856407047487751127066,
  3160818821779622307883271851118730094788691074803830790, 396539216370554952951486559507391745216696276921396494370, 396539216370554952951486559502430237854179148078553894952, 2298771080231360411963574874956691861704471313556836392,
  397018113919455853519796609784422304142243871643114536985, 392324891541229288103902435153891617151922984039530237952, 392324865234199816147649582171814985491550998094653493290, 2394559450277420816293824339172121460778899593106690053,
  3256601345328509167485636072127552678221141258352394266, 3256601254607680139049470847185981298878311572107034660, 1251155105790912233038287091390190686627222347087478820, 3639730985919905678927973802494165374348972149657763858,
  396347645659293704781951072108712295121645232867074244647, 2496334040107042393083590194065436973422468816355590177, 392324865234199816168772167780518330856198826310770884639, 3256601254607680139049144342970455395327005869725519877,
  396251926070256916151146234406540265027684770481272258596, 398454834334691048099934183196099168153906409048976265245, 2298771080231360411963249405655411654321587427775156277, 392995326277930022302349845193617808362520078012703703065,
  396922382548331866671686231084139558889103007576025272368, 396826588423513012639912245008287011313820806221384978477, 2394559450522732416311716739896234012742299010688225323, 3256601346064434780123092974878061327990424720954556442,
  3256601254607680139049471639470024901904315820809715748, 7381146038398099866238327418341006407155621361226154020, 3448164658739854662753715032651046163324459491512877061, 395767026043434375030000508135057846118285246524702457893,
  395000771056725592213431231867641413738976577658269863936, 3448164749460669059094836344589930788682754822671831069, 3065036388862362857053068271811255200456048216979279886, 392324875464711277463970331902739055952254666429673111585,
  392324865234199816147649582171814985491550716619676782634, 26223067341584523385022276897926499274757
]

private theorem localCoverage558 :
    indexedCliqueCoverage localPlan558 localIndex558 4434152145735 35184088736639 localTags558 = true := by decide +kernel

theorem localCovered558 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145735 x) (upper : packedSubset x 35184088736639)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan558 localIndex558 localIndexSound558
    localCoverage558 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows558 kept (equal rfl ▸ correct) noClique absent

private def localKeys559 : List Nat := []

private def localRows559 : List SemanticReceipt := []

private theorem alignedRows559 :
    localRows559.map SemanticReceipt.core = localKeys559.map (fun c => c % 2^36) := by rfl

private def localPlan559 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group6_sharedEarTable
  accepted := localKeys559.contains
  exactCore := true

private def localIndex559 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound559 : checkSeedIndex localPlan559 localIndex559 = true :=
  index_of_summary_map localPlan559 (by decide +kernel)

private def localTags559 : Array Nat :=
  #[
  304945627144
]

private theorem localCoverage559 :
    indexedCliqueCoverage localPlan559 localIndex559 4434152145607 35184088736767 localTags559 = true := by decide +kernel

theorem localCovered559 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152145607 x) (upper : packedSubset x 35184088736767)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan559 localIndex559 localIndexSound559
    localCoverage559 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows559 kept (equal rfl ▸ correct) noClique absent

private def localKeys560 : List Nat := []

private def localRows560 : List SemanticReceipt := []

private theorem alignedRows560 :
    localRows560.map SemanticReceipt.core = localKeys560.map (fun c => c % 2^36) := by rfl

private def localPlan560 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group6_sharedEarTable
  accepted := localKeys560.contains
  exactCore := true

private def localIndex560 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound560 : checkSeedIndex localPlan560 localIndex560 = true :=
  index_of_summary_map localPlan560 (by decide +kernel)

private def localTags560 : Array Nat :=
  #[
  46
]

private theorem localCoverage560 :
    indexedCliqueCoverage localPlan560 localIndex560 4434152149511 35184088740359 localTags560 = true := by decide +kernel

theorem localCovered560 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152149511 x) (upper : packedSubset x 35184088740359)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan560 localIndex560 localIndexSound560
    localCoverage560 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows560 kept (equal rfl ▸ correct) noClique absent

private def localKeys561 : List Nat := [4434152149543, 4434152411687, 4434168926759, 4434219258407, 4434236035623, 4438447116839, 4438463894055, 4438514225703, 4438531002919, 4442742084135, 4442809192999, 4451332018727, 4451332280871, 4459921953319]

private def localRows561 : List SemanticReceipt := [(ofCompact SevenBitmap.row438 SevenBitmap.bank438 SevenBitmap.checked438), (ofCompact SevenBitmap.row525 SevenBitmap.bank525 SevenBitmap.checked525), (ofCompact SevenBitmap.row682 SevenBitmap.bank682 SevenBitmap.checked682), (ofCompact SevenBitmap.row735 SevenBitmap.bank735 SevenBitmap.checked735), (ofCompact SevenBitmap.row785 SevenBitmap.bank785 SevenBitmap.checked785), (ofCompact SevenBitmap.row910 SevenBitmap.bank910 SevenBitmap.checked910), (ofCompact SevenBitmap.row940 SevenBitmap.bank940 SevenBitmap.checked940), (ofCompact SevenBitmap.row969 SevenBitmap.bank969 SevenBitmap.checked969), (ofCompact SevenBitmap.row994 SevenBitmap.bank994 SevenBitmap.checked994), (ofCompact SevenBitmap.row1083 SevenBitmap.bank1083 SevenBitmap.checked1083), (ofCompact SevenBitmap.row1111 SevenBitmap.bank1111 SevenBitmap.checked1111), (ofCompact SevenBitmap.row1189 SevenBitmap.bank1189 SevenBitmap.checked1189), (ofCompact SevenBitmap.row1210 SevenBitmap.bank1210 SevenBitmap.checked1210), (ofCompact SevenBitmap.row1241 SevenBitmap.bank1241 SevenBitmap.checked1241)]

private theorem alignedRows561 :
    localRows561.map SemanticReceipt.core = localKeys561.map (fun c => c % 2^36) := by rfl

private def localPlan561 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide), batch9[27]'(by decide), batch10[11]'(by decide),
  batch10[22]'(by decide), batch10[28]'(by decide), batch10[46]'(by decide), batch12[12]'(by decide), batch12[22]'(by decide), batch13[58]'(by decide),
  batch15[21]'(by decide), batch15[39]'(by decide), batch17[12]'(by decide), batch17[13]'(by decide), batch17[36]'(by decide), batch18[17]'(by decide),
  batch18[20]'(by decide), batch18[24]'(by decide), batch18[26]'(by decide), batch18[27]'(by decide), batch18[28]'(by decide), batch18[59]'(by decide),
  batch29[51]'(by decide), batch32[1]'(by decide), batch32[38]'(by decide), batch32[58]'(by decide), batch33[28]'(by decide), batch33[48]'(by decide),
  batch34[61]'(by decide), batch35[13]'(by decide), batch35[21]'(by decide), batch35[32]'(by decide), batch36[29]'(by decide), batch36[51]'(by decide),
  batch37[4]'(by decide), batch39[15]'(by decide), batch39[34]'(by decide), batch40[16]'(by decide), batch42[57]'(by decide), batch43[5]'(by decide),
  batch43[28]'(by decide), batch52[33]'(by decide), batch53[49]'(by decide), batch53[55]'(by decide), batch55[52]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys561.contains
  exactCore := true

private def localIndex561 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4434152673831, 3, [3, 5, 7, 9], 23⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩,
  ⟨4433111962151, 3, [0, 3, 8, 9], 21⟩, ⟨4434185962023, 3, [1, 5, 8, 9], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435225891367, 3, [0, 7, 8, 9], 21⟩, ⟨4435226411559, 3, [0, 3, 4, 5], 26⟩, ⟨4437373633063, 3, [1, 7, 8, 9], 27⟩,
  ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4444889563687, 3, [1, 7, 8, 9], 22⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4455626981927, 3, [1, 3, 7, 9], 27⟩, ⟨4709030056487, 3, [3, 4, 7, 9], 18⟩,
  ⟨4707956572711, 3, [5, 7, 8, 9], 21⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4716546245159, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4725136179751, 2, [0, 3, 7, 8, 9], 19⟩, ⟨22025264452135, 3, [3, 4, 7, 9], 19⟩,
  ⟨4434152935975, 3, [3, 4, 5, 7], 43⟩, ⟨4433095709191, 3, [3, 4, 6, 8], 31⟩, ⟨4434185703975, 3, [1, 3, 8, 9], 27⟩, ⟨4433112486439, 3, [3, 5, 7, 8], 33⟩, ⟨4434202481191, 3, [3, 4, 6, 8], 27⟩, ⟨4433146040871, 2, [3, 5, 6, 7, 8], 27⟩,
  ⟨4436299895303, 3, [0, 4, 7], 28⟩, ⟨4435242668583, 2, [0, 4, 6, 7, 8], 26⟩, ⟨4436333187623, 3, [0, 4, 7], 28⟩, ⟨4435293000231, 3, [0, 4, 6, 7], 30⟩, ⟨4437373899303, 3, [3, 5, 6, 7], 35⟩, ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩,
  ⟨4439520858663, 3, [0, 6, 7], 26⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4441685119527, 3, [4, 6, 7, 8], 31⟩, ⟨4445963309607, 3, [1, 3, 6, 7], 26⟩, ⟨4450325385767, 3, [3, 4, 7, 9], 22⟩, ⟨4452405760551, 3, [0, 3, 6, 7], 37⟩,
  ⟨4454620348967, 3, [0, 6, 7, 8], 28⟩, ⟨4442842747431, 3, [1, 3, 6, 8], 27⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound561 : checkSeedIndex localPlan561 localIndex561 = true :=
  index_of_summary_map localPlan561 (by decide +kernel)

private def localTags561 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 3741447205981513316056771367991069563275639427313434663, 4214425582865943753947872057650424779403242829452021777, 3543948553070931052056848679642304333893708614081118255,
  392516411123906891500780867563744670840443174315908071462, 4501769958324537076477600872235381652551118608591294485, 3543948553069548484794858352849263495232089785731780631, 392516411123906891500780867563744670840443174315908071462,
  393180939818221790701303095176563633398315781260014850068, 3256601254607680160369041035241462229342735774685663232, 104881762552657294217939235974535769936682911393605025828, 3639730985919905700024601091106248278402499459544125443,
  394144749086137105211671159292980140890319276008685436967, 4118641688536249953008549040915959535464157503595483180, 396060364127648688231807951411612044430363728661892235308, 3448164749683676511038604201137009350380994467097874465,
  392324882772219464118484600616033053755486920662665138202, 3543948553069548463693038366298161445887101303496839183, 392516411123906891500780867563744670840443174315908071462, 3831295851576018959288342646390504424964466372612523084,
  392324909170237374045534979588618981541602452360483504169, 3831295851576018959288342646390428755272139719175442446, 392324909170215073300336447618578131341902616212760363049, 4214425582865943753947872057650424778259874019308605454,
  395294110511521389939502194647568643052255176165367939119, 3256601254607680139049144342970455727361626213459951642, 394719408607513185558435419305124899324036300738335604772, 3735513418747962489246745536482261419576510792636825619,
  392420652142097493774675881405873030919995748463564881960, 106610240987775709695650951876233930527616655888774074368, 392324860849694904154941152480369317687379708481357677639, 3448164658739854662753715037582330251234727821052674084,
  1401984645648840687859885220750440154533895
]

private theorem localCoverage561 :
    indexedCliqueCoverage localPlan561 localIndex561 4434152149543 35184088732199 localTags561 = true := by decide +kernel

theorem localCovered561 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152149543 x) (upper : packedSubset x 35184088732199)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan561 localIndex561 localIndexSound561
    localCoverage561 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows561 kept (equal rfl ▸ correct) noClique absent

private def localKeys562 : List Nat := [4434152157735, 4434152419879, 4442742092327]

private def localRows562 : List SemanticReceipt := [(ofCompact SevenBitmap.row461 SevenBitmap.bank461 SevenBitmap.checked461), (ofCompact SevenBitmap.row531 SevenBitmap.bank531 SevenBitmap.checked531), (ofCompact SevenBitmap.row1095 SevenBitmap.bank1095 SevenBitmap.checked1095)]

private theorem alignedRows562 :
    localRows562.map SemanticReceipt.core = localKeys562.map (fun c => c % 2^36) := by rfl

private def localPlan562 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide), batch10[11]'(by decide), batch10[40]'(by decide),
  batch10[46]'(by decide), batch13[54]'(by decide), batch18[18]'(by decide), batch18[59]'(by decide), batch29[28]'(by decide), batch31[47]'(by decide),
  batch32[39]'(by decide), batch34[52]'(by decide), batch39[15]'(by decide), batch41[62]'(by decide), batch42[19]'(by decide), batch51[48]'(by decide),
  batch53[25]'(by decide), batch53[35]'(by decide), batch53[49]'(by decide), batch53[55]'(by decide), batch55[52]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys562.contains
  exactCore := true

private def localIndex562 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4434219262503, 3, [0, 3, 4, 9], 19⟩,
  ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4437373379111, 3, [0, 7], 25⟩, ⟨4707956318759, 2, [3, 4, 7, 8, 9], 19⟩, ⟨22025264452135, 3, [3, 4, 7, 9], 19⟩, ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩, ⟨4434168934951, 3, [1, 4, 6, 8], 31⟩,
  ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩, ⟨4435225899559, 3, [0, 4, 6, 7], 30⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4450258285095, 3, [0, 3, 4, 7], 15⟩, ⟨4451332284967, 3, [1, 4, 5, 7], 25⟩, ⟨4437373379111, 3, [0, 6, 7], 33⟩,
  ⟨4450325393959, 2, [0, 3, 4, 6, 7], 24⟩, ⟨4458848219687, 2, [0, 3, 4, 6, 7], 24⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound562 : checkSeedIndex localPlan562 localIndex562 = true :=
  index_of_summary_map localPlan562 (by decide +kernel)

private def localTags562 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 393091095557221401392724311844172221326710821347469557799, 393186895437616924985550156860553574402076123205268934657, 3735513418747962489247067445443885057626442757701043270,
  394240475982283077643719316798102861827396104394665164840, 3735513418747962489246745536482261420725790637691179008, 3831295851576018959288342651324129993837182117846781957, 393282670653546105811661589306397327495548171064544989189,
  3735513418747962489246745536482261419576510792636825619, 394240475982283077643719318303437949598418518672000221224, 1397220687319967574472001900316047614939136
]

private theorem localCoverage562 :
    indexedCliqueCoverage localPlan562 localIndex562 4434152157735 35184088740391 localTags562 = true := by decide +kernel

theorem localCovered562 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152157735 x) (upper : packedSubset x 35184088740391)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan562 localIndex562 localIndexSound562
    localCoverage562 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows562 kept (equal rfl ▸ correct) noClique absent

private def localKeys563 : List Nat := [4434152149527, 4434168926743, 4434219258391, 4434236035607, 4438447116823, 4438463894039, 4438514225687, 4438531002903, 4442742084119, 4442809192983]

private def localRows563 : List SemanticReceipt := [(ofCompact SevenBitmap.row436 SevenBitmap.bank436 SevenBitmap.checked436), (ofCompact SevenBitmap.row680 SevenBitmap.bank680 SevenBitmap.checked680), (ofCompact SevenBitmap.row733 SevenBitmap.bank733 SevenBitmap.checked733), (ofCompact SevenBitmap.row783 SevenBitmap.bank783 SevenBitmap.checked783), (ofCompact SevenBitmap.row908 SevenBitmap.bank908 SevenBitmap.checked908), (ofCompact SevenBitmap.row938 SevenBitmap.bank938 SevenBitmap.checked938), (ofCompact SevenBitmap.row967 SevenBitmap.bank967 SevenBitmap.checked967), (ofCompact SevenBitmap.row992 SevenBitmap.bank992 SevenBitmap.checked992), (ofCompact SevenBitmap.row1082 SevenBitmap.bank1082 SevenBitmap.checked1082), (ofCompact SevenBitmap.row1110 SevenBitmap.bank1110 SevenBitmap.checked1110)]

private theorem alignedRows563 :
    localRows563.map SemanticReceipt.core = localKeys563.map (fun c => c % 2^36) := by rfl

private def localPlan563 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[23]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[58]'(by decide), batch2[16]'(by decide), batch2[37]'(by decide), batch4[23]'(by decide),
  batch4[35]'(by decide), batch8[53]'(by decide), batch9[26]'(by decide), batch10[21]'(by decide), batch11[21]'(by decide), batch11[44]'(by decide),
  batch11[51]'(by decide), batch11[60]'(by decide), batch12[11]'(by decide), batch13[36]'(by decide), batch15[11]'(by decide), batch15[47]'(by decide),
  batch17[6]'(by decide), batch17[35]'(by decide), batch18[58]'(by decide), batch25[33]'(by decide), batch29[8]'(by decide), batch31[46]'(by decide),
  batch31[61]'(by decide), batch33[27]'(by decide), batch34[22]'(by decide), batch37[58]'(by decide), batch39[0]'(by decide), batch39[33]'(by decide),
  batch39[41]'(by decide), batch41[49]'(by decide), batch41[61]'(by decide), batch42[56]'(by decide), batch43[48]'(by decide), batch51[39]'(by decide),
  batch53[51]'(by decide), batch55[43]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys563.contains
  exactCore := true

private def localIndex563 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910250007, 3, [0, 7], 25⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩,
  ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩, ⟨4434152157719, 3, [0, 3, 4, 9], 36⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434185703959, 3, [3, 4, 8, 9], 27⟩, ⟨4435763024407, 3, [4, 7, 8], 26⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩,
  ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩, ⟨4436299633175, 3, [4, 6, 7], 26⟩, ⟨4437943800343, 3, [3, 6, 7, 8], 27⟩, ⟨4442289095191, 3, [4, 6, 7, 8], 31⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩,
  ⟨4451332018711, 3, [3, 4, 7, 9], 24⟩, ⟨4455157219863, 3, [0, 6, 7, 8], 28⟩, ⟨22026338193943, 3, [4, 7, 9], 19⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4434152419863, 3, [4, 7, 8], 30⟩, ⟨4434168934935, 3, [2, 4, 6, 8], 39⟩,
  ⟨4433095447047, 3, [4, 6, 7, 8], 33⟩, ⟨4434202481175, 3, [3, 4, 6, 8], 39⟩, ⟨4434252812823, 3, [3, 4, 6, 8], 27⟩, ⟨4442205475351, 3, [4, 7, 8], 30⟩, ⟨4442742092311, 3, [2, 3, 4, 6], 29⟩, ⟨4442758861335, 3, [4, 6, 7, 8], 39⟩,
  ⟨4442775638551, 3, [3, 4, 6, 8], 33⟩, ⟨4450862264855, 2, [0, 4, 6, 7, 8], 23⟩, ⟨4451332026903, 3, [3, 4, 7], 26⟩, ⟨4451399127575, 3, [3, 4, 6, 7], 30⟩, ⟨4459921953303, 3, [3, 4, 6, 7], 30⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound563 : checkSeedIndex localPlan563 localIndex563 = true :=
  index_of_summary_map localPlan563 (by decide +kernel)

private def localTags563 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516419892426091605634207706669289624787256288458768422, 3831295851576018959288342651302369770657558622391242753, 392324856555754701342147215507127619040962584825341607977,
  4501769958324537076477600872235381652551101162167799848, 394527807204247852841359274681885027504070986462470869018, 4118641688536249953008549040915959535464155373025300500, 3262596424955625980866700500051877112153791156274004012,
  102774549030997577993427900200562382205798657754604568612, 3735513418747962489246745541442559044617866370186088457, 393091094096590517374379241439662542006964523362494775336, 392324866695701453478552500375499818207825010525560442880,
  3448164658739854662753715032651121869914795630483738631, 393182455418569262333862088526576247191022987912122073125, 3735513418747962489246745541437723452017620525992972290, 393091094096590517374379241439643199193850689295699476520,
  3735513418747962489246745536482261420726916606316646400, 393091094096590517374379241439643199193850689295699476520, 4118641688536249953008549040915959535464172922528468992, 394432035001419725157256558095753779924469087966730321964,
  3448164658739854662753715032651046163324477066788671505, 3454101369065524128778017227813872817761648404531777539, 392606253990397082379418389884082980607572092663111880707, 2394559359065967588039922930156141782264143214706888704,
  394240471598068087264056624261188428054577902915239739418, 394910958858375940127681616574114873361786879171098574879, 75761938713610956771357
]

private theorem localCoverage563 :
    indexedCliqueCoverage localPlan563 localIndex563 4434152149527 35184088740375 localTags563 = true := by decide +kernel

theorem localCovered563 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152149527 x) (upper : packedSubset x 35184088740375)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan563 localIndex563 localIndexSound563
    localCoverage563 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows563 kept (equal rfl ▸ correct) noClique absent

private def localKeys564 : List Nat := [4434152149559, 4434168926775, 4434219258423, 4434236035639, 4438447116855, 4438463894071, 4438514225719, 4438531002935]

private def localRows564 : List SemanticReceipt := [(ofCompact SevenBitmap.row440 SevenBitmap.bank440 SevenBitmap.checked440), (ofCompact SevenBitmap.row684 SevenBitmap.bank684 SevenBitmap.checked684), (ofCompact SevenBitmap.row737 SevenBitmap.bank737 SevenBitmap.checked737), (ofCompact SevenBitmap.row787 SevenBitmap.bank787 SevenBitmap.checked787), (ofCompact SevenBitmap.row912 SevenBitmap.bank912 SevenBitmap.checked912), (ofCompact SevenBitmap.row942 SevenBitmap.bank942 SevenBitmap.checked942), (ofCompact SevenBitmap.row971 SevenBitmap.bank971 SevenBitmap.checked971), (ofCompact SevenBitmap.row996 SevenBitmap.bank996 SevenBitmap.checked996)]

private theorem alignedRows564 :
    localRows564.map SemanticReceipt.core = localKeys564.map (fun c => c % 2^36) := by rfl

private def localPlan564 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch4[23]'(by decide), batch4[35]'(by decide),
  batch7[1]'(by decide), batch8[53]'(by decide), batch9[26]'(by decide), batch10[11]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide),
  batch11[60]'(by decide), batch12[11]'(by decide), batch13[36]'(by decide), batch15[11]'(by decide), batch15[47]'(by decide), batch16[5]'(by decide),
  batch16[54]'(by decide), batch18[24]'(by decide), batch18[26]'(by decide), batch25[33]'(by decide), batch29[8]'(by decide), batch31[46]'(by decide),
  batch33[27]'(by decide), batch34[52]'(by decide), batch34[61]'(by decide), batch37[53]'(by decide), batch38[25]'(by decide), batch38[57]'(by decide),
  batch39[0]'(by decide), batch39[33]'(by decide), batch40[37]'(by decide), batch43[48]'(by decide), batch50[58]'(by decide), batch51[39]'(by decide),
  batch53[51]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys564.contains
  exactCore := true

private def localIndex564 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩, ⟨4434152157719, 3, [0, 3, 4, 9], 36⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩,
  ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩, ⟨4436299633175, 3, [4, 6, 7], 26⟩, ⟨4437943800343, 3, [3, 6, 7, 8], 27⟩, ⟨4442289095191, 3, [4, 6, 7, 8], 31⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795147831, 3, [4, 7, 8, 9], 28⟩,
  ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4434152419863, 3, [4, 7, 8], 30⟩, ⟨4434168934935, 3, [2, 4, 6, 8], 39⟩,
  ⟨4434202481175, 3, [3, 4, 6, 8], 39⟩, ⟨4435225899559, 3, [0, 4, 6, 7], 30⟩, ⟨4436299895303, 3, [0, 4, 7], 28⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442238767671, 3, [4, 6, 7, 8], 31⟩, ⟨4442742084151, 3, [4, 7, 8, 9], 21⟩,
  ⟨4442742092311, 3, [2, 3, 4, 6], 29⟩, ⟨4442758861335, 3, [4, 6, 7, 8], 39⟩, ⟨4450795156023, 3, [1, 4, 7, 8], 24⟩, ⟨4459921953303, 3, [3, 4, 6, 7], 30⟩, ⟨4433179071031, 3, [3, 4, 6, 8], 33⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound564 : checkSeedIndex localPlan564 localIndex564 = true :=
  index_of_summary_map localPlan564 (by decide +kernel)

private def localTags564 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516418430924454274643020456389364838819218194929483814, 392324855095009907440174734327371601663702807376057274369, 4501769958324537076477600872235381652551101162167799847,
  394432026232921434042513347290318435685427310785689817097, 4118641688536249953008549040915959535464155373025300499, 3262574502431065677040563692966214549287777925086511148, 3543948553069548484919469991398023400285483958467362852,
  396347657283089176420538888024265137797866066000388489254, 3448164658739854662753715037594419361853262348425826329, 3160818821779622307883597637315734438511806624133287948, 102683200703283946863466832767573605216631361705122988066,
  3543948553069548484986970246691325917989820107896390705, 396347657283089176420538888024265137797866066000388489254, 3543948553069548463693038371237907847348369829843636250, 396347657283089176420538888024265137797866066000388489254,
  3831295851576018959288342646390504111367283844760145945, 392324855094788295507298516799519646956984243366889455657, 3160818821779622307883271846162133367371739830949318661, 392606253990397082400691552180904669781911819267252420642,
  3256601254607680139049467202694132752207197546976907264, 1819864853398274428017488971779703214909858391378821156, 395773015367729774177321009699247143256538656798890590232, 396251917301782303265994346984328668562327164461470650409,
  1397220817128651758367981269290445619007506
]

private theorem localCoverage564 :
    indexedCliqueCoverage localPlan564 localIndex564 4434152149559 35184088740407 localTags564 = true := by decide +kernel

theorem localCovered564 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152149559 x) (upper : packedSubset x 35184088740407)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan564 localIndex564 localIndexSound564
    localCoverage564 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows564 kept (equal rfl ▸ correct) noClique absent

private def localKeys565 : List Nat := [4434152149519, 4434168926735, 4434219258383, 4434236035599, 4438447116815, 4438463894031, 4438514225679, 4438531002895, 4442742084111, 4442809192975]

private def localRows565 : List SemanticReceipt := [(ofCompact SevenBitmap.row435 SevenBitmap.bank435 SevenBitmap.checked435), (ofCompact SevenBitmap.row679 SevenBitmap.bank679 SevenBitmap.checked679), (ofCompact SevenBitmap.row732 SevenBitmap.bank732 SevenBitmap.checked732), (ofCompact SevenBitmap.row782 SevenBitmap.bank782 SevenBitmap.checked782), (ofCompact SevenBitmap.row907 SevenBitmap.bank907 SevenBitmap.checked907), (ofCompact SevenBitmap.row937 SevenBitmap.bank937 SevenBitmap.checked937), (ofCompact SevenBitmap.row966 SevenBitmap.bank966 SevenBitmap.checked966), (ofCompact SevenBitmap.row991 SevenBitmap.bank991 SevenBitmap.checked991), (ofCompact SevenBitmap.row1081 SevenBitmap.bank1081 SevenBitmap.checked1081), (ofCompact SevenBitmap.row1109 SevenBitmap.bank1109 SevenBitmap.checked1109)]

private theorem alignedRows565 :
    localRows565.map SemanticReceipt.core = localKeys565.map (fun c => c % 2^36) := by rfl

private def localPlan565 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch8[7]'(by decide), batch8[52]'(by decide), batch9[15]'(by decide),
  batch9[25]'(by decide), batch10[10]'(by decide), batch10[20]'(by decide), batch12[10]'(by decide), batch12[37]'(by decide), batch16[51]'(by decide),
  batch16[52]'(by decide), batch17[5]'(by decide), batch17[51]'(by decide), batch18[35]'(by decide), batch18[57]'(by decide), batch29[7]'(by decide),
  batch31[45]'(by decide), batch32[40]'(by decide), batch33[26]'(by decide), batch34[21]'(by decide), batch34[46]'(by decide), batch36[50]'(by decide),
  batch38[63]'(by decide), batch39[16]'(by decide), batch39[32]'(by decide), batch39[40]'(by decide), batch40[15]'(by decide), batch41[53]'(by decide),
  batch41[60]'(by decide), batch42[55]'(by decide), batch43[47]'(by decide), batch51[46]'(by decide), batch53[53]'(by decide), batch55[44]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys565.contains
  exactCore := true

private def localIndex565 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433078415887, 3, [2, 3, 4, 9], 27⟩, ⟨4433615540751, 3, [4, 7, 8, 9], 24⟩,
  ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4433111962127, 3, [4, 5, 8, 9], 27⟩, ⟨4435225891343, 3, [2, 4, 7], 25⟩, ⟨4437910249999, 3, [1, 7], 25⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258276879, 3, [4, 7, 8, 9], 21⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨5533126906383, 2, [3, 5, 7, 8, 9], 17⟩, ⟨22025264452111, 3, [6, 7, 9], 19⟩, ⟨4433078678031, 3, [4, 7, 8], 30⟩,
  ⟨4433095193103, 3, [2, 4, 6, 8], 35⟩, ⟨4434185708047, 3, [4, 5, 6, 8], 31⟩, ⟨4433128739343, 3, [3, 4, 6, 8], 33⟩, ⟨4433179070991, 3, [4, 5, 6, 8], 27⟩, ⟨4435225891343, 3, [2, 4, 7, 8], 32⟩, ⟨4437943800335, 3, [3, 6, 7, 8], 27⟩,
  ⟨4441668350479, 3, [2, 3, 4, 6], 31⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4441685119503, 3, [4, 6, 7, 8], 39⟩, ⟨4441701896719, 3, [4, 6, 7, 8], 33⟩, ⟨4446500180495, 3, [3, 4, 6, 7], 31⟩, ⟨4450258276879, 3, [3, 4, 7, 9], 31⟩,
  ⟨4450258285071, 3, [4, 6, 7], 23⟩, ⟨4450325385743, 3, [4, 6, 7, 8], 28⟩, ⟨4458848211471, 3, [4, 5, 6, 7], 24⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound565 : checkSeedIndex localPlan565 localIndex565 = true :=
  index_of_summary_map localPlan565 (by decide +kernel)

private def localTags565 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516428662127249240907617826672912277264998852261773350, 3831295851576018959288342651319294529217978680161079297, 393665778461999255446018579763667201270271085454950072361,
  4501769958324537076477600872235381652551101162167799840, 395006732521902869468302457617359023215963774612002508816, 4118641688536249953008549040915959535464155373025300489, 3262584733254735044163848227054261857485331257124388908,
  105743804447752987462502355648480563271107090522684325924, 3735513418747962489246745541432887896313114568907952143, 392324846325979169025466988125261410789704375994285621288, 393665790063447644913295626598462509729511114112348655630,
  3448164658739854662753715032651121667001736728174858252, 393757186553636053056585583819005815386353368214144417829, 3735513418747962489246745541426843211878749847282585602, 392324846325979169025466988125261410789704375994285621288,
  3735513418747962489246745536482261420728323994085429262, 392324846325979169025466988125261410789704375994285621288, 4118641688536249953008549040915959535464172939708665870, 394815166194456591736839690218752988542241623724983779372,
  3448164658739854662753715032651046163324477032428212246, 3454121830133048251815933325674931133967283259089752069, 392797815933005318486713183262476769237079379838126395397, 2394559359065967588008767326755986136381120166478221326,
  394432040847961499851694458502049340352642389122683437082, 394144715472269498326768130805109482440452319037142073375, 75669701897017664868370
]

private theorem localCoverage565 :
    indexedCliqueCoverage localPlan565 localIndex565 4434152149519 35184088740367 localTags565 = true := by decide +kernel

theorem localCovered565 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152149519 x) (upper : packedSubset x 35184088740367)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan565 localIndex565 localIndexSound565
    localCoverage565 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows565 kept (equal rfl ▸ correct) noClique absent

private def localKeys566 : List Nat := [4434152149551, 4434168926767, 4434219258415, 4434236035631, 4438447116847, 4438463894063, 4438514225711, 4438531002927]

private def localRows566 : List SemanticReceipt := [(ofCompact SevenBitmap.row439 SevenBitmap.bank439 SevenBitmap.checked439), (ofCompact SevenBitmap.row683 SevenBitmap.bank683 SevenBitmap.checked683), (ofCompact SevenBitmap.row736 SevenBitmap.bank736 SevenBitmap.checked736), (ofCompact SevenBitmap.row786 SevenBitmap.bank786 SevenBitmap.checked786), (ofCompact SevenBitmap.row911 SevenBitmap.bank911 SevenBitmap.checked911), (ofCompact SevenBitmap.row941 SevenBitmap.bank941 SevenBitmap.checked941), (ofCompact SevenBitmap.row970 SevenBitmap.bank970 SevenBitmap.checked970), (ofCompact SevenBitmap.row995 SevenBitmap.bank995 SevenBitmap.checked995)]

private theorem alignedRows566 :
    localRows566.map SemanticReceipt.core = localKeys566.map (fun c => c % 2^36) := by rfl

private def localPlan566 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[22]'(by decide), batch8[7]'(by decide),
  batch8[52]'(by decide), batch9[15]'(by decide), batch9[25]'(by decide), batch10[10]'(by decide), batch10[20]'(by decide), batch16[51]'(by decide),
  batch16[52]'(by decide), batch17[36]'(by decide), batch18[24]'(by decide), batch18[26]'(by decide), batch18[35]'(by decide), batch18[52]'(by decide),
  batch29[7]'(by decide), batch31[45]'(by decide), batch32[39]'(by decide), batch33[26]'(by decide), batch34[46]'(by decide), batch36[50]'(by decide),
  batch38[56]'(by decide), batch38[63]'(by decide), batch39[15]'(by decide), batch39[32]'(by decide), batch39[40]'(by decide), batch40[15]'(by decide),
  batch41[53]'(by decide), batch42[50]'(by decide), batch43[47]'(by decide), batch50[57]'(by decide), batch51[46]'(by decide), batch53[7]'(by decide),
  batch53[53]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys566.contains
  exactCore := true

private def localIndex566 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433078415887, 3, [2, 3, 4, 9], 27⟩, ⟨4433615540751, 3, [4, 7, 8, 9], 24⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4433111962127, 3, [4, 5, 8, 9], 27⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4455626981927, 3, [1, 3, 7, 9], 27⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨5533126906383, 2, [3, 5, 7, 8, 9], 17⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩,
  ⟨4433078678031, 3, [4, 7, 8], 30⟩, ⟨4433095193103, 3, [2, 4, 6, 8], 35⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩, ⟨4433128739343, 3, [3, 4, 6, 8], 33⟩, ⟨4435225891343, 3, [2, 4, 7, 8], 32⟩, ⟨4437943800335, 3, [3, 6, 7, 8], 27⟩,
  ⟨4441668342319, 3, [4, 7, 8, 9], 21⟩, ⟨4441668350479, 3, [2, 3, 4, 6], 31⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4441685119503, 3, [4, 6, 7, 8], 39⟩, ⟨4441701896719, 3, [4, 6, 7, 8], 33⟩, ⟨4446500180495, 3, [3, 4, 6, 7], 31⟩,
  ⟨4450258276879, 3, [3, 4, 7, 9], 31⟩, ⟨4450862252591, 3, [1, 6, 7, 8], 27⟩, ⟨4458848211471, 3, [4, 5, 6, 7], 24⟩, ⟨4433179070991, 3, [3, 4, 6, 8], 33⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4450258285071, 3, [3, 4, 7], 28⟩,
  ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound566 : checkSeedIndex localPlan566 localIndex566 = true :=
  index_of_summary_map localPlan566 (by decide +kernel)

private def localTags566 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392612193556913356654628106572195181549756484328469495846, 392324846325754775257573388250705712594132765979862700034, 4501769958324537076477600872235381652551101162167799840,
  395102493031827252966059817407913572500086024395478208529, 4118641688536249953008549040915959535464155373025300502, 3262584732942524951671981414613987393643109388005605420, 3543948553069548484955816069400513435850228622174781476,
  395772983147968900395827215759910686836366369639163691046, 3448164658739854662753715037599255194260899705928093710, 3160818821779622307883597082724641523098060012237361162, 105652422505724705173759475762155990990156826001814061090,
  3543948553069548484935047753474952616610357712817226832, 395772983147968900395827215759910686836366369639163691046, 3543948553069548463693038371245161494501466823299502095, 395772983147968900395827215759910686836366369639163691046,
  3831295851576018959288342646390504222049437136877326350, 392324846325533161283044510028201770389244064328707670057, 3160818821779622307883271846162133256688742139671810059, 392989377875613554615244792859687338987695249107372474402,
  3256601254607680139049467281910206082062365160791871488, 1819864853331370150732888269727289327127811401718366244, 394719420298879561212514323060457563300329462662214254616, 395581434426291571466883838203398254649889574936494084130,
  1396540200471049014467635590831690447327254
]

private theorem localCoverage566 :
    indexedCliqueCoverage localPlan566 localIndex566 4434152149551 35184088740399 localTags566 = true := by decide +kernel

theorem localCovered566 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152149551 x) (upper : packedSubset x 35184088740399)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan566 localIndex566 localIndexSound566
    localCoverage566 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows566 kept (equal rfl ▸ correct) noClique absent

private def localKeys567 : List Nat := [4434152149535, 4434168926751, 4434219258399, 4434236035615, 4438447116831, 4438463894047, 4438514225695, 4438531002911]

private def localRows567 : List SemanticReceipt := [(ofCompact SevenBitmap.row437 SevenBitmap.bank437 SevenBitmap.checked437), (ofCompact SevenBitmap.row681 SevenBitmap.bank681 SevenBitmap.checked681), (ofCompact SevenBitmap.row734 SevenBitmap.bank734 SevenBitmap.checked734), (ofCompact SevenBitmap.row784 SevenBitmap.bank784 SevenBitmap.checked784), (ofCompact SevenBitmap.row909 SevenBitmap.bank909 SevenBitmap.checked909), (ofCompact SevenBitmap.row939 SevenBitmap.bank939 SevenBitmap.checked939), (ofCompact SevenBitmap.row968 SevenBitmap.bank968 SevenBitmap.checked968), (ofCompact SevenBitmap.row993 SevenBitmap.bank993 SevenBitmap.checked993)]

private theorem alignedRows567 :
    localRows567.map SemanticReceipt.core = localKeys567.map (fun c => c % 2^36) := by rfl

private def localPlan567 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[54]'(by decide), batch2[16]'(by decide), batch2[37]'(by decide), batch4[23]'(by decide), batch4[35]'(by decide),
  batch7[0]'(by decide), batch8[52]'(by decide), batch9[25]'(by decide), batch10[10]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide),
  batch11[60]'(by decide), batch12[11]'(by decide), batch13[36]'(by decide), batch15[11]'(by decide), batch15[47]'(by decide), batch17[6]'(by decide),
  batch17[35]'(by decide), batch18[57]'(by decide), batch25[33]'(by decide), batch29[7]'(by decide), batch31[45]'(by decide), batch33[26]'(by decide),
  batch34[46]'(by decide), batch37[52]'(by decide), batch38[24]'(by decide), batch38[55]'(by decide), batch38[63]'(by decide), batch39[32]'(by decide),
  batch40[36]'(by decide), batch42[55]'(by decide), batch43[47]'(by decide), batch50[57]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide),
  batch55[43]'(by decide), batch55[45]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys567.contains
  exactCore := true

private def localIndex567 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433648833055, 3, [4, 5, 8, 9], 27⟩, ⟨4433078415887, 3, [2, 3, 4, 9], 27⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩,
  ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩, ⟨4436299633175, 3, [4, 6, 7], 26⟩, ⟨4437943800343, 3, [3, 6, 7, 8], 27⟩, ⟨4442289095191, 3, [4, 6, 7, 8], 31⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4451332018711, 3, [3, 4, 7, 9], 24⟩,
  ⟨4455157219863, 3, [0, 6, 7, 8], 28⟩, ⟨22025264452111, 3, [6, 7, 9], 19⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433078678031, 3, [4, 7, 8], 30⟩, ⟨4433095193103, 3, [2, 4, 6, 8], 35⟩, ⟨4433128739343, 3, [3, 4, 6, 8], 33⟩,
  ⟨4435225891343, 3, [2, 4, 7, 8], 32⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4442238767647, 3, [4, 6, 7, 8], 31⟩, ⟨4441668342303, 3, [4, 7, 8, 9], 21⟩, ⟨4441668350479, 3, [2, 3, 4, 6], 31⟩, ⟨4441685119503, 3, [4, 6, 7, 8], 39⟩,
  ⟨4450795155999, 3, [1, 4, 7, 8], 32⟩, ⟨4450325385743, 3, [4, 6, 7, 8], 28⟩, ⟨4458848211471, 3, [4, 5, 6, 7], 24⟩, ⟨4433179070991, 3, [3, 4, 6, 8], 33⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound567 : checkSeedIndex localPlan567 localIndex567 = true :=
  index_of_summary_map localPlan567 (by decide +kernel)

private def localTags567 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 393086719754507229743595109283073726288891636734102994981, 392995359801882053236105583616276611746717633292303142914, 4214425582865943753947872057650424778259874019308605440,
  392324878387715934373883249138698361738708459301977522223, 3927078284404075429324747538668223777602414632609452054, 395868740802127774810952757835917123300052305121905475627, 3448164658741250181847467549424742048235114109352542242,
  393086719754507229743595109283073726288891636734102994981, 3256601254607680139049468311876318730605265729712951337, 3065036388862362878398600974121896067507233242271711268, 393180955894962812196090577085393415427884241495148068897,
  3448164658741249501308694637201038666949649590073164879, 393086719754507224299077238548058310874897917825811611685, 3448164658739854662754038763871288035613723463269421097, 393086719754507224299077238548058310874897917825811611685,
  3735513418747962489246745541420798472096271639545253929, 392995373046831228802431557216130855728690364357416648744, 3065036388862362857052744228580632678165149707699294208, 3448164658741248140153265701922296891271425713634410529,
  3160818821779622329042206543569576142284651714333118467, 1730059962378401674158213608965568536086863327418122274, 395772959830956079320500162404755336936763104312841207827, 395581450502118263408220379913483689176020292706387890210,
  92166171414977939609250751483299045463003657015336
]

private theorem localCoverage567 :
    indexedCliqueCoverage localPlan567 localIndex567 4434152149535 35184088740415 localTags567 = true := by decide +kernel

theorem localCovered567 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152149535 x) (upper : packedSubset x 35184088740415)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan567 localIndex567 localIndexSound567
    localCoverage567 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows567 kept (equal rfl ▸ correct) noClique absent

private def localKeys568 : List Nat := [4434152149799, 4434219258663, 4438447117095, 4438514225959, 4442742084391, 4451332018983]

private def localRows568 : List SemanticReceipt := [(ofCompact SevenBitmap.row442 SevenBitmap.bank442 SevenBitmap.checked442), (ofCompact SevenBitmap.row738 SevenBitmap.bank738 SevenBitmap.checked738), (ofCompact SevenBitmap.row913 SevenBitmap.bank913 SevenBitmap.checked913), (ofCompact SevenBitmap.row972 SevenBitmap.bank972 SevenBitmap.checked972), (ofCompact SevenBitmap.row1084 SevenBitmap.bank1084 SevenBitmap.checked1084), (ofCompact SevenBitmap.row1190 SevenBitmap.bank1190 SevenBitmap.checked1190)]

private theorem alignedRows568 :
    localRows568.map SemanticReceipt.core = localKeys568.map (fun c => c % 2^36) := by rfl

private def localPlan568 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide), batch8[46]'(by decide),
  batch8[47]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide),
  batch9[25]'(by decide), batch9[26]'(by decide), batch9[27]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch10[37]'(by decide),
  batch10[62]'(by decide), batch12[5]'(by decide), batch12[6]'(by decide), batch15[21]'(by decide), batch15[44]'(by decide), batch17[2]'(by decide),
  batch17[3]'(by decide), batch17[13]'(by decide), batch17[36]'(by decide), batch17[51]'(by decide), batch18[15]'(by decide), batch18[24]'(by decide),
  batch18[26]'(by decide), batch18[27]'(by decide), batch18[28]'(by decide), batch18[54]'(by decide), batch31[40]'(by decide), batch32[36]'(by decide),
  batch32[37]'(by decide), batch32[38]'(by decide), batch32[58]'(by decide), batch33[41]'(by decide), batch33[48]'(by decide), batch34[47]'(by decide),
  batch35[21]'(by decide), batch35[30]'(by decide), batch36[29]'(by decide), batch36[51]'(by decide), batch38[60]'(by decide), batch38[61]'(by decide),
  batch39[48]'(by decide), batch40[16]'(by decide), batch42[52]'(by decide), batch43[45]'(by decide), batch50[10]'(by decide), batch50[11]'(by decide),
  batch50[59]'(by decide), batch51[24]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide), batch55[52]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys568.contains
  exactCore := true

private def localIndex568 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩,
  ⟨4434152149783, 3, [3, 4, 8, 9], 28⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673831, 3, [3, 5, 7, 9], 23⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩,
  ⟨4435762762519, 3, [0, 4, 8], 26⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4436299629335, 3, [2, 3, 7, 8], 33⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4455626981927, 3, [1, 3, 7, 9], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4709030052647, 3, [3, 4, 7, 9], 18⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩,
  ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4716546245159, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4725136179751, 2, [0, 3, 7, 8, 9], 19⟩, ⟨22025264448295, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩, ⟨4434185703975, 3, [1, 3, 8, 9], 27⟩, ⟨4433112486439, 3, [3, 5, 7, 8], 33⟩, ⟨4434219258647, 3, [3, 4, 6, 8], 27⟩, ⟨4433146040871, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4435225891623, 3, [0, 6, 7], 26⟩,
  ⟨4436333187623, 3, [0, 4, 7], 28⟩, ⟨4435292996391, 2, [1, 3, 4, 5, 6], 26⟩, ⟨4437373899303, 3, [3, 5, 6, 7], 35⟩, ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩, ⟨4441668342543, 3, [3, 4, 7, 8], 33⟩, ⟨4442742084375, 3, [3, 4, 7, 8], 33⟩,
  ⟨4441735447335, 3, [3, 4, 7, 9], 19⟩, ⟨4445963309607, 3, [1, 3, 6, 7], 26⟩, ⟨4450325381927, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4458848207655, 2, [3, 4, 5, 7, 9], 22⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258679, 3, [3, 4, 6, 8], 31⟩,
  ⟨4434252813095, 3, [3, 5, 6, 8], 31⟩, ⟨4436300153383, 3, [0, 3, 4, 5], 30⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound568 : checkSeedIndex localPlan568 localIndex568 = true :=
  index_of_summary_map localPlan568 (by decide +kernel)

private def localTags568 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395479699206261645483628097626118879203312350178423472161, 3454102830546261678099221456283331007196001271120593990, 392703582715575317566351418452356540788982799250756075557,
  4118641688536249953008549040915959536608087373911167033, 397203740703604078340455482354235648432433123661565591596, 4501769958324537076477600872235381652551101162167799809, 397018113919701161057496764150817579455934829921101549601,
  4118641688536249953008549040915959535464155373025300521, 3262612501495953699696332238354688186394722955336548396, 397113894891675692881989188034193607234738237180645539876, 395479699206261645483628097626118879203312350178423472161,
  2969248201774425135201894511943520670765977391403041862, 394719370608647635946046775872313906765744356646268764192, 3448164658739854662753715032651046164481620867845591085, 393378485239967711039059117087945752392719429829964926990,
  3256601254607680139049144342970379946981235082668605548, 394432061308449196411640032752333796285003588542067507236, 2394559359065967566777465551443700792298893733087612946, 3256601346287435085939847022670645994972685534578540570,
  393091107249458534139608165523597660517193459119788785700, 3256601254607680139049144342970379946981235082668605444, 396730803158848512148352594993257428255688550465581416484, 2394559359065967566777465472214329333767915957386285075,
  3256601346265134000464141696221019126689622644089618458, 392995324816630477669571760710548028470296106054745128996, 3448164658739854662753715032651046163324459491512877061, 394144715472046482707870695972399521068745110365377925125,
  4996334536761572831336006357044
]

private theorem localCoverage568 :
    indexedCliqueCoverage localPlan568 localIndex568 4434152149767 35184088740671 localTags568 = true := by decide +kernel

theorem localCovered568 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152149767 x) (upper : packedSubset x 35184088740671)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan568 localIndex568 localIndexSound568
    localCoverage568 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows568 kept (equal rfl ▸ correct) noClique absent

private def localKeys569 : List Nat := [4434152149671, 4434152149927]

private def localRows569 : List SemanticReceipt := [(ofCompact SevenBitmap.row441 SevenBitmap.bank441 SevenBitmap.checked441), (ofCompact SevenBitmap.row443 SevenBitmap.bank443 SevenBitmap.checked443)]

private theorem alignedRows569 :
    localRows569.map SemanticReceipt.core = localKeys569.map (fun c => c % 2^36) := by rfl

private def localPlan569 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide),
  batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[58]'(by decide),
  batch2[1]'(by decide), batch2[7]'(by decide), batch2[22]'(by decide), batch3[55]'(by decide), batch3[61]'(by decide), batch4[15]'(by decide),
  batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide), batch7[2]'(by decide), batch7[52]'(by decide), batch8[45]'(by decide),
  batch8[47]'(by decide), batch8[50]'(by decide), batch9[13]'(by decide), batch9[26]'(by decide), batch9[27]'(by decide), batch10[52]'(by decide),
  batch10[55]'(by decide), batch11[57]'(by decide), batch12[11]'(by decide), batch14[24]'(by decide), batch15[21]'(by decide), batch15[47]'(by decide),
  batch15[59]'(by decide), batch16[6]'(by decide), batch16[55]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide), batch18[54]'(by decide),
  batch18[59]'(by decide), batch27[51]'(by decide), batch27[60]'(by decide), batch28[0]'(by decide), batch28[3]'(by decide), batch29[5]'(by decide),
  batch31[36]'(by decide), batch32[29]'(by decide), batch32[35]'(by decide), batch32[37]'(by decide), batch32[58]'(by decide), batch33[38]'(by decide),
  batch33[40]'(by decide), batch33[41]'(by decide), batch33[48]'(by decide), batch34[43]'(by decide), batch36[13]'(by decide), batch36[14]'(by decide),
  batch36[29]'(by decide), batch36[51]'(by decide), batch38[40]'(by decide), batch38[50]'(by decide), batch38[59]'(by decide), batch40[16]'(by decide),
  batch41[50]'(by decide), batch44[7]'(by decide), batch49[42]'(by decide), batch50[8]'(by decide), batch50[9]'(by decide), batch50[54]'(by decide),
  batch51[63]'(by decide), batch52[29]'(by decide), batch53[27]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide), batch55[43]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys569.contains
  exactCore := true

private def localIndex569 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩,
  ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088519, 3, [3, 5, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4433682387599, 3, [3, 4, 6, 8], 27⟩, ⟨4434152149655, 3, [3, 4, 8, 9], 18⟩,
  ⟨4434152149783, 3, [3, 4, 8, 9], 28⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673831, 3, [3, 5, 7, 9], 23⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩, ⟨4436299633175, 3, [4, 6, 7], 26⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩,
  ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795147927, 2, [3, 4, 7, 8, 9], 21⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨22025264448295, 2, [3, 4, 5, 7, 9], 14⟩,
  ⟨22025264452135, 3, [3, 4, 7, 9], 19⟩, ⟨4433715942039, 3, [3, 4, 5, 6, 8], 39⟩, ⟨4434152149687, 3, [3, 4, 8, 9], 28⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152157847, 3, [0, 3, 4, 8], 33⟩, ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩,
  ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434185700007, 3, [3, 5, 8, 9], 31⟩, ⟨4434185704087, 3, [3, 5, 6, 8], 27⟩, ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩, ⟨4433112486439, 3, [3, 5, 7, 8], 33⟩, ⟨4434219254439, 3, [1, 3, 8, 9], 25⟩,
  ⟨4434219258519, 3, [3, 4, 8, 9], 21⟩, ⟨4434219258647, 3, [3, 4, 6, 8], 27⟩, ⟨4433146040871, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4438447116951, 3, [3, 7, 8, 9], 21⟩, ⟨4438447112871, 3, [3, 7, 8, 9], 31⟩,
  ⟨4437373899303, 3, [3, 5, 6, 7], 35⟩, ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩, ⟨4442272322199, 2, [3, 4, 6, 7, 8], 24⟩, ⟨4442742080167, 3, [3, 7, 8, 9], 31⟩, ⟨4442742084247, 3, [3, 4, 6, 7], 29⟩, ⟨4445963309607, 3, [1, 3, 6, 7], 26⟩,
  ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4709030052519, 3, [3, 7, 8, 9], 24⟩, ⟨4434185704119, 3, [3, 5, 6, 8], 39⟩, ⟨4434219258511, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258551, 3, [3, 4, 6, 8], 31⟩, ⟨4434252808871, 3, [3, 5, 6, 8], 31⟩,
  ⟨4438514221735, 3, [3, 6, 7, 8], 31⟩, ⟨4442809189031, 3, [3, 6, 7, 8], 31⟩, ⟨4455626986135, 3, [3, 4, 7, 8], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound569 : checkSeedIndex localPlan569 localIndex569 = true :=
  index_of_summary_map localPlan569 (by decide +kernel)

private def localTags569 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 4501769958324537076477600872235381652551101162167795744, 398353112268645570645308948210703065015999902687187832874, 3065036480898945720744259141355065263966482479477559306,
  3065036388863767564180600841263433170318238405271617569, 398167542573559019882462278726699506443793495041553596449, 395000778273000033720603307114005263535343602577686597689, 1245160026810517030409418680343299395781399627841015818,
  3639730985919905678927973802494165374348972149657763858, 3256601346666539587729854360518949670444040769490059303, 3256601254607680160348271372527808105232300153994805284, 3639730985919905678928300702852996946282085189660508196,
  394910960319922184372174706017195365764360736191042883638, 3256601254607680139049144342970379946981235082939731984, 395677231473422392010621151151773027013923159310009630756, 1819864762097626364566894742825343683714731604015714333,
  395485628608969003393254379920000665626827314471376584728, 393953130145367455301954931228918177458112639549852221473, 3256601254607680139049144342970379946981235082936979461, 395485628608969003393254379920000741204284249558990651428,
  2298771080231360411963573924201816618362432727906848775, 3166806684820087181141166970369945046623841905922408473, 392803774565901537780179865276354263281186376590563737634, 2490341791983227017628437837943083635804101224978911236,
  4214425582865943753947872057650424778259874019039772703, 3448164750821017919345930653608175340562124529023385647, 393282731945804852589337359007492480794987753099607281727, 393282726099798303265725686192753073801220087038203203650,
  2394559451057953363752754177426515565603244348255899688, 397784447918910517976629000907424080402001695167540559898, 2490341791983227017628437837893593974092522031343210552, 2975240273454745499347652050448108933855704055235477535,
  1724076483106915354918523512103072453812068694018101303, 393091105787732502344514012708990433129251004137352986643, 1819864762099019842132273996850984154377514393163665441, 395485628608969003393254379920000665626827314471376584728,
  1819864762097626385834539506259914543860588966413009222, 395485628608768296686467604311726844162373479217822760984, 26563313361872859801984020896271535898950
]

private theorem localCoverage569 :
    indexedCliqueCoverage localPlan569 localIndex569 4434152149639 35184088740799 localTags569 = true := by decide +kernel

theorem localCovered569 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152149639 x) (upper : packedSubset x 35184088740799)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan569 localIndex569 localIndexSound569
    localCoverage569 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows569 kept (equal rfl ▸ correct) noClique absent

private def localKeys570 : List Nat := []

private def localRows570 : List SemanticReceipt := []

private theorem alignedRows570 :
    localRows570.map SemanticReceipt.core = localKeys570.map (fun c => c % 2^36) := by rfl

private def localPlan570 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[1]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[1]'(by decide), batch2[51]'(by decide),
  batch2[55]'(by decide), batch3[56]'(by decide), batch5[60]'(by decide), batch8[44]'(by decide), batch8[46]'(by decide), batch8[48]'(by decide),
  batch8[49]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[20]'(by decide), batch9[25]'(by decide), batch9[26]'(by decide),
  batch10[0]'(by decide), batch10[1]'(by decide), batch10[14]'(by decide), batch10[36]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide),
  batch12[5]'(by decide), batch13[51]'(by decide), batch15[12]'(by decide), batch15[21]'(by decide), batch15[44]'(by decide), batch15[47]'(by decide),
  batch15[60]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[51]'(by decide), batch25[26]'(by decide), batch26[59]'(by decide),
  batch27[59]'(by decide), batch28[2]'(by decide), batch31[39]'(by decide), batch32[34]'(by decide), batch32[58]'(by decide), batch33[48]'(by decide),
  batch34[46]'(by decide), batch36[29]'(by decide), batch36[46]'(by decide), batch37[25]'(by decide), batch38[58]'(by decide), batch40[11]'(by decide),
  batch41[54]'(by decide), batch44[6]'(by decide), batch50[6]'(by decide), batch50[7]'(by decide), batch50[10]'(by decide), batch50[52]'(by decide),
  batch53[49]'(by decide), batch53[52]'(by decide), batch55[44]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys570.contains
  exactCore := true

private def localIndex570 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4434152145511, 3, [3, 4, 5, 9], 19⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩,
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4434152149583, 3, [3, 4, 8, 9], 21⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669799, 3, [3, 4, 5, 9], 25⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437373370983, 3, [3, 7, 8, 9], 27⟩, ⟨4441668338279, 3, [3, 7, 8, 9], 31⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4433682387543, 3, [3, 4, 6, 8], 27⟩,
  ⟨4433078407791, 3, [3, 4, 8, 9], 27⟩, ⟨4434152157775, 3, [2, 3, 4, 8], 33⟩, ⟨4433632055887, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩, ⟨4433112486439, 3, [3, 5, 7, 8], 33⟩, ⟨4433146040871, 2, [3, 5, 6, 7, 8], 27⟩,
  ⟨4435225891343, 3, [2, 4, 7, 8], 32⟩, ⟨4437373899303, 3, [3, 5, 6, 7], 35⟩, ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4442205213271, 3, [3, 4, 7, 8], 31⟩, ⟨4441668342351, 3, [3, 4, 6, 7], 33⟩, ⟨4445963305575, 3, [3, 7, 8], 26⟩,
  ⟨4450258276943, 3, [3, 4, 7, 8], 33⟩, ⟨4707956310631, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4434219258455, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258479, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4434252808807, 3, [3, 5, 6, 8], 31⟩,
  ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound570 : checkSeedIndex localPlan570 localIndex570 = true :=
  index_of_summary_map localPlan570 (by decide +kernel)

private def localTags570 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 3262584732987127463160178598167221757350444284686434336, 394527875894982294837290062585487825497222076011562795044, 3448164750040489114852520169297995356292010063339065365,
  3065036388862362857053068667953276586919982708029526036, 394048960808173257850741448438734645838307431669943107617, 3160818821779622307883271846162057882137265992821837838, 395198274002952965037027537289409236980084004030955913250,
  2298771080231360433236414391317999899067449215538303005, 3166824223330351546354243717418793099275402722902933529, 392995336508554379801443837421336589081126807903240716322, 3160818821779622307883271846162057882137265992552943622,
  392612200840626285079845638067056634877101914152717516834, 392612200840626285079845638062087873887029946511262748705, 395485621302508953804775314546264645596877320209646489633, 2298771080231360433397376069300346268722035150069567536,
  3166825684854290303181387588736668117064730990083702809, 393570020875100459945827632565048045907573960087433379874, 3256601254607680139049144342970379946981235082668609547, 395102536876587846432306951877882589350268498114290974756,
  4405931987586821124263501677833461892489264623697137686, 3543948553069548463693038366298161444731910337900707853, 392516444714827700247036979479956775478032706637283131430, 394527837804595879046677016899873367563247493109411549215,
  394234530502568482428546510596358097330820484946045370394, 3160818821779622307883271851112685318114694971466387458, 393665804769898469736067890485106623913978869387494686754, 3256601254607680139049144342970379946981235082668609547,
  395006755905283728378659555188685695026292326919154499620, 2394559359065967566777465392983749060096099144910901270, 3256601346242835637236987222790192824410695808631898138, 392899540922434586298129419827808669650757100530773065764,
  3256601254607680139049144342970379946981235082668605444, 396730816312497054299081877169962454328747187997411770404, 1819864762097626364945929798966605075321184530365419544, 396635032417453735290665298905032822735063180853512831000,
  393857352097356531125678426890971695923853602061298040865, 330981314567
]

private theorem localCoverage570 :
    indexedCliqueCoverage localPlan570 localIndex570 4434152149575 35184088740735 localTags570 = true := by decide +kernel

theorem localCovered570 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152149575 x) (upper : packedSubset x 35184088740735)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan570 localIndex570 localIndexSound570
    localCoverage570 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows570 kept (equal rfl ▸ correct) noClique absent

private def localKeys571 : List Nat := []

private def localRows571 : List SemanticReceipt := []

private theorem alignedRows571 :
    localRows571.map SemanticReceipt.core = localKeys571.map (fun c => c % 2^36) := by rfl

private def localPlan571 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[1]'(by decide),
  batch1[4]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[51]'(by decide), batch2[55]'(by decide),
  batch3[55]'(by decide), batch3[56]'(by decide), batch4[15]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch7[2]'(by decide),
  batch8[48]'(by decide), batch9[10]'(by decide), batch9[20]'(by decide), batch9[26]'(by decide), batch10[0]'(by decide), batch10[14]'(by decide),
  batch10[36]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch13[51]'(by decide), batch14[24]'(by decide),
  batch15[12]'(by decide), batch15[21]'(by decide), batch15[47]'(by decide), batch15[59]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide),
  batch25[26]'(by decide), batch32[58]'(by decide), batch33[48]'(by decide), batch36[29]'(by decide), batch36[46]'(by decide), batch37[25]'(by decide),
  batch40[11]'(by decide), batch44[6]'(by decide), batch50[6]'(by decide), batch50[7]'(by decide), batch50[8]'(by decide), batch50[52]'(by decide),
  batch53[49]'(by decide), batch53[52]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys571.contains
  exactCore := true

private def localIndex571 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4434152145511, 3, [3, 4, 5, 9], 19⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669799, 3, [3, 4, 5, 9], 25⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩,
  ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437373370983, 3, [3, 7, 8, 9], 27⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩,
  ⟨4441668338279, 3, [3, 7, 8, 9], 31⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩,
  ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4433112486439, 3, [3, 5, 7, 8], 33⟩, ⟨4433146040871, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4437373899303, 3, [3, 5, 6, 7], 35⟩, ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4442205213271, 3, [3, 4, 7, 8], 31⟩,
  ⟨4445963305575, 3, [3, 7, 8], 26⟩, ⟨4707956310631, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4434219258455, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258479, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258511, 3, [3, 4, 6, 8], 31⟩, ⟨4434252808807, 3, [3, 5, 6, 8], 31⟩,
  ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩
]

private theorem localIndexSound571 : checkSeedIndex localPlan571 localIndex571 = true :=
  index_of_summary_map localPlan571 (by decide +kernel)

private def localTags571 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 393186943758493904352679194202740975841853334647608508448, 395677192013501208422956988900800434921213604175280214051, 394521873416479443452366323668020867511372864503150219306,
  2304761867434752308941537122936039695239412078086393865, 396060348051911191763946447808523524197730036128050446361, 2394559359065967566777140795215226340018168126245310491, 3256601346153634017572332810118716376140220057400573978,
  393378454548054206254847354474328918495161123485059252260, 393276720789525908754950166708461165703772503348218036237, 396539244139355064318125979707889133322829683117558665216, 2394559359065967566777140790246541073825274810038423588,
  3256601345886015887607596128896590238403244690325307418, 392516411191144661163114831339576215559988029619943047204, 392414692047788846272123596505689116787986962591989760013, 396634997342061161661439969454125901364145340684914069512,
  5625290283545150063973587226641
]

private theorem localCoverage571 :
    indexedCliqueCoverage localPlan571 localIndex571 4434152149703 35184088740863 localTags571 = true := by decide +kernel

theorem localCovered571 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152149703 x) (upper : packedSubset x 35184088740863)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan571 localIndex571 localIndexSound571
    localCoverage571 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows571 kept (equal rfl ▸ correct) noClique absent

private def localKeys572 : List Nat := []

private def localRows572 : List SemanticReceipt := []

private theorem alignedRows572 :
    localRows572.map SemanticReceipt.core = localKeys572.map (fun c => c % 2^36) := by rfl

private def localPlan572 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group6_sharedEarTable
  accepted := localKeys572.contains
  exactCore := true

private def localIndex572 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound572 : checkSeedIndex localPlan572 localIndex572 = true :=
  index_of_summary_map localPlan572 (by decide +kernel)

private def localTags572 : Array Nat :=
  #[
  45
]

private theorem localCoverage572 :
    indexedCliqueCoverage localPlan572 localIndex572 4434152147463 35184088738815 localTags572 = true := by decide +kernel

theorem localCovered572 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152147463 x) (upper : packedSubset x 35184088738815)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan572 localIndex572 localIndexSound572
    localCoverage572 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows572 kept (equal rfl ▸ correct) noClique absent

private def localKeys573 : List Nat := [4434152151591, 4434168928807, 4434219260455, 4434236037671, 4438447118887, 4438463896103, 4438514227751, 4438531004967]

private def localRows573 : List SemanticReceipt := [(ofCompact SevenBitmap.row451 SevenBitmap.bank451 SevenBitmap.checked451), (ofCompact SevenBitmap.row692 SevenBitmap.bank692 SevenBitmap.checked692), (ofCompact SevenBitmap.row746 SevenBitmap.bank746 SevenBitmap.checked746), (ofCompact SevenBitmap.row795 SevenBitmap.bank795 SevenBitmap.checked795), (ofCompact SevenBitmap.row921 SevenBitmap.bank921 SevenBitmap.checked921), (ofCompact SevenBitmap.row950 SevenBitmap.bank950 SevenBitmap.checked950), (ofCompact SevenBitmap.row980 SevenBitmap.bank980 SevenBitmap.checked980), (ofCompact SevenBitmap.row1004 SevenBitmap.bank1004 SevenBitmap.checked1004)]

private theorem alignedRows573 :
    localRows573.map SemanticReceipt.core = localKeys573.map (fun c => c % 2^36) := by rfl

private def localPlan573 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide), batch3[58]'(by decide), batch6[26]'(by decide),
  batch10[46]'(by decide), batch16[50]'(by decide), batch17[12]'(by decide), batch17[13]'(by decide), batch17[36]'(by decide), batch18[24]'(by decide),
  batch18[26]'(by decide), batch18[59]'(by decide), batch28[4]'(by decide), batch29[27]'(by decide), batch31[47]'(by decide), batch32[38]'(by decide),
  batch32[39]'(by decide), batch34[36]'(by decide), batch34[38]'(by decide), batch34[48]'(by decide), batch34[52]'(by decide), batch35[13]'(by decide),
  batch35[32]'(by decide), batch36[51]'(by decide), batch37[54]'(by decide), batch39[34]'(by decide), batch40[16]'(by decide), batch41[55]'(by decide),
  batch43[28]'(by decide), batch44[8]'(by decide), batch47[49]'(by decide), batch50[0]'(by decide), batch50[60]'(by decide), batch51[37]'(by decide),
  batch51[48]'(by decide), batch52[28]'(by decide), batch53[8]'(by decide), batch53[23]'(by decide), batch53[49]'(by decide), batch53[55]'(by decide),
  batch55[52]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys573.contains
  exactCore := true

private def localIndex573 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433615538727, 3, [4, 7, 8, 9], 24⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4450811922951, 3, [3, 4], 25⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4455626981927, 3, [1, 3, 7, 9], 27⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩,
  ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨22025264452135, 3, [3, 4, 7, 9], 19⟩, ⟨4434152155687, 3, [0, 3, 4, 9], 36⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434168934951, 3, [1, 4, 6, 8], 31⟩, ⟨4434185703975, 3, [1, 3, 8, 9], 27⟩,
  ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩, ⟨4435763022375, 3, [4, 7, 8], 30⟩, ⟨4435796314663, 2, [1, 3, 4, 6, 8], 26⟩, ⟨4436299631143, 3, [4, 6, 7], 26⟩, ⟨4435225899559, 3, [0, 4, 6, 7], 30⟩, ⟨4435242668583, 2, [0, 4, 6, 7, 8], 26⟩,
  ⟨4435293000231, 3, [0, 4, 6, 7], 30⟩, ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩, ⟨4442205473319, 3, [4, 7, 8], 26⟩, ⟨4441685119527, 3, [4, 6, 7, 8], 31⟩, ⟨4445963309607, 3, [1, 3, 6, 7], 26⟩, ⟨4451332016679, 3, [3, 4, 7, 9], 24⟩,
  ⟨4454620348967, 3, [0, 6, 7, 8], 28⟩, ⟨4707956312615, 3, [3, 7, 8, 9], 30⟩, ⟨4434152417831, 3, [4, 7, 8], 30⟩, ⟨4434202479143, 3, [3, 4, 6, 8], 39⟩, ⟨4434252810791, 3, [3, 4, 6, 8], 27⟩, ⟨4437910252071, 3, [1, 3, 6, 7], 26⟩,
  ⟨4437373379111, 3, [0, 6, 7], 33⟩, ⟨4442775636519, 3, [3, 4, 6, 8], 33⟩, ⟨4451332024871, 3, [3, 4, 7], 26⟩, ⟨4451399125543, 3, [3, 4, 6, 7], 30⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩,
  ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound573 : checkSeedIndex localPlan573 localIndex573 = true :=
  index_of_summary_map localPlan573 (by decide +kernel)

private def localTags573 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671292421, 104881762552434286765953929743120412753956427778545221668, 3448164658739960171394472009770313389254528524120887299, 392607830974749954229085659880917745888627839769025839141,
  3160818821781014424329892850568983239341117557229490217, 104790387917981093367321232744644611209239206621855612962, 3543948553069548465302975549743320471963555882204333127, 396251926003777373207809176299146660767211428409791414310,
  3448164658739854662753715037601673027453103415593799691, 2969248110029149520174871308961273615075126688633327633, 4501769958324537076477600872235381652551101162167795744, 3256601345841414397168999602589369453317734349832327181,
  106988976074160905226060857386518407639658626502063620132, 3256601254607680160301540066894696512554807360999723050, 104881762552434286765953929743120412753956427778545221668, 3639730985919905678928297929829832246630378501116071978,
  393378495470567348007949309266437885705436772405300690983, 2969248110027757063384221694250879302548714420795609128, 3256601345819111270014344884808942934071600801994833952, 3065036388863750209504692416096023287544557073913348132,
  393761566740923069665025620325758827986926115005636149281, 392324865234199816147649582171814985490390740626721406994, 395964521773586616172993486406290661304139908304476704806, 6008324687828086806087120672347618716737975150182742
]

private theorem localCoverage573 :
    indexedCliqueCoverage localPlan573 localIndex573 4434152151559 35184088742439 localTags573 = true := by decide +kernel

theorem localCovered573 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152151559 x) (upper : packedSubset x 35184088742439)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan573 localIndex573 localIndexSound573
    localCoverage573 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows573 kept (equal rfl ▸ correct) noClique absent

private def localKeys574 : List Nat := [4434152151607, 4434168928823, 4434219260471, 4434236037687, 4438447118903, 4438463896119, 4438514227767, 4438531004983]

private def localRows574 : List SemanticReceipt := [(ofCompact SevenBitmap.row453 SevenBitmap.bank453 SevenBitmap.checked453), (ofCompact SevenBitmap.row694 SevenBitmap.bank694 SevenBitmap.checked694), (ofCompact SevenBitmap.row748 SevenBitmap.bank748 SevenBitmap.checked748), (ofCompact SevenBitmap.row797 SevenBitmap.bank797 SevenBitmap.checked797), (ofCompact SevenBitmap.row923 SevenBitmap.bank923 SevenBitmap.checked923), (ofCompact SevenBitmap.row952 SevenBitmap.bank952 SevenBitmap.checked952), (ofCompact SevenBitmap.row982 SevenBitmap.bank982 SevenBitmap.checked982), (ofCompact SevenBitmap.row1006 SevenBitmap.bank1006 SevenBitmap.checked1006)]

private theorem alignedRows574 :
    localRows574.map SemanticReceipt.core = localKeys574.map (fun c => c % 2^36) := by rfl

private def localPlan574 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[26]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch4[12]'(by decide), batch4[35]'(by decide),
  batch6[26]'(by decide), batch7[1]'(by decide), batch11[43]'(by decide), batch11[51]'(by decide), batch11[59]'(by decide), batch13[35]'(by decide),
  batch14[62]'(by decide), batch15[46]'(by decide), batch15[47]'(by decide), batch16[0]'(by decide), batch16[54]'(by decide), batch18[24]'(by decide),
  batch18[26]'(by decide), batch26[48]'(by decide), batch34[30]'(by decide), batch37[53]'(by decide), batch38[22]'(by decide), batch44[8]'(by decide),
  batch47[14]'(by decide), batch53[51]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys574.contains
  exactCore := true

private def localIndex574 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910503959, 3, [2, 7, 8, 9], 27⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩, ⟨4433616065047, 3, [4, 5, 7, 8], 33⟩,
  ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩, ⟨4435779537431, 2, [0, 4, 6, 7, 8], 25⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829869079, 3, [0, 4, 6, 7], 30⟩, ⟨4437943798295, 3, [2, 3, 5, 8], 39⟩,
  ⟨4442221988375, 3, [4, 6, 7, 8], 31⟩, ⟨4446500178455, 3, [2, 3, 6, 7], 26⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795145783, 3, [4, 7, 8, 9], 28⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩,
  ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4433665608247, 3, [3, 4, 6, 8], 33⟩, ⟨4435762764311, 3, [0, 4, 7, 8], 32⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442238765623, 3, [4, 6, 7, 8], 31⟩, ⟨4707956312615, 3, [3, 7, 8, 9], 30⟩,
  ⟨4433715939895, 3, [3, 4, 6, 8], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound574 : checkSeedIndex localPlan574 localIndex574 = true :=
  index_of_summary_map localPlan574 (by decide +kernel)

private def localTags574 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671226885, 102774549030618465325052879607156274995163635609002901540, 3448164658739960171394471375945013275141516496782430216, 393086674447265143939932324916440889403672209285217386533,
  3160818821781016125694996783547785291573141028296200223, 102683200703283946863466832767573605216631361705122988066, 3543948553069548465302974202864557120730640016313156657, 395294066598743877830417524443099300234128182853887262758,
  3448164658739854662753715037592001473319981992703889431, 3160818821779622307883596845031691388887280359355453453, 102683200703283946863466832767573605216631361705122988066, 3543948553069548484888316606379164193055621929744466993,
  395294066598743877830417524443099300234128182853887262758, 3543948553069548463693038371235489921922164276656017432, 395294066598743877830417524443099300234128182853887262758, 3831295851576018959288342646390504056027051623631491095,
  392324855094743690273795419422913477423318264894427168809, 3160818821779622307883271846162133293583356152637427734, 392510473019092964347013001710555357566344850460670951458, 3256601254607680139049467123458716646131684035260583936,
  137472744467536486442138952120362451763226155810852
]

private theorem localCoverage574 :
    indexedCliqueCoverage localPlan574 localIndex574 4434152151575 35184088742455 localTags574 = true := by decide +kernel

theorem localCovered574 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152151575 x) (upper : packedSubset x 35184088742455)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan574 localIndex574 localIndexSound574
    localCoverage574 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows574 kept (equal rfl ▸ correct) noClique absent

private def localKeys575 : List Nat := [4434152151567, 4434168928783, 4434219260431, 4434236037647, 4438447118863, 4438463896079, 4438514227727, 4438531004943]

private def localRows575 : List SemanticReceipt := [(ofCompact SevenBitmap.row450 SevenBitmap.bank450 SevenBitmap.checked450), (ofCompact SevenBitmap.row691 SevenBitmap.bank691 SevenBitmap.checked691), (ofCompact SevenBitmap.row745 SevenBitmap.bank745 SevenBitmap.checked745), (ofCompact SevenBitmap.row794 SevenBitmap.bank794 SevenBitmap.checked794), (ofCompact SevenBitmap.row920 SevenBitmap.bank920 SevenBitmap.checked920), (ofCompact SevenBitmap.row949 SevenBitmap.bank949 SevenBitmap.checked949), (ofCompact SevenBitmap.row979 SevenBitmap.bank979 SevenBitmap.checked979), (ofCompact SevenBitmap.row1003 SevenBitmap.bank1003 SevenBitmap.checked1003)]

private theorem alignedRows575 :
    localRows575.map SemanticReceipt.core = localKeys575.map (fun c => c % 2^36) := by rfl

private def localPlan575 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[11]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide),
  batch2[8]'(by decide), batch2[14]'(by decide), batch4[0]'(by decide), batch6[5]'(by decide), batch6[26]'(by decide), batch8[7]'(by decide),
  batch13[34]'(by decide), batch14[28]'(by decide), batch14[61]'(by decide), batch15[2]'(by decide), batch16[50]'(by decide), batch16[51]'(by decide),
  batch16[52]'(by decide), batch16[57]'(by decide), batch17[51]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch18[47]'(by decide),
  batch25[32]'(by decide), batch26[47]'(by decide), batch34[27]'(by decide), batch37[56]'(by decide), batch40[15]'(by decide), batch40[33]'(by decide),
  batch47[13]'(by decide), batch51[46]'(by decide), batch52[43]'(by decide), batch53[53]'(by decide), batch55[44]'(by decide), batch55[45]'(by decide)
]
  ears := group6_sharedEarTable
  accepted := localKeys575.contains
  exactCore := true

private def localIndex575 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615284751, 3, [1, 3, 4, 9], 27⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩,
  ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨4433615546895, 3, [4, 7, 8], 30⟩, ⟨4433632061967, 3, [1, 4, 6, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4442205219343, 3, [1, 3, 4, 6], 31⟩, ⟨4442221988367, 3, [4, 6, 7, 8], 39⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450811922951, 3, [3, 4], 25⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨22025801320975, 3, [6, 7, 9], 19⟩,
  ⟨4433648839183, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205473295, 3, [4, 7, 8], 30⟩, ⟨4446500180495, 3, [3, 4, 6, 7], 31⟩, ⟨4450795145743, 3, [3, 4, 7, 9], 31⟩,
  ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4450795153935, 3, [3, 4, 7], 28⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound575 : checkSeedIndex localPlan575 localIndex575 = true :=
  index_of_summary_map localPlan575 (by decide +kernel)

private def localTags575 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392899540855330622808310205031991571636305239859651870758, 3639730985919905678927998368163082382626458262426619909, 392803797949949010533154742652744755251375478204485074983,
  3448164658739854662754039556160167009884093586091544580, 392990938783203111009382978751999905038166250675430096933, 3735513418747962489246745536857103761311093023610048545, 392708018440727369692395409613007686778416504009176711208,
  394240468583764166580665415715219712091954168903410847764, 3448164658739854662753715032651121833023559244222238738, 392990938783203111009382978751999905038166250675430096933, 3735513418747962489246745541412336194278783532774264865,
  392708019902229007023298327816692519494699523665109254184, 3735513418747962489246745536482261420729449842452992020, 392708018440727369692395409613007686778416504009176711208, 4118641688536249953008549040915959535464172888169386004,
  393665803307973105656002428840147488085182870483349995564, 3448164658739854662753715032651046163324477015248670746, 3454130599053669256439320055220202520893375549361360897, 392414692047788846272123596505689192088749773555754209281,
  2394559359065967587987998377016005849000808022335950868, 394815195424467048498657377987776997624954402168582897690, 394623626174752032685051382602288836842564476252706570271, 324681972699650217945090591166473
]

private theorem localCoverage575 :
    indexedCliqueCoverage localPlan575 localIndex575 4434152151567 35184088742415 localTags575 = true := by decide +kernel

theorem localCovered575 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152151567 x) (upper : packedSubset x 35184088742415)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan575 localIndex575 localIndexSound575
    localCoverage575 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows575 kept (equal rfl ▸ correct) noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end
