module
import all RamseyC11.SevenEdgeEars.Part07
import all RamseyC11.SevenEdgeEars.Part01
import all RamseyC11.SevenEdgeEars.Part02
import all RamseyC11.SevenEdgeEars.Part03

import all RamseyC11.SevenEdgeEars.Part08Segment002


section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def group7_sharedEarTable : Array Nat := #[
  15446009154, 15443060034, 15476483394, 15441831234, 15439587234, 15443056194, 15446009153, 15443060033, 15476483393,
  15441831233, 15443056193, 15693355074, 15693355073, 9757566817, 9757555297, 15389468513, 15389456993, 15695701314,
  15439587233, 15194350914, 15194350913, 10899383617, 14049323154, 14049507474, 14049376914, 14049388434, 14051604114,
  14051419794, 15693334674, 14103831954, 14100882834, 11151041857, 11148092737, 11181516097, 11146863937, 11144619937,
  11148088897, 14300981394, 14301165714, 14623982994, 14671168914, 14584096914, 14052534114, 14052522594, 15389468514,
  15389456994, 14052534113, 14052522593, 11094501217, 11094489697, 14938359954, 14049323393, 9754356097
]

private def localKeys576 : List Nat := [4434152151599, 4434168928815, 4434219260463, 4434236037679, 4438447118895, 4438463896111, 4438514227759, 4438531004975]

private def localRows576 : List SemanticReceipt := [(ofCompact SevenBitmap.row452 SevenBitmap.bank452 SevenBitmap.checked452), (ofCompact SevenBitmap.row693 SevenBitmap.bank693 SevenBitmap.checked693), (ofCompact SevenBitmap.row747 SevenBitmap.bank747 SevenBitmap.checked747), (ofCompact SevenBitmap.row796 SevenBitmap.bank796 SevenBitmap.checked796), (ofCompact SevenBitmap.row922 SevenBitmap.bank922 SevenBitmap.checked922), (ofCompact SevenBitmap.row951 SevenBitmap.bank951 SevenBitmap.checked951), (ofCompact SevenBitmap.row981 SevenBitmap.bank981 SevenBitmap.checked981), (ofCompact SevenBitmap.row1005 SevenBitmap.bank1005 SevenBitmap.checked1005)]

private theorem alignedRows576 :
    localRows576.map SemanticReceipt.core = localKeys576.map (fun c => c % 2^36) := by rfl

private def localPlan576 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[11]'(by decide), batch0[23]'(by decide), batch0[27]'(by decide), batch0[48]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide),
  batch2[6]'(by decide), batch2[14]'(by decide), batch4[0]'(by decide), batch6[5]'(by decide), batch6[26]'(by decide), batch8[7]'(by decide),
  batch13[34]'(by decide), batch14[28]'(by decide), batch14[61]'(by decide), batch15[2]'(by decide), batch16[50]'(by decide), batch16[51]'(by decide),
  batch16[52]'(by decide), batch16[57]'(by decide), batch17[36]'(by decide), batch18[24]'(by decide), batch18[26]'(by decide), batch18[47]'(by decide),
  batch25[32]'(by decide), batch26[47]'(by decide), batch34[27]'(by decide), batch37[54]'(by decide), batch37[56]'(by decide), batch40[15]'(by decide),
  batch40[33]'(by decide), batch44[8]'(by decide), batch47[13]'(by decide), batch51[46]'(by decide), batch52[43]'(by decide), batch53[53]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys576.contains
  exactCore := true

private def localIndex576 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615284751, 3, [1, 3, 4, 9], 27⟩, ⟨4433615538703, 3, [4, 7, 8, 9], 29⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433648830991, 3, [4, 5, 8, 9], 27⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨4433615546895, 3, [4, 7, 8], 30⟩, ⟨4433632061967, 3, [1, 4, 6, 8], 35⟩, ⟨4433632315911, 3, [4, 6, 7, 8], 33⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4437943798287, 3, [3, 5, 8], 31⟩, ⟨4442205219343, 3, [1, 3, 4, 6], 31⟩, ⟨4442221988367, 3, [4, 6, 7, 8], 39⟩, ⟨4442238765583, 3, [4, 6, 7, 8], 33⟩, ⟨4450811922951, 3, [3, 4], 25⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩, ⟨4455626981927, 3, [1, 3, 7, 9], 27⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨22025801320975, 3, [6, 7, 9], 19⟩,
  ⟨4433648839183, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433665608207, 3, [3, 4, 6, 8], 33⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4442205473319, 3, [4, 7, 8], 26⟩, ⟨4442205473295, 3, [4, 7, 8], 30⟩, ⟨4446500180495, 3, [3, 4, 6, 7], 31⟩,
  ⟨4450795145743, 3, [3, 4, 7, 9], 31⟩, ⟨4707956312615, 3, [3, 7, 8, 9], 30⟩, ⟨4433715939855, 3, [3, 4, 6, 8], 33⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4450795153935, 3, [3, 4, 7], 28⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound576 : checkSeedIndex localPlan576 localIndex576 = true :=
  index_of_summary_map localPlan576 (by decide +kernel)

private def localTags576 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 395677189023150046364084709018701507031614204518609649702, 3639730985919905678927998368143739587959368200621461510, 394432077385122292106966322776461624191536427833670238247,
  3448164658739854662754039556161375640553269761121980421, 392990938783203111009382978751999905038166250675430096933, 3735513418747962489246745536857103761306589428278693923, 392803780412554803934701930900584827227258716400202088488,
  392707973042898277722307068688069402908335429785522212868, 3448164658739854662753715032651121869917047391641341970, 392990938783203111009382978751999905038166250675430096933, 3735513418747962489246745541412336194274279937443565603,
  392803781874056441265604849104269659943541736056134631464, 3735513418747962489246745536482261420729449842453057540, 392803780412554803934701930900584827227258716400202088488, 4118641688536249953008549040915959535464172888169451524,
  393665806230597267989648111874344882039846273816189665324, 3448164658739854662753715032651046163324477015248670746, 3454107215027471961992628796262878765217155875086798849, 392414692047788846272123596505689192088749773560047996929,
  2394559359065967587987998377016005849000808022335950852, 394815198347470323840944871487287032742213168402716885018, 394623626174796634175448442580921308050880371479015325727, 1394498454347035099731118203623675701366793
]

private theorem localCoverage576 :
    indexedCliqueCoverage localPlan576 localIndex576 4434152151599 35184088742447 localTags576 = true := by decide +kernel

theorem localCovered576 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152151599 x) (upper : packedSubset x 35184088742447)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan576 localIndex576 localIndexSound576
    localCoverage576 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows576 kept (equal rfl ▸ correct) noClique absent

private def localKeys577 : List Nat := []

private def localRows577 : List SemanticReceipt := []

private theorem alignedRows577 :
    localRows577.map SemanticReceipt.core = localKeys577.map (fun c => c % 2^36) := by rfl

private def localPlan577 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group7_sharedEarTable
  accepted := localKeys577.contains
  exactCore := true

private def localIndex577 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound577 : checkSeedIndex localPlan577 localIndex577 = true :=
  index_of_summary_map localPlan577 (by decide +kernel)

private def localTags577 : Array Nat :=
  #[
  270585888773
]

private theorem localCoverage577 :
    indexedCliqueCoverage localPlan577 localIndex577 4434152151583 35184088742463 localTags577 = true := by decide +kernel

theorem localCovered577 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152151583 x) (upper : packedSubset x 35184088742463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan577 localIndex577 localIndexSound577
    localCoverage577 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows577 kept (equal rfl ▸ correct) noClique absent

private def localKeys578 : List Nat := []

private def localRows578 : List SemanticReceipt := []

private theorem alignedRows578 :
    localRows578.map SemanticReceipt.core = localKeys578.map (fun c => c % 2^36) := by rfl

private def localPlan578 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch1[53]'(by decide), batch2[22]'(by decide), batch8[46]'(by decide), batch8[47]'(by decide),
  batch8[49]'(by decide), batch8[50]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[26]'(by decide),
  batch10[1]'(by decide), batch10[2]'(by decide), batch11[58]'(by decide), batch12[5]'(by decide), batch12[6]'(by decide), batch15[44]'(by decide),
  batch16[2]'(by decide), batch17[3]'(by decide), batch17[51]'(by decide), batch18[24]'(by decide), batch18[26]'(by decide), batch27[63]'(by decide),
  batch29[27]'(by decide), batch31[40]'(by decide), batch32[36]'(by decide), batch32[37]'(by decide), batch33[41]'(by decide), batch34[38]'(by decide),
  batch35[30]'(by decide), batch38[60]'(by decide), batch38[61]'(by decide), batch40[16]'(by decide), batch41[55]'(by decide), batch42[52]'(by decide),
  batch44[8]'(by decide), batch49[45]'(by decide), batch50[10]'(by decide), batch50[11]'(by decide), batch50[13]'(by decide), batch50[59]'(by decide),
  batch51[20]'(by decide), batch51[47]'(by decide), batch52[25]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide), batch55[34]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys578.contains
  exactCore := true

private def localIndex578 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4434152149783, 3, [3, 4, 8, 9], 28⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435829867287, 3, [0, 6, 7, 8], 31⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4436299629335, 3, [2, 3, 7, 8], 33⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩,
  ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4434152147751, 3, [3, 4, 8, 9], 18⟩,
  ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩, ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩, ⟨4434219258647, 3, [3, 4, 6, 8], 27⟩, ⟨4435796314663, 2, [1, 3, 4, 6, 8], 26⟩,
  ⟨4435292996391, 2, [1, 3, 4, 5, 6], 26⟩, ⟨4441668342543, 3, [3, 4, 7, 8], 33⟩, ⟨4442742084375, 3, [3, 4, 7, 8], 33⟩, ⟨4445963309607, 3, [1, 3, 6, 7], 26⟩, ⟨4451332016679, 3, [3, 4, 7, 9], 24⟩, ⟨4450325381927, 2, [3, 4, 5, 6, 7], 23⟩,
  ⟨4707956312615, 3, [3, 7, 8, 9], 30⟩, ⟨4434185702183, 3, [3, 5, 6, 8], 27⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258679, 3, [3, 4, 6, 8], 31⟩, ⟨4434219256615, 3, [3, 4, 8, 9], 21⟩, ⟨4434252813095, 3, [3, 5, 6, 8], 31⟩,
  ⟨4436299631367, 3, [3, 6, 7], 28⟩, ⟨4438447115047, 3, [3, 7, 8, 9], 21⟩, ⟨4442742082343, 3, [3, 4, 6, 7], 29⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4455626984231, 3, [3, 4, 7, 8], 33⟩
]

private theorem localIndexSound578 : checkSeedIndex localPlan578 localIndex578 = true :=
  index_of_summary_map localPlan578 (by decide +kernel)

private def localTags578 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 396635041187489392895850631498549465105029791738432192545, 394432088986482498435336676299139694470848276350883860482, 3639730985919905678927973802494241228515794238992158765,
  3735513418747962489246745541448604319350293435010846760, 395102547016445391887192012876292016120043628209799827496, 2490341791983227017628437837893519578369169058013188137, 3448164658741248480534286030402643098603432336213147679,
  393186889682264293267150284030272194506329026098301505541, 3448164658739854662753715032651046163324459491512881159, 393857365250536738911619792393818531642306964387428044805, 2298771080231360411963249405650575895702333581080334375,
  3166803762039826776973167510043440891904965340810575897, 393091094095921500819117421859737457209559599353650479138, 3448164658739854662753715032651046163324459491512881158, 393761604740233243425974261478086151727140822901776846852,
  2394559359065967566777140795200719027262696683457876006, 3256601345930621121069155368318968693833991972785684506, 392899542383579413066943776419368093252321016121772998692, 63
]

private theorem localCoverage578 :
    indexedCliqueCoverage localPlan578 localIndex578 4434152151815 35184088742719 localTags578 = true := by decide +kernel

theorem localCovered578 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152151815 x) (upper : packedSubset x 35184088742719)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan578 localIndex578 localIndexSound578
    localCoverage578 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows578 kept (equal rfl ▸ correct) noClique absent

private def localKeys579 : List Nat := []

private def localRows579 : List SemanticReceipt := []

private theorem alignedRows579 :
    localRows579.map SemanticReceipt.core = localKeys579.map (fun c => c % 2^36) := by rfl

private def localPlan579 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group7_sharedEarTable
  accepted := localKeys579.contains
  exactCore := true

private def localIndex579 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound579 : checkSeedIndex localPlan579 localIndex579 = true :=
  index_of_summary_map localPlan579 (by decide +kernel)

private def localTags579 : Array Nat :=
  #[
  438089613320
]

private theorem localCoverage579 :
    indexedCliqueCoverage localPlan579 localIndex579 4434152151687 35184088742847 localTags579 = true := by decide +kernel

theorem localCovered579 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152151687 x) (upper : packedSubset x 35184088742847)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan579 localIndex579 localIndexSound579
    localCoverage579 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows579 kept (equal rfl ▸ correct) noClique absent

private def localKeys580 : List Nat := []

private def localRows580 : List SemanticReceipt := []

private theorem alignedRows580 :
    localRows580.map SemanticReceipt.core = localKeys580.map (fun c => c % 2^36) := by rfl

private def localPlan580 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[42]'(by decide), batch2[43]'(by decide),
  batch2[44]'(by decide), batch2[47]'(by decide), batch2[51]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide),
  batch5[60]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch8[44]'(by decide), batch8[47]'(by decide), batch8[48]'(by decide),
  batch8[49]'(by decide), batch9[26]'(by decide), batch10[0]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide),
  batch13[51]'(by decide), batch15[44]'(by decide), batch15[47]'(by decide), batch15[60]'(by decide), batch16[1]'(by decide), batch17[1]'(by decide),
  batch17[51]'(by decide), batch17[57]'(by decide), batch17[62]'(by decide), batch25[21]'(by decide), batch25[26]'(by decide), batch27[62]'(by decide),
  batch28[2]'(by decide), batch29[27]'(by decide), batch34[26]'(by decide), batch37[17]'(by decide), batch37[18]'(by decide), batch37[25]'(by decide),
  batch40[11]'(by decide), batch49[44]'(by decide), batch50[6]'(by decide), batch50[7]'(by decide), batch50[10]'(by decide), batch50[12]'(by decide),
  batch52[23]'(by decide), batch53[52]'(by decide), batch55[44]'(by decide), batch55[45]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys580.contains
  exactCore := true

private def localIndex580 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615276639, 3, [3, 4, 8, 9], 27⟩, ⟨4433615276655, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615276663, 3, [3, 4, 8, 9], 24⟩, ⟨4433615276879, 3, [3, 4, 8, 9], 27⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4434152149583, 3, [3, 4, 8, 9], 21⟩, ⟨4434152149783, 3, [3, 4, 8, 9], 28⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩,
  ⟨4437373370983, 3, [3, 7, 8, 9], 27⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450795145807, 3, [3, 4, 7, 8], 33⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩,
  ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4433648831095, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4433078405735, 3, [3, 4, 8, 9], 24⟩,
  ⟨4434152157775, 3, [2, 3, 4, 8], 33⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4435762760263, 3, [3, 6, 7], 28⟩, ⟨4442205211215, 3, [3, 4, 6, 7], 33⟩, ⟨4442205211255, 3, [3, 4, 7, 8], 31⟩, ⟨4442205213271, 3, [3, 4, 7, 8], 31⟩,
  ⟨4445963305575, 3, [3, 7, 8], 26⟩, ⟨4433111960167, 3, [3, 5, 6, 8], 35⟩, ⟨4434219258455, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258479, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4434219256423, 3, [3, 4, 6, 8], 31⟩,
  ⟨4441668340327, 3, [3, 4, 7, 8], 31⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound580 : checkSeedIndex localPlan580 localIndex580 = true :=
  index_of_summary_map localPlan580 (by decide +kernel)

private def localTags580 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 3448164658741253925104079892495999591999570270125817887, 484916104345499210699130482760775459605124976170111000, 3448164658739854662753715032651046163324459491512877101,
  394336283260750471119576476954957318282546966489053794310, 2298771080231360411963249405652993765790558708658409516, 395006755905350634017084008722810929816456135821145800729, 396060343667294774003712122613512227737996790564246327335,
  395198278388462797214336142265455529095560543393225314342, 392612260853806263573100248983272890599839448937871642652, 1819864762099030731199167980390886071508101992684458016, 396060343666670353797372143608764862795185411093840855064,
  392420644834856930370099621375426782805462100443006107681, 1819864762097640316148803026286216836234366858038415371, 396922373869909063819572639643375648328492194459048017944, 395868770032963363909048452238344941793445419402284630049,
  3160818821779622307883271846162057882137265992822231051, 394910931089107513111680939091238325404354744805121851426, 2298771080231360433251991519580509850172259077000073241, 3166816915755262656249253126428557190670889855051497497,
  393282682345559211264672465607540409656683135552668827682, 3160818821779622307883271846162057882137265992552943625, 395006757366940087678120269471521080381647836033027670050, 1724076483106940216487417752445060243656724222301376551,
  394910931089018310130886816593709466556523728303059107859, 393474236981372880480318591691804205937185498836250988583, 8081326978264440736648337690625
]

private theorem localCoverage580 :
    indexedCliqueCoverage localPlan580 localIndex580 4434152151623 35184088742911 localTags580 = true := by decide +kernel

theorem localCovered580 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152151623 x) (upper : packedSubset x 35184088742911)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan580 localIndex580 localIndexSound580
    localCoverage580 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows580 kept (equal rfl ▸ correct) noClique absent

private def localKeys581 : List Nat := [4434152146471, 4434168923687, 4434219255335, 4434236032551, 4438447113767, 4438463890983, 4438514222631, 4438530999847, 4442742081063, 4442809189927]

private def localRows581 : List SemanticReceipt := [(ofCompact SevenBitmap.row431 SevenBitmap.bank431 SevenBitmap.checked431), (ofCompact SevenBitmap.row676 SevenBitmap.bank676 SevenBitmap.checked676), (ofCompact SevenBitmap.row728 SevenBitmap.bank728 SevenBitmap.checked728), (ofCompact SevenBitmap.row779 SevenBitmap.bank779 SevenBitmap.checked779), (ofCompact SevenBitmap.row903 SevenBitmap.bank903 SevenBitmap.checked903), (ofCompact SevenBitmap.row934 SevenBitmap.bank934 SevenBitmap.checked934), (ofCompact SevenBitmap.row962 SevenBitmap.bank962 SevenBitmap.checked962), (ofCompact SevenBitmap.row988 SevenBitmap.bank988 SevenBitmap.checked988), (ofCompact SevenBitmap.row1079 SevenBitmap.bank1079 SevenBitmap.checked1079), (ofCompact SevenBitmap.row1108 SevenBitmap.bank1108 SevenBitmap.checked1108)]

private theorem alignedRows581 :
    localRows581.map SemanticReceipt.core = localKeys581.map (fun c => c % 2^36) := by rfl

private def localPlan581 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide), batch8[51]'(by decide), batch9[14]'(by decide),
  batch9[24]'(by decide), batch10[11]'(by decide), batch10[19]'(by decide), batch10[46]'(by decide), batch12[9]'(by decide), batch13[54]'(by decide),
  batch17[4]'(by decide), batch17[12]'(by decide), batch17[13]'(by decide), batch17[36]'(by decide), batch18[16]'(by decide), batch18[56]'(by decide),
  batch29[6]'(by decide), batch31[44]'(by decide), batch32[39]'(by decide), batch33[25]'(by decide), batch34[20]'(by decide), batch34[44]'(by decide),
  batch36[49]'(by decide), batch38[62]'(by decide), batch39[15]'(by decide), batch39[31]'(by decide), batch39[39]'(by decide), batch40[14]'(by decide),
  batch41[59]'(by decide), batch42[54]'(by decide), batch43[46]'(by decide), batch51[48]'(by decide), batch53[49]'(by decide), batch53[55]'(by decide),
  batch55[52]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys581.contains
  exactCore := true

private def localIndex581 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433078412839, 3, [0, 3, 4, 9], 27⟩, ⟨4433615537703, 3, [4, 7, 8, 9], 24⟩,
  ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4433111959079, 3, [4, 5, 8, 9], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435225888295, 3, [0, 4, 7], 25⟩, ⟨4437373379111, 3, [0, 7], 25⟩,
  ⟨4450258273831, 3, [4, 7, 8, 9], 21⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4455626981927, 3, [1, 3, 7, 9], 27⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨22025264449063, 3, [6, 7, 9], 19⟩,
  ⟨4433078674983, 3, [4, 7, 8], 30⟩, ⟨4433095190055, 3, [0, 4, 6, 8], 35⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩, ⟨4433128736295, 3, [3, 4, 6, 8], 33⟩, ⟨4433179067943, 3, [4, 5, 6, 8], 27⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩,
  ⟨4437943797287, 3, [3, 6, 7, 8], 35⟩, ⟨4441668347431, 3, [0, 3, 4, 6], 31⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4441685116455, 3, [4, 6, 7, 8], 39⟩, ⟨4441701893671, 3, [4, 6, 7, 8], 33⟩, ⟨4446500177447, 3, [1, 3, 6, 7], 26⟩,
  ⟨4450258282023, 3, [4, 6, 7], 23⟩, ⟨4450325382695, 3, [4, 6, 7, 8], 28⟩, ⟨4458848208423, 3, [4, 5, 6, 7], 24⟩, ⟨4437373379111, 3, [0, 6, 7], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩,
  ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound581 : checkSeedIndex localPlan581 localIndex581 = true :=
  index_of_summary_map localPlan581 (by decide +kernel)

private def localTags581 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671292421, 104881762552523489746748052235686555627047021224569143332, 3639730985919905700024598872717697879001046827428614147, 393857343327654345821903485991572676032634891656912961575,
  4118641688536249953008549040915959535464172965477748737, 393755625736633508948342601457962257383357376908615417900, 3831295851576018959288342646390428755272139628980539392, 392324846325577751203773595390351788351126241914852671529,
  393947203665395756625269750598968570019693611056239874079, 3543948553069548484955816069440408024794113199034532934, 395677183177478013322655345584010954925419779816017035302, 3448164658739854662753715037600464120080514335104962576,
  3160818821779622307883596211216062810456705194728099848, 104790393763987642690932905559383942074371285245585784866, 3543948553069548484935047911931277645142973403550123079, 395677183177522615493617140672170953288714291402565419046,
  3543948553069548463693038371246370420321644402429792272, 395677183176942787271113804526090974565885640777436430374, 3831295851576018959288342646390504222050000086832910352, 392324894555131794353059352359215869033752199978526900265,
  3160818821779622307883271846162133219795253996547674125, 392797815933005318507949999481291132488103677450160177186, 3256601254607680139049467598824065064939330155552444416, 1819864853286767979791862448230801714431936973158809636,
  394719412991371373877434998200156472792165149519015116824, 395485653454987453413226056920484290670656342748699234315, 324998896154685850158571034251287
]

private theorem localCoverage581 :
    indexedCliqueCoverage localPlan581 localIndex581 4434152146439 35184088737319 localTags581 = true := by decide +kernel

theorem localCovered581 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152146439 x) (upper : packedSubset x 35184088737319)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan581 localIndex581 localIndexSound581
    localCoverage581 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows581 kept (equal rfl ▸ correct) noClique absent

private def localKeys582 : List Nat := [4434152146487, 4434168923703, 4434219255351, 4434236032567, 4438447113783, 4438463890999, 4438514222647, 4438530999863]

private def localRows582 : List SemanticReceipt := [(ofCompact SevenBitmap.row433 SevenBitmap.bank433 SevenBitmap.checked433), (ofCompact SevenBitmap.row678 SevenBitmap.bank678 SevenBitmap.checked678), (ofCompact SevenBitmap.row730 SevenBitmap.bank730 SevenBitmap.checked730), (ofCompact SevenBitmap.row781 SevenBitmap.bank781 SevenBitmap.checked781), (ofCompact SevenBitmap.row905 SevenBitmap.bank905 SevenBitmap.checked905), (ofCompact SevenBitmap.row936 SevenBitmap.bank936 SevenBitmap.checked936), (ofCompact SevenBitmap.row964 SevenBitmap.bank964 SevenBitmap.checked964), (ofCompact SevenBitmap.row990 SevenBitmap.bank990 SevenBitmap.checked990)]

private theorem alignedRows582 :
    localRows582.map SemanticReceipt.core = localKeys582.map (fun c => c % 2^36) := by rfl

private def localPlan582 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[62]'(by decide), batch1[26]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch2[61]'(by decide), batch3[60]'(by decide),
  batch4[14]'(by decide), batch7[27]'(by decide), batch10[11]'(by decide), batch13[40]'(by decide), batch15[11]'(by decide), batch15[55]'(by decide),
  batch16[54]'(by decide), batch17[25]'(by decide), batch18[16]'(by decide), batch20[45]'(by decide), batch24[43]'(by decide), batch26[49]'(by decide),
  batch32[39]'(by decide), batch34[29]'(by decide), batch36[49]'(by decide), batch37[22]'(by decide), batch37[26]'(by decide), batch37[53]'(by decide),
  batch38[23]'(by decide), batch39[31]'(by decide), batch40[14]'(by decide), batch40[31]'(by decide), batch43[30]'(by decide), batch47[16]'(by decide),
  batch51[39]'(by decide), batch53[6]'(by decide), batch53[51]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys582.contains
  exactCore := true

private def localIndex582 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910503959, 3, [2, 7, 8, 9], 27⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615283735, 3, [0, 3, 4, 9], 27⟩, ⟨4433615537687, 3, [4, 7, 8, 9], 29⟩,
  ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433648829975, 3, [4, 5, 8, 9], 27⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4437944058391, 3, [2, 5, 7, 8], 43⟩, ⟨4442289095191, 3, [4, 6, 7, 8], 31⟩, ⟨4446567285271, 3, [0, 6, 7, 8], 26⟩,
  ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4455090111031, 3, [2, 7, 8, 9], 27⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4433615545879, 3, [4, 7, 8], 30⟩, ⟨4433632060951, 3, [0, 4, 6, 8], 35⟩, ⟨4433665607191, 3, [3, 4, 6, 8], 33⟩,
  ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4437943797287, 3, [3, 6, 7, 8], 35⟩, ⟨4442205210167, 3, [4, 7, 8, 9], 21⟩, ⟨4442205218327, 3, [0, 3, 4, 6], 31⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩,
  ⟨4442238764567, 3, [4, 6, 7, 8], 33⟩, ⟨4441685116455, 3, [4, 6, 7, 8], 39⟩, ⟨4446500177447, 3, [1, 3, 6, 7], 26⟩, ⟨4450795144727, 3, [3, 4, 7, 9], 31⟩, ⟨4459385079319, 3, [4, 5, 6, 7], 24⟩, ⟨4433715938839, 3, [3, 4, 6, 8], 33⟩,
  ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4450258282023, 3, [3, 4, 7], 28⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound582 : checkSeedIndex localPlan582 localIndex582 = true :=
  index_of_summary_map localPlan582 (by decide +kernel)

private def localTags582 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671226885, 102774549030618465325052879607156274995163635609002901540, 394904998763242154849640075905822424121213157209788256264, 4118641688536249953008549040915959535464172974067683335,
  394138749621849983204548508139722487578944132207281635372, 3831295851576018959288342646390428755272139693405245440, 392324855094253076261404314160368935864942252963673079849, 3256601345640705308442000041187885935728836121337139218,
  104019720657093285324206973214618726518533116672900136996, 3160818821779622329151243747627859133770088327852462088, 2969248110029154624363968573736346880140153220535418914, 4501769958324537076477600872235381652551101162167795744,
  3256601345930616697398385638712954599008708529392455689, 107372105805294723783467994465479172927604796460315770916, 3256601254607680160311924977521998373220700829612642312, 102774549030618465325052879607156274995163635609002901540,
  3639730985919905678928297058317626738074147078206263304, 394240519827041274522467320225618565158058411240741928999, 2969248110027757063384221456554302538449947258207080455, 3256601345886013505646282832243294011416467876784177184,
  3065036388863749188688745672116329405984930537215885348, 393474236980458551288256381016633325576025312084363444257, 392324859388193266824037909357075654625258662002991235090, 394048902347415052119251430129786631951526735385196236837,
  6003940562025019366316972697231916605328820982255644
]

private theorem localCoverage582 :
    indexedCliqueCoverage localPlan582 localIndex582 4434152146455 35184088737335 localTags582 = true := by decide +kernel

theorem localCovered582 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152146455 x) (upper : packedSubset x 35184088737335)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan582 localIndex582 localIndexSound582
    localCoverage582 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows582 kept (equal rfl ▸ correct) noClique absent

private def localKeys583 : List Nat := [4434152146447, 4434152408591, 4434168923663, 4434219255311, 4434236032527, 4438447113743, 4438463890959, 4438514222607, 4438530999823, 4442742081039, 4442809189903, 4451332015631, 4451332277775, 4459921950223]

private def localRows583 : List SemanticReceipt := [(ofOriginal (liftPart27_0[3]'(by decide))), (ofCompact SevenBitmap.row524 SevenBitmap.bank524 SevenBitmap.checked524), (ofCompact SevenBitmap.row675 SevenBitmap.bank675 SevenBitmap.checked675), (ofCompact SevenBitmap.row727 SevenBitmap.bank727 SevenBitmap.checked727), (ofCompact SevenBitmap.row778 SevenBitmap.bank778 SevenBitmap.checked778), (ofCompact SevenBitmap.row902 SevenBitmap.bank902 SevenBitmap.checked902), (ofCompact SevenBitmap.row933 SevenBitmap.bank933 SevenBitmap.checked933), (ofCompact SevenBitmap.row961 SevenBitmap.bank961 SevenBitmap.checked961), (ofCompact SevenBitmap.row987 SevenBitmap.bank987 SevenBitmap.checked987), (ofCompact SevenBitmap.row1078 SevenBitmap.bank1078 SevenBitmap.checked1078), (ofCompact SevenBitmap.row1107 SevenBitmap.bank1107 SevenBitmap.checked1107), (ofCompact SevenBitmap.row1187 SevenBitmap.bank1187 SevenBitmap.checked1187), (ofCompact SevenBitmap.row1209 SevenBitmap.bank1209 SevenBitmap.checked1209), (ofCompact SevenBitmap.row1240 SevenBitmap.bank1240 SevenBitmap.checked1240)]

private theorem alignedRows583 :
    localRows583.map SemanticReceipt.core = localKeys583.map (fun c => c % 2^36) := by rfl

private def localPlan583 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch8[7]'(by decide), batch9[23]'(by decide), batch10[10]'(by decide),
  batch10[18]'(by decide), batch12[8]'(by decide), batch12[21]'(by decide), batch13[57]'(by decide), batch14[41]'(by decide), batch16[51]'(by decide),
  batch16[52]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch17[58]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide),
  batch18[1]'(by decide), batch18[14]'(by decide), batch18[34]'(by decide), batch18[55]'(by decide), batch29[50]'(by decide), batch32[0]'(by decide),
  batch32[30]'(by decide), batch32[57]'(by decide), batch33[24]'(by decide), batch33[47]'(by decide), batch34[60]'(by decide), batch35[12]'(by decide),
  batch35[20]'(by decide), batch35[31]'(by decide), batch36[28]'(by decide), batch36[48]'(by decide), batch37[3]'(by decide), batch39[16]'(by decide),
  batch39[30]'(by decide), batch39[61]'(by decide), batch40[13]'(by decide), batch42[53]'(by decide), batch43[4]'(by decide), batch43[19]'(by decide),
  batch43[27]'(by decide), batch43[62]'(by decide), batch44[1]'(by decide), batch52[32]'(by decide), batch53[53]'(by decide), batch55[44]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys583.contains
  exactCore := true

private def localIndex583 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4434152670735, 3, [3, 5, 7, 9], 23⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩,
  ⟨4433648829967, 3, [1, 3, 8, 9], 21⟩, ⟨4435762759183, 3, [1, 7, 8, 9], 21⟩, ⟨4435763282447, 3, [1, 3, 4, 5], 26⟩, ⟨4437910503951, 3, [2, 7, 8, 9], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502871623183, 3, [3, 4, 7, 9], 21⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩,
  ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨5533126903311, 2, [3, 5, 7, 8, 9], 17⟩, ⟨22025801319951, 3, [3, 4, 7, 9], 19⟩, ⟨4434152932879, 3, [3, 4, 5, 7], 43⟩, ⟨4433632577031, 3, [3, 4, 6, 8], 31⟩,
  ⟨4434185700879, 3, [2, 3, 8, 9], 27⟩, ⟨4433649354255, 3, [3, 5, 7, 8], 33⟩, ⟨4434202478095, 3, [3, 4, 6, 8], 27⟩, ⟨4433682908687, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4436299892231, 3, [2, 4, 7], 28⟩, ⟨4435779536399, 2, [1, 4, 6, 7, 8], 26⟩,
  ⟨4436333184527, 3, [2, 4, 7], 28⟩, ⟨4435829868047, 3, [1, 4, 6, 7], 30⟩, ⟨4437910767119, 3, [3, 5, 6, 7], 35⟩, ⟨4437943797263, 3, [2, 3, 5, 8], 39⟩, ⟨4440057726479, 3, [1, 6, 7], 26⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩,
  ⟨4442221987343, 3, [4, 6, 7, 8], 31⟩, ⟨4435762759183, 3, [1, 4, 7, 9], 30⟩, ⟨4446500177423, 3, [2, 3, 6, 7], 26⟩, ⟨4450862253583, 3, [3, 4, 7, 9], 22⟩, ⟨4452942628367, 3, [1, 3, 6, 7], 37⟩, ⟨4455090112015, 3, [2, 3, 7, 9], 27⟩,
  ⟨4455157219855, 3, [1, 6, 7, 8], 28⟩, ⟨4504482235911, 3, [1, 3, 4], 30⟩, ⟨4519514882575, 3, [1, 5, 7, 8], 27⟩, ⟨4442842744335, 3, [2, 3, 6, 8], 27⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound583 : checkSeedIndex localPlan583 localIndex583 = true :=
  index_of_summary_map localPlan583 (by decide +kernel)

private def localTags583 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628758471690748155589524111003059712937602520186919, 4214425582865943753947872057650424779408590913872924672, 3262567195256006612394835940652249326875738495981518895,
  105743804447864491188495008764188241862470332330214228004, 4118641688536249953008549040916034799323626397679882260, 3256601345640705308410848319960459524622380598599548972, 105743804447864491188495008764188241862470332330214228004,
  3256601254609076338821864000536651977709336590828048404, 3065036480386020073869653670609307831566517844083933220, 394330327550612228839859337355756147315598295836785770529, 3448164749705990506137888652977150792085399941688591439,
  394236091410156645026234401869682604323107261348667850789, 3831295851576018959288342646390437906005899525922820142, 393857340404607506525763479147646056537082527693218185257, 393474236980524063449213782353626781161388749900304748586,
  3448164658739854662754039873078861548461359932192849954, 3256601254607680139049144347929469476319125820708622360, 105743804447864491188495008764188241862470332330214228004, 3639730985919905678928298642888075440958579999840014356,
  392420693064543733307883990486243642576165802463552077863, 3639730985919905678927973802494240988708965551080280064, 392420693064543733307883990486243642576165802463552077863, 3927078284404075429324747538668223778756479543409643520,
  393378458932090813147192261611964387933837149578340335659, 3065036388862362857053069539430347836403243761409003556, 394910942781657214614061319810168703362644572660740259873, 3543948553069548463693038366298161444731910338169475097,
  392516435969635435895448170329389749996822749613570588710, 4118641688536249953008549040916034817774575158472740865, 3166809608626188670084046532887965203549616814179680300, 2969248200882388181253081061290042080525066736637313058,
  392803754105369235625118549488069611751101726994930401312, 4118
]

private theorem localCoverage583 :
    indexedCliqueCoverage localPlan583 localIndex583 4434152146447 35184088729103 localTags583 = true := by decide +kernel

theorem localCovered583 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152146447 x) (upper : packedSubset x 35184088729103)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan583 localIndex583 localIndexSound583
    localCoverage583 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows583 kept (equal rfl ▸ correct) noClique absent

private def localKeys584 : List Nat := [4434152154639, 4434152416783, 4442742089231]

private def localRows584 : List SemanticReceipt := [(ofCompact SevenBitmap.row460 SevenBitmap.bank460 SevenBitmap.checked460), (ofCompact SevenBitmap.row530 SevenBitmap.bank530 SevenBitmap.checked530), (ofCompact SevenBitmap.row1094 SevenBitmap.bank1094 SevenBitmap.checked1094)]

private theorem alignedRows584 :
    localRows584.map SemanticReceipt.core = localKeys584.map (fun c => c % 2^36) := by rfl

private def localPlan584 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch8[7]'(by decide), batch9[28]'(by decide), batch10[10]'(by decide),
  batch10[39]'(by decide), batch12[37]'(by decide), batch17[52]'(by decide), batch17[62]'(by decide), batch18[34]'(by decide), batch18[55]'(by decide),
  batch31[43]'(by decide), batch32[40]'(by decide), batch34[51]'(by decide), batch39[16]'(by decide), batch41[58]'(by decide), batch42[18]'(by decide),
  batch51[46]'(by decide), batch53[24]'(by decide), batch53[34]'(by decide), batch53[53]'(by decide), batch55[44]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys584.contains
  exactCore := true

private def localIndex584 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4434152677903, 3, [2, 3, 4, 5], 35⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩,
  ⟨4434219262479, 3, [2, 3, 4, 9], 19⟩, ⟨4437910249999, 3, [1, 7], 25⟩, ⟨4502334759439, 3, [3, 4, 7, 8], 23⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨5533126903311, 2, [3, 5, 7, 8, 9], 17⟩, ⟨22025801319951, 3, [3, 4, 7, 9], 19⟩,
  ⟨4434168931855, 3, [2, 4, 6, 8], 31⟩, ⟨4434185708047, 3, [4, 5, 6, 8], 31⟩, ⟨4435762767375, 3, [1, 4, 6, 7], 30⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4450795152911, 3, [1, 3, 4, 7], 15⟩, ⟨4451332284943, 3, [2, 4, 5, 7], 27⟩,
  ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4450862261775, 2, [1, 3, 4, 6, 7], 24⟩, ⟨4459385087503, 2, [1, 3, 4, 6, 7], 24⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound584 : checkSeedIndex localPlan584 localIndex584 = true :=
  index_of_summary_map localPlan584 (by decide +kernel)

private def localTags584 : Array Nat :=
  #[
  3639730985919905678927973802494165374348972149657763858, 392420628758248683296170282500414020734343078052020879399, 393378458841726798423747868442632195766311485251474952192, 3735513418747962489247068079245006526221642436657022031,
  392324846325689257636474255419723084506188836989993287720, 3735513418747962489246745536482261420726072112667955208, 3831295851576018959288342651325339067225119807098916870, 392707986287245335906166217295078370754959878270860529670,
  3735513418747962489246745536482261419576510792636825619, 392324846325689257636474255419723084506188836989993287720, 1395178998310818026761804533721212336017416
]

private theorem localCoverage584 :
    indexedCliqueCoverage localPlan584 localIndex584 4434152154639 35184088737295 localTags584 = true := by decide +kernel

theorem localCovered584 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152154639 x) (upper : packedSubset x 35184088737295)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan584 localIndex584 localIndexSound584
    localCoverage584 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows584 kept (equal rfl ▸ correct) noClique absent

private def localKeys585 : List Nat := [4434152146479, 4434168923695, 4434219255343, 4434236032559, 4438447113775, 4438463890991, 4438514222639, 4438530999855]

private def localRows585 : List SemanticReceipt := [(ofCompact SevenBitmap.row432 SevenBitmap.bank432 SevenBitmap.checked432), (ofCompact SevenBitmap.row677 SevenBitmap.bank677 SevenBitmap.checked677), (ofCompact SevenBitmap.row729 SevenBitmap.bank729 SevenBitmap.checked729), (ofCompact SevenBitmap.row780 SevenBitmap.bank780 SevenBitmap.checked780), (ofCompact SevenBitmap.row904 SevenBitmap.bank904 SevenBitmap.checked904), (ofCompact SevenBitmap.row935 SevenBitmap.bank935 SevenBitmap.checked935), (ofCompact SevenBitmap.row963 SevenBitmap.bank963 SevenBitmap.checked963), (ofCompact SevenBitmap.row989 SevenBitmap.bank989 SevenBitmap.checked989)]

private theorem alignedRows585 :
    localRows585.map SemanticReceipt.core = localKeys585.map (fun c => c % 2^36) := by rfl

private def localPlan585 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[22]'(by decide), batch8[7]'(by decide),
  batch8[51]'(by decide), batch9[14]'(by decide), batch9[24]'(by decide), batch10[10]'(by decide), batch10[19]'(by decide), batch16[51]'(by decide),
  batch16[52]'(by decide), batch17[36]'(by decide), batch18[16]'(by decide), batch18[34]'(by decide), batch18[52]'(by decide), batch29[6]'(by decide),
  batch31[43]'(by decide), batch32[39]'(by decide), batch33[25]'(by decide), batch34[44]'(by decide), batch36[48]'(by decide), batch38[51]'(by decide),
  batch38[62]'(by decide), batch39[15]'(by decide), batch39[30]'(by decide), batch39[39]'(by decide), batch40[13]'(by decide), batch41[51]'(by decide),
  batch42[50]'(by decide), batch43[46]'(by decide), batch50[55]'(by decide), batch51[46]'(by decide), batch53[6]'(by decide), batch53[53]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys585.contains
  exactCore := true

private def localIndex585 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433078412839, 3, [0, 3, 4, 9], 27⟩, ⟨4433615537703, 3, [4, 7, 8, 9], 24⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4433111959079, 3, [4, 5, 8, 9], 27⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4455626981927, 3, [1, 3, 7, 9], 27⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨5533126903311, 2, [3, 5, 7, 8, 9], 17⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨4433078674983, 3, [4, 7, 8], 30⟩,
  ⟨4434168931855, 3, [2, 4, 6, 8], 31⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩, ⟨4433128736295, 3, [3, 4, 6, 8], 33⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4437943797263, 3, [2, 3, 5, 8], 39⟩, ⟨4441668339247, 3, [4, 7, 8, 9], 21⟩,
  ⟨4441668347431, 3, [0, 3, 4, 6], 31⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4442221987343, 3, [4, 6, 7, 8], 31⟩, ⟨4441701893671, 3, [4, 6, 7, 8], 33⟩, ⟨4446500177423, 3, [2, 3, 6, 7], 26⟩, ⟨4450258273831, 3, [3, 4, 7, 9], 31⟩,
  ⟨4450862252591, 3, [1, 6, 7, 8], 27⟩, ⟨4458848208423, 3, [4, 5, 6, 7], 24⟩, ⟨4433179067943, 3, [3, 4, 6, 8], 33⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4450258282023, 3, [3, 4, 7], 28⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound585 : checkSeedIndex localPlan585 localIndex585 = true :=
  index_of_summary_map localPlan585 (by decide +kernel)

private def localTags585 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392612193556913356654622914275336646722127953832140275750, 392324846325732474512374857627564176857413373544647168002, 4501769958324537076477600872235381652551101162167799839,
  395006712060523134912412420718716678157663109126632181776, 4118641688536249953008549040915959535464155373025300501, 3262583271440887620769063131700992163095752134234144812, 3543948553069548484950623772541978608221416650868850724,
  395677200715163145011271708570170424968478648291765452838, 3448164658739854662753715037598046249994259528067125262, 3160818821779622307883597003495270064567082240832442378, 105652421044223067842856557558471158273873806345881518114,
  3543948553069548484929855456616417788981827212193039440, 395677200715163145011271708570170424968478648291765452838, 3543948553069548463693038371243952550235108120415244302, 395677200715163145011271708570170424968478648291765452838,
  3831295851576018959288342646390504203602693063167774734, 392324846325533160942756950810404772079794182326900686889, 3160818821779622307883271846162133256688460660400066571, 392989377875613554615239600562828804160066718611043254306,
  3256601254607680139049467281908997137796006457907613696, 1819864853331370150732888190497917868597115105290158116, 394623637866073805827964008167575836260070271811145236504, 395485651993463515337134992687374991891357735723919020065,
  1396540195278672927770293697963596279123989
]

private theorem localCoverage585 :
    indexedCliqueCoverage localPlan585 localIndex585 4434152146479 35184088737327 localTags585 = true := by decide +kernel

theorem localCovered585 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152146479 x) (upper : packedSubset x 35184088737327)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan585 localIndex585 localIndexSound585
    localCoverage585 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows585 kept (equal rfl ▸ correct) noClique absent

private def localKeys586 : List Nat := []

private def localRows586 : List SemanticReceipt := []

private theorem alignedRows586 :
    localRows586.map SemanticReceipt.core = localKeys586.map (fun c => c % 2^36) := by rfl

private def localPlan586 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group7_sharedEarTable
  accepted := localKeys586.contains
  exactCore := true

private def localIndex586 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound586 : checkSeedIndex localPlan586 localIndex586 = true :=
  index_of_summary_map localPlan586 (by decide +kernel)

private def localTags586 : Array Nat :=
  #[
  270585888773
]

private theorem localCoverage586 :
    indexedCliqueCoverage localPlan586 localIndex586 4434152146463 35184088737343 localTags586 = true := by decide +kernel

theorem localCovered586 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152146463 x) (upper : packedSubset x 35184088737343)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan586 localIndex586 localIndexSound586
    localCoverage586 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows586 kept (equal rfl ▸ correct) noClique absent

private def localKeys587 : List Nat := []

private def localRows587 : List SemanticReceipt := []

private theorem alignedRows587 :
    localRows587.map SemanticReceipt.core = localKeys587.map (fun c => c % 2^36) := by rfl

private def localPlan587 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[2]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch4[14]'(by decide),
  batch8[42]'(by decide), batch8[43]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide),
  batch9[13]'(by decide), batch9[21]'(by decide), batch9[24]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch10[15]'(by decide),
  batch10[37]'(by decide), batch12[5]'(by decide), batch12[6]'(by decide), batch13[52]'(by decide), batch14[41]'(by decide), batch15[13]'(by decide),
  batch15[44]'(by decide), batch16[52]'(by decide), batch17[2]'(by decide), batch17[3]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide),
  batch17[57]'(by decide), batch18[16]'(by decide), batch27[57]'(by decide), batch28[1]'(by decide), batch31[38]'(by decide), batch32[32]'(by decide),
  batch32[33]'(by decide), batch32[57]'(by decide), batch33[39]'(by decide), batch33[47]'(by decide), batch34[44]'(by decide), batch36[28]'(by decide),
  batch36[47]'(by decide), batch38[53]'(by decide), batch38[54]'(by decide), batch40[12]'(by decide), batch41[52]'(by decide), batch50[4]'(by decide),
  batch50[53]'(by decide), batch53[49]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys587.contains
  exactCore := true

private def localIndex587 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4434152145679, 3, [3, 4, 5, 9], 19⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434152146711, 3, [3, 4, 8, 9], 31⟩, ⟨4434152146727, 3, [3, 4, 8, 9], 21⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152669967, 3, [3, 4, 5, 9], 25⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩,
  ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4436299629335, 3, [2, 3, 7, 8], 33⟩, ⟨4437373371151, 3, [3, 7, 8, 9], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668338447, 3, [3, 7, 8, 9], 31⟩,
  ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩,
  ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4433078404911, 3, [3, 4, 8, 9], 27⟩, ⟨4434152154919, 3, [0, 3, 4, 8], 33⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4434185701143, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433649354255, 3, [3, 5, 7, 8], 33⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4433682908687, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4437910767119, 3, [3, 5, 6, 7], 35⟩,
  ⟨4437943796495, 3, [1, 3, 5, 8], 27⟩, ⟨4442742081303, 3, [3, 4, 7, 8], 33⟩, ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩, ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩, ⟨4450258274087, 3, [3, 4, 7, 8], 33⟩, ⟨4434219255599, 3, [3, 4, 6, 8], 31⟩,
  ⟨4434252808975, 3, [3, 5, 6, 8], 31⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound587 : checkSeedIndex localPlan587 localIndex587 = true :=
  index_of_summary_map localPlan587 (by decide +kernel)

private def localTags587 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 392989379337159793755595840862131170096109178347055087649, 392989379337159793755595515387869668154761310541793333297, 397018157764326567485295910909834999885709591290247778353,
  1724076483108319040607027851672187390917582348641767426, 394910931089062911621283877839992537993069025026071068691, 393857391557989931832390717769327057711288056441666080811, 3160818821779622307883271846162057882137283602187751429,
  394910931089062911621283877844957671819448677331869368354, 1724076483106915375827901852215249727278208914237427736, 392414694970859024190382510297479428114879220656452927507, 3448164658741246438897201587549199757873119398497292292,
  3448164658739854662753715037594419306518941213478752277, 393761629585783392407926440604325342836680890684136034321, 394432064232076894320981295054235630237110178317956874264, 2394559359065967566777465551443700829198292867901231145,
  3256601346220533530919375648772260793033793738398171162, 393091107249480834544524328750430549166514792439242620964, 3448164658739854662753715032651046163324459491512877061, 394144718395116659605277316546052328483756780846044942342,
  4996335745705837219714053640230
]

private theorem localCoverage587 :
    indexedCliqueCoverage localPlan587 localIndex587 4434152146695 35184088737599 localTags587 = true := by decide +kernel

theorem localCovered587 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152146695 x) (upper : packedSubset x 35184088737599)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan587 localIndex587 localIndexSound587
    localCoverage587 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows587 kept (equal rfl ▸ correct) noClique absent

private def localKeys588 : List Nat := []

private def localRows588 : List SemanticReceipt := []

private theorem alignedRows588 :
    localRows588.map SemanticReceipt.core = localKeys588.map (fun c => c % 2^36) := by rfl

private def localPlan588 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[2]'(by decide), batch1[4]'(by decide),
  batch1[31]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide),
  batch8[10]'(by decide), batch9[13]'(by decide), batch9[21]'(by decide), batch9[24]'(by decide), batch10[37]'(by decide), batch13[31]'(by decide),
  batch14[41]'(by decide), batch27[57]'(by decide), batch27[58]'(by decide), batch28[0]'(by decide), batch31[36]'(by decide), batch32[33]'(by decide),
  batch32[57]'(by decide), batch34[43]'(by decide), batch36[28]'(by decide), batch38[54]'(by decide), batch41[50]'(by decide), batch50[4]'(by decide),
  batch50[5]'(by decide), batch50[53]'(by decide), batch53[53]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys588.contains
  exactCore := true

private def localIndex588 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4434152145679, 3, [3, 4, 5, 9], 19⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩,
  ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152669967, 3, [3, 4, 5, 9], 25⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4437943796367, 3, [1, 3, 5, 8], 39⟩,
  ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4433078404911, 3, [3, 4, 8, 9], 27⟩, ⟨4434152146599, 3, [3, 4, 8, 9], 31⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433649354255, 3, [3, 5, 7, 8], 33⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4437910767119, 3, [3, 5, 6, 7], 35⟩, ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4434219255599, 3, [3, 4, 6, 8], 31⟩,
  ⟨4434219255463, 3, [3, 4, 6, 8], 31⟩, ⟨4434252808975, 3, [3, 5, 6, 8], 31⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound588 : checkSeedIndex localPlan588 localIndex588 = true :=
  index_of_summary_map localPlan588 (by decide +kernel)

private def localTags588 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224977727496, 395198310456309975940417812666187797711187919249589927967, 1724076483106915354918200573147605860532601941621346327, 3735513418747962489246745536482261419576510792636825619,
  31230593277884108316950422845120976703136850589702426628, 393091096928114749936896655444856980204234203535454965765, 2394559450032105473055665752654477736808963764085985287, 392803787719683877936418630135356002515196125158043484186,
  2969248110027757063383897408405769320798698291833868300, 394527849587371719960798419757171142632627004150537846816, 6179851077867887650079194943490
]

private theorem localCoverage588 :
    indexedCliqueCoverage localPlan588 localIndex588 4434152146567 35184088737727 localTags588 = true := by decide +kernel

theorem localCovered588 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152146567 x) (upper : packedSubset x 35184088737727)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan588 localIndex588 localIndexSound588
    localCoverage588 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows588 kept (equal rfl ▸ correct) noClique absent

private def localKeys589 : List Nat := [4434152146511, 4434219255375, 4438447113807, 4438514222671, 4442742081103, 4451332015695]

private def localRows589 : List SemanticReceipt := [(ofCompact SevenBitmap.row434 SevenBitmap.bank434 SevenBitmap.checked434), (ofCompact SevenBitmap.row731 SevenBitmap.bank731 SevenBitmap.checked731), (ofCompact SevenBitmap.row906 SevenBitmap.bank906 SevenBitmap.checked906), (ofCompact SevenBitmap.row965 SevenBitmap.bank965 SevenBitmap.checked965), (ofCompact SevenBitmap.row1080 SevenBitmap.bank1080 SevenBitmap.checked1080), (ofCompact SevenBitmap.row1188 SevenBitmap.bank1188 SevenBitmap.checked1188)]

private theorem alignedRows589 :
    localRows589.map SemanticReceipt.core = localKeys589.map (fun c => c % 2^36) := by rfl

private def localPlan589 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[2]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide),
  batch2[55]'(by decide), batch3[10]'(by decide), batch3[56]'(by decide), batch4[14]'(by decide), batch5[60]'(by decide), batch8[41]'(by decide),
  batch8[48]'(by decide), batch8[49]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[21]'(by decide), batch9[23]'(by decide),
  batch9[24]'(by decide), batch10[0]'(by decide), batch10[1]'(by decide), batch10[15]'(by decide), batch10[36]'(by decide), batch10[37]'(by decide),
  batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide), batch13[52]'(by decide), batch14[41]'(by decide), batch15[13]'(by decide),
  batch15[44]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[53]'(by decide),
  batch17[55]'(by decide), batch17[56]'(by decide), batch17[57]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch18[1]'(by decide),
  batch18[3]'(by decide), batch18[14]'(by decide), batch18[33]'(by decide), batch18[34]'(by decide), batch18[53]'(by decide), batch26[6]'(by decide),
  batch31[37]'(by decide), batch32[30]'(by decide), batch32[31]'(by decide), batch32[57]'(by decide), batch33[39]'(by decide), batch33[47]'(by decide),
  batch34[45]'(by decide), batch35[20]'(by decide), batch35[29]'(by decide), batch36[28]'(by decide), batch36[47]'(by decide), batch36[48]'(by decide),
  batch38[1]'(by decide), batch38[52]'(by decide), batch39[46]'(by decide), batch40[12]'(by decide), batch40[13]'(by decide), batch42[51]'(by decide),
  batch43[18]'(by decide), batch43[44]'(by decide), batch50[3]'(by decide), batch50[53]'(by decide), batch50[56]'(by decide), batch51[23]'(by decide),
  batch53[52]'(by decide), batch55[44]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys589.contains
  exactCore := true

private def localIndex589 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4434152145679, 3, [3, 4, 5, 9], 19⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩,
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615275607, 3, [3, 4, 8, 9], 27⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433078404711, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669967, 3, [3, 4, 5, 9], 25⟩, ⟨4434152670735, 3, [3, 5, 7, 9], 23⟩,
  ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437373371151, 3, [3, 7, 8, 9], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668338447, 3, [3, 7, 8, 9], 31⟩,
  ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502871622223, 3, [3, 4, 7, 9], 21⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩,
  ⟨4519514620431, 2, [1, 3, 7, 8, 9], 20⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨5533126902351, 3, [5, 8, 9], 19⟩, ⟨5533126903311, 2, [3, 5, 7, 8, 9], 17⟩, ⟨22025801318991, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4433648830039, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4434185700879, 3, [2, 3, 8, 9], 27⟩, ⟨4433111959143, 3, [3, 5, 6, 8], 35⟩, ⟨4433649354255, 3, [3, 5, 7, 8], 33⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4433682908687, 2, [3, 5, 6, 7, 8], 27⟩,
  ⟨4435762759247, 3, [1, 6, 7], 26⟩, ⟨4436333184527, 3, [2, 4, 7], 28⟩, ⟨4435829867087, 2, [2, 3, 4, 5, 6], 26⟩, ⟨4437910767119, 3, [3, 5, 6, 7], 35⟩, ⟨4437943796495, 3, [1, 3, 5, 8], 27⟩, ⟨4437943797263, 3, [2, 3, 5, 8], 39⟩,
  ⟨4442205210199, 3, [3, 4, 7, 8], 33⟩, ⟨4441668339303, 3, [3, 4, 7, 8], 33⟩, ⟨4442272318031, 3, [3, 4, 7, 9], 19⟩, ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩, ⟨4446500177423, 3, [2, 3, 6, 7], 26⟩, ⟨4450862252623, 2, [3, 4, 5, 6, 7], 23⟩,
  ⟨4455090111055, 2, [1, 3, 5, 7, 9], 22⟩, ⟨4459385078351, 2, [3, 4, 5, 7, 9], 22⟩, ⟨4434219255399, 3, [3, 4, 6, 8], 31⟩, ⟨4434252808975, 3, [3, 5, 6, 8], 31⟩, ⟨4434252809807, 3, [3, 5, 6, 8], 31⟩, ⟨4436300153359, 3, [2, 3, 4, 5], 30⟩,
  ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound589 : checkSeedIndex localPlan589 localIndex589 = true :=
  index_of_summary_map localPlan589 (by decide +kernel)

private def localTags589 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 3448164658741258348795619052101149706712837768236498975, 484908796926509071608498716780328629240126130912104459, 3448164658739854662753715032651046163324459491512877101,
  394623675865807697512017200737256991308822901835236904967, 2298771080231360411963249405649366951435411915359064132, 3927078284404075429324747538668223777602414632341471257, 395862808566892646715873827514736972143203717015235461163,
  105652464889272187769944103669016139762364396023857811499, 3639730985919905700247870014480779876118677491657999440, 392708073978033875957066790785740896266604827617949909031, 3831295851576018959288342646390504480319599329942245379,
  396156088100478162889071501237855511988170767409422729257, 3639730985919905678927973802494241449885448817724227620, 392708073978033875957066790785740896266604827617949909031, 399221140566570747018321192479789640312297754823439618051,
  3927078284404075429324747538668223778764642437992484937, 398550664997117757737990935026198459480574854130226167851, 3262586195247005422184179735145177843792189752161603648, 2969248110027757084802450593282578586891295414279012388,
  399125377132529443715075263855416533070949771009641742368, 2969248110027757063383897408405695699846759489280872501, 393372501760830026830016112621047028687775886890435149856, 4310151107806358926100722259711283617067026744866836482,
  2969248110027757063383897408405694610333386579583893567, 393372501760830026830016112621047028687775886890435149856, 1245160026074581549666395126349128713204155932267843586, 392324855003688354831329154746021156476409603035193606162,
  396826626513633219090890209021333815893827629094174199839, 3065036388862362857052744223633632371287641225523957770, 392324855003688354831329481487915200539075594914483011617, 1245159934552320192303491704125038912796521477646979103,
  3639730985919905678927973802494165374348972149657763858, 395581453425766873710693075339390672695479850956201459751, 2496329655512927419565137942879096076830602364195045409, 395772990431659527416539070884803108873545906099905888287,
  3256601254607680139049144342970455524458999447413198880, 393570017952141790857817645286637868798783116395353735204, 3256601254607680139049144342970379946981235082668605517, 395198319309393602497422000612641243593978346409516531748,
  103767619786750700137727491260413808702987158425624
]

private theorem localCoverage589 :
    indexedCliqueCoverage localPlan589 localIndex589 4434152146503 35184088737791 localTags589 = true := by decide +kernel

theorem localCovered589 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152146503 x) (upper : packedSubset x 35184088737791)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan589 localIndex589 localIndexSound589
    localCoverage589 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows589 kept (equal rfl ▸ correct) noClique absent

private def localKeys590 : List Nat := [4434152150567, 4434168927783, 4434219259431, 4434236036647, 4438447117863, 4438463895079, 4438514226727, 4438531003943, 4442742085159, 4442809194023]

private def localRows590 : List SemanticReceipt := [(ofCompact SevenBitmap.row447 SevenBitmap.bank447 SevenBitmap.checked447), (ofCompact SevenBitmap.row688 SevenBitmap.bank688 SevenBitmap.checked688), (ofCompact SevenBitmap.row742 SevenBitmap.bank742 SevenBitmap.checked742), (ofCompact SevenBitmap.row791 SevenBitmap.bank791 SevenBitmap.checked791), (ofCompact SevenBitmap.row917 SevenBitmap.bank917 SevenBitmap.checked917), (ofCompact SevenBitmap.row946 SevenBitmap.bank946 SevenBitmap.checked946), (ofCompact SevenBitmap.row976 SevenBitmap.bank976 SevenBitmap.checked976), (ofCompact SevenBitmap.row1000 SevenBitmap.bank1000 SevenBitmap.checked1000), (ofCompact SevenBitmap.row1087 SevenBitmap.bank1087 SevenBitmap.checked1087), (ofCompact SevenBitmap.row1114 SevenBitmap.bank1114 SevenBitmap.checked1114)]

private theorem alignedRows590 :
    localRows590.map SemanticReceipt.core = localKeys590.map (fun c => c % 2^36) := by rfl

private def localPlan590 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide), batch8[51]'(by decide), batch9[14]'(by decide),
  batch9[24]'(by decide), batch10[11]'(by decide), batch10[19]'(by decide), batch10[46]'(by decide), batch17[12]'(by decide), batch17[13]'(by decide),
  batch17[36]'(by decide), batch18[16]'(by decide), batch18[56]'(by decide), batch29[6]'(by decide), batch31[44]'(by decide), batch32[39]'(by decide),
  batch33[25]'(by decide), batch34[44]'(by decide), batch36[49]'(by decide), batch38[62]'(by decide), batch39[15]'(by decide), batch39[31]'(by decide),
  batch39[39]'(by decide), batch40[14]'(by decide), batch41[51]'(by decide), batch42[54]'(by decide), batch43[46]'(by decide), batch50[55]'(by decide),
  batch51[48]'(by decide), batch53[6]'(by decide), batch53[49]'(by decide), batch53[55]'(by decide), batch55[52]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys590.contains
  exactCore := true

private def localIndex590 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433078412839, 3, [0, 3, 4, 9], 27⟩, ⟨4433615537703, 3, [4, 7, 8, 9], 24⟩,
  ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4433111959079, 3, [4, 5, 8, 9], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩,
  ⟨4455626981927, 3, [1, 3, 7, 9], 27⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨22025264449063, 3, [6, 7, 9], 19⟩, ⟨4433078674983, 3, [4, 7, 8], 30⟩, ⟨4433095190055, 3, [0, 4, 6, 8], 35⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩,
  ⟨4433128736295, 3, [3, 4, 6, 8], 33⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4437943797287, 3, [3, 6, 7, 8], 35⟩, ⟨4441668347431, 3, [0, 3, 4, 6], 31⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4441685116455, 3, [4, 6, 7, 8], 39⟩,
  ⟨4441701893671, 3, [4, 6, 7, 8], 33⟩, ⟨4446500177447, 3, [1, 3, 6, 7], 26⟩, ⟨4450258273831, 3, [3, 4, 7, 9], 31⟩, ⟨4450325382695, 3, [4, 6, 7, 8], 28⟩, ⟨4458848208423, 3, [4, 5, 6, 7], 24⟩, ⟨4433179067943, 3, [3, 4, 6, 8], 33⟩,
  ⟨4437373379111, 3, [0, 6, 7], 33⟩, ⟨4450258282023, 3, [3, 4, 7], 28⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound590 : checkSeedIndex localPlan590 localIndex590 = true :=
  index_of_summary_map localPlan590 (by decide +kernel)

private def localTags590 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671292421, 104881762552456587511152460366261948472229076140051202084, 3639730985919905700024599981911973078701773124159016963, 393570045720292748918951760000527319722686974624780517415,
  4118641688536249953008549040915959535464172948297879584, 393468282822721165336138211504961375235350567606010445868, 3831295851576018959288342646390428755272139667634982912, 392324891632061616774921842384249362710354504327929462825,
  393659860751483402464327560531377887047765097470830448667, 3543948553069548484935046882003850807299966917430150214, 395485666541420534473335439629271375999355455270665256998, 3448164658739854662753715037595628343013953623660957709,
  3160818821779622307883596765808364633240507625206976520, 104790389379482730698224150948329443925522226277788155938, 3543948553069548484914278486812651363684060630811345991, 395485666541465136644297234717431374362649966857213640742,
  3543948553069548463693038371241534643255365165962498061, 395485666540885308421793898571351395639821316232084652070, 3831295851576018959288342646390504148262179367064440845, 392324891632061616775082805646827599809021707504820355113,
  3160818821779622307883271846162133219794409554437410826, 392797815933005318507929230293856993177589555464843296802, 3256601254607680139049467598819229287873895344015413248, 1819864853286767979791862131313315880308307362515845156,
  394336290567656538993748329647053728212543484394401759256, 395198304694979346947878071545588133960505157093535453214, 1395859620160078877448683162449594452873235
]

private theorem localCoverage590 :
    indexedCliqueCoverage localPlan590 localIndex590 4434152150535 35184088741415 localTags590 = true := by decide +kernel

theorem localCovered590 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152150535 x) (upper : packedSubset x 35184088741415)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan590 localIndex590 localIndexSound590
    localCoverage590 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows590 kept (equal rfl ▸ correct) noClique absent

private def localKeys591 : List Nat := [4434152150551, 4434168927767, 4434219259415, 4434236036631, 4438447117847, 4438463895063, 4438514226711, 4438531003927, 4442742085143, 4442809194007]

private def localRows591 : List SemanticReceipt := [(ofCompact SevenBitmap.row445 SevenBitmap.bank445 SevenBitmap.checked445), (ofCompact SevenBitmap.row686 SevenBitmap.bank686 SevenBitmap.checked686), (ofCompact SevenBitmap.row740 SevenBitmap.bank740 SevenBitmap.checked740), (ofCompact SevenBitmap.row789 SevenBitmap.bank789 SevenBitmap.checked789), (ofCompact SevenBitmap.row915 SevenBitmap.bank915 SevenBitmap.checked915), (ofCompact SevenBitmap.row944 SevenBitmap.bank944 SevenBitmap.checked944), (ofCompact SevenBitmap.row974 SevenBitmap.bank974 SevenBitmap.checked974), (ofCompact SevenBitmap.row998 SevenBitmap.bank998 SevenBitmap.checked998), (ofCompact SevenBitmap.row1086 SevenBitmap.bank1086 SevenBitmap.checked1086), (ofCompact SevenBitmap.row1113 SevenBitmap.bank1113 SevenBitmap.checked1113)]

private theorem alignedRows591 :
    localRows591.map SemanticReceipt.core = localKeys591.map (fun c => c % 2^36) := by rfl

private def localPlan591 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[58]'(by decide), batch2[16]'(by decide), batch2[37]'(by decide), batch2[61]'(by decide), batch4[14]'(by decide),
  batch7[27]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide), batch11[60]'(by decide), batch12[11]'(by decide), batch13[36]'(by decide),
  batch15[11]'(by decide), batch15[47]'(by decide), batch17[6]'(by decide), batch17[35]'(by decide), batch18[58]'(by decide), batch20[45]'(by decide),
  batch24[43]'(by decide), batch25[33]'(by decide), batch26[49]'(by decide), batch31[61]'(by decide), batch34[29]'(by decide), batch37[26]'(by decide),
  batch37[57]'(by decide), batch38[23]'(by decide), batch39[33]'(by decide), batch41[47]'(by decide), batch41[61]'(by decide), batch43[30]'(by decide),
  batch47[16]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide), batch55[46]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys591.contains
  exactCore := true

private def localIndex591 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4433615283735, 3, [0, 3, 4, 9], 27⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433648829975, 3, [4, 5, 8, 9], 27⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩, ⟨4436299633175, 3, [4, 6, 7], 26⟩, ⟨4437943800343, 3, [3, 6, 7, 8], 27⟩,
  ⟨4442289095191, 3, [4, 6, 7, 8], 31⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4451332018711, 3, [3, 4, 7, 9], 24⟩, ⟨4455157219863, 3, [0, 6, 7, 8], 28⟩, ⟨22026338193943, 3, [4, 7, 9], 19⟩, ⟨4433615545879, 3, [4, 7, 8], 30⟩,
  ⟨4433632060951, 3, [0, 4, 6, 8], 35⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433665607191, 3, [3, 4, 6, 8], 33⟩, ⟨4433095447047, 3, [4, 6, 7, 8], 33⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4442205218327, 3, [0, 3, 4, 6], 31⟩,
  ⟨4442205472279, 3, [4, 7, 8], 30⟩, ⟨4442238764567, 3, [4, 6, 7, 8], 33⟩, ⟨4442758861335, 3, [4, 6, 7, 8], 39⟩, ⟨4450862253591, 3, [4, 6, 7, 8], 28⟩, ⟨4451332026903, 3, [3, 4, 7], 26⟩, ⟨4459385079319, 3, [4, 5, 6, 7], 24⟩,
  ⟨4433715938839, 3, [3, 4, 6, 8], 33⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4709030052375, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound591 : checkSeedIndex localPlan591 localIndex591 = true :=
  index_of_summary_map localPlan591 (by decide +kernel)

private def localTags591 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516418430924454274710520315550317597990114647209345062, 3831295851576018959288342651302369696870582327552970753, 392324855094253076261404314160368936104749925921897250857,
  4501769958324537076477600872235381652551101162167799843, 394144683318942177645975565353303145484893875876759670806, 4118641688536249953008549040915959535464155373025300496, 3262587655945801655166827209217058938777604510138171436,
  102774549030908375012633777707996239332708064308580646948, 3735513418747962489246745541435305489699897283369635848, 392995368662259414574033747966106914306606724866655191080, 392324862311196541485843745764445320058974825640675840000,
  3448164658739854662753715032651121943700646008234905606, 393086674447265143939932324916440889403672209285217386533, 3735513418747962489246745541434096656112032560464334886, 392995370123761051905118399332810437953485137488877518888,
  3735513418747962489246745536482261420725790689229869056, 392995368662259414573966247076964132826344449519032795176, 4118641688536249953008549040915959535464172905348534272, 394048909654701615271460916709994909040972915442461900844,
  3448164658739854662753715032651046163324477053903441933, 3454101369065524128778017227810246040302804517007659011, 392606253990397082379418389884082980607575470345652539395, 2394559359065967588034730395613119338054497730115801088,
  395006766136441921195007059255532209579789217150938316826, 394719391069671950014548424096285527570765861679389474847, 325395044296442592363975751176216
]

private theorem localCoverage591 :
    indexedCliqueCoverage localPlan591 localIndex591 4434152150551 35184088741399 localTags591 = true := by decide +kernel

theorem localCovered591 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152150551 x) (upper : packedSubset x 35184088741399)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan591 localIndex591 localIndexSound591
    localCoverage591 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows591 kept (equal rfl ▸ correct) noClique absent

private def localKeys592 : List Nat := [4434152150583, 4434168927799, 4434219259447, 4434236036663, 4438447117879, 4438463895095, 4438514226743, 4438531003959]

private def localRows592 : List SemanticReceipt := [(ofCompact SevenBitmap.row449 SevenBitmap.bank449 SevenBitmap.checked449), (ofCompact SevenBitmap.row690 SevenBitmap.bank690 SevenBitmap.checked690), (ofCompact SevenBitmap.row744 SevenBitmap.bank744 SevenBitmap.checked744), (ofCompact SevenBitmap.row793 SevenBitmap.bank793 SevenBitmap.checked793), (ofCompact SevenBitmap.row919 SevenBitmap.bank919 SevenBitmap.checked919), (ofCompact SevenBitmap.row948 SevenBitmap.bank948 SevenBitmap.checked948), (ofCompact SevenBitmap.row978 SevenBitmap.bank978 SevenBitmap.checked978), (ofCompact SevenBitmap.row1002 SevenBitmap.bank1002 SevenBitmap.checked1002)]

private theorem alignedRows592 :
    localRows592.map SemanticReceipt.core = localKeys592.map (fun c => c % 2^36) := by rfl

private def localPlan592 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[26]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch2[10]'(by decide), batch2[27]'(by decide), batch2[61]'(by decide), batch4[14]'(by decide),
  batch7[1]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide), batch11[60]'(by decide), batch13[36]'(by decide), batch13[40]'(by decide),
  batch15[11]'(by decide), batch15[47]'(by decide), batch16[5]'(by decide), batch16[54]'(by decide), batch18[16]'(by decide), batch20[45]'(by decide),
  batch24[43]'(by decide), batch25[33]'(by decide), batch26[49]'(by decide), batch31[61]'(by decide), batch34[29]'(by decide), batch37[22]'(by decide),
  batch37[26]'(by decide), batch37[53]'(by decide), batch38[23]'(by decide), batch39[31]'(by decide), batch41[61]'(by decide), batch43[48]'(by decide),
  batch47[16]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys592.contains
  exactCore := true

private def localIndex592 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910503959, 3, [2, 7, 8, 9], 27⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615283735, 3, [0, 3, 4, 9], 27⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433648833079, 3, [4, 5, 8, 9], 27⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩, ⟨4437943800343, 3, [3, 6, 7, 8], 27⟩, ⟨4437944058391, 3, [2, 5, 7, 8], 43⟩,
  ⟨4442289095191, 3, [4, 6, 7, 8], 31⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795147831, 3, [4, 7, 8, 9], 28⟩, ⟨4450862252599, 3, [0, 6, 7, 8], 27⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4433615545879, 3, [4, 7, 8], 30⟩,
  ⟨4433632060951, 3, [0, 4, 6, 8], 35⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433665607191, 3, [3, 4, 6, 8], 33⟩, ⟨4433095447047, 3, [4, 6, 7, 8], 33⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4442205210167, 3, [4, 7, 8, 9], 21⟩,
  ⟨4442205218327, 3, [0, 3, 4, 6], 31⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442238764567, 3, [4, 6, 7, 8], 33⟩, ⟨4441685116455, 3, [4, 6, 7, 8], 39⟩, ⟨4451332026903, 3, [3, 4, 7], 26⟩, ⟨4459921953303, 3, [3, 4, 6, 7], 30⟩,
  ⟨4433715938839, 3, [3, 4, 6, 8], 33⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound592 : checkSeedIndex localPlan592 localIndex592 = true :=
  index_of_summary_map localPlan592 (by decide +kernel)

private def localTags592 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 395964533397872704205949301267477560501961381219842588710, 394432068525459575802695821452463901604115030234469175297, 4118641688536249953008549040915959535464172978362650631,
  394234530593154101258304943062948613283119443825331732524, 3831295851576018959288342646390428755272139706289295360, 392324855094721391910573457246341185948667868555298668585, 394336245261261893098508540920402829519144257618423451669,
  393180955894962812196090577085393415427884241495148068897, 2969248201149994061021452747641706648108204744263992381, 2400563299025864660530701297230943177075030120076476448, 4118641688536249953008549040915959535464155373025296410,
  395485624224263386076083598001353230945473238594971697196, 393180955894962812196090577085393415427884241495148068897, 3065036479917697278703302459243135874897689554785993824, 393180955894962812196090577085393415427884241495148068897,
  3448164658741243716508456981247160176962104372981990448, 393086744600414171592801868604106574262344274122266509349, 2394559359067359002710953456690893382148545516680908838, 395294054974190180876170774006067898486126971298772877338,
  2496296041088162247842173088787569749157828986371440673, 392612208239033701279856708094125120535776082929584701471, 3448164658739854662753715032651046163324459491781185563, 393276720789525908754950166713415419492932536516346908682,
  394521857339738420617654713970370356625199180477581561856, 17639700697113
]

private theorem localCoverage592 :
    indexedCliqueCoverage localPlan592 localIndex592 4434152150583 35184088741431 localTags592 = true := by decide +kernel

theorem localCovered592 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152150583 x) (upper : packedSubset x 35184088741431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan592 localIndex592 localIndexSound592
    localCoverage592 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows592 kept (equal rfl ▸ correct) noClique absent

private def localKeys593 : List Nat := [4434152150543, 4434168927759, 4434219259407, 4434236036623, 4438447117839, 4438463895055, 4438514226703, 4438531003919, 4442742085135, 4442809193999]

private def localRows593 : List SemanticReceipt := [(ofCompact SevenBitmap.row444 SevenBitmap.bank444 SevenBitmap.checked444), (ofCompact SevenBitmap.row685 SevenBitmap.bank685 SevenBitmap.checked685), (ofCompact SevenBitmap.row739 SevenBitmap.bank739 SevenBitmap.checked739), (ofCompact SevenBitmap.row788 SevenBitmap.bank788 SevenBitmap.checked788), (ofCompact SevenBitmap.row914 SevenBitmap.bank914 SevenBitmap.checked914), (ofCompact SevenBitmap.row943 SevenBitmap.bank943 SevenBitmap.checked943), (ofCompact SevenBitmap.row973 SevenBitmap.bank973 SevenBitmap.checked973), (ofCompact SevenBitmap.row997 SevenBitmap.bank997 SevenBitmap.checked997), (ofCompact SevenBitmap.row1085 SevenBitmap.bank1085 SevenBitmap.checked1085), (ofCompact SevenBitmap.row1112 SevenBitmap.bank1112 SevenBitmap.checked1112)]

private theorem alignedRows593 :
    localRows593.map SemanticReceipt.core = localKeys593.map (fun c => c % 2^36) := by rfl

private def localPlan593 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch8[7]'(by decide), batch8[52]'(by decide), batch9[15]'(by decide),
  batch9[25]'(by decide), batch10[10]'(by decide), batch10[20]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide), batch17[51]'(by decide),
  batch17[62]'(by decide), batch18[0]'(by decide), batch18[34]'(by decide), batch18[55]'(by decide), batch29[7]'(by decide), batch31[43]'(by decide),
  batch32[40]'(by decide), batch33[26]'(by decide), batch34[46]'(by decide), batch36[48]'(by decide), batch38[63]'(by decide), batch39[16]'(by decide),
  batch39[30]'(by decide), batch39[40]'(by decide), batch40[13]'(by decide), batch41[53]'(by decide), batch42[55]'(by decide), batch43[47]'(by decide),
  batch50[57]'(by decide), batch51[46]'(by decide), batch53[7]'(by decide), batch53[53]'(by decide), batch55[44]'(by decide), batch55[45]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys593.contains
  exactCore := true

private def localIndex593 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433078415887, 3, [2, 3, 4, 9], 27⟩, ⟨4433615540751, 3, [4, 7, 8, 9], 24⟩,
  ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4433111962127, 3, [4, 5, 8, 9], 27⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩,
  ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨5533126903311, 2, [3, 5, 7, 8, 9], 17⟩, ⟨22025801319951, 3, [3, 4, 7, 9], 19⟩, ⟨4433078678031, 3, [4, 7, 8], 30⟩, ⟨4434168931855, 3, [2, 4, 6, 8], 31⟩,
  ⟨4434185708047, 3, [4, 5, 6, 8], 31⟩, ⟨4433128739343, 3, [3, 4, 6, 8], 33⟩, ⟨4435225891343, 3, [2, 4, 7, 8], 32⟩, ⟨4437943797263, 3, [2, 3, 5, 8], 39⟩, ⟨4441668350479, 3, [2, 3, 4, 6], 31⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩,
  ⟨4442221987343, 3, [4, 6, 7, 8], 31⟩, ⟨4441701896719, 3, [4, 6, 7, 8], 33⟩, ⟨4446500177423, 3, [2, 3, 6, 7], 26⟩, ⟨4450258276879, 3, [3, 4, 7, 9], 31⟩, ⟨4450325385743, 3, [4, 6, 7, 8], 28⟩, ⟨4458848211471, 3, [4, 5, 6, 7], 24⟩,
  ⟨4433179070991, 3, [3, 4, 6, 8], 33⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4450258285071, 3, [3, 4, 7], 28⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound593 : checkSeedIndex localPlan593 localIndex593 = true :=
  index_of_summary_map localPlan593 (by decide +kernel)

private def localTags593 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392516427200625611909999507326129544733353448700000010278, 3831295851576018959288342651315668010013551811685781505, 393378435548086911833824571948310350816880127684316430377,
  4501769958324537076477600872235381652551101162167799837, 394815166194745119877886271491052061071580269851951697935, 4118641688536249953008549040915959535464155373025300500, 3262580348682920815859504202646985570193177971201605676,
  105743804447730686717303825025339027552834442161178345508, 3735513418747962489246745541429261063514038601989033998, 392324894555510899859782391302779682319577154217610641448, 393378447149535290752353436530871826757582037568395677707,
  3448164658739854662753715032651121833021870433017335818, 393661405582331934662655820208870457599002589587239731237, 3735513418747962489246745541424425323345188016583938081, 392324896017012537190685309506464515035860173873543184424,
  3735513418747962489246745536482261420727761035541942283, 392324894555510899859782391302779682319577154217610641448, 4118641688536249953008549040915959535464172931118600203, 394623601328800479477336806810618556757465462576490938412,
  3448164658739854662753715032651046163324477032428146708, 3454117445628136259107178714618015078138762811813859333, 392797815933005318486713183262476769237078816879582973957, 2394559359065967588008767326755986099487069060515631115,
  394240509596843046883513043106055289753951786158530691098, 394048931577917503440337525492122832294936992673972617247, 324998895021261406165087841292305
]

private theorem localCoverage593 :
    indexedCliqueCoverage localPlan593 localIndex593 4434152150543 35184088741391 localTags593 = true := by decide +kernel

theorem localCovered593 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152150543 x) (upper : packedSubset x 35184088741391)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan593 localIndex593 localIndexSound593
    localCoverage593 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows593 kept (equal rfl ▸ correct) noClique absent

private def localKeys594 : List Nat := [4434152150575, 4434168927791, 4434219259439, 4434236036655, 4438447117871, 4438463895087, 4438514226735, 4438531003951]

private def localRows594 : List SemanticReceipt := [(ofCompact SevenBitmap.row448 SevenBitmap.bank448 SevenBitmap.checked448), (ofCompact SevenBitmap.row689 SevenBitmap.bank689 SevenBitmap.checked689), (ofCompact SevenBitmap.row743 SevenBitmap.bank743 SevenBitmap.checked743), (ofCompact SevenBitmap.row792 SevenBitmap.bank792 SevenBitmap.checked792), (ofCompact SevenBitmap.row918 SevenBitmap.bank918 SevenBitmap.checked918), (ofCompact SevenBitmap.row947 SevenBitmap.bank947 SevenBitmap.checked947), (ofCompact SevenBitmap.row977 SevenBitmap.bank977 SevenBitmap.checked977), (ofCompact SevenBitmap.row1001 SevenBitmap.bank1001 SevenBitmap.checked1001)]

private theorem alignedRows594 :
    localRows594.map SemanticReceipt.core = localKeys594.map (fun c => c % 2^36) := by rfl

private def localPlan594 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[22]'(by decide), batch8[7]'(by decide), batch9[14]'(by decide),
  batch9[24]'(by decide), batch10[19]'(by decide), batch13[57]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide), batch17[36]'(by decide),
  batch18[16]'(by decide), batch18[34]'(by decide), batch18[52]'(by decide), batch31[61]'(by decide), batch33[25]'(by decide), batch34[44]'(by decide),
  batch36[48]'(by decide), batch38[51]'(by decide), batch39[15]'(by decide), batch39[30]'(by decide), batch39[39]'(by decide), batch40[13]'(by decide),
  batch40[15]'(by decide), batch41[51]'(by decide), batch42[50]'(by decide), batch50[55]'(by decide), batch53[53]'(by decide), batch55[35]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys594.contains
  exactCore := true

private def localIndex594 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433615537703, 3, [4, 7, 8, 9], 24⟩,
  ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433111959079, 3, [4, 5, 8, 9], 27⟩, ⟨4437910503951, 3, [2, 7, 8, 9], 27⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4455626981927, 3, [1, 3, 7, 9], 27⟩,
  ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨5533126903311, 2, [3, 5, 7, 8, 9], 17⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨4433095447047, 3, [4, 6, 7, 8], 33⟩, ⟨4433128736295, 3, [3, 4, 6, 8], 33⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩,
  ⟨4437943797263, 3, [2, 3, 5, 8], 39⟩, ⟨4441668339247, 3, [4, 7, 8, 9], 21⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4442221987343, 3, [4, 6, 7, 8], 31⟩, ⟨4441701893671, 3, [4, 6, 7, 8], 33⟩, ⟨4446500177423, 3, [2, 3, 6, 7], 26⟩,
  ⟨4446500180495, 3, [3, 4, 6, 7], 31⟩, ⟨4450258273831, 3, [3, 4, 7, 9], 31⟩, ⟨4450862252591, 3, [1, 6, 7, 8], 27⟩, ⟨4433179067943, 3, [3, 4, 6, 8], 33⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4458848208423, 3, [3, 4, 6, 7], 37⟩
]

private theorem localIndexSound594 : checkSeedIndex localPlan594 localIndex594 = true :=
  index_of_summary_map localPlan594 (by decide +kernel)

private def localTags594 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 395006716378014670664894528707857102449992153061961170982, 393474244197402021957192672523646631293756842092326359042, 4118641688536249953008549040915959535464172952592846849,
  393372501851417036733732247573684855129302110623463571500, 3831295851576018959288342646390428755272139659044917248, 392324846325488557070372936523835386707476084441433702441, 394815150117648675492678747657286478776714468208656125978,
  393659860751483402464327560531377887047765097470830444577, 2969248201194597252856310082902515800281247867328267343, 2400550145578031598512840523696284500633338207073796128, 4118641688536249953008549040915959535464155373025296410,
  394336258414620516714180385259238120924670802564345692204, 393659860751483402464327560531377887047765097470830444577, 3065036480006900940082927981113091245863676609226081359, 393659860751483402464327560531377887047765097470830444577,
  3448164658741244737376326931489436138212105413169513551, 393565624611027816268726056598735099811651810960335044645, 2394559359067357301247196200329504715740117999024869404, 394240464289911784521645002532011155620000046017421443098,
  2496297502344491721843621675766623084874518896612343841, 392707993594865028328326123074632716717726245577415458847, 399700791311
]

private theorem localCoverage594 :
    indexedCliqueCoverage localPlan594 localIndex594 4434152150575 35184088741423 localTags594 = true := by decide +kernel

theorem localCovered594 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152150575 x) (upper : packedSubset x 35184088741423)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan594 localIndex594 localIndexSound594
    localCoverage594 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows594 kept (equal rfl ▸ correct) noClique absent

private def localKeys595 : List Nat := [4434152150559, 4434168927775, 4434219259423, 4434236036639, 4438447117855, 4438463895071, 4438514226719, 4438531003935]

private def localRows595 : List SemanticReceipt := [(ofCompact SevenBitmap.row446 SevenBitmap.bank446 SevenBitmap.checked446), (ofCompact SevenBitmap.row687 SevenBitmap.bank687 SevenBitmap.checked687), (ofCompact SevenBitmap.row741 SevenBitmap.bank741 SevenBitmap.checked741), (ofCompact SevenBitmap.row790 SevenBitmap.bank790 SevenBitmap.checked790), (ofCompact SevenBitmap.row916 SevenBitmap.bank916 SevenBitmap.checked916), (ofCompact SevenBitmap.row945 SevenBitmap.bank945 SevenBitmap.checked945), (ofCompact SevenBitmap.row975 SevenBitmap.bank975 SevenBitmap.checked975), (ofCompact SevenBitmap.row999 SevenBitmap.bank999 SevenBitmap.checked999)]

private theorem alignedRows595 :
    localRows595.map SemanticReceipt.core = localKeys595.map (fun c => c % 2^36) := by rfl

private def localPlan595 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[24]'(by decide), batch0[62]'(by decide), batch1[26]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[54]'(by decide), batch2[16]'(by decide), batch2[37]'(by decide), batch2[61]'(by decide), batch4[14]'(by decide),
  batch7[0]'(by decide), batch11[44]'(by decide), batch11[51]'(by decide), batch11[60]'(by decide), batch13[36]'(by decide), batch13[40]'(by decide),
  batch15[11]'(by decide), batch15[47]'(by decide), batch17[6]'(by decide), batch17[35]'(by decide), batch18[55]'(by decide), batch20[45]'(by decide),
  batch24[43]'(by decide), batch25[33]'(by decide), batch26[49]'(by decide), batch31[61]'(by decide), batch34[29]'(by decide), batch37[26]'(by decide),
  batch37[52]'(by decide), batch38[23]'(by decide), batch38[55]'(by decide), batch39[30]'(by decide), batch40[36]'(by decide), batch41[47]'(by decide),
  batch43[48]'(by decide), batch47[16]'(by decide), batch51[39]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide), batch55[45]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys595.contains
  exactCore := true

private def localIndex595 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615540759, 3, [4, 7, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910503959, 3, [2, 7, 8, 9], 27⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22025818096151, 2, [2, 4, 7, 8, 9], 13⟩, ⟨4433615283735, 3, [0, 3, 4, 9], 27⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433648833055, 3, [4, 5, 8, 9], 27⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩, ⟨4435796316695, 2, [1, 4, 5, 6, 8], 25⟩, ⟨4435829871127, 3, [0, 4, 6, 8], 28⟩, ⟨4437943800343, 3, [3, 6, 7, 8], 27⟩, ⟨4437944058391, 3, [2, 5, 7, 8], 43⟩,
  ⟨4442289095191, 3, [4, 6, 7, 8], 31⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4451332018711, 3, [3, 4, 7, 9], 24⟩, ⟨4455157219863, 3, [0, 6, 7, 8], 28⟩, ⟨22025801319951, 3, [3, 4, 7, 9], 19⟩, ⟨4433615545879, 3, [4, 7, 8], 30⟩,
  ⟨4433632060951, 3, [0, 4, 6, 8], 35⟩, ⟨4433648841239, 3, [4, 5, 6, 8], 39⟩, ⟨4433665607191, 3, [3, 4, 6, 8], 33⟩, ⟨4433095447047, 3, [4, 6, 7, 8], 33⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4442205218327, 3, [0, 3, 4, 6], 31⟩,
  ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4442238764567, 3, [4, 6, 7, 8], 33⟩, ⟨4441668342303, 3, [4, 7, 8, 9], 21⟩, ⟨4442221987343, 3, [4, 6, 7, 8], 31⟩, ⟨4450795155999, 3, [1, 4, 7, 8], 32⟩, ⟨4450862253591, 3, [4, 6, 7, 8], 28⟩,
  ⟨4459921953303, 3, [3, 4, 6, 7], 30⟩, ⟨4433715938839, 3, [3, 4, 6, 8], 33⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound595 : checkSeedIndex localPlan595 localIndex595 = true :=
  index_of_summary_map localPlan595 (by decide +kernel)

private def localTags595 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 393086719754507228722748008520258335898767814438798360613, 395383905081286683853452129571544700754829656863157588007, 3927078284404075429324747538668223778756479496164413481,
  3454101369156122628852814440062546849405310500906729515, 3735513418747962489246745536482261420730012813880201236, 392995370123783352650228659562493834895234018501810782248, 392324855095122805664553908585261984115870291997103427584,
  4501769958324537076477600872235381652551101162167799843, 2496313578907104192455150009249751929487149176099639318, 395868761263351414358669664903690081090889401494465937439, 3927078284404075429324747538668223777602414632341471257,
  392803749720396010705520356025437973812537559555980918827, 4501769958324537076477600872235381652551101162167799841, 2975215512424414354368426312850351628627861560800251913, 4501769958324537076477600872235381652551101162167795744,
  3256601345640707009817487537920138386875994574483820553, 105743804447596882246112641286489813243198551992142463012, 2298771171420505770310157502728289928192869676488265736, 392324847696181550424895683626495932396271733308854501401,
  392612228700101214854130543382844262146238894773838614558, 393665803308173813043177397736118293348131366824021262362, 3256601254607680139049144342970379946981252666534596611, 3448164658739854662754039714628581462631036540762587172,
  2394559359067359002700569813723863469862494081646596106, 1163300912068587753495
]

private theorem localCoverage595 :
    indexedCliqueCoverage localPlan595 localIndex595 4434152150559 35184088741439 localTags595 = true := by decide +kernel

theorem localCovered595 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152150559 x) (upper : packedSubset x 35184088741439)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan595 localIndex595 localIndexSound595
    localCoverage595 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows595 kept (equal rfl ▸ correct) noClique absent

private def localKeys596 : List Nat := []

private def localRows596 : List SemanticReceipt := []

private theorem alignedRows596 :
    localRows596.map SemanticReceipt.core = localKeys596.map (fun c => c % 2^36) := by rfl

private def localPlan596 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch4[14]'(by decide), batch8[42]'(by decide), batch8[43]'(by decide), batch8[46]'(by decide),
  batch8[49]'(by decide), batch8[50]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide),
  batch9[25]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch12[5]'(by decide), batch12[6]'(by decide), batch15[44]'(by decide),
  batch17[2]'(by decide), batch17[3]'(by decide), batch17[51]'(by decide), batch18[16]'(by decide), batch28[1]'(by decide), batch31[38]'(by decide),
  batch32[32]'(by decide), batch32[33]'(by decide), batch32[36]'(by decide), batch33[39]'(by decide), batch34[44]'(by decide), batch38[53]'(by decide),
  batch38[54]'(by decide), batch38[60]'(by decide), batch41[52]'(by decide), batch50[4]'(by decide), batch50[10]'(by decide), batch53[49]'(by decide),
  batch53[54]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys596.contains
  exactCore := true

private def localIndex596 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4434152146711, 3, [3, 4, 8, 9], 31⟩, ⟨4434152146727, 3, [3, 4, 8, 9], 21⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4436299629335, 3, [2, 3, 7, 8], 33⟩, ⟨4446500176663, 3, [0, 3, 7, 8], 35⟩,
  ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4434152154919, 3, [0, 3, 4, 8], 33⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩,
  ⟨4434185701143, 3, [3, 5, 6, 8], 39⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4442742081303, 3, [3, 4, 7, 8], 33⟩,
  ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩, ⟨4441668342543, 3, [3, 4, 7, 8], 33⟩, ⟨4450258274087, 3, [3, 4, 7, 8], 33⟩, ⟨4434219255599, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩,
  ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩
]

private theorem localIndexSound596 : checkSeedIndex localPlan596 localIndex596 = true :=
  index_of_summary_map localPlan596 (by decide +kernel)

private def localTags596 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3448164658741247800037052126951174187446650387174653985, 3160818821781016806316848426145692801725594563338698789, 3256601345908325139828956396181195506938956313597837346,
  395006755905997350885145846574704035214774873974347464740, 2490341791983227017628437837893593549812904577480462361, 3448164658741247459687185267584834856840380782559100959, 1251149259717456930538063193847834870054349944607739907,
  392324849157681805507717481931281825611277524411463434258, 394623627635919160199105807558044864130428292230035607571, 2490341791983227017628437837893517659906940902863671310, 3448164658741248140246728397168895092887046278994722847,
  1251147798193522257255091438012353732439399911503695877, 392420633051989198223170715027848385367819734918464995346, 394719417376210805916637760600781289595974865967812317202, 2969248110027757063383897408405693855170100146710712333,
  392606253990397082400670784419573903898675295695623225376, 92166082205191368664569954376337399112426255945728
]

private theorem localCoverage596 :
    indexedCliqueCoverage localPlan596 localIndex596 4434152150791 35184088741695 localTags596 = true := by decide +kernel

theorem localCovered596 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152150791 x) (upper : packedSubset x 35184088741695)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan596 localIndex596 localIndexSound596
    localCoverage596 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows596 kept (equal rfl ▸ correct) noClique absent

private def localKeys597 : List Nat := []

private def localRows597 : List SemanticReceipt := []

private theorem alignedRows597 :
    localRows597.map SemanticReceipt.core = localKeys597.map (fun c => c % 2^36) := by rfl

private def localPlan597 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[58]'(by decide), batch3[55]'(by decide), batch3[61]'(by decide),
  batch4[14]'(by decide), batch4[15]'(by decide), batch5[59]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide), batch7[2]'(by decide),
  batch8[42]'(by decide), batch8[50]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch10[52]'(by decide), batch10[55]'(by decide),
  batch11[57]'(by decide), batch14[24]'(by decide), batch15[47]'(by decide), batch15[59]'(by decide), batch16[55]'(by decide), batch17[3]'(by decide),
  batch19[22]'(by decide), batch20[43]'(by decide), batch25[24]'(by decide), batch27[58]'(by decide), batch27[61]'(by decide), batch28[0]'(by decide),
  batch28[3]'(by decide), batch31[36]'(by decide), batch32[33]'(by decide), batch33[39]'(by decide), batch34[29]'(by decide), batch34[43]'(by decide),
  batch37[23]'(by decide), batch38[54]'(by decide), batch40[14]'(by decide), batch40[32]'(by decide), batch41[50]'(by decide), batch49[43]'(by decide),
  batch50[4]'(by decide), batch50[5]'(by decide), batch50[8]'(by decide), batch52[15]'(by decide), batch53[51]'(by decide), batch55[43]'(by decide),
  batch55[46]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys597.contains
  exactCore := true

private def localIndex597 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩,
  ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434152146711, 3, [3, 4, 8, 9], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435829867159, 2, [2, 3, 4, 5, 6], 25⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450862252695, 2, [3, 4, 5, 6, 7], 22⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩,
  ⟨4433615275703, 3, [3, 4, 8, 9], 27⟩, ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4434152146599, 3, [3, 4, 8, 9], 31⟩, ⟨4434152146583, 3, [3, 4, 8, 9], 21⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152157847, 3, [0, 3, 4, 8], 33⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4434219255575, 3, [3, 4, 6, 8], 31⟩, ⟨4435762759191, 3, [0, 4, 7, 8], 32⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩,
  ⟨4442205210263, 3, [3, 4, 6, 7], 33⟩, ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩, ⟨4446500177447, 3, [1, 3, 6, 7], 26⟩, ⟨4450795144855, 3, [3, 4, 7, 8], 33⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4434185701031, 3, [3, 5, 6, 8], 39⟩,
  ⟨4434219255599, 3, [3, 4, 6, 8], 31⟩, ⟨4434219255463, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258511, 3, [3, 4, 6, 8], 31⟩, ⟨4442742081191, 3, [3, 4, 7, 8], 33⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290327, 2, [5, 6, 7, 8, 9], 22⟩,
  ⟨4709030052375, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound597 : checkSeedIndex localPlan597 localIndex597 = true :=
  index_of_summary_map localPlan597 (by decide +kernel)

private def localTags597 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 395479683129520624010206917844766722185148794332875128864, 1245160026587504133766048510298768259169977566583721992, 395575465562370981204075225996185739084841502648114020370,
  393186952527301624070527488851531843794533138377650212873, 395575467023894919960746601040976940807249749846988230656, 395575468485418858377140801461688289561295571425308512309, 395772975907453176227418888916610400027948108536467492916,
  395192340215608269827898100492399052183295927250947538957, 397018144611236941865569062518856240866633023581031436288, 2394559359065967566777140790246541516546569590459469856, 3256601345796812566525914418533449074309513316203954202,
  392516411191122360417916301033346120899165859229328277540, 392414692047788846272123596505689116787986962591989760013, 397018119765686793224044956296865504779673274418226139143, 2490341791983227017628437837893593180876052787041144849,
  3448164658741246098490217724667610392531825344856981535, 6040190517281371889973868582649127026361530856507445249, 3065036388862362857052744223633632370145961114645823491, 395868796340126638275108772034206037126835135152392372257,
  3065036388862362857052744223633632370134438361905238037, 393761606202203203532380624762208951777415872533066022945, 2490341791983227017628437837893517658774004164553543692, 397113900652359589714628417845185042111372711109481988127,
  2969248110027757063383897408405769357692749436449722385, 393953191528078120926059100819055156870764943900288286752, 2969248110027757063383897408405693855168974225329164292, 393953178374563384947932836985883199943480464592672456736,
  1439999539809245466628
]

private theorem localCoverage597 :
    indexedCliqueCoverage localPlan597 localIndex597 4434152150663 35184088741823 localTags597 = true := by decide +kernel

theorem localCovered597 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152150663 x) (upper : packedSubset x 35184088741823)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan597 localIndex597 localIndexSound597
    localCoverage597 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows597 kept (equal rfl ▸ correct) noClique absent

private def localKeys598 : List Nat := []

private def localRows598 : List SemanticReceipt := []

private theorem alignedRows598 :
    localRows598.map SemanticReceipt.core = localKeys598.map (fun c => c % 2^36) := by rfl

private def localPlan598 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[21]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[51]'(by decide),
  batch2[55]'(by decide), batch3[10]'(by decide), batch3[56]'(by decide), batch4[14]'(by decide), batch4[15]'(by decide), batch5[59]'(by decide),
  batch5[60]'(by decide), batch7[2]'(by decide), batch8[41]'(by decide), batch8[44]'(by decide), batch8[48]'(by decide), batch9[9]'(by decide),
  batch9[10]'(by decide), batch9[24]'(by decide), batch9[25]'(by decide), batch10[0]'(by decide), batch10[52]'(by decide), batch10[53]'(by decide),
  batch12[4]'(by decide), batch14[24]'(by decide), batch15[47]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide), batch17[51]'(by decide),
  batch17[62]'(by decide), batch25[24]'(by decide), batch25[26]'(by decide), batch28[2]'(by decide), batch31[37]'(by decide), batch32[31]'(by decide),
  batch32[34]'(by decide), batch34[46]'(by decide), batch37[23]'(by decide), batch37[25]'(by decide), batch38[52]'(by decide), batch38[58]'(by decide),
  batch41[54]'(by decide), batch50[3]'(by decide), batch50[6]'(by decide), batch50[8]'(by decide), batch53[52]'(by decide), batch55[44]'(by decide),
  batch55[45]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys598.contains
  exactCore := true

private def localIndex598 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4437910241935, 3, [3, 7, 8, 9], 27⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615278679, 3, [3, 4, 8, 9], 24⟩,
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615275607, 3, [3, 4, 8, 9], 27⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4433078404711, 3, [3, 4, 8, 9], 27⟩, ⟨4434152149583, 3, [3, 4, 8, 9], 21⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4446500180503, 3, [3, 4, 6, 7], 31⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩,
  ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4433648833111, 3, [3, 5, 6, 8], 35⟩, ⟨4434152157775, 3, [2, 3, 4, 8], 33⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433111959143, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩, ⟨4435225891343, 3, [2, 4, 7, 8], 32⟩, ⟨4442205210263, 3, [3, 4, 6, 7], 33⟩, ⟨4442205213271, 3, [3, 4, 7, 8], 31⟩, ⟨4441668339303, 3, [3, 4, 7, 8], 33⟩, ⟨4441668342351, 3, [3, 4, 6, 7], 33⟩,
  ⟨4450258276943, 3, [3, 4, 7, 8], 33⟩, ⟨4434219255399, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258455, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258511, 3, [3, 4, 6, 8], 31⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩,
  ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound598 : checkSeedIndex localPlan598 localIndex598 = true :=
  index_of_summary_map localPlan598 (by decide +kernel)

private def localTags598 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 3448164658741253244565308089490750515949151605422555167, 484923412143591469442562470319178582154708830816636948, 393372501760830026808597563397658060027748674543354511373,
  397113935813186321623339665816099529182708519091063296000, 2969248110027757063383897408405769542163286406879907878, 393372501760830026829933035871308053594080169690818215968, 478910794139999449286359518332403484264843025718513664,
  3543948553069548463693038366298161444731910337900707853, 397497047915178254872189169872373993135212502239354163221, 3639730985919905678927973802494241246966478966672789514, 3735513418747962489246745541452231336626098804668829717,
  394527845203648631206504019492404532167479014668220239893, 3448164658739854662753715032651046163324459491512881191, 395198341232676388499465120037882430309074021608923402260, 2394559359065967566777140795220062117084447319762997297,
  3256601346242836658084088460974558300120543665200234522, 393474236980726157848781604539328029670835287997098426404, 2394559359065967566777144038602337396336323916544147519, 3256601346265137743611717389834833558803612267332960282,
  394432061309006722208826938799355479579220714078946459684, 3448164658739854662753715032651046163324459491512877061, 395102539800327044005390304913783357619834122562099482635, 2490341791983227017628437842853816040119182896572731442,
  3448164658741252563995381237690945800815836241089003551, 389127825600089251905085017975966908635699004756201485, 3448164658739854662753715032651046163324459491512877061, 392803795026946756733995082366615491883742032028223672321,
  2490341791983227017628437842841726579009133208866590771, 3448164658741248140189612180982226114522701180147073055, 7189562172930789894872096695220828870284764337286942726, 101
]

private theorem localCoverage598 :
    indexedCliqueCoverage localPlan598 localIndex598 4434152150599 35184088741887 localTags598 = true := by decide +kernel

theorem localCovered598 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152150599 x) (upper : packedSubset x 35184088741887)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan598 localIndex598 localIndexSound598
    localCoverage598 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows598 kept (equal rfl ▸ correct) noClique absent

private def localKeys599 : List Nat := []

private def localRows599 : List SemanticReceipt := []

private theorem alignedRows599 :
    localRows599.map SemanticReceipt.core = localKeys599.map (fun c => c % 2^36) := by rfl

private def localPlan599 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group7_sharedEarTable
  accepted := localKeys599.contains
  exactCore := true

private def localIndex599 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound599 : checkSeedIndex localPlan599 localIndex599 = true :=
  index_of_summary_map localPlan599 (by decide +kernel)

private def localTags599 : Array Nat :=
  #[
  373665103884
]

private theorem localCoverage599 :
    indexedCliqueCoverage localPlan599 localIndex599 4434152148487 35184088743935 localTags599 = true := by decide +kernel

theorem localCovered599 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152148487 x) (upper : packedSubset x 35184088743935)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan599 localIndex599 localIndexSound599
    localCoverage599 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows599 kept (equal rfl ▸ correct) noClique absent

private def localKeys600 : List Nat := [4434152276519, 4434152284711, 4434152800807, 4438447243815, 4451332145703, 4451332669991, 4709030183463]

private def localRows600 : List SemanticReceipt := [(ofOriginal (liftPart28_3[5]'(by decide))), (ofCompact SevenBitmap.row481 SevenBitmap.bank481 SevenBitmap.checked481), (ofCompact SevenBitmap.row543 SevenBitmap.bank543 SevenBitmap.checked543), (ofCompact SevenBitmap.row926 SevenBitmap.bank926 SevenBitmap.checked926), (ofCompact SevenBitmap.row1200 SevenBitmap.bank1200 SevenBitmap.checked1200), (ofCompact SevenBitmap.row1218 SevenBitmap.bank1218 SevenBitmap.checked1218), (ofOriginal (liftPart28_3[5]'(by decide)))]

private theorem alignedRows600 :
    localRows600.map SemanticReceipt.core = localKeys600.map (fun c => c % 2^36) := by rfl

private def localPlan600 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide), batch9[19]'(by decide), batch10[5]'(by decide),
  batch10[9]'(by decide), batch10[11]'(by decide), batch10[12]'(by decide), batch10[27]'(by decide), batch10[45]'(by decide), batch10[46]'(by decide),
  batch12[18]'(by decide), batch12[22]'(by decide), batch13[54]'(by decide), batch13[58]'(by decide), batch13[59]'(by decide), batch15[19]'(by decide),
  batch15[21]'(by decide), batch15[26]'(by decide), batch17[12]'(by decide), batch17[13]'(by decide), batch17[36]'(by decide), batch18[18]'(by decide),
  batch18[20]'(by decide), batch18[21]'(by decide), batch18[26]'(by decide), batch18[27]'(by decide), batch18[28]'(by decide), batch18[61]'(by decide),
  batch19[2]'(by decide), batch29[24]'(by decide), batch29[28]'(by decide), batch29[56]'(by decide), batch32[39]'(by decide), batch32[55]'(by decide),
  batch32[63]'(by decide), batch33[32]'(by decide), batch33[44]'(by decide), batch33[50]'(by decide), batch34[14]'(by decide), batch34[24]'(by decide),
  batch34[58]'(by decide), batch34[63]'(by decide), batch35[15]'(by decide), batch35[23]'(by decide), batch35[35]'(by decide), batch36[42]'(by decide),
  batch37[6]'(by decide), batch39[13]'(by decide), batch39[15]'(by decide), batch39[50]'(by decide), batch40[1]'(by decide), batch40[20]'(by decide),
  batch40[24]'(by decide), batch40[26]'(by decide), batch42[17]'(by decide), batch42[61]'(by decide), batch43[24]'(by decide), batch43[53]'(by decide),
  batch51[24]'(by decide), batch51[48]'(by decide), batch53[49]'(by decide), batch53[55]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys600.contains
  exactCore := true

private def localIndex600 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4434152538663, 3, [4, 5, 7, 9], 17⟩, ⟨4433095189031, 3, [0, 4, 8, 9], 24⟩,
  ⟨4434169053735, 3, [4, 5, 8, 9], 15⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4434169446951, 3, [5, 7, 8, 9], 31⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩, ⟨4434219385383, 3, [3, 7, 8, 9], 21⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435226018343, 3, [0, 7, 8, 9], 27⟩, ⟨4435226411559, 3, [0, 3, 4, 5], 26⟩, ⟨4437373379111, 3, [0, 7], 25⟩, ⟨4437373633063, 3, [1, 7, 8, 9], 27⟩, ⟨4438447637031, 3, [3, 5, 7, 9], 27⟩, ⟨4441668469287, 3, [3, 4, 7, 9], 17⟩,
  ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4441685115431, 3, [4, 7, 8, 9], 31⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4455626981927, 3, [1, 3, 7, 9], 27⟩, ⟨4707956318759, 2, [3, 4, 7, 8, 9], 19⟩,
  ⟨4707956572711, 3, [5, 7, 8, 9], 21⟩, ⟨4707956834855, 3, [3, 5, 7, 9], 21⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4716546245159, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4725136179751, 2, [0, 3, 7, 8, 9], 19⟩, ⟨22025264456231, 2, [4, 5, 6, 7, 9], 14⟩,
  ⟨22026338320935, 3, [3, 4, 7, 9], 19⟩, ⟨4434152546855, 3, [4, 5, 6, 7], 23⟩, ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩, ⟨4434153062951, 3, [3, 4, 5, 7], 31⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩, ⟨4433112351271, 3, [3, 5, 6, 7], 31⟩,
  ⟨4434186355239, 3, [3, 5, 6, 7], 29⟩, ⟨4433128866343, 3, [3, 6, 7, 8], 31⟩, ⟨4433145651751, 2, [3, 4, 6, 7, 8], 27⟩, ⟨4433146167847, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433162420775, 3, [3, 6, 7, 8], 27⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩,
  ⟨4435226026535, 3, [0, 4, 7], 32⟩, ⟨4435226280487, 3, [4, 5, 7], 30⟩, ⟨4435242795527, 3, [4, 5, 7], 26⟩, ⟨4435259572775, 2, [1, 3, 5, 7], 26⟩, ⟨4435293127175, 3, [3, 4, 7], 33⟩, ⟨4437390279207, 3, [5, 7, 8, 9], 31⟩,
  ⟨4439520985639, 3, [0, 3, 7], 30⟩, ⟨4441668477479, 3, [3, 4, 7, 9], 29⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4441735578151, 3, [3, 4, 6, 7], 29⟩, ⟨4443815952935, 3, [0, 6, 7], 26⟩, ⟨4445963436583, 3, [3, 4, 7], 24⟩,
  ⟨4445980082727, 3, [4, 7], 25⟩, ⟨4445996859943, 3, [0, 3, 6, 7], 35⟩, ⟨4451332153895, 3, [1, 3, 4, 7], 25⟩, ⟨4450325512743, 2, [1, 3, 6, 7, 8], 23⟩, ⟨4454553764391, 3, [0, 3, 5, 7], 35⟩, ⟨4458848338471, 3, [3, 4, 7, 9], 22⟩,
  ⟨4436300153383, 3, [0, 3, 4, 5], 30⟩, ⟨4437373379111, 3, [0, 6, 7], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound600 : checkSeedIndex localPlan600 localIndex600 = true :=
  index_of_summary_map localPlan600 (by decide +kernel)

private def localTags600 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671292421, 104881762552813399434328950336526519964591449924146888740, 392607801744271198491856921000344256074882805760581046275, 4501769958324537076477600872235381652551118608591294466,
  3639730985919905700024598006149999009571975503903330334, 3166758456402011720044973878762864348436117198050164775, 104790412763508927992670842207286767386050540772708843554, 3160818913615476005917818160202307130297356634237895751,
  3160818821781023612078414840514750465179479264695943202, 398263279609070887575944960933364277503088515461025103906, 392324857926691629493134991153390821910134492534597554176, 394336245261305105534995089579174316164318499225020272661,
  3639730985919905678927973802494165374348989815128395831, 392324846258407906665799360627206592596131181360929308711, 394240464290848415798891856569354570208886165887703453716, 3448164658739854662753715032651046164482465232646311990,
  392607801744271198491856921000344256074882805760314966053, 4214425582865943753947872057650424779403242829453529090, 3256601345640705308727576764591710268651316441645973551, 3065036388862362878383025826557404159459986073883508772,
  392324856465189992162232396364003909472240956195624583201, 3160818821779622307883271846162133773202642916328214548, 392324846325756157165362078454838146495730188658762055714, 398263300162018864489695193330217690280931177583352283172,
  396443499704878249204252860639446455554432889399654092800, 3160818821779622307883271846162057883295834597740449803, 104790411302007290661767924003601934669767521116776300578, 397688579257841267220595524967503055065435768279705781319,
  392797815933005318486713183262476694085047401300970049550, 395389885637354190846250333282607381376823660542749315072, 398167557189601221345530880173259395401561249896390459411, 76149314445840956985386
]

private theorem localCoverage600 :
    indexedCliqueCoverage localPlan600 localIndex600 4434152276487 35184088867367 localTags600 = true := by decide +kernel

theorem localCovered600 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152276487 x) (upper : packedSubset x 35184088867367)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan600 localIndex600 localIndexSound600
    localCoverage600 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows600 kept (equal rfl ▸ correct) noClique absent

private def localKeys601 : List Nat := [4434152276503, 4434152276535, 4434152800791, 4451332145687, 4571591229975]

private def localRows601 : List SemanticReceipt := [(ofCompact SevenBitmap.row471 SevenBitmap.bank471 SevenBitmap.checked471), (ofCompact SevenBitmap.row474 SevenBitmap.bank474 SevenBitmap.checked474), (ofCompact SevenBitmap.row542 SevenBitmap.bank542 SevenBitmap.checked542), (ofCompact SevenBitmap.row1199 SevenBitmap.bank1199 SevenBitmap.checked1199), (ofCompact SevenBitmap.row471 SevenBitmap.bank471 SevenBitmap.checked471)]

private theorem alignedRows601 :
    localRows601.map SemanticReceipt.core = localKeys601.map (fun c => c % 2^36) := by rfl

private def localPlan601 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[54]'(by decide), batch0[62]'(by decide),
  batch1[14]'(by decide), batch1[23]'(by decide), batch1[25]'(by decide), batch1[36]'(by decide), batch1[39]'(by decide), batch1[47]'(by decide),
  batch1[48]'(by decide), batch1[55]'(by decide), batch1[61]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide), batch2[10]'(by decide),
  batch2[18]'(by decide), batch2[27]'(by decide), batch2[35]'(by decide), batch6[31]'(by decide), batch6[32]'(by decide), batch6[39]'(by decide),
  batch7[44]'(by decide), batch8[16]'(by decide), batch8[32]'(by decide), batch8[38]'(by decide), batch9[8]'(by decide), batch9[18]'(by decide),
  batch10[8]'(by decide), batch10[27]'(by decide), batch10[44]'(by decide), batch11[46]'(by decide), batch12[17]'(by decide), batch12[57]'(by decide),
  batch13[39]'(by decide), batch15[18]'(by decide), batch15[50]'(by decide), batch17[31]'(by decide), batch19[1]'(by decide), batch25[47]'(by decide),
  batch28[51]'(by decide), batch29[23]'(by decide), batch29[28]'(by decide), batch29[37]'(by decide), batch29[47]'(by decide), batch29[55]'(by decide),
  batch32[44]'(by decide), batch32[54]'(by decide), batch32[62]'(by decide), batch33[44]'(by decide), batch34[24]'(by decide), batch37[53]'(by decide),
  batch39[4]'(by decide), batch39[12]'(by decide), batch39[17]'(by decide), batch42[9]'(by decide), batch42[16]'(by decide), batch42[23]'(by decide),
  batch42[26]'(by decide), batch43[52]'(by decide), batch47[8]'(by decide), batch50[18]'(by decide), batch51[39]'(by decide), batch52[40]'(by decide),
  batch53[37]'(by decide), batch53[51]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys601.contains
  exactCore := true

private def localIndex601 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433648960023, 3, [0, 3, 8, 9], 21⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩,
  ⟨4435763282455, 3, [0, 3, 4, 5], 26⟩, ⟨4437910250007, 3, [0, 7], 25⟩, ⟨4437910372887, 3, [5, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054752279, 3, [3, 5, 7, 9], 21⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩,
  ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨22025801843223, 3, [0, 7, 8, 9], 15⟩, ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433632576055, 3, [5, 7, 8, 9], 28⟩, ⟨4433632707095, 3, [5, 7, 8, 9], 28⟩,
  ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433699291671, 3, [4, 5, 6, 8], 27⟩, ⟨4433716068887, 3, [4, 5, 6, 8], 27⟩, ⟨4434152284695, 3, [4, 7, 8, 9], 21⟩, ⟨4434152538647, 3, [5, 7, 8, 9], 25⟩,
  ⟨4434169053719, 3, [4, 5, 8, 9], 23⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩, ⟨4434219385367, 3, [3, 6, 7, 8], 27⟩, ⟨4435779666455, 3, [0, 4, 8], 26⟩, ⟨4436299760151, 3, [5, 7, 8], 32⟩, ⟨4437910635031, 3, [2, 5, 7, 8], 43⟩,
  ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4442742211095, 3, [3, 4, 7, 9], 19⟩, ⟨4445426565655, 3, [5, 7, 8], 26⟩, ⟨4455090242071, 3, [2, 5, 7, 8], 39⟩, ⟨22026338320919, 3, [0, 7, 8, 9], 19⟩, ⟨4433648968215, 2, [1, 3, 4, 6, 8], 28⟩,
  ⟨4434152284727, 3, [4, 7, 8, 9], 31⟩, ⟨4434152546839, 3, [4, 5, 7, 8], 47⟩, ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩, ⟨4434152800823, 3, [5, 7, 8, 9], 21⟩, ⟨4434152677911, 3, [2, 3, 4, 5], 33⟩, ⟨4434153062935, 3, [3, 4, 5, 7], 31⟩,
  ⟨4434185830935, 3, [3, 7, 8, 9], 33⟩, ⟨4434186093079, 3, [3, 5, 7, 8], 49⟩, ⟨4434186355223, 3, [3, 5, 7, 8], 35⟩, ⟨4433145651751, 2, [3, 4, 6, 7, 8], 27⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩,
  ⟨4441668469303, 3, [3, 4, 7, 9], 29⟩, ⟨4441668477463, 3, [3, 4, 7, 9], 29⟩, ⟨4442742342167, 3, [0, 4, 7], 28⟩, ⟨4450258403895, 3, [5, 7, 8, 9], 25⟩, ⟨4451332153879, 3, [4, 5, 7, 8], 25⟩, ⟨4451332407831, 3, [2, 5, 7, 8], 25⟩,
  ⟨4451332669975, 3, [5, 7, 8, 9], 15⟩, ⟨4458848338455, 3, [0, 3, 7, 9], 26⟩, ⟨4433699299863, 3, [4, 5, 6, 8], 39⟩, ⟨4433145643575, 3, [3, 6, 7, 8], 39⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4445963436583, 3, [0, 3, 7], 28⟩,
  ⟨4458848338487, 3, [0, 7, 8], 30⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound601 : checkSeedIndex localPlan601 localIndex601 = true :=
  index_of_summary_map localPlan601 (by decide +kernel)

private def localTags601 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 394044484160306335025159666357502200008046751621396693029, 102774549031309788426207328924543882261615734815954374658, 4214425582865943753947872057650424779403242829452021778,
  3543948553070931052134731468728914225465545156263936047, 393085158846917672668757194658563614748866685110529097766, 392702034961701200433065786573279875448062164536123658240, 2490341883395380508577307793355293465159771072056004608,
  392324859388193266845191648746949551769951764731811332127, 2304764789969713363262045474760385217648624382737715211, 3927078284404075429324747538668223777602414632341471257, 3454101369312214233755737772993117590459616592613081131,
  394044484160306335046494814149221806733678561038162067493, 393186930604020222358332382689923587043324842576133034051, 392324878387714552125775846004978479936937935234238320646, 394623624713317296228573048624852899927842893146370936843,
  397975922171307606477566776226548477880577415585075822611, 2490341791983227017628765055175880929843203794446520376, 392324925155766946736067005865115743049589353317899698207, 3448164658739854662753715032651122035939432999376326714,
  394623678788877896187511202812801156286819973514949300227, 3256601254607680139049144342970379946981235082939535406, 102774549030841472777038185838571632177890119224062705700, 392324923694265309404862938954699139788262170886567759889,
  2969248201529111833720249291609733195211301580896800834, 393474216520058659446536515940252911806198753497022791712, 392324888618226013442096273430772308950919072834356645924, 393378435548241624253322592064051747948088274095379189771,
  3448164658739854662753715032651046164478806156732665894, 393085158846917672668803920502349587532967133349686345765, 3256601254607680139049144347953647845134369576899252224, 398550624075004988097304887581774353130068975293690150948,
  3448164658739854662753715032651046163324477109737951266, 1819864854201103297092445338418811923465987741664153629, 3262624193486746816536382151286298365713107769544474648, 3065036388862362878408988261613416759536824281366921252,
  398454843103700868342245656292810305112306800296431058977, 76352239045182953295906
]

private theorem localCoverage601 :
    indexedCliqueCoverage localPlan601 localIndex601 4434152276503 35184088867383 localTags601 = true := by decide +kernel

theorem localCovered601 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152276503 x) (upper : packedSubset x 35184088867383)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan601 localIndex601 localIndexSound601
    localCoverage601 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows601 kept (equal rfl ▸ correct) noClique absent

private def localKeys602 : List Nat := [4434152276495, 4434152276527, 4434152800783]

private def localRows602 : List SemanticReceipt := [(ofCompact SevenBitmap.row470 SevenBitmap.bank470 SevenBitmap.checked470), (ofCompact SevenBitmap.row473 SevenBitmap.bank473 SevenBitmap.checked473), (ofCompact SevenBitmap.row541 SevenBitmap.bank541 SevenBitmap.checked541)]

private theorem alignedRows602 :
    localRows602.map SemanticReceipt.core = localKeys602.map (fun c => c % 2^36) := by rfl

private def localPlan602 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[22]'(by decide), batch8[7]'(by decide),
  batch9[7]'(by decide), batch9[17]'(by decide), batch9[28]'(by decide), batch10[4]'(by decide), batch10[7]'(by decide), batch10[10]'(by decide),
  batch10[12]'(by decide), batch10[26]'(by decide), batch10[27]'(by decide), batch10[43]'(by decide), batch12[16]'(by decide), batch12[37]'(by decide),
  batch13[56]'(by decide), batch14[41]'(by decide), batch15[17]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide), batch17[8]'(by decide),
  batch17[52]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch17[59]'(by decide), batch18[0]'(by decide), batch18[1]'(by decide),
  batch18[14]'(by decide), batch18[36]'(by decide), batch18[52]'(by decide), batch19[0]'(by decide), batch25[49]'(by decide), batch28[50]'(by decide),
  batch29[22]'(by decide), batch29[36]'(by decide), batch29[54]'(by decide), batch32[53]'(by decide), batch32[61]'(by decide), batch33[31]'(by decide),
  batch36[26]'(by decide), batch36[53]'(by decide), batch39[15]'(by decide), batch39[16]'(by decide), batch40[19]'(by decide), batch42[8]'(by decide),
  batch42[15]'(by decide), batch42[17]'(by decide), batch42[22]'(by decide), batch42[25]'(by decide), batch43[22]'(by decide), batch43[51]'(by decide),
  batch44[0]'(by decide), batch51[46]'(by decide), batch52[40]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys602.contains
  exactCore := true

private def localIndex602 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433078542863, 3, [4, 7, 8, 9], 21⟩, ⟨4433078796815, 3, [5, 7, 8, 9], 23⟩, ⟨4434152677903, 3, [2, 3, 4, 5], 35⟩, ⟨4433632059919, 3, [1, 4, 8, 9], 24⟩, ⟨4434169053711, 3, [4, 5, 8, 9], 23⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩,
  ⟨4434169446951, 3, [5, 7, 8, 9], 31⟩, ⟨4433648960015, 3, [1, 3, 8, 9], 21⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437910249999, 3, [1, 7], 25⟩,
  ⟨4437910372879, 3, [5, 7, 8, 9], 31⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668469263, 3, [3, 4, 7, 9], 29⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258403855, 3, [5, 7, 8, 9], 21⟩,
  ⟨4502334759439, 3, [3, 4, 7, 8], 23⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501798011407, 3, [5, 7, 8, 9], 15⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩,
  ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨5533127033359, 3, [5, 8, 9], 23⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨22025264579087, 3, [7, 8, 9], 23⟩, ⟨4433648968207, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433078542895, 3, [4, 7, 8, 9], 31⟩,
  ⟨4433078805007, 3, [4, 5, 7, 8], 45⟩, ⟨4433079058991, 3, [5, 7, 8, 9], 21⟩, ⟨4434153062927, 3, [3, 4, 5, 7], 33⟩, ⟨4433112351247, 3, [3, 5, 7, 8], 51⟩, ⟨4433112613391, 3, [3, 5, 7, 8], 35⟩, ⟨4433665737231, 3, [1, 3, 6, 8], 31⟩,
  ⟨4437910635023, 3, [2, 5, 7, 8], 43⟩, ⟨4437943927311, 3, [3, 5, 7, 8], 33⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4445426565647, 3, [5, 7, 8], 26⟩, ⟨4450258403887, 3, [5, 7, 8, 9], 37⟩,
  ⟨4450258412047, 3, [4, 7, 8], 23⟩, ⟨4451332153895, 3, [1, 3, 4, 7], 25⟩, ⟨4450258665999, 3, [2, 5, 7, 8], 35⟩, ⟨4450258928143, 3, [5, 7, 8, 9], 23⟩, ⟨4455090242063, 3, [2, 5, 7, 8], 39⟩, ⟨4458848338447, 3, [3, 4, 7], 30⟩,
  ⟨4518977880591, 3, [2, 5, 7, 8], 31⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4445963436583, 3, [0, 3, 7], 28⟩
]

private theorem localIndexSound602 : checkSeedIndex localPlan602 localIndex602 = true :=
  index_of_summary_map localPlan602 (by decide +kernel)

private def localTags602 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 395289682094501947699744168502110003447340433676387614757, 105743804447998294298541147691021092404395925580374216707, 397401278726829674045080574577239390388904770506944876575,
  3065036388863753272030419398592704846806840345024921633, 396443458783412225015544459917855790404011526740175355937, 394331876832933424211371109383412325952356839719173034000, 396730800235867539933157123813721615397101283607903993890,
  3543948553069548463693038366298161444731928024844275728, 392612233017457564589089974821422222131454502979915677734, 394719395362809316812446495710008802817476768471915237378, 3448164658739854662753715032651122017487903773754069044,
  393857368173584623570907824555225529233922479532050812938, 392989377875613554594007976640870482731843989763078492175, 1730099422833418537563416969534361135602198033994285093, 396922366562488686689549245201563303987361091866318077971,
  2969248110029154284029677891915194829185601604619075618, 394336287644852588131180041053853800134415020142641610784, 2490341791983227017628437842882830149114817566179594295, 4214425582865943753947872057650424778259874019039772703,
  392324913463755230315522132325165361223061753456450601007, 396730845541793879047847666047496137787525245901121781794, 3262571579427793376125053032355343605035392066730790928, 3160818821779622307883595656610463080355488126190092324,
  3256601345707607544052845545341816943942373412398432290, 2969248110027757084766100157676748162177274419654295588, 394144683319544297766335891702799080544719968014780399648, 2490341883685283730689389013853756304190511938636218401,
  3448164658741244056873900651925732359088669861758369823, 2969248110027757063384223674933181365285045248441978892, 396060310052444918231141541821261490465589622449402609696, 3448164658739854662753715032651046163324459491782955019,
  395581419810940705695630467907234022950818231964152107043, 3448164749817480982245364830561828142902476125121413145, 1406068049630842439117061697118279751962633
]

private theorem localCoverage602 :
    indexedCliqueCoverage localPlan602 localIndex602 4434152276495 35184088867375 localTags602 = true := by decide +kernel

theorem localCovered602 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152276495 x) (upper : packedSubset x 35184088867375)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan602 localIndex602 localIndexSound602
    localCoverage602 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows602 kept (equal rfl ▸ correct) noClique absent

private def localKeys603 : List Nat := [4434152276511]

private def localRows603 : List SemanticReceipt := [(ofCompact SevenBitmap.row472 SevenBitmap.bank472 SevenBitmap.checked472)]

private theorem alignedRows603 :
    localRows603.map SemanticReceipt.core = localKeys603.map (fun c => c % 2^36) := by rfl

private def localPlan603 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[62]'(by decide), batch1[25]'(by decide),
  batch1[36]'(by decide), batch1[39]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[18]'(by decide),
  batch6[31]'(by decide), batch6[39]'(by decide), batch7[44]'(by decide), batch8[16]'(by decide), batch9[17]'(by decide), batch9[28]'(by decide),
  batch10[7]'(by decide), batch10[43]'(by decide), batch12[16]'(by decide), batch12[57]'(by decide), batch13[39]'(by decide), batch15[17]'(by decide),
  batch15[50]'(by decide), batch17[31]'(by decide), batch19[0]'(by decide), batch25[44]'(by decide), batch25[47]'(by decide), batch28[49]'(by decide),
  batch29[22]'(by decide), batch29[35]'(by decide), batch29[54]'(by decide), batch32[53]'(by decide), batch32[61]'(by decide), batch37[52]'(by decide),
  batch42[7]'(by decide), batch42[16]'(by decide), batch42[22]'(by decide), batch43[51]'(by decide), batch51[39]'(by decide), batch56[52]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys603.contains
  exactCore := true

private def localIndex603 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910372887, 3, [5, 7, 8, 9], 31⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩,
  ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433632707095, 3, [5, 7, 8, 9], 28⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4433078796815, 3, [5, 7, 8, 9], 23⟩, ⟨4434152677903, 3, [2, 3, 4, 5], 35⟩,
  ⟨4434169053711, 3, [4, 5, 8, 9], 23⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437910635031, 3, [2, 5, 7, 8], 43⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4441668469263, 3, [3, 4, 7, 9], 29⟩,
  ⟨4445426565655, 3, [5, 7, 8], 26⟩, ⟨4455090242071, 3, [2, 5, 7, 8], 39⟩, ⟨22025264579087, 3, [7, 8, 9], 23⟩, ⟨4433648960031, 3, [1, 3, 8, 9], 27⟩, ⟨4433648968215, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433078542879, 3, [4, 7, 8, 9], 31⟩,
  ⟨4433078805007, 3, [4, 5, 7, 8], 45⟩, ⟨4433079058975, 3, [5, 7, 8, 9], 21⟩, ⟨4434153062927, 3, [3, 4, 5, 7], 33⟩, ⟨4433112351247, 3, [3, 5, 7, 8], 51⟩, ⟨4433112613391, 3, [3, 5, 7, 8], 35⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩,
  ⟨4450258403871, 3, [5, 7, 8, 9], 37⟩, ⟨4451332153879, 3, [4, 5, 7, 8], 25⟩, ⟨4450258665999, 3, [2, 5, 7, 8], 35⟩, ⟨4458848338447, 3, [3, 4, 7], 30⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4442205733399, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound603 : checkSeedIndex localPlan603 localIndex603 = true :=
  index_of_summary_map localPlan603 (by decide +kernel)

private def localTags603 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 393374062668419584244819666271602872724194757751280631845, 396060302745091440933427980612742268501221064750464569346, 3065036388863754633180654526728481183361876773165989921,
  394432039385924642232896497357937929488601245565289889825, 393091092634552277544365708222949974456793552656817917972, 394623599867031234884205767950831797289623234761336291362, 3543948553069548463693038366298161444731927908880420884,
  392324852080685080169523640802187283298765317407924424735, 3448164658739854662753715032651121906807439348675776537, 394240524211547198870695579184485201227997670537150074893, 393851406617350617076834546843642531647629530519305064463,
  2298771080232760695207449894162870207923270882393722880, 3448164750174292905525700737997096187835459835801501721, 3160818821779622307883596686580202118980673742959546391, 394240522750045561539782276387083373953151025088542539810,
  1163306260063079763987
]

private theorem localCoverage603 :
    indexedCliqueCoverage localPlan603 localIndex603 4434152276511 35184088867391 localTags603 = true := by decide +kernel

theorem localCovered603 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152276511 x) (upper : packedSubset x 35184088867391)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan603 localIndex603 localIndexSound603
    localCoverage603 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows603 kept (equal rfl ▸ correct) noClique absent

private def localKeys604 : List Nat := [4434152276775, 4451332145959]

private def localRows604 : List SemanticReceipt := [(ofCompact SevenBitmap.row477 SevenBitmap.bank477 SevenBitmap.checked477), (ofCompact SevenBitmap.row1202 SevenBitmap.bank1202 SevenBitmap.checked1202)]

private theorem alignedRows604 :
    localRows604.map SemanticReceipt.core = localKeys604.map (fun c => c % 2^36) := by rfl

private def localPlan604 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide),
  batch8[49]'(by decide), batch8[50]'(by decide), batch9[0]'(by decide), batch9[1]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide),
  batch9[13]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch10[15]'(by decide), batch10[16]'(by decide), batch10[27]'(by decide),
  batch10[37]'(by decide), batch10[43]'(by decide), batch10[44]'(by decide), batch10[45]'(by decide), batch12[5]'(by decide), batch12[6]'(by decide),
  batch12[50]'(by decide), batch13[59]'(by decide), batch15[13]'(by decide), batch15[19]'(by decide), batch15[21]'(by decide), batch16[52]'(by decide),
  batch17[2]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide), batch17[55]'(by decide), batch17[57]'(by decide), batch18[15]'(by decide),
  batch18[21]'(by decide), batch18[24]'(by decide), batch18[26]'(by decide), batch18[27]'(by decide), batch18[28]'(by decide), batch18[54]'(by decide),
  batch28[29]'(by decide), batch28[54]'(by decide), batch29[28]'(by decide), batch29[42]'(by decide), batch29[43]'(by decide), batch29[44]'(by decide),
  batch31[42]'(by decide), batch31[55]'(by decide), batch31[63]'(by decide), batch32[39]'(by decide), batch32[63]'(by decide), batch33[32]'(by decide),
  batch33[44]'(by decide), batch33[50]'(by decide), batch34[10]'(by decide), batch34[19]'(by decide), batch34[24]'(by decide), batch34[50]'(by decide),
  batch34[56]'(by decide), batch35[23]'(by decide), batch35[30]'(by decide), batch36[19]'(by decide), batch36[20]'(by decide), batch39[50]'(by decide),
  batch40[26]'(by decide), batch41[57]'(by decide), batch42[52]'(by decide), batch43[24]'(by decide), batch43[45]'(by decide), batch50[15]'(by decide),
  batch51[24]'(by decide), batch51[48]'(by decide), batch52[20]'(by decide), batch52[40]'(by decide), batch53[13]'(by decide), batch53[29]'(by decide),
  batch53[49]'(by decide), batch53[54]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys604.contains
  exactCore := true

private def localIndex604 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078534927, 3, [3, 7, 8, 9], 21⟩, ⟨4434152276759, 3, [3, 7, 8, 9], 23⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩, ⟨4434185700119, 3, [3, 5, 8, 9], 31⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩,
  ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4434219385367, 3, [3, 6, 7, 8], 27⟩, ⟨4434219385383, 3, [3, 7, 8, 9], 21⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4436299629335, 3, [2, 3, 7, 8], 33⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4438447637031, 3, [3, 5, 7, 9], 27⟩, ⟨4441668338447, 3, [3, 7, 8, 9], 31⟩, ⟨4441668469287, 3, [3, 4, 7, 9], 17⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4709030052647, 3, [3, 4, 7, 9], 18⟩,
  ⟨4707956834855, 3, [3, 5, 7, 9], 21⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4716546245159, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4725136179751, 2, [0, 3, 7, 8, 9], 19⟩, ⟨22025264448295, 2, [3, 4, 5, 7, 9], 14⟩,
  ⟨4434152276751, 3, [3, 7, 8, 9], 25⟩, ⟨4434152284967, 3, [3, 4, 6, 7], 23⟩, ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩, ⟨4433079059215, 3, [3, 5, 7, 8], 31⟩, ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩, ⟨4434152801063, 3, [3, 5, 7, 9], 19⟩,
  ⟨4434168931079, 3, [3, 5, 6, 8], 31⟩, ⟨4433095312167, 3, [3, 4, 5, 8], 27⟩, ⟨4433095705383, 3, [3, 4, 5, 8], 31⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩, ⟨4434186355239, 3, [3, 5, 6, 7], 29⟩, ⟨4433128866343, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433145651751, 2, [3, 4, 6, 7, 8], 27⟩, ⟨4433146167847, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433162289959, 2, [3, 4, 5, 6, 8], 27⟩, ⟨4434252808983, 3, [3, 5, 6, 8], 31⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4435225895687, 3, [0, 6, 7], 33⟩,
  ⟨4435226018599, 3, [1, 3, 7], 26⟩, ⟨4435259572775, 2, [1, 3, 5, 7], 26⟩, ⟨4435292996391, 2, [1, 3, 4, 5, 6], 26⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4437373502247, 3, [3, 4, 5, 9], 17⟩, ⟨4441735578151, 3, [3, 4, 6, 7], 29⟩,
  ⟨4445996859943, 3, [0, 3, 6, 7], 35⟩, ⟨4450258281255, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4450325381927, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4454553764391, 3, [0, 3, 5, 7], 35⟩, ⟨4458848207655, 2, [3, 4, 5, 7, 9], 22⟩, ⟨4434219385623, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4436300153383, 3, [0, 3, 4, 5], 30⟩, ⟨4437373379111, 3, [0, 6, 7], 33⟩, ⟨4441668477735, 3, [3, 4, 6, 7], 33⟩, ⟨4445963436583, 3, [0, 3, 7], 28⟩, ⟨4451332670247, 3, [3, 5, 7, 9], 23⟩, ⟨4454553371431, 3, [0, 3, 5, 7], 25⟩,
  ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩
]

private theorem localIndexSound604 : checkSeedIndex localPlan604 localIndex604 = true :=
  index_of_summary_map localPlan604 (by decide +kernel)

private def localTags604 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 396245946976694589912807271139694033795121719739515273249, 3454104292070207240417935395211568063472207917868319814, 392799363686879438342257750509061142819955829900038242341,
  394905004609337908834387040964244801359386845100196237391, 3448164658741238272327763875690657049532114699630740551, 392516520804302704386713401671276729737765809561916538917, 392516520803922183608797291438495072114993793571507343437,
  398837953837142074294984606925054810370001163150115803204, 3262586194488769196398397078302132594534707644375896129, 398167580573092190908203574893254888514938640755315507236, 3160818821779622307883271851154997777148739893339951162,
  399598264986229337913076965695309952226493927006809620514, 397305535755729156440997990586391982356061347899145719810, 396437489919536228778022330807508457437554873136738734130, 1724076483108311894843478705215646700131470516394004547,
  395294054974346286071469056466204722443791654891134910483, 3160818821779622329125282738711414207978245095164215330, 394527842279775613189919214614877192273286660136267677730, 2969248110027757063383897408405769449928721746545741881,
  395294054974346286071469380831215205524941786907209170976, 392420625835222744462047155790297892724506536827063570456, 392995327740391977327959499617068541953907578901151088674, 3256601254607680139049144342970379946981235082668605444,
  394048934501634404670786432172189920532305357977332219940, 393755625646047891479905754114970465869353171525312643098, 1819864762099020522722971541417598062501419531242377249, 3262583271485503041651733694394053746333854126445232152,
  3256601254607680139049468391104481964301066425754845220, 394144715472938522383985307569465449251885950716766781476, 2969248110027757063383897408405693855170100155302875149, 395198274003042168017821984062790148686701278118528745504,
  392420625835222744462047155790297892724506536603725205528, 392899545307563920857730979820254329767852635798458597410, 63
]

private theorem localCoverage604 :
    indexedCliqueCoverage localPlan604 localIndex604 4434152276743 35184088867647 localTags604 = true := by decide +kernel

theorem localCovered604 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152276743 x) (upper : packedSubset x 35184088867647)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan604 localIndex604 localIndexSound604
    localCoverage604 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows604 kept (equal rfl ▸ correct) noClique absent

private def localKeys605 : List Nat := [4434152276631, 4451332145815]

private def localRows605 : List SemanticReceipt := [(ofCompact SevenBitmap.row476 SevenBitmap.bank476 SevenBitmap.checked476), (ofCompact SevenBitmap.row1201 SevenBitmap.bank1201 SevenBitmap.checked1201)]

private theorem alignedRows605 :
    localRows605.map SemanticReceipt.core = localKeys605.map (fun c => c % 2^36) := by rfl

private def localPlan605 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[9]'(by decide), batch0[19]'(by decide), batch0[21]'(by decide),
  batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide), batch1[25]'(by decide), batch1[31]'(by decide), batch1[36]'(by decide),
  batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[4]'(by decide), batch2[5]'(by decide),
  batch2[12]'(by decide), batch2[28]'(by decide), batch3[55]'(by decide), batch5[59]'(by decide), batch6[33]'(by decide), batch8[0]'(by decide),
  batch8[1]'(by decide), batch8[16]'(by decide), batch8[63]'(by decide), batch10[27]'(by decide), batch10[43]'(by decide), batch10[52]'(by decide),
  batch11[13]'(by decide), batch12[49]'(by decide), batch13[39]'(by decide), batch13[59]'(by decide), batch15[18]'(by decide), batch15[21]'(by decide),
  batch15[50]'(by decide), batch15[59]'(by decide), batch17[13]'(by decide), batch17[31]'(by decide), batch18[10]'(by decide), batch20[15]'(by decide),
  batch20[16]'(by decide), batch28[0]'(by decide), batch28[27]'(by decide), batch28[53]'(by decide), batch29[14]'(by decide), batch29[15]'(by decide),
  batch29[26]'(by decide), batch29[40]'(by decide), batch29[41]'(by decide), batch31[36]'(by decide), batch31[54]'(by decide), batch32[44]'(by decide),
  batch32[62]'(by decide), batch32[63]'(by decide), batch33[43]'(by decide), batch34[43]'(by decide), batch35[55]'(by decide), batch36[14]'(by decide),
  batch38[50]'(by decide), batch41[50]'(by decide), batch47[18]'(by decide), batch47[55]'(by decide), batch51[61]'(by decide), batch52[40]'(by decide),
  batch53[12]'(by decide), batch53[38]'(by decide), batch53[51]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys605.contains
  exactCore := true

private def localIndex605 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615405711, 3, [3, 5, 8, 9], 21⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437910372887, 3, [5, 7, 8, 9], 31⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4579644162583, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩,
  ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩, ⟨4433682514575, 3, [4, 5, 6, 8], 27⟩,
  ⟨4433682514583, 3, [3, 4, 5, 6, 8], 27⟩, ⟨4433683038743, 2, [3, 4, 5, 6, 8], 26⟩, ⟨4434152276647, 3, [3, 7, 8, 9], 21⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩,
  ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4438447637031, 3, [3, 5, 7, 9], 27⟩, ⟨4442742211095, 3, [3, 4, 7, 9], 19⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩,
  ⟨4445426565655, 3, [5, 7, 8], 26⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4455090242071, 3, [2, 5, 7, 8], 39⟩, ⟨4571054359191, 3, [0, 3, 5, 8], 24⟩, ⟨4433615405727, 3, [3, 5, 8, 9], 27⟩,
  ⟨4433615405743, 3, [3, 5, 8, 9], 27⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276663, 3, [3, 7, 8, 9], 31⟩, ⟨4434152284823, 3, [3, 4, 7, 8], 43⟩, ⟨4434152407703, 3, [3, 4, 5, 7], 39⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩,
  ⟨4434152669863, 3, [3, 4, 5, 9], 23⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4434152800919, 3, [3, 5, 7, 9], 19⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434169053847, 3, [3, 4, 5, 8], 39⟩, ⟨4434185830935, 3, [3, 7, 8, 9], 33⟩,
  ⟨4434186355223, 3, [3, 5, 7, 8], 35⟩, ⟨4434186355239, 3, [3, 5, 6, 7], 29⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4437910373047, 3, [3, 5, 7, 8], 39⟩, ⟨4438447112871, 3, [3, 7, 8, 9], 31⟩,
  ⟨4442742080167, 3, [3, 7, 8, 9], 31⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4434152800951, 3, [3, 5, 7, 8], 41⟩, ⟨4437406925479, 3, [0, 3, 5, 8], 27⟩, ⟨4445963436583, 3, [0, 3, 7], 28⟩,
  ⟨4451332670103, 3, [3, 5, 7, 9], 23⟩, ⟨4459922080407, 3, [3, 4, 5, 7], 26⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound605 : checkSeedIndex localPlan605 localIndex605 = true :=
  index_of_summary_map localPlan605 (by decide +kernel)

private def localTags605 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3166847607022058058658304002144965630929976287046008865, 3160818821779622329312208119425759999603565490358976546, 397784453765006252926722028408732309046351669723593441314,
  393761629494817256203059751435052712703655976855745531960, 397592880130808639136800170612221211984770469519111163965, 3065036388862362857052744223633632370134438396266745907, 394138765608003992732564543977362358667645953446512820257,
  3831295851576018959288664476146859322049686502095520816, 392324869709269459778956426793956515389763418176432570409, 3166856375697355914759954110626936563811241798125486114, 3160818821779622329146052480757198375752058375061635106,
  395198320771185147155285165608208075527672066999733977122, 3639730985919905678927973802494165374348972149928366142, 3256601345484600092358307942915067138176640424267087911, 1251204797604809883049618362450751237026108214702833700,
  392324909079248936074737128282359966978881330304697696274, 3065036388863767223674963966950475371712957470235299877, 395389854944972373454111604748404893150271924384156483617, 2298771080231360411963249405694097428137281775325417501,
  3448164749616779039385764631133821027550492434676449305, 3448164658739854662753715037600463732698888838742675466, 392899571613768271366684132295381168865783036380219052039, 3160818821779622307883271846162057882137283576417554481,
  393091137940970616662670857747271522846415521920611254306, 3448164749616779039401341521709425510436083923664113692, 1245160025873871440216910481312542111217825406155362311, 392324904694744024082028373671305468830032271336900067346,
  3065036388863757695659649807453655986387758053549281292, 395294072512166611263913951436752687916695340769014317089, 4996329700984517811059952455688
]

private theorem localCoverage605 :
    indexedCliqueCoverage localPlan605 localIndex605 4434152276615 35184088867519 localTags605 = true := by decide +kernel

theorem localCovered605 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152276615 x) (upper : packedSubset x 35184088867519)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan605 localIndex605 localIndexSound605
    localCoverage605 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows605 kept (equal rfl ▸ correct) noClique absent

private def localKeys606 : List Nat := []

private def localRows606 : List SemanticReceipt := []

private theorem alignedRows606 :
    localRows606.map SemanticReceipt.core = localKeys606.map (fun c => c % 2^36) := by rfl

private def localPlan606 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide),
  batch1[31]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch5[61]'(by decide),
  batch8[50]'(by decide), batch8[63]'(by decide), batch9[1]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch10[16]'(by decide),
  batch10[27]'(by decide), batch10[43]'(by decide), batch10[55]'(by decide), batch12[49]'(by decide), batch12[50]'(by decide), batch15[21]'(by decide),
  batch17[3]'(by decide), batch17[13]'(by decide), batch20[16]'(by decide), batch28[0]'(by decide), batch28[28]'(by decide), batch29[26]'(by decide),
  batch29[40]'(by decide), batch29[43]'(by decide), batch31[36]'(by decide), batch33[43]'(by decide), batch34[19]'(by decide), batch34[43]'(by decide),
  batch38[50]'(by decide), batch41[50]'(by decide), batch46[38]'(by decide), batch51[61]'(by decide), batch53[49]'(by decide), batch55[21]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys606.contains
  exactCore := true

private def localIndex606 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276647, 3, [3, 7, 8, 9], 21⟩, ⟨4434152276759, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434185700119, 3, [3, 5, 8, 9], 31⟩,
  ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩,
  ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4433615405743, 3, [3, 5, 8, 9], 27⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276623, 3, [3, 7, 8, 9], 25⟩, ⟨4434152669863, 3, [3, 4, 5, 9], 23⟩,
  ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4434252808983, 3, [3, 5, 6, 8], 31⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩,
  ⟨4442742080167, 3, [3, 7, 8, 9], 31⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4433682514839, 3, [3, 4, 5, 6, 8], 41⟩, ⟨4437406925479, 3, [0, 3, 5, 8], 27⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4434186355367, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound606 : checkSeedIndex localPlan606 localIndex606 = true :=
  index_of_summary_map localPlan606 (by decide +kernel)

private def localTags606 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 393282707100277017985276489445339840685842759525987385377, 393282680793247546007735221878523259596439722145687670821, 2394559450701128509732088937574857056059745017859805209,
  395671668998703625372837076149638931085962236748598542362, 2490341791983227017628437837893593642048313886083977249, 392324865234199816168870821420830492581140905741026066463, 392324865234199816147649582171814985491547338881300303896,
  393761604740077149098703688750142576031251021033635975176, 3065036388862362857052744223633632370134420636310573068, 394336255491817950439429802213688894633526292851795820577, 3262549657103936716544386375972039691497858163614617605,
  1251140490551537256579997734413773567900561874627067940, 393186911513956526601311170818805027001572517254140198930, 3065036388863754633102769836144210727408821360813805575, 394336255491817949758865068371811967706770322588818341921,
  2394559359065967566777140795194674287492321830996480005, 392893596904310821510695765775992408933320423297775501338, 392702034961701200433065786573279875208246328730558337024, 395198278387771470731537724771263945923032562331579518976,
  335275954178
]

private theorem localCoverage606 :
    indexedCliqueCoverage localPlan606 localIndex606 4434152276871 35184088867775 localTags606 = true := by decide +kernel

theorem localCovered606 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152276871 x) (upper : packedSubset x 35184088867775)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan606 localIndex606 localIndexSound606
    localCoverage606 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows606 kept (equal rfl ▸ correct) noClique absent

private def localKeys607 : List Nat := [4434152276559]

private def localRows607 : List SemanticReceipt := [(ofCompact SevenBitmap.row475 SevenBitmap.bank475 SevenBitmap.checked475)]

private theorem alignedRows607 :
    localRows607.map SemanticReceipt.core = localKeys607.map (fun c => c % 2^36) := by rfl

private def localPlan607 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide),
  batch2[55]'(by decide), batch3[41]'(by decide), batch3[56]'(by decide), batch5[60]'(by decide), batch6[61]'(by decide), batch8[48]'(by decide),
  batch8[62]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch10[0]'(by decide), batch10[14]'(by decide), batch10[36]'(by decide),
  batch10[43]'(by decide), batch10[44]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[16]'(by decide), batch13[39]'(by decide),
  batch13[56]'(by decide), batch14[16]'(by decide), batch14[41]'(by decide), batch15[17]'(by decide), batch15[21]'(by decide), batch15[60]'(by decide),
  batch16[52]'(by decide), batch17[1]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch18[0]'(by decide), batch18[1]'(by decide),
  batch18[33]'(by decide), batch18[53]'(by decide), batch28[26]'(by decide), batch28[52]'(by decide), batch29[38]'(by decide), batch29[39]'(by decide),
  batch31[53]'(by decide), batch32[43]'(by decide), batch32[61]'(by decide), batch32[63]'(by decide), batch33[50]'(by decide), batch34[24]'(by decide),
  batch35[56]'(by decide), batch36[46]'(by decide), batch36[53]'(by decide), batch40[11]'(by decide), batch40[19]'(by decide), batch42[10]'(by decide),
  batch43[22]'(by decide), batch43[51]'(by decide), batch43[60]'(by decide), batch46[37]'(by decide), batch47[54]'(by decide), batch51[51]'(by decide),
  batch53[52]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys607.contains
  exactCore := true

private def localIndex607 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩,
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615405655, 3, [3, 5, 8, 9], 21⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩,
  ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4434219385367, 3, [3, 6, 7, 8], 27⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩,
  ⟨4437910372879, 3, [5, 7, 8, 9], 31⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668469263, 3, [3, 4, 7, 9], 29⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩,
  ⟨5533126902351, 3, [5, 8, 9], 19⟩, ⟨22025801318991, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4434152276567, 3, [3, 7, 8, 9], 25⟩, ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4434152800847, 3, [3, 5, 7, 9], 19⟩, ⟨4434152800855, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433095311951, 3, [3, 4, 5, 8], 39⟩, ⟨4433112089103, 3, [3, 7, 8, 9], 33⟩, ⟨4433112613391, 3, [3, 5, 7, 8], 35⟩, ⟨4434186355239, 3, [3, 5, 6, 7], 29⟩, ⟨4433146167847, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩,
  ⟨4437910372951, 3, [3, 5, 7, 8], 41⟩, ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4437943927311, 3, [3, 5, 7, 8], 33⟩, ⟨4445963305575, 3, [3, 7, 8], 26⟩, ⟨4445426565647, 3, [5, 7, 8], 26⟩, ⟨4451332145743, 3, [3, 5, 7, 9], 29⟩,
  ⟨4455090242063, 3, [2, 5, 7, 8], 39⟩, ⟨4458848338447, 3, [3, 4, 7], 30⟩, ⟨4502334882383, 3, [1, 3, 5, 8], 24⟩, ⟨4433682514519, 3, [3, 5, 6, 8], 39⟩, ⟨4433079059055, 3, [3, 5, 7, 8], 37⟩, ⟨4437910372975, 3, [3, 5, 7, 8], 39⟩,
  ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩
]

private theorem localIndexSound607 : checkSeedIndex localPlan607 localIndex607 = true :=
  index_of_summary_map localPlan607 (by decide +kernel)

private def localTags607 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3166803761683012110436247585677505548513748701478518817, 3160818821779622329109705689712125693694136369644044322, 394336316875377333391733605755302825043626951516136669218,
  392516424253804777593138539142839108705777043705397448751, 396635055801948256082017580867991866524236757153210961951, 3065036388862362857052744223633632370134438258825629711, 396922373869864458926351909192654941680777967704985436193,
  3262540887893408066034303071220002709593549565074804756, 1251147798193532125422965413849767988074262301946544164, 392324862311196541485843745764445320057824701314856321042, 3065036388863767563910599423870828837221490266948636701,
  394527808665215657215649778445446465651881660791977541665, 2298771080231360411963249405649366951444419110318837780, 3927078284404075429324747538668223777602414632341471257, 3454183213158597587997999404322254203338980680369176619,
  395581432873556203280690577987115787359950851500511072309, 395485679670783194514198300822172646954962928851905417270, 2394559450924130857414392367268142239279654349083643934, 392708056439924662599186757663533161456184266932615053338,
  397497064082727907072230522187715556770084771480777789443, 2394559359065967566777468007520366046915662380088561690, 393468282732135537999367336448957642624896414636601966618, 393468282732134144862244960086855029781613457980778287106,
  397880163122284128903964576759157990360161438904971300866, 3160818821779622307883271846162057882137265992821837837, 394240534442526975836288995633422052362350094545095753762, 3448164749371466078279944664589648605078039391331029010,
  92166082205191571163830517330873811806848997658634
]

private theorem localCoverage607 :
    indexedCliqueCoverage localPlan607 localIndex607 4434152276551 35184088867455 localTags607 = true := by decide +kernel

theorem localCovered607 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152276551 x) (upper : packedSubset x 35184088867455)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan607 localIndex607 localIndexSound607
    localCoverage607 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows607 kept (equal rfl ▸ correct) noClique absent

private def localKeys608 : List Nat := []

private def localRows608 : List SemanticReceipt := []

private theorem alignedRows608 :
    localRows608.map SemanticReceipt.core = localKeys608.map (fun c => c % 2^36) := by rfl

private def localPlan608 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[60]'(by decide),
  batch6[61]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide), batch8[62]'(by decide), batch9[1]'(by decide), batch9[9]'(by decide),
  batch9[10]'(by decide), batch9[20]'(by decide), batch10[0]'(by decide), batch10[1]'(by decide), batch10[14]'(by decide), batch10[15]'(by decide),
  batch10[43]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide), batch12[50]'(by decide), batch14[16]'(by decide),
  batch15[13]'(by decide), batch15[21]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide),
  batch17[55]'(by decide), batch17[57]'(by decide), batch28[29]'(by decide), batch29[39]'(by decide), batch29[42]'(by decide), batch33[50]'(by decide),
  batch34[19]'(by decide), batch34[24]'(by decide), batch36[19]'(by decide), batch36[46]'(by decide), batch40[11]'(by decide), batch46[37]'(by decide),
  batch50[16]'(by decide), batch52[40]'(by decide), batch55[22]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys608.contains
  exactCore := true

private def localIndex608 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4434152276759, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669799, 3, [3, 4, 5, 9], 25⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩, ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩,
  ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩,
  ⟨4441668338447, 3, [3, 7, 8, 9], 31⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4434152276751, 3, [3, 7, 8, 9], 25⟩, ⟨4434152800855, 3, [3, 5, 7, 8], 35⟩, ⟨4433079059215, 3, [3, 5, 7, 8], 31⟩, ⟨4433146167847, 2, [3, 5, 6, 7, 8], 27⟩,
  ⟨4434252808983, 3, [3, 5, 6, 8], 31⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4445963305575, 3, [3, 7, 8], 26⟩, ⟨4433682514519, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433145643623, 3, [3, 6, 7, 8], 39⟩, ⟨4445963436583, 3, [0, 3, 7], 28⟩, ⟨4433112613479, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound608 : checkSeedIndex localPlan608 localIndex608 = true :=
  index_of_summary_map localPlan608 (by decide +kernel)

private def localTags608 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3166799377178099096880392211803990232081179125922005025, 3160818821779622329239513031934035630787068029395271714, 394240521288989939793482204347267135657176528428460146722,
  392516419869299865600429784531784610556927984737599754277, 396539258754103831747459480238622832996427855998020554780, 3065036388862362857052744223633632370134438241645629454, 394432064231452472434575336848400612380471346724522295329,
  3262540887893406704904835387466148856095119838003400723, 1251143413599414429640382091494658204806180281354944548, 392324857926691629493134991153390821908975642347058692114, 3065036388863762119387534332061026447270715767405023258,
  394432027693911537800872914072495717474405933969861378081, 2298771080231360411963249405645740100196347110962237459, 3448164749995897492706407192532782289152694817555873817, 3448164658739854662753715037594419343410459048945848344,
  393761585740778872610116872729254811100758566596891250705, 2969248110027757063383897408405693854037163365450321954, 394815150118137906236011825713071421408003064098600321056, 392420625835155842226451563920873285569688591514912100374,
  392612193624374131046724785150803073949896591911271268386, 77
]

private theorem localCoverage608 :
    indexedCliqueCoverage localPlan608 localIndex608 4434152276807 35184088867711 localTags608 = true := by decide +kernel

theorem localCovered608 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152276807 x) (upper : packedSubset x 35184088867711)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan608 localIndex608 localIndexSound608
    localCoverage608 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows608 kept (equal rfl ▸ correct) noClique absent

private def localKeys609 : List Nat := []

private def localRows609 : List SemanticReceipt := []

private theorem alignedRows609 :
    localRows609.map SemanticReceipt.core = localKeys609.map (fun c => c % 2^36) := by rfl

private def localPlan609 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide),
  batch1[31]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide),
  batch3[55]'(by decide), batch3[56]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch6[61]'(by decide), batch8[48]'(by decide),
  batch8[62]'(by decide), batch9[10]'(by decide), batch9[20]'(by decide), batch10[0]'(by decide), batch10[14]'(by decide), batch10[43]'(by decide),
  batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[49]'(by decide), batch13[39]'(by decide), batch14[16]'(by decide),
  batch15[21]'(by decide), batch15[59]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide), batch28[26]'(by decide), batch28[28]'(by decide),
  batch29[39]'(by decide), batch29[40]'(by decide), batch33[43]'(by decide), batch35[55]'(by decide), batch35[56]'(by decide), batch36[46]'(by decide),
  batch40[11]'(by decide), batch46[37]'(by decide), batch52[40]'(by decide), batch55[21]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys609.contains
  exactCore := true

private def localIndex609 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669799, 3, [3, 4, 5, 9], 25⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩,
  ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4434152276567, 3, [3, 7, 8, 9], 25⟩, ⟨4434152276623, 3, [3, 7, 8, 9], 25⟩,
  ⟨4434152800855, 3, [3, 5, 7, 8], 35⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4437910373047, 3, [3, 5, 7, 8], 39⟩, ⟨4437910372951, 3, [3, 5, 7, 8], 41⟩, ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩,
  ⟨4445963305575, 3, [3, 7, 8], 26⟩, ⟨4433682514519, 3, [3, 5, 6, 8], 39⟩, ⟨4445963436583, 3, [0, 3, 7], 28⟩, ⟨4434186355367, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound609 : checkSeedIndex localPlan609 localIndex609 = true :=
  index_of_summary_map localPlan609 (by decide +kernel)

private def localTags609 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 395485631532171602194580132013199557252923679252582301728, 3065036388863761098576781231827092801036694583718838305, 396251912916965188305570010651620814958428504761053610017,
  394042968559958853184129340222036320295581890510355566618, 395964559773299601929296442094019538670081529360462974986, 2969248110027757063383897408405693855173196418699825197, 395389835946096419029087390062470977189803864768747995168,
  393091092634507676053968646976666903020248273603301806120, 393378454548388717092579291473190564237161342081414987810, 394042968559958853184129340222036320295581872909309837325, 2969248201662912902092955563335710486260910321941024768,
  393091092634507676053968969519429648402445831814068109344, 1819864762097626364566892049064191587287980170624372764, 3262549657103947265297760925064407056110688548161126424, 3256601254607680139049468707996579618335707556015898660,
  394527814511824325659902455376369344455408404359241007140, 3065036388862362857052744223633632371286233824872435715, 394910941319642658761314182348870260577380505272847564833, 3262549657103936716544386375972039691497858163614879749,
  7189560711406858964695161228103116065783242811899117604, 71
]

private theorem localCoverage609 :
    indexedCliqueCoverage localPlan609 localIndex609 4434152276679 35184088867839 localTags609 = true := by decide +kernel

theorem localCovered609 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152276679 x) (upper : packedSubset x 35184088867839)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan609 localIndex609 localIndexSound609
    localCoverage609 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows609 kept (equal rfl ▸ correct) noClique absent

private def localKeys610 : List Nat := [4434152280599, 4434152280615, 4438447247911, 4451332149799]

private def localRows610 : List SemanticReceipt := [(ofCompact SevenBitmap.row478 SevenBitmap.bank478 SevenBitmap.checked478), (ofCompact SevenBitmap.row479 SevenBitmap.bank479 SevenBitmap.checked479), (ofCompact SevenBitmap.row927 SevenBitmap.bank927 SevenBitmap.checked927), (ofCompact SevenBitmap.row1203 SevenBitmap.bank1203 SevenBitmap.checked1203)]

private theorem alignedRows610 :
    localRows610.map SemanticReceipt.core = localKeys610.map (fun c => c % 2^36) := by rfl

private def localPlan610 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch1[55]'(by decide),
  batch1[58]'(by decide), batch2[1]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[9]'(by decide), batch2[10]'(by decide),
  batch2[16]'(by decide), batch2[22]'(by decide), batch4[23]'(by decide), batch7[44]'(by decide), batch9[6]'(by decide), batch9[19]'(by decide),
  batch9[25]'(by decide), batch9[26]'(by decide), batch9[27]'(by decide), batch10[9]'(by decide), batch10[11]'(by decide), batch10[27]'(by decide),
  batch10[43]'(by decide), batch10[44]'(by decide), batch10[45]'(by decide), batch10[46]'(by decide), batch11[15]'(by decide), batch11[44]'(by decide),
  batch12[16]'(by decide), batch12[17]'(by decide), batch12[53]'(by decide), batch13[58]'(by decide), batch15[19]'(by decide), batch15[21]'(by decide),
  batch17[6]'(by decide), batch17[12]'(by decide), batch17[13]'(by decide), batch17[36]'(by decide), batch17[51]'(by decide), batch18[17]'(by decide),
  batch18[20]'(by decide), batch18[24]'(by decide), batch18[26]'(by decide), batch18[27]'(by decide), batch18[28]'(by decide), batch18[35]'(by decide),
  batch18[50]'(by decide), batch18[59]'(by decide), batch20[57]'(by decide), batch28[38]'(by decide), batch28[39]'(by decide), batch28[40]'(by decide),
  batch28[59]'(by decide), batch28[60]'(by decide), batch28[61]'(by decide), batch29[20]'(by decide), batch29[21]'(by decide), batch29[28]'(by decide),
  batch29[51]'(by decide), batch31[47]'(by decide), batch31[58]'(by decide), batch31[59]'(by decide), batch32[1]'(by decide), batch32[39]'(by decide),
  batch32[49]'(by decide), batch32[50]'(by decide), batch32[55]'(by decide), batch32[58]'(by decide), batch33[32]'(by decide), batch33[44]'(by decide),
  batch33[48]'(by decide), batch34[24]'(by decide), batch34[52]'(by decide), batch34[57]'(by decide), batch34[61]'(by decide), batch35[13]'(by decide),
  batch35[21]'(by decide), batch35[32]'(by decide), batch36[23]'(by decide), batch36[29]'(by decide), batch36[51]'(by decide), batch39[10]'(by decide),
  batch39[11]'(by decide), batch39[15]'(by decide), batch39[34]'(by decide), batch39[50]'(by decide), batch40[16]'(by decide), batch40[59]'(by decide),
  batch40[60]'(by decide), batch42[14]'(by decide), batch42[17]'(by decide), batch42[61]'(by decide), batch50[18]'(by decide), batch50[48]'(by decide),
  batch50[49]'(by decide), batch51[22]'(by decide), batch51[48]'(by decide), batch51[59]'(by decide), batch52[21]'(by decide), batch53[49]'(by decide),
  batch53[51]'(by decide), batch53[55]'(by decide), batch55[52]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys610.contains
  exactCore := true

private def localIndex610 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩,
  ⟨4571054232087, 3, [3, 7, 8, 9], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩,
  ⟨5533126906391, 2, [3, 5, 7, 8, 9], 16⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433615811095, 2, [1, 3, 4, 5, 8], 29⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433078538767, 3, [4, 5, 8, 9], 15⟩, ⟨4434152538663, 3, [4, 5, 7, 9], 17⟩,
  ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673831, 3, [3, 5, 7, 9], 23⟩, ⟨4434169053735, 3, [4, 5, 8, 9], 15⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩,
  ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4434219385367, 3, [3, 6, 7, 8], 27⟩, ⟨4434219385383, 3, [3, 7, 8, 9], 21⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435762893335, 3, [4, 7, 8], 26⟩, ⟨4435779539479, 3, [0, 4, 8], 30⟩,
  ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4436299760151, 3, [5, 7, 8], 32⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4437373633063, 3, [1, 7, 8, 9], 27⟩, ⟨4441668469287, 3, [3, 4, 7, 9], 17⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩,
  ⟨4451332018711, 3, [3, 4, 7, 9], 24⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4455626981927, 3, [1, 3, 7, 9], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4709030056487, 3, [3, 4, 7, 9], 18⟩,
  ⟨4707956572711, 3, [5, 7, 8, 9], 21⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4716546245159, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4725136179751, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126906383, 2, [3, 5, 7, 8, 9], 17⟩,
  ⟨22025801454103, 3, [4, 5, 8, 9], 19⟩, ⟨22025264452135, 3, [3, 4, 7, 9], 19⟩, ⟨4433615680023, 3, [0, 4, 5, 8], 35⟩, ⟨4433078538783, 3, [4, 5, 8, 9], 27⟩, ⟨4433078538799, 3, [4, 5, 8, 9], 27⟩, ⟨4433078538807, 3, [4, 5, 8, 9], 18⟩,
  ⟨4434152288783, 3, [3, 4, 6, 7], 43⟩, ⟨4434152288791, 3, [3, 4, 6, 7], 31⟩, ⟨4434152288807, 3, [3, 4, 7, 9], 29⟩, ⟨4433078800911, 3, [4, 5, 7, 8], 41⟩, ⟨4434152542743, 3, [4, 5, 7, 8], 45⟩, ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩,
  ⟨4434152935975, 3, [3, 4, 5, 7], 43⟩, ⟨4434168934951, 3, [1, 4, 6, 8], 31⟩, ⟨4433095315983, 3, [4, 5, 6, 8], 27⟩, ⟨4434169057815, 3, [4, 5, 6, 8], 27⟩, ⟨4433095709191, 3, [3, 4, 6, 8], 31⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩,
  ⟨4433112093199, 3, [3, 6, 7, 8], 39⟩, ⟨4434185835031, 3, [3, 6, 7, 8], 39⟩, ⟨4433112351271, 3, [3, 5, 6, 7], 31⟩, ⟨4433112486439, 3, [3, 5, 7, 8], 33⟩, ⟨4433128866343, 3, [3, 6, 7, 8], 31⟩, ⟨4433145651751, 2, [3, 4, 6, 7, 8], 27⟩,
  ⟨4433146040871, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4435225899559, 3, [0, 4, 6, 7], 30⟩, ⟨4435226022439, 3, [3, 6, 7], 26⟩, ⟨4436299895303, 3, [0, 4, 7], 28⟩, ⟨4435242668583, 2, [0, 4, 6, 7, 8], 26⟩,
  ⟨4436333187623, 3, [0, 4, 7], 28⟩, ⟨4435293000231, 3, [0, 4, 6, 7], 30⟩, ⟨4437910376975, 3, [3, 5, 6, 7], 27⟩, ⟨4437373899303, 3, [3, 5, 6, 7], 35⟩, ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩, ⟨4441668473359, 3, [3, 4, 6, 7], 33⟩,
  ⟨4442742215191, 3, [3, 4, 6, 7], 29⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4441685119527, 3, [4, 6, 7, 8], 31⟩, ⟨4441735578151, 3, [3, 4, 6, 7], 29⟩, ⟨4445963309607, 3, [1, 3, 6, 7], 26⟩, ⟨4450795278879, 3, [4, 5, 7, 8], 27⟩,
  ⟨4450795278903, 3, [4, 5, 7, 8], 27⟩, ⟨4450258407951, 3, [4, 5, 7, 8], 31⟩, ⟨4451332153895, 3, [1, 3, 4, 7], 25⟩, ⟨4450325512743, 2, [1, 3, 6, 7, 8], 23⟩, ⟨4433145643575, 3, [3, 6, 7, 8], 39⟩, ⟨4433162420759, 3, [2, 3, 6, 8], 29⟩,
  ⟨4434236162599, 3, [3, 6, 7, 8], 31⟩, ⟨4435226022439, 3, [0, 3, 7], 35⟩, ⟨4437373379111, 3, [0, 6, 7], 33⟩, ⟨4437390283271, 3, [5, 6, 7, 8], 31⟩, ⟨4441668481575, 3, [3, 4, 6, 7], 29⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩,
  ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound610 : checkSeedIndex localPlan610 localIndex610 = true :=
  index_of_summary_map localPlan610 (by decide +kernel)

private def localTags610 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 397012194747127534341986444653269188386931089300607074337, 3454105753661055718933321044222920480452357798379324486, 393565611457312385493695859390144005118762058915275735077,
  395575471408466735209918817788623061627220325039912915047, 3639730985919905678928003280288607857402968809149367367, 396539358136058029197210640627970379087737956978387320871, 3448164658739854662754043438412665444421678916931096677,
  394809219253461975531567427532420113994212150222400389157, 3448164658739854662753715037668165035907541305487855659, 2400617376013716055312005040061079833407236205411766295, 4118641688536249953008549040915959535464155373025296410,
  400562062471500971714756740715121948926569615635741212716, 3448164658739854662753715032651046164491754147398094947, 1825918394473561645997267948522576347610264425977810964, 3831295851576018959288342646390428755272122105245270040,
  3735513418747962510353762177458971428770951426473001001, 400466231811326638740426873557079642903677818877545873448, 398837990374638422410620975754896888065058257699644506145, 3448164658739854662753715032651046163324459491784396822,
  479132943437024764391730092249814767557841528742416440, 3543948553069548463693038366298161444731910337900707853, 392516424276931003598457192848611553981463986175499239462, 2400608605821934199093411697075888398683268123650822145,
  1819864762099035495380442763684413044284808807617331226, 3831295851576018959288342646390428755272122105245270040, 398742307322940453958990354427930938066419139608568336437, 397586839652327976945391470806157417331761040855609770009,
  3065036388862362857052744223633632370134420636577173518, 105743804447752986101357310836464199503396776161679900705, 2400607144297996803805926882217968427297763089455845423, 2394559359065967566777469195995996054228104673165705242,
  395198390924824822167958483753667581308974810296255184922, 397497100620136439899874258577973332577299149848313991192, 3448164658739854662753715032651046163324459491512877061, 398257323989653452227697533170297543997228091178269806643,
  4996391357160540123295135567901
]

private theorem localCoverage610 :
    indexedCliqueCoverage localPlan610 localIndex610 4434152280583 35184088871487 localTags610 = true := by decide +kernel

theorem localCovered610 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152280583 x) (upper : packedSubset x 35184088871487)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan610 localIndex610 localIndexSound610
    localCoverage610 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows610 kept (equal rfl ▸ correct) noClique absent

private def localKeys611 : List Nat := [4434152280871, 4451332150055]

private def localRows611 : List SemanticReceipt := [(ofCompact SevenBitmap.row480 SevenBitmap.bank480 SevenBitmap.checked480), (ofCompact SevenBitmap.row1204 SevenBitmap.bank1204 SevenBitmap.checked1204)]

private theorem alignedRows611 :
    localRows611.map SemanticReceipt.core = localKeys611.map (fun c => c % 2^36) := by rfl

private def localPlan611 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch2[22]'(by decide), batch8[50]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[26]'(by decide),
  batch10[2]'(by decide), batch10[27]'(by decide), batch10[45]'(by decide), batch17[13]'(by decide), batch18[15]'(by decide), batch18[24]'(by decide),
  batch18[26]'(by decide), batch18[27]'(by decide), batch18[28]'(by decide), batch18[54]'(by decide), batch28[45]'(by decide), batch28[46]'(by decide),
  batch31[40]'(by decide), batch34[24]'(by decide), batch35[21]'(by decide), batch35[30]'(by decide), batch36[51]'(by decide), batch39[50]'(by decide),
  batch40[16]'(by decide), batch42[52]'(by decide), batch47[41]'(by decide), batch51[22]'(by decide), batch51[52]'(by decide), batch52[19]'(by decide),
  batch53[29]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide), batch55[52]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys611.contains
  exactCore := true

private def localIndex611 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩, ⟨4434219385383, 3, [3, 7, 8, 9], 21⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4709030052647, 3, [3, 4, 7, 9], 18⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩,
  ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4716546245159, 2, [0, 3, 7, 8, 9], 19⟩, ⟨4725136179751, 2, [0, 3, 7, 8, 9], 19⟩, ⟨22025264448295, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4433078539023, 3, [3, 4, 5, 8], 35⟩, ⟨4434152280855, 3, [3, 4, 5, 8], 29⟩,
  ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4436333187623, 3, [0, 4, 7], 28⟩, ⟨4435292996391, 2, [1, 3, 4, 5, 6], 26⟩, ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩, ⟨4441735578151, 3, [3, 4, 6, 7], 29⟩,
  ⟨4445963309607, 3, [1, 3, 6, 7], 26⟩, ⟨4450325381927, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4434152280887, 3, [3, 4, 5, 8], 33⟩, ⟨4435226022439, 3, [0, 3, 7], 35⟩, ⟨4437373506343, 3, [3, 4, 5, 9], 21⟩, ⟨4441668473639, 3, [3, 4, 7, 9], 21⟩,
  ⟨4454553371431, 3, [0, 3, 5, 7], 25⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound611 : checkSeedIndex localPlan611 localIndex611 = true :=
  index_of_summary_map localPlan611 (by decide +kernel)

private def localTags611 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 393755641722787520517974957220574781371741268665966919713, 395294101742934110902467166046906217521923261248137790534, 104790390840984368029127069152014276641805245933720702976,
  393570039783722513319869251249691852892390403481605833799, 392324890170537676976322557585545683161709218378995994655, 393378447149579893263613175589004636056835291687826231326, 395389847546988673475694596061535484843556376661469433887,
  3448164658739854662753715037598046157759131784637779979, 394048930116170557912152115922062784073263909459132944391, 392612195085273652319418960906010229207822573915569651876, 21459139841102530325017635190694516428802
]

private theorem localCoverage611 :
    indexedCliqueCoverage localPlan611 localIndex611 4434152280839 35184088871743 localTags611 = true := by decide +kernel

theorem localCovered611 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152280839 x) (upper : packedSubset x 35184088871743)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan611 localIndex611 localIndexSound611
    localCoverage611 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows611 kept (equal rfl ▸ correct) noClique absent

private def localKeys612 : List Nat := []

private def localRows612 : List SemanticReceipt := []

private theorem alignedRows612 :
    localRows612.map SemanticReceipt.core = localKeys612.map (fun c => c % 2^36) := by rfl

private def localPlan612 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch3[47]'(by decide), batch3[61]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide),
  batch8[50]'(by decide), batch9[13]'(by decide), batch9[26]'(by decide), batch9[27]'(by decide), batch10[27]'(by decide), batch11[13]'(by decide),
  batch12[53]'(by decide), batch15[21]'(by decide), batch17[13]'(by decide), batch20[24]'(by decide), batch28[0]'(by decide), batch28[3]'(by decide),
  batch28[43]'(by decide), batch28[44]'(by decide), batch28[46]'(by decide), batch29[5]'(by decide), batch31[36]'(by decide), batch32[37]'(by decide),
  batch32[50]'(by decide), batch32[58]'(by decide), batch33[43]'(by decide), batch34[43]'(by decide), batch36[29]'(by decide), batch36[51]'(by decide),
  batch38[50]'(by decide), batch38[59]'(by decide), batch40[16]'(by decide), batch40[61]'(by decide), batch41[50]'(by decide), batch47[40]'(by decide),
  batch50[17]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys612.contains
  exactCore := true

private def localIndex612 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615409815, 3, [3, 4, 5, 8, 9], 28⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673831, 3, [3, 5, 7, 9], 23⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩, ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩,
  ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4433615409823, 3, [3, 4, 5, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152157847, 3, [0, 3, 4, 8], 33⟩,
  ⟨4434152280719, 3, [3, 4, 5, 8], 35⟩, ⟨4434152280743, 3, [3, 7, 8, 9], 23⟩, ⟨4434152280855, 3, [3, 4, 5, 8], 29⟩, ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩,
  ⟨4434185835031, 3, [3, 6, 7, 8], 39⟩, ⟨4433112486439, 3, [3, 5, 7, 8], 33⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4437373899303, 3, [3, 5, 6, 7], 35⟩, ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩,
  ⟨4442742080167, 3, [3, 7, 8, 9], 31⟩, ⟨4442742084247, 3, [3, 4, 6, 7], 29⟩, ⟨4445963309607, 3, [1, 3, 6, 7], 26⟩, ⟨4450795278999, 2, [3, 4, 5, 7, 8], 23⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4434152280759, 3, [3, 4, 5, 8], 33⟩,
  ⟨4434219385495, 2, [3, 4, 5, 6, 8], 28⟩
]

private theorem localIndexSound612 : checkSeedIndex localPlan612 localIndex612 = true :=
  index_of_summary_map localPlan612 (by decide +kernel)

private def localTags612 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 395581399349983285015299795571591775048959871910513016864, 3065036388863757015193569685143649685325759404155469857, 395102513492583951584470625851687908679792326104406163489,
  393180939818221790701302770019264271379796349758421471259, 1245160026163786572175488807320151786656127611968819201, 392324847696180168176814563727596992894994504755530891282, 395671211548557324759421632855273677470613484527761166369,
  1724076484021246247956089747844748515174367295996956688, 395581399349983285015299470968895595314729671747536683027, 3160818821779622329156436832188608726529389144779784226, 394910973472790182086891849708725896018961964261647319074,
  394234514425826066435480896653191378501671766883420213274, 114088806077044359955819981909810265711733811449879
]

private theorem localCoverage612 :
    indexedCliqueCoverage localPlan612 localIndex612 4434152280711 35184088871871 localTags612 = true := by decide +kernel

theorem localCovered612 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152280711 x) (upper : packedSubset x 35184088871871)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan612 localIndex612 localIndexSound612
    localCoverage612 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows612 kept (equal rfl ▸ correct) noClique absent

private def localKeys613 : List Nat := []

private def localRows613 : List SemanticReceipt := []

private theorem alignedRows613 :
    localRows613.map SemanticReceipt.core = localKeys613.map (fun c => c % 2^36) := by rfl

private def localPlan613 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch8[48]'(by decide), batch8[62]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[20]'(by decide),
  batch9[25]'(by decide), batch10[0]'(by decide), batch10[14]'(by decide), batch10[43]'(by decide), batch12[4]'(by decide), batch13[51]'(by decide),
  batch15[12]'(by decide), batch15[21]'(by decide), batch17[1]'(by decide), batch28[2]'(by decide), batch28[41]'(by decide), batch28[42]'(by decide),
  batch28[43]'(by decide), batch28[45]'(by decide), batch31[39]'(by decide), batch32[34]'(by decide), batch32[58]'(by decide), batch33[43]'(by decide),
  batch33[48]'(by decide), batch34[24]'(by decide), batch36[29]'(by decide), batch36[46]'(by decide), batch40[11]'(by decide), batch47[39]'(by decide),
  batch50[16]'(by decide), batch52[40]'(by decide), batch56[54]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys613.contains
  exactCore := true

private def localIndex613 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669799, 3, [3, 4, 5, 9], 25⟩,
  ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437373370983, 3, [3, 7, 8, 9], 27⟩,
  ⟨4441668338279, 3, [3, 7, 8, 9], 31⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4434152157775, 3, [2, 3, 4, 8], 33⟩, ⟨4433078538831, 3, [3, 4, 5, 8], 27⟩, ⟨4434152280663, 3, [3, 4, 5, 8], 35⟩,
  ⟨4434152280719, 3, [3, 4, 5, 8], 35⟩, ⟨4433078539023, 3, [3, 4, 5, 8], 35⟩, ⟨4433632055887, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩, ⟨4433112486439, 3, [3, 5, 7, 8], 33⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433146040871, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4437373899303, 3, [3, 5, 6, 7], 35⟩, ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4445963305575, 3, [3, 7, 8], 26⟩, ⟨4433078538863, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433145643623, 3, [3, 6, 7, 8], 39⟩, ⟨4445963436583, 3, [0, 3, 7], 28⟩, ⟨4441668862503, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound613 : checkSeedIndex localPlan613 localIndex613 = true :=
  index_of_summary_map localPlan613 (by decide +kernel)

private def localTags613 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 392324847696180168197983880008012644599623989356446875679, 2969248201484502176494456993514127394101217251299495950, 393665778462153978414265105144847703427453280622169096224,
  3448164658739854662753715032651046164474020918918254619, 393953122837480150874907699542837932666729037510249287682, 394240494981536758421195005898894198273834033918194810884, 1245219856140357006088097015445618476579453226455339014,
  392324847696180168176814563727596992894994504755530891282, 393665778462220880649860374001070664852294139602784096270, 393665778462153978414264782126715983217924113826237255711, 392420631593343440907857150223059415311569132258419015714,
  1245219856140357006088092653017531362141220144125579281, 392324847696180168176814563727596992894994504755530891282, 393665778462220880649860374001070664852294139602784096270, 393665778462153978414264782126715983217924113796172484639,
  2490341791984616752108876653277233337843267329220411426, 394527821819310220076303649967407866476482958752063946783, 24160437799595686513231111828993349193750
]

private theorem localCoverage613 :
    indexedCliqueCoverage localPlan613 localIndex613 4434152280647 35184088871935 localTags613 = true := by decide +kernel

theorem localCovered613 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152280647 x) (upper : packedSubset x 35184088871935)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan613 localIndex613 localIndexSound613
    localCoverage613 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows613 kept (equal rfl ▸ correct) noClique absent

private def localKeys614 : List Nat := []

private def localRows614 : List SemanticReceipt := []

private theorem alignedRows614 :
    localRows614.map SemanticReceipt.core = localKeys614.map (fun c => c % 2^36) := by rfl

private def localPlan614 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide),
  batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide), batch3[42]'(by decide), batch3[52]'(by decide), batch4[12]'(by decide),
  batch6[20]'(by decide), batch6[21]'(by decide), batch8[3]'(by decide), batch8[50]'(by decide), batch9[1]'(by decide), batch9[4]'(by decide),
  batch9[5]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[18]'(by decide), batch10[16]'(by decide), batch10[44]'(by decide),
  batch10[45]'(by decide), batch12[6]'(by decide), batch12[16]'(by decide), batch12[17]'(by decide), batch12[50]'(by decide), batch12[51]'(by decide),
  batch12[52]'(by decide), batch16[22]'(by decide), batch17[3]'(by decide), batch18[24]'(by decide), batch18[26]'(by decide), batch25[45]'(by decide),
  batch27[4]'(by decide), batch28[37]'(by decide), batch28[57]'(by decide), batch28[58]'(by decide), batch29[18]'(by decide), batch29[19]'(by decide),
  batch29[27]'(by decide), batch29[43]'(by decide), batch29[46]'(by decide), batch31[57]'(by decide), batch32[47]'(by decide), batch32[48]'(by decide),
  batch32[54]'(by decide), batch34[19]'(by decide), batch34[24]'(by decide), batch34[32]'(by decide), batch34[38]'(by decide), batch35[30]'(by decide),
  batch35[35]'(by decide), batch36[22]'(by decide), batch39[7]'(by decide), batch39[8]'(by decide), batch39[9]'(by decide), batch39[17]'(by decide),
  batch41[55]'(by decide), batch42[13]'(by decide), batch42[52]'(by decide), batch42[61]'(by decide), batch43[59]'(by decide), batch44[8]'(by decide),
  batch47[18]'(by decide), batch47[38]'(by decide), batch49[47]'(by decide), batch50[15]'(by decide), batch51[1]'(by decide), batch53[29]'(by decide),
  batch53[30]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys614.contains
  exactCore := true

private def localIndex614 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩,
  ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615800887, 3, [3, 5, 7, 8], 31⟩,
  ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276759, 3, [3, 7, 8, 9], 23⟩, ⟨4434152278551, 3, [3, 7, 8, 9], 21⟩,
  ⟨4434152278567, 3, [3, 7, 8, 9], 18⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152538647, 3, [5, 7, 8, 9], 25⟩, ⟨4434185700119, 3, [3, 5, 8, 9], 31⟩, ⟨4434219385367, 3, [3, 6, 7, 8], 27⟩,
  ⟨4434219385383, 3, [3, 7, 8, 9], 21⟩, ⟨4436299629335, 3, [2, 3, 7, 8], 33⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4436299760151, 3, [5, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩,
  ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4450795276815, 3, [4, 5, 7, 8], 27⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩, ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4433648962071, 3, [0, 3, 8, 9], 23⟩,
  ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4434152278799, 3, [3, 4, 5, 8], 35⟩, ⟨4434152286743, 3, [3, 4, 7, 8], 43⟩, ⟨4434152286759, 3, [3, 4, 7, 8], 33⟩, ⟨4433078798863, 3, [4, 5, 7, 8], 41⟩, ⟨4434152540711, 3, [3, 4, 7, 8], 45⟩,
  ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩, ⟨4434152802839, 3, [3, 5, 7, 8], 33⟩, ⟨4434169055751, 3, [3, 4, 6, 8], 43⟩, ⟨4433112091151, 3, [3, 6, 7, 8], 39⟩, ⟨4434185832999, 3, [3, 6, 7, 8], 27⟩,
  ⟨4434186093079, 3, [3, 5, 7, 8], 49⟩, ⟨4434252808983, 3, [3, 5, 6, 8], 31⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4435762891303, 3, [0, 4, 7], 26⟩, ⟨4435796314663, 2, [1, 3, 4, 6, 8], 26⟩, ⟨4435292996391, 2, [1, 3, 4, 5, 6], 26⟩,
  ⟨4435293127175, 3, [3, 4, 7], 33⟩, ⟨4437910374951, 3, [3, 7, 8, 9], 21⟩, ⟨4441668471311, 3, [3, 4, 7, 8], 41⟩, ⟨4442742213143, 3, [3, 4, 7, 9], 23⟩, ⟨4442742213159, 3, [3, 4, 6, 7], 29⟩, ⟨4442742342167, 3, [0, 4, 7], 28⟩,
  ⟨4451332016679, 3, [3, 4, 7, 9], 24⟩, ⟨4451332147735, 3, [2, 3, 7, 8], 25⟩, ⟨4450325381927, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4450325512743, 2, [1, 3, 6, 7, 8], 23⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4707956312615, 3, [3, 7, 8, 9], 30⟩,
  ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4434152278839, 3, [3, 4, 5, 8], 33⟩, ⟨4434185833015, 3, [3, 6, 7, 8], 39⟩, ⟨4434219385623, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4435762891303, 3, [0, 3, 4], 30⟩, ⟨4454553371431, 3, [0, 3, 5, 7], 25⟩,
  ⟨4454016502311, 3, [3, 4, 7, 8], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩
]

private theorem localIndexSound614 : checkSeedIndex localPlan614 localIndex614 = true :=
  index_of_summary_map localPlan614 (by decide +kernel)

private def localTags614 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 392803758490699266342742805780049697561497472589042352160, 399221082106751960880188328412799500979562116919773102116, 398359053365014887848608383660935084698003488444211466298,
  397880233274072828794323755093976250173921531823573241914, 1819864762097626386016272748552707889296856989126234166, 3262628577991650302185963738879209930196980943136817176, 3256601254607680139049468708023176041722661229079101476,
  398646428431004324461306476383857561402841167439155363876, 394330311473871207345071530289627003267510386494989406221, 1724076575188099708451201923974849681987792579965292544, 398167484113469827680890957142111552163076790745229164563,
  1245159934552331081510579128947471245890106708864143418, 398454828398142086279345033632513396913186441588332757010, 1724076574563677481705758674652245669859849971053367327, 395294062281676066764395402499496600279025566278749782035,
  1724076483108311214257972031361956552157014661210640440, 395294054974167880109880811481072436697610467999087067155, 383128271127728375680012487966180513474026337321422904, 3256601254607680139049144342970379946981235082671292421,
  3454108678136166633428963082038757031807293367878221860, 392803856410617660724473686160745428178589580620846141500, 395485651902296687738302594010293634644839372660435193927, 399412671725787829023331948266762369911093733135221067849,
  396635061648646134950880703948362840332551997919752425505, 3065036388862362857052744223633632370134438379085107242, 395006758828287006783571427731329008957193513046454173729, 3262545272398322100437259207905281638690253123484979225,
  1251160951953576981318568497061966180101845221759123492, 4996370728904517587237071687747
]

private theorem localCoverage614 :
    indexedCliqueCoverage localPlan614 localIndex614 4434152278535 35184088869695 localTags614 = true := by decide +kernel

theorem localCovered614 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152278535 x) (upper : packedSubset x 35184088869695)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan614 localIndex614 localIndexSound614
    localCoverage614 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows614 kept (equal rfl ▸ correct) noClique absent

private def localKeys615 : List Nat := []

private def localRows615 : List SemanticReceipt := []

private theorem alignedRows615 :
    localRows615.map SemanticReceipt.core = localKeys615.map (fun c => c % 2^36) := by rfl

private def localPlan615 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch8[50]'(by decide),
  batch9[1]'(by decide), batch9[4]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch10[16]'(by decide), batch10[55]'(by decide),
  batch11[13]'(by decide), batch12[50]'(by decide), batch12[52]'(by decide), batch15[14]'(by decide), batch17[3]'(by decide), batch18[10]'(by decide),
  batch20[20]'(by decide), batch25[45]'(by decide), batch26[7]'(by decide), batch28[0]'(by decide), batch28[35]'(by decide), batch28[36]'(by decide),
  batch28[53]'(by decide), batch29[14]'(by decide), batch29[15]'(by decide), batch29[27]'(by decide), batch29[43]'(by decide), batch29[46]'(by decide),
  batch31[36]'(by decide), batch33[43]'(by decide), batch34[19]'(by decide), batch34[43]'(by decide), batch39[8]'(by decide), batch39[9]'(by decide),
  batch41[50]'(by decide), batch42[13]'(by decide), batch46[38]'(by decide), batch47[18]'(by decide), batch47[37]'(by decide), batch49[48]'(by decide),
  batch50[17]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys615.contains
  exactCore := true

private def localIndex615 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152276759, 3, [3, 7, 8, 9], 23⟩, ⟨4434152278551, 3, [3, 7, 8, 9], 21⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434185700119, 3, [3, 5, 8, 9], 31⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4442742080279, 3, [3, 7, 8, 9], 31⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4571054359191, 3, [0, 3, 5, 8], 24⟩,
  ⟨4433615407775, 3, [3, 4, 5, 8], 35⟩, ⟨4433648962071, 3, [0, 3, 8, 9], 23⟩, ⟨4433648831127, 3, [3, 5, 8, 9], 27⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152278671, 3, [3, 4, 5, 8], 35⟩, ⟨4434152147623, 3, [3, 4, 8, 9], 28⟩,
  ⟨4434152284823, 3, [3, 4, 7, 8], 43⟩, ⟨4434152407703, 3, [3, 4, 5, 7], 39⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩, ⟨4434152802839, 3, [3, 5, 7, 8], 33⟩,
  ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4434252808983, 3, [3, 5, 6, 8], 31⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4442742213143, 3, [3, 4, 7, 9], 23⟩, ⟨4442742213159, 3, [3, 4, 6, 7], 29⟩,
  ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4451332147735, 3, [2, 3, 7, 8], 25⟩, ⟨4433682514839, 3, [3, 4, 5, 6, 8], 41⟩, ⟨4433716068887, 3, [3, 4, 6, 8], 31⟩, ⟨4434152278711, 3, [3, 4, 5, 8], 33⟩, ⟨4434185702055, 3, [3, 5, 6, 8], 39⟩,
  ⟨4434219385495, 2, [3, 4, 5, 6, 8], 28⟩
]

private theorem localIndexSound615 : checkSeedIndex localPlan615 localIndex615 = true :=
  index_of_summary_map localPlan615 (by decide +kernel)

private def localTags615 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 394521873416479443473649873410772342821302089992659599392, 1245160026275291999605938408171768365439350229537394690, 392989379337159793755595515387869592337484880379429191698,
  2496353039295204528659773129341562850735918486671855633, 392324874003209640154168907815199232472480895406922792991, 389140979693250128089848174243731784245960155071385601, 2298771080231360412176133651123203738453581395808030742,
  31230634200554373107861670539440270995162020305062985753, 2298771080231360411963575271085415248608826557286256673, 3448164749705977256237134824278545068653642828603850777, 3448164658739854662753715037618597675328273965090082831,
  392612234545929362639809485960427550046905894802271768586, 26563385729510331600177297521442443235356
]

private theorem localCoverage615 :
    indexedCliqueCoverage localPlan615 localIndex615 4434152278663 35184088869823 localTags615 = true := by decide +kernel

theorem localCovered615 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152278663 x) (upper : packedSubset x 35184088869823)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan615 localIndex615 localIndexSound615
    localCoverage615 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows615 kept (equal rfl ▸ correct) noClique absent

private def localKeys616 : List Nat := []

private def localRows616 : List SemanticReceipt := []

private theorem alignedRows616 :
    localRows616.map SemanticReceipt.core = localKeys616.map (fun c => c % 2^36) := by rfl

private def localPlan616 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch3[59]'(by decide),
  batch5[60]'(by decide), batch6[61]'(by decide), batch8[48]'(by decide), batch8[62]'(by decide), batch9[1]'(by decide), batch10[0]'(by decide),
  batch10[53]'(by decide), batch12[4]'(by decide), batch12[50]'(by decide), batch12[52]'(by decide), batch13[51]'(by decide), batch14[16]'(by decide),
  batch15[60]'(by decide), batch17[1]'(by decide), batch20[17]'(by decide), batch20[19]'(by decide), batch21[16]'(by decide), batch28[26]'(by decide),
  batch28[34]'(by decide), batch29[27]'(by decide), batch33[43]'(by decide), batch34[19]'(by decide), batch39[9]'(by decide), batch46[37]'(by decide),
  batch49[44]'(by decide), batch50[12]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys616.contains
  exactCore := true

private def localIndex616 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4434152276759, 3, [3, 7, 8, 9], 23⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4437373370983, 3, [3, 7, 8, 9], 27⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩,
  ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4433615407711, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407735, 3, [3, 4, 5, 8], 35⟩, ⟨4433615931991, 3, [3, 5, 7, 8], 33⟩, ⟨4434152276567, 3, [3, 7, 8, 9], 25⟩,
  ⟨4434152278607, 3, [3, 4, 5, 8], 35⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4434252808983, 3, [3, 5, 6, 8], 31⟩, ⟨4442742213159, 3, [3, 4, 6, 7], 29⟩, ⟨4433682514519, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433111960167, 3, [3, 5, 6, 8], 35⟩, ⟨4434219256423, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound616 : checkSeedIndex localPlan616 localIndex616 = true :=
  index_of_summary_map localPlan616 (by decide +kernel)

private def localTags616 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 3448164658741247119404818505109949976912136312927027231, 484902950696954677946548157774236029695134116683583497, 394521873416479443452366323668020791915462728884992213005,
  2969248201462202111793160670001216177165398781136605184, 392420625835178142971650416532180428904287738376365342752, 394234485287137167067652009707504917345591969140863406095, 2969248110027757063383897408405694610333386579583893567,
  393851406617350617098081749161505575759321022030218854432, 1245160025985375166084948868558615686727299742311845890, 392324859388193266824037909357075654625258662002991235090, 3065036388863758035962784568954749572702406480272429074,
  393665779923478593711976107479859026345971453315514499105, 7381150331269249816626334191844143966022139910779768844, 2969248110027757063383897408405694610333386579583893512, 393851406617350617098081749161505575759321022030218854432,
  1245160025985375166084948868558615594493579373764087810, 392324878387714552125775846004978479936937917530114293778, 3065036388863758035962784648182912086966744073816379410, 393761560894782711765623504169055920669947624510650974241,
  103768290208347369798838442443934127834943553605644
]

private theorem localCoverage616 :
    indexedCliqueCoverage localPlan616 localIndex616 4434152278599 35184088869887 localTags616 = true := by decide +kernel

theorem localCovered616 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152278599 x) (upper : packedSubset x 35184088869887)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan616 localIndex616 localIndexSound616
    localCoverage616 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows616 kept (equal rfl ▸ correct) noClique absent

private def localKeys617 : List Nat := []

private def localRows617 : List SemanticReceipt := []

private theorem alignedRows617 :
    localRows617.map SemanticReceipt.core = localKeys617.map (fun c => c % 2^36) := by rfl

private def localPlan617 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch1[53]'(by decide), batch2[22]'(by decide), batch3[42]'(by decide),
  batch3[47]'(by decide), batch3[52]'(by decide), batch3[59]'(by decide), batch3[61]'(by decide), batch5[63]'(by decide), batch6[20]'(by decide),
  batch6[21]'(by decide), batch8[3]'(by decide), batch8[48]'(by decide), batch8[50]'(by decide), batch8[62]'(by decide), batch9[5]'(by decide),
  batch9[12]'(by decide), batch9[13]'(by decide), batch9[26]'(by decide), batch10[0]'(by decide), batch10[44]'(by decide), batch10[45]'(by decide),
  batch11[13]'(by decide), batch11[59]'(by decide), batch12[4]'(by decide), batch12[16]'(by decide), batch12[17]'(by decide), batch12[51]'(by decide),
  batch12[52]'(by decide), batch13[51]'(by decide), batch16[22]'(by decide), batch17[1]'(by decide), batch17[51]'(by decide), batch18[24]'(by decide),
  batch18[26]'(by decide), batch20[17]'(by decide), batch20[20]'(by decide), batch27[4]'(by decide), batch27[62]'(by decide), batch28[0]'(by decide),
  batch28[34]'(by decide), batch28[35]'(by decide), batch28[36]'(by decide), batch28[37]'(by decide), batch28[42]'(by decide), batch28[46]'(by decide),
  batch28[48]'(by decide), batch28[53]'(by decide), batch28[57]'(by decide), batch28[58]'(by decide), batch29[5]'(by decide), batch29[18]'(by decide),
  batch29[19]'(by decide), batch29[21]'(by decide), batch29[27]'(by decide), batch31[36]'(by decide), batch31[40]'(by decide), batch31[57]'(by decide),
  batch32[37]'(by decide), batch32[47]'(by decide), batch32[48]'(by decide), batch32[50]'(by decide), batch33[43]'(by decide), batch34[24]'(by decide),
  batch34[38]'(by decide), batch34[43]'(by decide), batch35[30]'(by decide), batch35[32]'(by decide), batch36[22]'(by decide), batch36[51]'(by decide),
  batch38[59]'(by decide), batch39[7]'(by decide), batch39[9]'(by decide), batch39[11]'(by decide), batch40[60]'(by decide), batch40[61]'(by decide),
  batch41[50]'(by decide), batch41[55]'(by decide), batch42[13]'(by decide), batch42[52]'(by decide), batch42[61]'(by decide), batch44[8]'(by decide),
  batch47[37]'(by decide), batch47[38]'(by decide), batch47[39]'(by decide), batch49[44]'(by decide), batch49[48]'(by decide), batch50[12]'(by decide),
  batch50[17]'(by decide), batch51[1]'(by decide), batch53[30]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide), batch53[55]'(by decide),
  batch55[51]'(by decide), batch56[25]'(by decide), batch56[27]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys617.contains
  exactCore := true

private def localIndex617 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩,
  ⟨4433615409815, 3, [3, 4, 5, 8, 9], 28⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4434152278567, 3, [3, 7, 8, 9], 18⟩,
  ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4434219385367, 3, [3, 6, 7, 8], 27⟩, ⟨4434219385383, 3, [3, 7, 8, 9], 21⟩,
  ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4435829869079, 3, [0, 4, 6, 7], 30⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4436299760151, 3, [5, 7, 8], 32⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩,
  ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4437373370983, 3, [3, 7, 8, 9], 27⟩, ⟨4450795276815, 3, [4, 5, 7, 8], 27⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4708023419431, 2, [0, 3, 4, 8, 9], 19⟩,
  ⟨4712251277863, 2, [1, 3, 7, 8, 9], 19⟩, ⟨4433615407711, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407775, 3, [3, 4, 5, 8], 35⟩, ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4433078405735, 3, [3, 4, 8, 9], 24⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152278607, 3, [3, 4, 5, 8], 35⟩, ⟨4434152278671, 3, [3, 4, 5, 8], 35⟩, ⟨4434152147623, 3, [3, 4, 8, 9], 28⟩, ⟨4434152278799, 3, [3, 4, 5, 8], 35⟩, ⟨4434152280663, 3, [3, 4, 5, 8], 35⟩, ⟨4434152280855, 3, [3, 4, 5, 8], 29⟩,
  ⟨4434152282647, 3, [3, 7, 8, 9], 28⟩, ⟨4434152284823, 3, [3, 4, 7, 8], 43⟩, ⟨4434152286743, 3, [3, 4, 7, 8], 43⟩, ⟨4434152286759, 3, [3, 4, 7, 8], 33⟩, ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4433078798863, 3, [4, 5, 7, 8], 41⟩,
  ⟨4434152540711, 3, [3, 4, 7, 8], 45⟩, ⟨4434152542743, 3, [4, 5, 7, 8], 45⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4434169055751, 3, [3, 4, 6, 8], 43⟩,
  ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩, ⟨4433112091151, 3, [3, 6, 7, 8], 39⟩, ⟨4434185832999, 3, [3, 6, 7, 8], 27⟩, ⟨4434185835031, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩,
  ⟨4435796314663, 2, [1, 3, 4, 6, 8], 26⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4435292996391, 2, [1, 3, 4, 5, 6], 26⟩, ⟨4435293000231, 3, [0, 4, 6, 7], 30⟩, ⟨4437910374951, 3, [3, 7, 8, 9], 21⟩, ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩,
  ⟨4442742084247, 3, [3, 4, 6, 7], 29⟩, ⟨4441668471311, 3, [3, 4, 7, 8], 41⟩, ⟨4442742213159, 3, [3, 4, 6, 7], 29⟩, ⟨4442742215191, 3, [3, 4, 6, 7], 29⟩, ⟨4450795278903, 3, [4, 5, 7, 8], 27⟩, ⟨4450795278999, 2, [3, 4, 5, 7, 8], 23⟩,
  ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4451332016679, 3, [3, 4, 7, 9], 24⟩, ⟨4451332147735, 3, [2, 3, 7, 8], 25⟩, ⟨4450325381927, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4450325512743, 2, [1, 3, 6, 7, 8], 23⟩, ⟨4707956312615, 3, [3, 7, 8, 9], 30⟩,
  ⟨4434152278711, 3, [3, 4, 5, 8], 33⟩, ⟨4434152278839, 3, [3, 4, 5, 8], 33⟩, ⟨4433078538863, 3, [3, 4, 5, 8], 39⟩, ⟨4433111960167, 3, [3, 5, 6, 8], 35⟩, ⟨4434185702055, 3, [3, 5, 6, 8], 39⟩, ⟨4434219256423, 3, [3, 4, 6, 8], 31⟩,
  ⟨4434219385495, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4435762891303, 3, [0, 3, 4], 30⟩, ⟨4454016502311, 3, [3, 4, 7, 8], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩,
  ⟨5533663906311, 3, [3, 7, 8, 9], 35⟩, ⟨4434152278647, 3, [3, 4, 5, 8], 39⟩, ⟨4433078539039, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound617 : checkSeedIndex localPlan617 localIndex617 = true :=
  index_of_summary_map localPlan617 (by decide +kernel)

private def localTags617 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 392707993504010405037179842517355052611246732999019921434, 3543948553069548485179085072096219628558744382046670943, 3256601254607680160654619977101461711741141985777811494,
  3448164658741262772720811649696751256420273029176950820, 2496392501222081804371883162452991493159360883216220197, 1819864762097626386078581340838163726008855708053667871, 399508534631659158077374887365535217193607419070267326488,
  1724076575455712393975948757864805190544934865012002846, 399604198682942395504807784987498824149628765226252369939, 1245159934552335164966482752422239175882840115760730186, 395581399259018544669923132956606567193901305734238502930,
  1724076574496779669780936698217634893495220744867090464, 395389840329976910156236962781323829170435698162021171219, 1724076483108310193478371127706310272085353823972692041, 395389835945471998163528208170269331021586639194223542291,
  383128271127727354900411584310534233402365500083474505, 3256601254607680139049144342970379946981235082671292421, 401232596501734481423451238707357366630617623409803460644, 399023583452367108308447082272776485814726508273545252867,
  3448164658739854662754044706046342352926582903178268766, 3256601346889574602410672129360898921710160625562681381, 400083107925931756821096274382940340085711308697555501092, 394144765163882700159189393973533289653065739025093234762,
  394048931577493802212393716874120461799559397341707698284, 766339937383483866091466992586683603869352446674145295, 3065036388862362857052744223633632370145961114645823491, 392612251993161290235679646201095788782049096445489971233,
  1724076483108321763073658421131920055246424386944241742, 399699979654268814303653712299837254191877584782894825491, 400364486358534256381677178612482585402437947211829350472, 383128269899792551392774075486095683006184004457664521,
  3256601254607680139049144342970379946981235082671292421, 399412684969844981922085689316621989815559421749114175524, 395862761799708587393361112933377758460187505299092475930, 2969248110027757063383897408405694610333386579583893567,
  395288121186912387903031546264147077387245400012196216864, 396724790540822624168385125059164998724858547757182423043, 478910702594044550103322638683005673402987553076023393, 3448164658739854662753715032651046163324459491512877102,
  394815258269483458763321626100941735674495310997047414824, 396341666564039322453707206891877150431548568565880131648, 438091583574
]

private theorem localCoverage617 :
    indexedCliqueCoverage localPlan617 localIndex617 4434152282631 35184088873983 localTags617 = true := by decide +kernel

theorem localCovered617 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152282631 x) (upper : packedSubset x 35184088873983)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan617 localIndex617 localIndexSound617
    localCoverage617 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows617 kept (equal rfl ▸ correct) noClique absent

private def localKeys618 : List Nat := []

private def localRows618 : List SemanticReceipt := []

private theorem alignedRows618 :
    localRows618.map SemanticReceipt.core = localKeys618.map (fun c => c % 2^36) := by rfl

private def localPlan618 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch3[45]'(by decide), batch4[14]'(by decide), batch8[7]'(by decide), batch8[43]'(by decide),
  batch8[49]'(by decide), batch8[50]'(by decide), batch9[2]'(by decide), batch9[3]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide),
  batch9[13]'(by decide), batch9[17]'(by decide), batch9[24]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch10[10]'(by decide),
  batch10[15]'(by decide), batch10[43]'(by decide), batch10[44]'(by decide), batch12[5]'(by decide), batch12[16]'(by decide), batch12[17]'(by decide),
  batch15[13]'(by decide), batch15[17]'(by decide), batch16[52]'(by decide), batch17[2]'(by decide), batch17[55]'(by decide), batch17[57]'(by decide),
  batch18[1]'(by decide), batch18[14]'(by decide), batch18[16]'(by decide), batch20[34]'(by decide), batch27[7]'(by decide), batch28[1]'(by decide),
  batch28[29]'(by decide), batch28[30]'(by decide), batch28[33]'(by decide), batch28[55]'(by decide), batch28[56]'(by decide), batch29[16]'(by decide),
  batch29[17]'(by decide), batch29[42]'(by decide), batch29[45]'(by decide), batch31[38]'(by decide), batch31[56]'(by decide), batch32[30]'(by decide),
  batch32[33]'(by decide), batch32[45]'(by decide), batch32[46]'(by decide), batch32[53]'(by decide), batch34[44]'(by decide), batch35[57]'(by decide),
  batch36[19]'(by decide), batch36[21]'(by decide), batch38[54]'(by decide), batch39[5]'(by decide), batch39[6]'(by decide), batch39[16]'(by decide),
  batch40[58]'(by decide), batch41[52]'(by decide), batch42[11]'(by decide), batch42[12]'(by decide), batch47[34]'(by decide), batch47[35]'(by decide),
  batch47[36]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys618.contains
  exactCore := true

private def localIndex618 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4434152146727, 3, [3, 4, 8, 9], 21⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152277519, 3, [3, 7, 8, 9], 21⟩, ⟨4434152277543, 3, [3, 7, 8, 9], 21⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078796815, 3, [5, 7, 8, 9], 23⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩,
  ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4434219385367, 3, [3, 6, 7, 8], 27⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4436299760151, 3, [5, 7, 8], 32⟩,
  ⟨4441668338447, 3, [3, 7, 8, 9], 31⟩, ⟨4441668469263, 3, [3, 4, 7, 9], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩,
  ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4433615414807, 3, [0, 3, 4, 8], 35⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩, ⟨4434152154919, 3, [0, 3, 4, 8], 33⟩,
  ⟨4434152276751, 3, [3, 7, 8, 9], 25⟩, ⟨4433615406639, 3, [3, 4, 8, 9], 28⟩, ⟨4434152277783, 3, [3, 4, 5, 8], 29⟩, ⟨4433078543887, 3, [3, 4, 7, 8], 39⟩, ⟨4433078543911, 3, [3, 4, 6, 7], 35⟩, ⟨4433078797847, 3, [3, 4, 7, 8], 41⟩,
  ⟨4433078797863, 3, [3, 4, 7, 8], 41⟩, ⟨4433079059215, 3, [3, 5, 7, 8], 31⟩, ⟨4433079059983, 3, [3, 5, 7, 8], 33⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095312903, 3, [3, 4, 6, 8], 39⟩, ⟨4434185700879, 3, [2, 3, 8, 9], 27⟩,
  ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4434185831959, 3, [3, 6, 7, 8], 39⟩, ⟨4433112090151, 3, [3, 6, 7, 8], 39⟩, ⟨4433112351247, 3, [3, 5, 7, 8], 51⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4436836632087, 3, [3, 5, 8], 27⟩,
  ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4437910373903, 3, [3, 5, 7, 8], 43⟩, ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩, ⟨4441668470295, 3, [3, 4, 7, 8], 41⟩, ⟨4441668470311, 3, [3, 4, 6, 7], 33⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩,
  ⟨4450795275799, 3, [4, 5, 7, 8], 27⟩, ⟨4450258274087, 3, [3, 4, 7, 8], 33⟩, ⟨4450258404879, 3, [2, 3, 7, 8], 31⟩, ⟨4450258404903, 3, [3, 4, 7, 8], 29⟩, ⟨4433078535967, 3, [3, 4, 5, 8], 39⟩, ⟨4433078535983, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433078535991, 3, [3, 4, 5, 8], 33⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩
]

private theorem localIndexSound618 : checkSeedIndex localPlan618 localIndex618 = true :=
  index_of_summary_map localPlan618 (by decide +kernel)

private def localTags618 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 3543948553069548485096013075955192087090556225718386720, 3543948553069548463693038371281429840953608686625034249, 395389849008468009721111424265824325615258906864591769609,
  1245160026699011602828392391376890615437087256013246531, 392324847696180168176814563727596992894994504755530891282, 1724076575076594961559524918465717854259842402213236796, 398071703142009604410853846090923907811192081019550826515,
  1245159934552329380098743890469748016460951196823523385, 3549893941774812407448911499511928173413741632173572114, 2496319424980567321584814232780135343578713377132711944, 395006748507233132310940415771022208138292711794759696415,
  3065036388862362857052744228616900766349082265231233050, 392708000903198355826468658958620297351867745930829758497, 3065036388862362857052744223633632371296930054374756403, 396730842619214319927310007161456697362801883544197136417,
  3065036388862362857052744223633632370134438379086549006, 396730841157712682596396704284824214606901640345818365985, 2298771080231360412176133651123203738453581460503334915, 398167485576266291481145762231121945071165636057306365977,
  397688668408372113002729607487822249841413967311137738808, 392420723756346746019951182888642609979711091889160523828, 398742216710664057806229522055851682454654296170752905277, 1724076483108319721171761693562412723046864768875696129,
  478910794028513396698752893606671864072018656455294995, 395767026043432978149782480627580418127152954421766389773, 2969248201239197722551657017603410048598142512759771165, 394815191040072247775300882300572908943087534863749808160,
  92167374253595788545932875343499117213069134336054
]

private theorem localCoverage618 :
    indexedCliqueCoverage localPlan618 localIndex618 4434152277511 35184088868671 localTags618 = true := by decide +kernel

theorem localCovered618 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152277511 x) (upper : packedSubset x 35184088868671)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan618 localIndex618 localIndexSound618
    localCoverage618 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows618 kept (equal rfl ▸ correct) noClique absent

private def localKeys619 : List Nat := []

private def localRows619 : List SemanticReceipt := []

private theorem alignedRows619 :
    localRows619.map SemanticReceipt.core = localKeys619.map (fun c => c % 2^36) := by rfl

private def localPlan619 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch4[14]'(by decide), batch5[61]'(by decide), batch8[50]'(by decide),
  batch9[12]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch10[43]'(by decide), batch12[49]'(by decide), batch20[34]'(by decide),
  batch20[43]'(by decide), batch25[24]'(by decide), batch27[58]'(by decide), batch28[0]'(by decide), batch28[28]'(by decide), batch28[32]'(by decide),
  batch29[40]'(by decide), batch31[36]'(by decide), batch31[54]'(by decide), batch32[33]'(by decide), batch32[46]'(by decide), batch33[43]'(by decide),
  batch34[43]'(by decide), batch38[54]'(by decide), batch39[6]'(by decide), batch41[50]'(by decide), batch44[54]'(by decide), batch44[55]'(by decide),
  batch47[33]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys619.contains
  exactCore := true

private def localIndex619 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4433615414807, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4434152146599, 3, [3, 4, 8, 9], 31⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276623, 3, [3, 7, 8, 9], 25⟩, ⟨4434152277655, 3, [3, 4, 5, 8], 29⟩,
  ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4434169053847, 3, [3, 4, 5, 8], 39⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433112090151, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩,
  ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩, ⟨4441668470311, 3, [3, 4, 6, 7], 33⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4433615406751, 3, [3, 4, 5, 8], 35⟩, ⟨4433615406767, 3, [3, 4, 5, 8], 35⟩,
  ⟨4434152277687, 3, [3, 4, 5, 8], 33⟩
]

private theorem localIndexSound619 : checkSeedIndex localPlan619 localIndex619 = true :=
  index_of_summary_map localPlan619 (by decide +kernel)

private def localTags619 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 394234530502567089312692106214928821323272427691550244896, 1245160026275289277279502785346579255400583590886576136, 389135133597497823647706234307198542204767353779191826,
  3448164658739854662753715032651046163324459491512877061, 2496313578572591313096509838543219786259509137373597718, 392995315956810631904377037215805805488381941191683342367, 6040237194034523462556548685585031331415187951486767110,
  3065036388862362857052744223633632370145961114645823491, 394719408607513192344331261979402666690603515139430940705, 393282682345803122921650640378943616438857905760258297870, 2490341791983227017628437837893517658774004130193870857,
  392995318879813906566182873623198440511520658457867845663, 392995315956810631883249258755660085880260847038813442054, 392420660911107321859084883344379649162873635358459957254, 1440008529424905605120
]

private theorem localCoverage619 :
    indexedCliqueCoverage localPlan619 localIndex619 4434152277639 35184088868799 localTags619 = true := by decide +kernel

theorem localCovered619 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152277639 x) (upper : packedSubset x 35184088868799)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan619 localIndex619 localIndexSound619
    localCoverage619 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows619 kept (equal rfl ▸ correct) noClique absent

private def localKeys620 : List Nat := []

private def localRows620 : List SemanticReceipt := []

private theorem alignedRows620 :
    localRows620.map SemanticReceipt.core = localKeys620.map (fun c => c % 2^36) := by rfl

private def localPlan620 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch8[41]'(by decide), batch8[48]'(by decide),
  batch8[49]'(by decide), batch9[2]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[24]'(by decide), batch10[0]'(by decide),
  batch10[1]'(by decide), batch10[15]'(by decide), batch10[43]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide), batch12[16]'(by decide),
  batch12[49]'(by decide), batch15[13]'(by decide), batch15[17]'(by decide), batch16[52]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide),
  batch17[55]'(by decide), batch17[57]'(by decide), batch18[1]'(by decide), batch28[28]'(by decide), batch28[29]'(by decide), batch28[31]'(by decide),
  batch28[52]'(by decide), batch29[40]'(by decide), batch29[45]'(by decide), batch31[37]'(by decide), batch32[30]'(by decide), batch32[31]'(by decide),
  batch33[43]'(by decide), batch36[19]'(by decide), batch36[21]'(by decide), batch38[52]'(by decide), batch42[11]'(by decide), batch43[60]'(by decide),
  batch44[55]'(by decide), batch47[32]'(by decide), batch50[3]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys620.contains
  exactCore := true

private def localIndex620 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433078404711, 3, [3, 4, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152277519, 3, [3, 7, 8, 9], 21⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩,
  ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4441668338447, 3, [3, 7, 8, 9], 31⟩, ⟨4441668469263, 3, [3, 4, 7, 9], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4434152276623, 3, [3, 7, 8, 9], 25⟩, ⟨4434152276751, 3, [3, 7, 8, 9], 25⟩, ⟨4434152277591, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4433079059983, 3, [3, 5, 7, 8], 33⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4434185700879, 3, [2, 3, 8, 9], 27⟩, ⟨4433111959143, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4437910373903, 3, [3, 5, 7, 8], 43⟩, ⟨4441668339303, 3, [3, 4, 7, 8], 33⟩, ⟨4450258404879, 3, [2, 3, 7, 8], 31⟩, ⟨4502334882383, 3, [1, 3, 5, 8], 24⟩,
  ⟨4433615406767, 3, [3, 4, 5, 8], 35⟩, ⟨4433078535791, 3, [3, 4, 5, 8], 39⟩, ⟨4434219255399, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound620 : checkSeedIndex localPlan620 localIndex620 = true :=
  index_of_summary_map localPlan620 (by decide +kernel)

private def localTags620 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 3448164658741252904251787308160826314342877310388011039, 395677194936215960409289200990867867277411873110937309194, 3256601254607680139049144342970379946981235082668605444,
  396539274830889445523747278759997679615714972678926696484, 3262578887605011233937102689425628782369734417546743831, 397018165071992253174053480236313579031539509999989030948, 2394559359065967566777144038602337396336324153031458821,
  3256601346242834956713792151922357090011412883448987674, 393378457470945977530968866646584973634175117460922564644, 3160818821779622307883271846162057882137265992552943651, 394432089077627035837822572542484044793508894747618705442,
  3448164749951295661959479166150294630061894210495844372, 484962872420186718390063804949221484894226970847350803, 2394559359065967566777144038602337396336323916542578723, 3256601346242834956713792151922357090011412883448987674,
  393378457470945977530968866012759673520060416712570961956, 3160818821779622307883271846162057882137265992552943651, 392708003825108876278567129894978983734446470069729099810, 3448164749482972186212820148856827646663819746933870612,
  7189629401939199776746582830639402415896840588851875843, 71
]

private theorem localCoverage620 :
    indexedCliqueCoverage localPlan620 localIndex620 4434152277575 35184088868863 localTags620 = true := by decide +kernel

theorem localCovered620 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152277575 x) (upper : packedSubset x 35184088868863)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan620 localIndex620 localIndexSound620
    localCoverage620 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows620 kept (equal rfl ▸ correct) noClique absent

private def localKeys621 : List Nat := []

private def localRows621 : List SemanticReceipt := []

private theorem alignedRows621 :
    localRows621.map SemanticReceipt.core = localKeys621.map (fun c => c % 2^36) := by rfl

private def localPlan621 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch3[45]'(by decide), batch3[61]'(by decide), batch4[14]'(by decide), batch5[61]'(by decide),
  batch6[2]'(by decide), batch8[41]'(by decide), batch8[43]'(by decide), batch8[48]'(by decide), batch8[50]'(by decide), batch9[3]'(by decide),
  batch9[9]'(by decide), batch9[10]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch9[25]'(by decide),
  batch10[0]'(by decide), batch10[2]'(by decide), batch10[43]'(by decide), batch12[4]'(by decide), batch12[16]'(by decide), batch12[17]'(by decide),
  batch12[53]'(by decide), batch17[1]'(by decide), batch17[51]'(by decide), batch18[16]'(by decide), batch20[24]'(by decide), batch20[34]'(by decide),
  batch20[43]'(by decide), batch25[24]'(by decide), batch27[7]'(by decide), batch27[58]'(by decide), batch28[0]'(by decide), batch28[30]'(by decide),
  batch28[31]'(by decide), batch28[32]'(by decide), batch28[33]'(by decide), batch28[41]'(by decide), batch28[43]'(by decide), batch28[45]'(by decide),
  batch28[47]'(by decide), batch28[52]'(by decide), batch28[55]'(by decide), batch28[56]'(by decide), batch29[16]'(by decide), batch29[17]'(by decide),
  batch29[20]'(by decide), batch31[36]'(by decide), batch31[37]'(by decide), batch31[38]'(by decide), batch31[56]'(by decide), batch32[31]'(by decide),
  batch32[32]'(by decide), batch32[33]'(by decide), batch32[34]'(by decide), batch32[45]'(by decide), batch32[46]'(by decide), batch32[49]'(by decide),
  batch33[43]'(by decide), batch34[43]'(by decide), batch34[44]'(by decide), batch36[21]'(by decide), batch38[52]'(by decide), batch38[54]'(by decide),
  batch39[5]'(by decide), batch39[6]'(by decide), batch39[10]'(by decide), batch40[58]'(by decide), batch41[50]'(by decide), batch41[52]'(by decide),
  batch42[11]'(by decide), batch42[12]'(by decide), batch47[32]'(by decide), batch47[33]'(by decide), batch47[34]'(by decide), batch47[35]'(by decide),
  batch47[36]'(by decide), batch50[3]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide), batch53[55]'(by decide), batch55[52]'(by decide),
  batch56[26]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys621.contains
  exactCore := true

private def localIndex621 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433078404711, 3, [3, 4, 8, 9], 27⟩, ⟨4434152146727, 3, [3, 4, 8, 9], 21⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152277543, 3, [3, 7, 8, 9], 21⟩,
  ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4436299760151, 3, [5, 7, 8], 32⟩,
  ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4433615409823, 3, [3, 4, 5, 8], 35⟩, ⟨4433615414807, 3, [0, 3, 4, 8], 35⟩,
  ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩, ⟨4434152146599, 3, [3, 4, 8, 9], 31⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433615406639, 3, [3, 4, 8, 9], 28⟩,
  ⟨4434152277591, 3, [3, 4, 5, 8], 35⟩, ⟨4434152277655, 3, [3, 4, 5, 8], 29⟩, ⟨4434152277783, 3, [3, 4, 5, 8], 29⟩, ⟨4433078538831, 3, [3, 4, 5, 8], 27⟩, ⟨4434152280719, 3, [3, 4, 5, 8], 35⟩, ⟨4433078539023, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433078539791, 3, [3, 7, 8, 9], 27⟩, ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4433078543887, 3, [3, 4, 7, 8], 39⟩, ⟨4433078543911, 3, [3, 4, 6, 7], 35⟩, ⟨4433078797847, 3, [3, 4, 7, 8], 41⟩, ⟨4433078797863, 3, [3, 4, 7, 8], 41⟩,
  ⟨4433078800911, 3, [4, 5, 7, 8], 41⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095312903, 3, [3, 4, 6, 8], 39⟩, ⟨4433111959143, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434185701143, 3, [3, 5, 6, 8], 39⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩, ⟨4434185831959, 3, [3, 6, 7, 8], 39⟩, ⟨4433112090151, 3, [3, 6, 7, 8], 39⟩, ⟨4433112093199, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4437910373903, 3, [3, 5, 7, 8], 43⟩, ⟨4441668339303, 3, [3, 4, 7, 8], 33⟩, ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩,
  ⟨4441668470295, 3, [3, 4, 7, 8], 41⟩, ⟨4441668470311, 3, [3, 4, 6, 7], 33⟩, ⟨4441668473359, 3, [3, 4, 6, 7], 33⟩, ⟨4450795275799, 3, [4, 5, 7, 8], 27⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4450258274087, 3, [3, 4, 7, 8], 33⟩,
  ⟨4450258404879, 3, [2, 3, 7, 8], 31⟩, ⟨4450258404903, 3, [3, 4, 7, 8], 29⟩, ⟨4433078535791, 3, [3, 4, 5, 8], 39⟩, ⟨4434152277687, 3, [3, 4, 5, 8], 33⟩, ⟨4433078535967, 3, [3, 4, 5, 8], 39⟩, ⟨4433078535983, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433078535991, 3, [3, 4, 5, 8], 33⟩, ⟨4434219255399, 3, [3, 4, 6, 8], 31⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩,
  ⟨4433078538871, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound621 : checkSeedIndex localPlan621 localIndex621 = true :=
  index_of_summary_map localPlan621 (by decide +kernel)

private def localTags621 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 398742276630737063987247399268121997766970556443290173466, 398263363006812276505938716926512961434319546500205641761, 399316857232205625319840141235667537800112916911632678943,
  392420742755756553818566175408936399935871448518588698691, 1819864762097626386047427005041459998473545550299074633, 398646489813404069301627338559060689083476720237443350552, 2298771080231360433355840308946923766841039754853027864,
  394623684635664949814952912154451670761578184630005792793, 1819864762097626364566893475212219731627840018369744919, 398838056141097050388087359587727443090351276265397878808, 2298771080231360433433724920296987245453225464564158527,
  398359143978094093814153605823510102042865939791411281945, 2298771080231360411963577093379092054925954829132238870, 394623684635664949814952912154451670761578184630005792793, 4405931987586821124263503500128347606185455926264467478,
  3543948553069548463693038366298161444731910337900707853, 3639730985919905678928300940577379059588546464462667814, 3160818821781028376099057218000508409875153260963692583, 398550711765125553218230174241605820309293739201985249314,
  399987362030399342099843292819430076792731936414043865121, 1724076483108323124011007951986230552254916842070937601, 399789800530709534788806448777354098463225661899230674963, 4405931987586821123977605348106678976358804621579915278,
  395479683129520623988840290559989735155224440836356964365, 398071792295060435421108357150538127769373985309190393857, 395862790937996073347486640369538582341314561408509218874, 396150103251830787992262280341762312502753350381570756639,
  2394559359065967566777144038602337396336324153031000069, 398161974253547337295279054276857814576556540160961871898, 2394559359065967566777140795234569079343337099882860604, 396150104621429686084285935524884200287114239210445668378,
  1724076484021246247956089747778181889678432109796331597, 394719370607978613590090533288425117779672350653236641811, 394048979808541970789567852999675540185766846261203374144, 2490341791983227017628437837893517659915103677189001232,
  395766980829119500253477376409801506462784320610324906015, 2394559359065967566777144038602337396336323916544147519, 3256601346666548094602426913101914010875183201821589530, 393186892605334467102212912136344026441704378027429265444,
  34368908811665612723637423873399827202053
]

private theorem localCoverage621 :
    indexedCliqueCoverage localPlan621 localIndex621 4434152281607 35184088872959 localTags621 = true := by decide +kernel

theorem localCovered621 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152281607 x) (upper : packedSubset x 35184088872959)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan621 localIndex621 localIndexSound621
    localCoverage621 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows621 kept (equal rfl ▸ correct) noClique absent

private def localKeys622 : List Nat := []

private def localRows622 : List SemanticReceipt := []

private theorem alignedRows622 :
    localRows622.map SemanticReceipt.core = localKeys622.map (fun c => c % 2^36) := by rfl

private def localPlan622 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch1[53]'(by decide), batch3[42]'(by decide), batch3[45]'(by decide),
  batch3[52]'(by decide), batch3[59]'(by decide), batch4[14]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[20]'(by decide),
  batch6[21]'(by decide), batch8[3]'(by decide), batch8[41]'(by decide), batch8[43]'(by decide), batch8[48]'(by decide), batch8[50]'(by decide),
  batch9[3]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch10[0]'(by decide), batch12[4]'(by decide),
  batch12[16]'(by decide), batch12[17]'(by decide), batch12[51]'(by decide), batch12[52]'(by decide), batch16[22]'(by decide), batch17[1]'(by decide),
  batch18[16]'(by decide), batch20[17]'(by decide), batch20[20]'(by decide), batch20[34]'(by decide), batch20[43]'(by decide), batch25[24]'(by decide),
  batch27[4]'(by decide), batch27[7]'(by decide), batch27[58]'(by decide), batch28[0]'(by decide), batch28[31]'(by decide), batch28[32]'(by decide),
  batch28[33]'(by decide), batch28[34]'(by decide), batch28[35]'(by decide), batch28[37]'(by decide), batch28[56]'(by decide), batch29[16]'(by decide),
  batch29[17]'(by decide), batch29[18]'(by decide), batch31[36]'(by decide), batch31[38]'(by decide), batch31[56]'(by decide), batch32[31]'(by decide),
  batch32[32]'(by decide), batch32[33]'(by decide), batch32[45]'(by decide), batch32[46]'(by decide), batch32[47]'(by decide), batch33[43]'(by decide),
  batch34[43]'(by decide), batch34[44]'(by decide), batch38[52]'(by decide), batch38[54]'(by decide), batch39[5]'(by decide), batch39[6]'(by decide),
  batch39[7]'(by decide), batch40[58]'(by decide), batch41[50]'(by decide), batch41[52]'(by decide), batch42[12]'(by decide), batch43[59]'(by decide),
  batch47[32]'(by decide), batch47[33]'(by decide), batch47[34]'(by decide), batch47[35]'(by decide), batch47[36]'(by decide), batch50[3]'(by decide),
  batch53[49]'(by decide), batch53[54]'(by decide), batch53[55]'(by decide), batch55[51]'(by decide), batch56[25]'(by decide)
]
  ears := group7_sharedEarTable
  accepted := localKeys622.contains
  exactCore := true

private def localIndex622 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4433078404711, 3, [3, 4, 8, 9], 27⟩, ⟨4434152146727, 3, [3, 4, 8, 9], 21⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152277543, 3, [3, 7, 8, 9], 21⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩,
  ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4436299760151, 3, [5, 7, 8], 32⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4450795276815, 3, [4, 5, 7, 8], 27⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩,
  ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨4433615407711, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407775, 3, [3, 4, 5, 8], 35⟩, ⟨4433615414807, 3, [0, 3, 4, 8], 35⟩, ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩, ⟨4433648830103, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433682516535, 3, [3, 4, 6, 8], 31⟩, ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩, ⟨4434152146599, 3, [3, 4, 8, 9], 31⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152277591, 3, [3, 4, 5, 8], 35⟩, ⟨4434152277655, 3, [3, 4, 5, 8], 29⟩,
  ⟨4434152277783, 3, [3, 4, 5, 8], 29⟩, ⟨4434152278607, 3, [3, 4, 5, 8], 35⟩, ⟨4434152278671, 3, [3, 4, 5, 8], 35⟩, ⟨4434152278799, 3, [3, 4, 5, 8], 35⟩, ⟨4433078543911, 3, [3, 4, 6, 7], 35⟩, ⟨4433078797847, 3, [3, 4, 7, 8], 41⟩,
  ⟨4433078797863, 3, [3, 4, 7, 8], 41⟩, ⟨4433078798863, 3, [4, 5, 7, 8], 41⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095312903, 3, [3, 4, 6, 8], 39⟩, ⟨4433111959143, 3, [3, 5, 6, 8], 35⟩,
  ⟨4434185701143, 3, [3, 5, 6, 8], 39⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4434185831959, 3, [3, 6, 7, 8], 39⟩, ⟨4433112090151, 3, [3, 6, 7, 8], 39⟩, ⟨4433112091151, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩,
  ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4441668339303, 3, [3, 4, 7, 8], 33⟩, ⟨4441668339495, 3, [3, 4, 6, 7], 33⟩, ⟨4441668470295, 3, [3, 4, 7, 8], 41⟩, ⟨4441668470311, 3, [3, 4, 6, 7], 33⟩,
  ⟨4441668471311, 3, [3, 4, 7, 8], 41⟩, ⟨4450795275799, 3, [4, 5, 7, 8], 27⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4450258274087, 3, [3, 4, 7, 8], 33⟩, ⟨4450258404903, 3, [3, 4, 7, 8], 29⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩,
  ⟨4433078535791, 3, [3, 4, 5, 8], 39⟩, ⟨4434152277687, 3, [3, 4, 5, 8], 33⟩, ⟨4433078535967, 3, [3, 4, 5, 8], 39⟩, ⟨4433078535983, 3, [3, 4, 5, 8], 39⟩, ⟨4433078535991, 3, [3, 4, 5, 8], 33⟩, ⟨4434219255399, 3, [3, 4, 6, 8], 31⟩,
  ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨5533663906311, 3, [3, 7, 8, 9], 35⟩, ⟨4434152278647, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound622 : checkSeedIndex localPlan622 localIndex622 = true :=
  index_of_summary_map localPlan622 (by decide +kernel)

private def localTags622 : Array Nat :=
  #[
  2298771080231360412176133651123203738438082632658321420, 399029517241251941246632775668020577344386244714952261657, 398550710303668516697175155336613005767591991166634102849, 392612301775428395700451785233486512094101250384666234941,
  399795804472273695100598186679546308228967816956448149574, 1724076483108323464464721065398364861405539922040197123, 398742169941205333021981214784726775233843224470024093715, 1819864762099029710538990459078678924805095651559542848,
  398454924947792559213091442615174161929707553398841737240, 1724076483106915375952519829037562807556872752328151067, 395006815826871776443045813875104876581776349984888193043, 1819864762099020522925467712087051094428848539720880194,
  398550648920599722576273520467271797083340080801822343192, 1819864762097626385844927506769838517433800271033012250, 398454867949228702287030531908650295604545964522167926808, 478910702594063286532494110213021132541256715042557978,
  3448164658739854662753715032651046163324459491512877102, 3543948553069548485121975035619260436435054778265239589, 3065036480988148020989224128045793132264634215695843366, 398933736269947827297859829285470651656273451113724903457,
  395198389463278557464122759815066235390288178543528579135, 1245160026832808587843850343736509890673192578085752910, 1724076574719775552196921478096143854585345916187901970, 478910702594044550030626283570904073113561214819176524,
  3448164658739854662753715032651046163324459491512877102, 398071798141089262691191767588436142176077827730841997350, 2394559359065967566777140795240614058930955025416523835, 389158517580507819951479116870028581415917060022800425,
  2298771080231360412176133651123203738453581455937572908, 31230675123313842559856611556961215913613883116072075289, 2298771080231360411963576697205638578707829279407411260, 478910704267997320075817415876304296465525061998739481,
  1245219856140357006088092652932832123328184309812760620, 392612208148112170308591772239405668462319254212130832402, 397401348878976570829174370739501175222748191310579896349, 383128271127735500160342748459771721340803696844673046,
  3256601254607680139049144342970379946981235082671292421, 398263307468189010169905018575566047963982907659265114148, 478910795701060439205472023002149322896270639321911319, 6892969823818712263276886495275
]

private theorem localCoverage622 :
    indexedCliqueCoverage localPlan622 localIndex622 4434152279559 35184088875007 localTags622 = true := by decide +kernel

theorem localCovered622 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152279559 x) (upper : packedSubset x 35184088875007)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan622 localIndex622 localIndexSound622
    localCoverage622 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows622 kept (equal rfl ▸ correct) noClique absent

private def localKeys623 : List Nat := []

private def localRows623 : List SemanticReceipt := []

private theorem alignedRows623 :
    localRows623.map SemanticReceipt.core = localKeys623.map (fun c => c % 2^36) := by rfl

private def localPlan623 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group7_sharedEarTable
  accepted := localKeys623.contains
  exactCore := true

private def localIndex623 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound623 : checkSeedIndex localPlan623 localIndex623 = true :=
  index_of_summary_map localPlan623 (by decide +kernel)

private def localTags623 : Array Nat :=
  #[
  45
]

private theorem localCoverage623 :
    indexedCliqueCoverage localPlan623 localIndex623 4434152210951 35184088809471 localTags623 = true := by decide +kernel

theorem localCovered623 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152210951 x) (upper : packedSubset x 35184088809471)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan623 localIndex623 localIndexSound623
    localCoverage623 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows623 kept (equal rfl ▸ correct) noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def group8_sharedEarTable : Array Nat := #[
  15446009154, 15443060034, 15476483394, 15441831234, 15439587234, 15443056194, 15446009153, 15443060033, 15476483393,
  15441831233, 15443056193, 15693355074, 15693355073, 9757566817, 9757555297, 15389468513, 15389456993, 15695701314,
  15439587233, 15194350914, 15194350913, 10899383617, 14049323154, 14049507474, 14049376914, 14049388434, 14051604114,
  14051419794, 15693334674, 14103831954, 14100882834, 11151041857, 11148092737, 11181516097, 11146863937, 11144619937,
  11148088897, 14300981394, 14301165714, 14623982994, 14671168914, 14584096914, 14052534114, 14052522594, 15389468514,
  15389456994, 14052534113, 14052522593, 11094501217, 11094489697, 14938359954, 14049323393, 9754356097
]

private def localKeys624 : List Nat := [4434152342055, 4434152342071, 4434152866343, 4709030248999]

private def localRows624 : List SemanticReceipt := [(ofCompact SevenBitmap.row492 SevenBitmap.bank492 SevenBitmap.checked492), (ofCompact SevenBitmap.row494 SevenBitmap.bank494 SevenBitmap.checked494), (ofCompact SevenBitmap.row548 SevenBitmap.bank548 SevenBitmap.checked548), (ofCompact SevenBitmap.row492 SevenBitmap.bank492 SevenBitmap.checked492)]

private theorem alignedRows624 :
    localRows624.map SemanticReceipt.core = localKeys624.map (fun c => c % 2^36) := by rfl

private def localPlan624 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[43]'(by decide), batch1[25]'(by decide), batch1[36]'(by decide), batch1[39]'(by decide),
  batch1[47]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch1[55]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide),
  batch2[10]'(by decide), batch2[22]'(by decide), batch2[27]'(by decide), batch6[32]'(by decide), batch7[6]'(by decide), batch7[43]'(by decide),
  batch7[56]'(by decide), batch10[5]'(by decide), batch10[8]'(by decide), batch10[11]'(by decide), batch10[12]'(by decide), batch10[27]'(by decide),
  batch10[46]'(by decide), batch11[4]'(by decide), batch13[39]'(by decide), batch13[59]'(by decide), batch14[30]'(by decide), batch15[21]'(by decide),
  batch15[26]'(by decide), batch15[50]'(by decide), batch17[12]'(by decide), batch17[13]'(by decide), batch17[31]'(by decide), batch18[21]'(by decide),
  batch18[27]'(by decide), batch19[2]'(by decide), batch20[51]'(by decide), batch21[6]'(by decide), batch25[40]'(by decide), batch25[41]'(by decide),
  batch28[51]'(by decide), batch29[4]'(by decide), batch29[25]'(by decide), batch29[28]'(by decide), batch29[37]'(by decide), batch29[56]'(by decide),
  batch31[60]'(by decide), batch32[55]'(by decide), batch32[62]'(by decide), batch32[63]'(by decide), batch33[32]'(by decide), batch33[44]'(by decide),
  batch33[45]'(by decide), batch33[50]'(by decide), batch34[24]'(by decide), batch34[58]'(by decide), batch34[59]'(by decide), batch36[24]'(by decide),
  batch37[60]'(by decide), batch39[13]'(by decide), batch39[14]'(by decide), batch40[47]'(by decide), batch42[17]'(by decide), batch43[24]'(by decide),
  batch43[37]'(by decide), batch47[51]'(by decide), batch50[49]'(by decide), batch51[39]'(by decide), batch51[42]'(by decide), batch51[43]'(by decide),
  batch51[57]'(by decide), batch51[62]'(by decide), batch52[38]'(by decide), batch52[40]'(by decide), batch53[49]'(by decide), batch53[51]'(by decide),
  batch53[55]'(by decide), batch55[37]'(by decide), batch56[52]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys624.contains
  exactCore := true

private def localIndex624 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4437910372887, 3, [5, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩,
  ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩,
  ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433632576055, 3, [5, 7, 8, 9], 28⟩, ⟨4433648894519, 3, [3, 7, 8, 9], 27⟩, ⟨4433665671703, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433095189031, 3, [0, 4, 8, 9], 24⟩, ⟨4434169053719, 3, [4, 5, 8, 9], 23⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4434169446951, 3, [5, 7, 8, 9], 31⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩,
  ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4438447637031, 3, [3, 5, 7, 9], 27⟩, ⟨4442205274679, 3, [3, 4, 7, 9], 29⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩,
  ⟨4441685115431, 3, [4, 7, 8, 9], 31⟩, ⟨4445426565655, 3, [5, 7, 8], 26⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4455090242071, 3, [2, 5, 7, 8], 39⟩, ⟨4707956834855, 3, [3, 5, 7, 9], 21⟩,
  ⟨4716546245159, 2, [0, 3, 7, 8, 9], 19⟩, ⟨22026338320935, 3, [3, 4, 7, 9], 19⟩, ⟨4433615610423, 3, [4, 5, 7, 8], 33⟩, ⟨4433615872567, 3, [4, 5, 7, 8], 33⟩, ⟨4433648902679, 2, [3, 4, 6, 8], 28⟩, ⟨4433648902695, 3, [3, 4, 7, 8], 33⟩,
  ⟨4434152284727, 3, [4, 7, 8, 9], 31⟩, ⟨4434152219175, 3, [4, 7, 8, 9], 21⟩, ⟨4434152473127, 3, [5, 7, 8, 9], 25⟩, ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩, ⟨4434152800823, 3, [5, 7, 8, 9], 21⟩, ⟨4434153062951, 3, [3, 4, 5, 7], 31⟩,
  ⟨4434168988199, 3, [4, 5, 8, 9], 23⟩, ⟨4433112351271, 3, [3, 5, 6, 7], 31⟩, ⟨4434186355223, 3, [3, 5, 7, 8], 35⟩, ⟨4434186355239, 3, [3, 5, 6, 7], 29⟩, ⟨4433128866343, 3, [3, 6, 7, 8], 31⟩, ⟨4433145651751, 2, [3, 4, 6, 7, 8], 27⟩,
  ⟨4434219319847, 3, [3, 6, 7, 8], 27⟩, ⟨4433146167847, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4435226026535, 3, [0, 4, 7], 32⟩, ⟨4436299694631, 3, [5, 7, 8], 32⟩, ⟨4437373436455, 3, [5, 7, 8, 9], 31⟩,
  ⟨4442205536807, 3, [0, 7, 8], 30⟩, ⟨4441668477479, 3, [3, 4, 7, 9], 29⟩, ⟨4442742145575, 3, [3, 4, 7, 9], 19⟩, ⟨4450795217463, 3, [4, 5, 7, 8], 33⟩, ⟨4451332153895, 3, [1, 3, 4, 7], 25⟩, ⟨4454553764391, 3, [0, 3, 5, 7], 35⟩,
  ⟨4459385143863, 3, [0, 7, 8], 30⟩, ⟨4434152481319, 3, [4, 5, 7, 8], 47⟩, ⟨4434236162599, 3, [3, 6, 7, 8], 31⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4436836573735, 3, [5, 7, 8], 26⟩, ⟨4437927092743, 2, [4, 5, 7, 8], 26⟩,
  ⟨4437373698599, 3, [1, 5, 7, 8], 43⟩, ⟨4437406990887, 3, [3, 5, 7, 8], 33⟩, ⟨4446500241943, 3, [0, 3, 7], 28⟩, ⟨4445963436583, 3, [0, 3, 7], 28⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩,
  ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩, ⟨4708493246999, 3, [0, 7, 8, 9], 23⟩, ⟨4442205733399, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound624 : checkSeedIndex localPlan624 localIndex624 = true :=
  index_of_summary_map localPlan624 (by decide +kernel)

private def localTags624 : Array Nat :=
  #[
  3160818821779622307883271846162057882137266168646664196, 104790422994020389308991269633080596400031678364236644386, 104881762552969504650718664698517269992500005931177542727, 399795851148066519812232426763573596716078820003991654413,
  397880250728977577292015967379191857133624623379486871588, 3448164750085092646959359831787452055970542865947955254, 3256601254607680139049144347960902008805589411531591703, 3448164658741248480477173136889351930145144980045299748,
  3065036388862362857053071361728936604846448634552127536, 395862823091478117698217684382906456499217034958969372705, 3448164658741247440262803353719671938036668443604223046, 3160818821779622307883598508871461977539743741238579227,
  395389847637953412459920696890668451792717431767742808098, 3256601254607680139049144342970379948143744509330198603, 1730112576571165370597313211429102772894067503475195940, 399604261436882572246804815298745471889755669271047307283,
  2400570607403794329562342252519423357145435132464730120, 394138749531264364715212634530022712921725766567108476954, 1724076483998945524352649610411209421042847742599106568, 3735513418747962489246745536482261419576510792636825619,
  393186875068675162530822310701614069750771833955548725288, 392324849157681805507717809148507368574485563672618209280, 392324868157203090809455418579184650924107748715106603042, 2969248110029148839563730917754662598244712073425719303,
  392899530691654131749490339128022641898752658554979680288, 2394559450366612227466705580752239279273078113427390497, 392324858018995811749842513431854598868493158343214301210, 397113919736512219718771432198644883398495982709469610358,
  3166875375352440243243568859576429206922834967690608665, 1819864764619008473304504877113005411864319008469942306, 3262631500994933471050973169710461947128206049207189528, 3065036388862362878403793350214638721043749278945378340,
  398933823958306600497999120172276960276555538623291850785, 76260003917409455050777
]

private theorem localCoverage624 :
    indexedCliqueCoverage localPlan624 localIndex624 4434152342023 35184088932919 localTags624 = true := by decide +kernel

theorem localCovered624 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152342023 x) (upper : packedSubset x 35184088932919)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan624 localIndex624 localIndexSound624
    localCoverage624 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows624 kept (equal rfl ▸ correct) noClique absent

private def localKeys625 : List Nat := [4434152342031, 4434152342063, 4434152866319]

private def localRows625 : List SemanticReceipt := [(ofCompact SevenBitmap.row491 SevenBitmap.bank491 SevenBitmap.checked491), (ofCompact SevenBitmap.row493 SevenBitmap.bank493 SevenBitmap.checked493), (ofCompact SevenBitmap.row547 SevenBitmap.bank547 SevenBitmap.checked547)]

private theorem alignedRows625 :
    localRows625.map SemanticReceipt.core = localKeys625.map (fun c => c % 2^36) := by rfl

private def localPlan625 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[18]'(by decide), batch0[25]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[24]'(by decide),
  batch1[33]'(by decide), batch1[51]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide),
  batch2[17]'(by decide), batch2[33]'(by decide), batch4[8]'(by decide), batch4[25]'(by decide), batch4[30]'(by decide), batch6[38]'(by decide),
  batch7[15]'(by decide), batch7[21]'(by decide), batch7[42]'(by decide), batch10[4]'(by decide), batch10[7]'(by decide), batch10[10]'(by decide),
  batch12[56]'(by decide), batch14[41]'(by decide), batch15[48]'(by decide), batch16[27]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide),
  batch17[29]'(by decide), batch17[41]'(by decide), batch17[52]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch18[0]'(by decide),
  batch18[1]'(by decide), batch18[14]'(by decide), batch20[41]'(by decide), batch24[56]'(by decide), batch25[41]'(by decide), batch25[49]'(by decide),
  batch29[54]'(by decide), batch36[53]'(by decide), batch37[60]'(by decide), batch37[62]'(by decide), batch42[17]'(by decide), batch51[43]'(by decide),
  batch51[46]'(by decide), batch52[40]'(by decide), batch52[51]'(by decide), batch53[53]'(by decide), batch55[38]'(by decide), batch56[53]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys625.contains
  exactCore := true

private def localIndex625 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615348239, 3, [4, 7, 8, 9], 21⟩, ⟨4433615602191, 3, [5, 7, 8, 9], 23⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437910307343, 3, [5, 7, 8, 9], 31⟩,
  ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4502334816783, 3, [5, 7, 8, 9], 15⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩,
  ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩, ⟨4433615610383, 3, [4, 5, 7, 8], 45⟩, ⟨4433615864367, 3, [5, 7, 8, 9], 21⟩, ⟨4433615872527, 3, [4, 5, 7, 8], 49⟩, ⟨4433632641551, 3, [5, 7, 8, 9], 36⟩,
  ⟨4433649156623, 3, [3, 5, 7, 8], 51⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433665671695, 3, [3, 6, 7, 8], 43⟩, ⟨4433632059919, 3, [1, 4, 8, 9], 24⟩, ⟨4434169053711, 3, [4, 5, 8, 9], 23⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩,
  ⟨4437910569487, 3, [3, 5, 7], 31⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4445426500111, 3, [5, 7, 8], 26⟩, ⟨4450795471375, 3, [1, 5, 7, 8], 35⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4455090176527, 3, [3, 5, 7], 27⟩, ⟨4459385143823, 3, [3, 4, 7], 30⟩, ⟨4502334759439, 3, [3, 4, 7, 8], 23⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩,
  ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨4433615348271, 3, [4, 7, 8, 9], 31⟩, ⟨4433632379407, 3, [4, 5, 8], 33⟩, ⟨4433648902695, 3, [3, 4, 7, 8], 33⟩, ⟨4433648968207, 2, [1, 3, 4, 6, 8], 28⟩,
  ⟨4434153062927, 3, [3, 4, 5, 7], 33⟩, ⟨4437943927311, 3, [3, 5, 7, 8], 33⟩, ⟨4442205536807, 3, [0, 7, 8], 30⟩, ⟨4442205536783, 3, [5, 7, 8], 32⟩, ⟨4451332153895, 3, [1, 3, 4, 7], 25⟩, ⟨4437927092743, 2, [4, 5, 7, 8], 26⟩,
  ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4445963436583, 3, [0, 3, 7], 28⟩, ⟨4450795217423, 3, [4, 5, 7, 8], 47⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708493705743, 3, [5, 7, 8, 9], 25⟩, ⟨4442205733391, 3, [1, 5, 7], 30⟩
]

private theorem localIndexSound625 : checkSeedIndex localPlan625 localIndex625 = true :=
  index_of_summary_map localPlan625 (by decide +kernel)

private def localTags625 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 105743804447686085226906763779055956116289145438166384676, 392989389567827362670318572254838759701046807805320433676, 395772968509134967433503415501805815377757325388713758733,
  2969248200882380014429545317037725252491151646316892191, 395102542722637613998484091857699757522914587976986066976, 106035553698204052442804223791776512855879213113516757035, 395006763212902035511334881039964041773786036735427350556,
  3448164658739854662753715032651046164477679999125819418, 393469843639723697874796292988599742024301032333430358053, 395198322232506996956823838010984468888856884226676101171, 393947187588654735130481943532839425972757233367630745625,
  392612193624820153777267720133967285041761040685820809249, 3549883711263351091128484073718099159432604040645775379, 1819864854089600251503564703480887596333964601080483841, 395389849098964433736748692974176194327024939836143894552,
  2490341883707580392437211321022638665958797116902084658, 395772968509134967452974288976904873169165268805151096863, 2394559359065967566777466026819929561926156273230745628, 4118641688536249953008549040915959535464155373025296410,
  3257099717476030756908682901377184378198611909376147500, 392708006748647369165420068178683894809135796857673744420, 3448164749995889666056199105192077802680808997010411523, 3256601254607680139049144347896827944233389818475188226,
  3448164658741247119347703551659597734301487108009099300, 3065036388862362857053068826349154973981196397899681797, 3166794909625211665689011962755020145909494236183658529, 2969248110029149179731865564836559977800123823836889122,
  392797815933005318508090193714863825217167079998568333344, 3065036388862362857052744228586676827644499357664677896, 396060329051676280914464790960155709210052140332346376225, 395958587986041214257077274005974206775105296812039344170,
  2400569144787101703653212936602110975254067957298237448, 392893596904310828656667010045165557885065786490349355034, 92075606687103570225357964300261080813333555122184
]

private theorem localCoverage625 :
    indexedCliqueCoverage localPlan625 localIndex625 4434152342031 35184088932927 localTags625 = true := by decide +kernel

theorem localCovered625 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152342031 x) (upper : packedSubset x 35184088932927)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan625 localIndex625 localIndexSound625
    localCoverage625 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows625 kept (equal rfl ▸ correct) noClique absent

private def localKeys626 : List Nat := [4434152342311]

private def localRows626 : List SemanticReceipt := [(ofCompact SevenBitmap.row496 SevenBitmap.bank496 SevenBitmap.checked496)]

private theorem alignedRows626 :
    localRows626.map SemanticReceipt.core = localKeys626.map (fun c => c % 2^36) := by rfl

private def localPlan626 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[33]'(by decide), batch1[48]'(by decide),
  batch1[53]'(by decide), batch2[22]'(by decide), batch3[31]'(by decide), batch7[6]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide),
  batch8[49]'(by decide), batch8[50]'(by decide), batch9[1]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide),
  batch10[1]'(by decide), batch10[2]'(by decide), batch10[16]'(by decide), batch10[27]'(by decide), batch11[4]'(by decide), batch11[6]'(by decide),
  batch12[41]'(by decide), batch12[50]'(by decide), batch13[59]'(by decide), batch14[30]'(by decide), batch15[21]'(by decide), batch16[52]'(by decide),
  batch17[2]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide), batch17[55]'(by decide), batch17[57]'(by decide), batch18[27]'(by decide),
  batch18[54]'(by decide), batch28[29]'(by decide), batch29[42]'(by decide), batch29[43]'(by decide), batch29[44]'(by decide), batch31[63]'(by decide),
  batch33[50]'(by decide), batch34[24]'(by decide), batch34[59]'(by decide), batch36[24]'(by decide), batch39[14]'(by decide), batch43[24]'(by decide),
  batch47[46]'(by decide), batch49[6]'(by decide), batch49[25]'(by decide), batch49[62]'(by decide), batch50[19]'(by decide), batch51[62]'(by decide),
  batch52[40]'(by decide), batch53[29]'(by decide), batch53[49]'(by decide), batch53[50]'(by decide), batch53[54]'(by decide), batch55[52]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys626.contains
  exactCore := true

private def localIndex626 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433615348495, 3, [3, 4, 7, 8], 33⟩, ⟨4433648894519, 3, [3, 7, 8, 9], 27⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276759, 3, [3, 7, 8, 9], 23⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4434185700119, 3, [3, 5, 8, 9], 31⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762823959, 3, [1, 5, 7], 28⟩,
  ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4438447637031, 3, [3, 5, 7, 9], 27⟩, ⟨4442205274679, 3, [3, 4, 7, 9], 29⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4716546245159, 2, [0, 3, 7, 8, 9], 19⟩,
  ⟨22025264448295, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4434152276751, 3, [3, 7, 8, 9], 25⟩, ⟨4433079059215, 3, [3, 5, 7, 8], 31⟩, ⟨4434152801047, 3, [3, 5, 7, 8], 35⟩, ⟨4434152801063, 3, [3, 5, 7, 9], 19⟩, ⟨4433095705383, 3, [3, 4, 5, 8], 31⟩,
  ⟨4433146167847, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4436299694631, 3, [5, 7, 8], 32⟩, ⟨4437373436455, 3, [5, 7, 8, 9], 31⟩, ⟨4442742145575, 3, [3, 4, 7, 9], 19⟩, ⟨4454553764391, 3, [0, 3, 5, 7], 35⟩,
  ⟨4434152219431, 3, [3, 4, 7, 8], 43⟩, ⟨4434152735503, 3, [3, 5, 7, 8], 35⟩, ⟨4434168988455, 3, [3, 4, 5, 8], 39⟩, ⟨4434186289703, 3, [3, 5, 7, 8], 35⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4437406990887, 3, [3, 5, 7, 8], 33⟩,
  ⟨4445963436583, 3, [0, 3, 7], 28⟩, ⟨4454553371431, 3, [0, 3, 5, 7], 25⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4707956376359, 3, [0, 3, 5, 8], 24⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound626 : checkSeedIndex localPlan626 localIndex626 = true :=
  index_of_summary_map localPlan626 (by decide +kernel)

private def localTags626 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395767042120173999644570287693709562175240863763832897569, 3639730985919905680698869494858034085038783848163771462, 3448164658739971060461369405063293369399652702749196327,
  3448164658739854662753715037635523245556973847500427309, 397113956274476860004176379672420813316967082390905557013, 3831295851576018959288342646390428755272122105245270040, 394809216330391797634555419660923389707630076689366323240,
  1724076483108324144868495289222753214431500413581594630, 395294054974457789797461709581912401035154896698664812563, 3160818821779622329078552066985809685141085278850777122, 394527843741366453501673370576572051040361085014158606370,
  2969248110027757063383897408405769560610593533622161419, 395294054974747699485042932047762848546083177782864576544, 392803749720439216676636742547085470020411221345616400409, 393570020875568768789136552981797548354945522952862695458,
  3256601254607680139049144342970379946981235082668605444, 392516411191367677462529943229488321412860532235732058148, 392414692047790238728842199357019670133986048483786686490, 1819864762099021203313666312996105843040999422367174689,
  3262583271574704321034021582267879302551410413628096536, 3256601254607680139049467044202748911811630523694186532, 392516411191367677122102191758826395233093776530875678756, 2969248110027757063383897408405693855171789026638237714,
  395198274002930664291829330947082470187571756679546601504, 392803749720260810715048497561953184274230034419207573528, 393474238442763013064262331287772782533441451758522204194, 63
]

private theorem localCoverage626 :
    indexedCliqueCoverage localPlan626 localIndex626 4434152342279 35184088933183 localTags626 = true := by decide +kernel

theorem localCovered626 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152342279 x) (upper : packedSubset x 35184088933183)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan626 localIndex626 localIndexSound626
    localCoverage626 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows626 kept (equal rfl ▸ correct) noClique absent

private def localKeys627 : List Nat := []

private def localRows627 : List SemanticReceipt := []

private theorem alignedRows627 :
    localRows627.map SemanticReceipt.core = localKeys627.map (fun c => c % 2^36) := by rfl

private def localPlan627 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide),
  batch1[31]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch9[13]'(by decide), batch10[27]'(by decide),
  batch12[39]'(by decide), batch17[13]'(by decide), batch19[27]'(by decide), batch28[0]'(by decide), batch28[28]'(by decide), batch29[40]'(by decide),
  batch30[54]'(by decide), batch31[36]'(by decide), batch33[43]'(by decide), batch34[43]'(by decide), batch38[50]'(by decide), batch41[50]'(by decide),
  batch49[5]'(by decide), batch51[62]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys627.contains
  exactCore := true

private def localIndex627 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩,
  ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4433615340207, 3, [3, 7, 8, 9], 27⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276623, 3, [3, 7, 8, 9], 25⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434152211111, 3, [3, 7, 8, 9], 23⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4442742080167, 3, [3, 7, 8, 9], 31⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩,
  ⟨4434152735399, 3, [3, 5, 7, 8], 35⟩, ⟨4437406990887, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound627 : checkSeedIndex localPlan627 localIndex627 = true :=
  index_of_summary_map localPlan627 (by decide +kernel)

private def localTags627 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224977727496, 393186905667949977298915545669280966731219570106979844127, 393186889591431966637767397763532536258478754124196614167, 393282689653223498711786578504907139821864334550078984205,
  2490341791983227017628437837893517658773986683767820303, 393091101312619661950738380892159611338755029623761797151, 393091096928114749936896655444856980204233922013500805127, 392420650680595856799663611768209815766609354842519506951,
  3448164658739854662753715032651046163324459491512881152, 2496297502076880057238664913485648039632994279891669006, 393091096928114749958029626281089397154250980476692987935, 113998131247067041305068791238908656029179151388679
]

private theorem localCoverage627 :
    indexedCliqueCoverage localPlan627 localIndex627 4434152342151 35184088933311 localTags627 = true := by decide +kernel

theorem localCovered627 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152342151 x) (upper : packedSubset x 35184088933311)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan627 localIndex627 localIndexSound627
    localCoverage627 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows627 kept (equal rfl ▸ correct) noClique absent

private def localKeys628 : List Nat := [4434152342095]

private def localRows628 : List SemanticReceipt := [(ofCompact SevenBitmap.row495 SevenBitmap.bank495 SevenBitmap.checked495)]

private theorem alignedRows628 :
    localRows628.map SemanticReceipt.core = localKeys628.map (fun c => c % 2^36) := by rfl

private def localPlan628 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[24]'(by decide), batch1[33]'(by decide),
  batch1[48]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[17]'(by decide), batch2[33]'(by decide),
  batch2[55]'(by decide), batch3[2]'(by decide), batch3[4]'(by decide), batch3[30]'(by decide), batch3[56]'(by decide), batch4[2]'(by decide),
  batch5[60]'(by decide), batch6[8]'(by decide), batch6[61]'(by decide), batch7[21]'(by decide), batch7[56]'(by decide), batch7[57]'(by decide),
  batch8[48]'(by decide), batch8[62]'(by decide), batch9[1]'(by decide), batch9[10]'(by decide), batch10[0]'(by decide), batch10[14]'(by decide),
  batch10[53]'(by decide), batch12[4]'(by decide), batch12[41]'(by decide), batch12[50]'(by decide), batch13[39]'(by decide), batch14[16]'(by decide),
  batch14[41]'(by decide), batch15[12]'(by decide), batch15[48]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide), batch17[1]'(by decide),
  batch17[2]'(by decide), batch17[29]'(by decide), batch17[41]'(by decide), batch17[48]'(by decide), batch20[62]'(by decide), batch21[0]'(by decide),
  batch28[29]'(by decide), batch29[38]'(by decide), batch29[39]'(by decide), batch34[24]'(by decide), batch35[44]'(by decide), batch35[45]'(by decide),
  batch36[46]'(by decide), batch36[53]'(by decide), batch47[54]'(by decide), batch47[56]'(by decide), batch49[6]'(by decide), batch50[16]'(by decide),
  batch51[55]'(by decide), batch53[52]'(by decide), batch55[38]'(by decide), batch56[53]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys628.contains
  exactCore := true

private def localIndex628 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4437910307343, 3, [5, 7, 8, 9], 31⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩,
  ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨5533126967823, 3, [5, 8, 9], 23⟩, ⟨22025801384463, 3, [7, 8, 9], 23⟩,
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615340127, 3, [3, 7, 8, 9], 27⟩, ⟨4433615340151, 3, [3, 7, 8, 9], 27⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩,
  ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433649418767, 3, [3, 5, 7, 8], 35⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448983, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4434152276759, 3, [3, 7, 8, 9], 23⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩,
  ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩,
  ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668338279, 3, [3, 7, 8, 9], 31⟩, ⟨4445426500111, 3, [5, 7, 8], 26⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩,
  ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4455090176527, 3, [3, 5, 7], 27⟩, ⟨4459385143823, 3, [3, 4, 7], 30⟩, ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4433615864415, 3, [3, 5, 7, 8], 37⟩, ⟨4433615864439, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434152276751, 3, [3, 7, 8, 9], 25⟩, ⟨4434152800847, 3, [3, 5, 7, 9], 19⟩, ⟨4434152800855, 3, [3, 5, 7, 8], 35⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4437910307439, 3, [3, 5, 8], 27⟩, ⟨4437910307447, 3, [3, 5, 8], 27⟩,
  ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4437943927311, 3, [3, 5, 7, 8], 33⟩, ⟨4433079059055, 3, [3, 5, 7, 8], 37⟩, ⟨4434152735335, 3, [3, 5, 7, 8], 35⟩, ⟨4434152735503, 3, [3, 5, 7, 8], 35⟩, ⟨4433145643623, 3, [3, 6, 7, 8], 39⟩,
  ⟨4437373436519, 3, [3, 5, 7, 8], 41⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4708493705743, 3, [5, 7, 8, 9], 25⟩, ⟨4442205733391, 3, [1, 5, 7], 30⟩
]

private theorem localIndexSound628 : checkSeedIndex localPlan628 localIndex628 = true :=
  index_of_summary_map localPlan628 (by decide +kernel)

private def localTags628 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 392995348109846653184422968086947440581638462835565527071, 392995348109846653163113459236726405638499664484271657001, 394911014395148254799180698366455922871877442346661580841,
  3160818821779622307883271846162057882137266164351701016, 395198351463299350479205744509786633446806993565577904162, 3448164749482969804293366967731466506955403184177811478, 478910794140000130017246859663101731526469567725441038,
  3543948553069548463693038366298161444731910337900707853, 398167498661562027751563469986572839672301348604004991014, 3448164658741252564057689191212639255230965783185592329, 3448164658739854662753715037575076198255231715509080068,
  394144686241567739901553955714055348544617719059947786241, 3831295851576018959288342646390428755272122105245270040, 392702034961701200454354230873507140422705216754517938225, 1819864762099023585300617847950958748356742215096799277,
  3262599348115011622776249394681013339441985809173512216, 3256601254607680139049467044202749428323560816600481828, 392516411192036703221169338880254099706025535850873421860, 1245219856140357006088097010527708242383201102670073875,
  392995348109846653163113459236726405637337155207934705682, 3065036388863768244532449481944096278026212653114986537, 397497077235864921796590489817813411340406975520160481313, 2394559359065967566777140795222480042519660076500979743,
  395671245072130255955506012183471125327788876895843450906, 394234530502567089291424133600430184465659081073539616768, 397113919736467603255945034609576308316682993855285825536, 3256601254607680139049144342970379946981235082937503760,
  394432070078194956239008209108728124870126661177113968676, 393659844674743765599592572368629100061755185427099090970, 1245159934552322234039234615303944801499361373384478720, 396635058633940797812481652110959542422941112709569249298,
  3065036388863748848292148458025362919460164756761088042, 395389894406520106075082734344897075591668598091383177249, 2298771080231360411963255189316110991143076882536337411, 3448164750218894395839685234543610382324268617545941017,
  3448164658739854662753715037575076198253542848465997829, 394048905270263614021235578184816297281760348203439362049, 5625253940322246271261360525358
]

private theorem localCoverage628 :
    indexedCliqueCoverage localPlan628 localIndex628 4434152342087 35184088933375 localTags628 = true := by decide +kernel

theorem localCovered628 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152342087 x) (upper : packedSubset x 35184088933375)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan628 localIndex628 localIndexSound628
    localCoverage628 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows628 kept (equal rfl ▸ correct) noClique absent

private def localKeys629 : List Nat := []

private def localRows629 : List SemanticReceipt := []

private theorem alignedRows629 :
    localRows629.map SemanticReceipt.core = localKeys629.map (fun c => c % 2^36) := by rfl

private def localPlan629 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[53]'(by decide), batch3[22]'(by decide), batch3[23]'(by decide),
  batch3[47]'(by decide), batch3[61]'(by decide), batch4[6]'(by decide), batch5[61]'(by decide), batch6[2]'(by decide), batch7[9]'(by decide),
  batch7[56]'(by decide), batch7[59]'(by decide), batch8[50]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch9[25]'(by decide),
  batch9[26]'(by decide), batch10[2]'(by decide), batch10[27]'(by decide), batch10[44]'(by decide), batch10[46]'(by decide), batch11[4]'(by decide),
  batch11[13]'(by decide), batch11[17]'(by decide), batch12[46]'(by decide), batch12[53]'(by decide), batch14[34]'(by decide), batch16[18]'(by decide),
  batch17[13]'(by decide), batch17[51]'(by decide), batch19[46]'(by decide), batch20[48]'(by decide), batch20[58]'(by decide), batch28[0]'(by decide),
  batch28[43]'(by decide), batch28[44]'(by decide), batch28[45]'(by decide), batch28[46]'(by decide), batch28[53]'(by decide), batch28[59]'(by decide),
  batch29[1]'(by decide), batch29[2]'(by decide), batch29[3]'(by decide), batch29[5]'(by decide), batch29[25]'(by decide), batch29[51]'(by decide),
  batch31[36]'(by decide), batch31[40]'(by decide), batch31[61]'(by decide), batch32[37]'(by decide), batch32[50]'(by decide), batch32[55]'(by decide),
  batch33[43]'(by decide), batch33[45]'(by decide), batch34[24]'(by decide), batch34[43]'(by decide), batch34[59]'(by decide), batch36[51]'(by decide),
  batch37[32]'(by decide), batch37[51]'(by decide), batch37[60]'(by decide), batch38[50]'(by decide), batch40[44]'(by decide), batch40[61]'(by decide),
  batch41[50]'(by decide), batch46[42]'(by decide), batch47[40]'(by decide), batch47[41]'(by decide), batch47[46]'(by decide), batch47[47]'(by decide),
  batch47[48]'(by decide), batch47[57]'(by decide), batch49[26]'(by decide), batch50[19]'(by decide), batch51[56]'(by decide), batch52[22]'(by decide),
  batch53[19]'(by decide), batch53[49]'(by decide), batch53[50]'(by decide), batch56[27]'(by decide), batch56[29]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys629.contains
  exactCore := true

private def localIndex629 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615344159, 3, [4, 5, 8, 9], 24⟩, ⟨4433615344175, 3, [4, 5, 8, 9], 24⟩,
  ⟨4433615409815, 3, [3, 4, 5, 8, 9], 28⟩, ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4434185830951, 3, [3, 4, 5, 9], 27⟩, ⟨4434219385367, 3, [3, 6, 7, 8], 27⟩, ⟨4433145774631, 3, [4, 6, 7, 8], 33⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩,
  ⟨4435762889367, 2, [0, 3, 4, 5, 7], 25⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩, ⟨4436836569615, 3, [3, 5, 8], 27⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩, ⟨4450795213327, 3, [4, 5, 7, 8], 39⟩,
  ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433615344287, 3, [3, 4, 5, 8], 35⟩, ⟨4433615606327, 3, [4, 5, 7, 8], 33⟩, ⟨4433615737367, 3, [4, 5, 7, 8], 33⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩,
  ⟨4434152280719, 3, [3, 4, 5, 8], 35⟩, ⟨4434152280743, 3, [3, 7, 8, 9], 23⟩, ⟨4433078539023, 3, [3, 4, 5, 8], 35⟩, ⟨4434152280855, 3, [3, 4, 5, 8], 29⟩, ⟨4434152284823, 3, [3, 4, 7, 8], 43⟩, ⟨4434152288783, 3, [3, 4, 6, 7], 43⟩,
  ⟨4433078473231, 3, [3, 4, 8, 9], 27⟩, ⟨4434152346135, 3, [3, 7, 8, 9], 28⟩, ⟨4434152215079, 3, [3, 7, 8, 9], 21⟩, ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4434152473127, 3, [5, 7, 8, 9], 25⟩, ⟨4434152935975, 3, [3, 4, 5, 7], 43⟩,
  ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095447047, 3, [4, 6, 7, 8], 33⟩, ⟨4434185704215, 3, [3, 5, 6, 8], 39⟩, ⟨4434185835031, 3, [3, 6, 7, 8], 39⟩, ⟨4433112351271, 3, [3, 5, 6, 7], 31⟩,
  ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4434219319847, 3, [3, 6, 7, 8], 27⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4436299694631, 3, [5, 7, 8], 32⟩, ⟨4437406929447, 3, [1, 3, 5, 8], 39⟩,
  ⟨4442205278871, 3, [3, 4, 6, 7], 29⟩, ⟨4442205409815, 3, [3, 4, 7, 8], 33⟩, ⟨4442205536807, 3, [0, 7, 8], 30⟩, ⟨4442742080167, 3, [3, 7, 8, 9], 31⟩, ⟨4450795213367, 3, [4, 5, 7, 8], 33⟩, ⟨4450795278999, 2, [3, 4, 5, 7, 8], 23⟩,
  ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4433682580119, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4434152280759, 3, [3, 4, 5, 8], 33⟩, ⟨4434152280887, 3, [3, 4, 5, 8], 33⟩, ⟨4434152219431, 3, [3, 4, 7, 8], 43⟩, ⟨4434152223255, 3, [3, 4, 7, 8], 33⟩,
  ⟨4434152223271, 3, [3, 4, 7, 8], 43⟩, ⟨4434152739367, 3, [3, 5, 7, 8], 33⟩, ⟨4434168992263, 3, [3, 4, 6, 8], 43⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4437373440551, 3, [3, 5, 7, 8], 43⟩, ⟨4442742149671, 3, [3, 4, 7, 9], 23⟩,
  ⟨4451332084263, 3, [1, 3, 7, 8], 25⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4707956376359, 3, [0, 3, 5, 8], 24⟩, ⟨4433078539039, 3, [3, 4, 5, 8], 39⟩, ⟨4433078539055, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound629 : checkSeedIndex localPlan629 localIndex629 = true :=
  index_of_summary_map localPlan629 (by decide +kernel)

private def localTags629 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 3448164751088624479772497044924777782205512740881039391, 3160818821779622329322592549693640936000470638714359885, 397880227428623774280841839965101448541259222772034568226,
  3448164658739854662753715032651046163324477320194560056, 484996487738383661348848223275421429192431205328556078, 396437492842561804525314257451958678394986152787721715725, 395581424196739059888882284431930392688798163312422817792,
  3448164658739854662753715032651046163324459491512881223, 399221123027571271646261680348474130220189966256111095851, 3256601254607680139049144342970379946981235082668605444, 393091117481330339211445391925655097500052884687411609636,
  3448164658739854662753715032651046163324459491512881193, 396251876379580377965208012225372949501235115457645842437, 3448164658739854662753715032651046163324459491512877061, 396251876379580377965208012225372949501235115457645645828,
  2969248110027757063383897408405694610333386579583893567, 3262653423586408282134348474306222663871535766233481248, 3065036388863773689190513495277632107823109172283899940, 397975966015778295381559948242239110779907284458096689185,
  2394559359065967566777140795278090427312251897554407482, 389130748625683012894483723392204530301794435239972903, 1819864762097640316148803026286215821668527087244611622, 3262635885566745997943485045497249933922172942681702424,
  3256601254607680139049471164132482607057200282590969892, 397497100621050758202739765941697563650192144433247682596, 2969248110027757063383897408405693855178263079953174576, 397305553292678368301974446518495073819963949840236347424,
  484943781376650267651197877730833437199268734819241994, 2490341791983227017628437837943083635804101224978911264, 3448164750821015537390129012629211563083369248001622047, 3448164658739854662753715037637941337010068560806088767,
  396922410408676546266078401329628163542050341095022465044, 393570054398471273603065354001925258846497068880470478921, 400077124537983216225917584398218712663287939179869704243, 78
]

private theorem localCoverage629 :
    indexedCliqueCoverage localPlan629 localIndex629 4434152346119 35184088937407 localTags629 = true := by decide +kernel

theorem localCovered629 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152346119 x) (upper : packedSubset x 35184088937407)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan629 localIndex629 localIndexSound629
    localCoverage629 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows629 kept (equal rfl ▸ correct) noClique absent

private def localKeys630 : List Nat := []

private def localRows630 : List SemanticReceipt := []

private theorem alignedRows630 :
    localRows630.map SemanticReceipt.core = localKeys630.map (fun c => c % 2^36) := by rfl

private def localPlan630 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch8[48]'(by decide), batch8[62]'(by decide), batch9[10]'(by decide), batch10[0]'(by decide), batch10[14]'(by decide),
  batch12[4]'(by decide), batch15[12]'(by decide), batch17[1]'(by decide), batch19[43]'(by decide), batch28[42]'(by decide), batch28[43]'(by decide),
  batch28[45]'(by decide), batch33[43]'(by decide), batch34[24]'(by decide), batch36[46]'(by decide), batch47[39]'(by decide), batch47[45]'(by decide),
  batch47[56]'(by decide), batch50[16]'(by decide), batch51[55]'(by decide), batch54[56]'(by decide), batch56[26]'(by decide), batch56[27]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys630.contains
  exactCore := true

private def localIndex630 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩,
  ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4441668338279, 3, [3, 7, 8, 9], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4433615344223, 3, [3, 4, 5, 8], 35⟩, ⟨4434152280663, 3, [3, 4, 5, 8], 35⟩, ⟨4434152280719, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433078539023, 3, [3, 4, 5, 8], 35⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4433179197991, 3, [3, 6, 7, 8], 31⟩, ⟨4437406925415, 3, [0, 3, 5, 8], 39⟩, ⟨4433078538863, 3, [3, 4, 5, 8], 39⟩, ⟨4434152215119, 3, [3, 4, 5, 8], 35⟩,
  ⟨4434152735335, 3, [3, 5, 7, 8], 35⟩, ⟨4433145643623, 3, [3, 6, 7, 8], 39⟩, ⟨4437373436519, 3, [3, 5, 7, 8], 41⟩, ⟨4434152211047, 3, [3, 7, 8, 9], 25⟩, ⟨4433078538871, 3, [3, 4, 5, 8], 39⟩, ⟨4433078539039, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound630 : checkSeedIndex localPlan630 localIndex630 = true :=
  index_of_summary_map localPlan630 (by decide +kernel)

private def localTags630 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 392324855003688354852467317245285599215267904658134269983, 392324852080685080169523318338651491044994813893220241416, 392612214084750335131087246340500374349803856195831861256,
  1245219856140357006088097015435947070019140853906935809, 392324875464711277463970009597608814504371878218249207826, 3065036388863754633107962053775791800572213704364527624, 393761571125294172401379197752981285237916286692911874081,
  393468237424915755322920864458662591036641370791364923398, 1819864762097640316148803026286215821672467672494051344, 3262551118404873125460766627336929820695368905784885272, 3256601254607680139049467915716163272385019170106310692,
  393570006260017173852184675538826617841640383720408285220, 7189582634130720928152604542749938476410463237874782212, 71
]

private theorem localCoverage630 :
    indexedCliqueCoverage localPlan630 localIndex630 4434152346183 35184088937471 localTags630 = true := by decide +kernel

theorem localCovered630 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152346183 x) (upper : packedSubset x 35184088937471)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan630 localIndex630 localIndexSound630
    localCoverage630 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows630 kept (equal rfl ▸ correct) noClique absent

private def localKeys631 : List Nat := []

private def localRows631 : List SemanticReceipt := []

private theorem alignedRows631 :
    localRows631.map SemanticReceipt.core = localKeys631.map (fun c => c % 2^36) := by rfl

private def localPlan631 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group8_sharedEarTable
  accepted := localKeys631.contains
  exactCore := true

private def localIndex631 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound631 : checkSeedIndex localPlan631 localIndex631 = true :=
  index_of_summary_map localPlan631 (by decide +kernel)

private def localTags631 : Array Nat :=
  #[
  644248043532
]

private theorem localCoverage631 :
    indexedCliqueCoverage localPlan631 localIndex631 4434152344071 35184088939519 localTags631 = true := by decide +kernel

theorem localCovered631 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152344071 x) (upper : packedSubset x 35184088939519)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan631 localIndex631 localIndexSound631
    localCoverage631 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows631 kept (equal rfl ▸ correct) noClique absent

private def localKeys632 : List Nat := []

private def localRows632 : List SemanticReceipt := []

private theorem alignedRows632 :
    localRows632.map SemanticReceipt.core = localKeys632.map (fun c => c % 2^36) := by rfl

private def localPlan632 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[25]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide),
  batch0[52]'(by decide), batch0[60]'(by decide), batch1[4]'(by decide), batch1[10]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch3[7]'(by decide), batch3[8]'(by decide),
  batch3[9]'(by decide), batch3[30]'(by decide), batch3[33]'(by decide), batch3[34]'(by decide), batch4[2]'(by decide), batch4[4]'(by decide),
  batch4[14]'(by decide), batch4[28]'(by decide), batch6[8]'(by decide), batch6[12]'(by decide), batch7[7]'(by decide), batch7[15]'(by decide),
  batch7[56]'(by decide), batch9[2]'(by decide), batch9[9]'(by decide), batch9[11]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide),
  batch11[4]'(by decide), batch12[39]'(by decide), batch12[41]'(by decide), batch12[43]'(by decide), batch16[15]'(by decide), batch16[16]'(by decide),
  batch17[48]'(by decide), batch17[50]'(by decide), batch17[55]'(by decide), batch17[57]'(by decide), batch18[1]'(by decide), batch18[14]'(by decide),
  batch19[29]'(by decide), batch19[30]'(by decide), batch19[31]'(by decide), batch19[33]'(by decide), batch19[35]'(by decide), batch20[38]'(by decide),
  batch20[46]'(by decide), batch25[34]'(by decide), batch28[0]'(by decide), batch28[29]'(by decide), batch28[33]'(by decide), batch28[56]'(by decide),
  batch29[0]'(by decide), batch32[33]'(by decide), batch32[46]'(by decide), batch33[43]'(by decide), batch34[44]'(by decide), batch35[48]'(by decide),
  batch37[27]'(by decide), batch37[28]'(by decide), batch37[62]'(by decide), batch42[12]'(by decide), batch47[34]'(by decide), batch47[35]'(by decide),
  batch47[36]'(by decide), batch47[43]'(by decide), batch47[44]'(by decide), batch50[20]'(by decide), batch55[45]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys632.contains
  exactCore := true

private def localIndex632 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433615602191, 3, [5, 7, 8, 9], 23⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩,
  ⟨4433648894479, 3, [3, 7, 8, 9], 33⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4442205274639, 3, [3, 4, 7, 9], 29⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615341103, 3, [3, 7, 8, 9], 36⟩, ⟨4433615341111, 3, [3, 7, 8, 9], 39⟩,
  ⟨4433615341135, 3, [3, 7, 8, 9], 21⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615349271, 3, [3, 4, 6, 7], 35⟩, ⟨4433615602255, 3, [3, 4, 5, 7], 33⟩, ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩,
  ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩, ⟨4433632117327, 3, [3, 4, 5, 8], 39⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433648895511, 3, [3, 6, 7, 8], 39⟩, ⟨4433649156623, 3, [3, 5, 7, 8], 51⟩,
  ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4434152277519, 3, [3, 7, 8, 9], 21⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩,
  ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4437910307471, 3, [3, 5, 7, 8], 41⟩, ⟨4437910307599, 3, [3, 5, 7, 8], 41⟩, ⟨4437910308367, 3, [3, 5, 7, 8], 43⟩, ⟨4450795210255, 3, [1, 3, 7, 8], 31⟩, ⟨4450795210263, 3, [3, 4, 7, 8], 29⟩,
  ⟨4502334816847, 3, [3, 5, 7, 8], 33⟩, ⟨4502334817807, 3, [3, 7, 8, 9], 23⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩,
  ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341199, 3, [3, 7, 8, 9], 25⟩, ⟨4433615472215, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433615603239, 3, [3, 4, 7, 8], 41⟩, ⟨4433648895535, 3, [3, 6, 7, 8], 39⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152276751, 3, [3, 7, 8, 9], 25⟩, ⟨4434152277783, 3, [3, 4, 5, 8], 29⟩, ⟨4433078543911, 3, [3, 4, 6, 7], 35⟩,
  ⟨4433078470183, 3, [3, 4, 8, 9], 27⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433112090151, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩, ⟨4436836566567, 3, [3, 5, 8], 27⟩,
  ⟨4442205275671, 3, [3, 4, 6, 7], 33⟩, ⟨4442205275687, 3, [3, 4, 7, 8], 41⟩, ⟨4442205536783, 3, [5, 7, 8], 32⟩, ⟨4450258404903, 3, [3, 4, 7, 8], 29⟩, ⟨4433078535967, 3, [3, 4, 5, 8], 39⟩, ⟨4433078535983, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433078535991, 3, [3, 4, 5, 8], 33⟩, ⟨4434152212071, 3, [3, 4, 5, 8], 35⟩, ⟨4434152212263, 3, [3, 4, 5, 8], 29⟩, ⟨4433145579047, 3, [3, 4, 6, 8], 31⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound632 : checkSeedIndex localPlan632 localIndex632 = true :=
  index_of_summary_map localPlan632 (by decide +kernel)

private def localTags632 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 398454922026283456619094751799447913111344135016883879962, 2298771080231360412170941359282996487838090521380524107, 398550704458509369149015203416439360347395006953372123161,
  1819864762097626364566892841359114692589847274218983460, 3549904263518623351820796009178118504658797675104763928, 2496301886671004218536797689452672055571455572599312427, 396539216279567911882216010351781217568958706103374315551,
  3065036388862362857052744228593930825284889154874183720, 392995324817232615824923495433240499452328866626880536609, 3065036388862362857052744223633632371291581948213530653, 394911011471676650196387847598531724403620842707706052641,
  1724076484021246247956089747844673510712963601821732889, 1724076483108327888062799990742954426476987871944769555, 399215114702884830210074837028795565277380043432187658259, 3065036388862362857052744223633632370134420636575272983,
  395964580234344817799790783689463076169287462178579939361, 3262597887438495398853992749402196395129414325633486857, 399125323057080362794888519414891628632667219365797953572, 1819864762097640316148803026286216504182559206239764485,
  4310151108787598520571677777141814764151237555896516632, 3160818821779622307883271846162057882137265992552939598, 393091146709980440307806000048442055680738750992411263010, 3448164749616778699108590007053892391804415499237462023,
  484965795178149099556159338129488203183126237542158341, 478910795054350057978751119047926807824402895973777453, 3543948553069548463693038366298161444731910337900707853, 396060361205582033617842588509235363283093651883300093990,
  3262597887393893908456931503119124958584117602621526025, 397018140226642820086553844897459693078727515009087569956, 389183363530639689850538500761248177784329959790936069, 3448164658739854662753715032651046163324459491512877061,
  2496301886671003878254430451601558535139497766654971961, 396347654336959675774921216814931103892477688526013464607, 7381191253315103610312750175454107417964129361192161320, 304945627144
]

private theorem localCoverage632 :
    indexedCliqueCoverage localPlan632 localIndex632 4434152343047 35184088934399 localTags632 = true := by decide +kernel

theorem localCovered632 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152343047 x) (upper : packedSubset x 35184088934399)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan632 localIndex632 localIndexSound632
    localCoverage632 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows632 kept (equal rfl ▸ correct) noClique absent

private def localKeys633 : List Nat := []

private def localRows633 : List SemanticReceipt := []

private theorem alignedRows633 :
    localRows633.map SemanticReceipt.core = localKeys633.map (fun c => c % 2^36) := by rfl

private def localPlan633 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[60]'(by decide), batch1[10]'(by decide), batch1[53]'(by decide), batch3[6]'(by decide), batch3[7]'(by decide),
  batch3[8]'(by decide), batch3[27]'(by decide), batch3[30]'(by decide), batch3[33]'(by decide), batch3[34]'(by decide), batch3[45]'(by decide),
  batch3[61]'(by decide), batch4[4]'(by decide), batch4[6]'(by decide), batch4[14]'(by decide), batch4[28]'(by decide), batch5[61]'(by decide),
  batch6[2]'(by decide), batch6[12]'(by decide), batch7[7]'(by decide), batch7[9]'(by decide), batch7[56]'(by decide), batch7[59]'(by decide),
  batch8[50]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide), batch10[55]'(by decide), batch11[4]'(by decide), batch11[17]'(by decide),
  batch12[43]'(by decide), batch12[53]'(by decide), batch14[34]'(by decide), batch16[15]'(by decide), batch16[16]'(by decide), batch17[51]'(by decide),
  batch19[29]'(by decide), batch19[30]'(by decide), batch19[31]'(by decide), batch19[32]'(by decide), batch19[33]'(by decide), batch19[34]'(by decide),
  batch19[50]'(by decide), batch19[51]'(by decide), batch20[38]'(by decide), batch20[39]'(by decide), batch20[43]'(by decide), batch20[46]'(by decide),
  batch27[7]'(by decide), batch28[0]'(by decide), batch28[33]'(by decide), batch28[45]'(by decide), batch28[53]'(by decide), batch28[56]'(by decide),
  batch29[0]'(by decide), batch32[33]'(by decide), batch32[46]'(by decide), batch33[43]'(by decide), batch34[43]'(by decide), batch34[44]'(by decide),
  batch35[48]'(by decide), batch35[51]'(by decide), batch37[27]'(by decide), batch37[28]'(by decide), batch42[12]'(by decide), batch47[34]'(by decide),
  batch47[35]'(by decide), batch47[36]'(by decide), batch47[43]'(by decide), batch47[44]'(by decide), batch48[29]'(by decide), batch50[19]'(by decide),
  batch50[20]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys633.contains
  exactCore := true

private def localIndex633 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433682448911, 3, [3, 6, 7, 8], 39⟩, ⟨4435762823695, 3, [5, 7, 8], 32⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615341087, 3, [3, 7, 8, 9], 39⟩, ⟨4433615341103, 3, [3, 7, 8, 9], 36⟩,
  ⟨4433615341111, 3, [3, 7, 8, 9], 39⟩, ⟨4433615345167, 3, [3, 7, 8, 9], 32⟩, ⟨4433615348303, 3, [3, 4, 7, 8], 43⟩, ⟨4433615349263, 3, [3, 4, 7, 8], 39⟩, ⟨4433615349271, 3, [3, 4, 6, 7], 35⟩, ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615540887, 2, [3, 4, 5, 7, 8], 30⟩, ⟨4433615603223, 3, [3, 4, 7, 8], 41⟩, ⟨4433615606287, 3, [4, 5, 7, 8], 41⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433615865359, 3, [3, 5, 7, 8], 33⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433632055959, 3, [3, 5, 6, 8], 35⟩, ⟨4433632118279, 3, [3, 4, 6, 8], 39⟩, ⟨4433648895511, 3, [3, 6, 7, 8], 39⟩, ⟨4433648898575, 3, [3, 6, 7, 8], 39⟩, ⟨4433682448951, 3, [3, 6, 7, 8], 39⟩, ⟨4433682449175, 3, [3, 6, 7, 8], 31⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762823735, 3, [5, 7, 8], 37⟩, ⟨4435762954775, 3, [5, 7, 8], 32⟩,
  ⟨4437910308367, 3, [3, 5, 7, 8], 43⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4442205278735, 3, [3, 4, 7, 8], 41⟩, ⟨4450795210255, 3, [1, 3, 7, 8], 31⟩, ⟨4450795210263, 3, [3, 4, 7, 8], 29⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩,
  ⟨4433615341151, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341167, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341175, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341215, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341231, 3, [3, 4, 5, 8], 39⟩, ⟨4433615341239, 3, [3, 4, 5, 8], 33⟩,
  ⟨4433615345231, 3, [3, 4, 5, 8], 35⟩, ⟨4433615345295, 3, [3, 4, 5, 8], 35⟩, ⟨4433615472215, 3, [3, 4, 5, 8], 35⟩, ⟨4433615472279, 3, [3, 4, 5, 8], 29⟩, ⟨4433615537799, 3, [3, 5, 7, 8], 47⟩, ⟨4433615603239, 3, [3, 4, 7, 8], 41⟩,
  ⟨4433682515479, 3, [3, 4, 6, 8], 31⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152277783, 3, [3, 4, 5, 8], 29⟩, ⟨4433078539023, 3, [3, 4, 5, 8], 35⟩, ⟨4434152284823, 3, [3, 4, 7, 8], 43⟩, ⟨4433078543911, 3, [3, 4, 6, 7], 35⟩,
  ⟨4433078470183, 3, [3, 4, 8, 9], 27⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433112090151, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643687, 3, [3, 6, 7, 8], 31⟩, ⟨4436299629223, 3, [1, 3, 7, 8], 33⟩, ⟨4435225888295, 3, [0, 4, 7, 8], 32⟩,
  ⟨4436836566567, 3, [3, 5, 8], 27⟩, ⟨4436836569655, 3, [3, 5, 8], 35⟩, ⟨4442205275671, 3, [3, 4, 6, 7], 33⟩, ⟨4442205275687, 3, [3, 4, 7, 8], 41⟩, ⟨4450258404903, 3, [3, 4, 7, 8], 29⟩, ⟨4433078535967, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433078535983, 3, [3, 4, 5, 8], 39⟩, ⟨4433078535991, 3, [3, 4, 5, 8], 33⟩, ⟨4434152212071, 3, [3, 4, 5, 8], 35⟩, ⟨4434152212263, 3, [3, 4, 5, 8], 29⟩, ⟨4434152212135, 3, [3, 4, 5, 8], 29⟩, ⟨4434219320103, 2, [3, 4, 5, 6, 8], 28⟩,
  ⟨4433145579047, 3, [3, 4, 6, 8], 31⟩
]

private theorem localIndexSound633 : checkSeedIndex localPlan633 localIndex633 = true :=
  index_of_summary_map localPlan633 (by decide +kernel)

private def localTags633 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 397976009862165475014080104496967959530584689135788687386, 2394559359065967566777140795257539260214640033826082888, 395102538339472139854788457365518948823329003933720838170,
  2490341791983227017628437842851398170033209568807620656, 394432067155816110269432206319817520564772281525228011551, 2394559359065967566777140790246541055378812185536040980, 392516450652090292379349273011469503258076520729502744602,
  2490341791983227017628437842850189262660620488319242241, 392420628758695727229730353546160321759568720868512104479, 2490341791983227017628437837893593310006357540637708309, 392420628758695727229730353308474625290956093458705547295,
  1724076484021246247956089747844748405649076145544695828, 484968718716649812872387062981585633544028378247987219, 393570019413621116894612891308819341473759558005131706381, 398646463415140855643381520528590215039314183085294948362,
  2298771080231360412176133651123203738438082873448792069, 1724076483108324485301437630597603597098836477227958297, 1251153644289275582533948517073842427065101774797406227, 396054323742273629056365205731490596403941230427705114642,
  2969248110027757063383897408405694610333386579583893567, 1819864762097626386068194449468112644624987890575347781, 394623605713372299490368697998766200267172973400020287512, 766258002685270938598496801890740661097182133240463438,
  395868802093806696109553447315845461329568610322317836291, 397018211748677103588806415129988638256761050281237807109, 7189613325599609028587183990711767224786125518384463877, 101
]

private theorem localCoverage633 :
    indexedCliqueCoverage localPlan633 localIndex633 4434152347143 35184088938495 localTags633 = true := by decide +kernel

theorem localCovered633 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152347143 x) (upper : packedSubset x 35184088938495)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan633 localIndex633 localIndexSound633
    localCoverage633 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows633 kept (equal rfl ▸ correct) noClique absent

private def localKeys634 : List Nat := []

private def localRows634 : List SemanticReceipt := []

private theorem alignedRows634 :
    localRows634.map SemanticReceipt.core = localKeys634.map (fun c => c % 2^36) := by rfl

private def localPlan634 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group8_sharedEarTable
  accepted := localKeys634.contains
  exactCore := true

private def localIndex634 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound634 : checkSeedIndex localPlan634 localIndex634 = true :=
  index_of_summary_map localPlan634 (by decide +kernel)

private def localTags634 : Array Nat :=
  #[
  644248043532
]

private theorem localCoverage634 :
    indexedCliqueCoverage localPlan634 localIndex634 4434152345095 35184088940543 localTags634 = true := by decide +kernel

theorem localCovered634 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152345095 x) (upper : packedSubset x 35184088940543)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan634 localIndex634 localIndexSound634
    localCoverage634 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows634 kept (equal rfl ▸ correct) noClique absent

private def localKeys635 : List Nat := [4434152178215, 4434152178231, 4434152702503]

private def localRows635 : List SemanticReceipt := [(ofCompact SevenBitmap.row462 SevenBitmap.bank462 SevenBitmap.checked462), (ofCompact SevenBitmap.row464 SevenBitmap.bank464 SevenBitmap.checked464), (ofCompact SevenBitmap.row540 SevenBitmap.bank540 SevenBitmap.checked540)]

private theorem alignedRows635 :
    localRows635.map SemanticReceipt.core = localKeys635.map (fun c => c % 2^36) := by rfl

private def localPlan635 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[62]'(by decide), batch1[36]'(by decide),
  batch1[39]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch1[55]'(by decide), batch2[1]'(by decide),
  batch2[9]'(by decide), batch2[10]'(by decide), batch2[22]'(by decide), batch2[27]'(by decide), batch4[9]'(by decide), batch6[32]'(by decide),
  batch7[11]'(by decide), batch7[46]'(by decide), batch7[61]'(by decide), batch8[61]'(by decide), batch9[16]'(by decide), batch10[5]'(by decide),
  batch10[6]'(by decide), batch10[11]'(by decide), batch10[25]'(by decide), batch10[42]'(by decide), batch11[10]'(by decide), batch12[15]'(by decide),
  batch12[48]'(by decide), batch13[54]'(by decide), batch13[55]'(by decide), batch14[37]'(by decide), batch15[16]'(by decide), batch15[21]'(by decide),
  batch17[7]'(by decide), batch17[12]'(by decide), batch17[13]'(by decide), batch17[32]'(by decide), batch18[19]'(by decide), batch18[21]'(by decide),
  batch18[63]'(by decide), batch20[8]'(by decide), batch20[55]'(by decide), batch21[7]'(by decide), batch21[9]'(by decide), batch25[58]'(by decide),
  batch26[17]'(by decide), batch26[53]'(by decide), batch29[13]'(by decide), batch29[28]'(by decide), batch29[53]'(by decide), batch32[39]'(by decide),
  batch32[52]'(by decide), batch32[60]'(by decide), batch33[30]'(by decide), batch35[61]'(by decide), batch36[25]'(by decide), batch36[52]'(by decide),
  batch37[53]'(by decide), batch39[15]'(by decide), batch40[18]'(by decide), batch41[6]'(by decide), batch41[12]'(by decide), batch42[0]'(by decide),
  batch42[6]'(by decide), batch42[21]'(by decide), batch42[24]'(by decide), batch43[17]'(by decide), batch43[21]'(by decide), batch43[35]'(by decide),
  batch43[40]'(by decide), batch43[50]'(by decide), batch51[39]'(by decide), batch51[44]'(by decide), batch51[48]'(by decide), batch52[47]'(by decide),
  batch56[52]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys635.contains
  exactCore := true

private def localIndex635 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩,
  ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615569431, 3, [5, 7, 8, 9], 23⟩, ⟨4433632576055, 3, [5, 7, 8, 9], 28⟩,
  ⟨4433648861719, 3, [3, 7, 8, 9], 33⟩, ⟨4433666130455, 3, [5, 6, 7, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078444583, 3, [4, 7, 8, 9], 21⟩, ⟨4433078698535, 3, [5, 7, 8, 9], 23⟩, ⟨4433095189031, 3, [0, 4, 8, 9], 24⟩,
  ⟨4434168955431, 3, [4, 5, 8, 9], 23⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩,
  ⟨4437910274583, 3, [5, 7, 8, 9], 31⟩, ⟨4437373379111, 3, [0, 7], 25⟩, ⟨4437373403687, 3, [5, 7, 8, 9], 31⟩, ⟨4442205241879, 3, [3, 4, 7, 9], 29⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩,
  ⟨4450258305575, 3, [5, 7, 8, 9], 21⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4455090635287, 3, [0, 3, 5, 7], 35⟩, ⟨4707956343335, 3, [5, 7, 8, 9], 15⟩, ⟨4707956834855, 3, [3, 5, 7, 9], 21⟩,
  ⟨22025264480807, 3, [7, 8, 9], 23⟩, ⟨4433615315511, 3, [4, 7, 8, 9], 31⟩, ⟨4433615577623, 3, [4, 5, 7, 8], 45⟩, ⟨4433615831607, 3, [5, 7, 8, 9], 21⟩, ⟨4433615839767, 3, [4, 5, 7, 8], 49⟩, ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩,
  ⟨4433649123863, 3, [3, 5, 7, 8], 51⟩, ⟨4433665638935, 3, [3, 6, 7, 8], 43⟩, ⟨4433078706727, 3, [4, 5, 7, 8], 45⟩, ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩, ⟨4434152964647, 3, [3, 4, 5, 7], 33⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩,
  ⟨4433112252967, 3, [3, 5, 7, 8], 51⟩, ⟨4433112515111, 3, [3, 5, 7, 8], 35⟩, ⟨4433665638951, 3, [3, 4, 5, 8], 35⟩, ⟨4437910536727, 3, [3, 5, 7], 31⟩, ⟨4437373665831, 3, [3, 5, 7], 31⟩, ⟨4437406958119, 3, [3, 5, 8], 25⟩,
  ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4445426467367, 3, [5, 7, 8], 26⟩, ⟨4450795438615, 3, [0, 5, 7, 8], 35⟩, ⟨4450795700759, 3, [5, 7, 8, 9], 23⟩, ⟨4450795176503, 3, [5, 7, 8, 9], 37⟩,
  ⟨4450258313767, 3, [4, 7, 8], 23⟩, ⟨4450258567719, 3, [0, 5, 7, 8], 35⟩, ⟨4450258829863, 3, [5, 7, 8, 9], 23⟩, ⟨4455090143767, 3, [3, 5, 7], 27⟩, ⟨4454553272871, 3, [3, 5, 7], 27⟩, ⟨4459385086519, 3, [0, 4, 6, 7], 27⟩,
  ⟨4459385111063, 3, [3, 4, 7], 30⟩, ⟨4458848240167, 3, [3, 4, 7], 30⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4437943829015, 3, [3, 5, 7, 8], 45⟩, ⟨4437373379111, 3, [0, 6, 7], 33⟩, ⟨4450795184663, 3, [4, 5, 7, 8], 47⟩,
  ⟨4442205733399, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound635 : checkSeedIndex localPlan635 localIndex635 = true :=
  index_of_summary_map localPlan635 (by decide +kernel)

private def localTags635 : Array Nat :=
  #[
  3160818821779622307883271846162057882137266168646664196, 104790430301528575963505860651504759981446776643899359266, 393474236913466082677275203425925589139146148959539299399, 3256601346867249357042355361752681106225473742921338891,
  3256601254607680139049469024938244540717584533753430052, 394910973473793728211268435254233992605267291617420247076, 3448164750174295968041041542150593220064274240069304345, 394910973473860630106581660044263811267027625323849650200,
  3735513418747962489246745536482261419576510792636829752, 393378495469899344117008307839019463733664341542872612904, 395677281164678763884718742634069598736541196013892014089, 393186908590953251939505334411435361569006495667874107421,
  397592837746636735674932069657413371819881456239162626085, 398742183095099181668482499211296376891025423519018647571, 2490341791983227017628765451321529296683263075427160125, 393186923205969625269973832878419583692101461207850942495,
  3448164658739854662753715032651122257298954487534129225, 397401275804028513519214320037495376244468421531575848983, 3065036388862362857052744223633632370145679639940567091, 393755641722787520517974957220574781371741268665966919713,
  3448164749349187430302937359474118377429564148543456304, 394240505213230177289135976289873710747828096363168534561, 394042968559960238494746893284206254341466435445357215770, 3448164658739854662753715032651121648556681727662624768,
  394617654387783561527151882935721171843385114010130059288, 3160818821779622307883271851150161409781601495658467328, 3256601345350795621156739610348782619893734224662102050, 3065036388862362878440139586684333139832605711009710116,
  392324869618704728140358659167185575197699287478465331233, 3160818821779622307883271846162133459602645501273313287, 397305491910144810462156023604318419320561133277906468898, 392324907617747298743834210078675134262598310648765153298,
  2490341883975195119744433639260363765265811476893012045, 392324849157681805528850452133688942448326910167249584159, 328009600256262114185556538298375
]

private theorem localCoverage635 :
    indexedCliqueCoverage localPlan635 localIndex635 4434152178183 35184088769079 localTags635 = true := by decide +kernel

theorem localCovered635 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152178183 x) (upper : packedSubset x 35184088769079)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan635 localIndex635 localIndexSound635
    localCoverage635 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows635 kept (equal rfl ▸ correct) noClique absent

private def localKeys636 : List Nat := [4434152178191, 4434152186383, 4434152440335, 4434152702479, 4434168955407, 4434169479695, 4438447145487, 4451332047375, 4451332571663, 4502871654927, 5533663805967, 5533664330255, 5533680583183, 5533681107471]

private def localRows636 : List SemanticReceipt := [(ofOriginal (liftPart28_1[5]'(by decide))), (ofCompact SevenBitmap.row469 SevenBitmap.bank469 SevenBitmap.checked469), (ofCompact SevenBitmap.row532 SevenBitmap.bank532 SevenBitmap.checked532), (ofCompact SevenBitmap.row539 SevenBitmap.bank539 SevenBitmap.checked539), (ofCompact SevenBitmap.row695 SevenBitmap.bank695 SevenBitmap.checked695), (ofCompact SevenBitmap.row697 SevenBitmap.bank697 SevenBitmap.checked697), (ofCompact SevenBitmap.row924 SevenBitmap.bank924 SevenBitmap.checked924), (ofCompact SevenBitmap.row1195 SevenBitmap.bank1195 SevenBitmap.checked1195), (ofCompact SevenBitmap.row1217 SevenBitmap.bank1217 SevenBitmap.checked1217), (ofOriginal (liftPart28_1[5]'(by decide))), (ofOriginal (liftPart28_1[5]'(by decide))), (ofCompact SevenBitmap.row539 SevenBitmap.bank539 SevenBitmap.checked539), (ofCompact SevenBitmap.row695 SevenBitmap.bank695 SevenBitmap.checked695), (ofCompact SevenBitmap.row697 SevenBitmap.bank697 SevenBitmap.checked697)]

private theorem alignedRows636 :
    localRows636.map SemanticReceipt.core = localKeys636.map (fun c => c % 2^36) := by rfl

private def localPlan636 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch8[7]'(by decide), batch9[28]'(by decide), batch10[4]'(by decide),
  batch10[10]'(by decide), batch10[24]'(by decide), batch10[41]'(by decide), batch12[14]'(by decide), batch12[21]'(by decide), batch12[37]'(by decide),
  batch13[57]'(by decide), batch14[41]'(by decide), batch15[15]'(by decide), batch15[25]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide),
  batch17[52]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch17[60]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide),
  batch18[1]'(by decide), batch18[3]'(by decide), batch18[14]'(by decide), batch18[44]'(by decide), batch18[45]'(by decide), batch18[46]'(by decide),
  batch18[60]'(by decide), batch18[62]'(by decide), batch29[12]'(by decide), batch29[52]'(by decide), batch32[40]'(by decide), batch32[51]'(by decide),
  batch32[59]'(by decide), batch33[29]'(by decide), batch33[42]'(by decide), batch33[49]'(by decide), batch34[13]'(by decide), batch34[23]'(by decide),
  batch34[55]'(by decide), batch34[62]'(by decide), batch35[14]'(by decide), batch35[22]'(by decide), batch35[34]'(by decide), batch36[30]'(by decide),
  batch36[41]'(by decide), batch37[5]'(by decide), batch39[3]'(by decide), batch39[16]'(by decide), batch39[49]'(by decide), batch40[0]'(by decide),
  batch40[17]'(by decide), batch40[23]'(by decide), batch40[25]'(by decide), batch42[5]'(by decide), batch42[20]'(by decide), batch42[60]'(by decide),
  batch43[20]'(by decide), batch43[23]'(by decide), batch43[49]'(by decide), batch43[63]'(by decide), batch44[1]'(by decide), batch44[10]'(by decide),
  batch44[12]'(by decide), batch51[23]'(by decide), batch51[46]'(by decide), batch53[53]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys636.contains
  exactCore := true

private def localIndex636 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4434152677903, 3, [2, 3, 4, 5], 35⟩, ⟨4433632059919, 3, [1, 4, 8, 9], 24⟩,
  ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4434185732623, 3, [3, 4, 5, 9], 27⟩, ⟨4434219287055, 3, [3, 7, 8, 9], 21⟩, ⟨4435762790927, 3, [1, 7, 8, 9], 27⟩, ⟨4435763282447, 3, [1, 3, 4, 5], 26⟩, ⟨4437910249999, 3, [1, 7], 25⟩,
  ⟨4437910503951, 3, [2, 7, 8, 9], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4442205241871, 3, [3, 4, 7, 9], 17⟩, ⟨4442221986319, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4502334759439, 3, [3, 4, 7, 8], 23⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502335013391, 3, [5, 7, 8, 9], 21⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩,
  ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4519514620431, 2, [1, 3, 7, 8, 9], 20⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨5541716836879, 2, [5, 7, 8, 9], 17⟩, ⟨5550306771471, 2, [1, 5, 7, 8, 9], 17⟩, ⟨5601846379023, 2, [3, 5, 7, 8, 9], 17⟩,
  ⟨22025801327119, 2, [4, 5, 6, 7, 9], 14⟩, ⟨22026338222607, 3, [3, 4, 7, 9], 19⟩, ⟨4434152448527, 3, [4, 5, 6, 7], 23⟩, ⟨4434152964623, 3, [3, 4, 5, 7], 31⟩, ⟨4434185708047, 3, [4, 5, 6, 8], 31⟩, ⟨4433649123855, 3, [3, 5, 6, 7], 31⟩,
  ⟨4434186256911, 3, [3, 5, 6, 7], 29⟩, ⟨4433665638927, 3, [3, 6, 7, 8], 31⟩, ⟨4433682424335, 2, [3, 4, 6, 7, 8], 27⟩, ⟨4433682940431, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433699193359, 3, [3, 6, 7, 8], 27⟩, ⟨4433715970575, 3, [3, 6, 7, 8], 31⟩,
  ⟨4435762799119, 3, [1, 4, 7], 32⟩, ⟨4435763053071, 3, [4, 5, 7], 30⟩, ⟨4435779568135, 3, [4, 5, 7], 26⟩, ⟨4435796345359, 2, [2, 3, 5, 7], 26⟩, ⟨4435829899783, 3, [3, 4, 7], 33⟩, ⟨4437910798863, 3, [3, 5, 7, 9], 35⟩,
  ⟨4437927051791, 3, [5, 7, 8, 9], 31⟩, ⟨4440057758223, 3, [1, 3, 7], 30⟩, ⟨4442205250063, 3, [3, 4, 7, 9], 29⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4442272350735, 3, [3, 4, 6, 7], 29⟩, ⟨4444352725519, 3, [1, 6, 7], 26⟩,
  ⟨4446500209167, 3, [3, 4, 7], 24⟩, ⟨4446516953615, 3, [4, 7], 25⟩, ⟨4446533730831, 3, [1, 3, 6, 7], 35⟩, ⟨4451332055567, 3, [2, 3, 4, 7], 27⟩, ⟨4451332309519, 3, [4, 5, 7, 9], 17⟩, ⟨4450862285327, 2, [2, 3, 6, 7, 8], 23⟩,
  ⟨4455090143759, 3, [1, 3, 7, 9], 35⟩, ⟨4455090635279, 3, [1, 3, 5, 7], 35⟩, ⟨4459385111055, 3, [3, 4, 7, 9], 22⟩, ⟨4504482234895, 3, [1, 4, 7], 25⟩, ⟨4519514882575, 3, [1, 5, 7, 8], 27⟩, ⟨5533127197199, 3, [3, 4, 7, 9], 21⟩,
  ⟨5537421902351, 3, [5, 8, 9], 19⟩, ⟨4436300153359, 3, [2, 3, 4, 5], 30⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound636 : checkSeedIndex localPlan636 localIndex636 = true :=
  index_of_summary_map localPlan636 (by decide +kernel)

private def localTags636 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 4118641712264604925914838588875295696428760373343485990, 3831295851576018980369389800980427615054453171465158700, 3454139368064875490073033427344863878208735577448841257,
  395002339180589592858237244592642393548662705227441766437, 3831295851576018959288342651333801860414564529619406850, 3448164658741245758498297761495169551920021940570099726, 398642016090146078896838318782124377859757210642627821605,
  3448164658739854684141110078819244832518371171842985986, 3448164658739854662754041378438128776658589636949381129, 397975954323698290415357800142442140732171657232875130888, 3262564272365619243604506030192650145451008994812235828,
  396635070416875423687868768090440210458853386412410470436, 3831295851576018959288342646390428755272122105245274153, 395288137263653409376333388547776378233424504943285043241, 393857375480957615679619649928511073012056781057076233295,
  2394559450812634617748042439218313475371000356386504737, 4118641688536249953008549040915959535464155373025296410, 64366424844708499464804945262545270715126061010621759532, 4214425582865943753947872057650424779408590849714491394,
  3256601345529208047777970840017031842181445751477829679, 3065036388862362878383025826553777289768266324348174372, 395288137263653409376333304247725090555360007788150521889, 392324846326758524876350766112029935179626481876886094927,
  396060400665479521664055530971840289551634970321722806291, 3639730985919905678927973802494165374348972149657767972, 392420628759475224282089468357761735524625489805728808999, 105748263398462147962085097954705704833645833647827521536,
  3454134983803889446331911520860608602068792804026683420, 2394559359065967588148959262746949243832266318136414220, 4118641688536249953008549040915959535464155373025296410, 3262622732386508628433844011795651117631704405881323564,
  3065036388862362878372641153647230709579921820115664932, 398837974296960745776679302865301875116059388318918508577, 3256601254607680139049144342970379948130233620252463146, 1395179003504778676709948236249140412616736
]

private theorem localCoverage636 :
    indexedCliqueCoverage localPlan636 localIndex636 4434152178191 35184088769039 localTags636 = true := by decide +kernel

theorem localCovered636 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152178191 x) (upper : packedSubset x 35184088769039)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan636 localIndex636 localIndexSound636
    localCoverage636 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows636 kept (equal rfl ▸ correct) noClique absent

private def localKeys637 : List Nat := [4434152178223]

private def localRows637 : List SemanticReceipt := [(ofCompact SevenBitmap.row463 SevenBitmap.bank463 SevenBitmap.checked463)]

private theorem alignedRows637 :
    localRows637.map SemanticReceipt.core = localKeys637.map (fun c => c % 2^36) := by rfl

private def localPlan637 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[22]'(by decide), batch8[7]'(by decide),
  batch9[16]'(by decide), batch9[28]'(by decide), batch10[4]'(by decide), batch10[6]'(by decide), batch10[10]'(by decide), batch10[12]'(by decide),
  batch10[24]'(by decide), batch10[42]'(by decide), batch12[15]'(by decide), batch13[55]'(by decide), batch14[41]'(by decide), batch15[16]'(by decide),
  batch16[51]'(by decide), batch16[52]'(by decide), batch18[52]'(by decide), batch28[18]'(by decide), batch29[13]'(by decide), batch29[29]'(by decide),
  batch29[52]'(by decide), batch32[39]'(by decide), batch32[51]'(by decide), batch32[59]'(by decide), batch32[60]'(by decide), batch33[29]'(by decide),
  batch36[25]'(by decide), batch39[15]'(by decide), batch40[18]'(by decide), batch41[63]'(by decide), batch42[5]'(by decide), batch42[21]'(by decide),
  batch43[21]'(by decide), batch43[50]'(by decide), batch51[46]'(by decide), batch51[60]'(by decide), batch52[39]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys637.contains
  exactCore := true

private def localIndex637 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433078698535, 3, [5, 7, 8, 9], 23⟩, ⟨4434152677903, 3, [2, 3, 4, 5], 35⟩, ⟨4433632059919, 3, [1, 4, 8, 9], 24⟩, ⟨4434168955431, 3, [4, 5, 8, 9], 23⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4434169446951, 3, [5, 7, 8, 9], 31⟩,
  ⟨4434185732623, 3, [3, 4, 5, 9], 27⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437373403687, 3, [5, 7, 8, 9], 31⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩,
  ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩, ⟨4433078444591, 3, [4, 7, 8, 9], 31⟩, ⟨4433078706727, 3, [4, 5, 7, 8], 45⟩, ⟨4433078960687, 3, [5, 7, 8, 9], 21⟩,
  ⟨4434152964623, 3, [3, 4, 5, 7], 31⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩, ⟨4433649123855, 3, [3, 5, 6, 7], 31⟩, ⟨4434186256911, 3, [3, 5, 6, 7], 29⟩, ⟨4433112515111, 3, [3, 5, 7, 8], 35⟩, ⟨4433665638927, 3, [3, 6, 7, 8], 31⟩,
  ⟨4437373665831, 3, [3, 5, 7], 31⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4445426467367, 3, [5, 7, 8], 26⟩, ⟨4450795176495, 3, [5, 7, 8, 9], 25⟩, ⟨4451332055567, 3, [2, 3, 4, 7], 27⟩, ⟨4450258567719, 3, [0, 5, 7, 8], 35⟩,
  ⟨4454553272871, 3, [3, 5, 7], 27⟩, ⟨4458848240167, 3, [3, 4, 7], 30⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4437406958119, 3, [3, 5, 7, 8], 45⟩, ⟨4446500209167, 3, [1, 3, 7], 28⟩
]

private theorem localIndexSound637 : checkSeedIndex localPlan637 localIndex637 = true :=
  index_of_summary_map localPlan637 (by decide +kernel)

private def localTags637 : Array Nat :=
  #[
  3543948553069548463693038366298161444731910337900707853, 392612193556913356654643683462770786032642075817457156134, 3166812530648236306868530166158271596834471186150789122, 3160818821779622329088935947657879284990130706679332898,
  393665835460964524084225545574500881845581069554779684898, 3262565733421242351101545612923695423030276283891781645, 393665825230430762022691010634989837330837449728676397092, 394521874878025682613953862415019901521103619501881888781,
  395772959831000680810897223655970900704505639574937014273, 393180939818221790701302770019264271380950115649302958096, 393570017952587794532194956431597282246906965322995208192, 392324853542186717500426236542336323760126583379261067292,
  2394559359065967588102228907921905556741635845677584419, 393947187588656129288441036777093897608023070256826089498, 3256601254607680139049144347923424478277445588036489216, 393570017952543193041797894947629723268717355130587447332,
  17686944223257
]

private theorem localCoverage637 :
    indexedCliqueCoverage localPlan637 localIndex637 4434152178223 35184088769071 localTags637 = true := by decide +kernel

theorem localCovered637 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152178223 x) (upper : packedSubset x 35184088769071)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan637 localIndex637 localIndexSound637
    localCoverage637 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows637 kept (equal rfl ▸ correct) noClique absent

private def localKeys638 : List Nat := []

private def localRows638 : List SemanticReceipt := []

private theorem alignedRows638 :
    localRows638.map SemanticReceipt.core = localKeys638.map (fun c => c % 2^36) := by rfl

private def localPlan638 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group8_sharedEarTable
  accepted := localKeys638.contains
  exactCore := true

private def localIndex638 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound638 : checkSeedIndex localPlan638 localIndex638 = true :=
  index_of_summary_map localPlan638 (by decide +kernel)

private def localTags638 : Array Nat :=
  #[
  270585888773
]

private theorem localCoverage638 :
    indexedCliqueCoverage localPlan638 localIndex638 4434152178207 35184088769087 localTags638 = true := by decide +kernel

theorem localCovered638 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152178207 x) (upper : packedSubset x 35184088769087)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan638 localIndex638 localIndexSound638
    localCoverage638 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows638 kept (equal rfl ▸ correct) noClique absent

private def localKeys639 : List Nat := [4434152178471]

private def localRows639 : List SemanticReceipt := [(ofCompact SevenBitmap.row466 SevenBitmap.bank466 SevenBitmap.checked466)]

private theorem alignedRows639 :
    localRows639.map SemanticReceipt.core = localKeys639.map (fun c => c % 2^36) := by rfl

private def localPlan639 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide),
  batch7[11]'(by decide), batch7[61]'(by decide), batch8[49]'(by decide), batch8[50]'(by decide), batch8[55]'(by decide), batch8[56]'(by decide),
  batch9[11]'(by decide), batch9[12]'(by decide), batch9[13]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch10[15]'(by decide),
  batch10[25]'(by decide), batch10[37]'(by decide), batch10[42]'(by decide), batch11[10]'(by decide), batch12[5]'(by decide), batch12[15]'(by decide),
  batch13[33]'(by decide), batch13[55]'(by decide), batch14[41]'(by decide), batch15[16]'(by decide), batch15[21]'(by decide), batch16[52]'(by decide),
  batch17[2]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch17[57]'(by decide),
  batch18[21]'(by decide), batch18[54]'(by decide), batch28[20]'(by decide), batch29[32]'(by decide), batch29[33]'(by decide), batch31[49]'(by decide),
  batch32[59]'(by decide), batch32[60]'(by decide), batch33[49]'(by decide), batch34[23]'(by decide), batch35[52]'(by decide), batch36[47]'(by decide),
  batch40[12]'(by decide), batch40[18]'(by decide), batch42[1]'(by decide), batch43[21]'(by decide), batch43[50]'(by decide), batch44[9]'(by decide),
  batch47[52]'(by decide), batch51[49]'(by decide), batch51[60]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys639.contains
  exactCore := true

private def localIndex639 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩,
  ⟨4433648861719, 3, [3, 7, 8, 9], 33⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4434152178455, 3, [3, 7, 8, 9], 23⟩,
  ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩,
  ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4434219254543, 3, [3, 4, 5, 6], 27⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩,
  ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩, ⟨4437373403687, 3, [5, 7, 8, 9], 31⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩,
  ⟨4707956834855, 3, [3, 5, 7, 9], 21⟩, ⟨22025264448295, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4434152702759, 3, [3, 5, 7, 9], 19⟩, ⟨4433095213863, 3, [3, 4, 5, 8], 39⟩,
  ⟨4434186256911, 3, [3, 5, 6, 7], 29⟩, ⟨4433112515111, 3, [3, 5, 7, 8], 35⟩, ⟨4433682940431, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433715970575, 3, [3, 6, 7, 8], 31⟩, ⟨4437910274839, 3, [3, 5, 7, 8], 41⟩, ⟨4437943796495, 3, [1, 3, 5, 8], 27⟩,
  ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩, ⟨4445426467367, 3, [5, 7, 8], 26⟩, ⟨4451332047655, 3, [3, 5, 7, 9], 29⟩, ⟨4454553272871, 3, [3, 5, 7], 27⟩, ⟨4458848240167, 3, [3, 4, 7], 30⟩, ⟨4707956343591, 2, [3, 5, 7, 8, 9], 20⟩,
  ⟨4433078960943, 3, [3, 5, 7, 8], 37⟩, ⟨4437910274863, 3, [3, 5, 8], 27⟩, ⟨4437406958119, 3, [3, 5, 7, 8], 45⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩
]

private theorem localIndexSound639 : checkSeedIndex localPlan639 localIndex639 = true :=
  index_of_summary_map localPlan639 (by decide +kernel)

private def localTags639 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395862823091478117698217684382906456499217034958969372705, 3448164749393783816464494950128101370378376926389011526, 394240497905432074821968266791293497572061008551139741723,
  394042968559960246661534083980446447117714074800452730906, 3160818821779622307883271851140490003223277061609099266, 397107959732322261372314944772683091791958327997482926114, 396443455860342050861747821377261911277696800537559437314,
  3065036388862362857052744223633632370134438374789746729, 396730814850259492716909815328494747829787515740078866465, 3262540887893406704904835387466148856095119838001172501, 1251152182809947163595981415337844825986540713728671780,
  392324860849694904154940827560760487341541681658923778066, 3065036388863750549797445515352283319229921771152085023, 394623589636519773908167707450889506122358276360134328353, 2298771080231360411963249405652993821136420446499442709,
  3448164750018199598920174968540405653096101986891857945, 394144715472604011546461060543471713680438855652650192906, 393276720789527301211673962569703716505779158078239735834, 3160818821779622307883271851109058393081617032173916194,
  395198322232618500682816491126693425618223505225646604322, 2394559359065967566777465551446118680838929522609229850, 393276720789527301551790175991169065485040789627472904218, 393276720789525908754950166708461241170554885195721216002,
  397497039237112258520044033496646715813102003766712668162, 3160818821779622307883271846162057882137265992821641228, 394336312490850119973251202085512794576051661298385289250, 3448164749371466078259175477155509294563917406014148615,
  92166126808043087308642192863428615762495452221446
]

private theorem localCoverage639 :
    indexedCliqueCoverage localPlan639 localIndex639 4434152178439 35184088769343 localTags639 = true := by decide +kernel

theorem localCovered639 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152178439 x) (upper : packedSubset x 35184088769343)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan639 localIndex639 localIndexSound639
    localCoverage639 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows639 kept (equal rfl ▸ correct) noClique absent

private def localKeys640 : List Nat := []

private def localRows640 : List SemanticReceipt := []

private theorem alignedRows640 :
    localRows640.map SemanticReceipt.core = localKeys640.map (fun c => c % 2^36) := by rfl

private def localPlan640 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch8[10]'(by decide), batch8[55]'(by decide), batch9[13]'(by decide),
  batch10[25]'(by decide), batch10[42]'(by decide), batch12[15]'(by decide), batch13[31]'(by decide), batch14[41]'(by decide), batch15[16]'(by decide),
  batch17[13]'(by decide), batch28[0]'(by decide), batch28[6]'(by decide), batch31[36]'(by decide), batch34[23]'(by decide), batch41[50]'(by decide),
  batch47[52]'(by decide), batch47[53]'(by decide), batch50[14]'(by decide), batch51[49]'(by decide), batch51[53]'(by decide), batch55[20]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys640.contains
  exactCore := true

private def localIndex640 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437943796367, 3, [1, 3, 5, 8], 39⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩,
  ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178343, 3, [3, 7, 8, 9], 23⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433715970575, 3, [3, 6, 7, 8], 31⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩,
  ⟨4433078960943, 3, [3, 5, 7, 8], 37⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩, ⟨4433682416399, 3, [3, 6, 7, 8], 31⟩, ⟨4437910274863, 3, [3, 5, 8], 27⟩, ⟨4437373403815, 3, [3, 5, 7, 8], 41⟩, ⟨4433112515343, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound640 : checkSeedIndex localPlan640 localIndex640 = true :=
  index_of_summary_map localPlan640 (by decide +kernel)

private def localTags640 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224977727496, 393091117389137672590753557882434164163203192296986116127, 393091110081629485915022919278020474650783632230339842071, 393378472086073853204721040357183482415091479955250483218,
  2490341791983227017628437837893517658773986683767820307, 392995318879813906566182873623183933401685282907771371551, 392995315956810631883249258755660085880263943263309139974, 2394559450032102410509171008892237766013932491870703622,
  392702458888119849944609111477541397396271555017688678426, 2969248110027757063383897408405769320798698291834195977, 392899540922165593065810766553824933209003657813634908192, 392899540922120991575413382923226979048732639976128516123,
  392324846325756157165414001428345106733932033700677287970, 335010398213
]

private theorem localCoverage640 :
    indexedCliqueCoverage localPlan640 localIndex640 4434152178311 35184088769471 localTags640 = true := by decide +kernel

theorem localCovered640 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152178311 x) (upper : packedSubset x 35184088769471)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan640 localIndex640 localIndexSound640
    localCoverage640 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows640 kept (equal rfl ▸ correct) noClique absent

private def localKeys641 : List Nat := [4434152178255, 4451332047439]

private def localRows641 : List SemanticReceipt := [(ofCompact SevenBitmap.row465 SevenBitmap.bank465 SevenBitmap.checked465), (ofCompact SevenBitmap.row1196 SevenBitmap.bank1196 SevenBitmap.checked1196)]

private theorem alignedRows641 :
    localRows641.map SemanticReceipt.core = localKeys641.map (fun c => c % 2^36) := by rfl

private def localPlan641 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide),
  batch2[55]'(by decide), batch3[56]'(by decide), batch5[60]'(by decide), batch6[61]'(by decide), batch7[61]'(by decide), batch8[48]'(by decide),
  batch8[54]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[28]'(by decide), batch10[0]'(by decide), batch10[14]'(by decide),
  batch10[24]'(by decide), batch10[36]'(by decide), batch10[41]'(by decide), batch10[42]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide),
  batch14[16]'(by decide), batch14[41]'(by decide), batch15[12]'(by decide), batch15[15]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide),
  batch17[1]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch17[56]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide),
  batch18[1]'(by decide), batch18[3]'(by decide), batch18[14]'(by decide), batch18[33]'(by decide), batch18[53]'(by decide), batch22[29]'(by decide),
  batch28[5]'(by decide), batch28[19]'(by decide), batch29[30]'(by decide), batch29[31]'(by decide), batch31[41]'(by decide), batch31[48]'(by decide),
  batch31[62]'(by decide), batch32[40]'(by decide), batch32[59]'(by decide), batch33[29]'(by decide), batch33[42]'(by decide), batch33[49]'(by decide),
  batch34[9]'(by decide), batch34[23]'(by decide), batch34[49]'(by decide), batch34[53]'(by decide), batch35[22]'(by decide), batch35[29]'(by decide),
  batch36[3]'(by decide), batch36[15]'(by decide), batch36[16]'(by decide), batch36[27]'(by decide), batch39[49]'(by decide), batch40[25]'(by decide),
  batch41[56]'(by decide), batch42[51]'(by decide), batch43[23]'(by decide), batch43[44]'(by decide), batch51[23]'(by decide), batch51[46]'(by decide),
  batch52[17]'(by decide), batch52[39]'(by decide), batch53[11]'(by decide), batch53[28]'(by decide), batch53[52]'(by decide), batch55[44]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys641.contains
  exactCore := true

private def localIndex641 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩,
  ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4433078436455, 3, [3, 7, 8, 9], 21⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152677903, 3, [2, 3, 4, 5], 35⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩,
  ⟨4434185732623, 3, [3, 4, 5, 9], 27⟩, ⟨4434219254375, 3, [3, 4, 5, 6], 27⟩, ⟨4434219287055, 3, [3, 7, 8, 9], 21⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩,
  ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668338279, 3, [3, 7, 8, 9], 31⟩, ⟨4442205241871, 3, [3, 4, 7, 9], 17⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502871622223, 3, [3, 4, 7, 9], 21⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩,
  ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4519514620431, 2, [1, 3, 7, 8, 9], 20⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨5533126902351, 3, [5, 8, 9], 19⟩, ⟨22025801318991, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4433615831639, 3, [3, 5, 7, 8], 31⟩,
  ⟨4434152178279, 3, [3, 7, 8, 9], 25⟩, ⟨4434152186447, 3, [3, 4, 6, 7], 23⟩, ⟨4434152702543, 3, [3, 5, 7, 9], 19⟩, ⟨4433078960743, 3, [3, 5, 7, 8], 31⟩, ⟨4434168930887, 3, [3, 5, 6, 8], 31⟩, ⟨4433632084559, 3, [3, 4, 5, 8], 27⟩,
  ⟨4433632576079, 3, [3, 4, 5, 8], 31⟩, ⟨4434185708047, 3, [4, 5, 6, 8], 31⟩, ⟨4434186256911, 3, [3, 5, 6, 7], 29⟩, ⟨4433665638927, 3, [3, 6, 7, 8], 31⟩, ⟨4433682424335, 2, [3, 4, 6, 7, 8], 27⟩, ⟨4433682940431, 2, [3, 5, 6, 7, 8], 27⟩,
  ⟨4433699160655, 2, [3, 4, 5, 6, 8], 27⟩, ⟨4433715970575, 3, [3, 6, 7, 8], 31⟩, ⟨4435762766407, 3, [1, 6, 7], 33⟩, ⟨4435762790991, 3, [2, 3, 7], 26⟩, ⟨4435796345359, 2, [2, 3, 5, 7], 26⟩, ⟨4435829867087, 2, [2, 3, 4, 5, 6], 26⟩,
  ⟨4437943796311, 3, [0, 3, 5, 8], 39⟩, ⟨4437910274639, 3, [3, 4, 5, 9], 17⟩, ⟨4437373403751, 3, [3, 5, 7, 8], 41⟩, ⟨4437910766159, 3, [3, 5, 7, 9], 27⟩, ⟨4442272350735, 3, [3, 4, 6, 7], 29⟩, ⟨4446533730831, 3, [1, 3, 6, 7], 35⟩,
  ⟨4450795151951, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4450862252623, 2, [3, 4, 5, 6, 7], 23⟩, ⟨4455090635279, 3, [1, 3, 5, 7], 35⟩, ⟨4459385078351, 2, [3, 4, 5, 7, 9], 22⟩, ⟨4436300153359, 3, [2, 3, 4, 5], 30⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩,
  ⟨4442205250127, 3, [3, 4, 6, 7], 33⟩, ⟨4446500209167, 3, [1, 3, 7], 28⟩, ⟨4451332571727, 3, [3, 5, 7, 9], 23⟩, ⟨4455090143823, 3, [1, 3, 5, 7], 25⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound641 : checkSeedIndex localPlan641 localIndex641 = true :=
  index_of_summary_map localPlan641 (by decide +kernel)

private def localTags641 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 398263308929668350838997809212319038795361798399086166049, 3262583271485494534592560670932467161968668332507992087, 484907335402580183115377567101365917587896568460148772,
  3448164658739854662753715032651046163324459491512877101, 2496306271465833725258578376149616647534009039399686186, 392324857926691629514236807574653983335171532899917758495, 1724076483106915375812324644770516369260404168552353793,
  3735513418747962489246745536482261419576510792636825619, 392612193623749721735137350835354193421236475526449266728, 4501769958324537076477600872235381652551118771802144805, 3448164750196606219946019787111268896321256494153535528,
  395772964215261692035585420684179994732758623352732909605, 398161557633677922658398528396939208373432469774120845348, 3160818821781026674728761305130221828548840217299584080, 3543948553069548485127167174058945552434325816242077730,
  3160818821779622329327785564600919435913281780202078246, 3256601345886024394718370375373212286722201914953695266, 397209753322364487927848663313946986969756448811434246180, 396533278198460038913614768353657157057574022164793327640,
  398353112268644165619493817614008922274849676800618139724, 2394559359065967588045116653177213100002858156201087007, 397018188456955092996327915499035924691692012301862240282, 3160818821779622307883271846162057882137283619367882798,
  394527897817484554055640497314477390853338584075775246370, 3448164749995887624439882032439319436861121851339444245, 4310151107784057840760016493092177559735188445550743569, 63
]

private theorem localCoverage641 :
    indexedCliqueCoverage localPlan641 localIndex641 4434152178247 35184088769151 localTags641 = true := by decide +kernel

theorem localCovered641 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152178247 x) (upper : packedSubset x 35184088769151)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan641 localIndex641 localIndexSound641
    localCoverage641 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows641 kept (equal rfl ▸ correct) noClique absent

private def localKeys642 : List Nat := []

private def localRows642 : List SemanticReceipt := []

private theorem alignedRows642 :
    localRows642.map SemanticReceipt.core = localKeys642.map (fun c => c % 2^36) := by rfl

private def localPlan642 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[60]'(by decide),
  batch6[61]'(by decide), batch7[61]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide), batch8[55]'(by decide), batch8[56]'(by decide),
  batch9[9]'(by decide), batch9[10]'(by decide), batch9[21]'(by decide), batch10[0]'(by decide), batch10[1]'(by decide), batch10[14]'(by decide),
  batch10[15]'(by decide), batch10[42]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide), batch13[33]'(by decide),
  batch14[16]'(by decide), batch14[41]'(by decide), batch15[12]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide), batch17[1]'(by decide),
  batch17[2]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch17[57]'(by decide), batch22[29]'(by decide), batch28[5]'(by decide),
  batch29[31]'(by decide), batch29[32]'(by decide), batch33[49]'(by decide), batch34[23]'(by decide), batch35[52]'(by decide), batch36[16]'(by decide),
  batch36[47]'(by decide), batch40[12]'(by decide), batch50[14]'(by decide), batch55[20]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys642.contains
  exactCore := true

private def localIndex642 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4434152178455, 3, [3, 7, 8, 9], 23⟩,
  ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4434152669967, 3, [3, 4, 5, 9], 25⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩,
  ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437943796503, 3, [0, 3, 5, 8], 27⟩,
  ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668338279, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩,
  ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4433615831639, 3, [3, 5, 7, 8], 31⟩, ⟨4434152178279, 3, [3, 7, 8, 9], 25⟩,
  ⟨4433078960743, 3, [3, 5, 7, 8], 31⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4433682940431, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433715970575, 3, [3, 6, 7, 8], 31⟩, ⟨4437910274839, 3, [3, 5, 7, 8], 41⟩, ⟨4437373403751, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437943796495, 3, [1, 3, 5, 8], 27⟩, ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩, ⟨4433682416399, 3, [3, 6, 7, 8], 31⟩, ⟨4433112515343, 3, [3, 5, 7, 8], 33⟩
]

private theorem localIndexSound642 : checkSeedIndex localPlan642 localIndex642 = true :=
  index_of_summary_map localPlan642 (by decide +kernel)

private def localTags642 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 396251907070780234381499560535498216349766042940577284129, 3262581809983857203689642467247634445685648676575449109, 484902950875364382661597589141882784916380388598808612,
  393372501760830026808597563397658060027748674543354511373, 2969248200971588439814230462911971290575830590020063232, 392420625835155842226451885909038893167568345941149810720, 2394559359065967566777465155295635053438047188921094167,
  394617654387784953281996244362621288489590640664964431898, 392893596904309436540360579951673663634841964442573017088, 395868748109635967930827127504333581631028673164261527552, 3065036388862362857052744223633632370134420636574093316,
  3166802300872697200123044857502144817962502094562918433, 3160818821779622329249897784111057128933861972657831970, 394432087616103098101967144558586396010481657985831796770, 395294069498620926487107206722179378668519969052490207271,
  396635044109957463284223079676492288400540848718574325790, 2969248110027757063383897408405693854037163369745354768, 394910931089464325034857753104638013964516221248786726944, 392420625835155842226451563920873285569688591467667525672,
  392612193624463334027461792457175256898090750816362430498, 77
]

private theorem localCoverage642 :
    indexedCliqueCoverage localPlan642 localIndex642 4434152178503 35184088769407 localTags642 = true := by decide +kernel

theorem localCovered642 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152178503 x) (upper : packedSubset x 35184088769407)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan642 localIndex642 localIndexSound642
    localCoverage642 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows642 kept (equal rfl ▸ correct) noClique absent

private def localKeys643 : List Nat := []

private def localRows643 : List SemanticReceipt := []

private theorem alignedRows643 :
    localRows643.map SemanticReceipt.core = localKeys643.map (fun c => c % 2^36) := by rfl

private def localPlan643 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group8_sharedEarTable
  accepted := localKeys643.contains
  exactCore := true

private def localIndex643 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound643 : checkSeedIndex localPlan643 localIndex643 = true :=
  index_of_summary_map localPlan643 (by decide +kernel)

private def localTags643 : Array Nat :=
  #[
  304945627144
]

private theorem localCoverage643 :
    indexedCliqueCoverage localPlan643 localIndex643 4434152178375 35184088769535 localTags643 = true := by decide +kernel

theorem localCovered643 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152178375 x) (upper : packedSubset x 35184088769535)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan643 localIndex643 localIndexSound643
    localCoverage643 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows643 kept (equal rfl ▸ correct) noClique absent

private def localKeys644 : List Nat := []

private def localRows644 : List SemanticReceipt := []

private theorem alignedRows644 :
    localRows644.map SemanticReceipt.core = localKeys644.map (fun c => c % 2^36) := by rfl

private def localPlan644 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch4[15]'(by decide), batch7[2]'(by decide),
  batch7[61]'(by decide), batch8[46]'(by decide), batch8[49]'(by decide), batch8[58]'(by decide), batch8[59]'(by decide), batch8[60]'(by decide),
  batch9[11]'(by decide), batch9[13]'(by decide), batch9[16]'(by decide), batch9[25]'(by decide), batch9[26]'(by decide), batch10[1]'(by decide),
  batch10[11]'(by decide), batch10[25]'(by decide), batch10[42]'(by decide), batch11[10]'(by decide), batch12[5]'(by decide), batch12[15]'(by decide),
  batch14[24]'(by decide), batch15[16]'(by decide), batch17[2]'(by decide), batch17[13]'(by decide), batch17[51]'(by decide), batch20[54]'(by decide),
  batch25[42]'(by decide), batch28[0]'(by decide), batch28[6]'(by decide), batch28[12]'(by decide), batch28[14]'(by decide), batch28[15]'(by decide),
  batch28[20]'(by decide), batch28[23]'(by decide), batch28[24]'(by decide), batch28[25]'(by decide), batch29[5]'(by decide), batch29[11]'(by decide),
  batch29[34]'(by decide), batch31[36]'(by decide), batch31[40]'(by decide), batch31[52]'(by decide), batch32[36]'(by decide), batch32[42]'(by decide),
  batch32[52]'(by decide), batch34[46]'(by decide), batch35[54]'(by decide), batch36[18]'(by decide), batch37[39]'(by decide), batch38[60]'(by decide),
  batch39[2]'(by decide), batch39[15]'(by decide), batch40[52]'(by decide), batch41[50]'(by decide), batch42[3]'(by decide), batch42[4]'(by decide),
  batch44[42]'(by decide), batch47[29]'(by decide), batch50[8]'(by decide), batch50[10]'(by decide), batch53[49]'(by decide), batch55[44]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys644.contains
  exactCore := true

private def localIndex644 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152182287, 3, [3, 7, 8, 9], 21⟩, ⟨4434152182295, 3, [3, 7, 8, 9], 36⟩, ⟨4434152182311, 3, [3, 7, 8, 9], 21⟩,
  ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078698535, 3, [5, 7, 8, 9], 23⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩,
  ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩,
  ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩,
  ⟨4433648865815, 3, [3, 6, 7, 8], 39⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178343, 3, [3, 7, 8, 9], 23⟩, ⟨4433078440495, 3, [3, 7, 8, 9], 39⟩, ⟨4434152182423, 3, [3, 4, 5, 8], 35⟩, ⟨4434152182551, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4433078448655, 3, [3, 4, 6, 7], 35⟩, ⟨4434152190487, 3, [3, 4, 7, 8], 51⟩, ⟨4433078448679, 3, [3, 4, 7, 8], 39⟩, ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4433078702607, 3, [3, 4, 7, 8], 41⟩,
  ⟨4433078964775, 3, [3, 5, 7, 8], 33⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095217671, 3, [3, 4, 6, 8], 39⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩, ⟨4433111994895, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433112252967, 3, [3, 5, 7, 8], 51⟩, ⟨4435225891343, 3, [2, 4, 7, 8], 32⟩, ⟨4436836536855, 3, [3, 5, 8], 27⟩, ⟨4437373407783, 3, [3, 5, 7, 8], 43⟩, ⟨4442205245975, 3, [3, 4, 7, 8], 41⟩, ⟨4441668342543, 3, [3, 4, 7, 8], 33⟩,
  ⟨4441668375055, 3, [3, 4, 6, 7], 33⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4450795180567, 3, [4, 5, 7, 8], 39⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4450258309647, 3, [3, 4, 7, 8], 29⟩, ⟨4450258309671, 3, [0, 3, 7, 8], 31⟩,
  ⟨4433615311535, 3, [3, 4, 5, 8], 35⟩, ⟨4433078440751, 3, [3, 4, 5, 8], 39⟩, ⟨4434219258511, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩
]

private theorem localIndexSound644 : checkSeedIndex localPlan644 localIndex644 = true :=
  index_of_summary_map localPlan644 (by decide +kernel)

private def localTags644 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 393091137850160595223612489202076658174104904438344843295, 393091129081150771216760855925923299962466546996586549313, 1825895010045935284635069021989604262454060051985469473,
  398167579111055341796449531860361514685387906301906452504, 2298771080231360411963577172608463642584422454042366009, 397688664025227523668129238373302364957442394044979871769, 2394559359065967566777468403687774617335961117606547483,
  394911012934315643567178770769097624755172255552967213082, 2298771080231360411963249405695306630646517164945969164, 3166846146613148416300456239996604295812699496505802777, 3160818821781025994096526732581345670584943650367864866,
  3543948553069548485106397748940318809806248117667102754, 396826581207684589779879130591873696752810657991577501734, 3448164658739854662753715032651046163324459491512881195, 396443495320841665132234377307251864485694236251361120295,
  3448164658739854662753715032651046163324459491512877061, 396443477782822017161311088707242086750825719342355714064, 2969248110027757063383897408405694610333386579583893567, 395288121186913792588299507236919817950193003227764555808,
  394713435359087679559661117046414656140879887898454855688, 396922404561978663632981465961358205528243102447139098632, 2969248110027757063383897408405693854016615833886396435, 393564063703438262937300521326534270829327986975515410464,
  484989179494261526080851750897542662889394368568889378, 2394559359065967566777144038602337396336323916541661225, 395288121186913791907734770854812899945075065570895790106, 394713435359087679559661117046414656140879887898454724616,
  396922403100477026302078547757673372811960082791206555656, 2969248110027757063383897408405693854016615829591101486, 392414692047788846293381182387309162351023246935955931168, 484987717725010148502945484608792524721815242192326663,
  2490341791983227017628437837943083635804101224978911272, 393091137850160595223602104608384975961059750658355232799, 393091129081150771216760855925923299962466546996586549311, 394144753471668881533974846726185683832305978607975665697,
  3065036388862362857052744223633632370134420636576518181, 392707984826970236478972761447108065324997681171644153889, 6184796793395949675385674993674
]

private theorem localCoverage644 :
    indexedCliqueCoverage localPlan644 localIndex644 4434152182279 35184088773567 localTags644 = true := by decide +kernel

theorem localCovered644 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152182279 x) (upper : packedSubset x 35184088773567)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan644 localIndex644 localIndexSound644
    localCoverage644 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows644 kept (equal rfl ▸ correct) noClique absent

private def localKeys645 : List Nat := []

private def localRows645 : List SemanticReceipt := []

private theorem alignedRows645 :
    localRows645.map SemanticReceipt.core = localKeys645.map (fun c => c % 2^36) := by rfl

private def localPlan645 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide), batch1[42]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch4[15]'(by decide), batch7[2]'(by decide), batch8[44]'(by decide),
  batch8[46]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[25]'(by decide),
  batch10[0]'(by decide), batch10[1]'(by decide), batch10[14]'(by decide), batch10[42]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide),
  batch14[24]'(by decide), batch15[12]'(by decide), batch17[1]'(by decide), batch17[2]'(by decide), batch17[51]'(by decide), batch17[57]'(by decide),
  batch17[62]'(by decide), batch28[2]'(by decide), batch28[5]'(by decide), batch28[13]'(by decide), batch29[31]'(by decide), batch29[34]'(by decide),
  batch31[39]'(by decide), batch32[34]'(by decide), batch34[46]'(by decide), batch36[16]'(by decide), batch38[58]'(by decide), batch41[54]'(by decide),
  batch44[42]'(by decide), batch47[28]'(by decide), batch50[8]'(by decide), batch50[10]'(by decide), batch53[52]'(by decide), batch55[44]'(by decide),
  batch55[45]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys645.contains
  exactCore := true

private def localIndex645 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4434152149583, 3, [3, 4, 8, 9], 21⟩,
  ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩,
  ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4441668338279, 3, [3, 7, 8, 9], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩,
  ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4434152157775, 3, [2, 3, 4, 8], 33⟩, ⟨4434152178279, 3, [3, 7, 8, 9], 25⟩, ⟨4434152182359, 3, [3, 4, 5, 8], 35⟩, ⟨4433078960743, 3, [3, 5, 7, 8], 31⟩, ⟨4433078964775, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433632055887, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩, ⟨4435225891343, 3, [2, 4, 7, 8], 32⟩, ⟨4437373403751, 3, [3, 5, 7, 8], 41⟩, ⟨4441668342351, 3, [3, 4, 6, 7], 33⟩, ⟨4450258276943, 3, [3, 4, 7, 8], 33⟩,
  ⟨4433615311535, 3, [3, 4, 5, 8], 35⟩, ⟨4433078440559, 3, [3, 4, 5, 8], 39⟩, ⟨4434219258511, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩,
  ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound645 : checkSeedIndex localPlan645 localIndex645 = true :=
  index_of_summary_map localPlan645 (by decide +kernel)

private def localTags645 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 392995348109846653184345083634077880647947807794850168863, 392995340802338466508598868218302242057073870116837855258, 393857390096042279937789170380802286699746809463072493594,
  3065036388862362857052744223633632370134420636576059405, 3448164658741251202907454147190369286984227725756203041, 3160818821781020209192441317201778839211117038203699237, 3256601346131335654495754792094208521307304064283050018,
  395964580234255621305484221863774441931910042098837291044, 478910702594063286672358279306543780210158844554514469, 3448164658739854662753715032651046163324459491512877102, 2496322347983836538685855395979393739444171106723237920,
  392995340802338466529830492615639209956697333965090979871, 1245159934552329379953360608383586772429999630765723674, 395006729507711846987970853061958361129157494778677624850, 395868806570058279895700186400002760787807946880787681307,
  478910702594044550103317488852441453003185139265638419, 3448164658739854662753715032651046163324459491512877102, 2496322347983836538685855395979393739444171106723237920, 392995340802338466529830492615639209956697333965090979871,
  1245159934552329379953360608383586772429999630765723674, 392899530601001601836893107455408693406285492614484656146, 393282718882921735512913372660147176117251456058414075909, 5625290284283019263920476590083
]

private theorem localCoverage645 :
    indexedCliqueCoverage localPlan645 localIndex645 4434152182343 35184088773631 localTags645 = true := by decide +kernel

theorem localCovered645 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152182343 x) (upper : packedSubset x 35184088773631)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan645 localIndex645 localIndexSound645
    localCoverage645 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows645 kept (equal rfl ▸ correct) noClique absent

private def localKeys646 : List Nat := []

private def localRows646 : List SemanticReceipt := []

private theorem alignedRows646 :
    localRows646.map SemanticReceipt.core = localKeys646.map (fun c => c % 2^36) := by rfl

private def localPlan646 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[27]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[14]'(by decide), batch2[47]'(by decide),
  batch3[59]'(by decide), batch5[62]'(by decide), batch6[62]'(by decide), batch7[61]'(by decide), batch8[44]'(by decide), batch8[46]'(by decide),
  batch8[49]'(by decide), batch8[58]'(by decide), batch8[59]'(by decide), batch9[11]'(by decide), batch9[26]'(by decide), batch10[1]'(by decide),
  batch10[42]'(by decide), batch11[10]'(by decide), batch12[5]'(by decide), batch12[15]'(by decide), batch16[1]'(by decide), batch16[2]'(by decide),
  batch16[57]'(by decide), batch17[51]'(by decide), batch17[57]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch20[11]'(by decide),
  batch20[12]'(by decide), batch20[54]'(by decide), batch24[51]'(by decide), batch25[42]'(by decide), batch28[12]'(by decide), batch28[13]'(by decide),
  batch28[15]'(by decide), batch28[17]'(by decide), batch28[25]'(by decide), batch29[11]'(by decide), batch29[27]'(by decide), batch32[36]'(by decide),
  batch32[42]'(by decide), batch34[26]'(by decide), batch34[27]'(by decide), batch35[53]'(by decide), batch36[18]'(by decide), batch37[17]'(by decide),
  batch37[39]'(by decide), batch38[60]'(by decide), batch39[2]'(by decide), batch40[51]'(by decide), batch42[3]'(by decide), batch42[4]'(by decide),
  batch44[37]'(by decide), batch47[28]'(by decide), batch47[29]'(by decide), batch47[30]'(by decide), batch47[31]'(by decide), batch47[50]'(by decide),
  batch49[46]'(by decide), batch50[10]'(by decide), batch52[26]'(by decide), batch53[52]'(by decide), batch53[53]'(by decide), batch55[44]'(by decide),
  batch55[45]'(by decide), batch55[53]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys646.contains
  exactCore := true

private def localIndex646 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533126904335, 2, [5, 7, 8, 9], 16⟩, ⟨4433615276879, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615538759, 3, [3, 5, 7, 8], 47⟩, ⟨4433632053839, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433648831055, 3, [3, 5, 6, 8], 35⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4434152149583, 3, [3, 4, 8, 9], 21⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152182287, 3, [3, 7, 8, 9], 21⟩, ⟨4434152182295, 3, [3, 7, 8, 9], 36⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4450795145807, 3, [3, 4, 7, 8], 33⟩, ⟨4450795145999, 3, [3, 4, 7, 8], 31⟩,
  ⟨4450862254607, 3, [4, 6, 7, 8], 28⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4433615317519, 3, [3, 4, 6, 7], 35⟩,
  ⟨4433615317527, 3, [3, 4, 7, 8], 39⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩, ⟨4433648865815, 3, [3, 6, 7, 8], 39⟩, ⟨4433078440495, 3, [3, 7, 8, 9], 39⟩, ⟨4434152182359, 3, [3, 4, 5, 8], 35⟩,
  ⟨4434152182551, 3, [3, 4, 5, 8], 35⟩, ⟨4434152180263, 3, [3, 7, 8, 9], 36⟩, ⟨4433078448679, 3, [3, 4, 7, 8], 39⟩, ⟨4433078702607, 3, [3, 4, 7, 8], 41⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433111994895, 3, [3, 6, 7, 8], 39⟩, ⟨4435762760263, 3, [3, 6, 7], 28⟩, ⟨4435762760207, 3, [1, 4, 7, 8], 32⟩, ⟨4437910276631, 3, [3, 5, 7, 8], 43⟩, ⟨4437373407783, 3, [3, 5, 7, 8], 43⟩, ⟨4442205211215, 3, [3, 4, 6, 7], 33⟩,
  ⟨4442205245975, 3, [3, 4, 7, 8], 41⟩, ⟨4441668342543, 3, [3, 4, 7, 8], 33⟩, ⟨4441668375055, 3, [3, 4, 6, 7], 33⟩, ⟨4450795178519, 3, [0, 3, 7, 8], 31⟩, ⟨4450258309647, 3, [3, 4, 7, 8], 29⟩, ⟨4450258309671, 3, [0, 3, 7, 8], 31⟩,
  ⟨4433615309431, 3, [3, 4, 5, 8], 39⟩, ⟨4433078440559, 3, [3, 4, 5, 8], 39⟩, ⟨4433078440751, 3, [3, 4, 5, 8], 39⟩, ⟨4434152180327, 3, [3, 4, 5, 8], 35⟩, ⟨4434152180519, 3, [3, 4, 5, 8], 35⟩, ⟨4433615571495, 3, [3, 4, 7, 8], 41⟩,
  ⟨4433111992871, 3, [3, 6, 7, 8], 39⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩, ⟨4442205243943, 3, [3, 4, 7, 8], 41⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩,
  ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4433615309407, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound646 : checkSeedIndex localPlan646 localIndex646 = true :=
  index_of_summary_map localPlan646 (by decide +kernel)

private def localTags646 : Array Nat :=
  #[
  1819864762097640316148803026286215821652746758926434316, 398263342544206013192870964022445080981700277796876124184, 1724076483998945524202074110706765306315793678887882798, 397209674400540150870409643365850287514678320601394315283,
  1245159934552328359199721189018196778858665774901170224, 393564065164984502077479895523050958281341907550248042514, 392612284237028248070308984074596220362348983316276383747, 393564066626508440834151270567842160003751280752108769305,
  393564068088032379250545470988553508905368803124585893953, 395102550030124892364554780229043591036497478906477088832, 395575464100824742042487687249186629479200612031493439501, 484933642989555796990104704196280035213233458607558658,
  1724076483106915375968097586217058283195502211469606957, 394527843741498876405259899291033457195603073451368644627, 393953181298816791011151635117470422650432870648180183089, 766258003219097068497779313274281321189556685433147393,
  2298771080231360411963249405684426702952171228792881155, 392612284236961345834713392205171613206373032494922072089, 398646481044615871562078188310549036143376506810573131801, 3639730985919905678927973802494241246966478855003181059,
  3543948553069548485038894562188077860129497343018532903, 396539276292168075764043886764079870582010488818286133286, 478910702594063265467017909064814818230965895185240072, 2394559359065967566777140790246541867041726243110715438,
  3256601346287434405510112819887462072300925982057889818, 393474225288400845025517026021287632560006703908206739492, 8081326978264440736897177030711
]

private theorem localCoverage646 :
    indexedCliqueCoverage localPlan646 localIndex646 4434152180231 35184088775679 localTags646 = true := by decide +kernel

theorem localCovered646 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152180231 x) (upper : packedSubset x 35184088775679)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan646 localIndex646 localIndexSound646
    localCoverage646 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows646 kept (equal rfl ▸ correct) noClique absent

private def localKeys647 : List Nat := [4434152179215, 4438447146511, 4451332048399]

private def localRows647 : List SemanticReceipt := [(ofCompact SevenBitmap.row467 SevenBitmap.bank467 SevenBitmap.checked467), (ofCompact SevenBitmap.row925 SevenBitmap.bank925 SevenBitmap.checked925), (ofCompact SevenBitmap.row1197 SevenBitmap.bank1197 SevenBitmap.checked1197)]

private theorem alignedRows647 :
    localRows647.map SemanticReceipt.core = localKeys647.map (fun c => c % 2^36) := by rfl

private def localPlan647 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[1]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide),
  batch2[9]'(by decide), batch2[22]'(by decide), batch4[14]'(by decide), batch7[61]'(by decide), batch8[7]'(by decide), batch8[49]'(by decide),
  batch8[55]'(by decide), batch8[57]'(by decide), batch9[11]'(by decide), batch9[13]'(by decide), batch9[23]'(by decide), batch9[24]'(by decide),
  batch9[28]'(by decide), batch10[1]'(by decide), batch10[10]'(by decide), batch10[15]'(by decide), batch10[24]'(by decide), batch10[41]'(by decide),
  batch10[42]'(by decide), batch11[10]'(by decide), batch12[5]'(by decide), batch12[15]'(by decide), batch13[57]'(by decide), batch14[41]'(by decide),
  batch15[15]'(by decide), batch16[51]'(by decide), batch16[52]'(by decide), batch17[2]'(by decide), batch17[52]'(by decide), batch17[53]'(by decide),
  batch17[55]'(by decide), batch17[57]'(by decide), batch17[58]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide), batch18[1]'(by decide),
  batch18[3]'(by decide), batch18[14]'(by decide), batch18[16]'(by decide), batch18[34]'(by decide), batch18[55]'(by decide), batch26[12]'(by decide),
  batch28[1]'(by decide), batch28[7]'(by decide), batch28[8]'(by decide), batch28[10]'(by decide), batch28[11]'(by decide), batch28[21]'(by decide),
  batch28[22]'(by decide), batch29[9]'(by decide), batch29[10]'(by decide), batch29[50]'(by decide), batch31[38]'(by decide), batch31[43]'(by decide),
  batch31[50]'(by decide), batch31[51]'(by decide), batch32[0]'(by decide), batch32[33]'(by decide), batch32[40]'(by decide), batch32[41]'(by decide),
  batch32[51]'(by decide), batch32[57]'(by decide), batch33[29]'(by decide), batch33[42]'(by decide), batch33[47]'(by decide), batch34[23]'(by decide),
  batch34[51]'(by decide), batch34[54]'(by decide), batch34[60]'(by decide), batch35[12]'(by decide), batch35[20]'(by decide), batch35[31]'(by decide),
  batch36[17]'(by decide), batch36[28]'(by decide), batch36[47]'(by decide), batch36[48]'(by decide), batch38[4]'(by decide), batch39[1]'(by decide),
  batch39[16]'(by decide), batch39[30]'(by decide), batch39[49]'(by decide), batch40[12]'(by decide), batch40[13]'(by decide), batch42[2]'(by decide),
  batch42[5]'(by decide), batch42[60]'(by decide), batch43[19]'(by decide), batch44[1]'(by decide), batch47[26]'(by decide), batch50[14]'(by decide),
  batch50[47]'(by decide), batch51[21]'(by decide), batch51[46]'(by decide), batch51[58]'(by decide), batch52[18]'(by decide), batch53[36]'(by decide),
  batch53[44]'(by decide), batch53[53]'(by decide), batch55[44]'(by decide), batch55[45]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys647.contains
  exactCore := true

private def localIndex647 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩,
  ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4433078437415, 3, [4, 5, 8, 9], 15⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4434152670735, 3, [3, 5, 7, 9], 23⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434152677903, 3, [2, 3, 4, 5], 35⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩, ⟨4434185732623, 3, [3, 4, 5, 9], 27⟩, ⟨4434219287055, 3, [3, 7, 8, 9], 21⟩,
  ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437910503951, 3, [2, 7, 8, 9], 27⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩,
  ⟨4442205241871, 3, [3, 4, 7, 9], 17⟩, ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502334759439, 3, [3, 4, 7, 8], 23⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4502871623183, 3, [3, 4, 7, 9], 21⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩,
  ⟨4519514620431, 2, [1, 3, 7, 8, 9], 20⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨4707956311591, 2, [3, 4, 7, 8, 9], 19⟩, ⟨5533126903311, 2, [3, 5, 7, 8, 9], 17⟩, ⟨22025801319951, 3, [3, 4, 7, 9], 19⟩, ⟨4433648862743, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434152154919, 3, [0, 3, 4, 8], 33⟩, ⟨4433078437423, 3, [4, 5, 8, 9], 27⟩, ⟨4433615308343, 3, [4, 5, 8, 9], 27⟩, ⟨4434152179479, 3, [3, 4, 5, 8], 35⟩, ⟨4433078437671, 3, [3, 4, 5, 8], 27⟩, ⟨4434152187407, 3, [3, 4, 7, 9], 29⟩,
  ⟨4434152187431, 3, [3, 4, 6, 7], 43⟩, ⟨4434152441359, 3, [4, 5, 7, 9], 17⟩, ⟨4433078699559, 3, [4, 5, 7, 8], 41⟩, ⟨4434152932879, 3, [3, 4, 5, 7], 43⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4434168931855, 3, [2, 4, 6, 8], 31⟩,
  ⟨4433632085511, 3, [4, 5, 8, 9], 15⟩, ⟨4433095214631, 3, [4, 5, 6, 8], 27⟩, ⟨4433632577031, 3, [3, 4, 6, 8], 31⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4434185708047, 3, [4, 5, 6, 8], 31⟩, ⟨4433111991847, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433649123855, 3, [3, 5, 6, 7], 31⟩, ⟨4433649354255, 3, [3, 5, 7, 8], 33⟩, ⟨4433665638927, 3, [3, 6, 7, 8], 31⟩, ⟨4433682424335, 2, [3, 4, 6, 7, 8], 27⟩, ⟨4433682908687, 2, [3, 5, 6, 7, 8], 27⟩, ⟨4433715970575, 3, [3, 6, 7, 8], 31⟩,
  ⟨4435762767375, 3, [1, 4, 6, 7], 30⟩, ⟨4435762791951, 3, [3, 6, 7], 26⟩, ⟨4436299892231, 3, [2, 4, 7], 28⟩, ⟨4435779536399, 2, [1, 4, 6, 7, 8], 26⟩, ⟨4436333184527, 3, [2, 4, 7], 28⟩, ⟨4435829868047, 3, [1, 4, 6, 7], 30⟩,
  ⟨4437910275623, 3, [3, 5, 6, 7], 27⟩, ⟨4437910767119, 3, [3, 5, 6, 7], 35⟩, ⟨4437943796495, 3, [1, 3, 5, 8], 27⟩, ⟨4437943797263, 3, [2, 3, 5, 8], 39⟩, ⟨4442205242903, 3, [3, 4, 6, 7], 33⟩, ⟨4441668372007, 3, [3, 4, 6, 7], 33⟩,
  ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4442221987343, 3, [4, 6, 7, 8], 31⟩, ⟨4442272350735, 3, [3, 4, 6, 7], 29⟩, ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩, ⟨4446500177423, 3, [2, 3, 6, 7], 26⟩, ⟨4450258306599, 3, [4, 5, 7, 8], 31⟩,
  ⟨4451332055567, 3, [2, 3, 4, 7], 27⟩, ⟨4450862285327, 2, [2, 3, 6, 7, 8], 23⟩, ⟨4455090112015, 3, [2, 3, 7, 9], 27⟩, ⟨4519514882575, 3, [1, 5, 7, 8], 27⟩, ⟨4433078437679, 3, [3, 4, 5, 8], 39⟩, ⟨4433682416399, 3, [3, 6, 7, 8], 31⟩,
  ⟨4434236064271, 3, [3, 6, 7, 8], 31⟩, ⟨4435762791951, 3, [1, 3, 7], 35⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4437927052807, 3, [5, 6, 7, 8], 31⟩, ⟨4442205251087, 3, [3, 4, 6, 7], 29⟩, ⟨4459385112079, 3, [1, 3, 6, 7], 26⟩,
  ⟨4502871885319, 3, [3, 7, 8, 9], 25⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound647 : checkSeedIndex localPlan647 localIndex647 = true :=
  index_of_summary_map localPlan647 (by decide +kernel)

private def localTags647 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 104790387917891889365664432440228730546077243835844460576, 398550643075128417360680850286116547267842131121895048263, 1724076483998945524285150622731030320460553886174412825,
  400849351310899463736157819988427557683588167030795665427, 396826563669085125134748661039009901423763699085725274194, 2969248110027757063383897408405693854016615889721888776, 4501769958324537076477600872235381652551101162167795744,
  3543948644615503001674272841095806883619838263391359022, 402190350608892292586537998451860265316204794128898654246, 3927078284404075429324747538668299521089317564171030532, 3543948553069548485319280097853823196059632738082230302,
  402190350608892292586537998451860265316204794128898654246, 3256601254607680160561159742779247512099615643428589572, 3639730985919905678928302604392971076486248247712874532, 3256601254607680139049472986415279560599350457148117015,
  399125404902242491477004709033835275836182651687593705508, 3927078284404075429324747538668223777602414632341471257, 395289686545797581715422239870549652525765417212559753259, 3256601254607680139049144342970456409910315020298948693,
  398263363006745406937445157328807726336069903062282534948, 3735513418747962489246745536482261419576510792636825619, 3454164215843703493642215252319289822340726333123395624, 402381997386322857378642852045047199781003879192696586277,
  400370504913953750330969016816850153459287703378571628546, 3065036388862362857052744223633708740812047281849765962, 397976015708305831531635168269137614403642431847673233441, 3256601254607680139049144342970379946981235082678308882,
  2969248110029164832829783984317908327780030368474791972, 383128271126346467538572354176325758601141216224153661, 397880233274496535785861813144046877124390957848795676677, 2490341791983227017628437837893517659919325969343516689,
  395868758249448909492065396116912325760491236818950291487, 2969248202934056059223165252762737536715975234798293025, 395389888559976956980004200410036190153489142518950985760, 3448164658739854662753715032651046164477398816208326736,
  401328272243136625850393792933672928209185364183833841676, 270854717445
]

private theorem localCoverage647 :
    indexedCliqueCoverage localPlan647 localIndex647 4434152179207 35184088770367 localTags647 = true := by decide +kernel

theorem localCovered647 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152179207 x) (upper : packedSubset x 35184088770367)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan647 localIndex647 localIndexSound647
    localCoverage647 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows647 kept (equal rfl ▸ correct) noClique absent

private def localKeys648 : List Nat := []

private def localRows648 : List SemanticReceipt := []

private theorem alignedRows648 :
    localRows648.map SemanticReceipt.core = localKeys648.map (fun c => c % 2^36) := by rfl

private def localPlan648 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch8[10]'(by decide), batch8[55]'(by decide), batch9[21]'(by decide), batch13[31]'(by decide),
  batch28[10]'(by decide), batch32[57]'(by decide), batch34[23]'(by decide), batch36[28]'(by decide), batch47[26]'(by decide), batch47[27]'(by decide),
  batch50[14]'(by decide), batch56[53]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys648.contains
  exactCore := true

private def localIndex648 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4433682907791, 3, [3, 5, 6, 8], 33⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4434152669967, 3, [3, 4, 5, 9], 25⟩, ⟨4437943796367, 3, [1, 3, 5, 8], 39⟩,
  ⟨4434152179479, 3, [3, 4, 5, 8], 35⟩, ⟨4433649354255, 3, [3, 5, 7, 8], 33⟩, ⟨4433715970575, 3, [3, 6, 7, 8], 31⟩, ⟨4437910767119, 3, [3, 5, 6, 7], 35⟩, ⟨4433078437679, 3, [3, 4, 5, 8], 39⟩, ⟨4434152179367, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433682416399, 3, [3, 6, 7, 8], 31⟩, ⟨4442205733391, 3, [1, 5, 7], 30⟩
]

private theorem localIndexSound648 : checkSeedIndex localPlan648 localIndex648 = true :=
  index_of_summary_map localPlan648 (by decide +kernel)

private def localTags648 : Array Nat :=
  #[
  1724076483106915375843479213257559335272928964265181192, 392899540922254796046604566662076193358368512604250832915, 3160818821779622329114896635072591760914235201253802018, 392707984825587590976818808653359088767510153421098582050,
  392995326187322093199569686181453914893091860369213886478, 4310151107895557142853437465620351828598061744174338054, 78
]

private theorem localCoverage648 :
    indexedCliqueCoverage localPlan648 localIndex648 4434152179335 35184088770495 localTags648 = true := by decide +kernel

theorem localCovered648 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152179335 x) (upper : packedSubset x 35184088770495)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan648 localIndex648 localIndexSound648
    localCoverage648 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows648 kept (equal rfl ▸ correct) noClique absent

private def localKeys649 : List Nat := [4434152179279, 4451332048463]

private def localRows649 : List SemanticReceipt := [(ofCompact SevenBitmap.row468 SevenBitmap.bank468 SevenBitmap.checked468), (ofCompact SevenBitmap.row1198 SevenBitmap.bank1198 SevenBitmap.checked1198)]

private theorem alignedRows649 :
    localRows649.map SemanticReceipt.core = localKeys649.map (fun c => c % 2^36) := by rfl

private def localPlan649 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[54]'(by decide), batch2[6]'(by decide), batch8[49]'(by decide), batch8[55]'(by decide), batch9[9]'(by decide), batch10[1]'(by decide),
  batch10[15]'(by decide), batch10[24]'(by decide), batch10[41]'(by decide), batch12[5]'(by decide), batch13[52]'(by decide), batch15[13]'(by decide),
  batch16[52]'(by decide), batch17[2]'(by decide), batch17[55]'(by decide), batch17[56]'(by decide), batch17[57]'(by decide), batch17[62]'(by decide),
  batch18[0]'(by decide), batch18[1]'(by decide), batch18[3]'(by decide), batch18[14]'(by decide), batch18[33]'(by decide), batch18[34]'(by decide),
  batch18[53]'(by decide), batch21[32]'(by decide), batch28[9]'(by decide), batch31[37]'(by decide), batch34[23]'(by decide), batch35[20]'(by decide),
  batch35[29]'(by decide), batch36[48]'(by decide), batch39[49]'(by decide), batch40[12]'(by decide), batch40[13]'(by decide), batch42[51]'(by decide),
  batch50[14]'(by decide), batch51[21]'(by decide), batch51[50]'(by decide), batch52[16]'(by decide), batch53[28]'(by decide), batch53[36]'(by decide),
  batch53[52]'(by decide), batch55[44]'(by decide), batch55[45]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys649.contains
  exactCore := true

private def localIndex649 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩, ⟨4434185732623, 3, [3, 4, 5, 9], 27⟩, ⟨4434219287055, 3, [3, 7, 8, 9], 21⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4437373371151, 3, [3, 7, 8, 9], 27⟩, ⟨4441668338447, 3, [3, 7, 8, 9], 31⟩,
  ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4502871622223, 3, [3, 4, 7, 9], 21⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩,
  ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4519514620431, 2, [1, 3, 7, 8, 9], 20⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨5533126902351, 3, [5, 8, 9], 19⟩, ⟨5533126903311, 2, [3, 5, 7, 8, 9], 17⟩,
  ⟨22025801318991, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4433615308375, 3, [3, 4, 5, 8], 35⟩, ⟨4433078437479, 3, [3, 4, 5, 8], 35⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433715970575, 3, [3, 6, 7, 8], 31⟩, ⟨4436333184527, 3, [2, 4, 7], 28⟩,
  ⟨4435829867087, 2, [2, 3, 4, 5, 6], 26⟩, ⟨4437943797263, 3, [2, 3, 5, 8], 39⟩, ⟨4442272350735, 3, [3, 4, 6, 7], 29⟩, ⟨4446500176655, 3, [1, 3, 7, 8], 35⟩, ⟨4446500177423, 3, [2, 3, 6, 7], 26⟩, ⟨4450862252623, 2, [3, 4, 5, 6, 7], 23⟩,
  ⟨4433682416399, 3, [3, 6, 7, 8], 31⟩, ⟨4435762791951, 3, [1, 3, 7], 35⟩, ⟨4437910275663, 3, [3, 4, 5, 9], 21⟩, ⟨4442205242959, 3, [3, 4, 7, 9], 21⟩, ⟨4455090143823, 3, [1, 3, 5, 7], 25⟩, ⟨4459385112079, 3, [1, 3, 6, 7], 26⟩,
  ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩
]

private theorem localIndexSound649 : checkSeedIndex localPlan649 localIndex649 = true :=
  index_of_summary_map localPlan649 (by decide +kernel)

private def localTags649 : Array Nat :=
  #[
  1724076483106915375910979785471974722822863758438170631, 3735513418747962489246745536482261419576510792636825619, 392324846326157577369031801556972612186064731942108594216, 4118641688536249953008549040916034854676243577647267877,
  394336274400619802253160473856018815813739560521908027436, 3448164658741251543075588318896037989144953812479639586, 3160818821781019868878920535871854490029764369550016549, 3256601345952927651156192382057123018231245635825434658,
  395198320771675769334178210317885621839626443425625473060, 392989377875614941265827688671303970561118695445554462746, 4310151108117206527927627200944737837871294104531111950, 1819864762097626364566893158275316373911553593575669823,
  3262558426269865578069243039133322553729907197715480600, 393186921835300310803887355308856470077497213699853320228, 3448164749616779039396149224850890682807553427334893604, 484929257659517232184973230482765507070032630621540358,
  1309731495641694933017
]

private theorem localCoverage649 :
    indexedCliqueCoverage localPlan649 localIndex649 4434152179271 35184088770559 localTags649 = true := by decide +kernel

theorem localCovered649 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152179271 x) (upper : packedSubset x 35184088770559)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan649 localIndex649 localIndexSound649
    localCoverage649 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows649 kept (equal rfl ▸ correct) noClique absent

private def localKeys650 : List Nat := []

private def localRows650 : List SemanticReceipt := []

private theorem alignedRows650 :
    localRows650.map SemanticReceipt.core = localKeys650.map (fun c => c % 2^36) := by rfl

private def localPlan650 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[8]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch1[4]'(by decide),
  batch1[21]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch4[14]'(by decide),
  batch4[15]'(by decide), batch7[2]'(by decide), batch7[61]'(by decide), batch8[44]'(by decide), batch8[46]'(by decide), batch8[49]'(by decide),
  batch8[58]'(by decide), batch8[59]'(by decide), batch9[9]'(by decide), batch9[11]'(by decide), batch9[13]'(by decide), batch9[24]'(by decide),
  batch9[25]'(by decide), batch10[1]'(by decide), batch10[42]'(by decide), batch11[10]'(by decide), batch12[5]'(by decide), batch12[15]'(by decide),
  batch14[24]'(by decide), batch17[2]'(by decide), batch17[51]'(by decide), batch17[57]'(by decide), batch17[62]'(by decide), batch18[0]'(by decide),
  batch18[34]'(by decide), batch20[54]'(by decide), batch21[32]'(by decide), batch25[42]'(by decide), batch28[7]'(by decide), batch28[9]'(by decide),
  batch28[10]'(by decide), batch28[11]'(by decide), batch28[14]'(by decide), batch28[16]'(by decide), batch28[20]'(by decide), batch28[22]'(by decide),
  batch28[23]'(by decide), batch28[24]'(by decide), batch29[10]'(by decide), batch29[11]'(by decide), batch31[37]'(by decide), batch31[38]'(by decide),
  batch31[52]'(by decide), batch32[33]'(by decide), batch32[34]'(by decide), batch32[36]'(by decide), batch32[41]'(by decide), batch32[42]'(by decide),
  batch34[46]'(by decide), batch35[54]'(by decide), batch36[17]'(by decide), batch37[39]'(by decide), batch38[58]'(by decide), batch38[60]'(by decide),
  batch39[1]'(by decide), batch39[2]'(by decide), batch40[52]'(by decide), batch41[54]'(by decide), batch42[2]'(by decide), batch42[3]'(by decide),
  batch44[42]'(by decide), batch47[26]'(by decide), batch47[27]'(by decide), batch47[28]'(by decide), batch50[8]'(by decide), batch50[10]'(by decide),
  batch53[52]'(by decide), batch53[53]'(by decide), batch55[44]'(by decide), batch55[45]'(by decide), batch55[57]'(by decide), batch55[58]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys650.contains
  exactCore := true

private def localIndex650 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615278735, 3, [3, 4, 8, 9], 24⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4437910241935, 3, [3, 7, 8, 9], 27⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433615803023, 3, [3, 4, 5, 8], 35⟩, ⟨4433648833167, 3, [3, 5, 6, 8], 35⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4434152149583, 3, [3, 4, 8, 9], 21⟩, ⟨4433078407951, 3, [3, 4, 8, 9], 27⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152182287, 3, [3, 7, 8, 9], 21⟩, ⟨4434152182295, 3, [3, 7, 8, 9], 36⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩,
  ⟨4442205213327, 3, [3, 4, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4502401860111, 2, [1, 3, 4, 6, 8], 21⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩,
  ⟨5533126903311, 2, [3, 5, 7, 8, 9], 17⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩, ⟨4433615308375, 3, [3, 4, 5, 8], 35⟩, ⟨4433648865815, 3, [3, 6, 7, 8], 39⟩, ⟨4433078437423, 3, [4, 5, 8, 9], 27⟩, ⟨4433078437479, 3, [3, 4, 5, 8], 35⟩,
  ⟨4434152179479, 3, [3, 4, 5, 8], 35⟩, ⟨4433078437671, 3, [3, 4, 5, 8], 27⟩, ⟨4434152182423, 3, [3, 4, 5, 8], 35⟩, ⟨4433078441511, 3, [3, 7, 8, 9], 27⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4434152187431, 3, [3, 4, 6, 7], 43⟩,
  ⟨4433078448655, 3, [3, 4, 6, 7], 35⟩, ⟨4434152190487, 3, [3, 4, 7, 8], 51⟩, ⟨4433078699559, 3, [4, 5, 7, 8], 41⟩, ⟨4433078702607, 3, [3, 4, 7, 8], 41⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩,
  ⟨4433095217671, 3, [3, 4, 6, 8], 39⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962383, 3, [3, 5, 6, 8], 35⟩, ⟨4433111991847, 3, [3, 6, 7, 8], 39⟩, ⟨4433111994895, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435225891343, 3, [2, 4, 7, 8], 32⟩, ⟨4436836536855, 3, [3, 5, 8], 27⟩, ⟨4437910275623, 3, [3, 5, 6, 7], 27⟩, ⟨4442205245975, 3, [3, 4, 7, 8], 41⟩, ⟨4441668342351, 3, [3, 4, 6, 7], 33⟩, ⟨4441668342543, 3, [3, 4, 7, 8], 33⟩,
  ⟨4441668372007, 3, [3, 4, 6, 7], 33⟩, ⟨4441668375055, 3, [3, 4, 6, 7], 33⟩, ⟨4450795180567, 3, [4, 5, 7, 8], 39⟩, ⟨4450258276943, 3, [3, 4, 7, 8], 33⟩, ⟨4450258306599, 3, [4, 5, 7, 8], 31⟩, ⟨4450258309647, 3, [3, 4, 7, 8], 29⟩,
  ⟨4433615311535, 3, [3, 4, 5, 8], 35⟩, ⟨4433078437679, 3, [3, 4, 5, 8], 39⟩, ⟨4434152179367, 3, [3, 4, 5, 8], 35⟩, ⟨4433078440559, 3, [3, 4, 5, 8], 39⟩, ⟨4434219258511, 3, [3, 4, 6, 8], 31⟩, ⟨4434219258639, 3, [3, 4, 6, 8], 31⟩,
  ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708560290319, 2, [5, 6, 7, 8, 9], 22⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4433615308471, 3, [3, 4, 5, 8], 39⟩, ⟨4433615308447, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound650 : checkSeedIndex localPlan650 localIndex650 = true :=
  index_of_summary_map localPlan650 (by decide +kernel)

private def localTags650 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 395102583646112112343784986691583929516323326904766496794, 2394559359065967566777140795250285760636340205300355098, 394911020241935335989380216666544735250991253011400949786,
  2490341791983227017628437842898546719718912126068658190, 393665817923881528849809019616701896895079526794436542495, 2394559359065967566777140790246541737915098295052931111, 398742273708425088606866673790457240958033809588640219162,
  398071801064159449456636780349160269031449135484286140449, 399125340594587112341640461439344370430102705907869679647, 395581412504859774900437360236191368958999976381631238211, 2298771080231360433454494345424076616391150953956577351,
  398263361545243739661491126536145685411200964153122095129, 2298771080231360411963577331067206504305582963208884253, 398167576189390105062087573467135818951259829958348505113, 4405931987586821124263505005452555173959109929637646363,
  397401316726007440555660023587807294637228609957576966157, 2490341791983227017628437837893517659916792685963644951, 3448164658741259709914704518988853961982407454842945567, 399316880614916077626799443151367289878357324568341843984,
  478910794853643691474342431712568806745175314972409861, 392414692047788846272123596505689116787986962591989760013, 399604205991009484738804879238686328409396276444013203464, 478910702594063286729473544785485197933862691467956237,
  2394559359065967566777140790246542383552530631816249390, 392798239859736178771323495395463327438688902860110757914, 766258002685285911022643937704032802848641983177363532, 2298771080231360411963249405688053185263109936964173827,
  393282772958726235899781595200530042809814767507395444761, 400083217536813706056325564819482620338627611457155829792, 3639730985919905678927973802494241560565913384533561354, 3543948553069548485127167332515270710107115786446241831,
  398071796679609936654095698254544074929833501653155119142, 287354608177849532471200267812842988208914386906255416, 1819864762097626364566897674295086041660719737742884868, 395198284233532710475646007183706687293593918004992213016,
  393474222365665202785561295289706015539397770634495918113, 1863142279982495174659
]

private theorem localCoverage650 :
    indexedCliqueCoverage localPlan650 localIndex650 4434152183303 35184088774655 localTags650 = true := by decide +kernel

theorem localCovered650 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152183303 x) (upper : packedSubset x 35184088774655)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan650 localIndex650 localIndexSound650
    localCoverage650 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows650 kept (equal rfl ▸ correct) noClique absent

private def localKeys651 : List Nat := []

private def localRows651 : List SemanticReceipt := []

private theorem alignedRows651 :
    localRows651.map SemanticReceipt.core = localKeys651.map (fun c => c % 2^36) := by rfl

private def localPlan651 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group8_sharedEarTable
  accepted := localKeys651.contains
  exactCore := true

private def localIndex651 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound651 : checkSeedIndex localPlan651 localIndex651 = true :=
  index_of_summary_map localPlan651 (by decide +kernel)

private def localTags651 : Array Nat :=
  #[
  373665103884
]

private theorem localCoverage651 :
    indexedCliqueCoverage localPlan651 localIndex651 4434152181255 35184088776703 localTags651 = true := by decide +kernel

theorem localCovered651 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152181255 x) (upper : packedSubset x 35184088776703)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan651 localIndex651 localIndexSound651
    localCoverage651 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows651 kept (equal rfl ▸ correct) noClique absent

private def localKeys652 : List Nat := [4434152309287, 4434152833575]

private def localRows652 : List SemanticReceipt := [(ofCompact SevenBitmap.row485 SevenBitmap.bank485 SevenBitmap.checked485), (ofCompact SevenBitmap.row546 SevenBitmap.bank546 SevenBitmap.checked546)]

private theorem alignedRows652 :
    localRows652.map SemanticReceipt.core = localKeys652.map (fun c => c % 2^36) := by rfl

private def localPlan652 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch2[1]'(by decide), batch2[9]'(by decide), batch2[22]'(by decide), batch8[61]'(by decide), batch9[16]'(by decide),
  batch10[5]'(by decide), batch10[6]'(by decide), batch10[11]'(by decide), batch10[12]'(by decide), batch10[25]'(by decide), batch10[42]'(by decide),
  batch12[15]'(by decide), batch13[55]'(by decide), batch15[16]'(by decide), batch15[21]'(by decide), batch17[7]'(by decide), batch17[12]'(by decide),
  batch17[13]'(by decide), batch18[19]'(by decide), batch18[21]'(by decide), batch18[63]'(by decide), batch29[13]'(by decide), batch29[28]'(by decide),
  batch29[53]'(by decide), batch32[39]'(by decide), batch32[52]'(by decide), batch32[60]'(by decide), batch33[30]'(by decide), batch36[25]'(by decide),
  batch39[15]'(by decide), batch40[18]'(by decide), batch42[17]'(by decide), batch42[21]'(by decide), batch42[24]'(by decide), batch43[21]'(by decide),
  batch43[50]'(by decide), batch51[48]'(by decide), batch51[60]'(by decide), batch52[40]'(by decide), batch53[49]'(by decide), batch53[55]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys652.contains
  exactCore := true

private def localIndex652 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4570517357095, 3, [0, 7, 8, 9], 21⟩, ⟨4982834217511, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433078444583, 3, [4, 7, 8, 9], 21⟩, ⟨4433078698535, 3, [5, 7, 8, 9], 23⟩,
  ⟨4433095189031, 3, [0, 4, 8, 9], 24⟩, ⟨4434168955431, 3, [4, 5, 8, 9], 23⟩, ⟨4434169184807, 3, [0, 4, 5], 30⟩, ⟨4434169446951, 3, [5, 7, 8, 9], 31⟩, ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437373403687, 3, [5, 7, 8, 9], 31⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450258305575, 3, [5, 7, 8, 9], 21⟩, ⟨4450275050023, 3, [0, 4, 8], 26⟩,
  ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4707956343335, 3, [5, 7, 8, 9], 15⟩, ⟨4707956834855, 3, [3, 5, 7, 9], 21⟩, ⟨22025264480807, 3, [7, 8, 9], 23⟩, ⟨4433078706727, 3, [4, 5, 7, 8], 45⟩, ⟨4434152677927, 3, [1, 3, 4, 5], 33⟩,
  ⟨4434152964647, 3, [3, 4, 5, 7], 33⟩, ⟨4434185708071, 3, [4, 5, 6, 8], 31⟩, ⟨4433112252967, 3, [3, 5, 7, 8], 51⟩, ⟨4433112515111, 3, [3, 5, 7, 8], 35⟩, ⟨4433665638951, 3, [3, 4, 5, 8], 35⟩, ⟨4437373665831, 3, [3, 5, 7], 31⟩,
  ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4445426467367, 3, [5, 7, 8], 26⟩, ⟨4451332153895, 3, [1, 3, 4, 7], 25⟩, ⟨4450258567719, 3, [0, 5, 7, 8], 35⟩, ⟨4450258829863, 3, [5, 7, 8, 9], 23⟩, ⟨4454553272871, 3, [3, 5, 7], 27⟩,
  ⟨4458848240167, 3, [3, 4, 7], 30⟩, ⟨4437373379111, 3, [0, 6, 7], 33⟩, ⟨4437406958119, 3, [3, 5, 7, 8], 45⟩, ⟨4445963436583, 3, [0, 3, 7], 28⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217511, 3, [4, 7, 8, 9], 35⟩
]

private theorem localIndexSound652 : checkSeedIndex localPlan652 localIndex652 = true :=
  index_of_summary_map localPlan652 (by decide +kernel)

private def localTags652 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671292421, 104881762552612692727542174728252698500137614670593064996, 392607801744271195450437882332417763697373397941934493699, 392324865234199816168746209465354575158716231303613714473,
  2969248201060788698302687550068893159020979010437976100, 394048902347415052119251753464831002364534565089579171872, 392324855003688354831329154746021156476409620571813056550, 393953121376044031830008441576098831728589496254810165265,
  3448164658739854662753715032651046164479931833299767327, 392607801744271195429315618711898084904511338874401062949, 393564063703438262937072057729457462824768035948288282665, 3256601254607680139049144347925842293022623650229194752,
  396060327590107743028172449805702560578443402879621857316, 3448164658739854662753715032651046163324477122621935628, 1819864853688181733736048681559542950736542639497154565, 392324903323872616258816585726671533037651664371709444120,
  2490341883350771191561194221625474106452893004046929952, 392324853542186717521611129713332415650920117985863532575, 326266552875211723230915011612689
]

private theorem localCoverage652 :
    indexedCliqueCoverage localPlan652 localIndex652 4434152309255 35184088900135 localTags652 = true := by decide +kernel

theorem localCovered652 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152309255 x) (upper : packedSubset x 35184088900135)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan652 localIndex652 localIndexSound652
    localCoverage652 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows652 kept (equal rfl ▸ correct) noClique absent

private def localKeys653 : List Nat := [4434152309271, 4434152309303, 4434152833559]

private def localRows653 : List SemanticReceipt := [(ofCompact SevenBitmap.row483 SevenBitmap.bank483 SevenBitmap.checked483), (ofCompact SevenBitmap.row487 SevenBitmap.bank487 SevenBitmap.checked487), (ofCompact SevenBitmap.row545 SevenBitmap.bank545 SevenBitmap.checked545)]

private theorem alignedRows653 :
    localRows653.map SemanticReceipt.core = localKeys653.map (fun c => c % 2^36) := by rfl

private def localPlan653 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[3]'(by decide), batch0[43]'(by decide), batch0[62]'(by decide), batch1[25]'(by decide),
  batch1[36]'(by decide), batch1[39]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[55]'(by decide), batch1[59]'(by decide),
  batch2[5]'(by decide), batch2[10]'(by decide), batch2[18]'(by decide), batch2[27]'(by decide), batch3[40]'(by decide), batch4[9]'(by decide),
  batch6[31]'(by decide), batch6[32]'(by decide), batch6[39]'(by decide), batch7[11]'(by decide), batch7[44]'(by decide), batch7[61]'(by decide),
  batch10[6]'(by decide), batch10[8]'(by decide), batch11[10]'(by decide), batch12[57]'(by decide), batch13[39]'(by decide), batch14[37]'(by decide),
  batch15[50]'(by decide), batch16[20]'(by decide), batch17[31]'(by decide), batch18[9]'(by decide), batch18[49]'(by decide), batch20[8]'(by decide),
  batch20[55]'(by decide), batch21[7]'(by decide), batch21[9]'(by decide), batch25[47]'(by decide), batch25[58]'(by decide), batch26[17]'(by decide),
  batch29[53]'(by decide), batch29[55]'(by decide), batch37[53]'(by decide), batch39[17]'(by decide), batch41[6]'(by decide), batch41[12]'(by decide),
  batch42[0]'(by decide), batch42[16]'(by decide), batch43[35]'(by decide), batch43[40]'(by decide), batch51[39]'(by decide), batch52[40]'(by decide),
  batch53[48]'(by decide), batch53[51]'(by decide), batch55[46]'(by decide), batch56[52]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys653.contains
  exactCore := true

private def localIndex653 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4983371088407, 3, [4, 8, 9], 19⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910372887, 3, [5, 7, 8, 9], 31⟩,
  ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054228023, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4571054236183, 2, [3, 4, 7, 8, 9], 19⟩,
  ⟨4588234097175, 2, [0, 3, 7, 8, 9], 19⟩, ⟨5533126902327, 3, [5, 8, 9], 23⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨22025801318967, 3, [7, 8, 9], 19⟩, ⟨4433615315479, 3, [4, 7, 8, 9], 21⟩, ⟨4433615569431, 3, [5, 7, 8, 9], 23⟩,
  ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433632576055, 3, [5, 7, 8, 9], 28⟩, ⟨4433632707095, 3, [5, 7, 8, 9], 28⟩, ⟨4433648861719, 3, [3, 7, 8, 9], 33⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩,
  ⟨4434168955431, 3, [4, 5, 8, 9], 23⟩, ⟨4434169053719, 3, [4, 5, 8, 9], 23⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437910635031, 3, [2, 5, 7, 8], 43⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4442205241879, 3, [3, 4, 7, 9], 29⟩,
  ⟨4445426565655, 3, [5, 7, 8], 26⟩, ⟨4450795176471, 3, [5, 7, 8, 9], 21⟩, ⟨4455090242071, 3, [2, 5, 7, 8], 39⟩, ⟨4571054260759, 3, [5, 7, 8, 9], 15⟩, ⟨22025801351703, 3, [7, 8, 9], 23⟩, ⟨4433615315511, 3, [4, 7, 8, 9], 31⟩,
  ⟨4433615577623, 3, [4, 5, 7, 8], 45⟩, ⟨4433615831607, 3, [5, 7, 8, 9], 21⟩, ⟨4433615839767, 3, [4, 5, 7, 8], 49⟩, ⟨4433648968215, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩, ⟨4433649123863, 3, [3, 5, 7, 8], 51⟩,
  ⟨4434152964647, 3, [3, 4, 5, 7], 33⟩, ⟨4434153062935, 3, [3, 4, 5, 7], 31⟩, ⟨4442205471287, 3, [0, 4, 7], 28⟩, ⟨4442742342167, 3, [0, 4, 7], 28⟩, ⟨4450795438615, 3, [0, 5, 7, 8], 35⟩, ⟨4450795700759, 3, [5, 7, 8, 9], 23⟩,
  ⟨4450795176503, 3, [5, 7, 8, 9], 37⟩, ⟨4451332153879, 3, [4, 5, 7, 8], 25⟩, ⟨4459385086519, 3, [0, 4, 6, 7], 27⟩, ⟨4459385111063, 3, [3, 4, 7], 30⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4445963436583, 3, [0, 3, 7], 28⟩,
  ⟨4571054752279, 3, [3, 4, 5, 7], 27⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4709030052375, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4442205733399, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound653 : checkSeedIndex localPlan653 localIndex653 = true :=
  index_of_summary_map localPlan653 (by decide +kernel)

private def localTags653 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 393661360275089860768875878075083841931894422250241523749, 102774549031177372987637916456502525447127381124757655554, 395096559244305534362671630090134123779042966876016021518,
  2496325271076311118775665233998923724257846656253497344, 392324875464711277485113364393754761661431388291838509087, 394713435359087679559661117046414580564567728927415209993, 392324852080685080169523640960643607792338397011278041088,
  3256601254607680139049144342970455561339539745901776904, 102774549031175983955016145185694667951979844646652411940, 3448164658741239633094096164499860934551466701307187214, 3160818821779622307883597637322988104102077653760086021,
  393091092634262367856784810127030413339814897642954293282, 3256601254607680139049144342970379948135300122587828281, 1730106730497711089027264687231158099394549680469770276, 393378458841570690825345239001456857491663010876997763091,
  2400567683731486762953750069925582403655774361416175616, 392606253990398467690035941757830401767858803615150833690, 2298771080231360433392185753153127575914812029994012672, 3927078284404075429324747538668223777602414632341471257,
  3454101369223011253236806617788508010358044109434519595, 392324852080685080169523644367454596311533283155277516848, 392324875464711277463970009597608814505524254373947772960, 2969248110029150540980757977764257622915591548916862985,
  393091092634306969347182193911155827085565949150190698528, 2394559450478117654876383934221775067226590320007446561, 392324859479984528878637925014837938894133798798595391514, 394815227577926773048179712719281417005794494220946374692,
  393091092634574578289564238846091510175066201018325274647, 1825857010378943815724951422081831925400346676527435833, 396539274830175818614852996526054813432110613334515580952, 2969248110027757063383897413392588658761695971927265307,
  397113893429570543994740531814893837782315429445161254944, 392606253990397082379418389884082905437096466221155094580, 395964553926824734574757136596550365553367848998270406656, 4132
]

private theorem localCoverage653 :
    indexedCliqueCoverage localPlan653 localIndex653 4434152309271 35184088900151 localTags653 = true := by decide +kernel

theorem localCovered653 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152309271 x) (upper : packedSubset x 35184088900151)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan653 localIndex653 localIndexSound653
    localCoverage653 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows653 kept (equal rfl ▸ correct) noClique absent

private def localKeys654 : List Nat := [4434152309263, 4434152309295, 4434152833551]

private def localRows654 : List SemanticReceipt := [(ofCompact SevenBitmap.row482 SevenBitmap.bank482 SevenBitmap.checked482), (ofCompact SevenBitmap.row486 SevenBitmap.bank486 SevenBitmap.checked486), (ofCompact SevenBitmap.row544 SevenBitmap.bank544 SevenBitmap.checked544)]

private theorem alignedRows654 :
    localRows654.map SemanticReceipt.core = localKeys654.map (fun c => c % 2^36) := by rfl

private def localPlan654 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[8]'(by decide), batch2[22]'(by decide), batch8[7]'(by decide),
  batch9[7]'(by decide), batch9[17]'(by decide), batch9[28]'(by decide), batch10[4]'(by decide), batch10[6]'(by decide), batch10[7]'(by decide),
  batch10[10]'(by decide), batch10[12]'(by decide), batch10[24]'(by decide), batch10[42]'(by decide), batch10[43]'(by decide), batch12[15]'(by decide),
  batch12[16]'(by decide), batch13[55]'(by decide), batch13[56]'(by decide), batch14[41]'(by decide), batch15[16]'(by decide), batch15[17]'(by decide),
  batch16[51]'(by decide), batch16[52]'(by decide), batch17[8]'(by decide), batch17[52]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide),
  batch17[59]'(by decide), batch18[0]'(by decide), batch18[1]'(by decide), batch18[14]'(by decide), batch18[36]'(by decide), batch18[52]'(by decide),
  batch18[62]'(by decide), batch25[49]'(by decide), batch28[18]'(by decide), batch29[13]'(by decide), batch29[22]'(by decide), batch29[29]'(by decide),
  batch29[52]'(by decide), batch32[51]'(by decide), batch32[59]'(by decide), batch32[60]'(by decide), batch32[61]'(by decide), batch33[29]'(by decide),
  batch36[26]'(by decide), batch36[53]'(by decide), batch39[16]'(by decide), batch40[18]'(by decide), batch40[19]'(by decide), batch41[63]'(by decide),
  batch42[5]'(by decide), batch42[22]'(by decide), batch42[25]'(by decide), batch43[21]'(by decide), batch43[22]'(by decide), batch43[50]'(by decide),
  batch43[51]'(by decide), batch44[0]'(by decide), batch51[46]'(by decide), batch52[39]'(by decide), batch53[53]'(by decide), batch55[38]'(by decide),
  batch56[53]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys654.contains
  exactCore := true

private def localIndex654 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4983371088399, 3, [4, 8, 9], 19⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩,
  ⟨4433078542863, 3, [4, 7, 8, 9], 21⟩, ⟨4433078796815, 3, [5, 7, 8, 9], 23⟩, ⟨4434152677903, 3, [2, 3, 4, 5], 35⟩, ⟨4433632059919, 3, [1, 4, 8, 9], 24⟩, ⟨4434168955431, 3, [4, 5, 8, 9], 23⟩, ⟨4434169053711, 3, [4, 5, 8, 9], 23⟩,
  ⟨4434169184783, 3, [2, 4, 5], 30⟩, ⟨4434169446951, 3, [5, 7, 8, 9], 31⟩, ⟨4434185732623, 3, [3, 4, 5, 9], 27⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩,
  ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437373403687, 3, [5, 7, 8, 9], 31⟩, ⟨4437910372879, 3, [5, 7, 8, 9], 31⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4441668469263, 3, [3, 4, 7, 9], 29⟩,
  ⟨4450811920911, 3, [1, 4, 8], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258403855, 3, [5, 7, 8, 9], 21⟩, ⟨4502334759439, 3, [3, 4, 7, 8], 23⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩,
  ⟨4501798011407, 3, [5, 7, 8, 9], 15⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨5533127033359, 3, [5, 8, 9], 23⟩, ⟨22025801318959, 3, [7, 8, 9], 19⟩,
  ⟨22026338222607, 3, [3, 4, 7, 9], 19⟩, ⟨4433648968207, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433078444591, 3, [4, 7, 8, 9], 31⟩, ⟨4433078706727, 3, [4, 5, 7, 8], 45⟩, ⟨4433078805007, 3, [4, 5, 7, 8], 45⟩, ⟨4433078960687, 3, [5, 7, 8, 9], 21⟩,
  ⟨4434152964623, 3, [3, 4, 5, 7], 31⟩, ⟨4433649123855, 3, [3, 5, 6, 7], 31⟩, ⟨4434186256911, 3, [3, 5, 6, 7], 29⟩, ⟨4433112515111, 3, [3, 5, 7, 8], 35⟩, ⟨4433112613391, 3, [3, 5, 7, 8], 35⟩, ⟨4433665638927, 3, [3, 6, 7, 8], 31⟩,
  ⟨4437910635023, 3, [2, 5, 7, 8], 43⟩, ⟨4437943927311, 3, [3, 5, 7, 8], 33⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩, ⟨4445426467367, 3, [5, 7, 8], 26⟩, ⟨4445426565647, 3, [5, 7, 8], 26⟩, ⟨4450795176495, 3, [5, 7, 8, 9], 25⟩,
  ⟨4451332055567, 3, [2, 3, 4, 7], 27⟩, ⟨4450258665999, 3, [2, 5, 7, 8], 35⟩, ⟨4450258928143, 3, [5, 7, 8, 9], 23⟩, ⟨4454553272871, 3, [3, 5, 7], 27⟩, ⟨4455090242063, 3, [2, 5, 7, 8], 39⟩, ⟨4458848240167, 3, [3, 4, 7], 30⟩,
  ⟨4458848338447, 3, [3, 4, 7], 30⟩, ⟨4518977880591, 3, [2, 5, 7, 8], 31⟩, ⟨4437910249999, 3, [1, 6, 7], 33⟩, ⟨4446500209167, 3, [1, 3, 7], 28⟩, ⟨4983371088399, 3, [4, 7, 8, 9], 35⟩, ⟨4708493705743, 3, [5, 7, 8, 9], 25⟩,
  ⟨4442205733391, 3, [1, 5, 7], 30⟩
]

private theorem localIndexSound654 : checkSeedIndex localPlan654 localIndex654 = true :=
  index_of_summary_map localPlan654 (by decide +kernel)

private def localTags654 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 395577025008414302881533459332516076809392769557101674533, 395773003585352672397573640524142211893678057754804228099, 3262628578013954109930989110733611837763454482061984847,
  394048978346572021212090676205671748151846950019010068516, 3448164749906693831254089514636085591999337574069571600, 3256601254607680139049144347912544238144485862361862158, 3448164658741245758342851388651392315208338488632737828,
  3065036388862362857053070965525259153028563042543013899, 395767042120173999644570287693709562175240863763832897569, 3166789147246473148993330314949915015822109541080761423, 2969248110029157686858539556619525114602186390871736354,
  394234530502567089312634990236455653941351149810141429792, 3065036388862362857052744228619318064585708013409013788, 392803776028339816277537020263080267292641418173655154721, 3256601254607680139049144342970379946981252799677599787,
  398263344006376668115776664032214719825046172872867119140, 106035534698682767141066287143873687544199957732423372818, 396156095408722255079190297495530142309215607827713888280, 3543948553069548463693038366298161444731910337900707853,
  398454832806464557927212765956659362209616476165720440870, 3166844683684259288144565251916909040868822249698824194, 3160818821779622329099320779082406460994507999369494562, 393953192990027056025398486011506176055913195312056107042,
  3262574502431066676801421755971155184103001651255250959, 393953213451027677912866771724244897093462456630183854116, 3639730985919905678927973802494165374348972149928038415, 394138749531262971258987591645813007324968923883901095977,
  3256601254607680139049144347947603031564070851255537664, 398359129361472070912956166177575187799476645611296325668, 3160818821779622307883271846162057882168808954198429713, 393953211990195062937935349105381816353483075534142570530,
  394623588175217459695937279641826462175958456525448876047, 6043400794027986704792104211251411695534249670344738
]

private theorem localCoverage654 :
    indexedCliqueCoverage localPlan654 localIndex654 4434152309263 35184088900143 localTags654 = true := by decide +kernel

theorem localCovered654 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152309263 x) (upper : packedSubset x 35184088900143)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan654 localIndex654 localIndexSound654
    localCoverage654 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows654 kept (equal rfl ▸ correct) noClique absent

private def localKeys655 : List Nat := [4434152309279]

private def localRows655 : List SemanticReceipt := [(ofCompact SevenBitmap.row484 SevenBitmap.bank484 SevenBitmap.checked484)]

private theorem alignedRows655 :
    localRows655.map SemanticReceipt.core = localKeys655.map (fun c => c % 2^36) := by rfl

private def localPlan655 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[43]'(by decide), batch0[62]'(by decide), batch1[25]'(by decide), batch1[36]'(by decide),
  batch1[39]'(by decide), batch1[47]'(by decide), batch1[48]'(by decide), batch1[54]'(by decide), batch2[18]'(by decide), batch4[9]'(by decide),
  batch6[31]'(by decide), batch6[39]'(by decide), batch7[11]'(by decide), batch7[44]'(by decide), batch7[61]'(by decide), batch9[28]'(by decide),
  batch10[7]'(by decide), batch11[10]'(by decide), batch12[57]'(by decide), batch13[39]'(by decide), batch14[37]'(by decide), batch15[50]'(by decide),
  batch17[31]'(by decide), batch18[49]'(by decide), batch20[55]'(by decide), batch25[47]'(by decide), batch25[58]'(by decide), batch26[17]'(by decide),
  batch28[49]'(by decide), batch29[35]'(by decide), batch29[54]'(by decide), batch37[52]'(by decide), batch41[6]'(by decide), batch42[5]'(by decide),
  batch42[7]'(by decide), batch43[40]'(by decide), batch51[39]'(by decide), batch52[39]'(by decide), batch53[51]'(by decide), batch55[38]'(by decide),
  batch56[52]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys655.contains
  exactCore := true

private def localIndex655 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433632059927, 3, [0, 4, 8, 9], 24⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4437910372887, 3, [5, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩,
  ⟨4442221986327, 3, [4, 7, 8, 9], 31⟩, ⟨4450811920919, 3, [0, 4, 8], 26⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨4433615569431, 3, [5, 7, 8, 9], 23⟩,
  ⟨4433632444951, 3, [1, 4, 5, 8], 31⟩, ⟨4433632707095, 3, [5, 7, 8, 9], 28⟩, ⟨4433648861719, 3, [3, 7, 8, 9], 33⟩, ⟨4433665737239, 3, [1, 3, 6, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4434152677903, 3, [2, 3, 4, 5], 35⟩,
  ⟨4434169053711, 3, [4, 5, 8, 9], 23⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4437910635031, 3, [2, 5, 7, 8], 43⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4442205241879, 3, [3, 4, 7, 9], 29⟩, ⟨4445426565655, 3, [5, 7, 8], 26⟩,
  ⟨4455090242071, 3, [2, 5, 7, 8], 39⟩, ⟨22025801351703, 3, [7, 8, 9], 23⟩, ⟨4433615577623, 3, [4, 5, 7, 8], 45⟩, ⟨4433648968215, 2, [1, 3, 4, 6, 8], 28⟩, ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩, ⟨4433649123863, 3, [3, 5, 7, 8], 51⟩,
  ⟨4433078542879, 3, [4, 7, 8, 9], 31⟩, ⟨4433079058975, 3, [5, 7, 8, 9], 21⟩, ⟨4434153062927, 3, [3, 4, 5, 7], 33⟩, ⟨4442205471263, 3, [1, 4, 7], 28⟩, ⟨4450795438615, 3, [0, 5, 7, 8], 35⟩, ⟨4451332055567, 3, [2, 3, 4, 7], 27⟩,
  ⟨4450258403871, 3, [5, 7, 8, 9], 37⟩, ⟨4459385111063, 3, [3, 4, 7], 30⟩, ⟨4437910250007, 3, [0, 6, 7], 33⟩, ⟨4446500209167, 3, [1, 3, 7], 28⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4708493705743, 3, [5, 7, 8, 9], 25⟩,
  ⟨4442205733399, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound655 : checkSeedIndex localPlan655 localIndex655 = true :=
  index_of_summary_map localPlan655 (by decide +kernel)

private def localTags655 : Array Nat :=
  #[
  3448164658739854662753715032651046163324459491512877061, 393278281697115465850889902661467514936843979124375945253, 395868740802460904080934656611206944134996073994390671400, 3065036388863753612328361387825184525525290283836768289,
  394336256953118883785804880176608822352147314024435023905, 392995311663248159490718311533753080132817381461681246227, 396060312975091368017731433164161915951161431522678145058, 3543948553069548463693038366298161444731927913175191571,
  3448164658741239292811728372051609814256479538400657446, 3160818821779622307883596686576575323074804250914590724, 394623588175105955969944626531082708116220370950147014690, 3256601254607680139049144342970379948133329767685623847,
  1730090653845891894510384805123087220569651475362021412, 395677178860031073935227786308964549823421955263306399763, 2969248110029151902058301979914360066148651354248445986, 395677178859495856050463373817102275194557215842215460896,
  4996357506499720306309226237990
]

private theorem localCoverage655 :
    indexedCliqueCoverage localPlan655 localIndex655 4434152309279 35184088900159 localTags655 = true := by decide +kernel

theorem localCovered655 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152309279 x) (upper : packedSubset x 35184088900159)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan655 localIndex655 localIndexSound655
    localCoverage655 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows655 kept (equal rfl ▸ correct) noClique absent

private def localKeys656 : List Nat := [4434152309543]

private def localRows656 : List SemanticReceipt := [(ofCompact SevenBitmap.row490 SevenBitmap.bank490 SevenBitmap.checked490)]

private theorem alignedRows656 :
    localRows656.map SemanticReceipt.core = localKeys656.map (fun c => c % 2^36) := by rfl

private def localPlan656 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch2[22]'(by decide), batch7[11]'(by decide), batch7[61]'(by decide),
  batch8[49]'(by decide), batch8[50]'(by decide), batch8[55]'(by decide), batch8[56]'(by decide), batch9[11]'(by decide), batch9[12]'(by decide),
  batch9[13]'(by decide), batch10[1]'(by decide), batch10[2]'(by decide), batch10[15]'(by decide), batch10[25]'(by decide), batch10[42]'(by decide),
  batch10[43]'(by decide), batch11[10]'(by decide), batch12[5]'(by decide), batch12[15]'(by decide), batch12[50]'(by decide), batch13[55]'(by decide),
  batch14[37]'(by decide), batch15[13]'(by decide), batch15[16]'(by decide), batch15[21]'(by decide), batch16[52]'(by decide), batch17[2]'(by decide),
  batch17[3]'(by decide), batch17[13]'(by decide), batch17[55]'(by decide), batch17[57]'(by decide), batch18[54]'(by decide), batch28[20]'(by decide),
  batch29[32]'(by decide), batch29[33]'(by decide), batch29[42]'(by decide), batch31[49]'(by decide), batch32[60]'(by decide), batch36[19]'(by decide),
  batch40[18]'(by decide), batch42[1]'(by decide), batch43[21]'(by decide), batch43[50]'(by decide), batch44[9]'(by decide), batch47[52]'(by decide),
  batch51[60]'(by decide), batch52[40]'(by decide), batch53[49]'(by decide), batch53[54]'(by decide), batch55[52]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys656.contains
  exactCore := true

private def localIndex656 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨5533663773223, 3, [5, 8, 9], 19⟩, ⟨4433648861719, 3, [3, 7, 8, 9], 33⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4434152178455, 3, [3, 7, 8, 9], 23⟩, ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4434168922903, 3, [3, 5, 6, 8], 43⟩, ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩, ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437373403687, 3, [5, 7, 8, 9], 31⟩,
  ⟨4442205241879, 3, [3, 4, 7, 9], 29⟩, ⟨4441668338447, 3, [3, 7, 8, 9], 31⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4441668862503, 3, [4, 5, 7], 26⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨22025264448295, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩,
  ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4434152702759, 3, [3, 5, 7, 9], 19⟩, ⟨4433079059215, 3, [3, 5, 7, 8], 31⟩, ⟨4433095213863, 3, [3, 4, 5, 8], 39⟩, ⟨4433112515111, 3, [3, 5, 7, 8], 35⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩,
  ⟨4445426467367, 3, [5, 7, 8], 26⟩, ⟨4451332047655, 3, [3, 5, 7, 9], 29⟩, ⟨4454553272871, 3, [3, 5, 7], 27⟩, ⟨4458848240167, 3, [3, 4, 7], 30⟩, ⟨4707956343591, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4433078960943, 3, [3, 5, 7, 8], 37⟩,
  ⟨4437406958119, 3, [3, 5, 7, 8], 45⟩, ⟨4445963436583, 3, [0, 3, 7], 28⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4982834217735, 3, [3, 5, 7, 9], 35⟩, ⟨5533663773223, 3, [5, 7, 8, 9], 39⟩
]

private theorem localIndexSound656 : checkSeedIndex localPlan656 localIndex656 = true :=
  index_of_summary_map localPlan656 (by decide +kernel)

private def localTags656 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395575480177565763537275494315315773527288521373559947297, 3448164749393781434487926503615676511164033274571326534, 393953152068360338400853957349316829867506989883793215514,
  393851406617352010213956923522657869977858449791323668506, 3160818821779622307883271851138072096243252597817806850, 392516479882435255555357941809484803273425657206585688098, 394336316875667243079371619121586596964122014740168507428,
  2490341791983227017628437837893593789621140605918253073, 392324857926691629514387384183551493336398917293465141279, 392324850619183442838620400134966658328707853643448455198, 393378488162435755906030451877121331725346272020743196673,
  3448164658739854662753715032651046163324459491512881159, 2496298963890731223864103244479377031573729405738946569, 392324850619183442859722216556223775124658361474381512735, 1724076483106915375817517258535656735527268947670208513,
  395102541261269781138772033186268877714906312785129898003, 3160818821779622329114897907330408711977420540361310242, 394240524211993224663753856085932170163360704442048708642, 2969248110027757063383897408405769431481696163499675666,
  395102495955098136549156913672001746606581667610448953376, 395006714983571011043523886544832919214065088344720937001, 392899545307608522348117656314384558757608297977805537314, 3448164658739854662753715032651046163324459491512877061,
  2496298963890731223858910947620842203945198905114759176, 392324850619183442859722216556223775124658361474381512735, 21459088243048663701979675916411302449153
]

private theorem localCoverage656 :
    indexedCliqueCoverage localPlan656 localIndex656 4434152309511 35184088900415 localTags656 = true := by decide +kernel

theorem localCovered656 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152309511 x) (upper : packedSubset x 35184088900415)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan656 localIndex656 localIndexSound656
    localCoverage656 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows656 kept (equal rfl ▸ correct) noClique absent

private def localKeys657 : List Nat := [4434152309399]

private def localRows657 : List SemanticReceipt := [(ofCompact SevenBitmap.row489 SevenBitmap.bank489 SevenBitmap.checked489)]

private theorem alignedRows657 :
    localRows657.map SemanticReceipt.core = localKeys657.map (fun c => c % 2^36) := by rfl

private def localPlan657 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[2]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide),
  batch1[4]'(by decide), batch1[25]'(by decide), batch1[31]'(by decide), batch1[36]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide),
  batch1[49]'(by decide), batch1[53]'(by decide), batch2[12]'(by decide), batch2[18]'(by decide), batch2[28]'(by decide), batch3[55]'(by decide),
  batch5[59]'(by decide), batch6[33]'(by decide), batch7[11]'(by decide), batch7[61]'(by decide), batch10[25]'(by decide), batch10[42]'(by decide),
  batch10[43]'(by decide), batch10[52]'(by decide), batch11[10]'(by decide), batch12[15]'(by decide), batch12[49]'(by decide), batch13[39]'(by decide),
  batch14[37]'(by decide), batch15[16]'(by decide), batch15[50]'(by decide), batch15[59]'(by decide), batch17[13]'(by decide), batch17[31]'(by decide),
  batch18[10]'(by decide), batch20[9]'(by decide), batch20[15]'(by decide), batch20[16]'(by decide), batch20[53]'(by decide), batch24[50]'(by decide),
  batch25[58]'(by decide), batch28[0]'(by decide), batch28[6]'(by decide), batch28[28]'(by decide), batch29[15]'(by decide), batch29[40]'(by decide),
  batch29[41]'(by decide), batch31[36]'(by decide), batch35[55]'(by decide), batch41[50]'(by decide), batch43[40]'(by decide), batch47[53]'(by decide),
  batch51[53]'(by decide), batch53[9]'(by decide), batch53[51]'(by decide), batch55[46]'(by decide), batch56[52]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys657.contains
  exactCore := true

private def localIndex657 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4708493181463, 3, [0, 7, 8, 9], 21⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩,
  ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4437910372887, 3, [5, 7, 8, 9], 31⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733399, 3, [4, 5, 7], 26⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩,
  ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨5533126902423, 3, [5, 8, 9], 19⟩, ⟨5533127033367, 3, [5, 8, 9], 23⟩, ⟨22025801319063, 2, [3, 4, 5, 7, 9], 13⟩, ⟨4433615536823, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632576151, 3, [3, 4, 5, 8], 31⟩, ⟨4433648861719, 3, [3, 7, 8, 9], 33⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩,
  ⟨4442205241879, 3, [3, 4, 7, 9], 29⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4445426565655, 3, [5, 7, 8], 26⟩, ⟨4450795143863, 3, [1, 3, 7, 8], 25⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩, ⟨4455090242071, 3, [2, 5, 7, 8], 39⟩,
  ⟨4571054359191, 3, [0, 3, 5, 8], 24⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615405727, 3, [3, 5, 8, 9], 27⟩, ⟨4433615405743, 3, [3, 5, 8, 9], 27⟩, ⟨4433615569559, 3, [3, 4, 5, 7], 33⟩, ⟨4433632084631, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433649386007, 3, [3, 5, 7, 8], 35⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178343, 3, [3, 7, 8, 9], 23⟩, ⟨4434152276623, 3, [3, 7, 8, 9], 25⟩, ⟨4434152407719, 3, [3, 5, 7, 8], 49⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434152800919, 3, [3, 5, 7, 9], 19⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4437910373047, 3, [3, 5, 7, 8], 39⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4459385111063, 3, [3, 4, 7], 30⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩,
  ⟨4437373403815, 3, [3, 5, 7, 8], 41⟩, ⟨4451332047511, 3, [3, 5, 7, 9], 29⟩, ⟨4983371088407, 3, [4, 7, 8, 9], 35⟩, ⟨4709030052375, 2, [4, 5, 7, 8, 9], 22⟩, ⟨4442205733399, 3, [0, 5, 7], 30⟩
]

private theorem localIndexSound657 : checkSeedIndex localPlan657 localIndex657 = true :=
  index_of_summary_map localPlan657 (by decide +kernel)

private def localTags657 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 397497091851015100257375589435399969108503109970713247777, 3262589117737353756799904944921008244972916091645267995, 484954104168601340792021347845673426341946020764975140,
  3543948553069548463693038366298161444731910337900707853, 397688599650356653157056296973140398424630294142198939686, 3166834453172800694083073193630787770778032259738112001, 3160818821779622329130475273264108058743681691771207714,
  394815192501419161457418417197751279297738031860361199650, 3639730985919905678927973802494165374348972149927645205, 393186873606681523191450172568972365476282442810212745255, 396156111485351771146568423514432224254255384218063470625,
  3448164658739854662753715032651046163324459491512881189, 2496322348050742517517290262599376711343770370052198444, 392324874003209640154220830783785789674585814999389700127, 1724076483106915375973286639681228462694138015016357899,
  393282672115782281742855846870383220093503636678674743315, 3160818821779622329146050579271626091898838654457741346, 392899571613812866391679553185370563511282905238059876386, 2969248110027757063383897408405769357692749582478610456,
  393282672114957154170510536515379976462252387615987793952, 393282672114890251934914621944721791362597719802298896412, 392516411191880585754697492515298198675727896588952272930, 3448164658739854662753715032651046163324459491512877061,
  2496322347627020872320251991037477569120815712412110886, 392324852080685080190671865431636630215417770226451742751, 21459067473306645723087310999072506908682
]

private theorem localCoverage657 :
    indexedCliqueCoverage localPlan657 localIndex657 4434152309383 35184088900287 localTags657 = true := by decide +kernel

theorem localCovered657 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152309383 x) (upper : packedSubset x 35184088900287)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan657 localIndex657 localIndexSound657
    localCoverage657 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows657 kept (equal rfl ▸ correct) noClique absent

private def localKeys658 : List Nat := []

private def localRows658 : List SemanticReceipt := []

private theorem alignedRows658 :
    localRows658.map SemanticReceipt.core = localKeys658.map (fun c => c % 2^36) := by rfl

private def localPlan658 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide),
  batch1[31]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch5[61]'(by decide),
  batch7[11]'(by decide), batch7[61]'(by decide), batch8[50]'(by decide), batch8[55]'(by decide), batch8[56]'(by decide), batch9[12]'(by decide),
  batch9[13]'(by decide), batch10[25]'(by decide), batch10[42]'(by decide), batch10[43]'(by decide), batch10[55]'(by decide), batch12[15]'(by decide),
  batch12[49]'(by decide), batch12[50]'(by decide), batch14[37]'(by decide), batch15[16]'(by decide), batch17[3]'(by decide), batch17[13]'(by decide),
  batch20[15]'(by decide), batch20[16]'(by decide), batch28[0]'(by decide), batch28[6]'(by decide), batch29[32]'(by decide), batch29[40]'(by decide),
  batch31[36]'(by decide), batch41[50]'(by decide), batch47[53]'(by decide), batch51[53]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys658.contains
  exactCore := true

private def localIndex658 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩,
  ⟨4433648861719, 3, [3, 7, 8, 9], 33⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4434152178455, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩,
  ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩,
  ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442205241879, 3, [3, 4, 7, 9], 29⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩,
  ⟨4433615405727, 3, [3, 5, 8, 9], 27⟩, ⟨4433615405743, 3, [3, 5, 8, 9], 27⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178343, 3, [3, 7, 8, 9], 23⟩, ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩,
  ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩, ⟨4437373403815, 3, [3, 5, 7, 8], 41⟩
]

private theorem localIndexSound658 : checkSeedIndex localPlan658 localIndex658 = true :=
  index_of_summary_map localPlan658 (by decide +kernel)

private def localTags658 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 396060356820363503223298724692663510195763958794701373473, 3262581810162263845842621294256847118616050432159780887, 484938027026164730998059748422285203030527963793915940,
  393851406617350617076834546843642531647629530519036887053, 2969248201105393591492263669988252903498476876841357312, 393091092634418473073174847026863505455568262073205981216, 1724076483106915354918522640594493851848926347153248281,
  392995324816695993233248983497491967424546613280288276499, 3160818821779622329130473609463023336129374400578584610, 392803784796435295757972598752335805894263280892687679522, 2969248110027757063383897408405769339245723982252675093,
  392995324816495286526462530352763609437103709081936396320, 392995324816450685036065146642935074523547498874700894232, 392420628758807221087466866253970976797052853718459088930, 3448164658739854662753715032651046163324459491512877061,
  2496310655591620118753331164085403932560759616150966302, 392324850619183442859753370337374984090429544452356833311, 26563297784744620261641933256402067263495
]

private theorem localCoverage658 :
    indexedCliqueCoverage localPlan658 localIndex658 4434152309639 35184088900543 localTags658 = true := by decide +kernel

theorem localCovered658 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152309639 x) (upper : packedSubset x 35184088900543)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan658 localIndex658 localIndexSound658
    localCoverage658 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows658 kept (equal rfl ▸ correct) noClique absent

private def localKeys659 : List Nat := [4434152309327]

private def localRows659 : List SemanticReceipt := [(ofCompact SevenBitmap.row488 SevenBitmap.bank488 SevenBitmap.checked488)]

private theorem alignedRows659 :
    localRows659.map SemanticReceipt.core = localKeys659.map (fun c => c % 2^36) := by rfl

private def localPlan659 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch2[6]'(by decide), batch2[55]'(by decide),
  batch3[56]'(by decide), batch5[60]'(by decide), batch6[61]'(by decide), batch7[61]'(by decide), batch8[48]'(by decide), batch8[62]'(by decide),
  batch9[9]'(by decide), batch9[10]'(by decide), batch10[0]'(by decide), batch10[14]'(by decide), batch10[24]'(by decide), batch10[42]'(by decide),
  batch10[43]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[16]'(by decide), batch13[39]'(by decide), batch13[56]'(by decide),
  batch14[16]'(by decide), batch14[41]'(by decide), batch15[12]'(by decide), batch15[17]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide),
  batch17[1]'(by decide), batch17[53]'(by decide), batch17[55]'(by decide), batch18[0]'(by decide), batch18[1]'(by decide), batch18[33]'(by decide),
  batch18[36]'(by decide), batch18[53]'(by decide), batch22[29]'(by decide), batch28[26]'(by decide), batch28[52]'(by decide), batch29[30]'(by decide),
  batch29[31]'(by decide), batch29[39]'(by decide), batch31[53]'(by decide), batch32[61]'(by decide), batch35[56]'(by decide), batch36[16]'(by decide),
  batch36[53]'(by decide), batch40[19]'(by decide), batch42[10]'(by decide), batch43[22]'(by decide), batch43[51]'(by decide), batch43[60]'(by decide),
  batch47[54]'(by decide), batch52[39]'(by decide), batch53[52]'(by decide), batch55[38]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys659.contains
  exactCore := true

private def localIndex659 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4708493181455, 3, [1, 7, 8, 9], 21⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩,
  ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩, ⟨4434185732623, 3, [3, 4, 5, 9], 27⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4437910372879, 3, [5, 7, 8, 9], 31⟩,
  ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩, ⟨4442205733391, 3, [4, 5, 7], 26⟩, ⟨4441668338279, 3, [3, 7, 8, 9], 31⟩, ⟨4441668469263, 3, [3, 4, 7, 9], 29⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4502335275535, 3, [3, 4, 5, 7], 27⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4506629718543, 3, [2, 3, 7, 8], 33⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨5533126902351, 3, [5, 8, 9], 19⟩,
  ⟨5533127033359, 3, [5, 8, 9], 23⟩, ⟨22025801318991, 2, [3, 4, 5, 7, 9], 14⟩, ⟨4433615831639, 3, [3, 5, 7, 8], 31⟩, ⟨4434152276567, 3, [3, 7, 8, 9], 25⟩, ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4434152702543, 3, [3, 5, 7, 9], 19⟩,
  ⟨4433078960743, 3, [3, 5, 7, 8], 31⟩, ⟨4434152800855, 3, [3, 5, 7, 8], 35⟩, ⟨4433095311951, 3, [3, 4, 5, 8], 39⟩, ⟨4433112613391, 3, [3, 5, 7, 8], 35⟩, ⟨4437910372951, 3, [3, 5, 7, 8], 41⟩, ⟨4437373403751, 3, [3, 5, 7, 8], 41⟩,
  ⟨4437943927311, 3, [3, 5, 7, 8], 33⟩, ⟨4445426565647, 3, [5, 7, 8], 26⟩, ⟨4451332145743, 3, [3, 5, 7, 9], 29⟩, ⟨4455090242063, 3, [2, 5, 7, 8], 39⟩, ⟨4458848338447, 3, [3, 4, 7], 30⟩, ⟨4502334882383, 3, [1, 3, 5, 8], 24⟩,
  ⟨4433079059055, 3, [3, 5, 7, 8], 37⟩, ⟨4446500209167, 3, [1, 3, 7], 28⟩, ⟨4983371088455, 3, [3, 5, 7, 9], 35⟩, ⟨4708493705743, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound659 : checkSeedIndex localPlan659 localIndex659 = true :=
  index_of_summary_map localPlan659 (by decide +kernel)

private def localTags659 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 396826594360106574930051355060288671985099837520539156513, 3262583271485492492898359145301686381721023741898592276, 484905873878641086156443066826260326433989895715225636,
  396054368957345332310724670695171101099081468007175815181, 2969248201016189589960078648635950983589713411007320064, 392420625835200443716848947155321964641007130811580874784, 2394559359065967566777465313754378007393490887739904022,
  394617654387784953622278611283559751952965248096732643354, 393085158846917672647655373330067452319687513531058229248, 396443436860508552064538577028775594120202368151682355200, 3065036388862362857052744223633632370134420636574224390,
  395862823091478117698217684382906456499217034958969372705, 3448164750531121821589560770982710325888837849806013519, 394048933039820564053028598049688298119498397048121724955, 393851406617352009533547958586536987879965149817663848474,
  3160818821779622307883271851144116743788069817400758304, 395294059359923034457207885249432904036305729605029068834, 394336325644833182149367483412901783727591723902184849444, 2969248110027757063383897408405770058671557645349752850,
  395198276926424555348002841063568339218435056981764014112, 395102495954875129097171283234029813538041259539857412143, 393282672115984374781185160761478268550726599881284386850, 3448164658739854662753715032651046163324459491512877061,
  2496304809897288714242197568024761362439325390657818663, 392324856465189992183333889370967941693068898614810509343, 21459083050434900979465047999402669903873
]

private theorem localCoverage659 :
    indexedCliqueCoverage localPlan659 localIndex659 4434152309319 35184088900223 localTags659 = true := by decide +kernel

theorem localCovered659 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152309319 x) (upper : packedSubset x 35184088900223)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan659 localIndex659 localIndexSound659
    localCoverage659 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows659 kept (equal rfl ▸ correct) noClique absent

private def localKeys660 : List Nat := []

private def localRows660 : List SemanticReceipt := []

private theorem alignedRows660 :
    localRows660.map SemanticReceipt.core = localKeys660.map (fun c => c % 2^36) := by rfl

private def localPlan660 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[60]'(by decide),
  batch6[61]'(by decide), batch7[61]'(by decide), batch8[48]'(by decide), batch8[49]'(by decide), batch8[55]'(by decide), batch8[56]'(by decide),
  batch8[62]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch10[0]'(by decide), batch10[1]'(by decide), batch10[14]'(by decide),
  batch10[15]'(by decide), batch10[42]'(by decide), batch10[43]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[5]'(by decide),
  batch12[50]'(by decide), batch14[16]'(by decide), batch15[12]'(by decide), batch15[13]'(by decide), batch15[60]'(by decide), batch16[52]'(by decide),
  batch17[1]'(by decide), batch17[2]'(by decide), batch17[55]'(by decide), batch17[57]'(by decide), batch20[14]'(by decide), batch28[26]'(by decide),
  batch29[32]'(by decide), batch36[16]'(by decide), batch36[19]'(by decide), batch54[60]'(by decide), batch55[9]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys660.contains
  exactCore := true

private def localIndex660 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩,
  ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4434152178455, 3, [3, 7, 8, 9], 23⟩,
  ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩,
  ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩,
  ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩, ⟨4441668338279, 3, [3, 7, 8, 9], 31⟩, ⟨4441668338447, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩,
  ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4433615405687, 3, [3, 5, 8, 9], 27⟩, ⟨4434152276567, 3, [3, 7, 8, 9], 25⟩,
  ⟨4434152702743, 3, [3, 5, 7, 8], 35⟩, ⟨4437373403751, 3, [3, 5, 7, 8], 41⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4434152801039, 3, [3, 5, 7, 8], 35⟩, ⟨4434152702567, 3, [3, 5, 7, 8], 35⟩
]

private theorem localIndexSound660 : checkSeedIndex localPlan660 localIndex660 = true :=
  index_of_summary_map localPlan660 (by decide +kernel)

private def localTags660 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395868784647065399497812891982396680695957518520674287649, 3262583271485494534592560670932467161968668332507992086, 484902950897666488989595896038481208720378286490845220,
  393372501760830026808597563397658060027748674543354511373, 2969248200971588780013520713342040284412704705998491648, 392420625835155842226451885909038893167568345941149810720, 2394559359065967566777465155295635090331535336340262936,
  394713435359089071675926009795004384105021183943379976218, 392893596904309436540360579951673663634842245848830316544, 395772967138331850217379020986338593528370621459625742336, 3065036388862362857052744223633632370134420636574093316,
  395964567080562478323800023113605687963711533974414295073, 3262581810652879899927928082432169457239706953523138583, 7381134346273502597029370553907612355799413645605208100, 3448164658739854662753715032651046163324459491512877061,
  2496301886938608056621350146293180097996833932078747683, 392324853542186717521528052963595858408863630044596011039, 26223025802575857610750875413774673121281
]

private theorem localCoverage660 :
    indexedCliqueCoverage localPlan660 localIndex660 4434152309575 35184088900479 localTags660 = true := by decide +kernel

theorem localCovered660 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152309575 x) (upper : packedSubset x 35184088900479)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan660 localIndex660 localIndexSound660
    localCoverage660 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows660 kept (equal rfl ▸ correct) noClique absent

private def localKeys661 : List Nat := []

private def localRows661 : List SemanticReceipt := []

private theorem alignedRows661 :
    localRows661.map SemanticReceipt.core = localKeys661.map (fun c => c % 2^36) := by rfl

private def localPlan661 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide),
  batch1[31]'(by decide), batch1[42]'(by decide), batch1[48]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch2[55]'(by decide),
  batch3[56]'(by decide), batch5[59]'(by decide), batch5[60]'(by decide), batch6[61]'(by decide), batch7[61]'(by decide), batch8[48]'(by decide),
  batch8[62]'(by decide), batch9[10]'(by decide), batch10[0]'(by decide), batch10[14]'(by decide), batch10[42]'(by decide), batch10[43]'(by decide),
  batch10[52]'(by decide), batch10[53]'(by decide), batch12[4]'(by decide), batch12[49]'(by decide), batch13[39]'(by decide), batch14[16]'(by decide),
  batch15[12]'(by decide), batch15[60]'(by decide), batch17[1]'(by decide), batch20[14]'(by decide), batch20[16]'(by decide), batch28[26]'(by decide),
  batch28[28]'(by decide), batch29[39]'(by decide), batch29[40]'(by decide), batch35[55]'(by decide), batch35[56]'(by decide), batch36[16]'(by decide),
  batch47[53]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys661.contains
  exactCore := true

private def localIndex661 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051895, 3, [3, 5, 6, 8], 35⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩,
  ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762758327, 3, [1, 3, 7, 8], 33⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4437943927319, 3, [3, 5, 7, 8], 33⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩,
  ⟨4441668338279, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4433615405687, 3, [3, 5, 8, 9], 27⟩, ⟨4433615405743, 3, [3, 5, 8, 9], 27⟩, ⟨4434152276567, 3, [3, 7, 8, 9], 25⟩,
  ⟨4434152276623, 3, [3, 7, 8, 9], 25⟩, ⟨4434152800855, 3, [3, 5, 7, 8], 35⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4437910373047, 3, [3, 5, 7, 8], 39⟩, ⟨4437910372951, 3, [3, 5, 7, 8], 41⟩, ⟨4437373403751, 3, [3, 5, 7, 8], 41⟩,
  ⟨4434152702631, 3, [3, 5, 7, 8], 35⟩
]

private theorem localIndexSound661 : checkSeedIndex localPlan661 localIndex661 = true :=
  index_of_summary_map localPlan661 (by decide +kernel)

private def localTags661 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 395389850561135093083315102722472929033954950801973641248, 395389850560934386376528002669948372549869820563238293545, 393953149145357055572375161019237105717670274405878726690,
  3448164658739854662753715032651046163324459491512877061, 2496315040542552460075184097618673017792373208358326307, 392324866695701453499690662874779976981187052084865794079, 2298771080231360433262376271775665235599480098125516808,
  3448164750040488434355286186582021188713691652082499609, 3448164658739854662753715037592001547111743495289704477, 393570020875234260673689509586371874536800619085059592207, 2969248110027757063383897408405693854016615705035411493,
  392995324816495286526462530352763609529337429450484154400, 392995324816450685036065146642935074523547498887585796123, 392420628758874123323078035013974815212215234179488808994, 395575464100824742042487687249186629479200612031493439501,
  2969248201306094513489184552244732309731607506951016457, 392995324816450685036065469106480537502496322368766541856, 24160437798253757093181502570319512408091
]

private theorem localCoverage661 :
    indexedCliqueCoverage localPlan661 localIndex661 4434152309447 35184088900607 localTags661 = true := by decide +kernel

theorem localCovered661 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152309447 x) (upper : packedSubset x 35184088900607)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan661 localIndex661 localIndexSound661
    localCoverage661 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows661 kept (equal rfl ▸ correct) noClique absent

private def localKeys662 : List Nat := []

private def localRows662 : List SemanticReceipt := []

private theorem alignedRows662 :
    localRows662.map SemanticReceipt.core = localKeys662.map (fun c => c % 2^36) := by rfl

private def localPlan662 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[53]'(by decide), batch7[61]'(by decide), batch8[59]'(by decide), batch8[60]'(by decide), batch9[13]'(by decide),
  batch9[16]'(by decide), batch9[25]'(by decide), batch9[26]'(by decide), batch10[25]'(by decide), batch10[42]'(by decide), batch10[43]'(by decide),
  batch11[10]'(by decide), batch12[15]'(by decide), batch12[16]'(by decide), batch12[53]'(by decide), batch15[16]'(by decide), batch17[13]'(by decide),
  batch17[51]'(by decide), batch20[24]'(by decide), batch20[54]'(by decide), batch25[42]'(by decide), batch28[0]'(by decide), batch28[6]'(by decide),
  batch28[12]'(by decide), batch28[14]'(by decide), batch28[15]'(by decide), batch28[20]'(by decide), batch28[23]'(by decide), batch28[24]'(by decide),
  batch28[25]'(by decide), batch28[43]'(by decide), batch28[45]'(by decide), batch28[63]'(by decide), batch29[5]'(by decide), batch29[11]'(by decide),
  batch29[34]'(by decide), batch31[36]'(by decide), batch31[40]'(by decide), batch31[52]'(by decide), batch32[42]'(by decide), batch32[52]'(by decide),
  batch36[18]'(by decide), batch36[23]'(by decide), batch37[39]'(by decide), batch39[2]'(by decide), batch39[15]'(by decide), batch40[52]'(by decide),
  batch41[50]'(by decide), batch42[3]'(by decide), batch42[4]'(by decide), batch44[9]'(by decide), batch47[29]'(by decide), batch53[49]'(by decide),
  batch56[27]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys662.contains
  exactCore := true

private def localIndex662 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4434152182295, 3, [3, 7, 8, 9], 36⟩, ⟨4434152182311, 3, [3, 7, 8, 9], 21⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433078698535, 3, [5, 7, 8, 9], 23⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩, ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433111990823, 3, [3, 7, 8, 9], 33⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩,
  ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437910376983, 3, [3, 5, 6, 7], 27⟩, ⟨4441668370983, 3, [3, 4, 7, 9], 29⟩, ⟨4450291827239, 3, [1, 5, 7, 8], 35⟩,
  ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433615409823, 3, [3, 4, 5, 8], 35⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩, ⟨4433648865815, 3, [3, 6, 7, 8], 39⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178343, 3, [3, 7, 8, 9], 23⟩,
  ⟨4433078440495, 3, [3, 7, 8, 9], 39⟩, ⟨4434152182423, 3, [3, 4, 5, 8], 35⟩, ⟨4434152182551, 3, [3, 4, 5, 8], 35⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4433078448655, 3, [3, 4, 6, 7], 35⟩, ⟨4434152190487, 3, [3, 4, 7, 8], 51⟩,
  ⟨4433078448679, 3, [3, 4, 7, 8], 39⟩, ⟨4434152280719, 3, [3, 4, 5, 8], 35⟩, ⟨4433078539023, 3, [3, 4, 5, 8], 35⟩, ⟨4433078571535, 3, [3, 7, 8, 9], 27⟩, ⟨4434152411783, 3, [3, 5, 7, 8], 49⟩, ⟨4433078702607, 3, [3, 4, 7, 8], 41⟩,
  ⟨4433078964775, 3, [3, 5, 7, 8], 33⟩, ⟨4434168922791, 3, [3, 5, 6, 8], 43⟩, ⟨4433095185191, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095217671, 3, [3, 4, 6, 8], 39⟩, ⟨4433111994895, 3, [3, 6, 7, 8], 39⟩, ⟨4433112252967, 3, [3, 5, 7, 8], 51⟩,
  ⟨4437373407783, 3, [3, 5, 7, 8], 43⟩, ⟨4437910376975, 3, [3, 5, 6, 7], 27⟩, ⟨4442205245975, 3, [3, 4, 7, 8], 41⟩, ⟨4441668375055, 3, [3, 4, 6, 7], 33⟩, ⟨4442742342183, 3, [0, 4, 7], 28⟩, ⟨4450795180567, 3, [4, 5, 7, 8], 39⟩,
  ⟨4451332014759, 3, [1, 3, 7, 8], 33⟩, ⟨4450258309647, 3, [3, 4, 7, 8], 29⟩, ⟨4450258309671, 3, [0, 3, 7, 8], 31⟩, ⟨4707956343591, 2, [3, 5, 7, 8, 9], 20⟩, ⟨4433078440751, 3, [3, 4, 5, 8], 39⟩, ⟨4571591098919, 2, [4, 5, 7, 8, 9], 22⟩,
  ⟨4433078539039, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound662 : checkSeedIndex localPlan662 localIndex662 = true :=
  index_of_summary_map localPlan662 (by decide +kernel)

private def localTags662 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 3448164750464202933513902867636444654906847108859428895, 3448164658739854662753715037584747789280715415970975760, 396060317359886202649920345072911448656731748615315329033,
  392420634513490835554073633231533218084102754574397542436, 1724076483108318019884544194174157721601288458650652722, 396826550515078370458636219754505817317774503844282630163, 1819864762099028349269330760177025076820043251460280364,
  396539276291677451181802777836601157661149128945693163544, 1724076483106915375931748502443036109957873961267892239, 397018138765385100878139459493472666407000650886520766483, 1819864762099028009064848212888421864099726354950066221,
  396635060186007151788384246896016985866830743881333145624, 1819864762097626385959157007697537185427204596455772202, 396539276291677451181802777836601157661149128945693163544, 478910702594063286646722501946444600828868146909417487,
  3448164658739854662753715032651046163324459491512877102, 397113894890782271638062551996968077934336527043601498149, 393953122837590270651308421021133034624408295343186055210, 394910938397241515130037385305394196992713920302159233058,
  1245219856140357006088092653000606566687312054900232218, 392420659359018670179423242694175374260914088725250768914, 3065036388863751570603007586407296788649749866210267184, 396347670504042397934313170501367196354415565589757165601,
  6040215271509962116636431102907655158731266867912642573, 3065036388862362857052744223633632370145961114645823491, 392420649128507208884448669721277274140054053685200814113, 392420638897995747546782387842587716234100530467362705456,
  392803802335123966425092958482318988769710748731695042577, 114089675806107279514873317706093412040089341857814
]

private theorem localCoverage662 :
    indexedCliqueCoverage localPlan662 localIndex662 4434152313351 35184088904639 localTags662 = true := by decide +kernel

theorem localCovered662 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152313351 x) (upper : packedSubset x 35184088904639)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan662 localIndex662 localIndexSound662
    localCoverage662 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows662 kept (equal rfl ▸ correct) noClique absent

private def localKeys663 : List Nat := []

private def localRows663 : List SemanticReceipt := []

private theorem alignedRows663 :
    localRows663.map SemanticReceipt.core = localKeys663.map (fun c => c % 2^36) := by rfl

private def localPlan663 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch1[53]'(by decide), batch8[48]'(by decide), batch8[62]'(by decide), batch9[9]'(by decide), batch9[10]'(by decide), batch9[25]'(by decide),
  batch10[0]'(by decide), batch10[14]'(by decide), batch10[42]'(by decide), batch10[43]'(by decide), batch12[4]'(by decide), batch12[16]'(by decide),
  batch15[12]'(by decide), batch17[1]'(by decide), batch28[5]'(by decide), batch28[13]'(by decide), batch28[23]'(by decide), batch28[41]'(by decide),
  batch28[43]'(by decide), batch28[45]'(by decide), batch29[34]'(by decide), batch31[39]'(by decide), batch32[34]'(by decide), batch36[16]'(by decide),
  batch47[28]'(by decide), batch56[26]'(by decide), batch56[27]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys663.contains
  exactCore := true

private def localIndex663 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433078411879, 3, [2, 3, 4, 8], 35⟩, ⟨4434152276583, 3, [3, 7, 8, 9], 23⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩, ⟨4433078665831, 3, [3, 5, 7, 8], 47⟩, ⟨4433078931983, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433095180903, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958119, 3, [3, 5, 8, 9], 27⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435225887335, 3, [0, 3, 7, 8], 37⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩,
  ⟨4441668338279, 3, [3, 7, 8, 9], 31⟩, ⟨4450258272871, 3, [0, 3, 7, 8], 31⟩, ⟨4434152178279, 3, [3, 7, 8, 9], 25⟩, ⟨4434152182359, 3, [3, 4, 5, 8], 35⟩, ⟨4433078448655, 3, [3, 4, 6, 7], 35⟩, ⟨4433078538831, 3, [3, 4, 5, 8], 27⟩,
  ⟨4434152280719, 3, [3, 4, 5, 8], 35⟩, ⟨4433078539023, 3, [3, 4, 5, 8], 35⟩, ⟨4433078964775, 3, [3, 5, 7, 8], 33⟩, ⟨4433632055887, 3, [3, 5, 6, 8], 35⟩, ⟨4433111962191, 3, [3, 5, 6, 8], 35⟩, ⟨4437373403751, 3, [3, 5, 7, 8], 41⟩,
  ⟨4433078440559, 3, [3, 4, 5, 8], 39⟩, ⟨4433078538871, 3, [3, 4, 5, 8], 39⟩, ⟨4433078539039, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound663 : checkSeedIndex localPlan663 localIndex663 = true :=
  index_of_summary_map localPlan663 (by decide +kernel)

private def localTags663 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 392324862311196541507007869748002436934825655419443085343, 392324855003688354831329154746021156477557756997521575949, 392707997979102327295264108978984708816371177664731549709,
  393947180280968139792078632836159368516889067988529909761, 287435080193871241789852087604010303847694184250675211, 3160818821779622307883271846162057882137266168646664196, 393282688191588050103998083819906766668831715676609839138,
  3448164749639075020646735251712472741464228240415133704, 393755580430105053456418538034042258384919038295508258823, 478910702594044550103316934255303502666074323455053849, 3448164658739854662753715032651046163324459491512877102,
  2496303348194936849980180121588917999823166491043303438, 392324855003688354852493278729584317982508630285653901343, 389146825142278099359895551388367855065910158990708749, 1309739957552166338565
]

private theorem localCoverage663 :
    indexedCliqueCoverage localPlan663 localIndex663 4434152313415 35184088904703 localTags663 = true := by decide +kernel

theorem localCovered663 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152313415 x) (upper : packedSubset x 35184088904703)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan663 localIndex663 localIndexSound663
    localCoverage663 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows663 kept (equal rfl ▸ correct) noClique absent

private def localKeys664 : List Nat := []

private def localRows664 : List SemanticReceipt := []

private theorem alignedRows664 :
    localRows664.map SemanticReceipt.core = localKeys664.map (fun c => c % 2^36) := by rfl

private def localPlan664 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch0[62]'(by decide), batch1[48]'(by decide), batch1[53]'(by decide),
  batch3[42]'(by decide), batch3[52]'(by decide), batch4[9]'(by decide), batch5[61]'(by decide), batch5[63]'(by decide), batch6[20]'(by decide),
  batch6[21]'(by decide), batch7[11]'(by decide), batch7[61]'(by decide), batch8[3]'(by decide), batch8[50]'(by decide), batch8[56]'(by decide),
  batch9[4]'(by decide), batch9[12]'(by decide), batch10[42]'(by decide), batch10[55]'(by decide), batch11[10]'(by decide), batch12[15]'(by decide),
  batch12[16]'(by decide), batch12[50]'(by decide), batch12[51]'(by decide), batch12[52]'(by decide), batch14[37]'(by decide), batch16[22]'(by decide),
  batch17[3]'(by decide), batch18[10]'(by decide), batch20[9]'(by decide), batch20[12]'(by decide), batch20[20]'(by decide), batch20[53]'(by decide),
  batch21[8]'(by decide), batch24[51]'(by decide), batch26[17]'(by decide), batch28[17]'(by decide), batch28[35]'(by decide), batch28[37]'(by decide),
  batch28[58]'(by decide), batch29[18]'(by decide), batch29[19]'(by decide), batch29[27]'(by decide), batch32[47]'(by decide), batch39[7]'(by decide),
  batch39[9]'(by decide), batch39[17]'(by decide), batch40[51]'(by decide), batch43[59]'(by decide), batch44[5]'(by decide), batch44[18]'(by decide),
  batch47[31]'(by decide), batch47[42]'(by decide), batch49[46]'(by decide), batch51[54]'(by decide), batch53[10]'(by decide), batch55[46]'(by decide),
  batch55[54]'(by decide), batch55[55]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys664.contains
  exactCore := true

private def localIndex664 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4433682645527, 3, [4, 6, 7, 8], 33⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩,
  ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615569431, 3, [5, 7, 8, 9], 23⟩, ⟨4433632052119, 3, [3, 5, 6, 8], 35⟩, ⟨4433632053911, 2, [3, 4, 5, 6, 8], 28⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩,
  ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433648861719, 3, [3, 7, 8, 9], 33⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152178455, 3, [3, 7, 8, 9], 23⟩,
  ⟨4434152278551, 3, [3, 7, 8, 9], 21⟩, ⟨4434152407831, 3, [3, 5, 7, 8], 49⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758551, 3, [0, 3, 7, 8], 37⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩,
  ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4442205241879, 3, [3, 4, 7, 9], 29⟩, ⟨4450795276815, 3, [4, 5, 7, 8], 27⟩,
  ⟨4451332014871, 3, [2, 3, 7, 8], 33⟩, ⟨4571054359191, 3, [0, 3, 5, 8], 24⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615317527, 3, [3, 4, 7, 8], 39⟩, ⟨4433615407775, 3, [3, 4, 5, 8], 35⟩, ⟨4433615569559, 3, [3, 4, 5, 7], 33⟩,
  ⟨4433615833623, 3, [3, 5, 7, 8], 33⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩, ⟨4433649123863, 3, [3, 5, 7, 8], 51⟩, ⟨4434152180263, 3, [3, 7, 8, 9], 36⟩, ⟨4434152278671, 3, [3, 4, 5, 8], 35⟩, ⟨4434152278799, 3, [3, 4, 5, 8], 35⟩,
  ⟨4434152286759, 3, [3, 4, 7, 8], 33⟩, ⟨4433078798863, 3, [4, 5, 7, 8], 41⟩, ⟨4434152540711, 3, [3, 4, 7, 8], 45⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4433112091151, 3, [3, 6, 7, 8], 39⟩, ⟨4441668471311, 3, [3, 4, 7, 8], 41⟩,
  ⟨4442742213159, 3, [3, 4, 6, 7], 29⟩, ⟨4442742342167, 3, [0, 4, 7], 28⟩, ⟨4450795178519, 3, [0, 3, 7, 8], 31⟩, ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4571054262807, 3, [3, 7, 8, 9], 23⟩, ⟨4433615309495, 3, [3, 4, 5, 8], 39⟩,
  ⟨4434152180519, 3, [3, 4, 5, 8], 35⟩, ⟨4434152180391, 3, [3, 4, 5, 8], 35⟩, ⟨4433111992871, 3, [3, 6, 7, 8], 39⟩, ⟨4436836534823, 3, [3, 5, 8], 27⟩, ⟨4450258307623, 3, [4, 5, 7, 8], 39⟩, ⟨4709030052375, 2, [4, 5, 7, 8, 9], 22⟩,
  ⟨4433615309471, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309487, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound664 : checkSeedIndex localPlan664 localIndex664 = true :=
  index_of_summary_map localPlan664 (by decide +kernel)

private def localTags664 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 394240497905610479763000178058080479961523446006899802143, 2490341791983227017628437837893593918757356346909462584, 3448164750464202593226344759033721563604435490377302047,
  3448164658739854662753715037589583658575648471405039644, 393474236980882266127536079135147222718185153162431696909, 392324856465189992162232072949705989192692622691126153252, 1819864762099029710481875510578876971576932901990764594,
  396922404561398836409948219967258623496026694989341327384, 1724076483106915375952519591386925187713069494098595867, 395102567568143147878634846490605116580092128061373808659, 1819864762099020863176680851874305370671907058952572975,
  396826592898671836431920359511695603404597315668310294552, 1819864762097626385850119407487560773737546583488532506, 396826592898560332705927706395987924813234073860780392472, 478910702594063286537686090158905903109622091723706394,
  3160818821779622307883271846162057882137265992824651822, 394432062770619854078030777840781828755397968682929094690, 3448164749438368313891113424589860242781575964836630542, 389189208713460001452830162341652636530943682901184525,
  1245160027032130324046204802876826778351164313934565417, 3639730985919905678927973802494165374348972149657763858, 394432065694069143643807226710982208922351856759504310290, 3448164749438368313891113424589860242781575964836630542,
  389187747568640038244272505480481798075904482221232141, 1724076483108326165445298115416225140104952883626446888, 395294079729154689229196090989079576687469454435659808787, 2969248201127693996408427530647650223818681141086261248,
  392707968749224301603783790576304813839325619353699811360, 398167542482102254735363013688659416216920024630351433753, 335279816709
]

private theorem localCoverage664 :
    indexedCliqueCoverage localPlan664 localIndex664 4434152311303 35184088902591 localTags664 = true := by decide +kernel

theorem localCovered664 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152311303 x) (upper : packedSubset x 35184088902591)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan664 localIndex664 localIndexSound664
    localCoverage664 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows664 kept (equal rfl ▸ correct) noClique absent

private def localKeys665 : List Nat := []

private def localRows665 : List SemanticReceipt := []

private theorem alignedRows665 :
    localRows665.map SemanticReceipt.core = localKeys665.map (fun c => c % 2^36) := by rfl

private def localPlan665 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch1[48]'(by decide), batch2[55]'(by decide), batch3[56]'(by decide), batch5[60]'(by decide), batch6[61]'(by decide),
  batch7[61]'(by decide), batch10[53]'(by decide), batch12[50]'(by decide), batch12[52]'(by decide), batch14[16]'(by decide), batch15[60]'(by decide),
  batch20[17]'(by decide), batch20[19]'(by decide), batch21[8]'(by decide), batch28[26]'(by decide), batch28[34]'(by decide), batch44[18]'(by decide),
  batch44[37]'(by decide), batch47[30]'(by decide), batch55[53]'(by decide), batch55[55]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys665.contains
  exactCore := true

private def localIndex665 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4450828698135, 3, [2, 5, 7, 8], 35⟩, ⟨4433615282775, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536727, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051799, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829015, 3, [3, 5, 8, 9], 27⟩,
  ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4435762758231, 3, [0, 3, 7, 8], 37⟩, ⟨4437910373143, 3, [3, 5, 7, 8], 33⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4442205209175, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143767, 3, [0, 3, 7, 8], 31⟩,
  ⟨4433615407711, 3, [3, 4, 5, 8], 35⟩, ⟨4433615407735, 3, [3, 4, 5, 8], 35⟩, ⟨4433615833623, 3, [3, 5, 7, 8], 33⟩, ⟨4434152276567, 3, [3, 7, 8, 9], 25⟩, ⟨4434152278607, 3, [3, 4, 5, 8], 35⟩, ⟨4433615309495, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615309431, 3, [3, 4, 5, 8], 39⟩, ⟨4434152180327, 3, [3, 4, 5, 8], 35⟩, ⟨4433615309407, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309487, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound665 : checkSeedIndex localPlan665 localIndex665 = true :=
  index_of_summary_map localPlan665 (by decide +kernel)

private def localTags665 : Array Nat :=
  #[
  2298771080231360411963575107721984353412018404466360327, 3448164749594473530291212380297679925947175488036929561, 3448164658739854662753715037579911975312503615279599626, 392707977518101705748057419177492752391836458624191827973,
  478910702594063286563320045244595346955044515062419470, 3160818821779622307883271846162057882137265992822358062, 392995323355106534489104674857043451823962061393417732130, 3448164749371466078253983180296974466935386909684928518,
  389136594342300211536244205968021375326205205830176773, 394138764145632613067709311738678048367735677472266518533, 3448164658739854662753715032651046163324459491512877061, 2496300425124755188615230357936669418298387790307528719,
  392324852080685080190625134759909816766760995759488761887, 393851361310132225836057402596002621846941238977513459713, 304947597333
]

private theorem localCoverage665 :
    indexedCliqueCoverage localPlan665 localIndex665 4434152311367 35184088902655 localTags665 = true := by decide +kernel

theorem localCovered665 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152311367 x) (upper : packedSubset x 35184088902655)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan665 localIndex665 localIndexSound665
    localCoverage665 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows665 kept (equal rfl ▸ correct) noClique absent

private def localKeys666 : List Nat := []

private def localRows666 : List SemanticReceipt := []

private theorem alignedRows666 :
    localRows666.map SemanticReceipt.core = localKeys666.map (fun c => c % 2^36) := by rfl

private def localPlan666 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch1[53]'(by decide), batch3[42]'(by decide), batch3[52]'(by decide),
  batch6[20]'(by decide), batch6[21]'(by decide), batch7[61]'(by decide), batch8[3]'(by decide), batch8[50]'(by decide), batch8[59]'(by decide),
  batch9[26]'(by decide), batch10[42]'(by decide), batch11[10]'(by decide), batch12[15]'(by decide), batch12[16]'(by decide), batch12[51]'(by decide),
  batch12[52]'(by decide), batch16[22]'(by decide), batch17[51]'(by decide), batch20[9]'(by decide), batch20[12]'(by decide), batch20[54]'(by decide),
  batch24[51]'(by decide), batch25[42]'(by decide), batch28[0]'(by decide), batch28[13]'(by decide), batch28[14]'(by decide), batch28[15]'(by decide),
  batch28[17]'(by decide), batch28[20]'(by decide), batch28[25]'(by decide), batch28[34]'(by decide), batch28[35]'(by decide), batch28[37]'(by decide),
  batch28[52]'(by decide), batch29[11]'(by decide), batch29[19]'(by decide), batch29[27]'(by decide), batch32[42]'(by decide), batch36[18]'(by decide),
  batch37[39]'(by decide), batch39[2]'(by decide), batch39[9]'(by decide), batch40[51]'(by decide), batch42[4]'(by decide), batch44[18]'(by decide),
  batch44[37]'(by decide), batch47[28]'(by decide), batch47[29]'(by decide), batch47[30]'(by decide), batch47[31]'(by decide), batch47[42]'(by decide),
  batch49[46]'(by decide), batch55[53]'(by decide), batch55[54]'(by decide), batch55[55]'(by decide), batch56[27]'(by decide), batch56[28]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys666.contains
  exactCore := true

private def localIndex666 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩,
  ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩, ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4434152182295, 3, [3, 7, 8, 9], 36⟩,
  ⟨4434152673815, 3, [3, 5, 7, 8], 41⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4436836633103, 3, [3, 5, 8], 27⟩,
  ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4450795276815, 3, [4, 5, 7, 8], 27⟩, ⟨4502334755343, 3, [3, 4, 7, 8], 24⟩, ⟨4433615315607, 3, [3, 4, 7, 8], 43⟩, ⟨4433615317527, 3, [3, 4, 7, 8], 39⟩, ⟨4433615573527, 3, [4, 5, 7, 8], 41⟩,
  ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩, ⟨4433648865815, 3, [3, 6, 7, 8], 39⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4434152182359, 3, [3, 4, 5, 8], 35⟩, ⟨4434152182423, 3, [3, 4, 5, 8], 35⟩, ⟨4434152182551, 3, [3, 4, 5, 8], 35⟩,
  ⟨4434152180263, 3, [3, 7, 8, 9], 36⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4433078448679, 3, [3, 4, 7, 8], 39⟩, ⟨4434152278607, 3, [3, 4, 5, 8], 35⟩, ⟨4434152278671, 3, [3, 4, 5, 8], 35⟩, ⟨4434152278799, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4433078702607, 3, [3, 4, 7, 8], 41⟩, ⟨4434152540711, 3, [3, 4, 7, 8], 45⟩, ⟨4434152671783, 3, [3, 5, 7, 8], 41⟩, ⟨4433111994895, 3, [3, 6, 7, 8], 39⟩, ⟨4437373407783, 3, [3, 5, 7, 8], 43⟩,
  ⟨4442205245975, 3, [3, 4, 7, 8], 41⟩, ⟨4441668375055, 3, [3, 4, 6, 7], 33⟩, ⟨4442742213159, 3, [3, 4, 6, 7], 29⟩, ⟨4450795178519, 3, [0, 3, 7, 8], 31⟩, ⟨4450258309671, 3, [0, 3, 7, 8], 31⟩, ⟨4433615309495, 3, [3, 4, 5, 8], 39⟩,
  ⟨4433615309431, 3, [3, 4, 5, 8], 39⟩, ⟨4433078440559, 3, [3, 4, 5, 8], 39⟩, ⟨4433078440751, 3, [3, 4, 5, 8], 39⟩, ⟨4434152180327, 3, [3, 4, 5, 8], 35⟩, ⟨4434152180519, 3, [3, 4, 5, 8], 35⟩, ⟨4434152180391, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433111992871, 3, [3, 6, 7, 8], 39⟩, ⟨4433615309407, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309471, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309487, 3, [3, 4, 5, 8], 39⟩, ⟨4433078539039, 3, [3, 4, 5, 8], 39⟩, ⟨4434152180535, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound666 : checkSeedIndex localPlan666 localIndex666 = true :=
  index_of_summary_map localPlan666 (by decide +kernel)

private def localTags666 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 393761619355829451082584515984235366335988428201569222682, 2394559359065967566777140795232151651985695353943232525, 393665804769943072587474994047155092383674894998881370138,
  2490341791983227017628437842865905464335181379530199048, 393091113095576596036600757871059502100202187631412379679, 2394559359065967566777140790246541276742555806933192729, 393857365251071963261827705045494605395804306859899158554,
  2490341791983227017628437842845353983653334961432825865, 393186895528895268900864644536493969371099274217435168799, 2490341791983227017628437837893593236225855110134632488, 393091113095576596036465758152733969804401550839328538655,
  484967166338074834106705025068403950460966288930377753, 383128269899811628244503923604328575395997005913985053, 397682600254822745574204667752795318394152635722883792901, 396922370855628844504750754123649279398858768772306960447,
  1245219856140357006088097015491557657730438711669489668, 395773007969166248358206212995677437749741255631518502963, 394815224563154553729566681815817912628491040800360435761, 7189630864243674802439757594446588927457019491922018309,
  102
]

private theorem localCoverage666 :
    indexedCliqueCoverage localPlan666 localIndex666 4434152315399 35184088906751 localTags666 = true := by decide +kernel

theorem localCovered666 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152315399 x) (upper : packedSubset x 35184088906751)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan666 localIndex666 localIndexSound666
    localCoverage666 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows666 kept (equal rfl ▸ correct) noClique absent

private def localKeys667 : List Nat := []

private def localRows667 : List SemanticReceipt := []

private theorem alignedRows667 :
    localRows667.map SemanticReceipt.core = localKeys667.map (fun c => c % 2^36) := by rfl

private def localPlan667 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide),
  batch1[31]'(by decide), batch1[42]'(by decide), batch1[49]'(by decide), batch1[53]'(by decide), batch1[54]'(by decide), batch3[45]'(by decide),
  batch4[14]'(by decide), batch7[61]'(by decide), batch8[7]'(by decide), batch8[49]'(by decide), batch8[55]'(by decide), batch9[2]'(by decide),
  batch9[11]'(by decide), batch9[13]'(by decide), batch9[17]'(by decide), batch9[24]'(by decide), batch10[1]'(by decide), batch10[15]'(by decide),
  batch10[24]'(by decide), batch10[42]'(by decide), batch10[43]'(by decide), batch11[10]'(by decide), batch12[5]'(by decide), batch12[15]'(by decide),
  batch12[16]'(by decide), batch12[49]'(by decide), batch15[13]'(by decide), batch15[17]'(by decide), batch16[52]'(by decide), batch17[2]'(by decide),
  batch17[55]'(by decide), batch17[57]'(by decide), batch18[1]'(by decide), batch18[14]'(by decide), batch20[34]'(by decide), batch26[12]'(by decide),
  batch28[7]'(by decide), batch28[10]'(by decide), batch28[11]'(by decide), batch28[20]'(by decide), batch28[22]'(by decide), batch28[28]'(by decide),
  batch28[55]'(by decide), batch28[62]'(by decide), batch29[10]'(by decide), batch29[16]'(by decide), batch29[40]'(by decide), batch29[45]'(by decide),
  batch31[38]'(by decide), batch31[56]'(by decide), batch32[33]'(by decide), batch32[41]'(by decide), batch32[51]'(by decide), batch35[57]'(by decide),
  batch36[17]'(by decide), batch36[19]'(by decide), batch36[21]'(by decide), batch38[4]'(by decide), batch39[1]'(by decide), batch39[16]'(by decide),
  batch40[58]'(by decide), batch42[2]'(by decide), batch42[11]'(by decide), batch44[54]'(by decide), batch44[55]'(by decide), batch45[0]'(by decide),
  batch47[26]'(by decide), batch47[27]'(by decide), batch47[34]'(by decide), batch53[43]'(by decide), batch55[57]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys667.contains
  exactCore := true

private def localIndex667 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩,
  ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩, ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433682645519, 3, [4, 6, 7, 8], 33⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152178447, 3, [3, 7, 8, 9], 23⟩, ⟨4434152277519, 3, [3, 7, 8, 9], 21⟩,
  ⟨4433078665999, 3, [3, 5, 7, 8], 47⟩, ⟨4434152407847, 3, [3, 4, 5, 7], 39⟩, ⟨4433078796815, 3, [5, 7, 8, 9], 23⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩,
  ⟨4434185732623, 3, [3, 4, 5, 9], 27⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩,
  ⟨4435226018319, 3, [5, 7, 8], 32⟩, ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4441668338447, 3, [3, 7, 8, 9], 31⟩, ⟨4441668469263, 3, [3, 4, 7, 9], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩,
  ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩, ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4571054227983, 3, [4, 5, 7, 8], 30⟩, ⟨4433615414807, 3, [0, 3, 4, 8], 35⟩, ⟨4433648862743, 3, [3, 6, 7, 8], 39⟩,
  ⟨4433078437423, 3, [4, 5, 8, 9], 27⟩, ⟨4434152179479, 3, [3, 4, 5, 8], 35⟩, ⟨4433078437671, 3, [3, 4, 5, 8], 27⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩, ⟨4434152187431, 3, [3, 4, 6, 7], 43⟩, ⟨4434152276623, 3, [3, 7, 8, 9], 25⟩,
  ⟨4433078543887, 3, [3, 4, 7, 8], 39⟩, ⟨4433078568487, 3, [3, 7, 8, 9], 27⟩, ⟨4433078699559, 3, [4, 5, 7, 8], 41⟩, ⟨4433078797847, 3, [3, 4, 7, 8], 41⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4433079059983, 3, [3, 5, 7, 8], 33⟩,
  ⟨4433095182119, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4433095312903, 3, [3, 4, 6, 8], 39⟩, ⟨4433111959335, 3, [3, 5, 6, 8], 35⟩, ⟨4433111991847, 3, [3, 6, 7, 8], 39⟩, ⟨4433649123855, 3, [3, 5, 6, 7], 31⟩, ⟨4436836632087, 3, [3, 5, 8], 27⟩,
  ⟨4437910275623, 3, [3, 5, 6, 7], 27⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4437910373903, 3, [3, 5, 7, 8], 43⟩, ⟨4442205242903, 3, [3, 4, 6, 7], 33⟩, ⟨4441668372007, 3, [3, 4, 6, 7], 33⟩, ⟨4442742342159, 3, [2, 4, 7], 28⟩,
  ⟨4450795275799, 3, [4, 5, 7, 8], 27⟩, ⟨4450258306599, 3, [4, 5, 7, 8], 31⟩, ⟨4450258404879, 3, [2, 3, 7, 8], 31⟩, ⟨4433615406751, 3, [3, 4, 5, 8], 35⟩, ⟨4433615406767, 3, [3, 4, 5, 8], 35⟩, ⟨4433615439511, 3, [3, 4, 5, 8], 35⟩,
  ⟨4433078437679, 3, [3, 4, 5, 8], 39⟩, ⟨4434152179367, 3, [3, 4, 5, 8], 35⟩, ⟨4433078535967, 3, [3, 4, 5, 8], 39⟩, ⟨4501798012431, 3, [3, 7, 8, 9], 23⟩, ⟨4433615308471, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound667 : checkSeedIndex localPlan667 localIndex667 = true :=
  index_of_summary_map localPlan667 (by decide +kernel)

private def localTags667 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 394719411531207801696814864319265523211824355043872604191, 2490341791983227017628437837893593992546021388529897529, 393570036952532809305754177087495190072744080850232016927,
  2969248110027757063383897408405770058682535032003170345, 396251883687311566967742410247607474649132037625557876768, 2490341791983227017628437837893517659916229753189437495, 398838007912634359506165288017341030258524763044213424159,
  3160818821779622329156437074505700637285374016033652770, 395198364616702594981556487349612482167538513941952200738, 3448164658739854662753715032651046163324477234293968922, 397401316726721059297710326834724213897421972099832287252,
  3448164658739854662753715032651046163324459491512881200, 396730842619258932647035558777856876311561381057334415402, 3448164658739854662753715032651046163324459491512877061, 396156158252735154949184243537609596336218744413768126475,
  2969248110027757063383897408405694610333386579583893567, 1245159934552332782943183554908899135700096093781823532, 395868764095455458794409096079469740910075114158636072978, 3065036388863757015198764279620107016526140570675056675,
  398167533805129006424865025761863135698134781071145959457, 287354607331808184415942431530373388280137212835270684, 2394559359065967566777140790246542180647071721109913604, 392893596904310821510737306765390050525071807855359623194,
  392702034961701200433065786573279875337373537289474871304, 397305459756618173128222089264181390761259089151813685256, 484997857872458783067987302449892171838012018793713666, 3065036388862362857052744223633632370134420636578877483,
  395294065204836830230705238482516302136573960392502542369, 3262549657081635971345855752830503973225209802109095941, 399221076259162057647725314162753023667451045053190111268, 335280734213
]

private theorem localCoverage667 :
    indexedCliqueCoverage localPlan667 localIndex667 4434152310279 35184088901567 localTags667 = true := by decide +kernel

theorem localCovered667 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152310279 x) (upper : packedSubset x 35184088901567)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan667 localIndex667 localIndexSound667
    localCoverage667 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows667 kept (equal rfl ▸ correct) noClique absent

private def localKeys668 : List Nat := []

private def localRows668 : List SemanticReceipt := []

private theorem alignedRows668 :
    localRows668.map SemanticReceipt.core = localKeys668.map (fun c => c % 2^36) := by rfl

private def localPlan668 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[9]'(by decide), batch0[21]'(by decide), batch0[41]'(by decide), batch0[46]'(by decide), batch1[4]'(by decide), batch1[31]'(by decide),
  batch1[42]'(by decide), batch1[49]'(by decide), batch1[54]'(by decide), batch8[49]'(by decide), batch9[2]'(by decide), batch9[9]'(by decide),
  batch10[1]'(by decide), batch10[15]'(by decide), batch10[24]'(by decide), batch10[43]'(by decide), batch12[5]'(by decide), batch12[16]'(by decide),
  batch12[49]'(by decide), batch15[13]'(by decide), batch15[17]'(by decide), batch16[52]'(by decide), batch17[2]'(by decide), batch17[55]'(by decide),
  batch17[57]'(by decide), batch18[1]'(by decide), batch21[32]'(by decide), batch28[9]'(by decide), batch28[28]'(by decide), batch28[29]'(by decide),
  batch28[52]'(by decide), batch29[40]'(by decide), batch29[45]'(by decide), batch31[37]'(by decide), batch36[19]'(by decide), batch36[21]'(by decide),
  batch42[11]'(by decide), batch43[60]'(by decide), batch47[26]'(by decide), batch47[32]'(by decide), batch47[34]'(by decide), batch55[45]'(by decide),
  batch55[57]'(by decide), batch55[60]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys668.contains
  exactCore := true

private def localIndex668 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4433615282831, 3, [1, 3, 4, 8], 35⟩, ⟨4433615536783, 3, [3, 5, 7, 8], 47⟩, ⟨4433632051855, 3, [3, 5, 6, 8], 39⟩, ⟨4433648829071, 3, [3, 5, 8, 9], 27⟩, ⟨4435762758287, 3, [1, 3, 7, 8], 37⟩, ⟨4442205209231, 3, [3, 7, 8, 9], 31⟩,
  ⟨4450795143823, 3, [1, 3, 7, 8], 31⟩, ⟨4502334751375, 3, [3, 5, 7, 8], 43⟩, ⟨4571054227983, 2, [4, 5, 7, 8, 9], 19⟩, ⟨4433078412047, 3, [2, 3, 4, 8], 35⟩, ⟨4434152277519, 3, [3, 7, 8, 9], 21⟩, ⟨4434152407631, 3, [3, 4, 5, 7], 39⟩,
  ⟨4433095181071, 3, [3, 5, 6, 8], 39⟩, ⟨4433111958287, 3, [3, 5, 8, 9], 27⟩, ⟨4434185732623, 3, [3, 4, 5, 9], 27⟩, ⟨4433145643535, 3, [3, 6, 7, 8], 39⟩, ⟨4435225887503, 3, [2, 3, 7, 8], 37⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩,
  ⟨4437910373007, 3, [3, 5, 7, 8], 41⟩, ⟨4441668338447, 3, [3, 7, 8, 9], 31⟩, ⟨4441668469263, 3, [3, 4, 7, 9], 29⟩, ⟨4450828698127, 3, [2, 5, 7, 8], 35⟩, ⟨4450258273039, 3, [2, 3, 7, 8], 31⟩, ⟨4502368305679, 3, [1, 3, 5, 8], 28⟩,
  ⟨4501797880591, 3, [3, 5, 7, 8], 43⟩, ⟨4510924685839, 3, [1, 3, 7], 25⟩, ⟨4433615308375, 3, [3, 4, 5, 8], 35⟩, ⟨4433078437479, 3, [3, 4, 5, 8], 35⟩, ⟨4434152276623, 3, [3, 7, 8, 9], 25⟩, ⟨4434152276751, 3, [3, 7, 8, 9], 25⟩,
  ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4434152800911, 3, [3, 5, 7, 8], 35⟩, ⟨4433079059983, 3, [3, 5, 7, 8], 33⟩, ⟨4433632052815, 2, [3, 4, 5, 6, 8], 29⟩, ⟨4437910373135, 3, [3, 5, 7, 8], 33⟩, ⟨4437910373903, 3, [3, 5, 7, 8], 43⟩,
  ⟨4450258404879, 3, [2, 3, 7, 8], 31⟩, ⟨4502334882383, 3, [1, 3, 5, 8], 24⟩, ⟨4433078437679, 3, [3, 4, 5, 8], 39⟩, ⟨4433078535791, 3, [3, 4, 5, 8], 39⟩, ⟨4433078535967, 3, [3, 4, 5, 8], 39⟩, ⟨4707956310543, 2, [4, 5, 7, 8, 9], 22⟩,
  ⟨4433615308471, 3, [3, 4, 5, 8], 39⟩, ⟨4433615308407, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound668 : checkSeedIndex localPlan668 localIndex668 = true :=
  index_of_summary_map localPlan668 (by decide +kernel)

private def localTags668 : Array Nat :=
  #[
  1724076483106915375916172161558672064715731848311341063, 393276723712596086673209080500251477030664761412681203731, 393761584279589445031418264016747066113334125415220383785, 393659844674743770703947499010452353047830498319194325018,
  394809171115030180268996509149523709831423972374864007191, 1245159934552332782844204286855981632643222057869574207, 394623630468023209398730875767812940010064144148984954898, 3065036388863753272030418447818486827259655527394840598,
  395581428580106620584242811195403848392342922370815754273, 287354607644017596348267698931703884935106489643634704, 1819864762097626364566894505154078361247899796214448132, 3262548195557706062021213028527258659660120146839142424,
  3256601254607680139049468074170070412380414031536914468, 393761565279689036852740836456951840049965892387125526564, 5625290284227678750220077699074
]

private theorem localCoverage668 :
    indexedCliqueCoverage localPlan668 localIndex668 4434152310343 35184088901631 localTags668 = true := by decide +kernel

theorem localCovered668 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152310343 x) (upper : packedSubset x 35184088901631)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan668 localIndex668 localIndexSound668
    localCoverage668 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows668 kept (equal rfl ▸ correct) noClique absent

private def localKeys669 : List Nat := []

private def localRows669 : List SemanticReceipt := []

private theorem alignedRows669 :
    localRows669.map SemanticReceipt.core = localKeys669.map (fun c => c % 2^36) := by rfl

private def localPlan669 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group8_sharedEarTable
  accepted := localKeys669.contains
  exactCore := true

private def localIndex669 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound669 : checkSeedIndex localPlan669 localIndex669 = true :=
  index_of_summary_map localPlan669 (by decide +kernel)

private def localTags669 : Array Nat :=
  #[
  149
]

private theorem localCoverage669 :
    indexedCliqueCoverage localPlan669 localIndex669 4434152314375 35184088905727 localTags669 = true := by decide +kernel

theorem localCovered669 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152314375 x) (upper : packedSubset x 35184088905727)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan669 localIndex669 localIndexSound669
    localCoverage669 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows669 kept (equal rfl ▸ correct) noClique absent

private def localKeys670 : List Nat := []

private def localRows670 : List SemanticReceipt := []

private theorem alignedRows670 :
    localRows670.map SemanticReceipt.core = localKeys670.map (fun c => c % 2^36) := by rfl

private def localPlan670 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[27]'(by decide), batch1[53]'(by decide), batch3[42]'(by decide), batch3[45]'(by decide),
  batch3[52]'(by decide), batch4[14]'(by decide), batch6[20]'(by decide), batch6[21]'(by decide), batch7[61]'(by decide), batch8[3]'(by decide),
  batch8[50]'(by decide), batch9[24]'(by decide), batch10[42]'(by decide), batch11[10]'(by decide), batch12[15]'(by decide), batch12[16]'(by decide),
  batch12[51]'(by decide), batch12[52]'(by decide), batch16[22]'(by decide), batch20[12]'(by decide), batch21[32]'(by decide), batch24[51]'(by decide),
  batch26[12]'(by decide), batch28[0]'(by decide), batch28[9]'(by decide), batch28[10]'(by decide), batch28[17]'(by decide), batch28[20]'(by decide),
  batch28[22]'(by decide), batch28[34]'(by decide), batch28[35]'(by decide), batch28[37]'(by decide), batch28[52]'(by decide), batch28[55]'(by decide),
  batch29[10]'(by decide), batch29[16]'(by decide), batch29[18]'(by decide), batch32[41]'(by decide), batch32[47]'(by decide), batch36[17]'(by decide),
  batch36[21]'(by decide), batch38[4]'(by decide), batch39[1]'(by decide), batch39[7]'(by decide), batch40[51]'(by decide), batch42[2]'(by decide),
  batch43[59]'(by decide), batch44[18]'(by decide), batch44[37]'(by decide), batch45[0]'(by decide), batch47[26]'(by decide), batch47[27]'(by decide),
  batch47[31]'(by decide), batch47[32]'(by decide), batch47[34]'(by decide), batch55[53]'(by decide), batch55[54]'(by decide), batch55[55]'(by decide),
  batch56[28]'(by decide)
]
  ears := group8_sharedEarTable
  accepted := localKeys670.contains
  exactCore := true

private def localIndex670 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨4502334751255, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407631, 3, [3, 4, 8, 9], 27⟩, ⟨4433615800847, 3, [3, 5, 7, 8], 41⟩, ⟨4501797880359, 3, [4, 5, 7, 8], 30⟩, ⟨4433615407671, 3, [3, 4, 8, 9], 28⟩, ⟨4433615406615, 3, [3, 4, 8, 9], 27⟩,
  ⟨4433615415823, 3, [1, 3, 4, 8], 35⟩, ⟨4433615799831, 3, [3, 5, 7, 8], 41⟩, ⟨4433632184847, 3, [3, 4, 6, 8], 31⟩, ⟨4433632184855, 3, [3, 4, 6, 8], 31⟩, ⟨4433682416151, 3, [3, 6, 7, 8], 39⟩, ⟨4433682516495, 3, [3, 4, 6, 8], 31⟩,
  ⟨4434152153879, 3, [2, 3, 4, 8], 37⟩, ⟨4433078928935, 3, [3, 5, 7, 8], 41⟩, ⟨4433145545255, 3, [3, 6, 7, 8], 39⟩, ⟨4435762790935, 3, [5, 7, 8], 32⟩, ⟨4435225920039, 3, [5, 7, 8], 32⟩, ⟨4435226018319, 3, [5, 7, 8], 32⟩,
  ⟨4436836633103, 3, [3, 5, 8], 27⟩, ⟨4437910374935, 3, [3, 5, 7, 8], 43⟩, ⟨4450795276815, 3, [4, 5, 7, 8], 27⟩, ⟨4433615317527, 3, [3, 4, 7, 8], 39⟩, ⟨4433615308375, 3, [3, 4, 5, 8], 35⟩, ⟨4433632086535, 3, [3, 4, 6, 8], 39⟩,
  ⟨4433648862743, 3, [3, 6, 7, 8], 39⟩, ⟨4434152153767, 3, [2, 3, 4, 8], 37⟩, ⟨4433078437479, 3, [3, 4, 5, 8], 35⟩, ⟨4434152179479, 3, [3, 4, 5, 8], 35⟩, ⟨4434152180263, 3, [3, 7, 8, 9], 36⟩, ⟨4433078444839, 3, [3, 4, 7, 8], 43⟩,
  ⟨4434152187431, 3, [3, 4, 6, 7], 43⟩, ⟨4434152278607, 3, [3, 4, 5, 8], 35⟩, ⟨4434152278671, 3, [3, 4, 5, 8], 35⟩, ⟨4434152278799, 3, [3, 4, 5, 8], 35⟩, ⟨4433078542927, 3, [3, 4, 7, 8], 43⟩, ⟨4433078543887, 3, [3, 4, 7, 8], 39⟩,
  ⟨4433078699559, 3, [4, 5, 7, 8], 41⟩, ⟨4433078797847, 3, [3, 4, 7, 8], 41⟩, ⟨4433078798863, 3, [4, 5, 7, 8], 41⟩, ⟨4433111991847, 3, [3, 6, 7, 8], 39⟩, ⟨4433112091151, 3, [3, 6, 7, 8], 39⟩, ⟨4437910275623, 3, [3, 5, 6, 7], 27⟩,
  ⟨4437910373903, 3, [3, 5, 7, 8], 43⟩, ⟨4442205242903, 3, [3, 4, 6, 7], 33⟩, ⟨4441668372007, 3, [3, 4, 6, 7], 33⟩, ⟨4441668471311, 3, [3, 4, 7, 8], 41⟩, ⟨4450795178519, 3, [0, 3, 7, 8], 31⟩, ⟨4450258306599, 3, [4, 5, 7, 8], 31⟩,
  ⟨4502334753295, 3, [3, 4, 7, 8], 36⟩, ⟨4433615309495, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309431, 3, [3, 4, 5, 8], 39⟩, ⟨4433615439511, 3, [3, 4, 5, 8], 35⟩, ⟨4433078437679, 3, [3, 4, 5, 8], 39⟩, ⟨4434152179367, 3, [3, 4, 5, 8], 35⟩,
  ⟨4434152180519, 3, [3, 4, 5, 8], 35⟩, ⟨4433078535791, 3, [3, 4, 5, 8], 39⟩, ⟨4433078535967, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309407, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309471, 3, [3, 4, 5, 8], 39⟩, ⟨4433615309487, 3, [3, 4, 5, 8], 39⟩,
  ⟨4434152180535, 3, [3, 4, 5, 8], 39⟩
]

private theorem localIndexSound670 : checkSeedIndex localPlan670 localIndex670 = true :=
  index_of_summary_map localPlan670 (by decide +kernel)

private def localTags670 : Array Nat :=
  #[
  2298771080231360412176133651123203738438082632658321420, 396251928994308320073708882161756064617414013763542712345, 2298771080231360411963575984171518615861072521537130512, 394144746164093783796398182582036329629802555742225039385,
  2394559359065967566777466581442454364182442618240241679, 393761587202771129057506205929519681005730978488416927770, 2298771080231360411963249405667501355237902522726748170, 394048968115213137362927669116141278994770601199355428889,
  2394559359065967566777465393021225483802991569450766353, 393857401788635197619793288635100330414842035613890183194, 2394559359065967566777140795200719543771812269547524107, 393761587202771120210164665747435143415198172481811578906,
  397491098141276744945368200222984214730135863068150206474, 287354607331812608086710819188832992778232792283283461, 484977487881178050829464282597346525729874487913283588, 394904963686512926541124061205896457419700098408525008954,
  670580888849233973208353265876089175119132947775557644, 395288075879694007870189982902013126477900034257214177288, 484933642698256375027418259167932431933911735283814455, 397682600254711241869614662996019050874985806620739895309,
  639956615245
]

private theorem localCoverage670 :
    indexedCliqueCoverage localPlan670 localIndex670 4434152312327 35184088907775 localTags670 = true := by decide +kernel

theorem localCovered670 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152312327 x) (upper : packedSubset x 35184088907775)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan670 localIndex670 localIndexSound670
    localCoverage670 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows670 kept (equal rfl ▸ correct) noClique absent

private def localKeys671 : List Nat := []

private def localRows671 : List SemanticReceipt := []

private theorem alignedRows671 :
    localRows671.map SemanticReceipt.core = localKeys671.map (fun c => c % 2^36) := by rfl

private def localPlan671 : CliqueBoxPlan 3 7 6 8 where
  first := 0
  last := 5
  spine := 6
  seeds := #[
  
]
  ears := group8_sharedEarTable
  accepted := localKeys671.contains
  exactCore := true

private def localIndex671 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound671 : checkSeedIndex localPlan671 localIndex671 = true :=
  index_of_summary_map localPlan671 (by decide +kernel)

private def localTags671 : Array Nat :=
  #[
  511104057361
]

private theorem localCoverage671 :
    indexedCliqueCoverage localPlan671 localIndex671 4434152243719 35184088973311 localTags671 = true := by decide +kernel

theorem localCovered671 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 4434152243719 x) (upper : packedSubset x 35184088973311)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 6 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 5 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan671 localIndex671 localIndexSound671
    localCoverage671 h (by decide) F lower upper correct sorted present noClique absent
  exact semantic_receipt_excludes h F alignedRows671 kept (equal rfl ▸ correct) noClique absent

end RamseyC11.CliqueProfiles.Ear3Length7
end
